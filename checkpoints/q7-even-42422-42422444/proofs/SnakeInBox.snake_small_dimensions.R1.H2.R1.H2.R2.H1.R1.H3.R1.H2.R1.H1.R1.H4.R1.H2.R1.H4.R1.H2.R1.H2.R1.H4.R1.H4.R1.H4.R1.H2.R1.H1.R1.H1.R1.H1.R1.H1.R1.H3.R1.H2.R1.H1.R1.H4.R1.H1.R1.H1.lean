import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s40972 : Store4 := (node (node (node (node (node (node (lf 2113602) (lf 3375445) (lf 1157559258746617938) (lf 2113602)) (node (lf 3288670225) (lf 1080958476085649452) (lf 134148204101652) (lf 3288670225)) (node (lf 114912858267791) (lf 8043537106642709839900) (lf 114912858267791) (lf 114912858267791)) (node (lf 1639378441399271468) (lf 7600959380553625829434) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 43433863553039) (lf 3473789) (lf 945830694041731080) (lf 43433863553039)) (node (lf 8120639543) (lf 1116992771199623222) (lf 891820483057057828) (lf 8120639543)) (node (lf 134704738771141) (lf 8043600158137004769310) (lf 134704738771141) (lf 134704738771141)) (node (lf 1117028512710705334) (lf 1135043453995942008) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 963857191877664914) (lf 810737553325326360) (lf 7305793435686459179020) (lf 963857191877664914)) (node (lf 12819325103) (lf 1135023665269669972) (lf 9224263847445717893170) (lf 12819325103)) (node (lf 1794139) (lf 6641611587432091074604) (lf 1794139) (lf 1794139)) (node (lf 1056895) (lf 1157560353694859278) (lf 1056895) (lf 1056895))) (node (node (lf 160532187643941) (lf 900809546275553310) (lf 9002902898769591320590) (lf 160532187643941)) (node (lf 126458200178887) (lf 8043618164838932889616) (lf 126458200178887) (lf 126458200178887)) (node (lf 2105567) (lf 9297996778346138517550) (lf 2105567) (lf 2105567)) (node (lf 3260709) (lf 141300398063654) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1188972293469110281) (lf 3490145) (lf 1126035157578367094) (lf 1188972293469110281)) (node (lf 1378133375436881971) (lf 918829986596020270) (lf 82470620151830) (lf 1378133375436881971)) (node (lf 7583965201) (lf 7822230220953321111580) (lf 7583965201) (lf 7583965201)) (node (lf 140753663295664) (lf 8855419042361449857082) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 26939175854093) (lf 113260637044803) (lf 9076680864566774104072) (lf 26939175854093)) (node (lf 16711622809) (lf 1080966176089964602) (lf 1108000964973576228) (lf 16711622809)) (node (lf 103367511432038939215151174) (lf 8043735266125826129950) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641238713) (lf 891801246032773128) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 972878685320454294) (lf 1116982327987077144) (lf 1044912086612508684) (lf 972878685320454294)) (node (lf 1548465) (lf 119857707204698) (lf 9002902928456405270596) (lf 1548465)) (node (lf 8389369947) (lf 8043591158634331406380) (lf 8389369947) (lf 8389369947)) (node (lf 3326211) (lf 141300532297748) (lf 3326211) (lf 3326211))) (node (node (lf 89464347826477860678565896) (lf 1134996726899245086) (lf 945838390622994452) (lf 89464347826477860678565896)) (node (lf 128107132035271) (lf 7600770210677578252312) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876131) (lf 9150548926545760272430) (lf 1876131) (lf 1876131)) (node (lf 3309867) (lf 945853789087875122) (lf 3309867) (lf 3309867)))) (node (node (node (lf 900812294652559497) (lf 3342701) (lf 639585921125171208) (lf 900812294652559497)) (node (lf 64324987412501) (lf 819754099167117364) (lf 9224254824853300346902) (lf 64324987412501)) (node (lf 1522266157712302146) (lf 9298113862040845713436) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 68727329169461) (lf 1117002667207360584) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7674638256168252850312) (lf 783705504496336912) (lf 639588115450806284) (lf 7674638256168252850312)) (node (lf 1548349) (lf 1117002666804314179) (lf 107759387836454) (lf 1548349)) (node (lf 135804116164759) (lf 7822203205952626606120) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067229371) (lf 88520081571852) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 120957017759884) (lf 819740898585133084) (lf 7748308128972945932302) (lf 120957017759884)) (node (lf 1459208065542299714) (lf 5829873768000938803216) (lf 9224480030123436720196) (lf 1459208065542299714)) (node (lf 14832738461) (lf 837764097147093036) (lf 14832738461) (lf 14832738461)) (node (lf 3408145) (lf 1157540563022135318) (lf 3408145) (lf 3408145))) (node (node (lf 7315234853) (lf 927833893154439208) (lf 108856349081620) (lf 7315234853)) (node (lf 14698537165) (lf 6715425574329711493144) (lf 14698537165) (lf 14698537165)) (node (lf 1908841) (lf 8043618184630142189620) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 945863684692525124) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112709673787525) (lf 3375481) (lf 7305586267904576503816) (lf 112709673787525)) (node (lf 65424633258007) (lf 1135006070465912884) (lf 9076897045045469675542) (lf 65424633258007)) (node (lf 1089990970954113170) (lf 6862963501421172195358) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2023543) (lf 1080977168723214414) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 1080953530431176720) (lf 891789696731217932) (lf 47832447000599)) (node (lf 16980091061) (lf 112158642372675) (lf 134148204101670) (lf 16980091061)) (node (lf 5973385289) (lf 8855274917277769089064) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672658419772) (lf 1157562552583929868) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 999903581619609750) (lf 1134996726765027356) (lf 7231925395697705566222) (lf 999903581619609750)) (node (lf 1026937276696404100) (lf 9150341744470226436112) (lf 9224416987425234813010) (lf 1026937276696404100)) (node (lf 14967070879) (lf 981879285223211052) (lf 14967070879) (lf 14967070879)) (node (lf 3522841) (lf 108862456250404) (lf 3522841) (lf 3522841))) (node (node (lf 385063) (lf 819749701120606252) (lf 1044942872669356052) (lf 385063)) (node (lf 12249052440094493409292) (lf 6420178592157042720796) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 132506789159081) (lf 900819989488533558) (lf 132506789159081) (lf 132506789159081)) (node (lf 3424585) (lf 945864782056669254) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 141302814310504) (lf 1204363)) (node (lf 11879702697) (lf 1135001672419401772) (lf 801723200399769622) (lf 11879702697)) (node (lf 122609439662223) (lf 6862963500321660567580) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523472943) (lf 9298059835337991585850) (lf 8523472943) (lf 8523472943))) (node (node (lf 87420906365067) (lf 3383707) (lf 1107960283042988040) (lf 87420906365067)) (node (lf 3825541145) (lf 900822190994817082) (lf 1098986069003108388) (lf 3825541145)) (node (lf 1098999269854716114) (lf 8855274911780210950174) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 113643749955258445950943320) (lf 725157614459142152) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1253401) (lf 837759151089598488) (lf 9076680866765797359628) (lf 1253401)) (node (lf 12819226783) (lf 1080981569252753494) (lf 9076743938051301589042) (lf 12819226783)) (node (lf 12765696389844770185298) (lf 7822203208151649861676) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 2105597) (lf 141297310679060) (lf 2105597) (lf 2105597))) (node (node (lf 161631833489447) (lf 927831144039825438) (lf 945833994321805326) (lf 161631833489447)) (node (lf 57729259986953) (lf 918813497277120528) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105565) (lf 9150485876150976970798) (lf 2105565) (lf 2105565)) (node (lf 3211559) (lf 141301337702438) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110510650499205) (lf 3195235) (lf 630578717172793352) (lf 110510650499205)) (node (lf 102816619602099) (lf 954858784151855150) (lf 7305712376390724501526) (lf 102816619602099)) (node (lf 14027448465) (lf 7527109337371195686940) (lf 14027448465) (lf 14027448465)) (node (lf 16443662547) (lf 9150666026733141884986) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907356971112272592904) (lf 10939777091) (lf 891787500258377736) (lf 82209907356971112272592904)) (node (lf 4228341811) (lf 1135009371618508858) (lf 134148204101668) (lf 4228341811)) (node (lf 103367511432038389123694614) (lf 8855419026968287068190) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445854497302812229816) (lf 1044923633363648520) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6107160605) (lf 89620399243288) (lf 1125976880844734476) (lf 6107160605)) (node (lf 1515681) (lf 1135039058432458864) (lf 945863681135755332) (lf 1515681)) (node (lf 6241820701) (lf 810742499382820908) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 141302814277652) (lf 3482023) (lf 3482023))) (node (node (lf 127555698237576) (lf 774711505823563816) (lf 1107967979624251412) (lf 127555698237576)) (node (lf 128106595147913) (lf 6420223625954293252120) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990891) (lf 981880384734838830) (lf 1990891) (lf 1990891)) (node (lf 3195187) (lf 141299190431794) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1155085) (lf 3285391) (lf 74769340989448) (lf 1155085)) (node (lf 103366442524850) (lf 918833290969448500) (lf 9002902903167637831702) (lf 103366442524850)) (node (lf 118211795902611) (lf 981870489130188828) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028053) (lf 8855419052257054507084) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161436819) (lf 837759150552727568) (lf 76968230027276) (lf 14161436819)) (node (lf 4094074925) (lf 109959619084355) (lf 945864778902454310) (lf 4094074925)) (node (lf 135804116066455) (lf 783718702595293224) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135045111048913114) (lf 801729253753634828) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 1302559) (lf 900805692213452828) (lf 882783596853886990) (lf 1302559)) (node (lf 125907840344261) (lf 7600761199080276983824) (lf 9076743949046417866822) (lf 125907840344261)) (node (lf 6376087639) (lf 9150503889449974857772) (lf 6376087639) (lf 6376087639)) (node (lf 3522833) (lf 1157559254720086038) (lf 3522833) (lf 3522833))) (node (node (lf 59926403915789) (lf 981877088682983464) (lf 134148203528212) (lf 59926403915789)) (node (lf 14698520715) (lf 8855256894083166552088) (lf 14698520715) (lf 14698520715)) (node (lf 66527500509225) (lf 8043681235024925491252) (lf 66527500509225) (lf 66527500509225)) (node (lf 3547567) (lf 1157552660737228868) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112710479093893) (lf 3473785) (lf 9076473698983914684424) (lf 112710479093893)) (node (lf 93696104730988573316399126) (lf 900819991971561526) (lf 115454224154660) (lf 93696104730988573316399126)) (node (lf 46734814781461) (lf 774706005782396958) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826975031351) (lf 9298239993616737894484) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1252047979033067543) (lf 1134986279256612880) (lf 1098955282677268492) (lf 1252047979033067543)) (node (lf 1564735) (lf 1080977171206242382) (lf 7305793456577180106802) (lf 1564735)) (node (lf 5973286937) (lf 8855337967672552390696) (lf 5973286937) (lf 5973286937)) (node (lf 139105067245789) (lf 88520215805966) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270367) (lf 756694358199435294) (lf 9002812826777043746830) (lf 270367)) (node (lf 12027664488512367419458) (lf 7600833256674315042832) (lf 9076897078030818508882) (lf 12027664488512367419458)) (node (lf 1004422578034032798) (lf 9298276000423524368428) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3391773) (lf 127554154201124) (lf 3391773) (lf 3391773))) (node (node (lf 12752126127) (lf 900814488306475052) (lf 1126007667169984532) (lf 12752126127)) (node (lf 14027432077) (lf 7526983236581629083676) (lf 14027432077) (lf 14027432077)) (node (lf 8855486620552901755048) (lf 927841587252805686) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391821) (lf 108862456561734) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 9463472261) (lf 3539287) (lf 1126027460996972648) (lf 9463472261)) (node (lf 11879686289) (lf 810743594935025710) (lf 1044917583901655062) (lf 11879686289)) (node (lf 5436465225) (lf 6862972507520915324956) (lf 5436465225) (lf 5436465225)) (node (lf 1974385) (lf 9298077849736501100602) (lf 1974385) (lf 1974385))) (node (node (lf 96217938911371) (lf 3506559) (lf 8560090965708674318344) (lf 96217938911371)) (node (lf 12416639145) (lf 927843788759089210) (lf 1044943972181000228) (lf 12416639145)) (node (lf 48934106587159) (lf 7600959365160463040542) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955257345633878072) (lf 725162012505718792) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054144109948558278664) (lf 927831143637172248) (lf 891789699281633292) (lf 84628054144109948558278664)) (node (lf 466993) (lf 1135024764781297750) (lf 9076843017243103920178) (lf 466993)) (node (lf 14967070931) (lf 783720901618548780) (lf 14967070931) (lf 14967070931)) (node (lf 3187075) (lf 17247289364) (lf 3187075) (lf 3187075))) (node (node (lf 31338833174565) (lf 963859941058854942) (lf 1044913186124136462) (lf 31338833174565)) (node (lf 99135754491495030974873608) (lf 6346382606463792283672) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1777825) (lf 8855364992568851546158) (lf 1777825) (lf 1777825)) (node (lf 3326247) (lf 17247862822) (lf 3326247) (lf 3326247)))) (node (node (node (lf 92919001391241) (lf 3342691) (lf 8559919828922833928200) (lf 92919001391241)) (node (lf 8929061901273753084066) (lf 1080959579020197934) (lf 9002812831175090257942) (lf 8929061901273753084066)) (node (lf 16174948553) (lf 9297996768450533867548) (lf 16174948553) (lf 16174948553)) (node (lf 16577880243) (lf 1135009369135480890) (lf 16577880243) (lf 16577880243))) (node (node (lf 79724190736521) (lf 702640711203520528) (lf 945830695786921992) (lf 79724190736521)) (node (lf 8254873651) (lf 918844286085726280) (lf 891810587452260390) (lf 8254873651)) (node (lf 135804250415303) (lf 1080950780444147742) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827377979483) (lf 1157559253780561928) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 155037179559964) (lf 756694358065217564) (lf 882783596853755918) (lf 155037179559964)) (node (lf 2105505) (lf 1135043453861691459) (lf 1044942872938086468) (lf 2105505)) (node (lf 14832853205) (lf 7379535393577343860780) (lf 14832853205) (lf 14832853205)) (node (lf 3326217) (lf 135248588226580) (lf 3326217) (lf 3326217))) (node (node (lf 163831125229612) (lf 810740302842593320) (lf 108856349065236) (lf 163831125229612)) (node (lf 119310502109321) (lf 7895963151853741735960) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443580645) (lf 1116988373556199470) (lf 16443580645) (lf 16443580645)) (node (lf 3326259) (lf 1157560356110778418) (lf 3326259) (lf 3326259)))) (node (node (node (lf 42334217805837) (lf 3441009) (lf 1044909887320129544) (lf 42334217805837)) (node (lf 134153036538034) (lf 954862087988478004) (lf 945838392368316438) (lf 134153036538034)) (node (lf 133605361377491) (lf 6420223629252828135454) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664330421) (lf 9298276018015710412876) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801155093) (lf 918823943845543952) (lf 76973061865484) (lf 46732801155093)) (node (lf 8389107757) (lf 981896879892283468) (lf 1107994367903711270) (lf 8389107757)) (node (lf 9076770979996205891734) (lf 6863008542915004121128) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9298289549712696230074) (lf 891801246301208588) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 4228112399) (lf 954852741669879836) (lf 1098956382188896270) (lf 4228112399)) (node (lf 125907571875973) (lf 6346391609265000529936) (lf 9224416980828165046342) (lf 125907571875973)) (node (lf 6376054863) (lf 927836089694666796) (lf 6376054863) (lf 6376054863)) (node (lf 3326229) (lf 1157562553255018518) (lf 3326229) (lf 3326229))) (node (node (lf 11812577420) (lf 1116985074618228776) (lf 945853783786012692) (lf 11812577420)) (node (lf 119860593524874) (lf 8043618169236979400728) (lf 119860593524874) (lf 119860593524874)) (node (lf 132506789404841) (lf 1135006070600597556) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342661) (lf 1098986072023400516) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7526974222789667537028) (lf 3219847) (lf 891787497707962376) (lf 7526974222789667537028)) (node (lf 9076653869361651925142) (lf 954863187500105782) (lf 882803388063301668) (lf 9076653869361651925142)) (node (lf 102762089264516544363790356) (lf 7600842271570151194654) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905775538391) (lf 1080981566769725526) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 118207768879251) (lf 702645109250031640) (lf 1044912086343532556) (lf 118207768879251)) (node (lf 8523341883) (lf 1135020366734786638) (lf 9002893911361545863218) (lf 8523341883)) (node (lf 16711885015) (lf 8855364989270316662824) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513900345000124) (lf 891801246435426318) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319071) (lf 783715955963707422) (lf 8560172033800502018062) (lf 1319071)) (node (lf 118211393167559) (lf 6862972500923845558288) (lf 118211393167559) (lf 118211393167559)) (node (lf 761945) (lf 7896026214343152943150) (lf 761945) (lf 761945)) (node (lf 3522845) (lf 141303619682340) (lf 3522845) (lf 3522845))) (node (node (lf 12752117902) (lf 927836086473351212) (lf 1098987168514752532) (lf 12752117902)) (node (lf 114912724033677) (lf 8043492070646436053020) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056427) (lf 963870384271835190) (lf 2056427) (lf 2056427)) (node (lf 3440975) (lf 1157560357452955718) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 22541666230281) (lf 3375457) (lf 137449758998636) (lf 22541666230281)) (node (lf 16174686353) (lf 837765192699297838) (lf 882787994900414486) (lf 16174686353)) (node (lf 7583965261) (lf 8855220867485170778140) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279994892218925104) (lf 927843786276061242) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 927837190414786698) (lf 95668450910254) (lf 7748515291257270468616) (lf 927837190414786698)) (node (lf 12416622745) (lf 963872585778118714) (lf 1126008766681628708) (lf 12416622745)) (node (lf 47834326425623) (lf 8043699237328807100446) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775456473) (lf 141296371286024) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 119307280507017) (lf 981874339165716504) (lf 8560235083095773691916) (lf 119307280507017)) (node (lf 1564849) (lf 1080983764853276739) (lf 9224471013028577312818) (lf 1564849)) (node (lf 1126021967399051474) (lf 7527082324569524437036) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3252619) (lf 107762944606228) (lf 3252619) (lf 3252619))) (node (node (lf 57727112224777) (lf 1080953531370700830) (lf 82465922400276) (lf 57727112224777)) (node (lf 114912455614661) (lf 6198817661073102192664) (lf 114912455614661) (lf 114912455614661)) (node (lf 2900034) (lf 9150539919346505515054) (lf 2900034) (lf 2900034)) (node (lf 3162411) (lf 141304022384678) (lf 3162411) (lf 3162411)))) (node (node (node (lf 756688309946753156) (lf 3178861) (lf 639585916293333000) (lf 756688309946753156)) (node (lf 1482805) (lf 1135002774548742190) (lf 8560172038198548529174) (lf 1482805)) (node (lf 1728595) (lf 7822338307344378200092) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 8855401035659521736776) (lf 2007157) (lf 2007157))) (node (node (lf 114908697043081) (lf 756683906732064784) (lf 1044909887589253128) (lf 114908697043081)) (node (lf 1126004373065261234) (lf 963880282359513160) (lf 1107983372787269670) (lf 1126004373065261234)) (node (lf 135804653068499) (lf 8855211866882985787432) (lf 135804653068499) (lf 135804653068499)) (node (lf 1702429936701104186) (lf 1157503178955145228) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1946329101) (lf 783712101566103580) (lf 78072573493262) (lf 1946329101)) (node (lf 680003) (lf 138546921832515) (lf 1107993268392394820) (lf 680003)) (node (lf 14832804045) (lf 8043618180232095678508) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 141297310810134) (lf 3211535) (lf 3211535))) (node (node (lf 1417261) (lf 837761894164414504) (lf 134148203511828) (lf 1417261)) (node (lf 8560262142083443769540) (lf 8855211858086892765208) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 7896026217641687826484) (lf 16577798375) (lf 16577798375)) (node (lf 3522871) (lf 891820489163980868) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1207006484530167821) (lf 3277173) (lf 675614713312362504) (lf 1207006484530167821)) (node (lf 31339772698647) (lf 1080962874132160564) (lf 9003056025554968707094) (lf 31339772698647)) (node (lf 1089990970954121427) (lf 8043537107742221467678) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9298276040563618382004) (lf 963883578411368526) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1243039680132513813) (lf 954842291477438480) (lf 7748308127873434304524) (lf 1243039680132513813)) (node (lf 12685107357) (lf 1117004868713644108) (lf 1108000964973576230) (lf 12685107357)) (node (lf 5973401685) (lf 9150404808059149271080) (lf 5973401685) (lf 5973401685)) (node (lf 68727732019293) (lf 1157552656979132428) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 86441664369572614550765582) (lf 981870486714081308) (lf 945833992576614414) (lf 86441664369572614550765582)) (node (lf 125908377182341) (lf 8043492064049366286352) (lf 9224480031222948347974) (lf 125908377182341)) (node (lf 6375989279) (lf 9150548925446248644652) (lf 6375989279) (lf 6375989279)) (node (lf 3408153) (lf 97867339808804) (lf 3408153) (lf 3408153))) (node (node (lf 1433647) (lf 783720904101576748) (lf 1107983372787269652) (lf 1433647)) (node (lf 1679437) (lf 963853891597418520) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 9297996782744185028662) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293511) (lf 1126007669787672644) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7527046286980976582788) (lf 3375485) (lf 1107960283042971656) (lf 7527046286980976582788)) (node (lf 1515577) (lf 981884785264377910) (lf 97863783039012) (lf 1515577)) (node (lf 134704738771155) (lf 7822230222052832739358) (lf 134704738771155) (lf 134704738771155)) (node (lf 1117028513516142806) (lf 1135026961321525338) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 100615985488019) (lf 774708756306296856) (lf 801717706734059532) (lf 100615985488019)) (node (lf 4228243487) (lf 963886879429279828) (lf 8560181060790966075442) (lf 4228243487)) (node (lf 14564368537) (lf 9298239969427482083368) (lf 14564368537) (lf 14564368537)) (node (lf 8523833439) (lf 1157552657113350158) (lf 8523833439) (lf 8523833439))) (node (node (lf 1466531) (lf 819744752982736926) (lf 9224254820455253835790) (lf 1466531)) (node (lf 1035945575865450695) (lf 8855220860888101011472) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 106390194915959185433296928) (lf 7600896323561772761134) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522847) (lf 141304022384676) (lf 3522847) (lf 3522847))) (node (node (lf 7583703087) (lf 963864884029186092) (lf 115455969345556) (lf 7583703087)) (node (lf 5302181903) (lf 711654511487467548) (lf 5302181903) (lf 5302181903)) (node (lf 68726792233005) (lf 1080963974583681078) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195219) (lf 1157552661676752978) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 1138821) (lf 3391829) (lf 1108000967859552338) (lf 1138821)) (node (lf 7583703081) (lf 1116987276527599660) (lf 1108019656671526932) (lf 7583703081)) (node (lf 14966972615) (lf 756690507761254428) (lf 14966972615) (lf 14966972615)) (node (lf 8523751503) (lf 8043681238323460374586) (lf 8523751503) (lf 8523751503))) (node (node (lf 43433863667727) (lf 3506557) (lf 1044909887320277000) (lf 43433863667727)) (node (lf 3825639465) (lf 1135007172595253302) (lf 945863679390810148) (lf 3825639465)) (node (lf 134705007206597) (lf 8855256897381701435422) (lf 134705007206597) (lf 134705007206597)) (node (lf 1112522164304265398) (lf 141296371245064) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963870386017198226) (lf 810731500307120152) (lf 7748515293456293724172) (lf 963870386017198226)) (node (lf 12819325087) (lf 116559172321364) (lf 8560235103986494619698) (lf 12819325087)) (node (lf 8255152219) (lf 6862972516317008347180) (lf 8255152219) (lf 8255152219)) (node (lf 1056893) (lf 1125988427059118094) (lf 1056893) (lf 1056893))) (node (node (lf 160532187676709) (lf 900806791725080606) (lf 9076689875064563744782) (lf 160532187676709)) (node (lf 1646665) (lf 7600959357463881646096) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 837765196658720814) (lf 1826977) (lf 1826977)) (node (lf 3309861) (lf 108862456250406) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1188989886728896521) (lf 3514795) (lf 1157562559697469558) (lf 1188989886728896521)) (node (lf 168228903354419) (lf 927837191689322542) (lf 1098960780235423766) (lf 168228903354419)) (node (lf 14027448525) (lf 810733703289798684) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011328954544) (lf 9150566947541339553850) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 26939175854089) (lf 116559171977283) (lf 9224254817156718952456) (lf 26939175854089)) (node (lf 9150418326558640242840) (lf 1080966172667043898) (lf 1126015363751493668) (lf 9150418326558640242840)) (node (lf 103366625961301253300994070) (lf 8043744273325080887326) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905641107641) (lf 1157533965012746248) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7969822190145161576584) (lf 1116976278525206552) (lf 9076842996352382992396) (lf 7969822190145161576584)) (node (lf 1548449) (lf 119855223881795) (lf 9076689904751377694788) (lf 1548449)) (node (lf 6241869853) (lf 8855247897879028072492) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 115459526115348) (lf 3350935) (lf 3350935))) (node (node (lf 101166882300040) (lf 1134993975838007326) (lf 1044917583901540372) (lf 101166882300040)) (node (lf 114912455614601) (lf 8043492068447412797464) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925351) (lf 963865986225324078) (lf 1925351) (lf 1925351)) (node (lf 3326251) (lf 1157540564901183538) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9597722763) (lf 3162479) (lf 9002650693891923230728) (lf 9597722763)) (node (lf 64324987297813) (lf 837768497676632116) (lf 7748524306153106620438) (lf 64324987297813)) (node (lf 1522266157846519874) (lf 8855419025868775440412) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1675405039931916340) (lf 1135017065716875336) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 7674638256168252833928) (lf 810737552788455440) (lf 7305550241306580729868) (lf 7674638256168252833928)) (node (lf 4094124085) (lf 1135017068199903304) (lf 1098986069003108390) (lf 4094124085)) (node (lf 135804653068487) (lf 7895990182247599030312) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067163867) (lf 141296639705100) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 120958896832669) (lf 837759151358033948) (lf 9076473702282449567758) (lf 120958896832669)) (node (lf 1459212463588810818) (lf 6420169578360718196752) (lf 8560235114981610897478) (lf 1459212463588810818)) (node (lf 16980353181) (lf 7600977387255553949740) (lf 16980353181) (lf 16980353181)) (node (lf 3440913) (lf 1157552657650221078) (lf 3440913) (lf 3440913))) (node (node (lf 7315365933) (lf 927833887450095656) (lf 115454224154644) (lf 7315365933)) (node (lf 15772278989) (lf 7896017195049270280216) (lf 15772278989) (lf 15772278989)) (node (lf 66528037642313) (lf 8855274923874838855732) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473729) (lf 945863682545041476) (lf 3473729) (lf 3473729)))) (node (node (node (lf 95118293082253) (lf 3408249) (lf 8559964864919107715080) (lf 95118293082253)) (node (lf 65425170161703) (lf 98966986276916) (lf 97859890626596) (lf 65425170161703)) (node (lf 1744981) (lf 7527046288075924013086) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 1117005965742243918) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47832447049751) (lf 1080943082922860560) (lf 945832893064970252) (lf 47832447049751)) (node (lf 12684992669) (lf 963883580894396494) (lf 135247849947174) (lf 12684992669)) (node (lf 8120901717) (lf 9150422822457658785832) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658288700) (lf 88520215658510) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 999903581619609742) (lf 1134992876326379548) (lf 7748434229762512535566) (lf 999903581619609742)) (node (lf 1026937276964839556) (lf 6420241635954756255760) (lf 1098993765584830546) (lf 1026937276964839556)) (node (lf 14967038159) (lf 9150666019036560490540) (lf 14967038159) (lf 14967038159)) (node (lf 3244315) (lf 141300532297764) (lf 3244315) (lf 3244315))) (node (node (lf 385039) (lf 837764099630121004) (lf 107759387836436) (lf 385039)) (node (lf 12249124504285802504204) (lf 6641539521041959993372) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 136904835670185) (lf 918834387998048310) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457353) (lf 1157540566243360838) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335435) (lf 3359063) (lf 1157559260223012968) (lf 1335435)) (node (lf 11879702673) (lf 94568939765804) (lf 882787994900398102) (lf 11879702673)) (node (lf 999913480378695822) (lf 7822194192156302082076) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 201219084517422) (lf 900822188511789114) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 96217938927759) (lf 3408255) (lf 7231925392399170682888) (lf 96217938927759)) (node (lf 8120639529) (lf 900822184887869498) (lf 1107993268392067108) (lf 8120639529)) (node (lf 1098997070630109380) (lf 9150422816960100646942) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 113643749955258445950943288) (lf 88519813005320) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13745439023113) (lf 837753098071392280) (lf 9224254819355742208012) (lf 13745439023113)) (node (lf 516153) (lf 1080981565829988419) (lf 9224317890641246437426) (lf 516153)) (node (lf 14832853203) (lf 8043564137036567134252) (lf 14832853203) (lf 14832853203)) (node (lf 2105593) (lf 10804822036) (lf 2105593) (lf 2105593))) (node (node (lf 161631833538599) (lf 927828389891956766) (lf 9002956941965119864846) (lf 161631833538599)) (node (lf 57729259970569) (lf 1080943083862753296) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810593) (lf 900815591442022446) (lf 1810593) (lf 1810593)) (node (lf 3227943) (lf 127554154201126) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92919001325701) (lf 3228003) (lf 6567671468958578475016) (lf 92919001325701)) (node (lf 100617462112403) (lf 963865988708352046) (lf 7748434234160559046678) (lf 100617462112403)) (node (lf 14027432137) (lf 8043618171436002656284) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 9298239979323086733370) (lf 16443662515) (lf 16443662515))) (node (node (lf 82209907429036952849072140) (lf 734170311808974864) (lf 9002902895471056437256) (lf 82209907429036952849072140)) (node (lf 516155) (lf 1135009369000796218) (lf 137447141638180) (lf 516155)) (node (lf 119311441748167) (lf 9150566932148176764958) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302006923448) (lf 1157552656710696968) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 6107389981) (lf 83571339976728) (lf 78067741655054) (lf 6107389981)) (node (lf 2105529) (lf 1135039055815114819) (lf 9002956971651933814852) (lf 2105529)) (node (lf 8389369933) (lf 6863008545114027376684) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 17247862804) (lf 3514795) (lf 3514795))) (node (node (lf 1044936280432255112) (lf 774711499381112872) (lf 2550431764) (lf 1044936280432255112)) (node (lf 128107132035269) (lf 6641584554839210524696) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925283) (lf 9150666020136072118318) (lf 1925283) (lf 1925283)) (node (lf 3227955) (lf 1157559256599134258) (lf 3227955) (lf 3227955)))) (node (node (node (lf 24740957921293) (lf 3309935) (lf 801715503818244104) (lf 24740957921293)) (node (lf 1098981675520925874) (lf 918833285130903604) (lf 9076689879462610255894) (lf 1098981675520925874)) (node (lf 133605361361107) (lf 1080949680932519964) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028021) (lf 9298140910026889052236) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 115460667523219) (lf 837748700024881168) (lf 76968364245004) (lf 115460667523219)) (node (lf 4094074909) (lf 927853684363739212) (lf 1044943972181000230) (lf 4094074909)) (node (lf 9076798002144061571270) (lf 7527082322370501181480) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135045111048913082) (lf 882794047046451212) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 2080563215) (lf 918823944650850332) (lf 945833992576598030) (lf 2080563215)) (node (lf 112713432342661) (lf 8043483056850111528976) (lf 9224317901636362715206) (lf 112713432342661)) (node (lf 6376087631) (lf 918828890439909420) (lf 6376087631) (lf 6376087631)) (node (lf 3178773) (lf 1107967979624341526) (lf 3178773) (lf 3178773))) (node (node (lf 90673421238059478307602444) (lf 1080956280485314600) (lf 135247849373716) (lf 90673421238059478307602444)) (node (lf 15772377295) (lf 9150404799263056248856) (lf 15772377295) (lf 15772377295)) (node (lf 1621361844068098120) (lf 918833288486420532) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3178821) (lf 107759387836449) (lf 3178821) (lf 3178821)))) (node (node (node (lf 112711552835717) (lf 3506553) (lf 74769341120520) (lf 112711552835717)) (node (lf 135801968418967) (lf 918834390481076278) (lf 127550328455204) (lf 135801968418967)) (node (lf 64327135158293) (lf 6715398556030482104350) (lf 64327135158293) (lf 64327135158293)) (node (lf 1684415537923154006) (lf 1080980467258097748) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1252047979033116695) (lf 89619862372368) (lf 1107962482066227212) (lf 1252047979033116695)) (node (lf 4228341815) (lf 1080977167783411779) (lf 7748515314347014651954) (lf 4228341815)) (node (lf 8120901657) (lf 9298059825442386935848) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245757) (lf 141296773939214) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270365) (lf 756691603313459230) (lf 9076599803072016171022) (lf 270365)) (node (lf 1468216364308684866) (lf 7822194185559232315408) (lf 9224471030620763357266) (lf 1468216364308684866)) (node (lf 778333) (lf 1135001672554086444) (lf 778333) (lf 778333)) (node (lf 3440925) (lf 141302814277668) (lf 3440925) (lf 3440925))) (node (node (lf 11812593806) (lf 918828892922937388) (lf 945864778902454292) (lf 11812593806)) (node (lf 14832738501) (lf 7600770212876601507868) (lf 14832738501) (lf 14832738501)) (node (lf 9150634525732254580904) (lf 954863185017077814) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457357) (lf 141300532609094) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 13221568645) (lf 3359067) (lf 1157562558757945448) (lf 13221568645)) (node (lf 16174686381) (lf 819750800632234030) (lf 1098960780235407382) (lf 16174686381)) (node (lf 7583965263) (lf 7527055294175667142684) (lf 7583965263) (lf 7583965263)) (node (lf 7584194665) (lf 8043708259921224646714) (lf 7584194665) (lf 7584194665))) (node (node (lf 113811198828687) (lf 3539327) (lf 9002812823478508863496) (lf 113811198828687)) (node (lf 12416639129) (lf 927843783054745658) (lf 108858899480612) (lf 12416639129)) (node (lf 48934106488855) (lf 8043681222930297585694) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775554793) (lf 88519813136392) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84628054252200188107210772) (lf 927825091357073432) (lf 9002902897670079692812) (lf 84628054252200188107210772)) (node (lf 96718788214909369626001440) (lf 1135024762163740739) (lf 1098976173398786098) (lf 96718788214909369626001440)) (node (lf 138003676356819) (lf 6715425585324827770924) (lf 138003676356819) (lf 138003676356819)) (node (lf 3195139) (lf 97867339808788) (lf 3195139) (lf 3195139))) (node (node (lf 22542605918217) (lf 963857187447791646) (lf 9003056021156922195982) (lf 22542605918217)) (node (lf 99135754527523827993837576) (lf 6641530511643681980440) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 2105553) (lf 9150512897748741242926) (lf 2105553) (lf 2105553)) (node (lf 3424553) (lf 141303619682342) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110511187435657) (lf 3178857) (lf 630578721870413832) (lf 110511187435657)) (node (lf 8929043885775664726162) (lf 1080959575597277230) (lf 9076599807470062682134) (lf 8929043885775664726162)) (node (lf 14027399313) (lf 837755301054070812) (lf 14027399313) (lf 14027399313)) (node (lf 16846315731) (lf 918844283602698312) (lf 16846315731) (lf 16846315731))) (node (node (lf 97316511015053) (lf 734173610343907344) (lf 9002956938666584981512) (lf 97316511015053)) (node (lf 1007675) (lf 927851485340483656) (lf 945853783786012710) (lf 1007675)) (node (lf 119311441649815) (lf 1134993975972691998) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827377979451) (lf 1107974028146950152) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 155037179789340) (lf 774708756574732316) (lf 891790796242714638) (lf 155037179789340)) (node (lf 9445588753034933305504) (lf 136350381621368) (lf 9076843027138708570180) (lf 9445588753034933305504)) (node (lf 14832853197) (lf 7527109346167288709164) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 141303753916436) (lf 3244301) (lf 3244301))) (node (node (lf 19998818348) (lf 819747502097350696) (lf 115454224138260) (lf 19998818348)) (node (lf 128106595131529) (lf 6420241640352802766872) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 1135002772065714222) (lf 15638241477) (lf 15638241477)) (node (lf 3391797) (lf 1125997774183022642) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1206988891270283277) (lf 3482023) (lf 74774038609928) (lf 1206988891270283277)) (node (lf 134153036562613) (lf 963869287243235380) (lf 9002956946363166375958) (lf 134153036562613)) (node (lf 120410953375891) (lf 6715371534432717832222) (lf 120410953375891) (lf 120410953375891)) (node (lf 134705544077493) (lf 1117004866230616140) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46732801187861) (lf 918813493921603600) (lf 1098955282677137420) (lf 46732801187861)) (node (lf 8389107741) (lf 981896874993221699) (lf 1044950569250865190) (lf 8389107741)) (node (lf 9076798002144061472918) (lf 7379517376979811090472) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1130536563082215610) (lf 1157533965281181708) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 6375596047) (lf 954848888547205148) (lf 801718802353274894) (lf 6375596047)) (node (lf 125908377247941) (lf 6862900443329807499280) (lf 1098987168515063878) (lf 125908377247941)) (node (lf 8523604055) (lf 9150539918246993887276) (lf 8523604055) (lf 8523604055)) (node (lf 3211543) (lf 10804838436) (lf 3211543) (lf 3211543))) (node (node (lf 103365905588364) (lf 1134999476013858856) (lf 1044932977064558612) (lf 103365905588364)) (node (lf 128656686547082) (lf 8855274908481676066840) (lf 128656686547082) (lf 128656686547082)) (node (lf 136904835915977) (lf 8043618185729653817398) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162439) (lf 1157559257807093828) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7527046280383705464964) (lf 3244411) (lf 945830694041714696) (lf 7527046280383705464964)) (node (lf 1107986675685277846) (lf 954863182198366262) (lf 891810587452260388) (lf 1107986675685277846)) (node (lf 102762974726248130400632852) (lf 7895990176750040891422) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775440055) (lf 1135024762298269782) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 100615985504407) (lf 734173610880778264) (lf 76973062012940) (lf 100615985504407)) (node (lf 4228309039) (lf 1135020364117164099) (lf 9076680887656518287410) (lf 4228309039)) (node (lf 14564384921) (lf 8855401018067335692328) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609606779068) (lf 945844441963970574) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319069) (lf 783713201077731358) (lf 882783599538503694) (lf 1319069)) (node (lf 127007486189767) (lf 7379481334988652527632) (lf 127007486189767) (lf 127007486189767)) (node (lf 1056861) (lf 9150404811357684154414) (lf 1056861) (lf 1056861)) (node (lf 3359007) (lf 135247849357345) (lf 3359007) (lf 3359007))) (node (node (lf 1450033) (lf 954857689941966892) (lf 1107994367903711252) (lf 1450033)) (node (lf 121509793800333) (lf 8855148809891132719132) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930637) (lf 9298140897932261146678) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457359) (lf 1126008769299300422) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 40133852274697) (lf 3408225) (lf 141304022384748) (lf 40133852274697)) (node (lf 8855234388183685070992) (lf 900815593925050414) (lf 891795194289373206) (lf 8855234388183685070992)) (node (lf 5436448785) (lf 783712105525526556) (lf 5436448785) (lf 5436448785)) (node (lf 132506789224625) (lf 8043735281518988918842) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 927837191354310794) (lf 98966985793588) (lf 8560172030501967134728) (lf 927837191354310794)) (node (lf 16711622837) (lf 963872580610580538) (lf 1044950569250865188) (lf 16711622837)) (node (lf 65426781003799) (lf 7896134291938117009438) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775456441) (lf 801729253485199368) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 119309428007063) (lf 981868287690825752) (lf 945832894810177548) (lf 119309428007063)) (node (lf 1564833) (lf 1117012562409111619) (lf 7748524331441874059332) (lf 1564833)) (node (lf 1810525) (lf 7600869300864496861228) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 107760797122580) (lf 3285391) (lf 3285391))) (node (node (lf 57727649128457) (lf 1080950779504255006) (lf 801723200399654932) (lf 57727649128457)) (node (lf 119310502125765) (lf 6420178589958019465240) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892581) (lf 9298113871936450363438) (lf 1892581) (lf 1892581)) (node (lf 3195179) (lf 882803394304573490) (lf 3195179) (lf 3195179)))) (node (node (node (lf 900803498022609028) (lf 3195245) (lf 639585916427550728) (lf 900803498022609028)) (node (lf 33538661834789) (lf 1135002771931029550) (lf 882787997585014806) (lf 33538661834789)) (node (lf 50033618231379) (lf 8043699236229295472668) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867093) (lf 9150548940839411433544) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6493974569610265067656) (lf 774708755769425936) (lf 9003056017858387312648) (lf 6493974569610265067656)) (node (lf 137451705696443) (lf 1080973872671359048) (lf 891820483057057830) (lf 137451705696443)) (node (lf 122609976631447) (lf 6862972514117985091624) (lf 122609976631447) (lf 122609976631447)) (node (lf 1702428837122097210) (lf 76974471151628) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 6241361941) (lf 810737553593761820) (lf 1098956382188765198) (lf 6241361941)) (node (lf 1613893) (lf 5829855753602429288464) (lf 1126007667170312260) (lf 1613893)) (node (lf 16980353237) (lf 8855274919476792344620) (lf 16980353237) (lf 16980353237)) (node (lf 3244303) (lf 1157522970835828758) (lf 3244303) (lf 3244303))) (node (node (lf 3288703013) (lf 900812295390167080) (lf 135247849357332) (lf 3288703013)) (node (lf 7969930299079227113608) (lf 7379481339386699038744) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 8043600170231632674868) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 891820487016497220) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112711552835723) (lf 3211639) (lf 675614713446580232) (lf 112711552835723)) (node (lf 34638307680295) (lf 1116991674574110772) (lf 9076843001849941131286) (lf 34638307680295)) (node (lf 981902380739747986) (lf 9150341752166807830558) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9150688575524852891828) (lf 9298140911126400680014) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1237015) (lf 963859940119330832) (lf 9076473701182937939980) (lf 1237015)) (node (lf 16980091067) (lf 1135019267223158860) (lf 1126015363751493670) (lf 16980091067)) (node (lf 5973401673) (lf 819747499614322728) (lf 5973401673) (lf 5973401673)) (node (lf 68727329366109) (lf 141296640294924) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122606218043535) (lf 1080953531236483100) (lf 1044913185855160334) (lf 122606218043535)) (node (lf 1026937276964864197) (lf 6346436645261274316816) (lf 1044950569519480914) (lf 1026937276964864197)) (node (lf 8523603999) (lf 963864886713696300) (lf 8523603999) (lf 8523603999)) (node (lf 3424537) (lf 141299189956644) (lf 3424537) (lf 3424537))) (node (node (lf 3288719399) (lf 783720897659125804) (lf 1125997771565187092) (lf 3288719399)) (node (lf 44535388872717) (lf 1080947481909264408) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108474212521) (lf 837769594705231926) (lf 128108474212521) (lf 128108474212521)) (node (lf 3342663) (lf 1157562556342026308) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1171471) (lf 3391869) (lf 801715503818391560) (lf 1171471)) (node (lf 3825655861) (lf 1080963977066709046) (lf 1098976173398310948) (lf 3825655861)) (node (lf 121510330785989) (lf 7896017198347805163550) (lf 121510330785989) (lf 121510330785989)) (node (lf 1117028513516142774) (lf 9298276037806919712880) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 118208171532435) (lf 774702703288090648) (lf 9002812825677532119052) (lf 118208171532435)) (node (lf 8523341871) (lf 981901277938794580) (lf 891810590002561074) (lf 8523341871)) (node (lf 16711885001) (lf 1080956278002286632) (lf 16711885001) (lf 16711885001)) (node (lf 8523800671) (lf 88520216379406) (lf 8523800671) (lf 8523800671))) (node (node (lf 29140078370853) (lf 819741998096760862) (lf 7748524301755060109326) (lf 29140078370853)) (node (lf 117661570236615) (lf 783705508455759888) (lf 117661570236615) (lf 117661570236615)) (node (lf 1827037) (lf 8043618181331607306286) (lf 1827037) (lf 1827037)) (node (lf 3178789) (lf 97867339808806) (lf 3178789) (lf 3178789))) (node (node (lf 3288703017) (lf 981879287706239020) (lf 1098993765584617492) (lf 3288703017)) (node (lf 12322848423588720590862) (lf 6420223628153316507676) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1639378441600868428) (lf 9298276005921082507318) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3277139) (lf 115459526328402) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 1204357) (lf 3424597) (lf 1157560358258262098) (lf 1204357)) (node (lf 7583703057) (lf 1116987273641484332) (lf 1126034055449444372) (lf 7583703057)) (node (lf 13893165199) (lf 6420241642551826022428) (lf 13893165199) (lf 13893165199)) (node (lf 8523751471) (lf 8855337977568157040698) (lf 8523751471) (lf 8523751471))) (node (node (lf 1216014783430656015) (lf 3539325) (lf 74774038757384) (lf 1216014783430656015)) (node (lf 3825639449) (lf 100066497904694) (lf 1044942872669356068) (lf 3825639449)) (node (lf 9003002018649834406084) (lf 819742002056183838) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2039929) (lf 630578723279699976) (lf 2039929) (lf 2039929))) (node (node (lf 963870386419859607) (lf 819744752580083736) (lf 8560172032700990390284) (lf 963870386419859607)) (node (lf 12819292335) (lf 116556688949315) (lf 945853785531105330) (lf 12819292335)) (node (lf 8255168603) (lf 7527055302971760164908) (lf 8255168603) (lf 8255168603)) (node (lf 1056889) (lf 1157562552718147598) (lf 1056889) (lf 1056889))) (node (node (lf 30239724216359) (lf 918823944785068062) (lf 9224263827654508593166) (lf 30239724216359)) (node (lf 57729259987013) (lf 9150485859658302554128) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810649) (lf 7600959373956556062766) (lf 1810649) (lf 1810649)) (node (lf 3326245) (lf 141300532297766) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1188989886728962057) (lf 3539297) (lf 630578715964833800) (lf 1188989886728962057)) (node (lf 168229171789875) (lf 927837185984978990) (lf 1107967979624382486) (lf 168229171789875)) (node (lf 14027448521) (lf 819740902544556060) (lf 14027448521) (lf 14027448521)) (node (lf 16577896691) (lf 9298140900131284402234) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361898505) (lf 117658683621443) (lf 7748524298456525225992) (lf 44531361898505)) (node (lf 1531963) (lf 1116994973108994106) (lf 1099005860212703268) (lf 1531963)) (node (lf 103367511432038939215151126) (lf 8855401012569777553438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136904835801273) (lf 945844441561317384) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 972878685320454280) (lf 1134996726496591896) (lf 1098955282677858316) (lf 972878685320454280)) (node (lf 2105533) (lf 1117024659922944112) (lf 9224263857341322543172) (lf 2105533)) (node (lf 6241820749) (lf 9150395803058917769260) (lf 6241820749) (lf 6241820749)) (node (lf 3416479) (lf 141301337702420) (lf 3416479) (lf 3416479))) (node (node (lf 127555698294953) (lf 89620801896478) (lf 82470620020756) (lf 127555698294953)) (node (lf 128107668906183) (lf 8855148807692109463576) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990887) (lf 8855419035764380090414) (lf 1990887) (lf 1990887)) (node (lf 3391789) (lf 1157552659529269298) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1155211) (lf 3211631) (lf 675614712372822024) (lf 1155211)) (node (lf 93091568025198314593337364) (lf 837768491234181172) (lf 8560181045397803286550) (lf 93091568025198314593337364)) (node (lf 120410953392339) (lf 9150566931048665137180) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675407238955171892) (lf 9298086866831360507980) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 12013723795) (lf 810727102260609040) (lf 7748272099076415275020) (lf 12013723795)) (node (lf 4094124061) (lf 1135017065582231619) (lf 1107993268392067110) (lf 4094124061)) (node (lf 122609976533143) (lf 8855220874082240544808) (lf 122609976533143) (lf 122609976533143)) (node (lf 139105067032763) (lf 88520081588236) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 990895282853224588) (lf 837755297094647836) (lf 78067876003854) (lf 990895282853224588)) (node (lf 1459212463857246274) (lf 6641530507245635469328) (lf 945864780647383110) (lf 1459212463857246274)) (node (lf 9298154428528259072156) (lf 8043699245025388494892) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3457297) (lf 88520753250326) (lf 3457297) (lf 3457297))) (node (node (lf 7315234829) (lf 954855490918711336) (lf 127550328455188) (lf 7315234829)) (node (lf 13893214347) (lf 7379517368183718068248) (lf 13893214347) (lf 13893214347)) (node (lf 66528037642281) (lf 837768495193604148) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506497) (lf 1157540566109143108) (lf 3506497) (lf 3506497)))) (node (node (node (lf 112710479126669) (lf 3424633) (lf 675614718144200712) (lf 112710479126669)) (node (lf 65424633159703) (lf 98964502765620) (lf 107756703236132) (lf 65424633159703)) (node (lf 51132995625029) (lf 8043555122140730982430) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827109511223) (lf 1135020364251758670) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1252030385236410391) (lf 1116982327450206224) (lf 1044912086343516172) (lf 1252030385236410391)) (node (lf 16980091053) (lf 963883575726948419) (lf 137447141638182) (lf 16980091053)) (node (lf 5973385241) (lf 837761898123837480) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672121417788) (lf 725162012908371982) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8191210140627843072142) (lf 89620667678748) (lf 8560090969007209201678) (lf 8191210140627843072142)) (node (lf 1630279) (lf 6641602564839673528336) (lf 1108000964973789266) (lf 1630279)) (node (lf 14967038111) (lf 9298239971626505338924) (lf 14967038111) (lf 14967038111)) (node (lf 3277083) (lf 115459526115364) (lf 3277083) (lf 3277083))) (node (node (lf 3154436111) (lf 837764093187670060) (lf 1098986069003108372) (lf 3154436111)) (node (lf 100344827939109294114897932) (lf 6715326497336932417564) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579048063176) (lf 7896134305132256542774) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490121) (lf 1044943976006484038) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1335443) (lf 3424599) (lf 1108013062487457896) (lf 1335443)) (node (lf 16174686383) (lf 94566456254508) (lf 891795194289356822) (lf 16174686383)) (node (lf 1712209) (lf 8043555121041219354652) (lf 1712209) (lf 1712209)) (node (lf 201218144714798) (lf 8043699252721969889338) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 113810124972175) (lf 3441023) (lf 7305712368694143107080) (lf 113810124972175)) (node (lf 8120639513) (lf 918836589504331834) (lf 1126007667169984548) (lf 8120639513)) (node (lf 1098999269854716100) (lf 9297996769550045495326) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 113643749955258445950812216) (lf 74775447896072) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 31337759301641) (lf 900809545872900120) (lf 7748524300655548481548) (lf 31337759301641)) (node (lf 516145) (lf 1117010366271782998) (lf 1044932977333436466) (lf 516145)) (node (lf 138003542139091) (lf 8855220876281263800364) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105585) (lf 10804838420) (lf 2105585) (lf 2105585))) (node (node (lf 1384489) (lf 954852741804097566) (lf 9076743918260092289038) (lf 1384489)) (node (lf 99135754527527676485877828) (lf 1134986279391297552) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1777873) (lf 9298077843139431333934) (lf 1777873) (lf 1777873)) (node (lf 3260711) (lf 141302814277670) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110511187370117) (lf 3260771) (lf 7231754255613330292744) (lf 110511187370117)) (node (lf 102816619585683) (lf 963865983540813870) (lf 8560090973405255712790) (lf 102816619585683)) (node (lf 16174948557) (lf 8855274910680699322396) (lf 16174948557) (lf 16174948557)) (node (lf 16846348531) (lf 1080966173606936634) (lf 16846348531) (lf 16846348531))) (node (node (lf 82209907429036952849072136) (lf 684626312694005776) (lf 9076689871766028861448) (lf 82209907429036952849072136)) (node (lf 483379) (lf 102265521160250) (lf 1126035154961088548) (lf 483379)) (node (lf 135804250415315) (lf 9298140884738121613342) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854496202495295672) (lf 141296371859464) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 6107389983) (lf 734173611149213724) (lf 78067875872782) (lf 6107389983)) (node (lf 1450145) (lf 131952335110256) (lf 9076743947946906239044) (lf 1450145)) (node (lf 6241755165) (lf 8855256905078282829868) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 134151224066068) (lf 3547567) (lf 3547567))) (node (node (lf 1044936280432255112) (lf 783718705078321192) (lf 97859890610196) (lf 1044936280432255112)) (node (lf 114912455598217) (lf 6715371531134182948888) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990819) (lf 9298239972726016966702) (lf 1990819) (lf 1990819)) (node (lf 3277107) (lf 1107983372787269665) (lf 3277107) (lf 3277107)))) (node (node (node (lf 42333143965709) (lf 3342703) (lf 882780298318872584) (lf 42333143965709)) (node (lf 1098981675520925874) (lf 927840490224205876) (lf 9224263832052555104278) (lf 1098981675520925874)) (node (lf 120410819158163) (lf 1116978477951549468) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641074869) (lf 9150666036628746534988) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 29139004497941) (lf 900809545336029200) (lf 801717702841499660) (lf 29139004497941)) (node (lf 8389107765) (lf 954875282128011340) (lf 108858899480614) (lf 8389107765)) (node (lf 8191327264458147414166) (lf 7822230227550390878248) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135045111048782010) (lf 882782501436162060) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 4228112407) (lf 918820090991370268) (lf 1044913185855143950) (lf 4228112407)) (node (lf 125908377215173) (lf 702640715162943504) (lf 1044943972449714246) (lf 125908377215173)) (node (lf 8523604059) (lf 8855364991469339918380) (lf 8523604059) (lf 8523604059)) (node (lf 3277077) (lf 1107967980363235350) (lf 3277077) (lf 3277077))) (node (node (lf 103365905588364) (lf 1080956277062393896) (lf 882803388063301652) (lf 103365905588364)) (node (lf 14698537099) (lf 819738703521300504) (lf 14698537099) (lf 14698537099)) (node (lf 1621361844068098088) (lf 9150666023434607001652) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3227973) (lf 107762944933956) (lf 3227973) (lf 3227973)))) (node (node (node (lf 112711552966797) (lf 3539321) (lf 801715503818375176) (lf 112711552966797)) (node (lf 855785096552530070) (lf 927841589735833654) (lf 134148203528228) (lf 855785096552530070)) (node (lf 64327135043605) (lf 6862972508620426952734) (lf 64327135043605) (lf 64327135043605)) (node (lf 1684412239320891446) (lf 1135023662786642004) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 87421443301523) (lf 79173293465616) (lf 1125976880844144652) (lf 87421443301523)) (node (lf 4228341807) (lf 1117005968225271886) (lf 8560172053591711318066) (lf 4228341807)) (node (lf 14564384981) (lf 900812292907139112) (lf 14564384981) (lf 14564384981)) (node (lf 1153060609606975708) (lf 801729253887852558) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270361) (lf 774708756708950046) (lf 7305793436785970806798) (lf 270361)) (node (lf 1468220762355195970) (lf 774698309201002512) (lf 9224480037820018114642) (lf 1468220762355195970)) (node (lf 778329) (lf 6863008546213539004462) (lf 778329) (lf 778329)) (node (lf 3473693) (lf 17247862820) (lf 3473693) (lf 3473693))) (node (node (lf 104465417232526) (lf 918828887084392492) (lf 1044943972181000212) (lf 104465417232526)) (node (lf 13758931085) (lf 7822131141761518780444) (lf 13758931085) (lf 13758931085)) (node (lf 9150666052579047833768) (lf 8855401025763917086774) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3539277) (lf 1098987171535028294) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 13221601413) (lf 3490139) (lf 141303619682412) (lf 13221601413)) (node (lf 11879653521) (lf 819750794189783086) (lf 1107967979624366102) (lf 11879653521)) (node (lf 5436465169) (lf 7600842270470639566876) (lf 5436465169) (lf 5436465169)) (node (lf 7584194641) (lf 8855364999165921312826) (lf 7584194641) (lf 7584194641))) (node (node (lf 783713206245908618) (lf 89619861889040) (lf 9076599799773481287688) (lf 783713206245908618)) (node (lf 16711622839) (lf 954865386523361338) (lf 1098987168514752548) (lf 16711622839)) (node (lf 52232641470487) (lf 9150485867354883948574) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775554777) (lf 141296371269640) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 84628054252200188107210760) (lf 954852741401444376) (lf 9076689873965052117004) (lf 84628054252200188107210760)) (node (lf 1564861) (lf 117658683949142) (lf 1125997771565662258) (lf 1564861)) (node (lf 16846151899) (lf 6862999537914772619308) (lf 16846151899) (lf 16846151899)) (node (lf 3219847) (lf 141299189956628) (lf 3219847) (lf 3219847))) (node (node (lf 57727112241189) (lf 981874339568369694) (lf 1098956382189486094) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 6862891440528599253016) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1712289) (lf 9298086850338686091310) (lf 1712289) (lf 1712289)) (node (lf 3457321) (lf 141303753916454) (lf 3457321) (lf 3457321)))) (node (node (node (lf 110512261177481) (lf 3211625) (lf 9076428662987640897544) (lf 110512261177481)) (node (lf 8929061900174174208146) (lf 1116988376039227438) (lf 7305793441184017317910) (lf 8929061900174174208146)) (node (lf 16174948497) (lf 8043681221830785957916) (lf 16174948497) (lf 16174948497)) (node (lf 16846315699) (lf 8855365006862502707272) (lf 16846315699) (lf 16846315699))) (node (node (lf 114908697059469) (lf 711647910458277904) (lf 9076743914961557405704) (lf 114908697059469)) (node (lf 104466222637234) (lf 927851479636181059) (lf 1044932977064558630) (lf 104466222637234)) (node (lf 135804250415255) (lf 6641602578033813061672) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727731871803) (lf 1125988426656464904) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 155037179789342) (lf 774704902311346204) (lf 945833992576466958) (lf 155037179789342)) (node (lf 565315) (lf 136347898544195) (lf 9224416979728653418564) (lf 565315)) (node (lf 16980353243) (lf 7600896322462261133356) (lf 16980353243) (lf 16980353243)) (node (lf 3260685) (lf 137449758998548) (lf 3260685) (lf 3260685))) (node (node (lf 19998916652) (lf 819747495654899752) (lf 127550328438804) (lf 19998916652)) (node (lf 128107132035209) (lf 6641602569237720039448) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547845) (lf 7379517383576880857140) (lf 16443547845) (lf 16443547845)) (node (lf 3424565) (lf 1157562555134066738) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1207006483456327693) (lf 3506545) (lf 1098953083653881864) (lf 1207006483456327693)) (node (lf 1499191) (lf 981883685752750132) (lf 9076743922658138800150) (lf 1499191)) (node (lf 133605092909203) (lf 7600815249972386922526) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298276040563618513108) (lf 1135019264740130892) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1243022086335823893) (lf 927831143100301328) (lf 1107962482066096140) (lf 1243022086335823893)) (node (lf 12685107381) (lf 1080976071694614604) (lf 115455969345574) (lf 12685107381)) (node (lf 9076798001593970114710) (lf 7896026211044618059816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 945844441829752844) (lf 2072701) (lf 2072701))) (node (node (lf 6375858207) (lf 963859940924637212) (lf 882783596853903374) (lf 6375858207)) (node (lf 117111747289221) (lf 7379409277394614468624) (lf 1107994367904022598) (lf 117111747289221)) (node (lf 6376054815) (lf 9298113870836938735660) (lf 6376054815) (lf 6376054815)) (node (lf 3277079) (lf 8657354788) (lf 3277079) (lf 3277079))) (node (node (lf 12617883788) (lf 92369916510248) (lf 97863783038996) (lf 12617883788)) (node (lf 128657491853450) (lf 918817895323631640) (lf 128657491853450) (lf 128657491853450)) (node (lf 128108608430249) (lf 8855274924974350483510) (lf 128108608430249) (lf 128108608430249)) (node (lf 3211591) (lf 1107993271278157892) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7527046286980976582794) (lf 3277179) (lf 1044909887320260616) (lf 7527046286980976582794)) (node (lf 1107989974287310998) (lf 963870386754863158) (lf 945853783786012708) (lf 1107989974287310998)) (node (lf 102762974726248130400518164) (lf 8855220868584682405918) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775308983) (lf 9298239996915272777818) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118208171548823) (lf 711652308504789016) (lf 1107962482066243596) (lf 118208171548823)) (node (lf 4228309023) (lf 113260637438030) (lf 9224254840246463135794) (lf 4228309023)) (node (lf 14564368585) (lf 9150548923247225389096) (lf 14564368585) (lf 14564368585)) (node (lf 1153060609204125884) (lf 1157540562485264398) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1319065) (lf 810737553727979550) (lf 9002893891570336563214) (lf 1319065)) (node (lf 127008023060679) (lf 7527055287578597376016) (lf 127008023060679) (lf 127008023060679)) (node (lf 1056857) (lf 819750798149206062) (lf 1056857) (lf 1056857)) (node (lf 3408159) (lf 141303753916452) (lf 3408159) (lf 3408159))) (node (node (lf 3288719405) (lf 954857684640227372) (lf 1126008766681628692) (lf 3288719405)) (node (lf 990906280989720716) (lf 9150296715071022415900) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68727060930605) (lf 981884782781349942) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539279) (lf 1157562556476244038) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 40134926016521) (lf 3440993) (lf 1157560360539963508) (lf 40134926016521)) (node (lf 1466419) (lf 900815587818102830) (lf 945838390623125526) (lf 1466419)) (node (lf 7583965257) (lf 6715425576528734748700) (lf 7583965257) (lf 7583965257)) (node (lf 140753663492304) (lf 8855392020763685584954) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 1187857) (lf 100066497421366) (lf 882780301003620360) (lf 1187857)) (node (lf 12416524441) (lf 981886984287633466) (lf 115455969345572) (lf 12416524441)) (node (lf 65427317907479) (lf 8855364983772758523934) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775325369) (lf 882794046778015752) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 828750302635278472) (lf 1080953530968047640) (lf 9076743917160580661260) (lf 828750302635278472)) (node (lf 2105535) (lf 1135026963804553306) (lf 8560181070686570725444) (lf 2105535)) (node (lf 6241869909) (lf 7822230229749414133804) (lf 6241869909) (lf 6241869909)) (node (lf 3293443) (lf 141300398063636) (lf 3293443) (lf 3293443))) (node (node (lf 89462576903014139050622984) (lf 1116982328389730334) (lf 882787994900283412) (lf 89462576903014139050622984)) (node (lf 128106595147973) (lf 6641539518842936737816) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925349) (lf 954858786970566702) (lf 1925349) (lf 1925349)) (node (lf 3244331) (lf 1157532868319674418) (lf 3244331) (lf 3244331)))) (node (node (node (lf 900812294115631236) (lf 3244397) (lf 6567680476157833232392) (lf 900812294115631236)) (node (lf 29140480991253) (lf 95668451393582) (lf 9002893895968383074326) (lf 29140480991253)) (node (lf 12470404365078758056002) (lf 9298077833243826683932) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 68727597867061) (lf 9298239987019668127816) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7674566190327676371080) (lf 774698305241579536) (lf 9076842994153359736840) (lf 7674566190327676371080)) (node (lf 137451571470514) (lf 1080973869248479299) (lf 945863679390810150) (lf 137451571470514)) (node (lf 135804116164807) (lf 7379481348182792060968) (lf 135804116164807) (lf 135804116164807)) (node (lf 1702429936633724986) (lf 725162012774154252) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 6241361933) (lf 810733699330375708) (lf 675618011847245838) (lf 6241361933)) (node (lf 46734412161093) (lf 6420151563962208682000) (lf 9076897070334237114436) (lf 46734412161093)) (node (lf 14832803997) (lf 9150422824656682041388) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 882794047717539862) (lf 3293455) (lf 3293455))) (node (node (lf 4094009381) (lf 900812289283219496) (lf 97859890626580) (lf 4094009381)) (node (lf 8560262142083443769480) (lf 7600842268271616311320) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781959) (lf 819754096684089396) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 1157533969039278148) (lf 3375425) (lf 3375425)))) (node (node (node (lf 86321394720901) (lf 3252619) (lf 6567716504954852261896) (lf 86321394720901)) (node (lf 30239992635415) (lf 1116991671687995444) (lf 1098960780235997206) (lf 30239992635415)) (node (lf 1089988771796639890) (lf 6420241643651337650206) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9298262528114529304756) (lf 981897976920883278) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 30238650343447) (lf 963849490866397200) (lf 801717702841630732) (lf 30238650343447)) (node (lf 12685058221) (lf 1135019264605519939) (lf 127550597431334) (lf 12685058221)) (node (lf 8120901719) (lf 7379535391378320605224) (lf 8120901719) (lf 8120901719)) (node (lf 68727329366077) (lf 1098966829160628236) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 855771900802154638) (lf 1080949679992627228) (lf 78072573640718) (lf 855771900802154638)) (node (lf 954875284611965060) (lf 6420223621556246741008) (lf 9003056058540317540434) (lf 954875284611965060)) (node (lf 14967070935) (lf 8855419034664868462636) (lf 14967070935) (lf 14967070935)) (node (lf 3473689) (lf 107762944606244) (lf 3473689) (lf 3473689))) (node (node (lf 4228243495) (lf 810742501865848876) (lf 891820483057057812) (lf 4228243495)) (node (lf 59928551661581) (lf 1134990677437808664) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803273) (lf 8855337975369133785142) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375433) (lf 945864778902454305) (lf 3375433) (lf 3375433)))) (node (node (node (lf 25840603766799) (lf 3416479) (lf 882780298319020040) (lf 25840603766799)) (node (lf 3825655849) (lf 1080963973643788342) (lf 1107983372787269668) (lf 3825655849)) (node (lf 134705007206611) (lf 8043591150937750011934) (lf 134705007206611) (lf 134705007206611)) (node (lf 1117028513516011702) (lf 1117024657439916144) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 118209782210711) (lf 783715955561054232) (lf 9076599801972504543244) (lf 118209782210711)) (node (lf 8523341855) (lf 1080980469741125716) (lf 9002902918560800620594) (lf 8523341855)) (node (lf 14564270233) (lf 1116985075021316136) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711704186634616894) (lf 141296774512654) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1315079681447624741) (lf 837759151492251678) (lf 8560181040999756775438) (lf 1315079681447624741)) (node (lf 126457663258823) (lf 7379517363785671557136) (lf 126457663258823) (lf 126457663258823)) (node (lf 1827033) (lf 8855274920576303972398) (lf 1827033) (lf 1827033)) (node (lf 3195173) (lf 141299189956646) (lf 3195173) (lf 3195173))) (node (node (lf 3288702993) (lf 981879282807103532) (lf 127550597431316) (lf 3288702993)) (node (lf 14027448519) (lf 6641584557038233780252) (lf 14027448519) (lf 14027448519)) (node (lf 1639378441600868396) (lf 1116992771602710582) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3293523) (lf 141301337915474) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 1335429) (lf 3473749) (lf 1157562557281550418) (lf 1335429)) (node (lf 11879702701) (lf 1135001675037114412) (lf 82465922514966) (lf 11879702701)) (node (lf 14966972559) (lf 6641602571436743295004) (lf 14966972559) (lf 14966972559)) (node (lf 7583948847) (lf 9150485882748046737466) (lf 7583948847) (lf 7583948847))) (node (node (lf 1216014783430770703) (lf 3359103) (lf 1098953083654029320) (lf 1216014783430770703)) (node (lf 8120639541) (lf 100064014393398) (lf 107759387836452) (lf 8120639541)) (node (lf 990910679573217476) (lf 8043618172535514284062) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 66528440393833) (lf 1157502079175065608) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 963870386419851410) (lf 819738699561877528) (lf 882782500026875916) (lf 963870386419851410)) (node (lf 12819292319) (lf 981902372551442499) (lf 9002956961756329164850) (lf 12819292319)) (node (lf 8255135827) (lf 7600842279266732589100) (lf 8255135827) (lf 8255135827)) (node (lf 1056881) (lf 88520752545812) (lf 1056881) (lf 1056881))) (node (node (lf 161631296618535) (lf 918821190502998046) (lf 8560235084195285319694) (lf 161631296618535)) (node (lf 40136939708425) (lf 7600977371862391160848) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810641) (lf 8855337970971087274030) (lf 1810641) (lf 1810641)) (node (lf 3162407) (lf 115459526115366) (lf 3162407) (lf 3162407)))) (node (node (node (lf 92918464454789) (lf 3162467) (lf 630578717038575624) (lf 92918464454789)) (node (lf 168229171806259) (lf 954858789453594670) (lf 7231925400095752077334) (lf 168229171806259)) (node (lf 16174948559) (lf 7379535384781250838556) (lf 16174948559) (lf 16174948559)) (node (lf 16846332147) (lf 981886981804605498) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361882121) (lf 131952334995523) (lf 8560181037701221892104) (lf 44531361882121)) (node (lf 4228341811) (lf 1116994970222878778) (lf 1108013059601661988) (lf 4228341811)) (node (lf 103367511432038939215052822) (lf 963857190132301854) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854497302812360920) (lf 1157540562082611208) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3959676957) (lf 1134990677303123992) (lf 1107962482066817036) (lf 3959676957)) (node (lf 1515697) (lf 1117024657037197379) (lf 8560235113882099269700) (lf 1515697)) (node (lf 8389369941) (lf 9297969755648862617644) (lf 8389369941) (lf 8389369941)) (node (lf 3449251) (lf 127554154201108) (lf 3449251) (lf 3449251))) (node (node (lf 127555161366664) (lf 86869874860062) (lf 1098960780235292692) (lf 127555161366664)) (node (lf 119310502125705) (lf 711652312464211992) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892515) (lf 9298140893534214635566) (lf 1892515) (lf 1892515)) (node (lf 3162419) (lf 97867340283954) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1171595) (lf 3244399) (lf 74769206771720) (lf 1171595)) (node (lf 93091568025198314593222676) (lf 900818892459933748) (lf 891795196839772182) (lf 93091568025198314593222676)) (node (lf 133605092925651) (lf 9298140883638609985564) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664576213) (lf 9298113888429124780108) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161207443) (lf 819744752043212816) (lf 639588120148426764) (lf 14161207443)) (node (lf 8389107771) (lf 109962102554696) (lf 1126007667169984550) (lf 8389107771)) (node (lf 135804653068439) (lf 9150368779262130241576) (lf 135804653068439) (lf 135804653068439)) (node (lf 138005018534075) (lf 141296639721484) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 990895282853224588) (lf 900809546141335580) (lf 801718802353258510) (lf 990895282853224588)) (node (lf 117111747322053) (lf 6862891436130552741904) (lf 9002956972751445442630) (lf 117111747322053)) (node (lf 1826911) (lf 8855355984270085161004) (lf 1826911) (lf 1826911)) (node (lf 3490065) (lf 141297311383574) (lf 3490065) (lf 3490065))) (node (node (lf 59927477723173) (lf 963862690173468712) (lf 7248068628) (lf 59927477723173)) (node (lf 15772377293) (lf 7896026202248525037592) (lf 15772377293) (lf 15772377293)) (node (lf 62129453998121) (lf 7822320306140008218676) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522881) (lf 1044942876494856260) (lf 3522881) (lf 3522881)))) (node (node (node (lf 112711552868493) (lf 3449251) (lf 9002686722688942260232) (lf 112711552868493)) (node (lf 93696104730989123407757334) (lf 837769597188259894) (lf 108856349081636) (lf 93696104730989123407757334)) (node (lf 64327135158341) (lf 8855211861385427648542) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440148023) (lf 9150666041026793046100) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1252047977422454807) (lf 1116971880478695440) (lf 76973061996556) (lf 1252047977422454807)) (node (lf 16980091037) (lf 981897974504865859) (lf 1108019656671526950) (lf 16980091037)) (node (lf 8120901705) (lf 7896107275837910876200) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792886373586534460) (lf 88520215789582) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1318945) (lf 85770363232284) (lf 801718806245687310) (lf 1318945)) (node (lf 47834058006599) (lf 6862963493724590800912) (lf 1126015363751706706) (lf 47834058006599)) (node (lf 14966972575) (lf 1080958477025542188) (lf 14966972575) (lf 14966972575)) (node (lf 3293467) (lf 141301337702436) (lf 3293467) (lf 3293467))) (node (node (lf 104465417232526) (lf 900814494413422636) (lf 1107993268392067092) (lf 104465417232526)) (node (lf 14027432133) (lf 7379409283991684235292) (lf 14027432133) (lf 14027432133)) (node (lf 9150666052579048063144) (lf 9150512902146787754038) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3539273) (lf 1157552660871446598) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 89070240874628) (lf 3473751) (lf 1157560359734657128) (lf 89070240874628)) (node (lf 11879686313) (lf 810743601377476654) (lf 945838390623109142) (lf 11879686313)) (node (lf 5436465229) (lf 774704906270769180) (lf 5436465229) (lf 5436465229)) (node (lf 201219084238894) (lf 8855355991966666555450) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 113811198713999) (lf 3473791) (lf 7748434226463977652232) (lf 113811198713999)) (node (lf 12416639157) (lf 918836583665786938) (lf 945864778902454308) (lf 12416639157)) (node (lf 1761367) (lf 837756400565698590) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445145505848) (lf 141296371138568) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 48929945346057) (lf 918823944382414872) (lf 8560181039900245147660) (lf 48929945346057)) (node (lf 499761) (lf 1117010363385823299) (lf 9003056040948131495986) (lf 499761)) (node (lf 16846135515) (lf 9297942734051098345516) (lf 16846135515) (lf 16846135515)) (node (lf 3162371) (lf 8657354772) (lf 3162371) (lf 3162371))) (node (node (lf 26940786663461) (lf 954849988058832926) (lf 9224317870850037137422) (lf 26940786663461)) (node (lf 99135164195684672269221896) (lf 5829873772398985314328) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2105561) (lf 7896134300734210031662) (lf 2105561) (lf 2105561)) (node (lf 3309863) (lf 10805411878) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110512261111941) (lf 3309923) (lf 7305541231908302716936) (lf 110512261111941)) (node (lf 133603213631667) (lf 981880382318731310) (lf 801723204292198422) (lf 133603213631667)) (node (lf 14027432081) (lf 9150422815860589019164) (lf 14027432081) (lf 14027432081)) (node (lf 16577880275) (lf 1116994970625966138) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429036952849055752) (lf 734172510832263184) (lf 8560235080896750436360) (lf 82209907429036952849055752)) (node (lf 8254873651) (lf 102263037648954) (lf 882803388063301670) (lf 8254873651)) (node (lf 119311441748119) (lf 981871588641816606) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 1098966828892192776) (lf 2056315) (lf 2056315))) (node (node (lf 155035032076316) (lf 711654507528044572) (lf 801718802353127438) (lf 155035032076316)) (node (lf 2105521) (lf 131949851967555) (lf 9224317900536851087428) (lf 2105521)) (node (lf 8389369885) (lf 819749698637578284) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 141303619682324) (lf 3211529) (lf 3211529))) (node (node (lf 3959808045) (lf 783718698635870248) (lf 107756703219732) (lf 3959808045)) (node (lf 128107668906181) (lf 7822176175558769311768) (lf 128107668906181) (lf 128107668906181)) (node (lf 1089999768121016482) (lf 1080959576537169966) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3309875) (lf 1107983375673507890) (lf 3309875) (lf 3309875)))) (node (node (node (lf 42334217707533) (lf 3408241) (lf 891787497707831304) (lf 42334217707533)) (node (lf 134152768102578) (lf 927840484519862324) (lf 8560235088593331830806) (lf 134152768102578)) (node (lf 133604958691475) (lf 1134992876461064220) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104664461525) (lf 1080976069211586636) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46731190542357) (lf 900799095143686160) (lf 882782497342128140) (lf 46731190542357)) (node (lf 4094009373) (lf 963882481382768716) (lf 1098987168514752550) (lf 4094009373)) (node (lf 9076798002144061571222) (lf 9297969753449839362088) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135045110511911098) (lf 1157532865769537548) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 6375596055) (lf 927831143905607708) (lf 78072573624334) (lf 6375596055)) (node (lf 117111478853765) (lf 6198817656675055681552) (lf 9003056051943247773766) (lf 117111478853765)) (node (lf 6376087583) (lf 9298086849239174463532) (lf 6376087583) (lf 6376087583)) (node (lf 3293461) (lf 1157560354231730198) (lf 3293461) (lf 3293461))) (node (node (lf 12617908397) (lf 1116985077504344104) (lf 891810587452260372) (lf 12617908397)) (node (lf 128657491869900) (lf 7379535382582227583000) (lf 128657491869900) (lf 128657491869900)) (node (lf 1621357445551554600) (lf 1080962875072053300) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3293509) (lf 141300398391364) (lf 3293509) (lf 3293509)))) (node (node (node (lf 6346382602072256233604) (lf 3187075) (lf 882780298319003656) (lf 6346382602072256233604)) (node (lf 1107989974287311026) (lf 927841584031490102) (lf 135247849373732) (lf 1107989974287311026)) (node (lf 102762974726248130400632900) (lf 7379481342685233922078) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1684415537855774774) (lf 9150666042126304673878) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 100615582834835) (lf 734172511369134104) (lf 891789696731234316) (lf 100615582834835)) (node (lf 4228341791) (lf 1117005965339246659) (lf 882803390747803698) (lf 4228341791)) (node (lf 14564384969) (lf 918826691416653864) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609606975676) (lf 882794047180668942) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 270353) (lf 774706001822973982) (lf 7748515294555805351950) (lf 270353)) (node (lf 1468220762757849154) (lf 6715398548333900709904) (lf 1099005860212736104) (lf 1468220762757849154)) (node (lf 778321) (lf 7600878309163263246382) (lf 778321) (lf 778321)) (node (lf 3490077) (lf 134151224066084) (lf 3490077) (lf 3490077))) (node (node (lf 104465417232526) (lf 927836092177694764) (lf 108858899480596) (lf 104465417232526)) (node (lf 14832738445) (lf 7895918118056491204636) (lf 14832738445) (lf 14832738445)) (node (lf 9150666052578913616040) (lf 9150548930943806783542) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3359055) (lf 1157559257941311558) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1122313) (lf 3318163) (lf 141303753916524) (lf 1122313)) (node (lf 16174686377) (lf 837765199141748782) (lf 801723200399786006) (lf 16174686377)) (node (lf 5436448841) (lf 8043564128240474112028) (lf 5436448841) (lf 5436448841)) (node (lf 62129722695729) (lf 9298086856935755857978) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 927828394321764490) (lf 94568939282476) (lf 7305793433487435923464) (lf 927828394321764490)) (node (lf 12416622761) (lf 954865381221621818) (lf 1107994367903711268) (lf 12416622761)) (node (lf 65426781003847) (lf 7600977379558972555294) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554745) (lf 88519813152776) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 84628054252200188107194376) (lf 963859940656201752) (lf 9224263826554996965388) (lf 84628054252200188107194376)) (node (lf 1564857) (lf 117656200593475) (lf 9076897060438632464434) (lf 1564857)) (node (lf 16846119123) (lf 7379508371979579588652) (lf 16846119123) (lf 16846119123)) (node (lf 3227907) (lf 107756703195156) (lf 3227907) (lf 3227907))) (node (node (lf 57727112241161) (lf 981871586225709086) (lf 82465788182548) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 8043483061248158040088) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9445732885817342951584) (lf 927837189206294574) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3506473) (lf 137449758998566) (lf 3506473) (lf 3506473)))) (node (node (node (lf 110512261243017) (lf 3342697) (lf 639585915219591176) (lf 110512261243017)) (node (lf 8929061901273685835922) (lf 1116988373153112110) (lf 7748515298953851863062) (lf 8929061901273685835922)) (node (lf 8855378520966094717072) (lf 900805695837372444) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16309182643) (lf 927851482857455688) (lf 16309182643) (lf 16309182643))) (node (node (lf 114908697059465) (lf 756694357259911184) (lf 9224317867551502254088) (lf 114908697059465)) (node (lf 1126004373065261234) (lf 954873083104755784) (lf 97863783039014) (lf 1126004373065261234)) (node (lf 122609976631495) (lf 6862963506918730334248) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243499579) (lf 725157614727577612) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1286173) (lf 783715955829489692) (lf 1044913185855012878) (lf 1286173)) (node (lf 581699) (lf 138549404876924) (lf 1098986069003436100) (lf 581699)) (node (lf 14832853149) (lf 7822257251347178405932) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 141304022384660) (lf 3293453) (lf 3293453))) (node (node (lf 19998916654) (lf 837761900606865448) (lf 7248052244) (lf 19998916654)) (node (lf 128107668906121) (lf 7822194189957278826520) (lf 128107668906121) (lf 128107668906121)) (node (lf 134155989721284) (lf 7822239241346715402292) (lf 134155989721284) (lf 134155989721284)) (node (lf 3359031) (lf 891820483057057825) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1207006484530069517) (lf 3178869) (lf 1107960283042840584) (lf 1207006484530069517)) (node (lf 31339772796967) (lf 1080962877555081268) (lf 1044917584170647574) (lf 31339772796967)) (node (lf 133605361344659) (lf 7895963155152276619294) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298276040563618513076) (lf 9150548944137946316878) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1243039680132481045) (lf 927820693310562320) (lf 7305586270103599759372) (lf 1243039680132481045)) (node (lf 12685107373) (lf 1080976068271767619) (lf 1098993765584617510) (lf 12685107373)) (node (lf 1777753) (lf 8855256902879259574312) (lf 1777753) (lf 1777753)) (node (lf 68727732084845) (lf 1157540562351046668) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 52231030431767) (lf 963856087936163868) (lf 891790796242862094) (lf 52231030431767)) (node (lf 125907840311429) (lf 7526983229984559317008) (lf 1126008766681940038) (lf 125907840311429)) (node (lf 8523604047) (lf 8855401020266358947884) (lf 8523604047) (lf 8523604047)) (node (lf 3375385) (lf 17247289380) (lf 3375385) (lf 3375385))) (node (node (lf 103365905588364) (lf 92367432998952) (lf 1098976173398310932) (lf 103365905588364)) (node (lf 128657491869834) (lf 8855401009271242670104) (lf 128657491869834) (lf 128657491869834)) (node (lf 136905372803301) (lf 9150422830154240180278) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227975) (lf 1157560357318737988) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7527046286980775231620) (lf 3342715) (lf 1098953083654012936) (lf 7527046286980775231620)) (node (lf 1107989974220161174) (lf 963870381587324982) (lf 1044932977064558628) (lf 1107989974220161174)) (node (lf 119311307530437) (lf 6715425577628246376478) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805189939383) (lf 1080983765792981082) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118209782161559) (lf 756694357796782104) (lf 7305712370893166362636) (lf 118209782161559)) (node (lf 8523341879) (lf 113258154016835) (lf 7748524321546269409330) (lf 8523341879)) (node (lf 16711885013) (lf 9150666016837537234984) (lf 16711885013) (lf 16711885013)) (node (lf 8523833463) (lf 1044923633766301710) (lf 8523833463) (lf 8523833463))) (node (node (lf 1319057) (lf 810734798842003486) (lf 9076680867865308987406) (lf 1319057)) (node (lf 127008023109831) (lf 7600842263873569800208) (lf 127008023109831) (lf 127008023109831)) (node (lf 729121) (lf 7527109347266800336942) (lf 729121) (lf 729121)) (node (lf 3490079) (lf 137449758998564) (lf 3490079) (lf 3490079))) (node (node (lf 3288719401) (lf 963864889196724268) (lf 1044950569250865172) (lf 3288719401)) (node (lf 1695823) (lf 9297870667660967264284) (lf 1695823) (lf 1695823)) (node (lf 62129722466349) (lf 9150666024534118629430) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162451) (lf 1044950573076250706) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 40134926082057) (lf 3473761) (lf 1157562559563251828) (lf 40134926082057)) (node (lf 32439284441139) (lf 918829992434565166) (lf 1044917583901671446) (lf 32439284441139)) (node (lf 5436416017) (lf 7379508363183486566428) (lf 5436416017) (lf 5436416017)) (node (lf 140753663492272) (lf 8855401027962940342330) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 9346855575561) (lf 102265520676922) (lf 9002893888271801679880) (lf 9346855575561)) (node (lf 16711622825) (lf 981886979388497978) (lf 1098993765584617508) (lf 16711622825)) (node (lf 65426780905495) (lf 927828393113272350) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641238745) (lf 1157532865501102088) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 972865490711134344) (lf 1080947480969371672) (lf 9224317869750525509644) (lf 972865490711134344)) (node (lf 1548473) (lf 1135026961187029059) (lf 891820485607211076) (lf 1548473)) (node (lf 6241869901) (lf 7896017206044386557996) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 108862456250388) (lf 3318163) (lf 3318163))) (node (node (lf 89464347826477860678582280) (lf 1116979577060089886) (lf 891795194289242132) (lf 89464347826477860678582280)) (node (lf 110514274869385) (lf 6862900447727854010392) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990885) (lf 8855401021365870575662) (lf 1990885) (lf 1990885)) (node (lf 3260715) (lf 891810593559330866) (lf 3260715) (lf 3260715)))) (node (node (node (lf 900812294652502148) (lf 3309933) (lf 8559928836122088685576) (lf 900812294652502148)) (node (lf 64324987412517) (lf 95665967882286) (lf 9076680872263355498518) (lf 64324987412517)) (node (lf 1522263958689046594) (lf 918820094346887196) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 66528305913909) (lf 1080973870188331080) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7674638256168252850316) (lf 783715955024183312) (lf 639588115316588556) (lf 7674638256168252850316)) (node (lf 137451705688242) (lf 1117002669690388552) (lf 1044942872669356070) (lf 137451705688242)) (node (lf 118211661586583) (lf 7600842277067709333544) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067229403) (lf 1157507577001721868) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 85837127663781805736230924) (lf 819744752848519196) (lf 7231799294908138962958) (lf 85837127663781805736230924)) (node (lf 11953868503918762827842) (lf 7600743184681767469072) (lf 9224471022924181962820) (lf 11953868503918762827842)) (node (lf 16980353229) (lf 9297996777246626889772) (lf 16980353229) (lf 16980353229)) (node (lf 3375377) (lf 891801246972297238) (lf 3375377) (lf 3375377))) (node (node (lf 3020201997) (lf 918826693899681832) (lf 107756703236116) (lf 3020201997)) (node (lf 8560262142083443753096) (lf 7895990173451506008088) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 135255501365446) (lf 7379535397975390371892) (lf 135255501365446) (lf 135255501365446)) (node (lf 3408193) (lf 945863679390810145) (lf 3408193) (lf 3408193)))) (node (node (node (lf 95117487743109) (lf 3277175) (lf 7231799291609604079624) (lf 95117487743109)) (node (lf 65424633258023) (lf 1135006073083625524) (lf 1107967979624955926) (lf 65424633258023)) (node (lf 1089990970819895442) (lf 6641602572536254922782) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9298276040562678857908) (lf 9298239990318203011150) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 47830836387863) (lf 981863889644314640) (lf 882782497342259212) (lf 47830836387863)) (node (lf 12685058205) (lf 112161125810252) (lf 1108013059601661990) (lf 12685058205)) (node (lf 5973401625) (lf 8043618178033072422952) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658419804) (lf 1157559254048997388) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 999887088878010510) (lf 1116978477548462108) (lf 1098956382188912654) (lf 999887088878010510)) (node (lf 1026932878649892996) (lf 7600815242275805528080) (lf 9076843034835289964626) (lf 1026932878649892996)) (node (lf 14967070927) (lf 9298140892434703007788) (lf 14967070927) (lf 14967070927)) (node (lf 3490073) (lf 141300398063652) (lf 3490073) (lf 3490073))) (node (node (lf 3154436111) (lf 810742495423397932) (lf 945863679390810132) (lf 3154436111)) (node (lf 12249124504285802504260) (lf 6346391615862070296604) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 136905372803241) (lf 9150485880549023481910) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408201) (lf 945864784204152902) (lf 3408201) (lf 3408201)))) (node (node (node (lf 43432789811215) (lf 3441021) (lf 891787497707978760) (lf 43432789811215)) (node (lf 3825655833) (lf 1116992774085738550) (lf 1125997771565187108) (lf 3825655833)) (node (lf 134704470319301) (lf 7600878300367170224158) (lf 134704470319301) (lf 134704470319301)) (node (lf 9150697582724241866934) (lf 1135039055949430896) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 819742003801809042) (lf 783709902542848024) (lf 9224173754562449391628) (lf 819742003801809042)) (node (lf 12819325111) (lf 1080980466318344259) (lf 9076689894855773044786) (lf 12819325111)) (node (lf 16711884953) (lf 1134999473530830888) (lf 16711884953) (lf 16711884953)) (node (lf 2105473) (lf 1157559254183215118) (lf 2105473) (lf 2105473))) (node (node (lf 160531650773029) (lf 837756396606275614) (lf 891790798793261070) (lf 160531650773029)) (node (lf 126458200129735) (lf 819734305474789392) (lf 126458200129735) (lf 126458200129735)) (node (lf 1827025) (lf 9150422825756193669166) (lf 1827025) (lf 1827025)) (node (lf 3227941) (lf 107762944606246) (lf 3227941) (lf 3227941))) (node (node (lf 7583703085) (lf 1080958479508570156) (lf 1099005860212703252) (lf 7583703085)) (node (lf 14027448463) (lf 6862945485923151052828) (lf 14027448463) (lf 14027448463)) (node (lf 1639371844329504812) (lf 1135007170112225334) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3342675) (lf 1098993768604794962) (lf 3342675) (lf 3342675)))))))
set_option maxRecDepth 524288 in
private def p40972 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd8a311c70d0862188a767cecb1d9e0ccaa3ec5810b060ccaa3dc70d0c4551e6298853306c551de5d0807d17794df63df8312992316649be81b298df184c30646818d02020403f8c6e8d03324403e8d848cfb19f42d28680a8eb09748e554738c5a19e29f6c72d10491d4e9f68752a8e31c9c432546f8af21da443e881aa8db05cc2a0946b80da0512a34c57908e2519e40d946590fa200a410c72b104215e2443c889110d518e43887528f6721f43d9546189f61aaa3b1c85d0ec53d7e7af8f5d0665517e2d98360a8bb178c3564ec19d863b04199545b841e0b740e64f779eee3de419954598bc61952a2bc13f048e1dac3dac8670f69515631685ae823b05d408e545389ea51462158347077d3c467868f1106652e660b881751731513e17f82b4a89b1d94a25c8490f3d512631a85ae824705d4091544786020aea0aec17106060572a22c08728871e2c24ac85d0e75124624a84910af1510606491b2a87f21f43b4543d90fa213aa1dc85d10e550e61ce8378a86f18c42d7480b9112202a3f7c8890fdd50d62fe94338f3220e64378838a8634e4c0c3542f897a19faa16c78d0eab21243aa4e5f8e1a1c2473286051cbd363638493a31b1950ae2c4858106620c7428c80c702c150a62c4858101921462a13c32f063a07a2a12c5930b12003c009942380220fd2671c32f064a338600a81d699bb1c343858ce319ba170c6705407a80e0daaa10c8170fb11c8e3c884430e461ffaa0fc1df036d50769e78786a7d3010c9f44e6f8e1a1c2c737541b8e461e8aa0cc7230f2150563c8836f28271c8c3ed47158e2a0cdc3ea836ea6e30ce49b8473990e21ce29f2d3e503154f7612f93dd27a9501e3ec88170f1d4ffe009800e9bef1c3438585c70b9237da9dcc339277139be2e385c91cdd4ee624b937186de110c6cec7d510e21fe2363c709064a0c742f886c70d9e1b2431a82b499730d1438dc7cb0e221c3e38780008d8f17c438485170e361b1c2cf8cb90d9536663ce817f0e321dfa3c2c7230f0932e615293ff1f8a0cd49b8938c905b4dfc0d846c78e36505436385890a2e14042f8870b0b1e0cbc195831d03d220b4313862d0c6a12147d8826f1f463eac7ce81e108ce501c6ce86651b311c6ea0a86c70a2e14042f8832f063a32e4a0981e90e3620b63848325063a1b2c2d7817905691c6e19c870b06560c7431686351f6209bc2cc81e1105a501c38d87fb2772110aa09c5f10a2e1b1ca0a8cb90e12167ca094cb98e1a0cbc19583251f4605e431a85af0b663d9c0d281cf1ff23ff40ca81c10c2632e2a0ac5170be21c24197831d0b4a1b2c15281e9282a07849b9879d0e3220ac7fe9419274e3fe2a0cc5bb27020cdc7f15417802a0fb41b154158be21c242d29413a7fe1b2aa08c1cf00ed110619c8440a81f060c9e78798a7ff0ce41529380a7fb4ebc3fb53f98be24fe29ccc0012732060a9fcc5a527f11d2e437874a8d8f17c43848325063a087436385a527e94fae09c81329d4f0ce431e863b044a4fc42204dfb902e1ff253bc8490ff51b1e28b821d0b02163c195831d27fa167c313862d0d8e09bc6fd90052002097c75384cb14ee4faa753d00504be087418e832b04de0cbc753840503de3bd40f282ad1ad93a9e802825f043a0c74195826f0e1a1c2c1be83831d4e3f1419a93ff0d0e3fe42f3818d03121e1c3c4886f0e2a1f2c3d483430c7e088a9ffc70d0e1637f46fb86031bcd3a9e385832f06560e7c1ce8ea71ff206ac343819719b137ee6fd901d06724fae15693ea9bf74ffc10e831d065609bc6fd540d83c206ca6fdc5011bf61c6ca05c82d28130ce42cc4dfb86721c2c38487ad0ff6088c6fd8440a80f0ce438581e10b3235d46b9882d0cc61c6c3fd8442a80b0ab49e053ff84be407419c850127fe500e22094018ff61c6c9e953ff88d63cca9fec21d27f717c49fcc70927ef0c9418e93f5856a1b2a9f9c3390886089c9f8c7fd102e1eba9f7c1e5031529de385833915022a1c53b866320094fb643887a8a7d7097c9e0c5992782089a9f4c015001d4f9e385832b063a19e433d84c104d937ee31f86411bf54f963c487150f52089a9f1c0d11e5d4f862cd870d0e16164c2c785bb077617ba9efc13901b1088611093dd83164f6e9ba87a8a7b31c543c48188a7af09747a753d584be089a9e9c82d0b314f463d393cf90de1dea9e6d3c7278216629e5c70b27931c2419583250492195a9e3c23f04494f1612093c38b3208949e0c82d277f21243d6471790ba1c5a9ded37f03694eee0218098a773199c9dbc6691b61398e3338e62a74f184c9db53a38e1a1c249d393a2a76f1c345198598a76b1e6c38a8789030d33de386870b19fa33dc3028cc6a76708dc9d8c25503154ebe43787caa75b1c2c25e8678a757010c0588098a753032411b53a78e1a1c242fb85f91b594e960c59393a7261e229d1cd0f0be634329d0c599105e1c7638f871d00014e7e062800ea73b06049cdc00127331dec437870e80b304e402c53978086003a9cac7d527271c54389c71300014e462cc836f105320a49c7c8710fa94e362cc937d036d4e2e42e879ca6f34de40db53898e324e1e4158598a70b19e413584cca70717dc2fc8e74a7034dcc9bfc59926fb1e749bdc85d10554de60c593778f364dd64388788a6e707840db537183c23e2221ec3390879) (ReplayFast.packedGroup 6 0x338c76f8d2f0e2217d4804480386c2517c2da900a861f1c246ff870b1bfa37ac31d870d1bf2055c6f085c30b2616241958325061e378c1fa804910061c4480a85f51a5e019c0368b7f184a532c14394ae900716242c987091bfe1c346fc81571bc20c3c6f183f5009201143858dfd0b862a142c7833106560c9480485f51a5e019c035806d16fe3094a65828d050e2f346de800f0242031412447118e1a1c2c38485b10caa16942f2430f8be60cf47e741578e1637f43868df90e1237fc2c9858f02ae005c3888de30be60c3c6f5863b202a1f2c1df8fcf0b6219543148ffd08d23caa3e5c70b0e120cac19285b50cbe19543158248861f164c0ab80170b1e336c1de85c10f960cec3868df90e22378c20c87091bfe17cc295870b1bfa1bfc1958325100601241f287e90fd61c94394884f1102186418786e70c7252de31e94ae99b71f2c3868df90e1237fc3888de30be6055c00b870b1bfa0cbc195839d201217140d58cda90071c446f18157002e164c198832f0186531c5bf47cb82ae005c2c7859307761c346fc87091bfe1c446f185f30b120cc41958f2b024a121c5e6810b1e8e031c25f81028e23055c00b870d0e16164c2c785890f961c441a383bf27c2179c2d8848c8e231c346fc87cb19b6055c00b87091bfe163c198832b0e2217d4a5c8d2e8e231c246ff870b1bfa37ac31d870d1bf21f2c66d85c507b2402480a85b10e211f2e0ab80170b26163c2c4833106560c9440187cb0b820efc1a38deb1e5604945e680cf29851f2e40194b7202a0f6480485db299a1c461c18a870e161c242c785810cbe195411c86250c5218ac80b8ffd1f52088c3d387110f960d047e7839d1fd6132c24b8df0a99b200c80485db0baa52dc80a8157002e2a142c7858906620cac1a394831e5604942438bcd0c52042c2d78f4707865272a5bc70b1bfa1c246ff858f0b1218e431d8deb068e1232401c157002e1c346fc87091bfe164c2c785890bea535c69794b516fe200c1fa83bf009201b42e08c25299637aca5b94cf28d552de0ab80170e1637f42c78331065613aca5b546b8e1237fc297870d1bf21084102816f0e1637f437f833128d5532e3848dff0a5e1c346fc8421040a05bc3858dfd0dfe0cc431d84e328d71a4443287270e862074055857902a601eca498c8490071c346fc87091bfe17d469794d702ae005c3858dfd0dfe163c2c4833106560c9419d83471bd618ec27185272996170434888630e4a200c23a8125179a033ca3554cb82ae005c6f4c32f065606b20abc70b1bfa1c346fc832f065637a42e085c519b6055c0d643e38e4a1fa41f154c78e1a37e43848dff0be63b6c02694ca82af1c346fc870b1bfa37a42e28cdb006a2dfc01b8bcd29a653340ab94c7299234bc02594cba9523092a64c32f064a075aa63c7091bfe1c346fc832f064a3b6c2fa81cd1a5d055e3868df908421c2c6fe84eb02da16241988325009202bc3a187450e4e1ca43ad87c3103e04540ab94c3828630920abc0db0e1237fc37f858106620c7429782d30af20c4c0ab8161190937a63858dfd0e1a37e43848dff150a164c2c785891bd217d42f98d2f1bc6535ca6894c907ea0114024806700da2dfc612816f040a14bc16994c30e821c943b4813f298e121c26e84eb1be22f3422494252995535e3858dfd0b1e0cc4195828d29a652daa68c70b1bfa37ac27187091bfe18ec3868df91bd217cc6f185f51a5e1bfc19783250d222194393874329ae52d45bf820529a1535e3858dfd1bd6138c3848dff0c761bfc34888650e4e1d0c3868df91bd217cc6f185f51a5e0cbc19294cd29a3075ca61c04900ce2dfc0b794c29bd31c2c6fe870d1bf21c246ff86ff1d5a40241d483b3299a37a4428872710ca534ca688deb0c76138c34854d18e1637f475694d320120ea41d98fcf1fd60e0c543846329a213741b6834329ab4ebc3e954d385160a3466d803717995346756900907520ecc3868df9299a37a4428872710ca1c2c6fe86ff0b1e162434894cf8c7212326f4c70d1bf21bfc2c985890b02186420c84130842378c6f48b7f07ea02c420554cd8406081466d803516fd532e2c7833106560492a64c70d1bf21c246ff83471bc617cc75683b32011531e3858dfd0e1a37e43848dff0dfe164c2c7858906620c9424681430c72309434894bf027221942fa85f30e4e34bc6f1874307ea019c5bf94c5840a530e21080aea9830b34373546ba8d63092a5fc2d30a5e1a4437394bd90c652ee43e887aa97352d45bf8019296f04945e654b58b260cc41978067018552ce3c194b1902e1f3aa57c2531b7952b63968760a957407c1578faa8e371c6c1a054a79db606fc7b64edf9dbe52a4a538c24a95316241988325028d529e09c8f2ea94b0c9418e86c705714ea62d0859f2751528e0f08f90a7e70abc9f954a1a802110aa4fc5930b1e005400883bea8271e44a09836ca7cb09749f2549d897e0e02a4dc243030552661818162a92f1c1426e85490af15256189868f28e21f02a41c42b290551bea37813e9beb16042054ddb8cce198c6128ddb025637d2a49c31d0b02058aa33c57928ce11d2a48c5790dfa221c40c548f85be52360b98142a91705cc16c82ff06655226193831703cd521e040807f1735521610381d2a9070d1c1dd548189ea1222a3fc4250abe51e42cb83c109ea)) (q (ReplayFast.packedGroup 6 0x16c42da81a5090e00e4226844901924f9c05886c902860ae4738826d1bb63c026e5c7090e1a39fc3858e7d1b9e18f45ed85930b1e0cbc19581a319f6372ca7686591d4e195c2d8834d077d3a9e386858f0b020cac18e86250c5209d42678ea6a9df1c342c0833106560c9418e82490456055c0b080dd196153b67c98f7103263ac238fc70d01da2f6c3848e7f0e1639f42c9858f0b120cbc1958325002200540d18dcb293e0eec2dd85e70b6212341298e6b0e3e373aa75d4e50e1a1604198831d00f605940a58cb0a9d316cc2f254e781920932a72d4271e721c340f08daea9c705b408b80af29c31d6c43387429d4f39c4070815681db5374a7080db0e1a1c2473f870b1cfa1bfc07694af01e203bc06280c71962312c73881570cfa1374333828105ea40147d88129024e3a9c716868d294a21b4133872d0f715386a6f870d165a2e223dbc8890f6d537e2c783310656004409254dd86620cac2c78120a9b71c342c48331064a0f240238e77028a524c62581291961536643594d790461d7a7c0cf8129a20e14a69c1e11f1953460f08f849f0307847c054cf808e003a741c5c71d0553366c58d9706ce368aa65c0f70245531e17a8312a9830b4c09f4f6d8c7a53026fec2870d2136f66fe8dbd1f7a0e247e44e9f8e1a3a7c2e18f6c9d3f1c3474f8e3ea9871dcc40c54bf8eb6219c40e47298e521d123b9c8890ee51da608b8769027d216e438885aa9730ac49e054b58e161c2431286790cf6195c2478255047210fca59d3f1044552a67a38fa906560c741389017287b09840ab53e399b61e726fecdbd071637f2727cfeb1ffa125c80b479d8e1a1c243ce8e4f1cfd4f5e2d486549edb172467d4d4b99fe170c6a54e9f8b8a33b2741c01d1d55394e38587091d02199c7394e4f8bee35aa3cec70d0f3937f61c38fe69b971c3438585ed1cfa2f6c67d8e3f0b92352e00f8eaa987f3ec49eb8f948f3b17cc2fc8d668e3f18f49f1405d8e1a393c3848e5500ba17d438f405d80ba3ea47b6805f1b9608f4795405f86560c94124405d9eda01743ce8ae10e161c2402f8e9f202a16c431586570caa08e42318c3f031a352c7e78df987660d7a6a5c3452966060261fc79d00be4f8474f90150b621c2c31587090caa017456f870d0b1e16242f683b317ab121c0648b89808a003a02fd3e100ba1624198832519b652d202ec79d0e1239543868e4f0e161624198832f064a017402f81d71a9617d476d8ead028e30fc0258b890f9f009c01485ec80bf01743ce85c10e16394c3848e550e1a393c37f858f06620cac02480111d3e3ab474181250bea2f546a584eb051a017c3488b8910da081421080af03971cb43a4405d8f3a17043858e530e1239543868e4f0dfe163c198832b064a005c9f0812517aa13ac14681cb1712017c02e8d4b187e17d479594bf019a18e46fe41cb8e16394c198832b002e163c9f0812517aa0a34275801500921e746fc85c115c21c2472a870d1c9e0814210801b03961c7e66d8d4a83971bfc2fa81cb0c323f3c42883410e4e1f3c432871f0d221e0c31e8180a7c30cbc3848e550e1a393c19281d71a9638ce2fa94a69bf3005c2c9858f06620cbc1958e33018637e2719c70b1ca60a2c0c680170f3a17043848e550e1a393c37f858f06620cac1928015024a4f845ea85e709d600642d88b8904a6017c02e8dcb1a9630fc31e85f5297d33be0a58ef88f3b336c3858e530e1239543868e4f065e0cac6a585f52012170c2e28e3319de06b401a802f1712378461f94a9008a01ca38cc7190f3a06d23d2c70b0e12163c2c486570cb218a424341cb83fe17d416881cb0c3250f43d254b5828652d2a5bc0c9001d52d62c98331065e01e403b80430181515e0b59456a95f0cc42c48325028551ae2c98331065e00d40614edf8d96404a751c4dd0d2137e65c480191bf13a7e3858e530e12395419583250c7218f46fec2531b951da63b4887d0eb137e60928bd49bd70cac192863904a5378e00881d69bc304dc0dc85f5009601e476d45ef8e1a1c2c2f380370bc917b62f7859b0bd936f67518e9f070a3aaa3f1c691072e21a432fc8530fc5196632f859f0cb1308e06880cf184534be008800e984b004c0d64b7f865e0cac0d241578e1a37e43858dfd0e1237fc0ab8d2f0bea36f4a359014861f0cac192825282af36f43858dfd0e1237fc1958325296e1c2c6fe830f179a0a346de870d1bf2055c6f085c309ce10743848dff0dfe164c2c490150d2217cc4348de30e521f8c5bf8397184a0cec1fa4b7f861e2f340ab8de1002e006ca5a8b7e861f1c346fc87091bfe36f4a5790150be6378c6f5830f150a163c2c4833106561234244812119c6031c007805b1dbd52be6de870b1bfa1c246ff946b86560c94a5b4deb9b7a1c346fc870b1bfa1c246ff832b064a34bc2fa94b7202936f63868df90e1637f40ab8de10b8610743848dff0dfe162419883250c72336c69781ff0bea0b4430c884f0e4a21ec373852f2985336e1978325039d3096024870d1bf21c2c6fe81571bc2170c273841d0dfe0a3434888650e4e336c0b68743184a018c5bf8205015d336e024870d1bf21c2c6fe81571bc2170c27387091bfe1bfca5f946b0be62dfc0338de29007163c198832b273e0482187c70d1bf21c2c6fe81571bc2170c3848dff1bd618ec1878803002a) (q (ReplayFast.packedGroup 6 0x3be192832f039a05e42c48331028a160428c9429001e38c402e80ef0f3a37ac6074e318b2616241fa83571b9538b6192832f039a02443848e3098370c940488709065e306c0e68e2d1c6338c47198d409c5b0c9419781cd0b120cc40a280910e1238b473c8e331ac138b6192832f039a1c24195831d0256313c60786b51dc206fc7bb4c1b8e12189c366477985660ab47da472d8e5a1de25bdc0470b120c9419881450b260cbc18e80bf29922e2c1e281ed16f616241928331028a02443848c1b189e17d46074c1b8662164c19780bf01221c2460d85f5171a36cc732804b01023ae260dc0911aa2181c6884b7b865e0c740f68593066202fc76d8efd03c62dec60d804b1a212e2e02e879d171537ae76d81391e553396048870b1c5e17146724caf8256049c6574cb19962306a6e7c2b30369359e09c8f10996336a40958d8298970acc6c14b8b865e0c9476d81d316db1efc5a6805116d91efe026804f181d03b67c6900f04be3e92048c70d0b120cc419280ed0122051c6254775873e00ea395c79d1db503c6195831d04d9024604880db0e1a1604198831d02c232c407881291ced1c9e11482b881e31c3418e85810122036c198816119620c940a781271c5a1c9c735872b17b6033c07886af05751cae04880db29b91c9e386831d0b02024406d833102c232c40938e2d0b1e0cac393812117b51c9e386831d0b02024406d833102c232c43848e7f0e1639f437f858f0b1213ac14680df01ba39c40ab8445099e146433086af07b618f46e7822900bd0f6e169852f0dc652f434640f18e121c3473f82d30a5e05ac076870b1cfa1bfc2c98331065e18ec27186e310f621fc44187250e4e1cac3ac881b100a1dbc2bc847529820f6c9f083c11cc210542088b8b1c7e030ca358033002e33ec5ed828b022d03be192832f039a01743ce94a681430c9418e85f105750246076870d065e0cac192831d03ae359c04880a103823b02050c0910e1a03b4192832f03ae0282048c70d01221c9443d87091cfe0b4c297870b1cfa1bfc7b686e71bd6373a051c4c104d619f2050c1c51acd0246386816b01da1c2c73e859306620cbc3ac88630142373c0488bdb09d60a3408a801701862e2c00c8cfb0dfe0cbc195832504a606b431c85c10d2102462c7833106560484076870b0e1a39f42c98331065e02445c580c327ce00c4019877481231c2c3868e7d014639c40508dcf01e202441458e8719f5024638680a11b9e028c73887bf02d61c243868e7f05a61bfc431870b1cfa137407883131036163c198832b064a049404894a504a618e4348409186561c2c3868e7d09ba2cb437f83250122003c40180ef049a18e434640918e161c3473e84dd0e1239fc297816b01da1bfc0488cb10aaa536c2bc40918e1a160419880f302ae0bac1798e2d1b5e0244a4c4e8786620cac2c78125002e1c2c3868e7d09ba206c3a087091cfe14bc0b586ff006e38fc20f8579015a155403d94931961028e38687bf0e1239fc169816b0e1639f437f80f501ee32c40ab828105ea0c4c38680a11b9e03b43858e7d0b1e0cc41958125014603c45c5803127ce1dd62f6830d9e5204e476c40f181da1c3410081fd19f6516c6b340a38e1a00cc01b8b8b040233ea050c7bf0eea1d64384870d1cfe0b4c0b580ed0e1639f437f859306620cbc1438ea717b603c42b684dd09ce39c471f94dd01ea03dc658815705ea0c4c0ac807b017e2e2c051870d0b1e0cac1868201014233ec0ac8037196203d409140a38e1a1c2c73e80f109ce38fc26e8e710ada1d647538bdb050e1efc3ba87091cfe0b4c0b580ed0dfe3afc07a80f71962055c17a831302b208040518cfb006e3a1a078c70d0e1639f43ac8ea717b60a1c3848e7f0c7a218c3a0816b165a1bfc2c7833106561a3434881250242005ca5280ef001e03c49f38b8b29ca531c05754e581da536e20d94db27c1531e076870d065e0c940fe81cd1acd4f9e01880331d3d03c609c80f081df1c2c38680ef1cf903c6385870d1cfa0a1c3848e7f0c7a1bfc431868d0d221d647538bdb0b1e0cc41958125024252949f380ef81e203bc738866702ad5296016802b1d3d4f9e3868b2d001e03b4a6d805d19b61e747954ea7850e05ac27580cd0225376e318867a8ed305b43b44dcb8e161c2423f86290ca9308e18981150f821d6e433875a8e3f1604198831d018a05820cdc4870cb103ee3e0831281f30cc4021949281db1c34596870b1cfa1c7c6e58045001e03140768cb101f203ec0ab8e710cfa199c7ca8fb10d8e529481182b11c5903b6384870d1cfe0c946e5871f165a011400785890662050c62582d301da2f6c6118639018a036c3858e7d051a13ac0b686ff065e0cac18e8ddb0e4a1d643df8863022a1a4434680170b8219840d5826f19f6055c0cd94c69bb71c243868e7f064a372c38f8b2d008a003c2c483310286312c169852f01da2f6c6118639018e1bfc2c0887b0dc604a435785191ced308e384870d1cfe1c2c73e858f0b120cc41958325018a031c12684890286373c7358c230c7a3cba6e5c70d01da2f6ca728045165a1c7c00787091cfe1c2c73e858906620c94a778dcf0c7a372c79780cd0286312a6e5c0ed29ca1c345ed94eb008a2cb438f800f29de372c3858e7d0e12163c2c48331065e0cac192831d0cb23a9c32b859b0b3a) (ReplayFast.packedGroup 6 0x104c02f862b0caa121c2228e790a9615e40a18523189d017e735805f0f491246017868b0b7603e41ce80ef0e120cc4195858f024a2f747358b370e161624248862b17aa1952345c0f90e120cc4195858f024a2f7401785930b020c741dd8c0f099a38b4315849d0c2f1b7c3df449d8e1616e433c44918552189433c42a98e120cac18e8dea81f31c2c195802f0e1a0cbc0d185ec805f0cc42c4832502861c243858e8101220cc42c9858f065e0cac248802f024a0efc6a5402f89221c241548dd1189e05ac31c870b1d022cdc04886ff0b26163c2c4832b063a005c30b828d09d612742e185c51c8633fc1dc802f006a03bc5c68049040a1084a7180af019e1d1c3a28e6d1046214c243886b0eba1a3408a866101b61a2c00780f9196603743dfc2751bfd1e7673287958c0e36ca345c32b064a0324124449d8e121c2c740861709d60a3400b8491189e05ac31c8b370dfe0cc42c0831d1e52127434880cf10d639b4411875f022a036c34580110f2a003c22681611cf204a465947958e1203e40218cef19651a2e384830d861a313a30bc01709221c24627816b0c721c2c74080910dfe0cc42c9858f06562f740908617077200cc01b80ef171a33fc02482050842171414580af093a1d1c25f88231ce621ac751461786620cac2c7870917ba048400b8491189e18e43858e81166e024437f8e43083a170c273849d018e185c67f820305161a44432886910ce214c42887950c32068466d8d6b0f3a072472a8ed9008a509230bc70917ba2cdc015800f008a0c3224ec7090b1e16242438e531cd912463848c4f02d618e43858e8101221bfc19d84911c8610742e184e71e52127400b86b9072e0c44145828d0fc233fc5ee886700621d0c5c68139015d127604887090e163a042e183310b1e0cbc19581251d562f7400f81ad19fd124619d8709189e18e43858e8101221bfc19885930b1e0cac2488125077a2f74077828d09d601241f68e55083214b46f48cff0b8a1a44431887d0fd20f82248c7090e163a04248828b051a33fc01b8bdc89230e7c00b8c0f0c721c243858e8101221bfc2c785810d162f7427584910b8a33fc01a8b8d040a10843df868d0cc2132c739849d1caa0d1c73680cf1e4a185c790449d82d614b402680af0e921d143e48853104a1d742bc849d02291efe0488421040a1c243858e8109d605ac432886b10ce208c3a1875f015e045c02680cf1caa0d1c73644918e121c2c740868b17ba13ac1cf8017181e05ac31c80910dfe163c2c08f291ff21a44067886510d639b44338823068e20743af8e55022a106429680db09221334739468b873e005c607816b1cd618e4384870b1d02024437f8033006e2e3467f8205084217147fc8fe70c2e403c345862510ca195443383470e86395402680ae8c2f1c242c785810cc2125c2658e7285531c246278e6b0c721c2c74080910dfe0cc42c7832b04720a1c3d2833b05522f7409280170d72185c72146b9883a170c27387e28c2f39ac3d283310656163c09280130e121c2c32c8c4f068e00cc72a8b8d009a336c03c872a855339ac38587090472195c31286270c561e94607865905963a04143816b1672024437f84eb019a3ca478a8f370b86390c1a38e550f7e3cac06d8617022616643af882b104621743e2887306260aa435c4e6b8e1239ac738ccdb1ad537ae1388dea9cd71c2473586531ba216c42da83310b120c9473e81431ce139f6384870b1d02164c2c7832f065606b41df8cff1d3e39fa738ce7d0b6239c40dc804500de1c246278e6b0ca637443858e8101223a1c72185c31ed63ca40bd80cd19fe00c45ee4e6b8b6239f47388e6a9d0f16c473e8e710e121c2c7408091006a39ac67f86530b8a374473fc17b1ed539f62da8c1b8e120cc42c483252992306c0a38d6b1caa1cac0288c4e9ce31c243858e8101220cbc195949f29be00446a5ce4317ba06b46a54e6b9cd60c9419587090e16196412480c90b6216d47408b370122164c2c78cdb001e35ac73883b91c86170c73bcf6b03824022738c04501dd39ae2d885b50e121c2c74080910b26163c2c484871cda394c2e185c51c8633fc1dc83bf006e00d400b8bdd171a081404884210e121c2c740828d09c60cc42c4832501de0124a718e61819e050c6274e539e523f242348ff89c7f18a49e54e2d8e161c242c78581099a03c46ff867d0dbd37ae36f8dfe9b9718942d885b90b5d32be2ea85ae989b07047b54b4d8a5e53045a686e6989316b40074c37897e0402395c72b00b930ce009839f06bd306e2c9858907e9303e2da8dca8dbf1c2472986df1ce5300e0b6828d09d6044ca6c8690969b220c3b7c8230edd21ee386870b0b76179a427c39f007d1efe04887090b1e1604198832b063a133ca54812104e217cc0ab8e531ce62f7436fc0e11e9d03be192831d01de1b7c15d472586aa0fd236fc0ef01220c9418e86c70c4e1b7c39282b502f217c42c985890b5e16d41fa47258b763e343098f908dbf1abc31c94c90122017420c8589064a0cc40a2870b0e121bfc3ce8deb1db631346278c0f0f7e14ac36f81ff169a21ec392884f0c3217142e18c0328d630da5fcc5b50b5d2dee5bd8c49186604b45fc4b7b995e323c0948e2681df03bc5bd87791c592dee38486271c7d03be60d8b7b0e1218ac0778e3f8be21b2a719c0290185)))) (q (q (ReplayFast.packedGroup 6 0x306a115c62d0d9500a607c80290e122cdc2c7858906560c942468e6d0456034c0678dd117ba200c126422b8e1200a42c780f90b121234736870b1d020cac1928f2f1e3a18fc2338dd129ce3c9207cc05f0456011c07c422b80521c243858e810662164c2c78589065e0cac1928013002a051c0618253024a313c5c68dd117ba03347978e8f0c7e006c736834f1c8503e63848b3701f2003a0cfd413031103e618680f900521c243858e810662163c1958325033e3cbc1d9812517ba0aa4736863f1ba2093411580c50e3e37fc78480dd19650c3607c87090662163c195819f076604945ee82a91cda033ca578c4e855300a42c785890912113c0648449018e1274154419f81f216cc01487090e1a1c2c198858f0b120cac1b085e5091216e40648449018e0aa40908bdc81f3017c03d87090e163a0404883310b26163c2c4832501f2067c73684e30bde170c2e28e4319fe0ef401a8037002e12445c68bdd02de1084056828d0e8a214c3ae8e61022d067e2f7819f01f2017c03d80290e121c2c7408b370122164c2c785890b8617147218cff077a0d1c1a78035002e124472a800f171a10640b780ad0e921f244128489089211347398e790a3e525a0cfc0f900be01ec384870b1d02024419885930b1e16241928043028a313c0b5819f0b8617147218cff077a00d400b8491006e2e345ee8421051a13ac056874510a61d743458116833f1c242c4805f00860c941988145061903e604887090e163a0407c8e430b8617ba07cc39f0e121c2c7408091065e0cac0d68cff0b8a17ba02fc7090e163a04048832f0656017c07c819f0f2a3be42e185c51c8633fc1cf81ac8f2b1c3438585bb0ebf0e74a7447118b7a1c420cfc02901f2067c77f40f980be03e43af83a9073a1d1e01487090662163c2c4832b064a094c092819f091a37445ee87471e5d1d7e384870b1d020244197832b0bde17140d28cfe8e8f034473640f98e121c2c74080911c86170c07c87470bdf00a48058f6b0e120cac19285ee8e8f02443848e43083a1c2c74084e700be0d942e183950fca208c43580290e1a1bfc19583250b7617942d98253033e37f46e840f98e12390c1988593065e005c0608b8d013e03e2388c62f275903e638483310656163c0928bdd00521c2c740809100361c4475880f91d1d1cae1f6804500e11c462758421040a05bc2e1801b015e0e5c3a486df8f921f9a345c0290e120cc42c4832b064a051c1298c4f019a374230bc58f0b1212322f7cf2904a6090c6e8449181221c24101820519fe00d45c640f980521c242c78589067611b407c405f8b261604197831d00bd067e01487090e163a042c7858906560c94129848d1ba218fc73640f9891a39b202fc40b03de1c247328795012100be41187468057081421080aa805300bc2e08e6b0c721c243858e810e1a1bfc198858f0b1216041958325063a017c00b802b075200a40a38c4f02d603e45ee828d09d61a44432886b10ce208c3a1875f022a036c0cf946b0bce16e42698616833f05ac00b80910e120cbc1928b8d040a108424840f98e120c942c483310052051c627802f00be00ac1d9832f00662e3407c85930b120cbc19281d707ea1caa014c02f00be00ac1d980291cd6005c2e087090e163a0459b80910662163c2c4832f06560c74024868b17ba04842f78033006e16945c68cff0caa05bc10284210516121c05780c70e8e003c41180430f2e079c0cf81e11b651a2e024805f002e00bc2e086390e121c2c74080910dfe05b414684eb0d22219443387430d1653145c6468b8e121c2c74084eb051a017c00b816d0c7200bc2e086ff0d2221ac411875f022a036c01583a91cd61c34198858f0b020c74058803502ca179c65985b901be134c739402b805239ac017805f0e121c2c048870d0b261604197832b064a0c742f285a50b76195c124802b0d1600ec058840b03de1e72345c709166e0114401402b864a00bc02f870d0e1617b438483310b120cbc0a38c4f00562f740188b8d039a1c246b5804b1db60704761402b864a0cac017805f0e1a1c2c73587090bca169432b82490e22390c01480170c723a0459b80910dfe0cc42c9858f0b120cbc084828d00761ae405f833b090e0324a67402980be005c01785c10c721c243858e8101221c3437f83310b120c940088147189e05ac0148e430bda1074273802b004e2f745c6828d040a1a4443288670e8602bc0258e7080531c241928589066200440a38c4f02d6005c01785c10c721c2c74080910dfe0cbc016802917ba2e3414684eb040a1084348886510ce1d0c248c0af01f3012c0eb8d6a80bf00bc73585930b1e0cbc19580f900be12441dd405f8e121c2c74083310656163c0928bdd09d60a3431c802f0b821bfc348886b10461d7c0b6805f01b6045407c886310fa1fa42c98589065e0c9419d868b068e395436f81470186313c5c68ea7003201346e88cff28b61caa36fc09108321c241988589064a01240a18c4f0a5a0f82345c7090dfe18e401785c106620cac2c7812517ba1c2c740805f01b6300c2c483251cc239b202fc0f90b26163c02f868b07760d3c3e5468b865600bc735832f0923068c43d405f81f21c243858e810c720cc4195858f024a2f74146802f0b821bfc275869110ca219c40e816d1cd602442c483250d160e7424883711cca) (q (ReplayFast.packedGroup 6 0xc9418e82bb0e1a1c2c197832b03d21f3c43b82b31976050c3e78877193e0c9418e82bb18360acc2c0833104d6058433b870d0b1e0cac0f08cff1e72181470f8c8901be04845e94c9f82860cbc18e81e90b820c9415d870d0e160cac3bc8c9f197735fc6be85c5034a32ea078c453018e03c433e4c9f8ef21f3c2de94d1066e327c12a81e127823df264fc7cf0b7a1de40a188770b820c9418e82bb0b361c3438587090b12160433e8c4b19fe181471586b11c420f0428c8453088a313c1ad8f811c09312e5ee870d1c2a181470c4877865e0c740f4832505763e6468688770ef2306c12a818b0f221eec41893a72035306e2de85a70b4a1c2c2c785810cfa336411b48778e1a1c2c6bf8d7d26e617149da47cf865e0c740f481430b820c9415d85bf0f9e36cc78247cf828a169c2d183310b2616242c0832f063a10141eb83d30132026c28c8161285612fc007837b00c238ca3d1c7a30d7a1eec43b4143864a0c7415d870d0e160cbc0f481430b7216f480994d31f1a3f9c15981b71b520cdc6c18d7d0f36095430188710cfa1f5464f4143865e0c740f48dd1064a0aec60d8d4b1ba616ec3e7814319f2312c7ca4cf98b4e169438482b3036e360c6c0879b0d6221c46bd878928524eca0a1c325063a0aec2d385a50662163c2c4858119f2078437b82b31ada0f0471385071f120324230823709a603f40a18b7a9ba7534c8078c4b8dee312a6a5cf992046404c68685bb1fea0cdc6a585a70b4a163c2c0823710d2336606280c909991f3e0a285a70b461c3438583310b260cbc1eb83d32852026400780610f9e030a60dc32f063a07a419282bb0e160cac13787791ba616ec66c8dd707ee306c67c94d10dee38bc0ab86671aef0cdc9c84d6d812200a402e85f32945306e18e832b04de1c343848d831b0235f46b686b11af60f046bb85f31835375e6ea8cf90dee2f7470c4dd58e1a35e46c186031af933667cc8d0d19b1374e18e832b04de534c0768d6c9ba30c9418e82bb065e3c140f68ef90b7236ce1598eeb1e02078437b8d8299af1c343858cd71bee37742e28dde8ffb1ff42214da9a0260acc9bc4d85836e0cdc9bf4d73987e097c1328f3a99b3408c9ee8fb499af1c343858cd719b2170c6694d6ba72606226a5c2552749351e6be86b31b5933f63858e9f19f9350e12e93c09a1b07847cc4d0b8dee183a434c70b10d1340e7a18fa50dee50f2434c8691a0619943318d709a071c2c43481570cce368a422c871108933fe0488613294533466ea8dd70b8a334267cc1e11f2933d6a0a818a99df170c67a4cb3a03a40146078fd6996320c42cc4c9f891e0dba638ce7b19f2172471e4c4f828a169c2c9858f07724ffc1de4c1b9f22405c12f8fa898331c240ab8dd30d62376260bc6b70d6a00a25bccb6d1cba1acc72d4b7185664e325b6c7091c2638643588e16828b16942d1870d0e120cc42c985890b020cbc192831d00062db403d81ed16e21b2c3649499008a0f341e480bf028a074c5bc4b8b86724dfa5c3c0291b521ad46c14b71865e2db403d831d03da000c38687090662164c2c483250576306402280bf028a2e1c1e283cd1716306c0f18b7116da164c03d8c19170e0114197831d03da0f141e6832505760cc405f8589028a2e2c60d8c7103c60fdc00480030b4e16943bc823704aa305c9f74b878b120c941988045028a01ec1978593017e0c7415d81ed00061c343848c9f0792078c5c38cb1193a2ddc60a8d79189e012c7704c9f8b120c94198814500f60cbc2c980bf063a524c0f6870d0e122de65c581e3193a2de46c88d9516ee378460a4b798c062de403f8c74993b34343018d06970f32c43868b870c0636925b8cd7d182236046f08b70982f1e3c40b873d010a021c096870d0e1236946d38de1182d31c676381c51f21306e198807b2926306c0ef8c5d9a1631740968d0298371c2460d8f98989f06bc3598d9496db011c5b685a50b461c2419885930b120cbc192831d008a0f141e680bf1d72051436481d31dfa3c1415d8b8b038a306e1598c0317071ac469f4b6d808e16942d1870d0e120cc42c98589065e0c9418e81ed008a02fc75c814518323bf40e28b6d18361b241e48b8b1706351a60dc325063a3c1415d82b31a0635043048d3496db1c345b693a30c1218146a64c19864a011419781d2980734e43598d5e970f2e1c5eec6090c0e02425c3c70d1962180c6be812b18312dd65ba8b8701062d5a5eac70d193e32743028c70971b392c72485f51a8920a62cc882906d52e0e3018d430bea39123b0cd851c6e181471a473b8d022e0a38bc14b0dbf021c00087170e75193e0b580cf0512045a1cac117072a1b7c3b046478c8e193c2d7487d8e0e080c2e3861890f7084405f48699ae64edc6d04865886a08640604863885614cc2cb480382ea03d40b247e9886602fa3f1c6510a761bc23e5c7090536192c354414782e6051a3dfc0c908c11e9616986e48f3b004c2d98df88f2f03dc149805e8e9313bc2b184250b2d1d1e2bc94c302b11d16270833d071d1a2e26f80df022517be0b7804d0a5a04fa28fc16b059e012c09f449d80da0b8ca4244918e06149c32086e6861b08fc12191ce85530a342758579297e044a07cc04507a1017e279812080530aa438480f900be010c59b94af189e00a400740f981f200443a342a981f2) (ReplayFast.packedGroup 6 0x9bc19781e70e163394627826919ae33743c8866518e2171c703422d8cc20c7419580ef04de19dc2d285a30e1a1c2c3848325018e30fc15a86cb0ef23342077c6610b820cbc18e805500f6079c33b81450b4e16942c78589019208b40f185bf04d220c41ba800f193e1174a4f834f091a3684077422d865e0c7402a807b03ce08b41b981e304d108b662d866104590cc62d3800e845b19dc06485c1065e0c7402a807b03ce05142d385a506620cac1929493057608dc13a8c4f04d21e441168bd5273d1e460ef8f98845b09a43858c71045a170c2e38790845b31c467c870b0e1208b45c24bd58662164c19780c1002202fa116c22d0b8a1acc6754b618d0e19b23fdcb610ff5028e2c0859300aa01ec2058331292619dc064870b0b7e313c1348c1b17aa052c0518f42992b16ec33b886906ea12fc1348d732025316e6b6867690bf212442f4875909221d25b0c66919ad1e4662d807d16c119de3c886770b762dfa3c8c0550cee078c64a807b063a0cbc0f785bd0b7633cc66487910d8e36248118cff1f6236461578dd48f2319dc2dd85bd00aa01ec18e832f03de32540f18cf30f2233263858f8d1f2a20c46d08cc89b1333cc02a867703c601ec18e832f03de16f42dd81450b4e168c2c985891b121e44807826907a60f5ca14800f293e0d2c1fa48318e1a1c2c65f8d930b8a36423c8ccf300aa078c64a848f00f60c7419781ef10d209549f787910f7620c46cf8da1147e16626d0c70d0e16198c3018daa9b3f1c2c6cb86631b2536263858f8d1f2a3e6437b8cc9812236c42e28cc899e7015433b81e3192a123c03d831d065e07bc2de85bb0b4a168c38483f706e609a47c6900f10d209540c587910f121eec438884d0f36183ca0f86f7054a3b7a64ac6770b762dfc64a4ce78ef2375264ac0550cee078c03d831d065e07bc2dd81450b4a168c38485890b02327c1bb837504d23e341eb8cf71929327e02a807b063a0cbc0f785bd0b76368c64f8f8d201e1bdc363901299b316942d187090d96169ca148236992b1b2c28c4c1b87f23f9a3ecccf31cb119de2d285a30e1219dc9fb805500f616042c9840b028a168c2c4851907ad09a63858268845b1c2c1168cdc8fab3fd464a90228cef015466c85b903c61f64247867718362dfc15287d519ce33be1fc8f8499cf168c2c0859300aa01ec205814507ae14046738fe71fc60ce43918187032a3d8a673c3f900a91f5602a81e300f60c7419781ef0b02164c205870d0e1636446c98cbf0b8a1f523ecc05519b2078c03d831d065e07bc2c08593081616e42d285a30e161c2433e825504d633bc673818b0f221eec4188cf70d96367c386870b0e1236446cb8d931b2a35e43598ff52026170c3ec4cf7864a0c7436382ba99cf33dc7c24cd980aa01ec2c98581065e0c746738ff11f2a0cdc0f3840b07f21b1c384805503be36546cb90230d66331e9bf941e84d309a466c8cc70b8632f2673c58f0b02132c02a807b0b260cbc18e81e70816078c43482551b12339c9f787910f121eec43888310f3606cc7278d8f1b3f0fe4a048fe29b1f1c343848d910bea36526c4c5810b26015403d840b19df1c346c78d9f0c06368a673cf85092e3e223fdc70b0ff6339a64ac497200d1fee38587fb1cde33ba5c2cc951b1201f45c2436b866e0daa673c7fb1c7617146734cc3866e0cd47de41438b7a0c74195826f0b760dd425f8c3f0286335c6614d738dee055c67c8f8d04ca3d0a60ccc19182e35ca6bfc5071c4d35ce384815718321acc6f94d678e1a1c240488e750d663882078c70b01e133f636b861316551f5e19b836f0c1a1ee43eb4cf58a121bf440a8823112120ae36b85990d7650ec4154cc5866e33d2439c70d0ec11f6619b940703151ee642e88468ef721bc3bd817e8e4b164c2c487248e3f0e0c0c685ec8d7b1af49c4887284d31c343858cc482873e64809814319ad08b62e28e0682873ed412e8f5080ab16942d1870902861b2c385858f0b020cbc18e80550b7a07a438f8d6d04d208b40628cfc84d316e42de8d6d0d8e3e147c6821d04d20954135867719ee1f62134c5b90b7a313c7c68b7f19f23e1433086af0e161bfc2c785810cfa335c24784cd05ee036c13487b90f92224c37e85571aed33f6266867c99e737943328e568ff71c34679473583b24e3238fc5a50b461c249fb814280ab16942d1870902861b2428086cb054a05142d3832f06560c9418e8cfd03d21fec67f86c7080a0f4c04d809907b2052438f809d026a003c3b2806110923b1c39a8d6700a935b62d285a31a971c2428b86c89a0721a480747fb8b46169438486cb0d92140415286c71f2a3e1419b85171f12125c22187fb10921e7c0db8bdd277133fe18e8325056930fe6b98f39187e09847be4cfd82861b1c77547d98e1a313c5bf87d919f218146794c7199f21c343858c710d66337471485c91c0931c6386870b0e1231c2679ccf31cde38e267cc70b01223a7c67e85c71c811f6664f870d19ee1f641fb8367299a180c6c34cf79e7212647c447d9866e062c3c78791102e1eec3ec884d06d618342e185c719ed327e386870b193d33662e285c71b111f567f3833706de1f54438879b1cee06c2662cdab198a17246c34cc39a06403a65dc6f70122184c7f54c9f9b42330c2e28d9e90ef127c6bb47cf8c0a4e320a1c1430b82))) (q (ReplayFast.packedGroup 6 0x1b3e2dd839d06f91b3636785a90d9937de0c9817e9be7078c0d94deb83c632426f4c01328bd37662dd8dd89bcf09940c54de58eee0c4a6f0c1792891377ea38888c9bbb1fcc40d4dd9873a0dfa6ebc5b3002a517c1af84ed0a72165a6eac29f09e21aa26e9c5b30b5d374611f82229b67073c5054db1852604026d5c31f039d36a633685c90311368e0ef81b29b4307040c14d9f816200f26cbc6870c8521be43785988eab042c074875527a5364e38e87af0445364611180d1087d363e12082229b13150c1738146903f207c3d34d7987e60d8a6b9c09f00ad35b60e08cf89a0f125c24d920c9a07119c23591ae99ff4a2423491b899f306640bf4cf7831a05fa67acdfb0f0533ce39b87a099a308f46684cef88d60904a59843e99d7063401f4ce787ee0df2672c6270dd21b4266ec3d908c60d7242ec46910b9336604f93870e66015a66bc23f19a3088c664d3d103052fe61568c3e969b189c5fc488985ae074a438c821112121be6fd843e90cf1c4c9c7836c90bb10fc9fe834490b3088c3a9c75301d1215e19c939890a718d40628236909f0ce49d0472386721c8a1cac4e9072921260b5946e87b71c0c1ed42a982da0aa241ec16b169920d6165945690470ce4a5a46b98e0a1ae240bd48728ed193e272864e8e8b105c3a248158026213a345c16d0d151e9638187a48f931c2ca2e4345866a0d12348c7050d211a3e382868e8d131c14344413f82d604fa37ec7010df902a60b780a8867f0cd419f4343866a0d0a1a0c33506811a36382868c8dc31c0c3704369866e0da21b6c33706d902be0b780ae815705bc05546198e0e186208bc16d022d04460b68110822705b4089411582da0452371c7030dc51b9e38186e68dcb1c0c37247718f921dc23f2c82310291eee41187e48eef208c3bb40018f7600023d8c7bb0f611d463dd87508e631eec3984767902e1d9a3a7c8170e9d1cde40b87368fe7214c3f947eb90a61faa406c8671019201643388048fc3219c3f048139112204a419c84910b11d9642487648e9b21243a6482f90ba20f2399c85d0e65209643888348e5f21c4397481f90de215a40ec86f1065166641785988af320942bc481b903e15e240cc81d0af11f1640d85788f8720642bc43138f8a0c4a390c7c3062500063908000998b1c0c2a686b10a4233d221fc339087d110e19c8442815b05bc056436f866e0dba0acc16902b121f620e887c9007159440147e38e121f8a65dc70b28c121ee0bb887a8fd305dc3f4472b802a1caa02fc17500bd327e16b948489230b34248402b82de00aa64ac4f5290531c60b8949898b72f7472f40c382ee030a05ec177017902ee0bb80ba818305dc06040bf82ee02fa0a0c173028105960b8816482c305c40b046218e1a188230fc70d0c3d1876386861c824b05d4092411f82ea047a090c17502411bd638486f48d5b1c2c356423782f208da355c70b0d551aa638586a88d4f1c2c353423382f208ca118c179046108d60bc823482bf05c40af416382e2058a379c7090de51bc638486f08ddf1c2437746ed8e121bb2432c17710c91e5e0ba8796989f0b8ca3647c186261f043c9c8670f2530fe11387ad0369209e36a86d08f8f0c4c2bc93ed0f8d1dee2cc877b104d1ef63de831298370c4c3e487c696f3089c0db87ada8961eb2434c043016201ca423c0b1012907c62cc937b108d07ae0f5831903e103be0778bdd10d1067e19b819e8ffb0154385867b04aa1ff20a2c0550e16163c2c081448fb30ee400983bc81df03bc38587d88ffb166441793c1102e305c3fe46bd8dee1af2115c70904552db65b68c1716f12e1636b900a96f31c245bc48319fe23f9c65d8ff48ff71bdc048479184823cda3c4d445031505f611f817c8e7b0154385867b0cf209542478cc48cef205c39e41578ca612320a2c631270a19ea0a1c7fb19f1028e19b83391fc5015602a85bb014503c66258dd480ab01549fc80f081472dfc051405581460cbc19580550b76069202ac05500f605142d185930b02102c0a18cef07ae316c67b8cd904aa1e220a1c05503c616042c9807b08161c2418e832f03de36546cb832518b60aec6bc8cdb0d66341c6c7901a81df1c2c0778e6302ad03be33186691bcd028e33b805500f60cbc195831d03ce03bc05193f901e216ec2de814303c609bc68140f1864a0c7415b805503c616042c9807b08160cbc0f38ce6814703bc197831d00aa01ec0f380a30b7616f40f18f8d201e1b1c64a901304aa1bdc0c58a3f2725028e02a81e30b02164c03d840b0cee0324197831d03ce169c2d28709064a316c05182bb0b7208dc12a87891b2e36546bc80f10d66408a3c4c05503c633bc0c5878910e21e6c3c883f91fe91e46159822d83c606da078c7091b2e36546bc8d9f0d663e646628ff481df0cbc18e805500f6079c19280ef045a078c13480f106e616f47ca8fb10d8e0adc6c8902281e30cbc18e805500f6079c11681e304d2170433b81450b46164c2c0840b0b7e0f5c0788c4e845b1704197831d00aa01ec0f38677028a169c2d285a30b1e1624064822d03c609a41b98375001e1174a4f834f07a638c4246422d8b820cbc18e805500f6079c0f180a281df0cbc18e805500f6079c195866101de09bc11681e304d20dd4434422d81de316c3bc805500f617043308c5b01de33fc116831d0656) (q (ReplayFast.packedGroup 6 0x1840078453019219e41c083bb0dfe185c1a881c127c2194c7ba46ff8e4a3812329c6f7012200a42fa8cdb1a8100b62ce8d4b065e0c9418e80c7005a0aec32987150ef21bfc0f680f08dff16742d085930b121bfa392ce010c06382a38ac6530b3a00b406385a10b2616245ea86ff808e0f4c007942707ea01849dd46538b3a352c18e802d064a0aec2cf832b06b316d41348ec306a2094c7314351864a0cbc0e7831d05761c343bc8d351a82180c69d4269808a0fb41e9402d818e16842c9802d097e09a400780471be909a601684bf064a0c742ce8d4b098209a415b80c70b421c3438486ff0b1e1624195800306a20d6422283d50e4a509464a806b00d20124a6f848d04921de431c85b11b7a38147048dbf1a62309c5e785f505a2033441e435986a20c9418e859d1a960adc2cf870d0e161c24197832b08be14041e0877906b216c412581cf0ca634dc68a8d3b1a7a34cc69f863f0be64052329ccc30e123b0c9f094df0e2a194c35e90168e2b1c340488e1d17a6370c0688ed28ca717dc2fa8e108c2f3fac7e783871d590d66385870906560c9412486590b6d0d46192831d0b3a352c15b870d0b260cbc2d9801506a23094671801301863b0c3bc8d311a762d9c7418cb6805b031c2d0859f08c211741e6800f06b2031c2d0859f08c20f3402a800f0b26163c2c0831d0c2e16c4329840506fe058c1df802d0201194e2cf80c708ba194c2d885a108c20f3402a870b0cf2003c2ce8d4b0e1a0cbc1958325063a1f6415d81cf1cc61de40d2826f0206537c7618d2b1a7634c465b85c701d9185e063859f0c2e1172187c01b29c509a69ff940727fe08e425f84c1091e0fdc063859d1a9616842cf85930b1e0c9418e830f0b62194c1dc845f079a003c15d93a901fa509c5bf8df5106209a404a8e951d86060c38a877c9d2b1c342c98df50b1e0ee40088e951b7a33a4676860519794ffe2ce8d4b0b3e0c9418e82bb1cc52f56063859d1a96167c02a832b064a0c74a4e82bb1cc64ea49ff80f7280e2f546a6c5b104a52f56197831d03da164c2c783b916fe35345ea804110e535362d0800f008a3532439cdbd10e5501e19583250b6a094a9ffc0c70b3e0cac192845d0ca6094a9fcc1cf00dd4fde23183429bb701543858dda8cdb3ed49e98a7719621ec4389885b00aa088c9fb8f5106fe123c264866d20454fde11c870b0e124fb480f86590cae118c312843f0936408a9f6c7911f694f9e195831d0e2212fc13853e1865e0cac192831d203607047bb4ec3a94e07040e28ec290c3218444386fca7bb0d7c00a94a6a7b301541be4ce780aa339a9eace450c013096197832b18494f2e0ca81869ebf090c0c04f1d9ebe3f142358f1c8fb3164c2c787d89d9f3b3c11253b9832a05fca0e8186906f061ca0c8836a76f0c9418e82baa76b0ce49c3422b864a0c7415a822a9a9718cc6a553b38296021a9d6cf510e2e3c123d1c7a3036d4e9e0f28186a74b272c4ea860513594e8e51e860314614e460f081869b3336640da4d478e1a1c246a34f638e12359c3028f631af54e26a5d87c49ec718147b148238caa118c411538586724dee0f093a4a01350640c54ff183c2062a6d6c6031b593d8e3598da699073e64811825f1f692f265e480df19053d7e233846d1e493cce1568faa9dd721747884ed9a00a1bdc8034ed39e6e1bdc7994ecfa7e21102755c17f27b21df26c5c1e303c23baa64ec70d1939361e0f08c909aa33fd47ed838520253536192832f039a163c2c983b90e1a21cc6a68d51037e32765ee8c9d1a213546197832b064a0c747b58f5f070a3d8a6a6c32f06560c9418e8ed91da60e147674bdd97ba1c346a686051aa121ce386887317ba361c3018d8a9d3353541b542699eae3dac0f082689d2b02c474c8e951eae065c7b54e999fe23aac0ca8e989fe3064c0cc8f8c9fcf0a54355431182de206c40c87290eb602b418881169f7b000c05f80bd042a00fa7cac53d1f0b0b640a34f81841a18827bec30902c53db601b829d02493d3e27a84ed06f13d0e2da8481073600541b04f3b8c2639142ff4f39846a08cc152825526f13ca61828f21852609ba78ac09b012e3c2610580c29dbf15fc2674edb851e09c276bc2ad27b93b1e3718ec1a9764df275fc25516f13ae618182b49d6309940c44ea7856a1b4a751c321064e093274fc2d5056904c69e9876502613a3e0b0809a90a7214c9754e879dae3b541994e81885a51ea73fc467239139f627c81209cf310b473bc2130c41217e42f878c9ceb125c1b6487b885e21ea02bc1c500ad39ce06482369ce3166c1be484da83621326f4c5bb06f901e61d98de880eb01e400180749cdf1b4c36482db0de939b6008803e9cd70b8437a4e65852a1aa2731c0c904691c6638c877e9cc30f641ae4e5b8f5a089213bce5b036909ce13b831704e5397e15693d49cbb0ab49e24e5b854a1b4a72cc47f06c1395e0cb81889cab16d423f83629ca7097c82e4e4f8cbe206a725ce3908bd392627a83b88a27143428985969c8b20e43874e438b6a0d7a720d2bd03be45ba71ec47f1c77117471cc00506c538de31984609c6b4ebc1a04e33885a1882718c4270c4138b630985ce9c3f081c0e74e1988d610fa70bc6270b6216ba70ac6770f41384e1c1833e9c0f082c0f44dff80260e7c1b04dfd851a1f1a6fcc39906f9) (ReplayFast.packedGroup 6 0x50ec2fd83d91d8601141ea83d307ee140430681af0d75194e363835106b2184c04886f70336194c38fc1c11ee9194e30980910d622d9a1acc6c703360d442cf80550e16194c2d985b106b217d436b85f901223f4c37b901d0cf2123c3ec43598d8e00a437b85890ca616c42c7802d0b66121419c819b06a21c34384871f203a3f5c2338e690e1e17dc1ac471f8d8e0ce40cd8351005a167c02a870b0cf2123c3fe871f028a07047ad471f8672167c02a870b0cf60954329883d19622dfc38f9008907b1c7c41e9427170b00a438687091b5a365241ec71f0b1216c42c7802d0b661214384832f063a10140f78f1d1b351c7e62d84051b15194e0cd8c4d06a1066e3638351005a194c9f1883d0d8e00b41a886530122184c01486d70e3e4f8c2cf80550e16066c33c848f0b6616c47e987d990ba3cba38fcff90b624002329c02d06a21b1c3ec819b0ca61abc2ce85890b022e147fc86130bfe0f6438f4b85805a1f642d985b11f8a40047b383350e1e4f3ca4d8f248ca700b442087b110764dd4a31882f0e1601542cf867b04aa19e424786c706a22e147d18f890ca605149f78f411dea03ac0238405031605240ec809a970b1c343849387066a089c7e286b30b662cac3098ff88fb3066c36383510fb22d9c3588601105e4ed25c1c82f0bfd2dfe7c685b11f252d9e2cf80550e1619e424787ce8fb316741ec85890d8e1abc01685810e3f14643578709065e0c9418e83d5008a0aec0e98c03182e2e0a0cdc6c706a200b4357871f27c63b6419c86f70e12163c2c4832f064a066c80e86d70fb216cc7eb848508ce073c6aa47d9a01e184c72285fc83371c2c384858f0b1216d47ba93990472066a38fc70d0e161f6437b80290dae20f42d985b11fa63dc419a870f279e4ebc0bf871f068120f604886130e161c2441e8ff90b6a0ce47e48f6b0e1e4f3c9d78183068a21de11c84630cb11f6680283390fb120f604880290c262e123ecc70f1e7620e480786010b621b5c80e46c786a2167c2ce87090d8e1b243ec8581065e0c9418e8047008a058c15d8f0503da3b840e981e3038a31723ecc59f0e12167436386c9005a401c1a883d507b24f843ec83390b6620f23ecc7090b3e167436386c9005a0d441ea83d927c2401c19c87d90b6220f679d90128fb33f6c8038339203e119c65c46c786a200b42cf859d0e1a1c242c48581065e0c9428c86cb0d8e1f6441e938b270e0cd47e285b3039e3d9c7fc81c110e7184c500483d854a0d4401681b5106307047b347d9854a0ce49c3938b036a07047ab47cf86725282392c06d1ff91bfe9c993ee8ca70154385826b0cf50d460168ffd00da406c3638f9080db0ce42c48581064a0c7435785070566146415d8e270f9e359a016c59d0b020c9418e8d4b005a0d440368f472036058415d82b30ca61c4420290170dfe1bdc0a58c8e8ca701b47f58157866e4e82036c1570e4a16746a58325063a0aec32988310fb201b4302887310ee16d441e48779b0a3fba439c3250e12162436b8aab105604a4a468c30907b330c9c6406d8b3a352c0ab8653063a0c9415d872502920d4419780290be617d402e8d410782074c0368b7a8fb30c7419282bb065e1f6430281cf27c23502418c6530b3a352c18e832505760d441978711080a07b437f81e3036e28649bf46538b3a352c18e83250e4a0d440168709065e20c4388840503da1bfc0f181cf0ca6344468786b302963d42418c59d1a960acc68687d88faf4f3c0c141578e4a0d442ce8d4b064a0c7415d8157078220c415983510b3a352c41e83f70b3e01543858ff510e619e42478f9903c21f5a439c59d1a9600b47a88ff506a20fdc43b9022907b16746a5831d064a0aec048835107ee00b4386832f0e2210140f686ff03c6351c51993ac90631c34384832f064a38ac70785f9039e34ea0abc59d1a960c7419282bb01220bf438685891062055c0648779291a38840948c2c906316746a5831d064a0aec1a8870d065e1c4420281ed0dfe078c6be812d1b49055e2cf845f08c216746a5831d064a0aec1a8802d0872164c2c785890b02102c26980470cc20f541a988310ef2055c731483181221c343848e2b198a3882392c02d0b020cbc192831d02c21c9404880290bea073c63447258b3a352c18e8325057600b42c081610e1a0cbc3928831191220f40d781cf18cd20f6386942718e920c618e8325057616040b086050fb20acc4bf8b708fb33fd419b93e119211c962ce8d4b063a0c9415d802d0b0205841a883f70e1a0cbc388840503da1bfc0f18c6d18ea0acc80d86050c26021c80986770f2a3f6c19a85988e2b19dc04346ff9dfa3c1478086f7012200a430986d71df216c477f46179c2a021a1acd3af06890d462ce8d4b064a0c7415d859d1a96167c195832506b20d44016831d0b3a352c2cf832b0ef2398c9d486170e2209d230bc59d1a961de4064802d0c2d194e15993e08c2f164c2c7832b064a185c6a683b88c2f168430b8cdb0ca6011469746538b3a164c2c4832f063a0fd432946178b020c740b0859d0b26162419783250c2e0fd40e9865387a6011c0f68ec31939185e2ce85a1065e0cac192831d008a0f4c007806104a6025c2d881ed10e50d460168581063a16740b08d4b0b42167c02a870d0e16164c2c78589065e03c40f68047012e0f5c1e983f50162))))) (q (q (q (ReplayFast.packedGroup 6 0xc9418e86290c6e115c0638fab1e9209c415c8261183103c61208f2a81df338c2c9858900d60fd2050c0ef028a015438585890b020c9418e80a1276e03c47d482af03e219b41ac80c70cf20584229948d16f519b60a285890b023ff428c8d7e83e303bc0a280a1276e03c47d482af005a015400685af0e161bdc80b867b04aa089c3d5938b036e1c343848c4b0c0a0f2c71586b11acd03c60a280c90e4902860a282b30cda07c4016805502f216bc197831d03d20284078466d83e203bc0a28325063a3ea415b82af189603bc0a28fa9055e0c9418e82b700aa1c2c0db938b0cda19ec80b86f7155e4e1a336c145055e3afa0f8c0ef028a0c9418e81f11f520adc157866c8e2336046c186b11af519b601680550e120cbc18e81e92946360c50b8d810d6216bc1e58f6283e300b402a81790b5e0f2c07781450e120cbc19281cf0cda509ca518da71a1e28ec60b81f08cdb03bc0bc802d00aa16bc192832f039e0f2c0a2866d0e2207c4a1394a3054a1acc5c3471187960f0c016833706720cd47f58ffd1f9e11841b893dc83e303bc1fb814526fe3e44a51941f03e23bf40cd84050e7a3faa336c1450cda4ef460b86b31ac119b650686b113f9194ea468076836333d422040ef828a00b402a870d0e120cbc192831d01de305c0d885af02f2073c15b89e3154217d455441b1828a03bc60b81b10d6202442fa805d07860cbc19281cf141a2f7441641b1828a03bc60b8709065e0c7432981e9036228ec1e18d8d037220b2329c145005203bc60b870d0e1218149db8e2a8363316c5c240ef865e0c7407781b103d21c2c02a867b028a00b40bc85af0e220c940e7866d193a07047ab81e1170a1b5c359871e83630514077802d00aa05e42d787110dee1c2c384832f064a3dd40e7819b0cda2f7432986d70d6640740d886570f3208e43eb46538e12194c6a74711865e0c94048802900ba17d438840ef828a03bc192831d056e1de435ec6d70e122aac41540ef864a0c7415b8145005a015438587090d7a19e43c88657047203bc7d882af0faa4f0a077c0550e1619e4016832f06560c7437b805d04de07a407783c307822c842d74711878e073c6b046bd864a0c7415b802d0e161c2438887910caa195c2318239028a20c43fd82af0faa1af23fdc58f0b023ec47ce87fb181e208c7d24831828a00b402a870d0e160cd435e8599055e52c47d887fb0dee3e949f18e130bc9208e3ca84ca8fab0ce419a8aaf0dee32ca35ec1450d7a32c47d887b104491e46192831d056e051480e94ab0dee2abc35e4711891e051402a870b0cf609543c894ab1f564fcc80087111fde0cdc9e047918e1600b49e4471f805a01540bc85af064a0cbc0e7870b0e1219b464e80f10452195c38f8f708cdb0f0c1e58830828b0cbc1958325063a3ddc3368ff5066e406c0a2901f19621e140e0883c828b19b47fa83370f221664a588145181e35446488fda828b0c9419781cf27c23de43368ff5066e1e4480985991bf632c43d88785005a1c2c384858f0b02208c7da81450c56132c3ea8657191e356411c85c50301208e803870b0b1e1604644882310ee132c8118d590cca356a648c02d0e161c2431493f70ca9322680388230fa91e46385870d00aa00b42f3818d0cda3fd419b8cb10f0a3de49f0817e8cdb00b402a870d0e161c24197832b064a0c7433690130bce17943ca818d07063f6c19a8cb10b321e14a58834308c61e4480f8659047206047bb47918f2a3f6c2368f368cdb406c33685a90c2632243c88c8f203e1a1c81187111bb6401c7cc82552709323e016870d0e161c2419783250cae3de49f081cf047228049cc47919912406c3368613012216a4016870d0e161c247da879120461a1c3318665203e195c11c8d9306722c2c53e93e7200d322680d86130e1a1c2c5938c888f233ed433685a900aa1c2c388867b200e095419c88231962407c3d893ed044519b66478fb50cda1c448038339104632c480f87b10f223ed43bc8224990710141eb466d991e3ed480d86130122408c648866d0cc619946419007067232c42cc87b11bf621da641c02d1c7d21de3858709087e21dc111466d9922323c80d8613005a0154386870b164e2c9438985af104a18a42e590070706320c3364c91a0460c9418e8c8f056e406c309870d0e16407c34387791c51323e80d8613005a01540bc85af0c5618c431b901f2046401c343833919134e1c38987b9104a172c1c193d919ce101463781e31e0931d619a93a08fb31c3438587d898d3156c17e949098cf156c17e87c698cb09046c94c618e2620947164c5d891e33ba61dcc3b1932049c7064c5397be31940958c60989b00ac612c7290ed901769f1805c90631c3438488311a8a357c2f98d5c906306e43868709270620c23fdc6130ff5208e01680550e161c24312882298070acc0db4bcf805a1c3402a870b179d2f566298cd501be2eb25e9c25d04452f3e2f2838306d52e363438613164d2dfe19a943096cf132413748699c4a049c623483da9363cda3ecc7d91c9920c6386870917191ff600888688fb31c2c3848e510bea352238fc1c120291b1ea3888188ca71c3438480290c0635920f8c1f11a150d6606480c729510d469df822283371c7c80b402d805a0d640cd883106a10d660cd86c706a2167419c83590c26194c9c3882f0f72) (ReplayFast.packedGroup 6 0x3d418b81209af70e2c0cc8cf90b9e35e6412877c9acf109ca3d4d65a7a61d349df80d9025608926b1c39f06fd35860e889ea9abf00546bc4d5d87da0f426adc5f11cdd35661cd83608e7b108c319819b0c6638dc39e845e9aa306fc9ef81830e9a1e026a7c011272d353619a8cb899c30b9429d853f19c20d8a6a5c55f07a935262dc8dd29a8f4e1c6a2c7b918dd350619c94029a7f16ec1ce85b30bd134f60f48094994f07240bf4b67865205c418d817501fe2d9c0804ca5834a010264dc17702e60c8c19693f897af05c40ba8ded194a03745eb4bd982e205d46f88ca701ba2f625d0c17102ea2e840708c9a9a7716542c58dd307e934de0bb8171012d34d60bb81711a67101404b4d31999208925d5c23d175530de0b88175018e30da695c25d1f0534463ad80fa99a70b4c3714bc585da0c4a5bec17702ea334c5e2801916f9343e1c583851d41323e2148c8e9a1b14dc0a341d587520df20e8c1d10642075267bc03f007213bc219809089ab0a34275811529c202b2268c4d50afa1342679c07d05f20562673c41b0a4a2062671c28d0d19336e064863719c608dc0aec15d0606058c25d8cda99c718dc06483071062058c66dc56108c1335627a84ed06fd1f8e17087e2999b011c20283d29987011c04c4cb789e21a9a659c499087d1d463a887d0995f10b47c04c9d884e187238ac715109532661df837e992314d43794c8f8416023c05f4c898d9a1b4c31386f498b70df41c088778aba21da625c6130bfd30662b28f7c982f4e243714c0f8a82051a5fec53d028d2f7604f8022979f4be41c392ec8e6314e4048434185b201ba012c02506821cc43e84b87821600925c2c4fd1ed92db62af856308c11f0628b8e36833b1f040ce487789de03c2431c2d9291920f61f5839b012120c618380fd0aca0592416c20f05ae01b2411c1391e191f663ec83448ff70f641a247d9a7fa11023ebc49926e11f561ec80708f9318dc22e4795884e1e46106947a8ef310c430e47498aca057a39ec4ed0e4b158c048471f8a2e0f5211ac63504691c3631a82328087010c05880110ffa01c4385c2e329191c2602385f107a91af633a8e648cdb13c435545cd89da111426745778ae215d42bb86b305e23b1a2e5c0c7098218bc22e4597853e1f222c9c0cd09be044a2c7c0f3024116262b280fd060e05822c0c2e50de5144e27f82a10249122e10c80c2866713bc27e8102865f13fc090432b8bb632ba192c121024a1e74245848d018e1304317853108c10c760e2805719e606ca15fc4ff0d590af65d58ccd019e2ff2128c3af0bd5093e2d385a10bcd08ae28b863303e30f54004845e833714cc29c845e82fb01dc0388211018105169158467244d00a60148dd6828700a428940f18052218a076c0290e91028e014947e814300a4a4540918052165a036c0290665015615e8315057d00b6128831f049d00a6385870d00aa00b401480a10c4e028c19c80f101da3dc40e0870f00da4f3c0a1900a80db00a40368709064a0c7404882b50d990246051833900da00a42f8822b01e216646fd80a10c4e03b430980911f56407428084431e6619a49e040ed81e200a4050862700da17c46a5870d0e161c242c78589065e0cac19281cf0496051407686870c26358c6e68e7b1d8617e432087d91cce0fb424240ed81460ce403680f10e1e4f3c01680550e1a1c2c0768f5b1f4a07040a1ccf70bcd03b6051833901da501407880a306721c3c9e7870b0e1a015401685e7031a03bc0a2825f1ead03b601485f100da08ac0768142828b0cac03680290142189c192824b065e073c05183390be208ac078870f279e00b402a870d0e163ec40cd8f7502fa08fc0c68d230bce184c807414381460ce403694051f4903c60a180a300da3ea401480a10c4e405419c93d3277e03c4112414380da0ab47d440a3805217c46a581f10b02163c036822b099602843139001028a1c4c412900501463fe4343832b063a19b42e685cb031a0e0c137814283e300a42f88d4b0142189c8008ffd00da08ac0a28713108a209480280a31ff21a1c33685cb07064f64673840518de078c77a4145805217c46a5806d0456401405086272002028c7fc86870e1a1c2c3368b26814700a42f88d4b028a0cd405187951f890516385870d00aa00b42f3818d005217c46a58ffd0142189c800806d1f4632c43c28f6701df07040be40a180da4fec014406d805217c401680551bc101761a383d280b70f641fb83d280530514014843900d900a605081450052016c314862f01de017437b901681df1bdc80e405d8052028402d862f028a18dc2c982af0dae0c9418e80a100b618dc15b80290c5e0514384832f039e34fc37b819a80b700a40a280a10e1a1c241978325063a3ff476c86250c62400415b8fa30dae0abc55586bd1c56166428086050c0619b4a108b6d1b023fe40f68405179e3f8a014c0a1028a00a402d86250c5e400436b8ffc80b700a4048814501420cbc192831d00b63ff42fa86d7200218ac15b8fa3055e073c6a0405b805202840a2870b06560c9418e86290c6e0adc02d8fa9202a0abc717824b0c7a371202dc325063a028431b82b70c5200a404885ad028a0cbc02e85f50dae52ac80e8d4103e2074c02d80ef001d19b63098ffc8b271bdc7d8445790d232b21acc129186107c605081450656)) (q (ReplayFast.packedGroup 6 0x137c27484eb17de2f9c5fa86a90bb219c41e185ae82ab05c40ba8173171e16440b387c30f8e221c13f828d0dfa2f945fa86611cc9053e09d8173005e03ec096817702e204ac5a08c3517e61084102870702ea2e3c22b81670c7230345fb8521058e1b8c441882109ca13ac5f68bf50c9a2f8c5bd82850aed04ee017817302e215345bd40fb82e203ec4bf93a081f70c8c2c58c0102ee05cc0178129168e30d46168421040a05c45bd870101f6153c5cf845702ce0d643668521203217d42f98613181230a4808813b185e0a3427587c710421b744358690827705dc0b98b471bc63ad400d8019184e178c5ff40fb82e600bc09482f91bea3042017c0fb0b2a0cb4162817501f62f441558e2309d60a341858173185605dc5c08171190e059c191832d0ae200bc16781cf1a7100be0a78421040a1f1c189813b027a00bca6b802b0296044a0a7c20502aa054c0a78313005e535c6f642ab861603ec0ba8bd102e630ac0bb8b8102e2321c22b85910652059c191858b0ada0aac144828519be37043888e2116f610842ad833f0dea1aa42cb88690cc2380c29784e918d10cfe0ba8bd102e630ac0b88c8702ce18e4326864b1c3621a429484e5182d0c2e07d8595065a1c1c162c6211c410aae07d85710ada0aac0ba8bd102e630ac0bb8b8102e2321c22b85910652059c191858b065a0c4c9be802f29ae0c2ca5d8e03067e337c00c864f1c360b1437a86ad10d2177429787a51c4210842fa80af1a7215d602481d6867f03ec2b8856d055605dc5c084570e220cfc2108e208ae305c4643817305fa2dea2b6c17301f630ac0b88c870646162c16582d31b821bec434433f82ea2f440b98c2b02ee2e040b88c870b22059c189937d29ae52ec1858e030b2e0b1470d852909ca033c3e3814f02250c2ea6b802f09d21f42162c6390c9221a429786e2855705dc5c08201040a337c3888e2081f7115c0bb817102ce05cc5cb86db024e0b145ac80fb0ada15d42b884e509d213ac6508c9319560aac5bd830b067e306c100820518b230ec654433f8b2205c4144828518b231f432685968617164419481711126221437e86610d5218e4324833e855705c40b982f116f503ee0b886db024e05cc07d8c5916f62e5c144817702e2049c5ac820100320b140b38595065a1c041788c45062604e401780af0842175207dc1710db6049c0bb8b59172e115c0b381730646162c2ed80fb061609fc1468285190232ac63e8711195210845bd82ab0cc219d465185530dfa22444108ba30df7192c37a42ab82e205cc0938b7b02ee2d6421082c50b22059c3e58e65174632b4366863920421b8c44186fb104103ee15586db024e05dc0b88b590b2a0cb407d82050ba90cfe3718cac81f71b6c0938171067e31f45cb817716b2059c2ed82c501f61d6c189802f0fa2324c61d8ca90ede306c4048885132e0c8c2c58c470dea18e43288ca10a52314a19fc1670db6049c2ed82c501f61d6c5cb80cd067e045a629c0cf0bde1c6c23a4c478db6049c22b817102e60c8c1968ba3195a1e942fa81cf18a530ee2ca832d0bc251ea3e8c01b083e045c09c80ae8bb705c4383870519521c44655433f82e21b6c0938595065a0cfc38385d58c4232a219fc6db02e2049c4cb8b9702ee2d6400087d10ffe006c6498017019a265416284570b22059c0b985950b16306c07d831310121d6c3b781130bde30ec6238ca1067e0d1c7ec83bf0bb617542f885af1c2e18cc2424c478bde05dc0b885950b1614a428f813f009233641fa8ee30676011c69984711e3e12642214c458032080468881169887012405746db82e61b6c6238c0d8b160c8c600c6f30dea2fc63138b4b8be21b4a36dc17102e62fc41778b97058e300462286d5051a13ac366817302e2115c2ca832d20322dec36d85c128f6303236dc17102e62fc42ad870302ee2d2c0b38c35188608142108c1b0f8e21b436d8690986b1654196862098031b540b98b9708ae165419686cd20323004a3d9011181b184c6214c0188ae40640b98177169605c46fd8c430be617d461d8c0d1bc63ad400d8019186a178c6004de382ee16542c581751bc6178c1d994230071378e0bb8323065a05d46f1803a9bf705cc0bb8b4b02ea1c442ee8c010082006475a4c8b903220342524c2f82e205cc6458129185d0d660b8817306b12e7e0b8817302ea2e540948b9e9bdb00ac09c81129747049c2978cac972f05c40b981751746049c5cb46c78e0a0a3427586c70d1d1c462ca832d0bbe51ea22bc58b06461abc379817102e62dec22b8ded0b2a0cb43108e210c0a1c446fac32d063607a26f8c7290e41379606e827f1bca056222bc17102e61adc35984569bdb05c40b986b106b30d646464de183c23b5a051c3ed002a09a41ea80a306bd376e14782749baf00242f885170e3e116429c8d0399aa0242672c53319c933fe6818cfe8e1714dc3854dd3818a159c0b08315062e0c1c18182530461373619c8335213137160df817e9b870ce419a93269933361464c4dbf853213e40924dbd83c618326d6cfad047e3dca6d3c4e30c761a326d2c4db0aa215e26cdc0bf1cda03026cac29b0c9a1ab26c6c2110185362e2408483012134c60e08d309b0b0dfc21283809b07503c0da4d81823e13cc27c84588c2f185c0db4d7f87aa108c1eb4d7d80260d72401c80309e6) (q (ReplayFast.packedGroup 6 0x90c5c1931b0b660fb49a1861d268a0b1c38d86130382010ca4d90a50f061dfc08585990e9e4e2c4cd80d5024e06d25c1c0c9268e0cd45c181c126892e0e06488298fb247aa368c0090da11c6e163840707fe032400280090e35207e9e7949a8f9b2e0c3e647d9a736526a338c60d0ce24f2a38dc5190e36161461280b1077a0d723e9c1950332420238dc0c9000a00241e085190a6e01c2368c0b106da158404b4599a73635b21b6c00906d910fe04e8072868700140048243087d016e064805b251e0324004859d0da24a6c1a185b525060e142cc83d307b21c6a2ccc33707ee20a21a1c0c90da24a6c2cf859d06864a0c13483f71ba6166494e46d1819216c42d983432505166619b80090e26351c9c781d906d602541c480b120e50d0ea2080c9253e11b419b80090b3a0d0c1e983d919710d0e0649441253e11b419b80050012167c1fb8dd306860e0c1c390730162025401e81d9031a50c4934405b8b32016c36840438782143c02146d18b6a4a048d8846917cd16de0a4809686db02c49d58369012d016e2cc85b50b620ce4062859d00b64a149ca920b093200241b6836f07120fdc83783d7275602c404b856106d30c240b0405b818a167402d8469232e46d424c838506da0da43e983d91c69016e062800900b61f6440f92108b3316742db9295236216646dc86d1250116668d8846b001216cc2cc92808fb300242ce87d88b6f03142ce8cb31b7216dc9059213232e1b461f686d1058d16de2ce85b7093209a41f683f718460b1a6dcc33b0b6d32ce06280090b3a16cc67f8db924164a248d7849919661fe49c7836f07ee0f5c368c5010da136e62d98cff0012016c2d98cff018a00249098599232d0db624c836c9b3b03246ce93a097cf00245f34da5841207b26cec337067245ea6cac211039d357629b82c69a9b13b42434d4180de01cc2a0948c9a7301b4a3e8591099934d60228bf701220ff41e94d33842608640394d2f87ae0f4c2ae85330a3134462018bf699cf00141d4803e99c70b740e74ce182e605dc0374cdf89da1232669c2d504952f8e0b48be2995b1b5c35d418383061804655c82f0efd32a638793cf1b41328e064802c99430ab49de4369808a0b1c1e9850107ee110c6ce836899270ab46984c8785b6513a640c2ff00d92fde1f48bf698fb167c2cd8c7c8de31b143784c7d8956335422e46f185b61bc263dc2ad04491c961eb8d7f0e4931de2bd857d091931a62c3858d0919319e6dc8c7701be2f025e1c56102bd2e765ce8c7b01ba2f0a62cc29302412e7607180e11739311622e8c4508c1314e285845e988f082c0604c17982e44ec11e9168988b14c4246478183020d461a88780987714d43764c17847e090c897481f87ee305a3fdc81f0c89166619a859929621fea617c29f0d591fee2ce87fb0da130b60648232985712ac1bf4c29892e2f42613c3a509660dfa3fdc5010ff53096298853907a92d860ca82650312217c5b04c238a024dc260bc38506873a641a14c118b4234ba39ec5170e3e1cf41eb4c0d8a620242604c3a906fd2f4e11f8bd2980313241bf4bff855a4f32321c643091e0954342867e8ff71fec1ea4bf787de02425fac519005d016e24c805a97e721dc1eb4bef9e9e12125f6c5c10b6d2f9e2ce8be680b7167402d47d987a60f5c1ec85010fb12f9e6a08d4d0a020f641ea443f81b2526c09b81b900ed016e21f87f90fee4e3c9d7834500b60dba5f2c1e11e710d660b78358855705b41554be38e02319a5f0c16d1bc92f4619c886e8e370cd438d447589ca11d21f1c16d07c503ee0b680fa82ab05bc0aa432589f20c922eac16918d10e560b6839485d70bac2ea426784fa099a363c16d0d8d028e02280a2974710446d24b9f82de339a41ec39910790aa638282a88e23108c3884b978b6a33822c9c2850b2509462d98250971f16d471e456d89d615b20a7c5b9029d04ee2dc813a8f7f14bc66941a98c6e1efa0d3c1a9064e069a5c0c4eb19c52d660238d32968f01146ae458f8526163a2e6c55d0b991c7e2f8871e932f07140d9422b8be208aa434c4f71b2920260238d3483ab16ec0ea459789f6165a15fc2a1057d1af627886bc891710d424547c981921f22197c2a1065d160629f85808fa318dc73947c78c6e398a3dbc429017d1e9617287218a761bca388c5870b1a109437dc35f06ba1b762da84888db70c64193826c8da311ac6a046718f721e2a327c4e70b861a3a2edc16d050a4df22e8c2170ba2359a2eac2c304f61c822bbc2090ae30c140f3426785f6137c0708669030a045413387b70ead15b6146868e88eb033c08b847528ca1d6222bc17102e60cb418d807b03ca07bc5f043e389d60a346114359883601341f187c4867f3ad437b8eb2861705c40ba800502010b1e02283d4858b4e1c9c58da2855713ac6fe4167984a02ba0aac2891889053e2d886930bc904ee2d886930bcd03ee14684eb292900be0a781670b4a168c09d8173005e03ec096817702e204ac5a08c3517e61084102870702ea2e3c22b859106520c8c2c586f517ee1b445bd8521058e4064178861302aa404427585b90d522fd20b3c13b02e600bc07d812d02ee05c40958b41186a2fcc21082050e0e05d45c7892d08ae164419483230b16053c37a8bf70a420b1c5bd86cd05e240642f986030c262fa45f5901102aa) (ReplayFast.packedGroup 6 0x97c6d48e749ee33dc40d94c6789e6532a5cecb9d18cd340e681840aa7cb18dc064845ea73b30949ce53e3884e3e0296bc26b0d05376e3e88ddb0f8d470e4228d0a9cff39fc95e92c308d646fa73fd2d71cfe470a96bc46d08d24b5a9f0d4790a314f7e26884cf09de0df29eec307046d4f6616193d8985b18dc61653db8a86051a9ecc2830f794f26190948ca783159c046815ea77b086405f53b78c52117a9d7c305041a01b29d6c4fb0d4d4eae314847f08b94ea62d285a307aa117c2308539273b13b4392539b8a6213b42ae8090a6f34de41b0539788d227ca9c6c5e5042e068a9c4c30704dd4e1616a8248a70721dc1f580ed07ad4de61b1887708bd4dce2d085a7052e0a6c2f55371948e29341b38a52a66305e4016530385c2092a398c36106be13b4398525987da0d7a905ca3113b217d451c4fd78b723f5a283c3390a0d2f8617a8be09f9310947e44dd79bae1f02792c0451e4911d629484748bab1c042ea4bf3808e2fca7edc5bb1fb51cf62f8873ca02f16c480b4f1d8b7a3c723bac0130ee92e3e3148b8e984f16ec6134c098b763022600c5bd1801367e0088d9ea277011c89d51a3861207ba8c5c3a501e1459e16b82b4a2770cc476b4eab832a3aaa89bc4311ced3c169c58f04a257158c3414ed7808e3b5a811c0c5240d40862dc9454a03f10b480d501d8bd6406e10b8620a033056c04b50178c4a1a4c32a5015842a0302809c6f70f453b4e76991d4a023092414d86549ffb0a4413746578cba195c6128ffca01f00fc01d82150349402e3a4815f08060e02804c10b01d1401e0a58134a00b0a7409150019016129a663c2af198d2fd618d858b06460ae45fa4ffd89ee121a7fcc1c11b0d3fd636a86ca9fdf084467147518ea205fa7f5c1e11ed90d461a88dfa8f0b1e146d04d93847e364a7f1c40507012fe60e08bf89fb70e9434f85e49e67052c79993d29faf1a4c0a785eb042e38c27e9c65505c209220bec53d02f93f3e2f883d69f93161c2bf842b1f8b14641e84fb58bc632ea7d8c5f128a92fce404840517e633327d5c6930cf13ea61d086209f4b11542d74fa3a6ea3fc27cec65d0caa19b614d866c9e0317c47804f998cda196a7c9c5f10c6616ba7c8c2ad04ba07849bc4f8d899212f40654f89a33e031c8f54f5184824a52763c1951ea139b676380c91cd93de69c58c029a8b38340f28d450f153dce0a582ad1ee53dd61fb8f7383c6185a7b8d4330bfd3db60e081b28ffb41243fe90ca9ed7042c06b4f678382335a7b1cf4122cd3d6e37486c89af335e47164f579e1e0c4a650c33519413d469c993a69e9f102420080909e93130c20483809baf166c1c08d850b3e100c6eb4f479e82462a713c319039d1f368f78e2722210d662968358868b1f341a24f418b3a166c0048ed69df316742cd80091e4e3be279cc14b1e6f078c38a4c5ba356078462d4f019e4a14542878d3498b73c2c2ce859b00124e1c6a387b907ee316c78047158e2a31ba799c76502693cbe1fb80869e570ab49b94c5b98b60f4a792c3d71a220f5278ec4b1074e0dfa76bcccd080a202476b4f0d855a350a782c1c119713c06309859d07ae0fdc2028dbd22553bf62ce859b00123bf277fc4b106fd33660e48cd89dfb30946814ef9a26e33342028ed798b60f5a704ced70192382277ad1cd018a4672770d1cd0192477a76cd1d5019247e2734ce69018e03249044ed7a44e031c9754ebfa45e031c7284e639cc6032475f4ed3818a4692763d22d018e4c0a761c30302c11dee0ca877a9d7f398c063919a8ce3184c3384eb58fd6206a759d19d018e477a702ce0519613ab68f185b323f937966f285b50b664dba74ac1c11d293a6637a86ca9d2b0ab465c87ad278d201e32f880686830d046a04e83a32e031c8d94e7ba3f2031c8d24e7385260472737d2870b6a4aa2736d303018a493a734d275018a483a733d29f0b6a4a0a731d1a1018a4742728d305018a4942726c1bf2731391699485b526c538fe65981951c7b1e1c9e78dfa9c6f38dc99585b326b938de2d885b5264d38d690585b5242538be0ca8dc49c57090c9894e29837e526a713c2431aa1388e0e4949a9057474c06291a28f4f1d2c3d347b7842a1eda283c507056220aa710c46908ce48023f2c7e511053876109947a9c3752b44424e13847a434a5e9cbd327b632ca708d3db0445383e09a87670f5d31ee1208c7a9c1b09749f74e0b83be4f92704c0c5246d20de3098197106e173a702c7851bf5380e1fc81e31c03052c30b4dfd83c61c5a6fdc23d030137d61c48ce8904f140441386449bdb0cdc38e4ca1838232826f2d3370b624cc26f1c2ad25e934c6156823d1a61374e216861c9b4308f46d04cb3832a32ca6e0d3f1088536e691e85b324b136766ce91e50b6647fa6cec5b10b6a47826b2c0b100dd32e615681b4996709740c44cab821203a2611c10901ad2f9e1c29074970749dc0cb92628ea332ac2ff471b847a32a2368c1c119a100060008d650ffe110202dc199273900960128d9c808711b49b14025818a0324004859d00b6213c0ab91eb2486010c13483d707a64c6c36883d9214a042c38d93470b624d0c1c5819900491c6e121846d01ae1d441a2404380b603244278157008616d498d9345066a07046c392c88087055c42780c907fe016c8f580c52486167c2ce93471ba6)))) (q (q (ReplayFast.packedGroup 6 0x2daa221c5910a0205dc0b9858b0e461cac2438443065a0ca40d1831b03ce2dd45c98f231eca064c5a481df1de52d260b9817519822ea40678bfa8e471c8c5a48b7597263a925a4c053065a0c6c0f38b4896c7027c0df8b62969305c40ba80c501fe0954194817706460cb418d8b931de63a1c0ef809f031623049c947238a02110e3e78f8681af014c062817102ea035c02980c502f22e2465f8053018a0cb418d81e702f2110c7748ec50e460f340074723818a05e45a483c9001d110e02980c5065a0c6c0f381790a02003c1e483cd0e463bcc2218fa30ff11c8e5a487231da92d260bb817102e62d245ba8c1d1a0a012c6094c1d80fa020464b47238e464fba60acf830e675124a0f40d784aa03fa029c0d702ee05cc029872b183910f6a00843c80a7035c60e80d71d9230547d0833902ee05d461081571f3e20243ba8eed1d36027c9c3873300a604e47894c1581ae305460f8ec89723301c5c880d1181530860e28fa6983f035c61b8f9f0a2e3ecc15983370a023c4c3b1d3eb0ec64e1a60acc1501ae307663a8f9a982b05dc0b9872a849b0c8c18d8517284d035e12680d7186e031c0b8817501fe09547f48bf91ec12fae7788f830b0605dc0b88595065a0c6c0f7840b03ca35ba5e6c17702ea00ea5bec0471a790d4611e835096cf0c8c18d942690cf0cdc4334b4388fe356a126c0d7018e05c40ba80ff04aa09345a14b4586aa117a5a1c223044e0a940178517168608f41588f3496870ca4191832d06360ac47bb486f810a510c0c3478d9f621e323b0c32902ee0cb40ba8ca4849b37b43d741898b2a0cb4a3d832903560c6c0f786811dd23a2477b8761032e33a43018cec81af055c10e80d7067209345a2800d18ea1e345a181890b7a300426489b507063f34437818d16ce31847e34b678d2651ca437c5bd000a16440bb8595065a05d401c8c990c4204ea0c4cb4301ae2d14126821d065205c418d817504de041463a83390312123c10e800d000a2d9c5be837506c2118c4374b6798ea3f546f08f7e83130874194831b04de1644191858b0b6a121c7ea8f191efe09245b3825f03112d0e10e8b4501ae31d40068009049a0ca40b8831b02ea3c7c7dc8b7d179a0414137833916852f3619c85910b06132c5a1c5b91fca05dc0b881730e563b4409c84571a6e02541fb81d91a8e3fa222bcf830b0605dc0b98595065a0c6c778840b03de079422b8b4300fe30525e0c48f02012d1606b817102ea04042478b4517992d9e78c823d1eb92d1610e832306360ad2126c0d70b22162c2448b451e3e3cb410e8323065209340bb81751e1608fc5e084671e321dd47458b67000a2fac793819903022fd69f3878297d70e74a2f4b67843a2d9a5e6c02f172714043e74b4581ae2d14120823d1edd2d1610e8323065209342c58591091205dc0b9832d02ea2f04234846b1fa23fb43ba8eaf179a2e4c5a2801900360af4a108c1e979b05dc0b981390e563b725e0c17102e6308463c8129024e3b3a06bc0d71fbd2df63c689b58be22d323c6c58317e906260b981750311035e10e8591065205cc191858b063605d45b38f87000a31d47918fc117d6400c137825f136a035c7ff8489049a09040c4cdb71782033c60e40d79f0e097c0ba81770eea3a942da836108c6035c0c681890f1a4efc72f40d796fa2f3411187a90f5e4dd43a78189003e035a4dacf8702ea05dc3ba8ea506520cb41ce94231fee065c72b89b527252fae0ba817718ea3f043ba8ea51e463e1c0b88c0109920e740828ff704aa395c3c693bf04462f3611e8f64833f05dc0ba8039007606341c1819e96d305c40ba9454969305dc0b88b4916d22f340288b5101062d8a5e6c17702e205cc5a1808316812da60b88173009e01fc0268bde96932d240268bea969305dc0b98b6900a22d225aad44b16aa3ee25e3cbcb178e198c5e64faf84ba09947d7545584d603faa25cb551f8e0e2474e5449a6ee4fbaa20cbe51dd150f600f801d16792e6e07080e317352fae0b88173182a01f45f5543b866a0b126b7cd6f16de01fc6354cbf86460cb40e94c7f9dd23bb47c88ee4977b16f41948171063605d41ba8101020a03141374b7782ee05d45de8b77003232fa5d0c14b02e22e8463f5437834617a2a19c199032e3d4aa15c5830b2a16ec2054f339d923af41568f32a84b2f9474b468182ee05c43404f079bb616f4a124c6d865205c4191832d06363b8c7888f351e0e077c159814b18d9343e9c08f8696ab343c75483871fc91cee15d802e8d031a0439d8b7301062d5239dc17702e21ceaa14c501054a00baa13c2b5005d50960bc9436a8470e7ca10c39d0355017e14e805ea83b158c26753dd8c6e032418193dca83313e408254158dde1bd4286853b27c9504e3778c9118ce1bcaa07c4f309f21172a04c2150185501e21280ed06e20ee41de85b5002651e2a01c4ed0a7602429ffc30506020c5c18a8253049218ac11b53fd860e040c0af53fb8206058276dc2291db5390e2438e4309114fde9f993f7001d4fe60bc826ca7ef23e40d788fca7e72424007487f835e25c23dac87f0f6a091a9f8c97d001d4fb633c8274a77b10d49de42df85be092272dc2df028d319e23e93b68fb70a4c633436b832a0e141b587db28324e42640c28f190132e61568e5b19714f9e19c871c9b53216c9ba938f092e) (q (ReplayFast.packedGroup 6 0xad401781e90a0201ac09881cf0b3616cc2c883290b6a1ab42cf805304da19fc247876102ee05cc0ba812f1a721cac3ba8809168a115c22181e70f9e0ab468741d3918e061445f4131826204be0298329063609b419681ef025e07a40e9412f825e1bfa0f7c62f0b7a12f4341412f86ca0cdc035817302ee1cac196831b03de014c19182b5049a115c433812f027231b2098c05306520c6c13687610b22160c2ca832d03d204c41b284cd03a6115c20583f91741074e0bb8171008e0252098c761026220247cf8f911f0504c619683230ec201ac0b981770e562d1422b81d3039a052c09846ff80a60ca418d826d0ec23e7c6958bea88af014c63f41d3864601ac0b981770e560cb40e9831b056a00bc1e08b4503d20ca40ba84570eea16f43c681a30d9e1bfc5a04b4586460c6c15a802f0a020ca4196896b06723a1a37fc32d063607a409c88231dc61bfc7454b4182e6250c49981af126d115e433845702723c7a3ebc005168901ae63a806a8453077c70040d7808a0fd2035c58b0b2a035c1fa93a1008a1d84114806b19c2004478c810b1d3901ae06b806b193508be63980dd177d035e3b080d718ea17c41178eef0fae3b2c022871f07a63f041fb83390e2e077c7bf47d78fae0c8c1968574845f31d406b822f0ec11f5e63a80d70ec22d040a58eef045f011c404822f0e121c7c7dc83f70a021f5c7e04b4198ea05dc0b9807502623b2a097c76127a61d940974237a702078438982a526ea4ec411b413196822d42097c14b025e50a40984b4182ee05c40b98b4117d2012c5ab4b4182ee05c40b98051009e2d025a1c2bb168508be0238d3684531d840b88175045e23d4404814b1ddd035e5a9876102ee05cc191831b02ea31d406b8ecb00ea01140dc8229036a3a743d08f1902161c7415d890a96a305dc0b8817318c62f7c0268b5081af31d45a9876102e20c8c18d80d71dde2d5415d814b12fd2d5663a8b53270e4e2c0da81c51f991c660df87191b892d4e63a82b31fb12d360a586f7134d04c60a5813096930acc7cb4b43805e160c2c5851892d7014c7998eb690cf1d847648eb71da20ab4701476180a61d8477281e300a6219c75e8f4512d61e844cb496b80a61d844338ebd1bda3cfc38e80531dca05dc196831b02ea0cd479e87751d2207bc42ec09f11811d86029817702e2011c04a81d90ec2219c42e8ebc90cf014c0bb817318ea1cac79e485d8e3a1e844cb8f448ec70aec3e3476180a60cdc4048f3e8e4738a40df87188d032f2c06f8dee888712f41948171065a0ce47528ff7029606b47b2819912d50c2e31680530b22160c2c584cd088a2d0a117c17702e60cdc19a872b1f7108a60bb8173002201c20f3c1771eb23a6c7bd81df16c506ae22b819f9e3e04e47684189888650cc7c54053833e03140bc80d700a600bc0b883230b160c6c0ba810101fe0954114822f0616011415d85f103120f3c0d581e72856385c6ad41e7805e0c6c19182bb0be20f3c19681e70ec21a0439147618b2216541b883bc8e473ba47738ef71d6e06fc7554681865a0c8c0e68329034605dc3408f8f1d2e3d4c7c58ec5038250cc04f8b5a8d030cb419481a302ee05d40ef9425088616fe65e8b5d00362ea20d5c053005e0c6c191830b057617c40cf817102ea031407f8003045e05e41948177065a2f3401c832b03490626029802f06360c8c18582bb033e05c40ba80c501fe0114117810116d216442c185950d0206243b081ab09960ee41a393e4835705dc2ca858b02ea1dd41fa4189833e014c0628b6902ea05c4080802f01fe08bc185804504520c6c19182bb0d0206241e283d90be2035c36486d50b7e30dc196831b03ce06ac7798efb1dce0ce40e093d483570ca419681ab284a1bfc7c38f8f1ea63b1419c8cd88dff05dc0b884430dfe077c5ae807f18a11bfe0bb817116ee2d7c03e8c548b7f05e42c88583099616fc5aa93e506a616ba340c5f102f216442c1858b1a7616ec26593e51ab616542c5847f07e9062618583c500a600bc18d8323057617c40cf817102ea031407f8229008a08bc0808b69065a035c0f381790b22160c0c48d3b0b76132ca2093e5192a1a020c4c5f10dfe16442ca858b03120fd41de8bbd16991bfe2c58d5a8887064c0cb8f688617014c017831b064605c40cf80c5057617c41ea83d907ae05e4007817501fe08bc1148101091e035c2c18595081630dc1bb85af06ae2f941948323065a0c6c7c38eeb1efd067e0298b6681af05dc0b8832d06362df2029c17702e20cb418d8b7d00a6035c61b8517018a18dc18d8323057608dc12a830b0e46110c19b85010dfe3c0c159885d1d12067c0088ee30ec63ada42ec33702ee05cc771876310ce3adc1c3872b1ddd1bfe06b8053018a1c8c61b85170c6e0c6c19182bb046e095418583370dfd1c8e221805301ae30dc28b80c50c6e0c6c19182bb046e09541858ee91f2e0acc19b8b7102ee05c43918b53010635da391c0811aed110e0298171018a05d45e0430b9de23fcc1598c1481af014c062817102ea2f04196831b00a6079c06285910b060ca40bb81730646162c0ba80d706162da426584430eea004424381cd0e462e4c7798e871e463d940ef81bf1a122ecc0678c048e470cb419181cd0b161644243832902ee05cc18d8f871d8a3dfc7888f5308d206fc42e8c0b009a) (ReplayFast.packedGroup 6 0x8e45af8b6f05be001c0058b6700ee15142808b930b5a16ac365897d02922a342fc8b9517362594556805116e92e6e2fc81790d66250c02890f91c1e08925cacb95225201444a14a8d951a2b7c3598b95038a2dda5cacb9516e92e660e28b95837e4aaa4bec97d12962a34093898492fb0b440bc85f90dce21e4443877312fa259449689430ab60bc435986fd25ca378498a497d82f201445ba90f921e644a444f8aad12fa3c342ad82fd198e05625c9c17905aa2dbc5af85ad0b42404499842df8b5a2dbc5af85a12662195414d817905bd2df60e082af21b92dde0e090ec96eb05e489482af21f12dbe29a853f16dd2dc64a8833d129500de01b81a296df002c2d583d496d727cc0288acc96d3012c02689ea96cf4cc45b4853f0a862d9a5b4c2dd16be16b42d0817920212d9e0e88b63800e002c0388fef00ed2d7e2d5800b18492d6e0bc8321064e09225abc9610bf2252a5aac3031d3d2d4e0bc91a7239209748eb406b8b5a001c2d081790b4e16142be8cd513e601ac27884ef09e612cc2588a0313ce23e41398b5513c22d4c11b803b042a069418b829702ca277432d896d0c7e034406e91a680d7168400385a719aa35642d6800d13ee0dfc27d83a709fa280c0d388f913522d6c03583330cfe27845ab866701c2171491f90691af64852035c5a706fe13f447c84fb14060a341d3838119aa27cc26b858d001a05e4147806b01b60404183826f0cc22d7c45d8019022a535c4358da71702281c31c930296bf05e404680c106420922035c5ad02f201ac1394b5d843251ea5adc1a7135223e450189f30b5a16840bc89dd0cb618fc068882d237206648ff4b5789fa23e427d8a0313ee16b400685a7066619fc4f0866701c2496a5aac5a70b563b5a5a9c179034e26a42e4801f16a3420c85e825f21212d3e0fc8bc4969308140564b458abe02425a1cde71683052ca224ab180120e042d2845c92d70404083817189f205c243bc5610aca06a2433c18b285a03aa3fcc7a90ff236423d1c6f7056607843d1483d8a860b9ca46482d905a41b483b8241208d20b641690930486412a416c23f047a4152411d0bb20ea08fc848480988460eac1af402f8c5211fc01740298b660d7c1f880288f1b077c30b47658be23b5a017c02f08b91d8e55885ae8ec3143c048402f805e4de2398c02f0e611cf601794028e7700bc9d74725805e4e7237fc02f0e491a0601794068b2b00bc9d44591805e4e6a2c5c02f1901160e0179382899f00bc6814457805e462a221c02f1e9d0dce0178efc867f00bc780432d805e375a194c02f1e490c8e017873c863700bc5fb430b805e3442138c02f1a6909360178d8a814700bc0514237805e33da117c02f10ed07be017882c83cf00bc41e4029805e00a20a1c02f028503c601780f081db00bc0764091805e0242036c02f00d906b6017859b0702157c6c2845d18fa30320cfc3e7033e000c1e9419f87320f9c738835e82ef00bc023837b27360f5a0bac0671b1905ce080817185260492097c5bb287101ae2de867880a7166c1b9835e805f01ac0b981770e56055c9d0812f0b22014c2c1802f09a61d840b8817302ea067c478892f01be255a0d5c013299d06262f887c10a2e00241eb41318c661162017c12f00d6014c2c8858306460c6c09882b5005e079c0c481ef1bb106260ba806b02ee1dd4194832d035a079c191813106360ad40178053025e09c42c88583031206ac0f7c517099d079e191813106360ad40f3802e835706ac11741e78a0201ac098831b025e20240b981770e56014c194827102ea1dd43b0832d03da115c0f381df1f5e28545b78d7512d6027c19f41ab83de1d820c4c1891d523a4c0ca8e968263160c0298591025e04c4267817500d605dc3ba8329065a068c0d5422f8ec205c40ba8bd483df07bc07180e1173107be3b0817102ea2ec406e8c5683570ca418d805304ea01ac19681e9186a34fc0f7822f046e18140d5422f8ec208bc5ec86051ae108be0b8822f18d61814642422f8b220ca4355876102ea037c3408bc7175a171480641ef8ec205c40ba81ef17922f5a0d5c76102e205d40d5822e846f1d840b8817517b2038c0708ba683df1d840b8817517ae038c0708ba483571d840b88175173504c6097805306460c6c09882bb1bb504c6035812f00a60ca4191831b0a2e4f9423f825304ea30b2097c12f026206ac06485170f824f9425e830b00d506ae4278131025e18c40bc806b0ec20ca40bb8171065a05d42f881ab1a923fdc0f7877510123a94779814b013e3d940d68199169d07be4278fdf066e3d947fd8ff91f0d04c6191831b02622d0a0d5c06b065205dc0b98323065a0c6c3958e8682630c8c18d873b03560c6c035812f026205cc0bb872b06460aec3e8825503ce07bc11b819f066e4dea11bc7c70c6201ac029831b1e0e16f425e83cb0f9219e41bc839d10d107be3b0817102e605d40f7833711e224bc06f8957097a3a840858f1e83df04bc0648631046d079e18d832305761d841948173065a05d47628f111d2e208c5a4810b172906ae035812f02e605dc39580c902f20c8c18d81750eea004ca6782bb0fa209540d583370e3a4f4c3c787651fe201ac0b981770e5614047628823169204ca098c32306361cec03585b5025e160c19483230b160c6c28c82530ec504be196831b0646))) (q (ReplayFast.packedGroup 6 0x29442d685a10cba010c003822117260f6ca3c850d08f90f6e0c8822117261abc16f8007001a24ec52885ad0b42197452f804314aa117c2a2847d07e60d840e889dd1106033c48083db025225d21edc04305be16140bc858f0cae290413c82a114b618ec27183db24da097c93d4883a36e0714864465780860b7c2c28121024a03d40198a53118610ec02590e284430b7c003819114a216b42d0865d0086290c110947908fa14341eec2b307b911f667f9283253e11b48d943dd82f20ab493f422185be195a0c8c2df0a6214f432b82df14be0b7c29e893b0a7229240218007001607744ee80770bf2014487340438086088416f81c113ba07440c883ef14910646021822105be2dbc0e089dd14be06442f98a570426073c16b82ad148508860c8823d047e010c16f85ad001a16840e08221033614fc29c88830cba47ec19c8d868443002c2d58c250086088423e8191047a08fc16f85ad000e16841b1865d19424792110c0430382064411e823f05be16b400385a11ac208845af83630cba434c1ee91e48323002c2d5888515b60642442c04305be22140e089dd07de0742442c04305be221423e81d103822772442c2df1492010c2d680070b42002c0bc8a5f0be617e452b89dd042607440e7831f05c60b5c49d80710cae14c4a3c865d14a222148e691d715f6142c36b84672615221616f89dd03a2226c2c28179019e240409280b10066291c19e92af058a458232bca43127604ac52a447d800e002c2a1807700e20b946ca42a793e6034c49941918322090c02182df0b0a15ec2d6800d0b4205e415385390336197498381c107d60c6c97881d1272d0a9e0c882df0b0e15ec2d680070b42002c2d58657110a01c403b8211039e0b5c23e82430b42002c2d58179184a505c57d83d525e24c64285930708d20a9a442c5ab1ab9195e0c8824305be161c2bd85ad0b42002c2d5888508fb1974126847d0cad221602180070b42002c2d5817921f607046128d6106c60f74978419185be16b42d08b5f0cba010c0bc91d70382064436b8641110a27cc0e88afb8b0a15ec00585ab0636165e28783d483230b7c2d685a10cba05e48eb800d1602281c0e88d5f239a119c62991d082671e843b38132808706442d6853d0b420b7c2a1865d02f224640c885410a6e16b429e800d08be1684003836305be150c32e8a510b2e25f471080428b2f4ca499b846b23c5064616f80070b42002c0c88afb16ce2d7c5288597041e07440e78d5f063e0b5c0d18b770a6629240388b75006a240452380cf067a478a2cbc2df16ce2d7c528800d0b5a16845b7865d14be06444ee81bf172a066c2cb9363224a48042348d5f266d165e52880070b4218ec52d859706c225f4236846b26512e5600385a100160d8c03b9107224a11b48684b7794aa04ac5214b75853a001c005807700e2083c01881a296cf05e448c8b6f05be16b42d0800b0b56309432e4b21964208f4121930e964347fc11f91d2963b034408b4afb85be24ec5b7800b0b5630942d685a102f2197448c4191801616ac0c88adb8a6a14fc1ea4a9d85ca27ee10981ce92fb478c71091f89233246411e8e2a9233475411f9200910b476c11f9204854f0acc54a42218b56002c29a83d48323002c2d58c2503210776003800b05ae07446ca8070832307740bc91d503220b7c11f889b17fd07760c882df0b5a168432e85850486297c49d8a510c76033c235846d14b6240428982bf065e0a8403c86a90b964ca20c8c91905be25f40c889b11262034c4e2419185be063c0c889fb03ba297c0698b0083bb05ac16f851b0e060b4c37388851836077454e823d04b60a9c1104a9d8b5a168432e817926252a3610381e893f70b7c2d685a10cba05e449d823d262525f616f85ad0b421974900491985be471c48c824314be24ec4fd853114aa04ac4be8a4293f718e416f858514a218ec0678a5b12020cbc28982a1057e1aa403c85cb1cfd24668e382df0b5a168448c823d055a290c4be865d25c125f60bc80550b5a16ac29886c8923305e495b48838b5a168432e91c885bf16b42d085ab02f22d7c5b793310caa0a6c4be8a8d05be25f42998b9311062594590812b1559220e48c897d0a662e4c44186b30d622a72441c9fb1732220a48cc2df12fa14cc5c98b6f1231220e16f897d0a662e4c5b7888312332584554812b1639220e4be853317262d7c48c8883152a04ac57d491985be25f45c9894307de2dd2441c88312fa14cc5c982b3153a1ac4556488393f60b4416f897d0a662e4c2d68b6f16be16849988655053618e45b385850af6146c0bc87bf10f2220c409876f027e033c124831516ee2a7448c8127024a26540b18adb000e002c6b24b77801a001c005812b02524fcc9f8832f01ea2a642a4843b0a1127ee4be853305be2d9c49989fb16ee2e4c09589e2972705e402a4b7796de25f42d68b5f0b424cc432a829b0b5605e4546d38519c925f616f8b6f16ce2d7c2c38545172625f44f58a071266278c546804d11762ddc2f989ff16fb08643104b778a1e05e415682b326292a365b38b6f12fa281c16f8b9313c627ac003800b00ee161c54685f316b618844ff4b7582f22b6e15982ad21fd25f65c98b6716de001c00582df00ee2d7c2a2897d12c22b6c5548051151a143c0bc8b7d16ed2a360bc82ad21f125f628d93310c72) (q (ReplayFast.packedGroup 6 0x10c048800b07c9250e2ae83d6906b05e441a87c5003e41fc846904f20e238fc85347c5936603844e343dd94d226ec55c8ab701c2091c06887c507b922064408a7501ba2642440c0df01c225e241ad235248a0e2c83047c5832641123acc94712aa0d9c4a7475781a203344a846e78b56002c1e943e58aca0b360f4809a833b1a5c35086a30c72010c0068007053e0a6c14a82a104f20c7c1938017007200fc21980910a8e06743248759106a0ee419d834708fe134408189430f8a0b34588892513a6038426f8247022a06143ab8a390ee65224045807b13420bd40ac42cd800e00fc01c831f064e0b345678acb121e2444295840f15a22d9c37383e50fd622025b3c5f30bf2188c0e78bb895a3010c02481cd028e23e402888ee959f010c18f832715c62b3c295840f15a21b9c44087eb07ca01240e6814713ee01444aa4ad1863e0c9c2f985f90c46073c6ab4acb82da005c13c831f064e038426f8247022a1d6c565852b0a4214bc4df8ad1129606146868a1f01625222565c7031032188c5b38acb08262b525b3c40f08322ba23e2c90514d62a0c53a8a6d02da14ac2078703059a137c3e294bb0dce17cc2fc8623039e34b24a1c00b0b56352a44dc08f291120d60218007007e00e421980911286205424347598086001c01f80390866024400b8a41120226c42ed8a0f0eb2294c1338a628eb3283c2b18a4d0c12298a2edc32705bf0c5c0f44247a436489424b921c848b010c04883b91286121a0cec6a300860a84003829f007e00e421980910d2e1a8431c85a102f20a6c14a8279063e0c9c4b082df06c620d40589489033a176c12282471482283c44d89b11276061403192af13ba06bc9e14247800e00e400b8759120a091c4d947598eb205e43d980d123ce097c8e647b391ee061447e475982f249948df823d255d176e003800b026e5042122c63900860914a46893a848b001c01c80170bb626cc47b89ad126205b427280d105e6018c08b89a90eb2535c16481f50f660c4c1228f0f04be3cc22edc247120a23bc47e818500c623e40bd91ab08d249a2123c17902da139406881170eb2535c3d9824705922d7c5b38185237a08ec8d54247848e05ec5af81f70bb62d9e4f08063127d2d7e4ec8063126d176e0c282f31ead067602480070072005c5388a51138a24545668a2702da07dc0c282f30bb6254403189f302f60b247aa819c8bb70b2c066852d027e3c3ca1f85da906b1a841508007053e00fc01c84330d46168414a829b0d2e0b7c1b183b90b560c9c66687e885bf00340038043007e00e4219809112c2005c31c8279063e0c9c16f87e9039a303c41a833b073e2d7c268810316ce2be45388a5113e624544a880e1019a05ec8cb4b67801a040c5b38475127e24cc49d895502f61f54070919696cf240447c89170faa05ec8dd8d07236520d62d585a71dae0ee216fc043000e00fc01c8433012218e413c804900ce0194058948905be00340038961007e005c19d839f16be13440818835144e29c4528891515f225440c280cd16cd20d60068103106a24dc49f893b12aa23bc0c287d516cf03848cc48358a5211d448088f90faa05ec41a4b5f938a23dc23a893089a3159407f84d096af05e47fe47bd8e0e080c3de4b018aaa156c58a4afb8c7e0a1c3464adb85fe3c82554c3a10121295602185a706fe12cc2214a4396b600349ff81e8895f12bc0b04a07801a05e40808f29020d25862d6800d08ba157422f49438b5a00342d384b70702157c2304741802e006c00c8a471362178c0d3441b883614ac05586e529761d02451c1a70086001c0058031053a04640d28091041e108c0394885802e064c0d389b08fab034c06888ee8caf001c00585ab07d20f4c21480708b1f16b42d08179005a0a647e945458b4e100c1be42df88560b7c1dc43f3834e16842d384fd053a4e321eed1ab235e411c8da838b032e26ea1edc9cb139e170c4dd4345841e068a16fc043085602442d585a708060ca41178380854f4ff40b14043801616ac6128042844349e49548241236d06465568609142d010e5b7819100860b7c2d685a10cba08841ed91b9068a0fcc15383dd08fa357c0e843dd83220b7c00682210b5a168432e804307b646e41a280d302f2117c286805507ba250a1f9c3db05be16b42d0865d00864aa40c882df001a08842d685a10cba010c1ed91b9068a034c0e28b5721d2066c6af847c868b010c2d682df0b4219741ed8b01068a4aa40e285f90b1e43a21a2c2df0b5a168432e804307b64aa44f983f30c22064416f8007044216b42d0865d00860f6c8dc8951019a2454451926d0b0a002c0e889fb058a357c18f9151251204941a280b10fa90fce16f85ad0b42197402183db16022bf41f989f30a8a17cc0e8858f87de2b322a2c0430b5a0b7c2d0865d07b64aa21f9c5f525510f6e11083db07e60fbc2a243f385be010c1f985ad0b4219741ed8d5f08fa163c54a850f07b9163e003800b07b6088429981dd00ed0fce0c880430b5a00340bc845f0a1a01541ee8aa90c822a521edc22107e60f6c0c8804302f207444f98883038a090493c43f38322010c320896101a607444418a0687b7064402181792192090486e42218b56002c29b854107a906465b7804305be16b400680070b42064432e8a510442150429b836308be11f2110c2df0322) (ReplayFast.packedGroup 6 0x17414d89b10d421a5c0218091002e23dc0058327062e1a6c35184c30aca0ef44dd801b116e0b3406046a38b5a169c3414697808602442d685a722561a5a350c017053e0a8447b800d000e16842d3829509e213ec27b86a502061f144dd837f06c220d41c3838924711a5e47b89b3008600340bc80910ace158c4ea80ff1102271c122c669033b48cc90a823f24c1017602185ad001a16ac0bc829f052a0a8418f83170d461a5c02e890f048a26cc47b819d0aea02442af85670ac6272423080ff1102271c334923324aa0ab421d89b7138a0adc32486c88aeb10a421288b70813006c4dd419d853e0a84122890f00ba067434b86a300860a542ba8091085210222bac8f7136600342b3856301fe22044e3866920d11026122829f00ba067418f8327084e108c0e782c9937e272c45b8007001601cc4d4804f0bee40ca122c90f00ba067434b86a10d460a7c14d8295054209e418f8327059210242068429084a109c1228ba9124a2ea45c988c714d229ec10084e90b8e41d40bd823d13c215d4a714b9584c2097484444098086003404885670ac603fc204890511e6245c0718ace8813010c04885630ace22045678b8300322d9c46383bd081203025c1cb8320c52b3e5678b51170741640ca905a959f05e43fc8885240e2b2e0cc921e910b064c56542c9808600345208901059202442b3856301fe2e745298669244a48544429068859310a421284271752291c1648a56921f01740ce86970d421a8c14f82950542275448780430b5a0034048855f0ace158c4948a8501fe11844408b15159e0ef41238ac7003e2e4c12f9068959f159c4d28327062e10240f480c1147a23ac0c2807d003240ea487c295053e1a8434b819d00ba27542148425084e09145d48ac7165a2a14164c5c716a1091602e842308520a84164890e80bb0a7c02e82451382155c4ea424580ba0a6c1228a4d0aae298a122c2a1052a1a8434b819d00ba091435180430a8e02445678b950aae2e0a5cac92514d92e0e02e82950d421a5c35180430a8e0244150819d048a2b3c4928a8495a3111432e4acf803e0064567855711d610cc5634acf956610cc46a4acb832e097c95347f99706064c0cc92b4848b24442ab892880bb0a8418f832700ba1fe412249d3803a24323fcc2a100ba2b3c45582c9121e0a7c47b829b12020a54482819d0d2e1a8435185ad0b42169c0bd87f90cba51441be890d003a2e645cd47f9853e0a8402e88f7053624040bd81b9159e22ac003800b063e192448a8d410ff124965d28b92919346ac0cb91b48ff3010c0a388ef0faa012c86442c985420a7c47b829b1202010c003800b063e0c9c1ec82c90c92245456881cf11f201cc0bd81470faa4322164c8ab063e0c9c49281ff048b073c47c41ff87b2001c00581b902f6013c2fc807321cd0176567819d0d2e1a843518179053e0a6c14a8279063e0c9c3fc805d136626c44e088b7082a07fc0e689a9059207f412289bf009e232432489d30bf243cc87c825f224d23264d88043138a051c27280d10a4a24c475d8848848b010c2d3842b01220efc1de834707022714117856509ca27244b489d50a3a2f8a0ffc29f00ba2704567829b13620a544d987f9033a1a8435180430b4e0c7c1938317048a26fc2158091077a0e0431181cf159615944e589a9291225a438381ff059223244d64245800e002c18f832707b22ee202ec05d0ff22b3c0ce86a10d46001c005829b052a0c7c19383170032231c4618245172a2ee60e78072972b235446380430b4e0c7c1938317085602441de83810c46073c565856511c222eca4488b30e0e080c16488bf1193020c5f04245918605e40e688bb02f62e0c10f82b5119101763fc8acf033a1a5c35086a302f20a7c14d829504f20c7c02e8649048a26cc4d889c5174a03448254245972609145d28b9514e203448288195208d09165c980431482230c5268bb914a2105410090892092139413080cf022a24ec3ae81470e52310a02ec5ad0b42002c2d5865d00ba11fc1228bad88560f4a02ec043001616ac02e8486974b2e5412f8bbf20f12e56835823d20912e4e0bc8b948ff32b3c0ce86970d42001c2d081790b4e0a7c14d829506fa2e941b08b9308c62f0453489bb17522eb45a887f9032a41b25e0cbc1003e2f1600d88b69783169c1be8179175a1fe484a908d1852423a3fccbb90ff22efc11e89b3032a41423fcd04720e241e483a907304be125c6d487f8977329044d88b5104be065483c4bad8b4e0df4844907f185242025d2c5a706fa2b3c0ce86970d4205e414f829b052a2eb45d28bb9136622dc00d8bb116a22f0411e8bbf20912f06845838521192efe11e825f20ad2d460bc8b50974b29044d88ba9174e2ec45de8ba521052ef60ca907d070a41fa5dccba9174e2ec411e9051176706548244bb1a0e22f9c8374bad833a1a840bc829f05360a5453489bb148e2ea45d68a89043e2e565ca906c975b05e418f831705692ea600c801f11992e9e0bc8b9b17422e525d2c25f21792e560bc8b9497432f3c1c4838b25d12e6e0bc906d24e60e2493b4b99a0f2097c8354b95a0f606548484b93800e168472c4b77935a05ec4ec4acf8d46010c00585ab0dce10bc0488acf16eb15841eb4b6f84ba097c8d44b679366007c5344acf833a1b9c2178317064e030400582cc9597)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19a4515427982f2091c9039217244608fc5294267920a2a1453d8019118e226c3028a1280730f942be805d052a06842d685a70ac61a0c353800d0abe118415089250ace1a5c003829f053609e401c803f0766226c2ee8267150a284c3028a7a84cf16b42d3868302f2099c0c283dd141e28f45158881048909e60bc84d104f21a845ce905a89a305e44828a4111021a8a1f2c1a100860a7c14a82a107ca241430c8b6709a1186627d84250121134614d829507ca2904150805d000e05e414f894287cb068434b805d008616842d3829f05360a841f280910852109421388a10bd212344e48a5709a2171c52344d1a106176c0c28a0e891b2ea44e988aa87cb1a5c02e85ad001a001c2d08179053e0a54150869d09e213ec27b86a5020600fc1b0845d159e074c3fc888502160b36130947483a72e545c941a18d2e010c0068295054220d416681a103a60f945c9848d01221a742788b9502062e0a246c2cd03421a5c1f28b9303a620d402e81790b4e0a6c14a82a10afa24943a08b8306fa0974350907f12024dc406e856512e90f960e981a1106a1a5c02e8043000e0a7c14d829505420c9c01f84fb275a0244a3d831f064e0c5c1f281e9091a29345d28a56891b07a40bc848d123a06140f19153047e457a246c179091a498c8a2821f03c606dc44c937e891b06149d187b283a70a5453681a1106a0c9c18b81d309190f962d685a707ca1a0a0e9c32728f50686166883500ba010c0038179053e0a6c14a82a10d4a1a6c048892503a606842ee803f04f220b4520427982f22444729906883430a5414d829f00ba1a5c16681d30b8209e418f8327062e010c0f487b309a20614518820308262ddc0d0879310a2186437a81cf24152dde0c28a0f123b073c5bb44d194f6181c50941d3859a01740038179053e0a6c14a82a1064e0c5c0e98a4114da1a8401f85dd091b29ec30381e91425074e0e9883500861a94048869b059a1a5c02e800d000e0a7c14a82a1064e0c5c48e803f07660ea45dc84d1091a25825e0ca2315d2181457a4bb983d216b40068c4504cd2e66006800700164fda133c043090a39fc48a8b03144e099c57c4925801a03fc2b28102923b00340bc80c120f62e5482d815b01fd074e41a80430d4a024434d82cd0d2e0174003800b02f20a7c14d8295054200e40e9907b0d4229044928b952912406482d41d3906a010c3528091001616ac0e98b75012d24460bc8b9504ca42520e9c697052a52240e982950d2e52243d982a1053e001c01c82cd00ba05e414d89111482284c0409043207208fc81e491182f220b449247b394da061451143dd8f662412166c8350d2e017402185a70542005c1ee8091059a2e6448888ab003a24343a085dd123a2ee40058327062e2efe0f48098977352243038bb8973320d402183dd01220b3400b869700ba169c00c8ba911aa1d042ee88e10c0623aa3a0c6a7077a130c1c043dd8e82005c34b805d0b5a003400385a10b4e0a7c14a82a10d3a13c427d84f70d4a0e04081836108ba221400f83dc910b05e43fc8905122a221473f42cd864e20d400b80c100160c5c166800b0b562dd23a0c017106a1a5c02e80430b4e0a6c150832712021d0400f88c3148e030427d809117322efc2ee8a56977f2934193831703d22e963038a0e87cb002c193831707c92e6627d86a71e920ef241ac69705360a845cc883512021d0400f88c30866291a5ccc00b0b562e645cdc42f07a52e66150829b053e22845cc829514821a5c193831703d224964618a4d0016283c04c8185010240ea450c007007210cc01f483585420a5414f8697124a01740bc8327062e07a441a8b9b0ff2087c4508ba5177e23f44868607003a247421a88aa977f007c5d48a1b086a181c55d4ba59222007c55948a182f21fe40058433086202645dc81e3174a45148af88a127992ee647e8019117d2e960f18607228a457c45393cc97370a7c00585ab175a168400585ab0b4e17a44dbc42d07a524964828b67003210cc46348358f66061400f8019143610cc45f47c583c2284a350d07b210e08fc8354697853e1a5c41a805d0f8a1a9c35082a1053626c44db85dd124926de0038179128700fc41646978f8a20d414d829f136201742d085a7052a0a844a186968f8b1a8414d829f136201740038295054213c427d803f0f89250e2c68425084e17a435348358d420a6c14f89b1054201740038179052a1a744a18697085220d24a1c69d008626dc1508007053e2e6c01f843301220a542d6800b0b56169c4a1868297371a8414d829f13622e6602e89c982f220b24dbc29f0d420a6c4d8805d000e05e41508835807220b23e2c8f7001a05e408187c50d47416482e823f20cd1a8614f82a111ee0a6c4d88295063e0c5c35185750d421a6c41a8431124b272c4e0860313a920d647b85751366001c2d081790b4e0df44dd801b116e10bc1af8ba1043e0ad44db46a1853e0a8447b86a30aea1a8402e85a10b4e1a9c41a85e9137610d45e24835801616ac5d646a385360a7c4d882a111ee0a544d9805d001a05e435188350206271c3e2819d0cd22752487d229092e48aa41ac6a100ba1a8c353829f05420a5414d89b10d2e2704021809111ee0c9c18b856513aa20d44dd85dd0c06272a41ac0170b42002c2d38383003617a445b82cd10c91a8e1508295053e) (ReplayFast.packedGroup 6 0xaa668d85571a5104fe21184271a32348c0268c4d0bdd04461b383fa814f301c08b8d1d0a5216340888125176a029c3838e8d1a46006c2188d16814f16342068849009a346421588851a2e01ec05383108223301c68e8529081a05ac00b813f1a461c1c40d872902221a8209fc09d1a3a301c218842d1a2e35f468c8075067a013486740a9813a0c5418f8d15180e045c68e85290b1a10340b588350242049400b813f1a4610c4213842d1a2e35f468d8d1900ea0cf40fc804d1d9a02a42bc413f906a0c7c2c68125002e048406d83151a2a045c68e8529081a05ac383813f009a346421584231a2e346c0fc87c31036202c32f885118be03d468f8367071e11a425141f98aa2156468f80f518bd04fe3838d1d0a5210340b580a90af2049c4428c5f01ea347c2a883ff1a35045e68e84e11a2e10942188d1b027e348a07dc02b0b1a0b94170831f01f6348c218842d1a2e045c27384e91a4a2ed4324889b064a0afa08bc2e705ca0b84603802b01f6348c2168d190a5a10d45b2804d0862345c2c6840d05b6345418f8315014e02a43f6811706760f8208bc31505c20b9416d8d1505ce301c015840d01f6348c21a8b65085a3464026852d063e16342188d17014e02a42138d1b0b0e05ac63484870c92349438285791746152c68f84451a4102a60e580a9022301ec44240fb85ca0b6c1708d1505ce301c536802b0b1a161c17382e505c2301c07d8d25022e1bac69481f91a3214b40888d1f088a12220fcc4230c06346a08bc2e505c200ac08b84231a3604fe3018d28822f0b9417080fb005615fc2c382e7180e34642968117088a146208bc2e505c2349468f8d2902231374383802b081a161c17382e505c2301c0b582db1a2a0bc42f085c30c06345c2128d1a81f71c1c01585870c921bb418f802b0b1a226c33086490d5a10342c382e705ca0b84603816b13ba0b6c68a86af0d861afc8108d291a92176417884851a2e10e42228d1f09b6154c37e888d1122203441084a10a5a0d9c68c84231a3500ae17082e505ce301c190802b0a3614a42918d1d1a4234a407d8d2509ee02442af891d1a3503ee17282db05c234a41738c070056148c69085291a3a16442b9851b05820c8418a894318be158404884f509f22ed44888d171a3e198c68a82f10b8603ec10281f916ca340404581ec80570b941708d2905ca0b841768d23027e00ac68b8afb0122044427b8d250b860f8a088c13f15f6024417282e10056345c1768d23083a0aa41738c0705b634541608321062a044469285c3022d044626b816b09e213fc68f8bb5106a154c40c88490eb601240938c5f02c2036c08880170036030c5b242ab8d32024208bc2e505c204fc1738c0705b6345408b8acf0121045e17282e107c60b6c68a82f10056345c27382ed1a46107415482e7180e05ac1608321062a16142f08d1f09e62ed441a81170aae156c68d8c5f0b12344c33280fb040a07e45b28d01011e221208bc28d02d6206415588490eb60814024811716ca005c06145e18aa6198c410889110d61bf434486af0c721bb21f1c2e505c200ac68b82ed1a46107409f853b0e7a024468f84f90aa6198c3638bb485db0c8431042a985c20b943808d28827f0b8417282db1a2a0b9c5a440a7802e006c0928bb480570b9c17282e1180e0b6c68a8afb00562c74048402b85c20b941768b6515f60b9c60382db1a2a0b04190831509ae13ec27e89c91a4a2ed4146888500f600ac3b48117009201343ae8d190e521a84691947b075e0fd2015c2e105ca13f45da84fb1a4a13bc68f82e7180e27242be82db1a2a0b04190831500f600ac02680a71a3204ac0938d2118be058406d82a90aa20f0468d402b89fa2ed400c8cb5139204fc3b687290056348c189c5e10c450bb617382e505c2301c0b582db1a2a0b04190831513a62ed45b3857d09ae13ec27789c91a4a347c382828d07c6005c06180c1009204fc3b5876f0ee21d6c3458c5f011602346808d1b05da2d3c2a883131a4615e40fb840f196a34642f08e8087c70a343828769024e01244428c5f0186022c0b080351a02036c65a82ed03ee0f8a5b3c2e105ca2bec17382db012234545a4cc07163b049c0958c5f0ac234824e9c31f09fa274a57dc2e705ca0b8460382db1a2a2b3e29a8a6d825634824e9c0330249272627a84fd1069250e17282db05c234541738127180d249633186fc923b180c488c6211a45226e32486a8910b049c0958c5f1a4215840b14851824e345241ac835176a033c68e483581a603345db47e589c62bea3d9c59d27ad048e15084ff02451d165cf87e10e891e4e29c86e3885602420bac42f02e91a9627f82a10d511a8e33486fc8d4310845a4469d8d364a4c0e290e08d3707040df9110850b0a1458e469781a2107c142830e89a30f642fc833d06ba441a1f2c5210dc61f9428443dd8c5e12e4230429f83c6456213cd4170b222d1a133c1991af235b2122c337272a39d20d0c429281101762ca8d7f097e1014201845b184a133a01cc29f05360a5415085a7001a16b402e869703420f942bf857d0abe159c2b1892508c21a0c3538039048a24145b385dd04cd09162d685a70d06091444088f301c6245a122c17904f20f7400c89011252091448b43dd82f223ac46d8245118509e600b8043064e226c060844304f2064c0c29215147a)) (q (ReplayFast.packedGroup 6 0x5ec0ff849116060d1c24286c7077107fe2fa8b2d0bba3a02069c4db06ce104480087c28143169c2d686830b561b2c17f8179186a16842d585a728e600e42d686cb0d921a0c17f8c21001a4fe408084ff0cc2010c003800b0d5e02842c581e900ee0c946148bc10abe024430c840d1b0a10a41af81ff0d26121429380d309a22b343b144d1800e25f41108a5114be24ec52384d113b925f6905897d0c0a27fa4bec5f70bf22ca2110c17912320882069cb0315be282c4b28a63166e034c2fc897c83ff001c2d0835f034a00f452b8a390c0a2b7c0ff8a62947328e450f4a5793962aec4ff8bc714ad0c962d385ad0d0616ac36582ff03d251cc01c86c9001a4fe408084ff000e050c19281a50c3e144c5e08425085200f25e0cbc1274618243038b2c95c72b8c4c48c3915e90c962e5800d020200e434983249873136c2ea41ff93aa282c59b81ff11d528e64d68a0f13b222fc0ff8a38986f05e46694c3586420ad2614c00b0b5638c41e94c2789c2136c57c4c2182f2459a606c2d905692b365668985181a2b7a2bac017034e048c246857511ed134602884d08e0f1c1c3828b24983f0e2c60f819903264afa60fcbb12135307600585ab1a96102a5dec3010d952ec65de8bb0982b158463842f385e60bdc6d74c1385fe09ba5f1c16d0aa2037c3a34bb3827240c2464cbb317c62322607c95b126e181c4a74c0d89c2175259fc149091e22040718904967b259449b8609129d2cee299855d01210ee627d83b8902f205c59f8b3b01062cf25dcc01f1772426c0ca907c8adb157c28783fd012113ae2b684eb29b2044a605c5bd097a0de2603c23f039233249e3467d985a18dc3e4867d0d0616e44344b4383ca2d0a602c5f10a2e0f3a46fca2f11be10bc1664bfba17e07148a747fb855a08fc3fd93c6976b08745da8241047e43225fbc4bd080616f430c837e97d708b40f191c30f352fa631784608267373c1598132836306c4a4d4299853239f25f3c209060a07a25f2d39126ee50324e4c39d13910da604b8369013100be00480030b6a00ba426c1e31be621346374be3832606648e24bd5a33e2f548d4446788ce469c91e846924a5119e23391a108da48da5f0c19916412f7e90992090482465a5ecc88d101a129a233c46b08ce46725ebc08d02c92f5624b91a0979f14641e74527979e2f54293852918792f565e78c390a5e391a5e7c5250a5614b4620482182de20825e6c6490a7612125e5c7b510590a6e170829a9793298c5268609141d2f1e0bd838a978b03340678a5087172ee45d8838b070e4a42142c4e505092ee68379285032e49925d9d0511766411a5dbd027206206548144baf89c213a45d742a189fe0a843554bb5a1d2384c87d4ba98a7e1bca325c6c519210a6e14d864b04952e9617e86fc974710d45be4b9d87a6145430c40f18a2a03c25cac5f1079d00a600a802897270f9c0484b77a75a1a9c23b83608d7f17c41349259282e109435f4b6f83ca351a0cfc3fd033d2d9e25b8b6588f602420b3c1fd02cd2d3e1f583e70806079c2de8eff01212d2621483d28e1701c4385807295a318a43628ad0963b16742d4865a95f7166c2d2865a959f1094219809694db09946b549d387fe0f4a4e4c5b306fe0df440485b30e79250e1bf941d06f91f5e2da847f0c520d6c3eb8360924b505c1f68045123b16741e949118b4e010c1bf8d8506660242442d463195521ae132886690a30e046fc8278909315847be4819808e320a402c00306c20d742cd83c506f91ed673f819308f91e9e13f80e1022507be18081ee867f011419f458b85aa162a3b8c7c30edf202c251476d8abe108c04844918c82124406987b48ed713ec35447698b7617ac7d485e68ebb0ce4389473d8ac61cc2393c5b30026302403c8c3303aa13b429c85631012024236ec04506451b1e2dc8faa8d871314201837a8d7f17c412683470a2a0f52351c2230f4e3daa345c62f08be117428584ad012119ce00785a70b4233541b045d3852a19cc2e98cba8177085405d468984be395a311c80d11190c7604f831c8bdf07240c145e1a51e08fc9a341ad897e167c0d684608b2f1b7424345898a2e117a2bcc45d0a1603b22b9c1a90e4a4f922acc83d291a14dc366454b8aa6249228fc5530d450f8e16a82ff0e4d059e28f804b02cd0e5e2f8859686770a740d1431385ea15640ac41ed862a0c840f64311a90a081c18a81ec85db30cc1cf8e70859b082c05f42bf873a1b3c6ec8c270ac60ff4126809107d60d6a154cb6f059a46620fcc5b50c52392a0f8c47b03e20d8c72580030b520f520f8c47b0b3a167c0f8413f86ba0d6c002859f08bd045e22c845b0b3e38e207dc3cf07a2167400183628153085c18940a78bba32ea044c6490d5900ae17282e105ce0c7c603816b005610342c680fb1a3a14a408b80a716ca10d42198429085e348c68b8d1b1a321c1c19e8089106a048409281f9002e00c440d8cb50cbe171c1cb408985ca0b8401580a716ca10cc68b80fb1a3a10bc68c833d086a348c3838429062a0b6c68a82e7180e045c294857f081a161c0b580a9103220140958471024e2214690843918be022428c86c307a502a617282e10056029c5b284290551029e18a82e705c20b9416d8d15180e221418a82c1063e0b9c17082e505b6345401580fb0152029c603807b027e) (q (ReplayFast.packedGroup 6 0x1b149f882f1006e2674331854b111a51c43ad87e512ea028408088f304e622045c0828d24aa11ac08940a188c6163a01bc9a5001a002c00386c527e22644019817900720284334803712f102860bc829b12ea003400580070d8a4fc42d6846308ba264401980a1020e25e410f92332612220424c88f325fe0a8460481228143003400580070d8a4fc40bc8039006600de139826f140e0c5418c8971039e06bc4b64033808616b400680070b42002c0bc85a70d5e19843419473007200dc14d8033014226444d289750aa61c040fb845d131a136414186c50abe4fc430c82f106c21bf444688910eb60aac27f86990d2a0404479847d1cfe1b6c1428193034a25a2155c55f00861db40488985081a10a4292882111650a0e2d685ab02f2321c36941f7806600dc2d394730086003432484f703ee2fa424441f789ee192402180070b42157c3b6861901220d7c63440a18b4e16b434180a1060a00dc2d5817903ee1b4c16d82b483ef00342d685a728e61a0c01c80a1060a4fe408084ff0066010c2af817b8122034e1ff81ea814300cc2d39473006e00e42d686830cc2010c00680070b561abc050831505ce0b6c9fc86d30202157c27f861901221db420687c11c860a0a050c5a70b5a1a0c0bc944f01a6169ca3980370066010c2d6800d000e16842d586d30abe18640bd80910eda109c1af87c1179a4e9405080330b5616b4369855f00860244206876d0b4e51cc30c80370d06198400686af03ee040445193db05070a0c556812712c90a0e1418a95024e2542141c2830baa13646138ab8850714a4292894a83ef10a42138039000e05e436d8575034a073c01e82c882f7010c34a86f481a700cc2d39473007216b434180430b5605e40bd80db04da0bfc369855f01a6109c155861c81a7169c0199473008616ac2d68683007205e40bd80db04da0bfc369855f0c320dfc17486db031a00dc58081690536198400385a10d5e17a40fb858d084610a4044835f007a0c940e78701174a295c443860501a507de2d39473008616ac2d686d30abe18641bf818d160205a40bc829b0cc2003400385a10d5e02443e083c109fe13dc34a835f007e0c943808ba5110e034c0fb828303c239fa141ca9527b229420bdc5a728e600cc2d686830086002c2d582c105060254214817b0d2a0244177855f0da505ee0bd803685df05e4a2742c18066169ca3985ad0d06010c2d5817906fe18642af82c08507169ca39803700660a0c0c68b0102d205e414d80390cc2010c00385a1001616ac35782ef07aa30743628b9d0b1a10a42f4803d01120c9438082fd174a2244443877701a633cc30288e0864b001c2d0835f15be2b1c581833d183d0bbe01981790b4e16b434185ab07820b06a2786d28507010c213861d01431a4c37a4033801616ac1eb85a728e600dc2d686830cc21abc362803305d20c6418280a1134a26243048970814300e405081a50bbe2f02050cb0102f20a6c0508aad024e080e41e8964814305a43808ba5110e028430480d3941e26b4160820303f628c454e89d881432a4452689c1144607dc9ec4033806e1b140bc85a728e60a6c01c85ad0d06198435793f901b600cc05081691602034c141870105fa2e9444888870eee056403d81eb167a2f24173806d03e60b043048a9127b22702160ca1727b226b2141caad14c625944ea82ef05860b9c14182c1153a1cec07842c195ea05a459687bd0ee6056403d808303d628f2069c0a1006e169ca3980390d5e034c556896505ce01b4107820901e3282c0d78a3c81a72c042d385ad0d0600e49fc80db0cc20bf45d288910eee056403d8577107a2cf2050c1790b4e51cc01b829b00721984006800700161abc9f88991134a24b44c4897505e2154c17386fd00da221c0508969041e082443f896c814307cc38082f127b205bc30188b304322662019c00d0b4e16b4341947300724fe408080db006e1b14330800700161abc05080f101a6154c01986610d5e0bf45d2812711222a443bb860902b2285c03d81ea80674fc417886fd111e1ca44c4800b0a262e1400b803312d222cc04b8415040207ac056808112e103c601b89a50d8a03c20bdc0430de9028605089a501e3049c55640a182f6034c0508a89024e2602069c991024e2a62050c00d000e002c26d80a127e22624178836717b21bf2050c4db174a049c4468a91101a0d9c25340378b4e51cc01c85ad0d061984021800d0b561abc36586c905fe4fe406d810109fe02843b6803703fe03c40bd82c101a62b0c58889a115e2136c1b38bd917490b06496895502f61d644a38ba509b62f620ffc179181905ee2b5817a81a700dc2d380430b5616b43649473001a1a0c01c86cb05fe4fe408084ff01421db433086af0a5e03c4069817b8ade154c2ab8ae31571034e2d394730b5616b436586c90d060bfc006803927f2040427f80a100861db4078852f05a605ac01b870101b619840bc86af01a60bf45d2888b112252ec3bb87bf0dca056431c86ad056a459c190807b0b42169c2b88e33241617a4304807d034600c446a40d3932226240698980806f169c02185ab0b5a1b24a39800d0d0600e436582ff27f2040427f80a10eda0e0406d866102f22c544d28b3715ea15540b48703056a459c19082c105aa0b645058a6312ca14bc0698ac7085600dc0a189d50506) (ReplayFast.packedGroup 6 0x76c87c41ef801a04042d68007001605e40e081c524ea437422e940f0286076e6a080b912d506be5058663140506762d585ad0d96125c006817909fe226c22e9305039e49d495981c103c227620a2c497093e00340bc87c12455029e0508037006200cc02181790b4e029c139814506fe0e040c28159080618620c2c6630cce2a120accb330cd229fa0a2c17904e648a40a28b3f150a198c1978a7e814f00cc2d6800d0b5605e4503810702020a4c091826f0da60c5418c81db24e6029c97d81cf03822762053c17902b1028601b80330b5a00342d581790142029c5038107020228ac14981230da6076c0acc1e12561029e58a804302f2169c1398a750cca0514586837f070200e427d80a708862c240f58605145505160bc922904ca4ac2089c5a706fe13ec16040a180622c5401b8033001a05e43e081130142281c083810114560a4c091826f15320c5418c81af039e27da050cb1502f209cc53a8665161a00e435480a1162a1994586800d0f820bf438088a5160216b42d5817901ba48ac0a284630c921b24280843c828b05e490b800d0f8248ac90488a502d2001c2d08af909ca48bc0e089f70e2632c412281d1271e506c1c1925906de368c913841108ca1d1a089c0070b4205e4089827314ea199458684f709fe13ec57c891715720d8406e9227028a0e14918869f2459044e2d6800d000e16840bc810109f213f408c84ff0b1e2be41b083f314a6196c5e589c68143048448b403780622c04019800d02f21abc01b92b90142041c91988810226038c12c8917162a2e94446947102b20aac97f814b22d6010c00585ab1aee0fdc1eb83d3012e1454217809082b3001c2d081790b4e135c27c84fd09fe0dfc1b08ab9161a4bfc97983850d1d044e0198031006e02840bc800d020e48cc08986af150a29d459f85ad02b224fc0948a790d8a076c54192ff0a5e126424985d526121034a07814282b3010c43141138b5a16ac3658a67024e20f449f40a182f200cc01b92b9006216b400685ab0d5e09cc50381010526048c13786cb05d207bc0938179140e036c95c8b0104062e94448877702b2077c41e8936806f00c4019800d006e0614089819d0141076e2d381da81431abc050800d0b5a11741138f9125b1089e152822703ef4f9c3d74113801a00dc0198255020e00342d6845d109e044a0c2c00d0b5a00dc22e80310066061412a810702260ce411d922503ee0ab439a423b81c60ab454c41db86fe13f41604185a80a0ab444f4037806e06140ed82ad14cd076e0c28033001a05e41398a0702020a4c13783150632076c0fbc2ad03df078450b41dba4de0ab497181cf0382278a0c2c033001a06140cec283020d06161528037006200cc35780a1006e00cc0bc8273006229d459f829914820614937823d23950616019817904e622746a140a1960205e41398a85174a22443bb82fd244a056403d81df0142284a01bc03102d200cc006817904aa0bd408381db162a038c912825703de061450581f7033a00dc53141f7a42a07040dd8f4d0d5e18e40fb8b3705a23b043704185a44a002c0bc82d722ce0c5c18c8301039a28f40c281df13aa450c42381a283ef48540bc82db056a497c18c81c11b6507be2d685ab02f21b2c556821f050a298a0edc463160216b42d586af174a2234a3881ef244a48540ed8257055a1b2c54c86d50ff649843248aa509ba1a320f7c0dd01c6097448b926f05320b0c52941db96022e94448877705ea489490a815900f6077c01b80a10586283a050c179060207b415a403782f20b5415a8317049100c601981790d5e26444d28037131a0284139897905ee19a428f888d0eb600c40fb81db11e6220426f827f0f4e04549129215032608f44b48975052e4e120edc033134a00dc4c680a1006207dc4c886af02f209cc4bc82f70a3e224c3348701053225d4164817904e625e413d8f4b244a485411d8c1b03b606ec0c7897112da25a414e81ee859326440bc827312f219a412e926f058708f415441f7932205e413989790cd20034919888111e613e415592ff09321f040fb42ab8086169c6c282058702100c048403193221abc4d2803302f20284139897905ee147c4498669006e263438085ad001a001c00585ab0d964fc4155888111e60a644ba82c304f6087c7d692b924fa306c0f981bb031e25b44b48a9d067600c44cc820511650b0602185a71b0a2d141c042ab801a002c00393f102f209cc4bc9233043e25d4142c6510059028601b898d134a1c044c88553006616b40068007001616ac0bc86af01b6281c083810112e2095414984f905f6048c36586d327e2226c280899d0cc613742a5888d112651c440684a50142078495c40a182f211043ff87b104460a1c161868d1b5a08fc60d81db24dd00de4d28991006616b400685ab02f2118c22e80a1006e1b4c4ca843b03ee09cc141cdb1024507de4c8800d02f2041c4bc86692612044e96c825d24a902864d28991006616b400685ab0d96268405080390246041c4bc8669022618e43208c3712e9044e23185ad0b4205e408993850cb9048e0bc8c128143268423189910b5a00342d081790caa267431d86630142044c56d8106822705e498b92e704e6498412e8978814300340bc810111e609cc4409260806f00342d6846308ba264426c89a50066001c00581790d5e)))) (q (q (ReplayFast.packedGroup 6 0x10ac07881a703b60a6c04486eb06c201b41278207189e0264607832f178a243445588f7003a2ec2127c0070b420d842e081a70016295c6a0883d04ae0a1446485c7178a24320edc5ad001616ac36586c9182a0a0404c8191864207a2089c09307d2044a0c2c3151c4d044e049842b084600c405680390b4e36142c685a103a20964089818503b617a4356824f050a012c50589ff0c0627ba0c2c09308462f02089c11303b62f02089c1d1000e16842d385e9007a095c8729031032643c2049c031015a00e42c685ad0b4e1abc08986830d561aa40c8824f0b4e074414e81850b5a1a0c20680931782109416082c9165a2c244708abb15aa29ec179895b0e02154c0b784db0a3e14b443842c98bee2b7c3028a1e858305e489390f321f2097c3e24093801616ac04983d2830b282c4ff81850c06024c4f7429d85920b044f5428182f23ae2127c0430b5a16ac0a386eb05b21b2a0c8c57f000e168400585a700e601c417181cf0632083c10381630bd2109404c4113801616ac1e98031060e15fc1ff8162815b00c4056800b0b561abc0c88bad0062169c2d68679015a05940ac82fb0d5e06445e081db049e0c2454681eb000e002c21b803d05de01bc140829d07b6044c599860316490a7696f92a7217a448c0c981bf17c90a06005800700de253c46a8ab315da2ba44f7804b0b86448a0c8c5a70b5a19e40b282fb1b0a0fdc21184250322024e04981ea832316842d385e5000e0d7c0ac85ad0cf2064496f92c525a20e145638abb0477181450d4191800e16841af81590b4e16b433c823b03224a2c94b838503c2286a11dc5a10b4e17940ac85ad0cf205e498881e1147a28ac51a8a311426286c2a9828104b6218432741918b42169c2f2800706be002c0ca83db053a06941078073030a1a741b59339038a44220c2ca0b13fe18144ec416582f20c1c7904159830a056458640ad806202b42148bc10612381a056c5a70b5a19e42bf8031001a001c056823b02060dbc01d83b503b606440b28317063206921b7c57f03b606440b283170632068a0c2c185162a199453a423b860e2d5a0edc309047502b600585ab03b6228414480ad031f044c59285c7157d044e2e285c9157502b64508289091a093c2d385ad0cf242f405689171252198c49040ada0ea420c0c785a71b0a429c2d68679217a2d44206803102f20dbc58688e514fe127c183826f015a176c0ef811286df42f41b788eb0cc6236a1b7d083217a2d44206803102f20dbc53a830704e609bc06d85db09aa077c515436f8b4e3614853857f081a00c40c2849f060e135403d81628513093c2d385ad0cf227544e788b7138e23dc1ed89bb0cc6006c85e427b851a13aa0c8c0070b42002c2d38099084a179413d40ad8512080405684d50e862c343ad819102290cbe0f588c9139626b4192c60713810bf649989dd019a23e2160c2c9058224ca17dc5ab001610bc5a442f58382438a164c2f500960b2217ac8af009e252a178c883037e070486842ef8086002c2118099279207a216ad34d070e42e2164c2c111a10b0e87990e7032640ca160cb6900a222ea155c8bb003623e2142c9330eb21a72141c1c12171095e4e389a91382095c4dd427b8076069a12cc8db11762354466825786ce1a72123c5c925bd091612d8df0847708240f44227844e25c404088b2844f020c03f88be8407002c2d581ef884e26da0edc425175906be217835e833b002c04a84290135064626e84db157d05162c68043000e002c2d584870e220f9c1e94143848e050c968849925b1050e24d849f2591048e12f8265121d048600581e903d6082c04b40f1800e403a050cb830142064c56540a19706481c0cb9210806f16842d6865b000e0d8401b847d07162ada01bc8c90b4216b432d800706c205e401b8a4717c220b201bc5a10b5a196c5d38c1f047a294452d846d08d217249ae40338066065c0cc9144806745340c9915a806316b400685ab02f200cc01b80a100622c54078827314ea097c1308665161a00e40908a5305361b2c36482a5186e1404326845d243a3704112412182f209cc53a826104be0512089ca3d0cc628d2018c0a1006e00c4580803302f203c4139818502b2050c08986690322048c31c81210d8a192453c8a7109b210ec28e819d100211cc068832f1209067635788130a1104860bc8273030a05640898669032208e409186390072010c2d685a10d5e197454184f70242218c59f8905127e1efc70d8592832319a40c28159007205e49c28a40822705e4139818502b200e42d6800d0b562a1412f8261028a298c61b829b0c9a1b2422e8113048d05161619206828700dc019817901e209cc0c28159014216b42d586cb0536050c5428aad043e298a0a1c037006605e40788273030a05642d585ad0da6044c365829b0062003433481230c921174197817904e629c45208b3f120a03445ea4123807205e413985ad001a001c2d086a50d521dac59f84f706c211742338a7081e30284019800d02f2281c08381010526048c13783150632073c07882ad142e06443028a911c622a82078c0f11559029e053823d047e47c2053cf512361028601980370142029c0a28a07001a04040838293024605e41378315063206742d585ad0da6125c0e781af001a04042d68007001605e40f79279260a06fc22e940f0286) (q (ReplayFast.packedGroup 6 0x73c7408091063e13c41a285ea82ab046c0aa81f3041e059a101c031008616b42d584ed01220fc46a684450d9107f6057800b000e00dc03780710092046407e80310aca2a7417281cf03e6083c0b384ed0635059e2d385a10bd2001c01d811b119223dc4d989cb137622dc5d7827f083a0c3a057c00b000e00dc0378b5b19c502ae222848507ce0d7a01bc0370232001c01d81fd0b42002c2d581790b4e02ac14d81db0bd62d6c740811328f502ae01b80ab0b5a16ac36540ab82f22d5201bc0ab006e02ba0aac007007616842d381450bca00fc0d382a2828b16842d3803909e2059a01bc155006e001c08c803b006216842d384ed028a076c01c8167a86e1ab20a2c0310aca010c276809102aa04642d685a10b56076c32486cb0d922b440a2415580621594021800b0b56055427681ef0121055608d82f1015500de0038119007600c42b280430b5a168400585a7063205840b18155042e083404c842714aa024427684f1095e17ac01b415586420a040558119008616b42d581db0d961bd432480af82360bc201fc007007616842d381670bd6232401f40ab83a202ac08c8007007603f44f089e7117624cc15584e9015e07f44d4823913ce16840bc85a7005a055406789f30c9a17ac50185c9176505560bc904b208e324c82940af926605e417e89dd2092412c8238e8d0596096c10f81551b3102ae08c80fd00621594482824f121a22ac20f88ef000e00ec16c804b015607f447b848d04fa02ba0fec29716b6068a055c8ab11de012c0fe81b9121a107c003803b05b22404101848d11ee095c0d18317063e00e40b18281124201ec484870501561ca41754257864208241408b98849f074447c40af9d0a02ba101c203204e08f4812424584ba097c13d420382f241b40df902a815f05e416781fd009602bc81482452055076e003803b0b42169c2f281a703a2076c4dd88f7135222dc1ed89310036012c81841db83a216842d385e5000e00ec2468bb7031e420c85c81c5112e07146c341cd808605020acc4452901048e86390e721e64484883911107f20daa08dc257058224ea08cc0310b56002c02180ed0aca13bc5d6809081fb00c42b28043001605e407e8831060e1b6c08c80ed09de02442198bbe823300c407e817904e60c1c1368293000e0a3c2b28291008608dc33a8831001a002c079809102320c8c26641198b4e10041be40f38b42169c2f585ad09da12c425680378cb600dc0ac89b0806300343e08030815b029c97e830d24e5024e05392fc8063169c2d686af006202b408d809300860244091811901e60dfc27d867882cf16842d381a3034e085c2f241658c421792079c6af006202b408d80930086024409181190b5a001c2d081790b4e1a0ca3980f309f613dc34c869506c203c401681a702b2291c52889b1120239fc23e88c917720654234846d26b905660d38179005a001c2d08361105a076c0538159156e093c4e2415982f211f43da8b21071226ea08cc5ad001a16842d3828502060ccc48884ff281e13e408c858f02ca0fcc2f58037138a273c4d989c7136227543f282f71bbe147a091c0930086046c04880310b5a00342d581790b4e058476186cb062a0c6418383090da61a0c0b387c104064f041e0812302b24c2495c92ff2466078424c8a2a82b300c404980430236024476185ab0b5a1b2c0b0831506320c1c3698167001a1f0410193c10782048c2d38683107a001c0058071039a0a7486d8f9121e9048e2d385ad0d06010c003800b02f205940ac84fb09ee0a6ca46870b039a0a74091420382c20c2418c86211781059e018811b02be169c3b24123800e00ec005806f02f2048c17181670406095c15490cc82cf24fc4f08a6914e2231c20f80cf0a52006c0b342e38246436c81a810b21a9050e31f8b52824705e448b89050246050a16cc16f02da22aa091c12321b6097487e42c996b651ea160c257178a2402142c1792711059633084ff02ca056208dc031001616ac2b38b74815b02b418f8317012600c40218281050a024408d81608513123445b840911ed093e0bc801f07162f8448041db82f22e843fc89ba807f16842d385eb000e00fc0bc88f7136226ec1ed88b70036208a056c0ad063e010ca4640ad863e0c9c0e78039012600c402185ad000e168400585a703b6093c14782c107ee159c04880ad0dea196c1268cd509ea00fc2f582c928f601bc144848d07ea0a74816902f2052409c1b59030859302346cd42c1849e0a3c0ed831f0072024c01880430b5a168414082590cb60a1404884f5064e00e42d085a70bd651ec18b81e917810a162d685ab0ac21b4a12cc31f00861bd405642578faa1d5c48a424f863e0c5c01885ad0b5605e412785611d4d093e18b8031001a4fea0edc31700620034148810303b6093c2b38bd6849f002c01885ab16ea00c40068291062e4fea101c17914a62904091814283b7001c00682970522040c2d385ad007219fc0c6831f064e073c0498031001605e403781db0ace080c14e815921fa43ac87a90db21aa09741a842038072010c2d685a107820fd46ad824d0cb5076e0058317006216ac1eb851502c1024e10180928227109c1e940ad863e0c5c2d685ab02f24fd2049c2fb012600c42c680ad0072044c2e086ad0b4e16b43558683060e4fe40798d85000e168400581790846) (ReplayFast.packedGroup 6 0x3a6201cc03f008616ac2d6803900da0bfc74c406382b201c42c8403f8072018c01886bd0086002c2d58179062a4fe413784c701ee12d4260809100ee0b9c244811b017e0f4c0768429084e00fa03bc03902f20c54137803127f2131c02184b50122130407b80630d7a059c244811b00ee02fe217842b085a00fa03bc03902f209bc01893f9098e010c25a809101ee018c35e800b0b560f4c61480ed085200fa031c5ad0b5605e4751828f0b1603c41254039800e00cc0058185007201dc031831505ce059a04acc751771018e00380330016061401c80430ca500e635780310066018c0c281cd007207ac03d8c8f000e010c07685a106be158c0bc802d012a337c08d84f302f502560bc802d053a001c2d0835f219a434c86490cf176a0cd49e989dd1186291c49d8a4910660b3c0e081bb067a106c3224039839a001c021803100c603b42d0818506be158c0198037001a05e401c801701e6024427684f109e6025407f803b031a00b405f811b028a001c2d0835f02ca08040d08b6b02860cf402889e6828705e40168a4914d6050c56c41a196e2251a0b2c9d9126e014450f41458ffa433c0f08b7e81e705e42148427033a0a7403789d91462287c2fb822102c901be0f181e1218100e60e681850062018c2b1804301da00cc01b803900de02540488429084e086a04ac00d09e603fc079406f8ac6010c07685a10b4e01bc2138d67012213c42f5406f800e010c07685a106be158c2d385e9028a02540c78429053a439488290f100de0cd47fc40958086024406184f303b500e60e681850062018c2b1804301da00cc01b85a1001605e42d381a1034e0a7404a81f30676068c01c82970bca109c0488c1d099e12c408d90d52196378486641f3808616b42d5817906320c8437a93f483bb082416f81a2830b018c02185ad0782356a079c4ed09e605e4003802d023613c424780430b42169c11b85eb01e623244d981dd16a5018e01b80430b5a16ac0318121062a1bd45de4165805a283a078c2e10d9503062778433012102e601885ad0b5615743694063806e00c42d6800d001616ac2d3832307a60f5c28a8063178210b459d406389e213cc33d80ff27bd00ce01880430b5a16ac0e8803300ce018c05c84ef0866061205cc033042203040b280b91b5603c20eec2a923b2474c8d6919b16c246f205cc1d10066019c06080b90062010c00585ab09e602442b183d282cb074401980c10172019c2d080630062010c2d685ab0b4e05942f284f1030b02442ae81dd0da505960e88033018202e41088620818306140e8803301820744019806300ce00dc01880430b42002c2d3819d0136158c04884ed09e213cc0b281f30bd608ec4648b63023508ee00385a106be24c44e288f7137626fc067833d040307848df4165800e019c2d0835f037205e45af8a1f1436289c51a88fd067a033c8d791bf209a473400f89ad27720d1412282911425030603182110cae0302024c1e122ad00ce01b800b0092076404a8031006613bc00384f3007616842c684f10b4e07cc2f5828902ca080470e818e8403077c81f4165806200cc27984ef000e00ec0f982890b4213c42d385eb2106063c018803309de168427885a7000e13cc01d81f30bd6163470e4049806200cc277800709e600ec2be85a10b1a1cc427884ed09ae074402485a70402083c0b281a68403001c01d81b90b42169c2f582890476426c19a8201030b0614546423b8b42169c2f5821f040e51ec0c7c18f07b508062d085a70bd60a24003803b20ea22fc50d8a2711fa26b410086972731087e50d8a350b9226b20f9c4ef09e216842d381a7068a179418f89fa811313843a24033806207cc54e85a10066169c021821f01da0b9404485e8843f07cc54e80370016025c101c1eb178100ce0f982e50066022610781ce8067061410181f305ca2a740dc8037006216b400385ab02f22a3401981fd007a02241178ea681132a340f98a9d0372080c3738033806e002c04a80310086001c0768563007a024421180890066078c45f801d1435022600385a106be002c04a821f031e00e404482271332238456a8abb165a2bf42ad8bb10e0213841b28744844f171c11d8ac6843f02bc841943b2135080e0f982e5153a387c9d241ff83c2456a0fec00b012e07ac07a8033015e40e40ca903a83e716b42d58179030a459c36541678b5a16ac0ff86ca82ab12c40484119864a272a07ec0310b5a16ac2ae86c881eb089c0f18a22815f00cc81f40378b56002c07e8037000e010c0188565015e03d45cd80be81eb02bc07a8c15006e00c42b28043000e002c08c8091085e055403b8163062a15620aac0310aca02bc0c28162823300c427784f309e2163405780370aca16842d38163062e0c64060816501e103f6057803700621594021842901221d24259840a817f024427980bf017a085411b40f5815e00c42b285ad0b56058c18186d2815f00dc046808b015e16345be8bc0815f00dc04680310aca010c00585ab17360242055c5a10b4e17940c782d5183d01be2d085a70bca069c16183db224100de0188119006e03d402f803109e6001c01e811e806f00dc41e806f006d01c627680aa80df010c2d685ab10c61b2a01bc119000e00ec07e80310aca010c2d685a10016169c01b804900e201bc05781fd040619740aa8213085a))) (q (ReplayFast.packedGroup 6 0x672075c5b118ea068496040e984aa0974130942f258900e60bd8181021216c463a859b06fe123c25e8039035a03a41308e95267103a60bd8181021231d42d8859b06fe123c25e8039035a08fc2248453194610e46e887a928c606bc756904d1e363c5c07480eb19ae1e04086810f003e05340fd81c726fa37246e394650a3a11c20d7cdd10f52518c2d88c75201206720d6d09f267a47940858261047a216201cc1810b360dfc2248453097a05ec08485b1194610e406d821d18ea09cc01c81af002e31d40ab823f1b6e36ec6da81ad09c214742388807072500e612e8038835b166c1bf848f1ba206b41a841098b62328c63a81570b3600149409289235e0904932825d1b1e1ea43d7946326ea06ec1bf848f097a06c4074928b20de04246758eb0837746bc06d83a5075241bc08f810b12061c720d8c10b091e12f494582610ea6363a0c0cc750362060412e92648363060412e8c752582060412e817b0b6231d40d0ce95258506060bd85b118ea06040d093291ece4caa0d0c18102f631d40ab81a0835f16c463a815726424794604823d06a2123c11181ad831a1ea44428ce6834316c40d081ad1ece1b448f241ad843a379448c909d23c611ac35141a18342379498f91e318ba30220d0c339038233446c98d9c833b427c74a909c830305ec2d88c75250606048379289235e11f412086a2830331d42d8928902ae4a04604848f19de46ba0bdcc7502f6060415692ec830b4f4c3a68f6a830303246e18c75018a48e40ab931d02ee3d041fb8dfd22e105ee63a8181264e478406492ed02f6055c98e82251e821eac0c29170831f1eac0c2d38b0459060663a8157263a3d048b8817707ee060491c83391bf9060663a80c7264e031497691e102f607dc112417b847a4a120bbc59b06fa16742cd800907020f5c11783d282db17ac80f85e482cf065c9d34165a03a179200cc5bf287a2dcc00c8bba82b3078c0f09154829f142c0484145a18a06fc8a5414386ce136c1c741238e2237e2090c19903010176063805c8237011435f4119873619ca088c835172103fe2a8811081fb10140bb40f78b623f5a07ac46b036103ce31892d681e316cc15f40d38c4a1b1a05cc47f03f102de3198588815f16cc40440ab85fe3b6a050c01524b102562d88fda81070b6c3254077818e06b2039c4f50f2501c629a86f080df16f47a4406d886600d480a406b93e225bc03f8083117a0b344ed4065a99e003c01d80451f7900fe00285bb139100ce00280090136025c01981af1e1100e613092c4806f10cc05e403380122b3c78a4031839237da005c33d0a4a393c1c640078b4216b40188039001613b4278865b148600e42d68031001613c42d084ed0caa1bac32d80330afa13bc2798179006e27641248a1b11fa010c003829726e608dc4d6821f003e01ca01bc0390b5a00c400584f10b4213b432a86eb0cb605e401b8297049100f603283f4806f00dc018800b09e601c427784f109ae15f401c86390066010c00385a102f2169c2f58237007e12c4259806b04e607d40378707031e00f44b489cf11ee26cc17c828d0d2203744369211037a306a01ec00b00e600c427784f309e200dc036801f007901ce141907480db05e413988f300da2412037c00b006213c42d084ef0b4e17ac2d6803909da196c2c682c8807f00c400584f10b4213bc2d385eb0b1a18749d2800b0b1a15f401884f109de16842d385eb0066187400384f3008608dc398803f13ce025447c403f8062002c27884ef000e13cc2be8043046e16842d385eb0b1a1cc401e80ab03820e2a01ec031001613bc55d8605158d002e00585ab007a0f4c01f80310086002c2d580d2807f00c4021800b0b56028401e857f016d00f601f807b00de01dc01980310086001c00580ed0ac602442148427084601cc01e81eb135a276450f8a31117e17dc02782c2807f01bc03b8031008600fc07685630122169c2d084270bd2001c214803d07fe07ac4d68a311436171c057403f806e002c01f80b70172080c04d8301024102de0378077006e010c00385a10016169c04886e7085610bc01e85e9012e07f40f589ac807f010c00585ab016e05e42bf80b9007e188418c82b481a710b459d86fe817f2fec0df81c1218d02de4db809080df002c01880430b5601bc050c0a1012101be01b806f00ee001c2d085a70dce10b4215842f0bd200f40fe811880df078c0ec8077006600dc01880430b42169c07685630122067421384230bd207fc0378227274901de0188043001616ac03b80a18aba1bfa03bc07703b200dc018848f0086003400585ab0122067419186ff0a02078c0f087cf22b101be0ec819d000e002c2d583d30852109c03989ff11c22b54027806e80ef00e401980370062010c006800b0b5601dc19186ff0a2a024405081ef146102860218091033a002c2d586ff13b2001c2d086110142288c076876d08520ff41af8a1f117e01cc26585f7009e053c09140a18c22010c0488971000e002c2d585a707ee0f4c215842f06fa22fc07a84cb099a053c06d81a7002e00ec35087970e7e284c3b9831280ef00dc021800b03d608240ee81e9060202e404880b701a6025a038c16902da23ca036c1790142074c06e87f912422434130825d048d00fe07e82db017100e612c817900720c6419082b50072010c19085ad0b56) (q (ReplayFast.packedGroup 6 0x4624805835d038e052c4cd8b4f0cda260c2e1899e804303d406480c5007216d42d9805b26b64d8c92881990486042c7af877d0f061cbc3a7802101aa027409b81390e56446a02dc0f5018a00e42da85b30b3e166c19c810d26de49740cc810b0eba1c7402d872f0f0608e45c3802119f237141c1809d037244941bf80e9091e08c412a8754821b0ce407a80c5007216cc121846b021a061492b410d833204320e9c1d31ac507be1f6835c83a7123c0e940f581d600e42d9859d000a03d40f781f903823d040cf817708060dcc8b2903d04ce184c0cc83831cc21d420fcc0f501d63d8a0fbc1f703f2354c3208d6883f318fc31e8d5483ef349c692863b1a3907be07a80eb1ec6166c01c8d631f1a16d4016848f01ea03ac2d981c11e8245948b4912f182e45ac0e9868722c64e6425586a714b903d607580f503de00e42d981dd23a507d67b68e15276507be76c8ed30672052c0bb83f703c61b7a07ac1ef01d600e42da85b3005a090c0fa930d02ee0fdc0f180f506723b1c95b40f580f6166c9828ebf018e402c07a41f583de0704a4d81f38efe4e2c6f941ef81d600e42da85b3261e4c4c0eec17703b70fdc0c041d388d6090c70c81d30fee06343a58c231029074e7af8cf51c3107361f68342838f0ce407580390b6a16cc63a81c7039a090c7318ed9036247da0e6c33926ba39140d89252838f0ce401c85b314b225dc0a58e6d0c2639420dec717234906c630981138296266a075c0eb1d2a044a0d6c0390b66055c77c91ec81d7044c07580390b6a16cc10e8b21192503ae0758195022600e42da85b3035a06c40e381bd07060d241cf839b069a069c0e692531946469c08f823d1bf60af4665877d107a209466785f30b9d073601c85b5018e34c48fd41c7807216d40ab9347018e49220dec0390b6a166c1bf81bd038e097c5fc41c7a6d2031c93041bd897a300492941b1822632cc782878a835b10e410e81ad019506be1fb8b6e835b0ce40ca80390b6a055c0d78113032a06b419c859b06fe0e0c63041ad88720ce401c85b502ae166c0028009035a097ca5c8351240a47c409184c5096602441f58396835b0ce401c85b502ae06b40d7ce0523e106b619c80390b6a13247029202822700e42da8113035a4b8401c85b502ae4d4c2d9936f1e823b1c8ca41ad82262ffa0d0c59f0b3a209c2204113807216d42d98c75067203ac089936f1c8a031c9008e3f24b9044e19c811317a6065473d8dfb27a231ea089c0390b6647f40c78112833b1de464e837c82f7083430f41218c264d0a07ac0f50e2d044e01c85b302ae4d347a09190821f00e42d9815726863d048c340ef807216d40ab8f47268d03ae01c85b501d6472411f85b3238a471c0ab91c1043a00b42cd81090e1e4f3c0909049073e0df41fb8d4703c63934077912d219606346cf40eb807208742da802d0b66166c11e80eb021e4b8496e811325aa11ac19c8e0517a206642478d632109044e063922102263d040bb840322ba057c07a4113807216d45ff92e0821f03ac11e80390b66043c38d833925a6031c7a081770806057c90f80f522b5043e11e80eb1952042601c85b302ee32743098a5881eb052c4bb40eb847a00e42d981570b3a002496692cb01d6184c6588a590c3a0f9c08940eb82ae1e1496640779016128201cc10f00ee31d442781ad01ea00e40848e09019238dc0d88e44807303d40d6884f021e01dc63a81a10072399c95e8e37037a391201cc1ad18ea031c075817b007216c46dc40eb98ea043c03b81ad01d6067406380f5034206bc90c8e35037b079433841af98ea043c03b81ad01d606bc0ce41b183423ce20d7c14b1e6e068407ac84f18ea055c07a80eb263e34c494041ad909e043c03b8c7502ae06b407a931b2576031c07592350482383412e8e10835b06bc4278c75035a04240649282835b043c03b81e3021e01dc4278c75035a063c75941ad821e01dc0d08c750072052c38a81ad2581063e63d82ad031d06be4278c75035e06c401c81091dc2032495e93291fd6070440f879883770acc30b41b18c722fb20d7c1af018e213c63a8eb31c12053495e41af909e31d47048eb3029a48620d6c10f00ee0794706878f0cee05dc0a58f2e83430fdc0bb419d9bca39bc96081e5032a38f49e5410f9e82043a0a6cf2b0f5a31ea087cc7502ae4a0463a815700f6043c08480f5004a0ce40759101029a05ec2d8931f264207243ec414d80f6009463a8157220206fc3bd92ba821f31d40ab80eb047a324c98f407798ea055c8b6914918ea3d04427916f019201dc08480eb227e00e471f9154821331d408781091c11043e0a68c75021e458419c92ef03820b149574181838221320a6cc7524e1043e63a81571e824ba2084cc7524e2055c63a92e902ee3d041fb916103c6052c04387390f363db497740f598ea055c08440d988d6090c0e0949b01ea1e0c3bf874f2716036409581b4821b2fd47af4109a5d2032498d40eb98ea055c8ee80eb1dc23bd40bb8f4107ee44c40a591bf03ca021c24a93b481d731d48df8c751f223cac5c58eb281d300140048340807305ec2d88c7502ae06040848039263e3a5499040398b3631d40c0817b021200e41d4859f0bb200342ce832b01d20e9406d811f0b62328c2d88c7501d6043484f91e50216064c5d5410d847e16c463a87810326) (ReplayFast.packedGroup 6 0x16e1d2809080634d2c02d936102fa4cbc393803082fb0cd496d81bf1b0d016e96d81bf00b638ba018d0b726ce05f43cc93cf006105f60df940d25b500c601892da82ef13b4a0c415b850e1ae20abc209034905362bd86f30a2a2d2a09bc14b03be219a091c0010b3e1674091811f0af2117a091c0010b3e2db208fcc2509ea0242087c8771d8504360e08d988213052c43540f583ca2d0470640ef802a0fc41ae40d989f20a6473e8c59062e0c7c06c82b481d713cc59d40e9885e2cea073c06710f503962a8836709b61dc206cc70d0575035621780bc8197184c2e083d907ce312c30e883f14021c72053d0732296184c87180bd013e238c9d0406fa0e649a40cb85c1034e15fc309861d01aa029c03780cb254103568399269032e17040d3857d0afe4a3c1de8df48197065c4e680cb241e4e4c0b38e570d12452c12a8e6902b6041a037c1970b7a01bc8a581e502ce1e1c3c5881d0f7238b4637838307ee0de2065c9cd14d9029e4e6856319e233ec304943081470004002800907da505c05080a301f230cc0298cd507321014201817d0121028e00080a30b460f2c428403980020024a0b80a104d2309427a8025880e0242011c479095a1162010c2b317d5000601c85b30b6a008401280cb00464a9490880c7018a4a6c93b846b04820002011c0a702ee0fdc7a0802500420354734833900460394062913d16de0362072c0a702ee0fdc7a08025004203547348339004603948a340d58072032c01085b501aa039c94f814d24d1039e01186130042009401c80cb0b6a0874016859b0b66029c0ce8c75018e2f7c71a8a591cb9035619c80a70196008c01080390b6a1c4c42280d50482184c7a0817722a20fdc6de40d58196008c01080d50672029c0118021007216d49368f4102ee06bc8a840d586724f4c9df8225054a20cc53b846b1b2e035432281a10dae4ab2053c0cb004a008c01080390b6a055c94a920d018e031494792730a0e0ce4235940b014e4a649e28a7710660a940d040d9804a008481192628197009401c80211d060ce40ab91b10b6646d462d8022804b008c01080390b66009406c80cb236a3d040bb83f701d23ce48a340e596de498a065c0d9004a036c01080390b3603a406580eb01ca41b41cf8d6306fa158c2298449027e108c1f5809081cb036401c85b30b36067401280390b66008493b80230c26036c00b859b0072036406580eb023e042c01280210b3e247c0778bdb0e26518c07280e704aa123c334868324f903be06c80250042052c7a0914681d70e6c61540e9909e032401c85b300424a6c06c80231e8205dc8a583f71e7103660ab8021004a49cc064884f251d035619c859f0b3609042358c650c863862012c02502ae00847c89266804b3e4401c821d0b6a00b42d98021004649b48d5926b048204249d04023804246dc01081572526008c7a0914e80030ce40004023804231d47378023031e49e2011c0210192213c94e4021807216d40ab8021004a032401191ef26a64d1419c846b01aa4f9c38787830e960732011c021007216d40ab80e9259e070401280c9004600840ab80d923d60ce46f540d981d20094064802102ae036496440e98382008c01080390b6a16cc0ab81df1b461e6c3cc9375279e4f2c9a7949b23d9009601080eb02ae03a2011c0230049035601081570d361f62012c02101d600e42da85b302ae4d3c8f692f90192009406a9342804700840758157004603a68e780210072055c07592fb038216d497e824301d2215c97b40e9804200e40ab80eb25f607042da92fd29361dfc9c5802d048600246e793012732277c0e883ed0e3d008e011802102ae03240748339259103a60ab80210072009434d80c90b6a03a4414934681d3008c074802102ae4702074c157004200e401285b5259e035612180d908d6354488840238042055c0ca8023004a1a6c0bf805b8efe4e2ca0640238046065401080eb007216d40ab92fd1ebe1dfc9c5802102ae03ac7f592fa8047055c075802123de473c0e080c923d60ce43bd40218042070401180f50192031407580390b663d040bb83f700b639b4426914080b705dc1fb8023004203d4064805b021a043a02dc0f50192008401181c102ee0fdc02d8f410b3e167406a91352936184c3bf938b105e06d46e785fd054a3fd48c740d583ba008202dc0390b6a16cc9ae884d01dd008e01080390b6a16cc19c8023038203647a0805b1bd6464a02dc0390b6a00840e0802301b23d040bb83f70672166c2cc818120860e7c6b1848f01a9008e01080eb007216cc2cd802300b60e7c1be83f701d220ac0d6810d83c607d2074c59b0072008c02d8d63091e0e7c01081c101ab0ce401c80051e7633745e8405b807216cc82880211e8205dc0ed903680470ce401081c1007216cc2cc871d0f0637dc8e2402181ea0314075803918ea001400480211d5a3b6419c805b07060d241cf905303321c743ae87830e5e33e401181b9087e0bc202dc3390b360df41fb8f412272078c0de4021804203d406280390b6a166c02d80d524ba074c83240d58b3600e42da802100b60ce47a0817707ee03540e98dfd232903566fe904080b7008407a80c9018a00e42cd925121620e7c6b1837d07ee016c7a08dfd2311016e2cd837d0ac600e407a80c5019249442d9935b000a048c7a08373033a))))) (q (q (q (ReplayFast.packedGroup 6 0x25bc028911a80c70cd419c916f246e08a495e40598052161419f85f103be143c19c83350a8614fc29d8397079e08ac1fb8371100a4ca48b79103038a078c6f9879b0e7202140e8804a805300a431980590a1a17c4364853f0a7608aa02cc0290c66008c6ad85170053008c19a8339066e4d1498d93470052005488691eb251e0724711877f2716018c0894029866e0ce4947833706724d14014877f2716071c88681c900b2018e2f8857b0b0a143c265862d04ed016619b8339268a071c88681c90be2008c9a380591ab618d497b80cb180e0a94366802b19110166031800100b1018e19b8339066a4c6c011806306c608bc1b04059866e0ce42ae934500521df40e3910d03921e0c39b872f0be20cd498d80070b664d0c0ad822d214a066412284ef06ba0f6402c91ea848b0cd419b83392636024411f821106ba45ec1c18bdc845b157400783c91afa13bc1d68090838f0cdc19c85f1066a4c6c022826907da0e5c076835d06be056e276859680530cdc19c85f1066a4c6c9a2815b008a09a41f68563072e03b41af8029000230449a18d6d2149056e19b833900464d1c9a2910d1c4647aa0abc00500020d820a2c139125d0426084833703a21a744fe812d025227947ca893482130cdc0e8869d12dd032e19c83370bc24bda05bc02b0de902ae0e08d828047189c0038335066e032c05b81090be2145c36e8045058e1b2436980010192031c22483d707de20f47c986ff06ee13c4279802323ba4c8c97492350cb60984055890714e6033c4a041378216241a084c109016d044e0a081d1027224d206cc1c5286a06d205bc0cb0c4e001c19a83370be2145c3648d89023602dc602822b0e12191c1bb931f220247748b6813903c6071449a8311127102de06585f10a2e046c31386c90dd21b4c1528639066a0cdc1ec83f5085610bc2168d7f0012011c05b86510c92044c25f815903d603644608a3311fe284450e8a370036056a089d31f22024774089916c823700bc05c85830fad04262da811a81970cd419c833701964c6c2da81090237005408d4109866e0ce40658007066a4c6c4da8627221a04240a2813723d505160a286270196001c19b8339066a4c6c4da910d021217c49a2821d0996372c9a187790c262cbc0ab83d315d6011c0f581c38c1228ca0abc62701da1a047ad41458c4e032c003833706720cd498d89b5221a04242f885b5268a47ac09b835b06be087424180030996093409c814107a6372c21393430c26257209bc337067217c419a931b268a0f6411f83eb0aba1bfc3698047054a45ec089c22d038a1e8439b805882130cd419b8339263616d49a284ef09e213b41ad865515f60f6436a82390bde4a3a065c137096212cc27884ef0b1a0cd419c85f1048a18740658f4326524cb49938613165e2af459386650b9229f44e6829102122bac13a8609060a28ca084c291066a0ce42f88245264e4ca4309840522de055c0f18a32819716342f882450c3a12cc00383350672032c2028377136a4ca491b932722de184c3a48112819717c412284b309e613b427884ef0afa16343138639021216d46ff88050caa0d6c6c48fcf019603561b480c31e120c6474740cb83a20f640d3833903d62f0c06a824f03860514065918883870cd40f18817127228dc00c8a29051a11d2084c58d0b0a0fd46668108826f071c2bd857f0ac604dc2f8833f030904de0e384c50ac6157426185470afe15ec31c80070d5e0ce42478247054a092c1ec85f1067e26d440c86ff048a0dd40018009100a0364032824f0672070c9b292d5231204dc928424fa6b6461c88c90af03c60c720e1c3390b82184c30e8b2f15d62c6430481b71ee21e640e1883907ca17ea125c5630aba2e52124c613123d091e0e3855d17e104de1328136838f189c0e382470be21b4c0cf8760848f189c19a8339265217c419f82450da61b2c88193270a1e1b54375861327b602441238ccd22de0714a1a8df2848f0ce419a8613085a06bc4ae41c7866a0ce40e383d9067e08fc881833506724ca42f88245264e184c0e285ff107e1cdc02c91de848b001c2dd8e16847f0fac5c941c78c4e17c40e383cf0d920ff43748090838f17c4666833f054a0cd419c85010a1e02440cf910322de071c116423d829625ca11dc1e3046108de19a86f7009e088c91e41bb829606ea118c2b3180651348034227866a0cdc20b838c844b1bdc97a4223866a4cfc5a691748443015450c421f9d6a0f7a027c5c10d0e1a9c59a404b809e012c02689ec809f25340278934843b15742b183ce84372a3c465804d1289084602389d284130cd49f280b700aa06f44bf420383e20242100cb0501a2033c5328e5b12cd07fe37b813912cd07f609c893883f3249c358892a83eb0cd419c83d5103245bc0f188de82130cd419c848f095612cc258810883bf3334299881883bb161c2028047097e13141ba842b0eca3f120edc4050d860f9c1bd84b30121016e2dd8d8500b60dfa0e9c53307e906b6928936723124b540d69304839b323461881291c49053e288814e838f1e843b393eb23bd06f61598de2835f04e48ef41ad855e382a0d2c96f134617e44c3419584ca06546f341a184ca3ac40cac85f0cdd061604883f50aba0f3a084d23722de4cb495e8e41021106061be8381098a1b8a0bfc1c50382437a0bec53907e9) (ReplayFast.packedGroup 6 0x12cc2628405047e1b3c17681a6809f013c19b8339251e013c19b833900da44348bd9345031a329c0e481f280db00d4074801507da0114027802317120004050806d01e21c2c2b183d081e3028400a83ed008a4f841e88425081503a61f680450b56168402183d301da0282027c023006a12cc26484c5047e0304078804f01d20ce406081870dee08ea074c3390182463411488a703ba447407481df216903a60748ad684770ce49b08613114e2b5c0ee911f047603a6009839f05da35f43db8e430a7a03a4471423b8672447c8c790b703bf02ec04f88e2830f4d9437b9366809f0ce406088a915c22cbc0c3918926b6013c2da8c332162077405d911b013e23b20eec0a3002a2e22027c33926ca013c9b140f1899216ec3af80f11ba9061e2fb85f3141a2ce410782e50dde2e5c3794035866a0ce401a8187034a097c91b84c9265a1bdc0ee824b22dd077601a81870672069412f8335246e132499686f700461314259823b008e10140ef81dd06fa168c69741df880a011c19c83352036024459781df0c26168c993837d0bc6099457083d10be614d459c4265866a0ce429f80730f662ce436b932a84bf00d40c3823b034a0cd425584b7097a12fc91f80c10dee2cbc30992390b76097c202837d03aa0e84023814f07a20c6c06a425f866a44fc125c1e3048f07ac51f423b866a0ce499484bf24750696011833506724cbc25f9240830f0cd419b8023264a4c7c0c682b3021a4a020c2c185030d00d619b8335006a069495d41bb83824a020d2c335066e00d40119325034306349c881e1030900d601a83350672008c25e932f26520634159810d250503a6026895c806b036c0c68023066a0ce419b803526464d049969339095612dc074858707fa06940d0827101f2168c28080bf047645da0d0c335267206340d041a5866a0c6c0d0d109038a2f9496240e980460ce419a8337006a4c8c99684b709564ce49a08339066a4cb40a78337264603a40d09109063603e41fb8405037645da0d0c335031a265c3cc93cf194e4a2a074c1e1258900d60118335006a4cec19a818d258e3ac40f0878b271606cc0e0928c806b036c01a8217018203a4269857f0c4103a601a858d2035030610b80a91c6237a430f4035831a0cd419c848f006a1bdc0d092bc80fb181c51f4035834a036c25b807d0b4600d41e5850b018100d62d485a3096e036c01a858707fa030612380bf808e0da4060837c806b12dc25580db012202fc023840506d20f441be8215006a0c6c06140bf80460cd405f80c9037a015437b8aae817f036c3a4845f0a7a1bdc4d38b230252259a03ec1a5095603a476b824b07fa053c19487b703d6036c3a486f7134e23b451f807d017e096e0e88a0c84b30cd41ea85730a7e06f402a8aaf1556095e3588a9e849703a476b824783d6087437b822d965e181c57b40e9896e12ac06d833506ee03a4023822c81d30cd41eb83d301d20da4116c1eb02b2087637b8a3e83df00047d241db903203a45ac41a5831a0cd419b848f0dee068495d41859ef21e2a07ec0fd131d060e1218182828b052c0a2417b82f62c9c56085c713a105ee0bd89bd0b8627320bdc5c90b8a2af207ec99f0c76268a032c14b131622d4040897280b3280450285c51355008e011805900ca18cc28b8d5a80cb016401485f1004605ec0cf8185038e18740aa80fd045a019419f80910a8e15742b18565043a356c2d28037098a250a01bc70506720cdc1cf8037068e06940ed8aff11c62c64575899b09c605bc28e841500fe206c3f983fa80cb00a402c817b01fa08b42f8819f02aa008c0c281c7000e13bc27684f302ae0194123801503dd091e30e8339017a06940ed8abd123e238c00d90b50d0e42ca0d2c33926ba461c88c90af013e0692032c01300c9076e11486130d0e4d8a07ec5f1033e011c40c84051dae33345f980fd0aba09a42cd81db1bfe0352116c023005217c402c817b030a067c0e3861d164e08b4048856315de09163018b34845b00a40bd85f1033e008c02c8185038e1874593800709de13b427984b302ae20144918339045a493c19c800f23ee004c08590ae845b184c928800f23f2004c08590b082ab130c0aa4229a6ca184c9af41c78b760e742d98164830b067c27880910ac6130c3678cb682f7016401483390be2008c00383352656071c0bd932d0b7a13247d88ed717de48dc3a4916f029608a44cf898b134e180c304899b12e608342eb861e82f70ce40148335265217c40118661045a05ec76b8ccd0b764c9c65b86131ba62c9a0bdc22d0cc20ce419a81c700b217c4014916f02f648dc3a4814b133e13c419f8edf030905ee1168661038e0ce401483352652016401184c509660cfc0489103048a37a495e9327196e07943098a3702f62c9a122c02900460cd419c80c107460e8484c8cb7013e239a116c339066a071c011932b00b217c40148687264e16ec76b8bef22de08a491b84c509662aa41be422981b6052c3a4898f0c7e18ec4bb8e6b1345071e19c8335005201641fb856307fa1014048916f096612c491b932d16864af20d2c8d90c7e18ec4628e6b11d10166014833900460cd402c859f0c6618d40d2818fa5d60cd419c85f103be45bc995818f23bd069628785870be20fac1cb83cf00060dc439e40598be2143c02c86c882b70ce40d28987125e)) (q (ReplayFast.packedGroup 6 0xce41f68347069237fc1ec802f00461d0465d8327063e074406186f316b23e74127862b035a01bc0e087d31355007e1f6801f0a7213b404885650b22042400f835306aa1cf429c803109da02442b283d9005e0ce45b381550a8a187402f881505420df40bd85a322324d6c0e881db038a061a02fc61d09da2d9c39e805f017a00cca67405f867200bc5ac824f03a203044d589e90b8e2802018c01f06a60d5439e8de907da007c29c84ed01221644018403585b61bca018c5650211007e01a83d9005e008c1f683eb00be028c089811b029e03ac27880cf06c205042da8031003d033e02f80350236053c27881570aba1a2c075845107da0fac08980a307b200bc01183570282007c2c08f9d0061007e19b869d066e27c44d589f513d2281447d893508220a2c2e4801f019e0e5208dc15708be16a42cf83d700060d82089c0a302ae517c0018113029e1bfc2d4845e822701e42d98157005e008c27884f304a217b42d28ba30c420c8419394130caa094c0c6405f806a017c36780ef866e0ce4947934507da44340e491eb07d6044a02fc3eb07da00d41ec802f066a0ce419b805f047e2cec2a381d101de3f847ee928f26861a744f889ab13fa27d44f481990a3a10442708e4f071d03be40286ff0177168c1be405f805e0ce419b84f100be4d14077928e80bf13cc278802f00460ce40aa88150c3a05ec9b090af25364d7c96986f70326275a01ac02f06720cdc2b18035047e13c402f928f06ee071c0ce817b2535017e2b1823f09e2017c27983eb07da0f640178023067202ec077837702aa12cc40a819d02f64d84857935f249e1bdc8fb810b125503be19c8337221a4d0c0e4817b0c2238743a889e90b92281205dc4f1005e008c19c833704a217b41bb85b91cf24d2c886934903921bdc506405f805e0ce419b934506ee071c0ce817b26b500d61f58563012212ac27984f102ae0f640178023066e0fb41e283c30782046c2b9859508be09442cf8731002600b4018869d135627a447d89df003e20b2018c337037238740bd9351269a47b49a792910dae060a017c023006a00c4051805f0ac600bc05d814d01de0fb41f583c3078208fc076811b0ae613c427981570dda117c2cf8731002600b4a04818d866e074434e81f713d222f447d801b215503be01a803100be158c05d814d01de13bc076814f03e105362768b6481df00d405d805f0ac600c40518023066e055c1ae813f06b635f434580150a1616d42d99409196e050461d81d10d3a28244fa88bd140a18ec02591128177017c01a80310146161c21284290846109c05d80dd86b603bc2d98141066e074434e88bd0476280205dc03500be108c212842708520ffc2c3802f0062028c011833708fe111439286ed0b3a02841af81d10d3a004c50489ed117a28042f991112152027c8bf402f80be158c01a80310146008c19b8045008e00bc1e683c50f6e07c407686ed027e074434e84ed141227b445e80910282012c21380e92221017e01a803100be163406e859d04d2028c05d40dd806200d402f858d014609e405dd01b0451017e0188035004606341f38b3b047e12e402f85b508fe18a43eb811b27ca015405d814d063e0b847da8b1c817751647ce405f806200d40c6823f097615942a383e716760fac0518023066e1bb4107805f049602ec03d826515ee269c495841300fa0fec5f387f5150e1cb406e831284cb0cdc302860304be28944c58913249a2f9c06e8a6e8177008c01a8031014606341f38b3b047e083c2b283ed066e02ec57b860504be28949ab9185062217d403540bb806a00c4051833700fa0c4434e80ba84bf1ac43018ae684972ce43018af2841f008c01a818d07d61bb401883e716760fb41ec80a3066e406c5758b1916562cbc3589357222e07143048f70831b00d40c6820f07a2000c1af8031006a02a407c80a3045108ee19b804b2222184c887407d8c0601f2114c33703a21a740f9420f806a063401880a3066e11140a7941706b6074434e81b1886207ca0c6c0350062028c01183370b3a16d42d98269079e0f4c61d8c2f03a21a74222814f000627b44fa8a09140a0d7431d843126a603a62f98a008147028c25b84ab047e0ff41b88b67029e04fa051c4b7095608fc03685a31bf212dc255823f16ce053c07d406d833e053c1e74031806a01b4018804f808a028c00a80e9001d00c60118339066e013c88f80312545013e159804e830f0ce40f589db021b078414f40c1841e071417a404f86720634011804f26ce043495140bb8c062832027c18d067203040868229031a04340c380bb0a0201b40278035066a0ce40da879f10ea32b473381b10b9a16442de8df8836301b40278035067237fc0e8920f20e6017c8d9810b11f5061e19c806d031a10140e880c1021a438c8a581c503c627944ed83011b49030688d8719253902ee19c806d009e00d40c383d1079e0bb402385a306fa0304367900b01760e0c0d89251223642c48c4814b013e22d20d8c18d036207140da879b0e5e20947168339230e2f7485741b18672436486281b12231061e19c8035031a0f9c80d81df030e07cc107810d04530714871420fa23606fc94e41f39402283430189f083bf2a8c0d0ca930c062aba0c3c20f111101b619b833900d9013e19b8339009e01b6964802303424d2a027c04f006a) (q (ReplayFast.packedGroup 6 0x2c8c583833506722c6ca3986632659016619a8405067245bc01884d707ee4af4291833506723f0c7df81e5010e19dc425860f0c1a153428488130f8618549944057866a101419c916f265e0fdc2d285bd257a4cb436982a500ae016403781490f1901be0f28129134e264c334878880b30cd419c916f257a07940f5893880af0cd419c916f257a07940f58a2e808704a449c4031866a0c2c19c801f07820f141e18403084602442a0853900624cbc29f833506721b2431a8627031d00c62028403066a0174098924122f2442c8f4815f0289007e19a83390046007c02c80cf01ae039c1bb840307820f141e184050e4a00c40d2932f22f2036c25e84ab0ae64d040488225008614fc13081ef18ce4cfc0af814b01fa39944bd4031803e015c0678339066a035c073837708060f041e1840506e2016401886f701d64cb4258815500de0c2c29f81130d621b5c58c932b0c2603dc993411394122cac58f86050d6e28ec64f8aaa81d70cd425e84ab097e45dc048923f008614fc0f78c67267a057c36b814b1345039e06b8339066a033c02c8031003e008c075861103e6044c99786f7265a12c42c08b3b01ce092a089c05901d6180c3028a2500620cd4067861103e6035c00f8023096e12ac18d80911676327c29c8a9327ca06f2075c059006203ac30489f11cf22baa075c03100ae0f647b840d786720cd4067805900ae00c400f802f00460f64211842b085a10bc0f9858101ae069499792c7097a4d0407585ff15d620ec30493751bcd03ae19a86030c26235c4e18ab5266a00740ea90a281af0fa4216842300b200c407581f301ae180c30286b31526327c51240eb87d210b4211805900622cac5008aeb0d662a8c64f81c2819f016438080570062007c011833506720cdc7db932526361bdc37c9323097212b418d910100de033c2068423085607cc2c080d70dae1b640739321088a405c627931d0c262af457f895d09c204e4a3340e78d62097c58c40d784962caa067c335066e008c9928b3b012214fc2a091dd02722564358896280df10b473c8b3b012227f429f86b1141101ae0bd85ed263901660188a0d00b239e459740598046007c19a833700b24c940188a0d0b022ce40358b230d6a015c36b93210c2206d43cd885b00de0276309931c80df007c19a833706724c6c314802f091e04ec2d893230cd61a142f385ed0caa168c215853901ae1c92035c023006228342c08b3900ae007c19a833700b24c9436c86d706724c6c01789d7078208bc2228af715922c1420985c709c20e34403846e80b300c4506802f13ae007c247833500b201ac1e0822f15ee2b242e3806f1dae37a42de8dc326664afc25f8607032a48e2037c5c708260cd419b80e711da00741c887e703961a8403f807d134e081c8d1406b80b2008c0188a0d0b022ce4381802f13ae015c00f833506720cdc40c8b2301ce1484476816f084201ac1b883c515921c9400e85c7160a0e4427087df0cbe519440d846f0a9e1b5c4d390a310060102035c819066a0f5c022831102b228fa02cc031141a0f0c1e38af700fa2c8c24e820712ce04ac55782d7039d015e018801f00460cd419c833726764c7c99484b7097a12ac99c831b0dee28342c08e7916722cbc02b83c3078e2bdc591807d0d6a327c5574057866a008c00f933b06720cdc98f9329097a4ce437b8031141a39e4597802f13ae12dc255831b00ae005c02c8ac906e22fcc57b831100f9016619a83370b8e21f420e88550f760e4202bc03106720cd400f8337263e008c99484bd26764ce437b8a0d005e275c25b84ab0636441c84e817511da027c00e917317e62b2201bc6d7134500c619c8335003e015c0e092830062007c19a8057096e00da02bc339066a00c400f9329096e12ac18d9107037e4a1a01bc4ab063605fa018c01f066a0cdc0dd931e803f0cdc1f683e7003e00c41ce869d07ce007c11784ef047e00dc25d84b9068e4f94018839d00460cdc02b935926024934156806a80af01bc1f3801f09de08fc01b84bb09720d1c11793e50aca00c41ce802307b20cdc02a8059013a180402b86d7189e4bf415689e4813b0cdc923935525f60acc035c261187d015e02b860080b30f9c00f84ef047e00dc1a3822f27ca15941f580ed00620e741d9834907da0f6419b93b7028200cc02c8611226e17fc035917e80b3008c02a81f30b020acc0e680578566095c5bd403787ce007c277823f0aca0fac0768031073a0ecc1f6802307b20ce419b9345214a4d2c88680c11b9e1e8439b80571ae602748bd8047012d00c61ec802306720cdc01883ed006e4d2c060805900df2104a0d8dce80b30cdc19c934518964d0a01bc01f045e0fac07684ef047e15941f68031077a0d1c1a4834b005e008c19b84b912c200dc5bb806f08aa06ac30e81d10d3a0164035917c80df1bb422f861d1946017e19b81d10d3a07dc02c934e806f18a47ce8ba9063e0b847cc40318146007c2778031098608fa018c02306720fb4018911926c24d6c9af81c50dee096a018c0310672187400f84ef047e15942a3837107d608bc1f68347069237fc017802300de017c06080591b1a2d6401b8aef048a2c9a037c3390b02030402c405f86e20ce41a3834900463e7432c862b04720154060833919724c2c15981de8063007c277823f0aca0dd41b883eb0302) (ReplayFast.packedGroup 6 0x3de19c892f12ce25644b18151198903ae19b918522fe430c8c081390dae258a037c33700de461407590c281eb050419b813108b218bc06791852186460c075c1ff2265033e19b806f222a47cc0a2924a80df0cdc0378095066e052c86b81ff249902560a5919e80df0cdc4d3892f0dee01748fa405788fe18a422c403b8022101c01883c107ee007c19a8339066e4c6c8b681a925d200ec0638f73246900ee230845b0c5231da008c335066e00c401d801f07820ce498d81a925d20f0c2118011212e015c0068001018e477491a8095264601bc130813108c614e43518091048211e49904095866e0cd484b91dd246a042c98f8339263618bc2d78d810b724c7464e824880df0cd419b9325212e477491a810b2646098437b892b1ce62a1a02bc031066a00ec19b931f06724c6c1e08423003e1f045f4846108b64c9499186290a724c8437680910dae13dc5898b310cc62ce2008c01f08460f0401d8031066a0cdc19c931b002206a497483c5007e0cd419b83392636031c91a8f91257500fe624846080230014008817d08b500ee01883c50782007c1ec8339066e0fb41f5823f007e4d14886806f2686015c9478095214a004c1d880cf0076023427c8156819f00c4211840a80af00c400f83c107da0fac11f803f06720cdc0379343221a4d141ec8057214a4a3c04ac1c90332184c3a8405780620fb411f83c500260ec402b808d866e003c34e81d1112d015e00f83c100620fb41f5823f007e015a037c01f08460f0401883ed07d608fc01f83c50b660ebc037801300f213dc27c840b007605b402b83308077023401d406f803e0f0401883ed07d608fc01f83af0b82135c0378094817b247c495860511fd01be19c8337214a47ac8868335028204e44ab89671292154c05e84a3101e197c037838c817b036c085816111e20c5c08e4095847e007c1e0803107da0fac01f80bd0129015e1f583ed02ae120402b40bd86720cdc85291eb0216036c88681410272255c49788f101c604741498940812b0cdc19c910d09ae0cd42e083af23d6050409c895712b225242a484a3101e197c1c9838d002e01be20e841f12ba122c458405780620f0400f833706724d1c8f584f9221a050409c88f112ae256449780df025a490c4a280c502ee4bdc120893d1d46162a01fc05708ee0ec430c84fd075e116c0988459018e18bc31486ed007d017609c9116807f050419b805d007e4d6488b80bd23e900fe19b8095007e1bdc856810b23e5017619b80eb166a47cc8f8868723d900fe19c833724963e2437b80ea80630f0400f8403007e00c40f38057047d00c61e183c1078a00fc02e801f0062100c19a806f019e161407b80f5247216ec1d2837e81ef16f43178bf70cf103d62c2805b03520cd497693330dee09841398a86819f0f0c1e083c5007e00c4357840308460964048409583f2246a037c03f08060f04211801f0b8201bc04a8091077e14e422c85a506fd025603783c307820f1401f805d00620cd41fb801f012a033c82f921903ca059c3c587b918de48ea067c1a9080a100c07a84f709f2033c2de862f0cf1033e19a8273019e4b1485091e725e6097409b40cf8dee033c58b8667150d03d62c285c103521abc22c85a50c5e18a40af837f04e64eb437680f504461a1c06740f5866a4cf40a580fc81d708044954095878200c41ec8094817b04e40434095866a10148b9809501d501be0378095880a0cd40ac406f803e00fc1e183c1078a01740188405080617040d48c9d012a0e9c78e837f04e6169422c84f703d601ba04ac42307b2024429c84590c5e18a4357815f066a03ac11b9338807f00c4202840306720cd41e183c50782108c00f83d9007e08fc1858091265245bc95e91030a7e079407593271812373405e809f03ea23a435888ec807f00c42028339066a0f0400f803f22de4af40f283350672108c1ec932901d64c9c60483a51b9a025480d8caf10ca230450e801d135d025619a8339264e0e9499484d70b0a1abc19b809526561bb436b8b1f16262b145958549083a2ce41c686f700ef01dc3ee40eb87ee17046378613193a210c58c88390bf61ac4597403f880a100c1e28423003e0fb40f38dd9007e039a06bc8e3119e170c473403f81ae055c27c88150f6e1dd2018c40508060f141e08423003e00c41f681e7047e015c01f80d71bb2039e1fb8339193a029c8c3911925a642bc94d81e5013e064c43740d780260462053c339017a069c05390b123124b5488d809f032e22e2053c339014e184c3e989cc819f2cd45878669150100fe00f83c10062100c0f3823f00ae0fac01f8157169e0dfc64e84f7090216946ad833926ce4d849b68b8d26d5015e23b815708b500c6202833507860f141e083f7003e00c402b81a900ba0164067917925ea490407a92c6819f01740d4840508060cd4003832d02623e4c0af84f709f216f413981eb145a25cc51b88ff142a037c333923e80df0cd450e8a2d146e285451985c30cce4cca02cc40502b1015e0188339066a4cbc02b858507860f0443186cd05ce322202bc01f07820f0c018805700b213ec1bf4059819e007c1e083c300ae0cd419c932f28e601bc99680590252021a02cc059125d033e00f83c1078600c42c28057066a0ce4997840302920dfc30c947300de4cb402c808792ae259c331895e80df)))) (q (q (ReplayFast.packedGroup 6 0x10ac64a83bb002213f4424806f116a052c91a80c7020101be00f800d00ee0294018833500660cdc8b68067007a3254008884900de062499287c925d20ac421583bb09fa033c0688335066e09540708105246900f603b80a500620cdc19a8033212e003400f806703124c947dd8fb7067200f42be8511035200ec02a8a93153e2a6c54588cb082a140c00e801b01ca26e448580db200900f603b80a51efa00f418d8094807b00f40068f7d00ee0294018833500660cdc8b6909709fe0354067801b156a01fc4c140cf91ea01fc48940a5885e311a01ecf7d00620cd4019833722da01dc01e8c47003e00340338031066a00cc19b916d1efa00f406784d700ee425c0c4932500de035405280d71306006c47a84f90f924ba4158805512fd035e19a8339066e054c03f814b09462ad4577880f0cbe0e342e085c30f222baa06ac033066a00c419b800d263e007c8b6806f0b0a019c0c493251f763edc19c88cf11ae22d4208814b01ca1b64474809d83da1bca04ac01f001a00c419a8033066e45b40378077212e019c0c493251f763edc0ec83392202027c46788d7116a10440a580e50a0604f446f88b103da343201ec07700620cdc19a8033212e007c0068339081a10b421783e900de440404f88cf11ae22d406b84db071a15440a5876f0fb900ce006801f0066019c00f800d066a02542888533079201dc0c48031029e135c0f5807b1fc616942dd837b28a613ec27e87c908ba031c1b4820b16ba027401e81e9037a01541748945152e2a4c54d8aa712162a8c4bf852908261c145f140d183b22de2067c14f012214e4008409d81163df203cc7e10fe101de00b800d003e019c0c48031066a0cdc03c837b264a033c206857f085a4c7c04e8ae5156a136c03b409d866a0ce419b809d01aa136c0a185510fba1fbc40580d0819f003400f8067031200c419a83371f6e3eec992931f195e03bc0a781a9019e00ec02a861515262a7c54d8a8b0286141428184db1c9d03be19a8339066e15f426b8077013a10441c787dd0fde202c06a855101a303fc25180d100f6052c37b8f7d134d035658b86031615034619c83370aa2128204ecac90c062af203bc33506720cdc57b8ae5156a2bac37c86f70c2a01dc1c74079803e019c0188335066e10ac068931f003e019c21580d100620cd419b80d5029e0edc04e807881ab32bc00f800d00ce10ac068818900620cdc0d480cf007601540d040d1874e053c04ac09503d501e6657842b001a007c033818900620cd419b88a700f2033c288814f109201cc1d3899b165e4c948b6814b0dee48d42e59322819f062419a81a9018b06f402a8aa280f310ac03c8011012a392203cc5330a220fd46a780c706d9019e018801f066a0ce419b931b257a01e41c180c52652019c0ec80cf1fc602542dd8dc3106e426405883a716b2158418d40cf83d6019e0628045066a0ce401883372636003400f806707ae168c1c0406780ce0cd40188339001a0314994807908560cdc98d92bd277645bc0f28a25118201fc4b9856108ae370c30e86131465019e19a80310672031499492bd00ce07844ed81c12505031603c842b066a0ce401883372636007c062916f03a60252062c33500620ce488192bd00f6079499481eb038a029e0e889da80f30cd419c8031066e4c6c006801f06f500ce215837a8063003400f803100660d1c1bd405788ee053a019c031001a007c02b80330a220042019c01f001a00c41bd839f00ae0f9c19c812f0c3a0fb41ec80330ac201e404ac8190127168c7f14033803e0034018837b06960d241cf805707da15a41e38093006644ea049c01f001a00c41bd839f07ce0ce4097861d07da0f6403cc0a7049d01be46e8ae500fe264a02bc1e706f500fe19b896312a624f447880d1006b47bc8fa86d723e100c600f800d01de0fac1f681410062062401a81a900aa074401b403b855a0acc980403793fa24d409589e4806b007c00680ef07d60fb40a0803103120f9c1e48511029e11dc3e48055006a031c0ab83b101aa2f0c0e8893513ca049c4b74035801a007c077818907ce053c23b87c907d60fb40a08031275630ec01a8055066e074401689e502220acc8fa4035866e13fc0e8802d03ee024c4ef4031866e0fb434e401188b6116400485a907ad003601d83ed0022101c2b3857d0a8e15ec01883c30782007c19c833702820034886917b23d604e4497896712ae25640a58151025a251401a86af00de0b6c37a80370cc2021c33487cb0c92250449e89531fce0a540688079024a23c201bc339066e033a01ac139125e2564096894512ce0ce419b934b0dee00d407b400d803e0f0401d83c5001a116c1aa803e801b00ec1f68011080e159c2be85470af600c41e183c1003e0ce419b803722f60ce419b91eb221a00040068141027224bc4b3895712b2052c0a8812d2486251406280570d5e01bc16d86c10dea16bc04a80cf8952188c37e409592ae259c0008005010e19a432489410ba60d82037c13912ae259c36480f70c5a189c04386691cca250202bc139125e25640968055128900de000800d00760fb400884070ace15ec01883c307820fdc00f83370352031c0a0805701ea113c6ad85af0dda01bc8f791f523e244cc04a803680df01bc19b80eb019e16e407e80f7827203da07ed111221e43dc86b8d4521dd) (q (ReplayFast.packedGroup 6 0x164028800d00263954016802b00d3011403480570e1610cc214891d06bd01a623b847b03521bfc5a380ed0b3a0d7a015c04900a200a402c800d0026395423d86ed000a0cdc043802a80bf0d741b184250245004e024805100520164030801308f61bb400a8005066e00fe0e8802b8d3a01b2009c05900260184015801500920144014800503b2003419b80270dda020405687c7185a1f2401787db0d7a218c01f80bd00be17b40bd80cd23d9017e0288c2d0f921af401793e5009200a40068059004e1bb40028069029e0eac02f406180a2012402c800d0b6a11fc030835a805708e402c801500a201240028337005a021c34e806d00565052043c2dd04a60c9c0eb4081801a292c52c85f30bee02dc530407383c645fa012c3ff004901b60068a0901d227b201cc03927d10146040804980b200140068339003601b40278051199a10142d182ed009237e46c6806f818207ca028c059001a006c028406d801a0044028c339021901260ec83391986043200bc04b11a622c402888bc800b01640068005005e005c00f8dd9034d005e0068059000a02a401e8217005e0ce419b806d0126187c03983d50b661e74213855f06b60cec0d1824d00ae0a4414b9347214a4a3c8f581030486490c0858902800b0164006808700060054009848b000a0d3c00b80490102009c03780ed0a22045a040c339066e0202037c059000a10c4006802701220ebc3bc401780b20234002c08700b2003419c800500de101400b837f0146043200bc0590b76005a037c00301760f4a002c059010e004c00a848b00060014718804983b20cdc04c8048800b0164006806f0b660d6c0438013002a001400183270426186c045847f08f611dc02b80910b2a0f74354816480df021c0018059001a187c04a835b0b3a01ba04ac21300b2021c0098015012a11fc045409580b2021c00a832104262ff402c808700260054245800303b20cdc30e8c9d0116161c04c80290dea078c0759132810f01640068337010e0d7c2ce85b3193a025404983d2812b0164006808706be16cc64e8e70810f0164043808d873a1de2043c00d00b201e42188337012602340434093808e01260f18048811b15ec02c800d00f210c419b8779226e18843ce8319064234cc046808b019211340148147057200de34e803681170ce419b92c9268a4434852928f0392064c4d5408789ea016419c8337012211ec040c1e1259101e61b185b30ef101ce10b80a907a6000c30f85b306bd01b602c800d0152085c19b859d0c420284718861f081a10d434e81d10b82177c50288bd13da27e44f889e909ce02042a883fb00f2089a02cc335066e0164036406f993a0f4a02cc05903b2003419a8159008e333420280110b4616741be8099005e1de410c85dd0ed1016619a80730c0a1824575805900dd01de19a80c480e70cd40ac8335066e01b4202822c80df0cd419b806d83c24aea035cccd080a00442d1949d017d01a627a84ef0f91019e04f88bc80c3003401385b5171e02e4a0b84ef01da053c2188228807b0014000835e8053003401480318e3e00243e040278a1607c200fcc330b36358a00dc01b08ee0e6c0ab8c7d06b5006e00d819f00da053c20182028037028c2d1859d0b5238ec23b847b00360e64102401b8b460dfa00bc5a3033e1872008c0931999003e0b98106801b007c00680670022006c0d487c90792005c04c842f029e13dc00f800d00ce006c0d485110f9201cc00b837b006200441e48099019205e4007803d299e08542178061004e030a007c00d00ce007c008801b03520f242888017013200c419a83370f9201cc1bd80c90c6e066c0bc842d029e503c8ee809b001e4f74030816127f644040a0826b0272021c991403d866a0cdc035401780620cd40ac801b003e00340338cdb035214443e48073019218dc008818900620cd419c8337144a28b44b98a1d0aaa136c208803300fe2304217814f281e13dc47f8a3701be0a342518811101e52b432f8115071a005c2e18865146500ce19a833722da45e4605821d22ed006e008800d003e019c0c48031066a01540de8a19155e18245494011801a007c033818900620cd419b807700664c9401e8047002210bc784808b00c2006c97482b100de034454d889f12fe038c00780c72469006e0bc94b6802300f4023807700620cdc19a8033212e003400f806703124c940348011012a06a43e48501192a025c1598a8b0036242a04bc1d9054a300c3d087670b6e04d204ac335066e4ba499282b101a2095402a8a9b1216038491a80c702050046034803d008e01ec018800d003e019c0c48335066e00cc9928fbb1f6e01dc0ec809525d201bc1588a931536154420a83fb0fde025c0a48c030f421d9c09a85010a0600443e18c9509b62a2a04ac63701921f246df8171046501be0c4805480d300c4006801f00ce062419a833700664c9403780550062019c019801f001a0cd419b8189264a01bc0348637019206a4a078511029e0c6c216931f0106327c47188e90bea22f2037c2b3119501a6006803d008e007c04b8067031201a406d810f00a901a601e800d006200cc023801f11ba22b426f88d70aa222540338189066a0ce419b92350946031c0818811001e0f8ca5688c50b2622c42a080691f0900f6018800d003e019c19a8337006601dc8b680a5007a) (ReplayFast.packedGroup 6 0x28fa015c001066a06f41104027800212fc22283770e9228bc26789730a7a010a00ec00103d628ec005800d0032006c19a8a25003a12f425f84450e9201f407c8a2f147e28cc01386b1277a01948bc401d801a00040f58a3b0032006c006800114422894207852b0e060cd403e8a33003a276c2fc82d11f964cec8b983df25821fb41598733030a286412a827d03f6015433e8c1b04c64ce200ed13704260de42dd861e8017003400c800b0a22142c03581eb0032003400d822b0016142c288806b003a00b428083cb0b465274015815f000228845128973147617e42f989db146639dc21a8431118201fc019402d80020cd40418c9103da0b8450c87c703790076006800b0a160064288806b0a0208ac00d8001003a0f4c0228ab1097e00ac0168005192207b41728a2113b617dc5194005800200340098311000900b600c800d0456002c285851100d600741e98045156212fc3a480290956024400d8001277a10c40f58033144a01fc460402b80020cd499d923b046245ca014c00103d625ca00ec00d00160064115801b066a0ff40a784ab0f9206f400e4027a4821bdc91f4025866a0ce42929468803b0034115800b0a22006428583fd029e01ac25587c9000201540f58a188017003411580190036000419a833727ca06f402a8a9714322a3c0058ccd079e0f5416384030012323c7be8aaf08b6232c10487010ab600bc1b889b915160074044400b801a006419a801b04564f940de8055151e000450c8a97066e16a40168459080a4f8c017837118322abc03b89b9151625fc380855b083213842e381690015006600c80290002003419a8337004a009c992931f18060acc3cf8875005616742d4802d0a021aec65686d52642197411c80ab250100b622f800907a100ae0008c030f421d9c159800d066a0cdc1e783d30a02011488093eb23b9009e00c8025124a009400c800d01f61444013833703a21a744f88a0d00560f4c001835d00f2180c500402b801a16742d48e3b06b613bc0d88090804b0064014800d066e00b4013802b079a017c012801523ea05040e8869d00ba24d2015c11701da04fa012c029001a00640168025004e00ac3768001066e14440a783cd0816135c02f80150282074434e89db13da24d45048a0d27c6023c38186f900260d6445e402d804a0fdc00c802900020cd419b9325263e300c3cd87990e7221149e7802d246a4ecc8b684071a164c8c34580c923ba4ba46d09280805b00a419a8337264a0004601879b108a0fdc00c85cb1a164c8a012c3f7003200a419a833707fe0094992916d056600847ba93230296172c91a4025885210942138587001a037200cc029001a0cdc024847b08fe1bb400c8057004a0f342138429005a05040e8869d002627b449a88bd009a4442016c0150e150096024801900ae00340128047005a005405a870a805b0034024801900ae009410885ab0b4601ec2068445089600a423d847f0dda050401b8431086600b42198047006a026201bc00d066e074434e89e913da24d44f889f91412136c07f852b02d615443818ddc806b011c1a783ab273e00d43e387d110d20a3c18293ec806b0c040c882ba805b003419b803b00aa2a3c555821b154617cc88840258032111402480570a22140423f847b0052003419b8025002a01a401d802c804b10343768001001a0ce419b814103a21a744ed89ed126a27c44fc8a091efa14ac0b58703006a25bc075805d00fe22f421989e90462039200cc04908f6003419b801907a22d1c1e78009008e05042d4808103a200da00cc04908ee11ec0128041003206a42b1814d0852336c431872b02110106020804908f611dc012802908fe00b60008337005a02b45228a11060207b415b4041809211ec23b802500520cdc152803b003311fc23d8001066e1f1c3e881a9051e1e5c35e802f0ac605340768427085205ec2f6804104a6429c0f68018809300a419a8337264a0acc0248337066a4c7c0149325000200340db879b0f421e7c9ba88450ece21d402c8501088a32b499091dd27d6440402290132646034c98e8c6f07ee0f4c2d1868304aa062c95d405980020cdc19a81b70f362114024931f00524c94006805900da018403983f707a203e4004804701030574084407380020034306860f0be61ac45694061800228ec19b8335263e0184308801305ae387a036c2db0e41018600081b70f3621140068335066e183406c83f701f2440202cc001036e1e6c4228335066e4c7c992800d14322a7c0288aa30c164f8c35880f901b24402028c00d151e17dc2f989e50f4a2aaa024c337066a00a49928001088e18bc31b9323056601549748a9b16f219a4557403f8cc6037c20b8c8a805716d423f8b8f01da0d6a009c00d00da004c2fa85f915ad004e0068add0bee2caa002ca21147617cc519400180b200040308015002601240288029066e4a4c9a9935723de444415987228003004c0248051000a016400683371caa000423d847725264d4c8f78243005601a40168a590c0e293c012807280570164028800108c6003472a801300920cdc94987cd26a500060288049000a0164006800080270144024800500b20034009802b0003009c1ae83630b3a167c000845d01da09a4114402b80a2016400680131caa01240148005066e11ec376802b010202b4034803e8057))) (q (ReplayFast.packedGroup 5 0x26419c800b1f020744037400f801a00140088047080a0f442808ccd0b460df4011800b0866006400d82ed1b1a3c24007401b866a0ce49979329220607140d7813280330014023800d080a0f4466685a306fa004421984ef0a021674017802306720cd40058001009e02c4059932f26520efc31085e718060acc3cf901310ea4cb46568693265500160f58005001607440074005800207ac44c81dd0009003e00083390182276a002c00b000a003c00c84c903d60cd419c923722de00043a4823c80330cd419c932f00024cb437b8246801f002c19a8339000a4cbc00783f703d60cd419c932f22de00ac01082b3265a018c2de80f2801f0ce419a800b001a0e0495e85a30b7a0f3c99685010f45001619c83350016000400685f1004600140078b9507a607ac2878003008a28845148a25145a0e04207855109b2166c1b18fbf1f86440c0128139028224e2007c3fd0046001c005800d001e007c6ec81dd01cd003e20183f7000a008c2f88339066a002c000916f001e00640a481630c2e0c0c18382ad10a5006619a833922de3f0c7df86af00020034014815300320a940db879b0f421ce44228767010a183421081eb145228b426c8a21066a0ce4292802510361f0c3f5881307c214249f54019866a0ce48b7802902a6036c7e18001001a0cdc00c8a9715362a3c0db84d90f36128c39c880d173e021200cc0db066a0ce400082ad025a049c9758e090c6a08d40f586cb145e24e429a948e801f0cd419c916f1f863efc000800d02be48dc0a593b3130e264c4c787390cee149426c879b109606cc306860f083217dc2a9821e800b07ac0058023001a17c400283d3184a0ff42018001023e28741ea856d09ee28dc00c800703ba016c267800f1b850066000833900b6133c0079119028207f48fb400f8002170c2e48a330ba226ba002c02306720cd40058001008a00142988515079a0dec0f584f501220e641d1843322de373442e9102800b01140048003001a008c357800b172a0ff420180190a36161429d853d00363df4006833506724f8c188800502b64ca48c4801f0296003c928401b8002003419c8a21147628b451789390a921424169881310f21b942fc80051cee276a00cc001001a0cd419c8091099e13e402982a7020207ac8b78973029648da005c00d0032002c00e801b004600c200ec011080a011c22283d08037002c00e853b013a002c3f1800d0032006c01587c7185a0b6c17f82ba803b003400c801b03d600ac00081eb00320ce4006800b147600741fe8403004e28b4510852b0e0606a466d83cd0796053c4b9811f09ae13dc27c81690aaa287451b88ff007e) (q (ReplayFast.packedGroup 4 0x4003820b221a0cd498d9345038a00543ce93430c3e21ca00ac00b000e00340008c8f07a617c41e88f090b0e00462bf8518801f001c0e840018016001419b8339268a002c00283370672001c8868001251e0724053400780160cd419b8339000a4c6c000800f268a001c00a82690b3a02841d5843100210056003800500160cdc19c83352636003c9a280150002109c0578011824228ca003c00500160cdc19c83352636003c00a800d0022001c2f88269084a00f45c44011800a002c19b8339066a4c6c007804500223f240504011800a0ce419b800b26960cd498d800f268a161c2ce85b50b6609a49a386ed26861e5467e400f80160cd419b8339000a4c6c000800d001e2d1c16383f7268a16742f894172696300c159879b108a1834039861100a201b40098a3b05ae511a007c00b000a0ce419b8501066a4c6c000800f0aba157c28a82692696168c2d48c0305661e6c809937526921a0c12a818b2591003e007840b04d216742f880f0801f005400793e10b3a168401c400f800e17c401c4005801a00140088ccd080a011c2d183d106fa1574277800f16b2026418480190036024429b8a8d00e9006e00680050022002c2028ccd0b460df402380231f91006600680050022008c0238405199a168c1be800b1f9200142028047001e) (ReplayFast.packedGroup 3 0x9d0800f0016001419b8339000e443400480151b12000c0058005066e0ce4003910d00120054000800d268a004c9f1820d07a60f442f886210a6e0042001c00b000a0cdc19c8007221a0024023917b268a000c0e280672149005600680168007002c19a83370672001498d800d0f3a000c0048001000e44349a281c5117a012c6c480130f2210c42c3858d0df50026000800700160cd419b8339000a4c6c0068c8f041600540018009008e0b349de87e90b0e15fc1af93450d3a16742da8013079e2f3c03880b71cd608d4065401580160ce419b8005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40972 : (runProg 6 (evenMask 217) (s40972,get4 s40972 0) p40972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h21 h50 h51 h55 h57 h67 h74 h77 h82 h83 h85 h101 h118 h119 h127
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s40972 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),Z3707,Z6644,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17)⟩,⟨(R u32 Z1218 32),Z4355,(R (R Z7284 u74 74) u118 118),(R u32 Z1218 32)⟩,⟨Z2010,Z5083,Z2010,Z2010⟩,⟨(R (R Z2759 u50 50) u53 53),Z5709,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z310,Z3877,(R Z6811 u83 83),Z310⟩,⟨(R u32 Z1420 32),Z4503,(R Z7522 u82 82),(R u32 Z1420 32)⟩,⟨Z2176,Z5253,Z2176,Z2176⟩,⟨(R Z3050 u127 127),(R Z5872 u127 127),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R Z560 u67 67),Z4070,Z6992,(R Z560 u67 67)⟩,⟨(R u96 Z1600 96),Z4666,Z7704,(R u96 Z1600 96)⟩,⟨Z2295,Z5418,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6164,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4214,Z7142,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1817 u67 67) u97 97),Z4854,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2475 112),Z5540,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3493,(R Z6412 u83 83),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3762,Z6710,(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1275 u9 9) u17 17),Z4387,(R (R Z7327 u83 83) u118 118),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2050 48),Z5120,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2890 u118 118) u119 119),Z5743,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z356,Z3943,Z6846,Z356⟩,⟨(R u96 Z1458 96),Z4538,(R Z7550 u82 82),(R u96 Z1458 96)⟩,⟨Z2210,Z5293,Z2210,Z2210⟩,⟨Z3093,Z5994,Z3093,Z3093⟩⟩,⟨⟨(R Z614 u74 74),Z4110,(R Z7022 u118 118),(R Z614 u74 74)⟩,⟨(R u96 Z1649 96),(R Z4706 u127 127),Z7738,(R u96 Z1649 96)⟩,⟨(R u48 Z2351 48),Z5438,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3327,(R Z6200 u74 74),Z3327,Z3327⟩⟩,⟨⟨Z1015,Z4246,(R Z7181 u74 74),Z1015⟩,⟨Z1850,Z4929,Z1850,Z1850⟩,⟨(R u113 Z2510 113),Z5574,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3524,Z6506,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3817,(R Z6743 u118 118),(R Z192 u67 67)⟩,⟨Z1317,Z4422,Z7361,Z1317⟩,⟨(R (R Z2108 u9 9) u57 57),Z5176,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2965,(R Z5787 u127 127),Z2965,Z2965⟩⟩,⟨⟨Z404,Z3995,(R Z6888 u83 83),Z404⟩,⟨Z1519,Z4579,(R (R Z7592 u83 83) u118 118),Z1519⟩,⟨Z2231,Z5333,Z2231,Z2231⟩,⟨Z3138,(R Z6046 u82 82),Z3138,Z3138⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4143,Z7061,(R (R Z719 u74 74) u77 77)⟩,⟨(R (R Z1735 u2 2) u50 50),Z4751,Z7768,(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2389 112),(R Z5463 u127 127),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3393,Z6268,Z3393,Z3393⟩⟩,⟨⟨(R u21 Z1102 21),Z4282,(R (R Z7218 u74 74) u83 83),(R u21 Z1102 21)⟩,⟨(R u101 Z1899 101),Z4979,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2628,Z5603,Z2628,Z2628⟩,⟨Z3616,Z6542,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z286,Z3858,Z6770,Z286⟩,⟨Z1376,Z4463,Z7395,Z1376⟩,⟨(R Z2135 u97 97),Z5211,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2999,(R Z5834 u127 127),Z2999,Z2999⟩⟩,⟨⟨Z522,Z4034,(R Z6950 u82 82),Z522⟩,⟨(R u96 Z1558 96),(R Z4619 u127 127),(R (R Z7624 u83 83) u118 118),(R u96 Z1558 96)⟩,⟨(R u48 Z2253 48),Z5369,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3180,Z6100,Z3180,Z3180⟩⟩,⟨⟨(R Z773 u77 77),Z4182,Z7118,(R Z773 u77 77)⟩,⟨(R Z1762 u97 97),Z4796,Z7822,(R Z1762 u97 97)⟩,⟨(R u112 Z2431 112),(R Z5502 u127 127),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3439,(R Z6366 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),Z4322,(R Z7251 u74 74),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R Z1946 u37 37),Z5059,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2673,(R Z5671 u127 127),Z2673,Z2673⟩,⟨Z3654,Z6575,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,(R Z6656 u118 118),(R u65 Z28 65)⟩,⟨(R u96 Z1232 96),Z4363,(R Z7309 u82 82),(R u96 Z1232 96)⟩,⟨Z2021,Z5091,Z2021,Z2021⟩,⟨(R u55 Z2807 55),Z5715,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z328,Z3881,(R Z6816 u83 83),Z328⟩,⟨(R u32 Z1430 32),Z4514,(R Z7528 u82 82),(R u32 Z1430 32)⟩,⟨(R Z2185 u74 74),Z5264,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3073,Z5958,Z3073,Z3073⟩⟩,⟨⟨Z565,Z4078,Z6999,Z565⟩,⟨(R u96 Z1606 96),Z4678,Z7716,(R u96 Z1606 96)⟩,⟨(R Z2316 u37 37),Z5424,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6172 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4222,(R Z7153 u118 118),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1828,(R Z4875 u127 127),Z1828,Z1828⟩,⟨(R u112 Z2479 112),Z5548,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3500,(R Z6424 u83 83),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z180,Z3767,(R Z6718 u83 83),Z180⟩,⟨Z1281,Z4395,Z7344,Z1281⟩,⟨(R u112 Z2065 112),Z5139,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2927 113),Z5747,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z375,(R Z3971 u127 127),(R Z6851 u118 118),Z375⟩,⟨(R u13 Z1478 13),Z4546,(R (R Z7558 u82 82) u118 118),(R u13 Z1478 13)⟩,⟨Z2215,Z5303,Z2215,Z2215⟩,⟨Z3101,Z6006,Z3101,Z3101⟩⟩,⟨⟨(R u13 Z622 13),(R Z4118 u127 127),(R Z7030 u118 118),(R u13 Z622 13)⟩,⟨(R u96 Z1653 96),Z4714,(R Z7749 u118 118),(R u96 Z1653 96)⟩,⟨(R u48 Z2361 48),(R Z5442 u127 127),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3335,(R Z6212 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4254,(R Z7186 u74 74),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1854,Z4938,Z1854,Z1854⟩,⟨(R u113 Z2515 113),(R Z5580 u127 127),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3555,(R Z6516 u118 118),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z247,Z3823,(R (R Z6751 u74 74) u83 83),Z247⟩,⟨(R (R Z1354 u74 74) u82 82),Z4434,Z7367,(R (R Z1354 u74 74) u82 82)⟩,⟨Z2113,(R Z5186 u127 127),Z2113,Z2113⟩,⟨Z2984,Z5807,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z452 65),Z4006,(R (R Z6903 u74 74) u82 82),(R u65 Z452 65)⟩,⟨(R u32 Z1530 32),(R Z4587 u127 127),(R Z7598 u83 83),(R u32 Z1530 32)⟩,⟨Z2235,(R Z5339 u127 127),Z2235,Z2235⟩,⟨(R Z3152 u127 127),Z6058,(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨Z724,Z4151,(R Z7085 u82 82),Z724⟩,⟨Z1750,Z4760,Z7780,Z1750⟩,⟨(R u48 Z2402 48),Z5478,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3399,Z6284,Z3399,Z3399⟩⟩,⟨⟨Z1114,Z4294,(R (R Z7224 u74 74) u83 83),Z1114⟩,⟨(R u101 Z1906 101),Z4998,(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨Z2648,Z5612,Z2648,Z2648⟩,⟨Z3620,Z6548,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z291,Z3862,Z6777,Z291⟩,⟨Z1386,Z4474,(R (R Z7494 u82 82) u83 83),Z1386⟩,⟨Z2145,(R Z5221 u127 127),Z2145,Z2145⟩,⟨Z3018,Z5848,Z3018,Z3018⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4043,(R Z6956 u82 82),(R (R Z536 u3 3) u9 9)⟩,⟨Z1572,Z4634,Z7688,Z1572⟩,⟨(R u48 Z2260 48),Z5378,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3190,(R Z6118 u83 83),Z3190,Z3190⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4190,Z7125,(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1787 u3 3),Z4805,Z7830,(R Z1787 u3 3)⟩,⟨(R Z2453 u127 127),Z5506,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3452,(R Z6378 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z4331,(R Z7256 u74 74),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u101 Z1954 101),Z5064,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2677,(R Z5686 u127 127),Z2677,Z2677⟩,⟨Z3672,(R Z6582 u118 118),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3724,Z6670,(R u65 Z62 65)⟩,⟨(R u96 Z1241 96),Z4371,(R Z7314 u82 82),(R u96 Z1241 96)⟩,⟨(R u48 Z2035 48),Z5104,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2840,Z5723,Z2840,Z2840⟩⟩,⟨⟨Z340,Z3885,Z6833,Z340⟩,⟨(R u96 Z1444 96),Z4522,(R Z7533 u82 82),(R u96 Z1444 96)⟩,⟨Z2193,Z5269,Z2193,Z2193⟩,⟨Z3078,Z5966,Z3078,Z3078⟩⟩,⟨⟨Z587,Z4090,(R Z7004 u118 118),Z587⟩,⟨(R u32 Z1636 32),Z4686,Z7721,(R u32 Z1636 32)⟩,⟨(R u101 Z2332 101),(R Z5430 u127 127),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3318,(R (R Z6184 u74 74) u83 83),Z3318,Z3318⟩⟩,⟨⟨Z991,Z4230,(R Z7158 u118 118),Z991⟩,⟨Z1841,Z4906,Z1841,Z1841⟩,⟨(R u112 Z2483 112),Z5562,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3506,(R (R Z6432 u83 83) u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z184,Z3774,Z6725,Z184⟩,⟨Z1302,Z4406,Z7350,Z1302⟩,⟨(R u112 Z2073 112),Z5146,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2934 113),(R Z5752 u127 127),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z380,Z3979,(R Z6864 u118 118),Z380⟩,⟨(R u13 Z1485 13),Z4554,(R Z7579 u83 83),(R u13 Z1485 13)⟩,⟨Z2223,(R Z5309 u127 127),Z2223,Z2223⟩,⟨Z3108,Z6020,Z3108,Z3108⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z4126,(R Z7043 u74 74),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R u96 Z1657 96),Z4723,(R Z7754 u118 118),(R u96 Z1657 96)⟩,⟨(R u112 Z2375 112),Z5454,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3359,(R Z6227 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4262,(R (R Z7206 u74 74) u82 82),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1859,Z4946,Z1859,Z1859⟩,⟨(R u113 Z2550 113),(R Z5585 u127 127),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3561,Z6528,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z267,Z3828,(R Z6758 u74 74),Z267⟩,⟨(R (R Z1358 u74 74) u82 82),Z4442,(R Z7378 u118 118),(R (R Z1358 u74 74) u82 82)⟩,⟨Z2121,Z5194,Z2121,Z2121⟩,⟨Z2991,Z5814,Z2991,Z2991⟩⟩,⟨⟨Z475,Z4014,(R (R Z6912 u74 74) u118 118),Z475⟩,⟨(R u32 Z1534 32),Z4602,(R Z7603 u83 83),(R u32 Z1534 32)⟩,⟨Z2239,Z5352,Z2239,Z2239⟩,⟨Z3156,Z6066,Z3156,Z3156⟩⟩,⟨⟨(R u13 Z738 13),Z4162,(R Z7092 u82 82),(R u13 Z738 13)⟩,⟨Z1754,Z4769,Z7786,Z1754⟩,⟨(R u48 Z2406 48),(R Z5487 u127 127),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3420,Z6292,Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4303,(R Z7241 u74 74),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u101 (R Z1919 u97 97) 101),Z5007,(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨Z2661,(R Z5652 u127 127),Z2661,Z2661⟩,⟨Z3641,Z6558,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z295,Z3868,(R Z6797 u82 82),Z295⟩,⟨Z1409,Z4486,(R Z7512 u82 82),Z1409⟩,⟨Z2158,Z5227,Z2158,Z2158⟩,⟨Z3028,(R Z5859 u127 127),Z3028,Z3028⟩⟩,⟨⟨Z542,Z4051,(R Z6965 u83 83),Z542⟩,⟨(R u32 Z1576 32),Z4642,Z7694,(R u32 Z1576 32)⟩,⟨(R u112 Z2274 112),Z5393,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3207,Z6134,Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4198,Z7131,(R u112 (R u96 Z813 96) 112)⟩,⟨Z1796,Z4815,Z1796,Z1796⟩,⟨(R u48 Z2461 48),Z5526,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3458,(R Z6392 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z4339,(R Z7262 u74 74),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z1963,Z5068,Z1963,Z1963⟩,⟨(R u113 (R u101 Z2724 101) 113),(R Z5697 u127 127),(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,⟨Z3683,Z6596,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3758,(R Z6686 u118 118),Z158⟩,⟨(R u96 Z1247 96),Z4379,(R Z7322 u83 83),(R u96 Z1247 96)⟩,⟨(R u48 Z2044 48),Z5111,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2866,(R Z5731 u127 127),Z2866,Z2866⟩⟩,⟨⟨(R Z349 u67 67),Z3919,Z6841,(R Z349 u67 67)⟩,⟨(R u96 Z1451 96),Z4530,(R Z7538 u82 82),(R u96 Z1451 96)⟩,⟨Z2204,Z5280,Z2204,Z2204⟩,⟨Z3086,(R Z5980 u83 83),Z3086,Z3086⟩⟩,⟨⟨Z600,Z4102,Z7016,Z600⟩,⟨(R u96 Z1645 96),Z4695,Z7731,(R u96 Z1645 96)⟩,⟨(R Z2344 u77 77),Z5434,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3322,(R Z6194 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z1005,Z4238,(R (R Z7175 u74 74) u83 83),Z1005⟩,⟨Z1845,Z4921,Z1845,Z1845⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z5569,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3517,(R Z6448 u83 83),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3810,(R Z6734 u82 82),(R Z188 u67 67)⟩,⟨Z1307,Z4414,Z7356,Z1307⟩,⟨Z2083,Z5158,Z2083,Z2083⟩,⟨Z2946,Z5775,Z2946,Z2946⟩⟩,⟨⟨Z392,Z3987,(R Z6869 u118 118),Z392⟩,⟨(R Z1515 u77 77),Z4566,(R Z7586 u83 83),(R Z1515 u77 77)⟩,⟨Z2227,Z5323,Z2227,Z2227⟩,⟨(R (R Z3127 u53 53) u57 57),Z6032,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u13 Z676 13),Z4135,(R (R Z7048 u74 74) u118 118),(R u13 Z676 13)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4731 u127 127),(R Z7761 u118 118),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2385 112),Z5459,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3384,(R Z6244 u83 83),Z3384,Z3384⟩⟩,⟨⟨Z1095,Z4271,(R (R Z7212 u74 74) u82 82),Z1095⟩,⟨Z1865,Z4962,Z1865,Z1865⟩,⟨(R u113 Z2603 113),Z5592,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3579,Z6534,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3847,(R Z6765 u82 82),(R (R Z272 u2 2) u5 5)⟩,⟨Z1368,Z4455,Z7385,Z1368⟩,⟨(R Z2130 u97 97),Z5203,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2995,(R Z5827 u127 127),Z2995,Z2995⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4023,Z6925,(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1548 96),Z4610,(R Z7616 u83 83),(R u96 Z1548 96)⟩,⟨(R u48 Z2243 48),Z5360,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3166,Z6080,Z3166,Z3166⟩⟩,⟨⟨Z749,Z4171,(R Z7100 u83 83),Z749⟩,⟨Z1758,Z4779,Z7796,Z1758⟩,⟨(R u48 Z2410 48),Z5496,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3433,(R Z6358 u82 82),Z3433,Z3433⟩⟩,⟨⟨Z1148,Z4314,(R Z7246 u74 74),Z1148⟩,⟨Z1924,(R Z5046 u127 127),Z1924,Z1924⟩,⟨Z2668,Z5661,Z2668,Z2668⟩,⟨Z3649,Z6566,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z299,Z3873,(R Z6804 u82 82),Z299⟩,⟨Z1413,Z4494,(R (R Z7517 u82 82) u118 118),Z1413⟩,⟨Z2165,Z5240,Z2165,Z2165⟩,⟨(R Z3046 u127 127),(R Z5868 u127 127),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z550,Z4062,(R Z6987 u118 118),Z550⟩,⟨(R u32 Z1580 32),Z4650,Z7699,(R u32 Z1580 32)⟩,⟨(R u112 Z2281 112),Z5413,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u55 Z3225 55),Z6148,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4206,Z7136,(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1812 u97 97),Z4822,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2471 48),Z5534,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3467,(R Z6400 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u32 Z1210 32),Z4347,(R (R Z7273 u74 74) u118 118),(R u32 Z1210 32)⟩,⟨(R u55 Z1996 55),(R Z5072 u127 127),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2754,(R Z5704 u127 127),Z2754,Z2754⟩,⟨Z3699,Z6632,Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3708,Z6646,(R u65 Z20 65)⟩,⟨(R u32 Z1219 32),Z4358,(R Z7290 u74 74),(R u32 Z1219 32)⟩,⟨(R u101 Z2014 101),(R Z5087 u127 127),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R u55 Z2795 55),Z5712,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z320,Z3878,(R Z6812 u83 83),Z320⟩,⟨(R u32 Z1424 32),Z4506,(R Z7524 u82 82),(R u32 Z1424 32)⟩,⟨Z2179,Z5254,Z2179,Z2179⟩,⟨(R Z3051 u127 127),Z5874,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z562 u67 67),Z4071,Z6994,(R Z562 u67 67)⟩,⟨(R u96 Z1601 96),(R Z4670 u127 127),Z7712,(R u96 Z1601 96)⟩,⟨(R u13 Z2305 13),Z5420,(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6166,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4215,Z7143,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1818,Z4860,Z1818,Z1818⟩,⟨(R u112 Z2476 112),(R Z5541 u127 127),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3495,(R Z6414 u83 83),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3763,Z6712,(R (R Z164 u2 2) u3 3)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4390,(R Z7329 u83 83),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),(R Z5126 u127 127),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2892 u118 118),Z5744,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z359,Z3947,Z6847,Z359⟩,⟨Z1463,Z4539,(R Z7551 u82 82),Z1463⟩,⟨Z2211,Z5298,Z2211,Z2211⟩,⟨Z3094,Z5996,Z3094,Z3094⟩⟩,⟨⟨Z616,Z4111,Z7025,Z616⟩,⟨(R u96 Z1650 96),(R Z4707 u127 127),Z7739,(R u96 Z1650 96)⟩,⟨(R u48 Z2352 48),Z5439,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3328,(R Z6206 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4247,(R Z7182 u74 74),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1851,Z4932,Z1851,Z1851⟩,⟨(R u113 Z2511 113),(R Z5576 u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3525,Z6508,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3818,Z6745,(R u65 Z221 65)⟩,⟨Z1327,Z4426,Z7363,Z1327⟩,⟨(R (R Z2109 u9 9) u57 57),Z5183,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z5788 u127 127),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z405,Z3998,Z6892,Z405⟩,⟨(R u32 Z1520 32),Z4582,(R Z7594 u83 83),(R u32 Z1520 32)⟩,⟨Z2232,Z5334,Z2232,Z2232⟩,⟨Z3139,(R Z6048 u82 82),Z3139,Z3139⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4146,Z7066,(R (R Z720 u74 74) u77 77)⟩,⟨(R (R Z1736 u2 2) u50 50),Z4754,Z7776,(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2390 112),Z5473,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3394,Z6272,Z3394,Z3394⟩⟩,⟨⟨(R u21 Z1104 21),Z4283,(R (R Z7220 u74 74) u83 83),(R u21 Z1104 21)⟩,⟨(R u101 Z1900 101),Z4985,(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨Z2645,Z5604,Z2645,Z2645⟩,⟨Z3617,Z6543,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z287,Z3859,Z6773,Z287⟩,⟨Z1378,(R Z4466 u127 127),(R (R Z7490 u82 82) u83 83),Z1378⟩,⟨Z2136,Z5213,Z2136,Z2136⟩,⟨Z3005,(R Z5836 u127 127),Z3005,Z3005⟩⟩,⟨⟨Z531,Z4035,(R Z6952 u82 82),Z531⟩,⟨(R u96 Z1559 96),Z4626,(R (R Z7625 u83 83) u118 118),(R u96 Z1559 96)⟩,⟨(R u48 Z2254 48),Z5370,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3181,(R Z6102 u74 74),Z3181,Z3181⟩⟩,⟨⟨(R Z774 u77 77),Z4183,Z7121,(R Z774 u77 77)⟩,⟨(R Z1763 u97 97),Z4799,(R Z7824 u118 118),(R Z1763 u97 97)⟩,⟨(R u112 Z2432 112),Z5503,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3445,(R Z6368 u82 82),Z3445,Z3445⟩⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),Z4326,(R (R Z7252 u74 74) u118 118),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R Z1948 u37 37),Z5060,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2674,(R Z5679 u127 127),Z2674,Z2674⟩,⟨Z3656,Z6576,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3716,Z6664,(R u65 Z29 65)⟩,⟨(R u96 Z1235 96),(R Z4366 u127 127),(R Z7310 u82 82),(R u96 Z1235 96)⟩,⟨(R Z2028 u119 119),Z5095,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R Z5716 u127 127),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨Z334,Z3882,Z6829,Z334⟩,⟨(R u32 Z1431 32),Z4515,(R Z7529 u82 82),(R u32 Z1431 32)⟩,⟨(R Z2186 u74 74),Z5265,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3074,(R Z5962 u74 74),Z3074,Z3074⟩⟩,⟨⟨Z567,Z4079,Z7000,Z567⟩,⟨(R u32 Z1628 32),Z4679,Z7717,(R u32 Z1628 32)⟩,⟨(R u101 Z2326 101),Z5426,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6178 u74 74) u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4223,Z7155,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1834,(R Z4900 u127 127),Z1834,Z1834⟩,⟨(R u112 Z2480 112),(R Z5550 u127 127),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3501,(R Z6426 u83 83),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z181,Z3769,Z6720,Z181⟩,⟨Z1283,Z4398,Z7346,Z1283⟩,⟨(R u112 Z2067 112),Z5143,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2928 113),Z5748,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z377,Z3974,Z6853,Z377⟩,⟨(R u21 (R u13 Z1480 13) 21),Z4547,(R (R Z7560 u82 82) u118 118),(R u21 (R u13 Z1480 13) 21)⟩,⟨Z2217,Z5304,Z2217,Z2217⟩,⟨Z3103,Z6008,Z3103,Z3103⟩⟩,⟨⟨(R u13 Z628 13),(R Z4119 u127 127),(R (R Z7039 u74 74) u82 82),(R u13 Z628 13)⟩,⟨(R u96 Z1654 96),Z4715,Z7751,(R u96 Z1654 96)⟩,⟨(R u48 Z2362 48),Z5443,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3337,(R (R Z6216 u74 74) u118 118),Z3337,Z3337⟩⟩,⟨⟨(R Z1040 u83 83),Z4255,(R (R (R Z7202 u74 74) u82 82) u83 83),(R Z1040 u83 83)⟩,⟨Z1856,Z4939,Z1856,Z1856⟩,⟨(R u113 Z2517 113),Z5581,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3557,Z6524,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z261,Z3824,(R Z6753 u74 74),Z261⟩,⟨(R Z1355 u82 82),Z4435,Z7368,(R Z1355 u82 82)⟩,⟨Z2115,(R Z5189 u127 127),Z2115,Z2115⟩,⟨Z2985,Z5809,Z2985,Z2985⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4007,(R (R Z6904 u74 74) u83 83),(R (R Z455 u74 74) u77 77)⟩,⟨(R u32 Z1531 32),Z4590,(R Z7599 u83 83),(R u32 Z1531 32)⟩,⟨Z2236,Z5343,Z2236,Z2236⟩,⟨(R Z3153 u127 127),Z6062,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u13 Z735 13),Z4154,(R Z7088 u82 82),(R u13 Z735 13)⟩,⟨Z1751,Z4763,Z7781,Z1751⟩,⟨(R u48 Z2403 48),(R Z5480 u127 127),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3412,Z6285,Z3412,Z3412⟩⟩,⟨⟨Z1121,Z4298,(R (R Z7225 u74 74) u83 83),Z1121⟩,⟨(R u101 Z1911 101),Z4999,(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z5624 u127 127),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3632,(R Z6549 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z292,Z3863,(R (R Z6793 u82 82) u83 83),Z292⟩,⟨Z1402,Z4478,(R (R Z7495 u82 82) u83 83),Z1402⟩,⟨Z2146,Z5223,Z2146,Z2146⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z5849 u127 127),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z4046 u127 127),(R Z6957 u82 82),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1573 32),Z4635,Z7690,(R u32 Z1573 32)⟩,⟨(R u48 Z2261 48),Z5380,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3191,(R Z6120 u83 83),Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4191,Z7126,(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1788 u3 3) u51 51),Z4806,Z7831,(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2456 48),(R Z5508 u127 127),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3454,(R Z6380 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z4334,(R Z7258 u74 74),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R u101 Z1955 101),Z5065,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2678,(R Z5692 u127 127),Z2678,Z2678⟩,⟨Z3675,(R Z6584 u118 118),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3733,Z6672,(R u65 Z65 65)⟩,⟨(R u96 Z1242 96),Z4374,(R Z7317 u82 82),(R u96 Z1242 96)⟩,⟨(R u48 Z2038 48),Z5106,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u55 Z2841 55),Z5727,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z346,Z3886,Z6836,Z346⟩,⟨(R u96 Z1445 96),Z4523,(R (R Z7534 u82 82) u118 118),(R u96 Z1445 96)⟩,⟨Z2198,Z5272,Z2198,Z2198⟩,⟨Z3080,(R Z5974 u82 82),Z3080,Z3080⟩⟩,⟨⟨Z588,Z4091,Z7006,Z588⟩,⟨(R u32 Z1642 32),Z4687,(R Z7724 u118 118),(R u32 Z1642 32)⟩,⟨Z2333,Z5431,Z2333,Z2333⟩,⟨Z3319,(R Z6190 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z992,Z4231,Z7160,Z992⟩,⟨Z1842,Z4908,Z1842,Z1842⟩,⟨(R u112 Z2484 112),Z5563,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3510,(R Z6440 u83 83),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z185,Z3793,(R Z6726 u118 118),Z185⟩,⟨Z1304,Z4407,Z7351,Z1304⟩,⟨(R u112 Z2074 112),(R Z5147 u127 127),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2936 113),(R Z5760 u127 127),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z382,Z3982,Z6866,Z382⟩,⟨(R u21 (R u13 Z1486 13) 21),Z4558,(R Z7581 u83 83),(R u21 (R u13 Z1486 13) 21)⟩,⟨Z2224,(R Z5312 u127 127),Z2224,Z2224⟩,⟨Z3109,Z6022,Z3109,Z3109⟩⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z4130,(R Z7044 u74 74),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R u96 Z1658 96),(R Z4726 u127 127),Z7757,(R u96 Z1658 96)⟩,⟨(R u112 Z2376 112),Z5455,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3375,(R Z6228 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4266,(R (R Z7208 u74 74) u82 82),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1860,Z4952,Z1860,Z1860⟩,⟨(R u113 Z2551 113),(R Z5586 u127 127),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3564,Z6530,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3830,(R (R Z6759 u74 74) u118 118),(R (R Z268 u2 2) u5 5)⟩,⟨(R (R Z1359 u74 74) u82 82),Z4446,Z7380,(R (R Z1359 u74 74) u82 82)⟩,⟨Z2122,Z5196,Z2122,Z2122⟩,⟨Z2992,(R Z5815 u127 127),Z2992,Z2992⟩⟩,⟨⟨Z478,Z4015,(R Z6914 u74 74),Z478⟩,⟨(R u32 Z1535 32),Z4603,(R Z7612 u83 83),(R u32 Z1535 32)⟩,⟨Z2240,Z5353,Z2240,Z2240⟩,⟨(R Z3157 u127 127),Z6068,(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨(R u13 Z739 13),Z4163,(R Z7096 u83 83),(R u13 Z739 13)⟩,⟨Z1755,Z4773,(R Z7788 u118 118),Z1755⟩,⟨(R u48 Z2407 48),Z5491,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3424,(R (R Z6350 u82 82) u83 83),Z3424,Z3424⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4306,(R Z7242 u74 74),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u101 (R Z1920 u97 97) 101),Z5008,(R u101 (R Z1920 u97 97) 101),(R u101 (R Z1920 u97 97) 101)⟩,⟨Z2662,Z5658,Z2662,Z2662⟩,⟨Z3642,Z6560,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z296,Z3869,(R Z6799 u82 82),Z296⟩,⟨(R Z1410 u83 83),Z4487,(R Z7513 u82 82),(R Z1410 u83 83)⟩,⟨Z2159,Z5229,Z2159,Z2159⟩,⟨Z3034,(R Z5862 u127 127),Z3034,Z3034⟩⟩,⟨⟨Z544,Z4054,(R (R Z6966 u83 83) u118 118),Z544⟩,⟨(R u32 Z1577 32),Z4643,Z7695,(R u32 Z1577 32)⟩,⟨(R u112 Z2275 112),Z5404,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3208 u118 118),Z6142,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4199,(R Z7132 u118 118),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1797,Z4816,Z1797,Z1797⟩,⟨(R u48 Z2463 48),Z5529,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3460,(R Z6393 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z1201,Z4342,(R Z7263 u74 74),Z1201⟩,⟨Z1968,Z5069,Z1968,Z1968⟩,⟨Z2748,Z5700,Z2748,Z2748⟩,⟨Z3684,Z6598,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3759,(R Z6688 u118 118),Z159⟩,⟨Z1250,Z4382,(R Z7323 u83 83),Z1250⟩,⟨(R u48 Z2045 48),(R Z5114 u127 127),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2885,Z5733,Z2885,Z2885⟩⟩,⟨⟨(R Z352 u67 67),Z3923,Z6842,(R Z352 u67 67)⟩,⟨(R u96 Z1452 96),Z4531,(R Z7546 u82 82),(R u96 Z1452 96)⟩,⟨Z2205,Z5286,Z2205,Z2205⟩,⟨Z3087,Z5986,Z3087,Z3087⟩⟩,⟨⟨Z601,Z4103,(R Z7017 u118 118),Z601⟩,⟨(R u96 Z1646 96),Z4699,Z7734,(R u96 Z1646 96)⟩,⟨Z2348,Z5435,Z2348,Z2348⟩,⟨Z3324,(R Z6195 u74 74),Z3324,Z3324⟩⟩,⟨⟨Z1008,Z4239,(R Z7177 u74 74),Z1008⟩,⟨Z1846,Z4923,Z1846,Z1846⟩,⟨(R u113 Z2506 113),Z5570,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3519,Z6494,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3811,(R Z6735 u83 83),(R Z189 u67 67)⟩,⟨Z1312,Z4415,(R Z7357 u118 118),Z1312⟩,⟨Z2084,Z5160,Z2084,Z2084⟩,⟨Z2958,Z5776,Z2958,Z2958⟩⟩,⟨⟨Z400,Z3990,Z6871,Z400⟩,⟨(R (R Z1516 u77 77) u85 85),Z4574,(R Z7588 u83 83),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2228,Z5329,Z2228,Z2228⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6035 u74 74),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u13 Z678 13),Z4138,(R Z7050 u74 74),(R u13 Z678 13)⟩,⟨Z1712,Z4734,(R Z7762 u118 118),Z1712⟩,⟨(R u112 Z2386 112),Z5460,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3385,Z6252,Z3385,Z3385⟩⟩,⟨⟨(R u21 Z1096 21),Z4274,(R (R Z7213 u74 74) u82 82),(R u21 Z1096 21)⟩,⟨Z1866,Z4969,Z1866,Z1866⟩,⟨(R u113 Z2604 113),Z5593,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3613,Z6535,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z283,Z3852,(R Z6766 u83 83),Z283⟩,⟨Z1371,Z4458,Z7386,Z1371⟩,⟨(R Z2131 u97 97),Z5205,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2996,Z5830,Z2996,Z2996⟩⟩,⟨⟨Z512,Z4026,Z6930,Z512⟩,⟨(R u96 Z1549 96),Z4614,(R Z7617 u83 83),(R u96 Z1549 96)⟩,⟨(R u48 Z2247 48),(R Z5362 u127 127),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3175,(R Z6084 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z768,Z4174,(R Z7101 u83 83),Z768⟩,⟨(R Z1759 u97 97),Z4784,(R Z7818 u118 118),(R Z1759 u97 97)⟩,⟨(R u48 Z2411 48),(R Z5498 u127 127),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3434,(R Z6360 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u21 Z1149 21),Z4315,(R Z7247 u74 74),(R u21 Z1149 21)⟩,⟨Z1937,(R Z5053 u127 127),Z1937,Z1937⟩,⟨Z2670,(R Z5662 u127 127),Z2670,Z2670⟩,⟨Z3651,Z6568,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z300,Z3874,(R Z6807 u83 83),Z300⟩,⟨(R u32 Z1414 32),Z4498,(R Z7519 u82 82),(R u32 Z1414 32)⟩,⟨Z2167,Z5241,Z2167,Z2167⟩,⟨(R Z3047 u127 127),Z5869,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z551,Z4063,Z6989,Z551⟩,⟨(R u32 Z1581 32),Z4654,(R Z7700 u118 118),(R u32 Z1581 32)⟩,⟨(R u112 Z2285 112),(R Z5414 u127 127),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u55 Z3228 55),(R Z6150 u118 118),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z894,Z4207,Z7138,Z894⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z4825 u127 127),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2472 112),Z5537,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3488,(R Z6406 u83 83),Z3488,Z3488⟩⟩,⟨⟨(R u32 Z1212 32),Z4350,(R Z7275 u74 74),(R u32 Z1212 32)⟩,⟨(R Z1999 u37 37),Z5074,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R (R Z2755 u50 50) u53 53),Z5705,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3703,(R Z6634 u118 118),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3710,Z6648,(R u65 Z21 65)⟩,⟨(R u32 Z1221 32),Z4359,(R Z7291 u74 74),(R u32 Z1221 32)⟩,⟨(R u101 Z2016 101),Z5088,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R u55 Z2796 55),Z5713,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3879,(R (R Z6813 u83 83) u118 118),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1425 32),(R Z4510 u127 127),(R Z7525 u82 82),(R u32 Z1425 32)⟩,⟨Z2183,(R Z5257 u127 127),Z2183,Z2183⟩,⟨Z3052,Z5955,Z3052,Z3052⟩⟩,⟨⟨(R Z563 u67 67),Z4074,Z6995,(R Z563 u67 67)⟩,⟨(R u96 Z1603 96),(R Z4671 u127 127),(R Z7713 u118 118),(R u96 Z1603 96)⟩,⟨(R u13 Z2311 13),Z5422,(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6168,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z941,Z4218,Z7144,Z941⟩,⟨Z1821,Z4865,Z1821,Z1821⟩,⟨(R u112 Z2477 112),Z5543,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3496,(R Z6416 u83 83),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3764,(R Z6714 u74 74),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4391,(R Z7330 u83 83),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),(R Z5137 u127 127),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2921 113),Z5745,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z360,Z3951,Z6849,Z360⟩,⟨Z1466,Z4542,(R Z7554 u82 82),Z1466⟩,⟨Z2212,Z5299,Z2212,Z2212⟩,⟨Z3098,Z6002,Z3098,Z3098⟩⟩,⟨⟨(R Z617 u74 74),Z4114,(R Z7028 u118 118),(R Z617 u74 74)⟩,⟨(R u96 Z1651 96),Z4710,Z7740,(R u96 Z1651 96)⟩,⟨(R u48 Z2359 48),Z5440,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3331,(R Z6208 u74 74),Z3331,Z3331⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R Z4250 u127 127),(R (R Z7183 u74 74) u118 118),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1852,Z4933,Z1852,Z1852⟩,⟨(R u113 Z2512 113),Z5577,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3528,Z6512,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3820,(R Z6748 u74 74),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1330,Z4427,Z7364,Z1330⟩,⟨Z2110,Z5184,Z2110,Z2110⟩,⟨(R (R Z2971 u50 50) u57 57),Z5794,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u65 Z446 65),Z3999,Z6894,(R u65 Z446 65)⟩,⟨(R u32 Z1522 32),Z4583,(R Z7595 u83 83),(R u32 Z1522 32)⟩,⟨Z2233,Z5336,Z2233,Z2233⟩,⟨Z3141,(R Z6050 u83 83),Z3141,Z3141⟩⟩,⟨⟨(R Z721 u77 77),Z4147,(R (R Z7082 u82 82) u83 83),(R Z721 u77 77)⟩,⟨(R (R Z1737 u2 2) u50 50),Z4755,(R Z7777 u118 118),(R (R Z1737 u2 2) u50 50)⟩,⟨Z2399,Z5476,Z2399,Z2399⟩,⟨Z3395,(R Z6274 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u21 Z1105 21),Z4286,(R (R Z7221 u74 74) u83 83),(R u21 Z1105 21)⟩,⟨(R u101 Z1901 101),Z4992,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2646,(R Z5607 u127 127),Z2646,Z2646⟩,⟨Z3618,Z6544,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z288,Z3860,(R Z6774 u118 118),Z288⟩,⟨Z1380,(R Z4467 u127 127),(R (R Z7491 u82 82) u83 83),Z1380⟩,⟨Z2141,Z5217,Z2141,Z2141⟩,⟨Z3006,(R Z5837 u127 127),Z3006,Z3006⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4038,(R Z6953 u82 82),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),Z4627,(R (R Z7626 u83 83) u118 118),(R u96 Z1560 96)⟩,⟨(R u48 Z2255 48),(R Z5372 u127 127),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3182,Z6106,Z3182,Z3182⟩⟩,⟨⟨Z775,(R Z4186 u127 127),Z7122,Z775⟩,⟨Z1765,Z4800,(R Z7825 u118 118),Z1765⟩,⟨(R u112 Z2434 112),Z5504,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3446,(R Z6374 u82 82),Z3446,Z3446⟩⟩,⟨⟨(R u55 Z1167 55),Z4327,(R Z7254 u74 74),(R u55 Z1167 55)⟩,⟨Z1950,Z5061,Z1950,Z1950⟩,⟨Z2675,Z5681,Z2675,Z2675⟩,⟨Z3658,Z6578,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3719,Z6666,(R u65 Z31 65)⟩,⟨(R u96 Z1236 96),(R Z4367 u127 127),(R Z7311 u82 82),(R u96 Z1236 96)⟩,⟨Z2030,Z5097,Z2030,Z2030⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z5720,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨Z335,Z3883,Z6830,Z335⟩,⟨(R u32 Z1432 32),Z4518,(R Z7530 u82 82),(R u32 Z1432 32)⟩,⟨(R Z2188 u74 74),Z5266,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3075,(R Z5963 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z573,Z4082,Z7002,Z573⟩,⟨(R u32 Z1629 32),Z4682,(R Z7718 u118 118),(R u32 Z1629 32)⟩,⟨Z2327,Z5427,Z2327,Z2327⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6182 u74 74) u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z989,Z4226,Z7156,Z989⟩,⟨Z1839,(R Z4903 u127 127),Z1839,Z1839⟩,⟨(R u112 Z2481 112),Z5557,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3503,(R Z6428 u83 83),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z182,Z3771,Z6721,Z182⟩,⟨Z1292,Z4399,Z7347,Z1292⟩,⟨(R u112 Z2070 112),Z5144,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2930 113),(R Z5749 u127 127),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z378,Z3975,Z6854,Z378⟩,⟨(R u21 (R u13 Z1483 13) 21),(R Z4550 u127 127),(R Z7566 u82 82),(R u21 (R u13 Z1483 13) 21)⟩,⟨Z2218,Z5305,Z2218,Z2218⟩,⟨Z3104,(R Z6012 u118 118),Z3104,Z3104⟩⟩,⟨⟨(R u13 Z634 13),Z4122,(R (R Z7040 u74 74) u83 83),(R u13 Z634 13)⟩,⟨(R u96 Z1655 96),(R Z4718 u127 127),Z7752,(R u96 Z1655 96)⟩,⟨(R u48 Z2363 48),Z5450,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3339,(R Z6222 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R Z1041 u82 82),Z4258,(R (R Z7204 u74 74) u82 82),(R Z1041 u82 82)⟩,⟨Z1857,Z4940,Z1857,Z1857⟩,⟨(R u113 Z2519 113),Z5582,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3559,Z6525,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z262,Z3825,(R Z6754 u74 74),Z262⟩,⟨(R Z1356 u74 74),Z4438,Z7369,(R Z1356 u74 74)⟩,⟨Z2116,(R Z5191 u127 127),Z2116,Z2116⟩,⟨Z2988,Z5811,Z2988,Z2988⟩⟩,⟨⟨Z471,Z4010,(R Z6906 u74 74),Z471⟩,⟨(R u32 Z1532 32),Z4594,(R (R Z7600 u83 83) u118 118),(R u32 Z1532 32)⟩,⟨Z2237,Z5345,Z2237,Z2237⟩,⟨(R Z3154 u127 127),Z6063,(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨(R u13 Z736 13),Z4155,(R Z7089 u82 82),(R u13 Z736 13)⟩,⟨Z1752,(R Z4767 u127 127),(R Z7782 u118 118),Z1752⟩,⟨(R u48 Z2404 48),Z5484,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3417,Z6287,Z3417,Z3417⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4299,(R Z7238 u74 74),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1912 101),(R Z5001 u127 127),(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨(R (R Z2650 u50 50) u51 51),Z5647,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3635,(R Z6550 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z293,Z3864,(R Z6795 u82 82),Z293⟩,⟨(R Z1407 u83 83),Z4482,(R (R Z7498 u82 82) u83 83),(R Z1407 u83 83)⟩,⟨Z2156,Z5224,Z2156,Z2156⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z5852 u127 127),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z539,(R Z4047 u127 127),(R Z6958 u82 82),Z539⟩,⟨(R u32 Z1574 32),Z4638,Z7691,(R u32 Z1574 32)⟩,⟨(R u112 Z2269 112),(R Z5381 u127 127),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3205 u118 118),Z6126,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4194,Z7128,(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z4812 u127 127),Z7832,(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2457 48),Z5521,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3455,(R (R Z6384 u82 82) u118 118),Z3455,Z3455⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z4335,(R Z7259 u74 74),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u101 Z1957 101),Z5066,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2679,Z5694,Z2679,Z2679⟩,⟨Z3679,Z6590,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3739,(R Z6680 u118 118),(R u65 Z68 65)⟩,⟨(R u96 Z1244 96),Z4375,(R Z7318 u82 82),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),Z5107,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u55 Z2843 55),Z5728,(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨(R Z347 u67 67),Z3895,Z6837,(R Z347 u67 67)⟩,⟨(R u96 Z1446 96),Z4526,(R Z7536 u82 82),(R u96 Z1446 96)⟩,⟨Z2202,Z5274,Z2202,Z2202⟩,⟨Z3081,(R Z5976 u82 82),Z3081,Z3081⟩⟩,⟨⟨Z590,Z4094,Z7007,Z590⟩,⟨(R u96 Z1643 96),(R Z4690 u127 127),(R Z7726 u118 118),(R u96 Z1643 96)⟩,⟨(R u101 Z2335 101),Z5432,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3320,(R Z6192 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z993,Z4234,(R Z7164 u118 118),Z993⟩,⟨Z1843,Z4910,Z1843,Z1843⟩,⟨(R u112 Z2485 112),Z5564,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3512,(R Z6444 u83 83),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z186,Z3794,Z6729,Z186⟩,⟨Z1305,Z4410,Z7353,Z1305⟩,⟨(R u112 Z2076 112),Z5152,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2937 113),Z5764,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z383,Z3983,Z6867,Z383⟩,⟨(R (R Z1513 u77 77) u85 85),Z4559,(R Z7582 u83 83),(R (R Z1513 u77 77) u85 85)⟩,⟨Z2225,Z5314,Z2225,Z2225⟩,⟨Z3115,Z6026,Z3115,Z3115⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z4131,(R Z7046 u74 74),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4727 u127 127),Z7758,(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2377 112),Z5456,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3376,(R Z6230 u74 74),Z3376,Z3376⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4267,(R (R Z7209 u74 74) u82 82),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1863,Z4953,Z1863,Z1863⟩,⟨(R u113 Z2556 113),Z5588,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3566,Z6532,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3831,(R Z6761 u74 74),(R (R Z269 u2 2) u5 5)⟩,⟨Z1360,Z4450,Z7381,Z1360⟩,⟨Z2125,Z5200,Z2125,Z2125⟩,⟨Z2993,(R Z5816 u127 127),Z2993,Z2993⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4018,(R Z6915 u74 74),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1546 96),Z4606,(R (R Z7613 u83 83) u118 118),(R u96 Z1546 96)⟩,⟨Z2241,Z5357,Z2241,Z2241⟩,⟨Z3158,Z6074,Z3158,Z3158⟩⟩,⟨⟨(R u13 Z740 13),Z4166,(R Z7097 u83 83),(R u13 Z740 13)⟩,⟨Z1756,Z4774,(R Z7789 u118 118),Z1756⟩,⟨(R u48 Z2408 48),Z5492,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3427,(R (R Z6351 u82 82) u83 83),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R Z4310 u127 127),(R (R Z7243 u74 74) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u101 (R Z1922 u97 97) 101),(R Z5028 u127 127),(R u101 (R Z1922 u97 97) 101),(R u101 (R Z1922 u97 97) 101)⟩,⟨Z2664,Z5659,Z2664,Z2664⟩,⟨Z3644,Z6562,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z297,Z3870,(R Z6800 u82 82),Z297⟩,⟨(R Z1411 u83 83),Z4490,(R Z7515 u82 82),(R Z1411 u83 83)⟩,⟨Z2162,Z5231,Z2162,Z2162⟩,⟨Z3035,Z5864,Z3035,Z3035⟩⟩,⟨⟨Z545,Z4055,(R Z6969 u83 83),Z545⟩,⟨(R u32 Z1578 32),(R Z4646 u127 127),Z7696,(R u32 Z1578 32)⟩,⟨(R u112 Z2279 112),Z5405,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3210 u118 118),Z6144,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4202,Z7134,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1799,Z4817,Z1799,Z1799⟩,⟨(R u48 Z2466 48),(R Z5531 u127 127),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3462,(R Z6396 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u32 Z1203 32),Z4343,(R Z7264 u74 74),(R u32 Z1203 32)⟩,⟨(R Z1976 u118 118),Z5070,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2749,(R Z5701 u127 127),Z2749,Z2749⟩,⟨Z3688,Z6600,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3760,Z6704,Z160⟩,⟨Z1254,Z4383,(R Z7325 u83 83),Z1254⟩,⟨(R u48 Z2047 48),Z5115,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2887 u118 118) u119 119),Z5734,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z353,Z3927,(R Z6843 u118 118),Z353⟩,⟨(R u96 Z1456 96),Z4534,(R (R Z7547 u82 82) u118 118),(R u96 Z1456 96)⟩,⟨Z2208,Z5288,Z2208,Z2208⟩,⟨Z3088,Z5990,Z3088,Z3088⟩⟩,⟨⟨(R Z612 u74 74),Z4106,Z7020,(R Z612 u74 74)⟩,⟨(R u96 Z1647 96),Z4702,Z7735,(R u96 Z1647 96)⟩,⟨(R u48 Z2349 48),Z5436,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3325,(R Z6196 u74 74),Z3325,Z3325⟩⟩,⟨⟨Z1010,Z4242,(R Z7178 u74 74),Z1010⟩,⟨Z1847,Z4924,Z1847,Z1847⟩,⟨(R u113 Z2507 113),(R Z5571 u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3521,Z6496,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3813,Z6737,(R Z190 u67 67)⟩,⟨Z1315,(R Z4418 u127 127),Z7359,Z1315⟩,⟨(R Z2105 u9 9),Z5163,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2959,Z5784,Z2959,Z2959⟩⟩,⟨⟨Z401,Z3991,Z6872,Z401⟩,⟨(R (R Z1517 u77 77) u85 85),Z4575,(R Z7590 u83 83),(R (R Z1517 u77 77) u85 85)⟩,⟨Z2229,Z5330,Z2229,Z2229⟩,⟨(R (R Z3131 u53 53) u57 57),Z6038,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u13 Z680 13),Z4139,(R Z7054 u82 82),(R u13 Z680 13)⟩,⟨Z1723,Z4737,Z7766,Z1723⟩,⟨(R u112 Z2387 112),Z5461,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3388,Z6254,Z3388,Z3388⟩⟩,⟨⟨(R u21 Z1100 21),Z4275,(R (R Z7216 u74 74) u83 83),(R u21 Z1100 21)⟩,⟨Z1869,Z4971,Z1869,Z1869⟩,⟨(R u113 Z2615 113),(R Z5597 u127 127),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3614,Z6536,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z284,Z3854,Z6768,Z284⟩,⟨Z1374,Z4459,(R Z7389 u118 118),Z1374⟩,⟨(R Z2133 u97 97),Z5208,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2997,(R Z5831 u127 127),Z2997,Z2997⟩⟩,⟨⟨Z518,Z4027,(R Z6948 u82 82),Z518⟩,⟨(R u96 Z1556 96),Z4615,(R (R Z7618 u83 83) u118 118),(R u96 Z1556 96)⟩,⟨(R u48 Z2248 48),Z5363,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3176,Z6090,Z3176,Z3176⟩⟩,⟨⟨(R Z771 u77 77),Z4175,(R (R Z7102 u83 83) u118 118),(R Z771 u77 77)⟩,⟨(R Z1760 u97 97),Z4785,Z7820,(R Z1760 u97 97)⟩,⟨(R u112 Z2428 112),Z5499,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3436,(R Z6362 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u21 Z1159 21),Z4318,(R Z7248 u74 74),(R u21 Z1159 21)⟩,⟨Z1943,(R Z5056 u127 127),Z1943,Z1943⟩,⟨Z2671,Z5668,Z2671,Z2671⟩,⟨Z3652,Z6573,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z308,Z3875,(R Z6808 u83 83),Z308⟩,⟨(R u32 Z1418 32),Z4499,(R Z7520 u82 82),(R u32 Z1418 32)⟩,⟨Z2168,Z5242,Z2168,Z2168⟩,⟨(R Z3048 u127 127),(R Z5870 u127 127),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z557,Z4066,Z6990,Z557⟩,⟨(R u32 Z1582 32),Z4658,Z7702,(R u32 Z1582 32)⟩,⟨(R u112 Z2286 112),(R Z5416 u127 127),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3234,(R Z6152 u118 118),Z3234,Z3234⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4210,Z7139,(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1814 u67 67) u97 97),Z4839,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2473 112),Z5538,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3489,(R Z6408 u83 83),Z3489,Z3489⟩⟩,⟨⟨(R u32 Z1215 32),Z4351,(R (R Z7278 u74 74) u118 118),(R u32 Z1215 32)⟩,⟨(R u101 Z2004 101),Z5075,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z5706 u127 127),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3704,(R Z6636 u118 118),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3712,Z6652,(R u65 Z22 65)⟩,⟨(R u96 Z1229 96),Z4362,(R (R Z7307 u82 82) u83 83),(R u96 Z1229 96)⟩,⟨(R u101 Z2018 101),Z5089,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R u55 Z2797 55),Z5714,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3880,(R Z6815 u83 83),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1426 32),(R Z4511 u127 127),(R (R Z7526 u82 82) u118 118),(R u32 Z1426 32)⟩,⟨(R Z2184 u74 74),Z5263,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3054,Z5956,Z3054,Z3054⟩⟩,⟨⟨(R Z564 u67 67),Z4075,(R Z6996 u118 118),(R Z564 u67 67)⟩,⟨(R u96 Z1604 96),Z4675,Z7715,(R u96 Z1604 96)⟩,⟨(R u13 Z2314 13),Z5423,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6170 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4219,Z7152,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1822,Z4868,Z1822,Z1822⟩,⟨(R u112 Z2478 112),Z5547,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3498,(R Z6422 u83 83),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z179,Z3765,(R Z6717 u82 82),Z179⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4394,Z7343,(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),Z5138,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2924 113),(R Z5746 u127 127),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z366,Z3959,Z6850,Z366⟩,⟨(R u21 Z1477 21),Z4543,(R Z7555 u82 82),(R u21 Z1477 21)⟩,⟨Z2214,(R Z5302 u127 127),Z2214,Z2214⟩,⟨Z3099,Z6004,Z3099,Z3099⟩⟩,⟨⟨(R u13 Z621 13),Z4115,(R Z7029 u118 118),(R u13 Z621 13)⟩,⟨(R u96 Z1652 96),Z4711,Z7748,(R u96 Z1652 96)⟩,⟨(R u48 Z2360 48),Z5441,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3333,(R Z6210 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(R Z4251 u127 127),(R Z7185 u74 74),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1853,(R Z4936 u127 127),Z1853,Z1853⟩,⟨(R u113 Z2514 113),Z5579,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3553,(R Z6514 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3821,(R (R Z6750 u74 74) u82 82),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1333,Z4430,(R Z7365 u118 118),Z1333⟩,⟨Z2112,Z5185,Z2112,Z2112⟩,⟨Z2978,Z5800,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z447 65),Z4002,(R Z6896 u118 118),(R u65 Z447 65)⟩,⟨(R u32 Z1523 32),(R Z4586 u127 127),(R Z7596 u83 83),(R u32 Z1523 32)⟩,⟨Z2234,Z5337,Z2234,Z2234⟩,⟨Z3150,(R Z6052 u83 83),Z3150,Z3150⟩⟩,⟨⟨(R Z723 u74 74),Z4150,(R Z7084 u82 82),(R Z723 u74 74)⟩,⟨Z1749,Z4757,Z7779,Z1749⟩,⟨Z2401,Z5477,Z2401,Z2401⟩,⟨Z3397,(R Z6276 u118 118),Z3397,Z3397⟩⟩,⟨⟨Z1113,Z4290,(R (R (R Z7222 u74 74) u83 83) u118 118),Z1113⟩,⟨(R u101 Z1905 101),Z4996,(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨Z2647,Z5610,Z2647,Z2647⟩,⟨Z3619,Z6546,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z289,Z3861,Z6776,Z289⟩,⟨Z1385,Z4470,(R (R Z7492 u82 82) u83 83),Z1385⟩,⟨Z2144,Z5218,Z2144,Z2144⟩,⟨Z3009,Z5847,Z3009,Z3009⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4039,(R (R Z6954 u82 82) u118 118),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),Z4631,(R Z7630 u83 83),(R u96 Z1561 96)⟩,⟨(R u48 Z2259 48),Z5376,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3184,(R Z6114 u82 82),Z3184,Z3184⟩⟩,⟨⟨Z777,(R Z4187 u127 127),(R Z7123 u118 118),Z777⟩,⟨Z1770,Z4802,(R Z7826 u118 118),Z1770⟩,⟨(R u112 Z2436 112),(R Z5505 u127 127),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3447,(R Z6376 u82 82),Z3447,Z3447⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4330,(R Z7255 u74 74),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u101 Z1951 101),Z5063,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2676,Z5684,Z2676,Z2676⟩,⟨Z3660,Z6580,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z3721,Z6668,(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨(R u96 Z1238 96),Z4370,(R Z7313 u82 82),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),(R Z5101 u127 127),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z5721,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨Z336,Z3884,Z6832,Z336⟩,⟨(R u96 Z1440 96),Z4519,(R Z7532 u82 82),(R u96 Z1440 96)⟩,⟨Z2189,(R Z5267 u127 127),Z2189,Z2189⟩,⟨Z3077,(R Z5964 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z574,Z4086,Z7003,Z574⟩,⟨(R u32 Z1633 32),Z4683,Z7720,(R u32 Z1633 32)⟩,⟨(R u101 Z2329 101),Z5429,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3317,(R (R Z6183 u74 74) u83 83),Z3317,Z3317⟩⟩,⟨⟨Z990,Z4227,Z7157,Z990⟩,⟨Z1840,Z4904,Z1840,Z1840⟩,⟨(R u112 Z2482 112),Z5560,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3505,(R (R Z6430 u83 83) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z183,Z3773,Z6722,Z183⟩,⟨Z1293,Z4403,(R Z7348 u118 118),Z1293⟩,⟨(R u112 Z2071 112),Z5145,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2933 113),(R Z5751 u127 127),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z379,Z3978,Z6863,Z379⟩,⟨(R u21 Z1484 21),(R Z4551 u127 127),(R Z7578 u83 83),(R u21 Z1484 21)⟩,⟨Z2219,(R Z5306 u127 127),Z2219,Z2219⟩,⟨Z3105,Z6018,Z3105,Z3105⟩⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z4123,(R Z7042 u74 74),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R u96 Z1656 96),(R Z4719 u127 127),Z7753,(R u96 Z1656 96)⟩,⟨(R u48 Z2364 48),(R Z5453 u127 127),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3352,(R Z6224 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u21 Z1044 21),Z4259,(R (R Z7205 u74 74) u82 82),(R u21 Z1044 21)⟩,⟨Z1858,Z4945,Z1858,Z1858⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z5583 u127 127),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3560,Z6526,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z263,Z3827,(R Z6755 u74 74),Z263⟩,⟨(R (R Z1357 u74 74) u82 82),Z4439,Z7377,(R (R Z1357 u74 74) u82 82)⟩,⟨Z2119,(R Z5192 u127 127),Z2119,Z2119⟩,⟨Z2989,(R Z5813 u127 127),Z2989,Z2989⟩⟩,⟨⟨Z472,Z4011,(R Z6907 u74 74),Z472⟩,⟨(R u32 Z1533 32),Z4598,(R Z7602 u83 83),(R u32 Z1533 32)⟩,⟨Z2238,Z5350,Z2238,Z2238⟩,⟨(R Z3155 u127 127),Z6064,(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨(R u13 Z737 13),Z4158,(R (R Z7090 u82 82) u118 118),(R u13 Z737 13)⟩,⟨Z1753,Z4768,Z7784,Z1753⟩,⟨(R u48 Z2405 48),Z5486,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3418,Z6288,Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4302,(R Z7239 u74 74),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u101 (R Z1918 u97 97) 101),Z5002,(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z5649 u127 127),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3639,(R Z6552 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z294,Z3866,(R Z6796 u82 82),Z294⟩,⟨(R Z1408 u83 83),Z4483,(R (R Z7499 u82 82) u83 83),(R Z1408 u83 83)⟩,⟨Z2157,Z5225,Z2157,Z2157⟩,⟨(R (R Z3025 u51 51) u57 57),Z5857,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z541,Z4050,(R Z6962 u83 83),Z541⟩,⟨(R u32 Z1575 32),Z4639,(R Z7692 u118 118),(R u32 Z1575 32)⟩,⟨(R u112 Z2273 112),(R Z5389 u127 127),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3206 u118 118),Z6130,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4195,Z7130,(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1791 u3 3) u51 51),Z4814,(R Z7834 u118 118),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2458 48),Z5524,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3456,(R Z6390 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R (R Z1199 u83 83) u119 119),Z4338,(R (R Z7260 u74 74) u118 118),(R (R Z1199 u83 83) u119 119)⟩,⟨(R u101 Z1959 101),Z5067,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2680,Z5695,Z2680,Z2680⟩,⟨Z3680,Z6592,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3756,(R Z6684 u118 118),Z141⟩,⟨(R u96 Z1245 96),Z4378,(R Z7321 u83 83),(R u96 Z1245 96)⟩,⟨(R u48 Z2041 48),Z5110,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2853,Z5730,Z2853,Z2853⟩⟩,⟨⟨(R Z348 u67 67),Z3915,Z6839,(R Z348 u67 67)⟩,⟨(R u96 Z1450 96),Z4527,(R Z7537 u82 82),(R u96 Z1450 96)⟩,⟨Z2203,Z5277,Z2203,Z2203⟩,⟨Z3082,(R Z5978 u83 83),Z3082,Z3082⟩⟩,⟨⟨Z591,Z4098,Z7008,Z591⟩,⟨(R u96 Z1644 96),(R Z4691 u127 127),Z7730,(R u96 Z1644 96)⟩,⟨(R u101 Z2338 101),Z5433,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3321,(R Z6193 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z999,Z4235,(R (R Z7174 u74 74) u82 82),Z999⟩,⟨Z1844,Z4916,Z1844,Z1844⟩,⟨(R u112 Z2487 112),(R Z5565 u127 127),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3514,(R Z6446 u83 83),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z187,Z3800,(R Z6731 u74 74),Z187⟩,⟨Z1306,Z4411,Z7355,Z1306⟩,⟨Z2079,(R Z5156 u127 127),Z2079,Z2079⟩,⟨(R u113 Z2939 113),(R Z5767 u127 127),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z386,Z3986,Z6868,Z386⟩,⟨(R Z1514 u85 85),Z4562,(R (R Z7583 u83 83) u118 118),(R Z1514 u85 85)⟩,⟨Z2226,Z5316,Z2226,Z2226⟩,⟨Z3121,Z6030,Z3121,Z3121⟩⟩,⟨⟨Z671,Z4134,(R Z7047 u74 74),Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4730 u127 127),(R Z7760 u118 118),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2378 112),Z5457,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3378,(R Z6232 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4270,(R (R (R Z7210 u74 74) u82 82) u118 118),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1864,Z4959,Z1864,Z1864⟩,⟨(R (R Z2574 u82 82) u118 118),Z5591,(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3572,Z6533,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3842,(R Z6762 u74 74),(R (R Z270 u2 2) u5 5)⟩,⟨Z1362,Z4454,(R Z7383 u118 118),Z1362⟩,⟨Z2128,Z5202,Z2128,Z2128⟩,⟨Z2994,Z5825,Z2994,Z2994⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4019,Z6923,(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1547 96),Z4607,(R Z7615 u83 83),(R u96 Z1547 96)⟩,⟨Z2242,Z5359,Z2242,Z2242⟩,⟨Z3163,Z6076,Z3163,Z3163⟩⟩,⟨⟨Z743,Z4167,(R Z7098 u83 83),Z743⟩,⟨Z1757,Z4775,(R Z7790 u118 118),Z1757⟩,⟨(R u48 Z2409 48),Z5495,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3432,(R (R Z6352 u82 82) u83 83),Z3432,Z3432⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R Z4311 u127 127),(R Z7245 u74 74),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u101 (R Z1923 u97 97) 101),Z5043,(R u101 (R Z1923 u97 97) 101),(R u101 (R Z1923 u97 97) 101)⟩,⟨Z2665,Z5660,Z2665,Z2665⟩,⟨Z3645,Z6564,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z298,Z3872,(R Z6803 u82 82),Z298⟩,⟨(R Z1412 u83 83),Z4491,(R Z7516 u82 82),(R Z1412 u83 83)⟩,⟨Z2164,Z5235,Z2164,Z2164⟩,⟨Z3045,(R Z5865 u127 127),Z3045,Z3045⟩⟩,⟨⟨Z548,Z4058,Z6983,Z548⟩,⟨(R u32 Z1579 32),(R Z4647 u127 127),Z7698,(R u32 Z1579 32)⟩,⟨(R u112 Z2280 112),Z5412,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u55 Z3222 55),Z6146,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4203,Z7135,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1808,Z4818,Z1808,Z1808⟩,⟨(R u48 Z2467 48),Z5533,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3465,(R Z6398 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u32 Z1206 32),Z4346,(R Z7272 u74 74),(R u32 Z1206 32)⟩,⟨Z1977,Z5071,Z1977,Z1977⟩,⟨Z2750,Z5702,Z2750,Z2750⟩,⟨Z3697,Z6630,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3761,Z6708,Z161⟩,⟨Z1255,Z4386,(R Z7326 u83 83),Z1255⟩,⟨(R u48 Z2048 48),Z5117,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2888 u118 118) u119 119),Z5739,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z354,Z3931,Z6845,Z354⟩,⟨(R u96 Z1457 96),Z4535,(R Z7549 u82 82),(R u96 Z1457 96)⟩,⟨Z2209,(R Z5291 u127 127),Z2209,Z2209⟩,⟨Z3092,Z5992,Z3092,Z3092⟩⟩,⟨⟨(R Z613 u74 74),Z4107,Z7021,(R Z613 u74 74)⟩,⟨(R u96 Z1648 96),Z4703,(R Z7736 u118 118),(R u96 Z1648 96)⟩,⟨(R u48 Z2350 48),Z5437,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3326,(R Z6198 u74 74),Z3326,Z3326⟩⟩,⟨⟨Z1014,Z4243,(R Z7179 u74 74),Z1014⟩,⟨Z1848,Z4926,Z1848,Z1848⟩,⟨(R u113 Z2508 113),Z5573,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3522,Z6498,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3816,Z6742,(R Z191 u67 67)⟩,⟨Z1316,(R Z4419 u127 127),Z7360,Z1316⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z5164 u127 127),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2962,(R Z5785 u127 127),Z2962,Z2962⟩⟩,⟨⟨Z403,Z3994,(R Z6887 u82 82),Z403⟩,⟨(R (R Z1518 u77 77) u85 85),Z4578,(R Z7591 u83 83),(R (R Z1518 u77 77) u85 85)⟩,⟨Z2230,Z5332,Z2230,Z2230⟩,⟨Z3137,Z6040,Z3137,Z3137⟩⟩,⟨⟨Z697,Z4142,Z7058,Z697⟩,⟨(R Z1734 u2 2),Z4743,Z7767,(R Z1734 u2 2)⟩,⟨(R u112 Z2388 112),Z5462,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3392,Z6258,Z3392,Z3392⟩⟩,⟨⟨(R u21 Z1101 21),Z4278,(R (R Z7217 u74 74) u83 83),(R u21 Z1101 21)⟩,⟨Z1870,Z4973,Z1870,Z1870⟩,⟨(R (R Z2626 u83 83) u119 119),Z5598,(R (R Z2626 u83 83) u119 119),(R (R Z2626 u83 83) u119 119)⟩,⟨Z3615,Z6541,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z285,Z3855,Z6769,Z285⟩,⟨Z1375,Z4462,(R Z7390 u118 118),Z1375⟩,⟨(R Z2134 u97 97),Z5209,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2998,Z5833,Z2998,Z2998⟩⟩,⟨⟨Z519,Z4031,(R Z6949 u82 82),Z519⟩,⟨(R u96 Z1557 96),(R Z4618 u127 127),(R Z7621 u83 83),(R u96 Z1557 96)⟩,⟨(R u48 Z2249 48),Z5368,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3179,Z6092,Z3179,Z3179⟩⟩,⟨⟨(R Z772 u77 77),Z4179,(R Z7104 u83 83),(R Z772 u77 77)⟩,⟨(R Z1761 u97 97),Z4791,Z7821,(R Z1761 u97 97)⟩,⟨(R u112 Z2429 112),Z5501,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3437,(R Z6364 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u21 Z1160 21),Z4319,(R Z7250 u74 74),(R u21 Z1160 21)⟩,⟨(R Z1945 u37 37),Z5058,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2672,Z5669,Z2672,Z2672⟩,⟨Z3653,Z6574,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z309,Z3876,(R Z6809 u83 83),Z309⟩,⟨(R u32 Z1419 32),Z4502,(R Z7521 u82 82),(R u32 Z1419 32)⟩,⟨Z2170,Z5250,Z2170,Z2170⟩,⟨Z3049,(R Z5871 u127 127),Z3049,Z3049⟩⟩,⟨⟨(R Z559 u67 67),Z4067,Z6991,(R Z559 u67 67)⟩,⟨(R u96 Z1599 96),Z4659,Z7703,(R u96 Z1599 96)⟩,⟨(R u112 Z2287 112),(R Z5417 u127 127),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3264,Z6160,Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4211,(R Z7140 u118 118),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z4848 u127 127),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2474 112),Z5539,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3491,(R Z6410 u83 83),Z3491,Z3491⟩⟩,⟨⟨(R u32 Z1216 32),Z4354,(R Z7280 u74 74),(R u32 Z1216 32)⟩,⟨(R u101 Z2007 101),Z5077,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z5707 u127 127),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3706,Z6642,Z3706,Z3706⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40972 ok40972)
