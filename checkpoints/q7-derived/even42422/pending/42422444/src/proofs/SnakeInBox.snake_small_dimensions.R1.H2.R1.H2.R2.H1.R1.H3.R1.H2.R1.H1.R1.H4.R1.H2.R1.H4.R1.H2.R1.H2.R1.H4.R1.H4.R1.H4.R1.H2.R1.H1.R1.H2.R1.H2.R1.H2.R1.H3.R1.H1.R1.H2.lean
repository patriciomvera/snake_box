import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s30749 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 57349) (lf 57349)) (node (lf 14966579351) (lf 6346382606463792283672) (lf 14966579351) (lf 14966579351)) (node (lf 1564849) (lf 9372081006510169096264) (lf 1564849) (lf 1564849)) (node (lf 6375989279) (lf 1126035155900645384) (lf 6375989279) (lf 6375989279))) (node (node (lf 42334217805837) (lf 3318163) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884139) (lf 9372026936926361485336) (lf 130304812884139) (lf 130304812884139)) (node (lf 8043708269824413548682) (lf 945832893064945676) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507057627309) (lf 7748434229762512535566) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114908697043081) (lf 878288798956634136) (lf 114908697043081) (lf 114908697043081)) (node (lf 1482805) (lf 8043555122140730982430) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 93469629751338) (lf 16174948497) (lf 16174948497)) (node (lf 1144050661371822294) (lf 115458787917846) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 963870386419851410) (lf 5829855753602429288464) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 138001394393259) (lf 8043708253324154880046) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973401673) (lf 1062964968028782625) (lf 5973401673) (lf 5973401673)) (node (lf 1056895) (lf 16510386244) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1543626759) (lf 3326259) (lf 1543626759) (lf 1543626759)) (node (lf 12148121769) (lf 6862900447727854010392) (lf 12148121769) (lf 12148121769)) (node (lf 1728707) (lf 9371909876321398472788) (lf 1728707) (lf 1728707)) (node (lf 778273) (lf 765703205513674764) (lf 778273) (lf 778273))) (node (node (lf 918828892453707914) (lf 3441009) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 97318524477583) (lf 6641602571436743295004) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082829) (lf 801729253887852558) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957100495022) (lf 909818394126663700) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 29139004497941) (lf 981891931620196380) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437260579666835947542) (lf 7379535385880762466334) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 8929206034056095482002) (lf 882798996258062378) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 69827377979483) (lf 1125997774518566962) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7969822190145161560200) (lf 7379400270195359711248) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4094009373) (lf 9298077846437966217268) (lf 4094009373) (lf 4094009373)) (node (lf 14564270233) (lf 1157562559563251828) (lf 14564270233) (lf 14564270233)) (node (lf 3350935) (lf 16510779508) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110511187435657) (lf 3260741) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416524455) (lf 6715425574329711493144) (lf 12416524455) (lf 12416524455)) (node (lf 598023) (lf 88520216551438) (lf 598023) (lf 598023)) (node (lf 1810593) (lf 1107993269868462092) (lf 1810593) (lf 1810593))) (node (node (lf 87420906365067) (lf 3539321) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288719377) (lf 7527091322972686172188) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898083468) (lf 91270270844948) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880243) (lf 9002812830075578630164) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339658901) (lf 963877534318641198) (lf 99516339658901) (lf 99516339658901)) (node (lf 7010591510958326464662) (lf 9298113863140357341214) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470319253) (lf 17248436274) (lf 134704470319253) (lf 134704470319253)) (node (lf 9372076526007534436538) (lf 97867943788586) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 14698373259) (lf 8855148803294062952464) (lf 14698373259) (lf 14698373259)) (node (lf 4228341807) (lf 9371846809433940754486) (lf 4228341807) (lf 4228341807)) (node (lf 14698569931) (lf 1107966881320566792) (lf 14698569931) (lf 14698569931)) (lf 3375377))) (node (node (node (lf 11476770955) (lf 3490125) (lf 11476770955) (lf 11476770955)) (node (lf 837765199746654346) (lf 9371846792941266337816) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 118761216090248) (lf 1157559253780561928) (lf 118761216090248) (lf 118761216090248)) (node (lf 1925323) (lf 9002677718788222386190) (lf 1925323) (lf 1925323))) (node (node (lf 26939175854093) (lf 3408255) (lf 26939175854093) (lf 26939175854093)) (node (lf 16174686377) (lf 9371864809538799108124) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 1125988427461771284) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028021) (lf 945847191279910934) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 47832447049751) (lf 963882483530252364) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639129) (lf 9371765739143089799212) (lf 12416639129) (lf 12416639129)) (node (lf 5839151127) (lf 1098986069003108385) (lf 5839151127) (lf 5839151127)) (node (lf 9445872513900345000124) (lf 7453367409167124955186) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832345237) (lf 7527109330774125920272) (lf 14832345237) (lf 14832345237)) (node (lf 17114325167) (lf 7896134307331279798330) (lf 17114325167) (lf 17114325167)) (node (lf 16980353243) (lf 7453286321284087955464) (lf 16980353243) (lf 16980353243)) (lf 3522841)))) (node (node (node (node (lf 1597579) (lf 3326251) (lf 1597579) (lf 1597579)) (node (lf 105014031999119) (lf 7379400274593406222360) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548465) (lf 9298122895628379537484) (lf 1548465) (lf 1548465)) (node (lf 14967070927) (lf 7231763265011608305676) (lf 14967070927) (lf 14967070927))) (node (node (lf 95117487743115) (lf 3440993) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577741) (lf 6420178592157042720796) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 17248124940) (lf 1679437) (lf 1679437)) (node (lf 1080994218401956012) (lf 111060204470286) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10134659219) (lf 900827138058944536) (lf 10134659219) (lf 10134659219)) (node (lf 12416622771) (lf 7822203200455068467230) (lf 12416622771) (lf 12416622771)) (node (lf 185823237144659) (lf 107763280912452) (lf 185823237144659) (lf 185823237144659)) (node (lf 1144050111280234678) (lf 137449020801046) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 48929945346069) (lf 6862873421732043227152) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819325099) (lf 7822239241346715402292) (lf 12819325099) (lf 12819325099)) (node (lf 5973385241) (lf 135254024396882) (lf 5973385241) (lf 5973385241)) (node (lf 2105599) (lf 134153975529546) (lf 2105599) (lf 2105599)))) (node (node (node (lf 40133315338247) (lf 3522871) (lf 40133315338247) (lf 40133315338247)) (node (lf 1474728) (lf 7822131139562495524888) (lf 1474728) (lf 1474728)) (node (lf 1459208065542299652) (lf 9372062998708729348180) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 729169) (lf 11141218316) (lf 729169) (lf 729169))) (node (node (lf 25839664226315) (lf 3539313) (lf 25839664226315) (lf 25839664226315)) (node (lf 96218744414351) (lf 7379481341585722294300) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 909815644944941070) (lf 130305886871693) (lf 130305886871693)) (node (lf 13577380161132188794928) (lf 1098969578476568596) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 46732801155093) (lf 878297595452440606) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107859607) (lf 7527172388865490616350) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158293) (lf 11409825834) (lf 64327135158293) (lf 64327135158293)) (node (lf 1702428837122097210) (lf 1098986072358944836) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 14698143901) (lf 8043483056850111528976) (lf 14698143901) (lf 14698143901)) (node (lf 12685107373) (lf 9298113875234985246772) (lf 12685107373) (lf 12685107373)) (node (lf 51133398278219) (lf 6567671468958578475016) (lf 51133398278219) (lf 51133398278219)) (lf 3514795))) (node (node (node (lf 109961364504713) (lf 3342663) (lf 109961364504713) (lf 109961364504713)) (node (lf 12416524425) (lf 7896017195049270280216) (lf 12416524425) (lf 12416524425)) (node (lf 1468220762757857286) (lf 1157502079175065608) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 2105553) (lf 9224281840953506480140) (lf 2105553) (lf 2105553))) (node (node (lf 113810124972175) (lf 3277179) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583703085) (lf 7527109337371195686940) (lf 7583703085) (lf 7583703085)) (node (lf 5302214671) (lf 882794047583322132) (lf 5302214671) (lf 5302214671)) (node (lf 9224480056519836713138) (lf 111060607123476) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810733705035423890) (lf 954870335600754742) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9076653868811560468630) (lf 9150548917749667250206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330671253) (lf 135251876913202) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727732084797) (lf 107763548586026) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 981886983952629898) (lf 7379472327789397770256) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 4228309023) (lf 8043744286519220420662) (lf 4228309023) (lf 4228309023)) (node (lf 6241869909) (lf 7748308125674411048968) (lf 6241869909) (lf 6241869909)) (lf 3490065))) (node (node (node (lf 13624270987) (lf 3195219) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 9298077831044803428376) (lf 1417261) (lf 1417261)) (node (lf 50032947060747) (lf 1157506477490077708) (lf 50032947060747) (lf 50032947060747)) (node (lf 15772246187) (lf 82472901722126) (lf 15772246187) (lf 15772246187))) (node (node (lf 26939175837705) (lf 878285499884830736) (lf 26939175837705) (lf 26939175837705)) (node (lf 168228903354419) (lf 9298113862040845713436) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965257) (lf 882787994900373526) (lf 7583965257) (lf 7583965257)) (node (lf 1135043461982863540) (lf 1125991176375058454) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10256777044239291965446) (lf 963883583041880142) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16711622837) (lf 9371783753541599313964) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415255) (lf 1126007667169984545) (lf 135804250415255) (lf 135804250415255)) (node (lf 14093889002893577273406) (lf 115460666966066) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 8117414157133615890572) (lf 7822320286348798918672) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 516153) (lf 9371900854828492554298) (lf 516153) (lf 516153)) (node (lf 14832803997) (lf 1107993269600026632) (lf 14832803997) (lf 14832803997)) (lf 3473693)))) (node (node (node (node (lf 1409359877) (lf 3506477) (lf 1409359877) (lf 1409359877)) (node (lf 270367) (lf 7895909108658213191704) (lf 270367) (lf 270367)) (node (lf 1515681) (lf 9372062994310682837068) (lf 1515681) (lf 1515681)) (node (lf 17114587351) (lf 6272559594774731063308) (lf 17114587351) (lf 17114587351))) (node (node (lf 112711552835723) (lf 3539297) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812884109) (lf 7600770212876601507868) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388872717) (lf 1157559254048997388) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114734767) (lf 16509943822) (lf 17114734767) (lf 17114734767))) (node (node (lf 1237139) (lf 1144021517937393688) (lf 1237139) (lf 1237139)) (node (lf 12416622741) (lf 7600869293167915466782) (lf 12416622741) (lf 12416622741)) (node (lf 133605092925651) (lf 2105510) (lf 133605092925651) (lf 133605092925651)) (node (lf 1693423836756377656) (lf 909820594357878826) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 84122774184073) (lf 7895891089861657165840) (lf 84122774184073) (lf 84122774184073)) (node (lf 16845856947) (lf 7822320306140008218676) (lf 16845856947) (lf 16845856947)) (node (lf 14564384981) (lf 16375881844) (lf 14564384981) (lf 14564384981)) (node (lf 3162371) (lf 1126035160329830474) (lf 3162371) (lf 3162371)))) (node (node (node (lf 22541666230281) (lf 3408193) (lf 22541666230281) (lf 22541666230281)) (node (lf 11678318759) (lf 9150296712871999160344) (lf 11678318759) (lf 11678318759)) (node (lf 954875284611965122) (lf 9372062999808240975958) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1827037) (lf 7231889365801174908940) (lf 1827037) (lf 1827037))) (node (node (lf 43432789811215) (lf 3342709) (lf 43432789811215) (lf 43432789811215)) (node (lf 11745452175) (lf 7379508363183486566428) (lf 11745452175) (lf 11745452175)) (node (lf 130306960629957) (lf 1062938032275816462) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175177905) (lf 7453250299084138692628) (lf 16175177905) (lf 16175177905))) (node (node (lf 10182836931263069331460) (lf 954870333990141982) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 135802505322675) (lf 7896125284738862252062) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762089264516544363790356) (lf 1157559256062263338) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139105067229403) (lf 14094221394) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 14698127499) (lf 6641539514444890226704) (lf 14698127499) (lf 14698127499)) (node (lf 12685058205) (lf 9371909858729212428340) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694859) (lf 9224002615577585745928) (lf 67626072694859) (lf 67626072694859)) (lf 3211529))) (node (node (node (lf 1006739467) (lf 3539273) (lf 1006739467) (lf 1006739467)) (node (lf 1342104577880981547) (lf 7527091320773662916632) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 4899512329) (lf 801729253485199368) (lf 4899512329) (lf 4899512329)) (node (lf 1925315) (lf 16509927436) (lf 1925315) (lf 1925315))) (node (node (lf 113811198828687) (lf 3391869) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702701) (lf 7822320292945868685340) (lf 11879702701) (lf 11879702701)) (node (lf 14966972619) (lf 10805739540) (lf 14966972619) (lf 14966972619)) (node (lf 66528305913909) (lf 129752305074196) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 954862087519273109) (lf 954870335869190202) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8120639543) (lf 9372026940224896368670) (lf 8120639543) (lf 8120639543)) (node (lf 8117540287063797563540) (lf 945863679390810145) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 114852675792889672658288700) (lf 115460130095146) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237020685) (lf 9371720687753653223440) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819325111) (lf 9372062982216054931510) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 9224047651573859532808) (lf 6241820749) (lf 6241820749)) (lf 3293461))) (node (node (node (lf 1155085) (lf 3342675) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 8043735262827291246616) (lf 59926672416781) (lf 59926672416781)) (node (lf 1486237360156401674) (lf 141298385387532) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 62129722466349) (lf 11141234702) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907429036952849072136) (lf 878297594512916496) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 100617462112403) (lf 9371909845535072895004) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027448521) (lf 945844442500841494) (lf 14027448521) (lf 14027448521)) (node (lf 140204444672243) (lf 9002776802378071228438) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118208171548823) (lf 1135023667417153620) (lf 118208171548823) (lf 118208171548823)) (node (lf 1531963) (lf 7896134299634698403884) (lf 1531963) (lf 1531963)) (node (lf 1108007568621101266) (lf 13557309514) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204578889919) (lf 137450899849266) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 52231030431759) (lf 9371864802941729341456) (lf 52231030431759) (lf 52231030431759)) (node (lf 499761) (lf 8855355999663247949896) (lf 499761) (lf 499761)) (node (lf 1826911) (lf 115457848393736) (lf 1826911) (lf 1826911)) (lf 3408159)))) (node (node (node (node (lf 4630683653) (lf 3195187) (lf 4630683653) (lf 4630683653)) (node (lf 1319071) (lf 6346391613663047041048) (lf 1319071) (lf 1319071)) (node (lf 2105505) (lf 9372026966613175435342) (lf 2105505) (lf 2105505)) (node (lf 17114587295) (lf 1107966881589002252) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552966797) (lf 3342701) (lf 112711552966797) (lf 112711552966797)) (node (lf 1360121175547961358) (lf 8855148809891132719132) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 100344827939109294114947140) (lf 725160913396727822) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772278959) (lf 82473304375316) (lf 15772278959) (lf 15772278959))) (node (node (lf 1728659) (lf 900827138327379996) (lf 1728659) (lf 1728659)) (node (lf 16443220149) (lf 7527091324072197799966) (lf 16443220149) (lf 16443220149)) (node (lf 8929206034056162730178) (lf 16510140577) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153058410315284664) (lf 135251340083242) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 119309428007061) (lf 6198808649475800924176) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094124061) (lf 9371846808334429126708) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 17249026170) (lf 14564368585) (lf 14564368585)) (node (lf 3260675) (lf 137453047332946) (lf 3260675) (lf 3260675)))) (node (node (node (lf 79791760533807327459983364) (lf 3522881) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1333096279248805896) (lf 7527046284777389129752) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 5839118409) (lf 9372063014101892137072) (lf 5839118409) (lf 5839118409)) (node (lf 1826977) (lf 1107978976217088012) (lf 1826977) (lf 1826977))) (node (node (lf 81604190059559036492267526) (lf 3424633) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12819226767) (lf 9297969746852769595420) (lf 12819226767) (lf 12819226767)) (node (lf 8117504253868195217548) (lf 1125988427059118094) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662547) (lf 7231925398996240449556) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321931657363) (lf 954870334661230632) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015642742935) (lf 7896161313535881281566) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330785989) (lf 882803394304573490) (lf 121510330785989) (lf 121510330785989)) (node (lf 9372081034555501134042) (lf 16375922804) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 12550660235) (lf 7600770206279531741200) (lf 12550660235) (lf 12550660235)) (node (lf 16980091037) (lf 7822257256844736544822) (lf 16980091037) (lf 16980091037)) (node (lf 16846135515) (lf 747678911130927112) (lf 16846135515) (lf 16846135515)) (lf 3326221))) (node (node (node (lf 5033287691) (lf 3260747) (lf 5033287691) (lf 5033287691)) (node (lf 102816082665643) (lf 7600959361861928157208) (lf 102816082665643) (lf 102816082665643)) (node (lf 118761216090308) (lf 1157540562082611208) (lf 118761216090308) (lf 118761216090308)) (node (lf 16846266603) (lf 6567707501054132387854) (lf 16846266603) (lf 16846266603))) (node (node (lf 927837191354318991) (lf 3506557) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11879686313) (lf 7822338307344378200092) (lf 11879686313) (lf 11879686313)) (node (lf 999913480378728590) (lf 1098966829697499156) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1675407238955171892) (lf 765703206184763414) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 47830836387863) (lf 963880284506996808) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639529) (lf 9372026945722454507560) (lf 8120639529) (lf 8120639529)) (node (lf 9003002018649834291348) (lf 17248583748) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139105067245789) (lf 16510173226) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10478164998020239958028) (lf 7379508356586416799760) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819292335) (lf 8855337977568157040698) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 11141185544) (lf 6241755165) (lf 6241755165)) (lf 3408153))) (node (node (node (lf 24740957921293) (lf 3359067) (lf 24740957921293) (lf 24740957921293)) (node (lf 12684992683) (lf 9298122867041077215256) (lf 12684992683) (lf 12684992683)) (node (lf 129207314784459) (lf 882794047046451212) (lf 129207314784459) (lf 129207314784459)) (node (lf 1639378441399271468) (lf 93468018163726) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 114908697059469) (lf 963877532305375248) (lf 114908697059469) (lf 114908697059469)) (node (lf 1089973376620331187) (lf 7527046288075924013086) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16174948557) (lf 1098966829831716886) (lf 16174948557) (lf 16174948557)) (node (lf 140204310421719) (lf 8707664925995200561174) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 819742003801809042) (lf 1144034165206794330) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 11585104751533025091626) (lf 9372080991117006307372) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1108007568621101206) (lf 135253487525962) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 17114783935) (lf 9002956971651933814852) (lf 17114783935) (lf 17114783935))) (node (node (lf 10551960982613844549646) (lf 8043744265628499492880) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 401441) (lf 8855419050058031251528) (lf 401441) (lf 401441)) (node (lf 6376087583) (lf 16509894664) (lf 6376087583) (lf 6376087583)) (lf 3424553))))) (node (node (node (node (node (lf 90117) (lf 3244331) (lf 90117) (lf 90117)) (node (lf 12819095695) (lf 6420169582758764707864) (lf 12819095695) (lf 12819095695)) (node (lf 1564833) (lf 8043735291414593568844) (lf 1564833) (lf 1564833)) (node (lf 8523603999) (lf 5460875833932270125068) (lf 8523603999) (lf 8523603999))) (node (node (lf 81000833945388945089052676) (lf 3342687) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 9372080980121890029592) (lf 130303739125901) (lf 130303739125901)) (node (lf 8634004080183119200394) (lf 945844441829752844) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127393965) (lf 97866064740366) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7674638256168252850316) (lf 878296495538143256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 64324987412501) (lf 9371720695450234617886) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728595) (lf 141298654036010) (lf 1728595) (lf 1728595)) (node (lf 1144050661371822262) (lf 129752439291926) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1253401) (lf 6346364587667236257808) (lf 1253401) (lf 1253401)) (node (lf 16845873339) (lf 9372026949020989390894) (lf 16845873339) (lf 16845873339)) (node (lf 8120901719) (lf 1062964971585765458) (lf 8120901719) (lf 8120901719)) (node (lf 1056893) (lf 137452107808836) (lf 1056893) (lf 1056893)))) (node (node (node (lf 122887) (lf 3391797) (lf 122887) (lf 122887)) (node (lf 12081004712) (lf 7379409281792660979736) (lf 12081004712) (lf 12081004712)) (node (lf 1613893) (lf 9298140914424935563348) (lf 1613893) (lf 1613893)) (node (lf 761945) (lf 801732002532704268) (lf 761945) (lf 761945))) (node (node (lf 918828892453732493) (lf 3457393) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879702695) (lf 7379472334386467536924) (lf 11879702695) (lf 11879702695)) (node (lf 121509793849541) (lf 882783596853862414) (lf 121509793849541) (lf 121509793849541)) (node (lf 139654084542638) (lf 945847191145693204) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 46731190542357) (lf 1135014318951071772) (lf 46731190542357) (lf 46731190542357)) (node (lf 1396149973103861782) (lf 7527109338470707314718) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 1744981) (lf 909820594022334506) (lf 1744981) (lf 1744981)) (node (lf 69827377979451) (lf 909834888009039940) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10671595667) (lf 7600761199080276983824) (lf 10671595667) (lf 10671595667)) (node (lf 8389107757) (lf 9371864822732938641460) (lf 8389107757) (lf 8389107757)) (node (lf 16711884953) (lf 5460866824533992112136) (lf 16711884953) (lf 16711884953)) (node (lf 3416479) (lf 137455329034356) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110512261177481) (lf 3293509) (lf 110512261177481) (lf 110512261177481)) (node (lf 11342766217) (lf 7379508360984463310872) (lf 11342766217) (lf 11342766217)) (node (lf 712783) (lf 111061479989322) (lf 712783) (lf 712783)) (node (lf 1777873) (lf 9224254819355742208012) (lf 1777873) (lf 1777873))) (node (node (lf 96216999387275) (lf 3187075) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583703087) (lf 7896026204447548293148) (lf 7583703087) (lf 7583703087)) (node (lf 1695823) (lf 765700457271476244) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 1107983374800535572) (lf 16846315731) (lf 16846315731))) (node (node (lf 117108525703317) (lf 900827139937992756) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925142) (lf 9371900839435329765406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771141) (lf 1062947379399721010) (lf 134704738771141) (lf 134704738771141)) (node (lf 2072701) (lf 8707664936990316838954) (lf 2072701) (lf 2072701))) (node (node (lf 837756402579685514) (lf 9297870661063897497616) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 4228341791) (lf 9298077847537477845046) (lf 4228341791) (lf 4228341791)) (node (lf 16846119123) (lf 747680010642571272) (lf 16846119123) (lf 16846119123)) (lf 3408145))) (node (node (node (lf 13624254603) (lf 3539277) (lf 13624254603) (lf 13624254603)) (node (lf 1053937981860438154) (lf 7822338305145354944536) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 972891882211803272) (lf 725157614727577612) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1925291) (lf 747680011045224462) (lf 1925291) (lf 1925291))) (node (node (lf 44531361898509) (lf 3441023) (lf 44531361898509) (lf 44531361898509)) (node (lf 16174686353) (lf 7896134290838605381660) (lf 16174686353) (lf 16174686353)) (node (lf 5436448841) (lf 91269531705366) (lf 5436448841) (lf 5436448841)) (node (lf 136905641074869) (lf 11141300246) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10256632915856673923078) (lf 981896882039767116) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16711622839) (lf 7527109346167288709164) (lf 16711622839) (lf 16711622839)) (node (lf 12617996333166656897046) (lf 1098986072023400516) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 9445872513899808129212) (lf 107764085456946) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12684861581) (lf 7896044212248988041232) (lf 12684861581) (lf 12684861581)) (node (lf 17114325151) (lf 8043708259921224646714) (lf 17114325151) (lf 17114325151)) (node (lf 14832853149) (lf 97865662087176) (lf 14832853149) (lf 14832853149)) (lf 3375389)))) (node (node (node (node (lf 1597587) (lf 3375405) (lf 1597587) (lf 1597587)) (node (lf 122608365592719) (lf 7526974227183351070744) (lf 122608365592719) (lf 122608365592719)) (node (lf 1548449) (lf 9298140910026889052236) (lf 1548449) (lf 1548449)) (node (lf 17114587355) (lf 7453124193896525578252) (lf 17114587355) (lf 17114587355))) (node (node (lf 112709673787531) (lf 3473761) (lf 112709673787531) (lf 112709673787531)) (node (lf 12684992653) (lf 6715326497336932417564) (lf 12684992653) (lf 12684992653)) (node (lf 59928551710789) (lf 1062938032141598732) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135037413930401964) (lf 9224281842053018107918) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1220755) (lf 918841536568459288) (lf 1220755) (lf 1220755)) (node (lf 12685058227) (lf 7895990176750040891422) (lf 12685058227) (lf 12685058227)) (node (lf 185823505580115) (lf 111061815795786) (lf 185823505580115) (lf 185823505580115)) (node (lf 1693423836756607064) (lf 9224434968838395494422) (lf 1693423836756607064) (lf 1693423836756607064))) (node (node (lf 84628054252200188107210772) (lf 7526956208386795044880) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16845889723) (lf 7896026217641687826484) (lf 16845889723) (lf 16845889723)) (node (lf 8120901705) (lf 1126015363751493665) (lf 8120901705) (lf 8120901705)) (node (lf 2105597) (lf 16510435402) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13745036271621) (lf 3391803) (lf 13745036271621) (lf 13745036271621)) (node (lf 1474732) (lf 7895918115857467949080) (lf 1474732) (lf 1474732)) (node (lf 1459212463588810756) (lf 9372081013107238862932) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 729121) (lf 1062940780920668172) (lf 729121) (lf 729121))) (node (node (lf 43431850270731) (lf 3178869) (lf 43431850270731) (lf 43431850270731)) (node (lf 11745452199) (lf 7527055294175667142684) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323589) (lf 945844441963970574) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657395039200477232) (lf 135251071500308) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 29139004465157) (lf 878304192522305566) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669479) (lf 7600959365160463040542) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327672045637) (lf 17248370730) (lf 64327672045637) (lf 64327672045637)) (node (lf 140204713140467) (lf 135253084913732) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 12550643859) (lf 9371648630159615164432) (lf 12550643859) (lf 12550643859)) (node (lf 12685107357) (lf 9371900851529957670964) (lf 12685107357) (lf 12685107357)) (node (lf 67626206978131) (lf 7748263089678137262088) (lf 67626206978131) (lf 67626206978131)) (lf 3547567))) (node (node (node (lf 109962438246537) (lf 3424585) (lf 109962438246537) (lf 109962438246537)) (node (lf 828759099802173576) (lf 8043591147639215128600) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1646665) (lf 725157614459142152) (lf 1646665) (lf 1646665)) (node (lf 1712289) (lf 115458116829196) (lf 1712289) (lf 1712289))) (node (node (lf 113811198713999) (lf 3309947) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288670225) (lf 7822257242551085383708) (lf 3288670225) (lf 3288670225)) (node (lf 12322848423588720623630) (lf 909815645347594260) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 2007157) (lf 9002920916466635718676) (lf 2007157) (lf 2007157))) (node (node (lf 954848893111279762) (lf 963877534855512118) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1515577) (lf 9298122870339612098590) (lf 1515577) (lf 1515577)) (node (lf 134705007206549) (lf 1125997774183022642) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727732019261) (lf 111062083518506) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 981886983818330250) (lf 7527046280379342618640) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 8523341879) (lf 9371909859828724056118) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 82472499068936) (lf 6241869901) (lf 6241869901)) (lf 3522833))) (node (node (node (lf 1400971) (lf 3227987) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 9371864807339775852568) (lf 26941055131661) (lf 26941055131661)) (node (lf 1486237360290627659) (lf 725162012774154252) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1941613) (lf 9224047654872394416142) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 878287698908119056) (lf 44531361882121) (lf 44531361882121)) (node (lf 168229171789875) (lf 9371900838335818137628) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436416017) (lf 882787998994300950) (lf 5436416017) (lf 5436416017)) (node (lf 1117027414004367540) (lf 6567806584643981230102) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 87421443301523) (lf 963886881576763476) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416524441) (lf 7527172396562072010796) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631447) (lf 1126007669787672644) (lf 122609976631447) (lf 122609976631447)) (node (lf 14093889002893577273406) (lf 129754318340146) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1302559) (lf 9298059812248247402512) (lf 1302559) (lf 1302559)) (node (lf 516145) (lf 9372026955618059157562) (lf 516145) (lf 516145)) (node (lf 16980353229) (lf 9224254817156718952456) (lf 16980353229) (lf 16980353229)) (lf 3490077)))) (node (node (node (node (lf 4630585349) (lf 3359023) (lf 4630585349) (lf 4630585349)) (node (lf 270365) (lf 8043483061248158040088) (lf 270365) (lf 270365)) (node (lf 2105529) (lf 9372081008709192351820) (lf 2105529) (lf 2105529)) (node (lf 14967038111) (lf 6567707499954620760076) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293082253) (lf 3178861) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 7822131141761518780444) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162573) (lf 135250735890444) (lf 59928820162573) (lf 59928820162573)) (node (lf 16174932143) (lf 137448483930126) (lf 16174932143) (lf 16174932143))) (node (node (lf 12013723795) (lf 878288799225069596) (lf 12013723795) (lf 12013723795)) (node (lf 16443187381) (lf 7822230222052832739358) (lf 16443187381) (lf 16443187381)) (node (lf 118211795902611) (lf 129753513468012) (lf 118211795902611) (lf 118211795902611)) (node (lf 13872528070710125068344) (lf 945849391376908330) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 101715094462613) (lf 8043465042451602014224) (lf 101715094462613) (lf 101715094462613)) (node (lf 16845856939) (lf 7896107282434980642868) (lf 16845856939) (lf 16845856939)) (node (lf 14564384969) (lf 17248977012) (lf 14564384969) (lf 14564384969)) (node (lf 3187075) (lf 129756465823826) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133852274697) (lf 3440961) (lf 40133852274697) (lf 40133852274697)) (node (lf 12215189671) (lf 9297870665461944008728) (lf 12215189671) (lf 12215189671)) (node (lf 112163609419970) (lf 9372081014206750490710) (lf 112163609419970) (lf 112163609419970)) (node (lf 1827033) (lf 7453250294686092181516) (lf 1827033) (lf 1827033))) (node (node (lf 43433863553039) (lf 3252619) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015105872015) (lf 7527082315773431414812) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886822541) (lf 1157554856136638478) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153054011597390000) (lf 93468420816916) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10182981046451145187332) (lf 963877533244899358) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 100617327796375) (lf 9371864810638310735902) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632852) (lf 135251340042282) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139105067032763) (lf 1098993768940339282) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14698373277) (lf 6862900443329807499280) (lf 14698373277) (lf 14698373277)) (node (lf 16980091061) (lf 9371927873127721943092) (lf 16980091061) (lf 16980091061)) (node (lf 12765696389844770185298) (lf 5534662808028219293704) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3178765))) (node (node (node (lf 2885787659) (lf 3162443) (lf 2885787659) (lf 2885787659)) (node (lf 1342097980676988938) (lf 9297978751853001097240) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 5436416009) (lf 882794046778015752) (lf 5436416009) (lf 5436416009)) (node (lf 1990851) (lf 137448349712396) (lf 1990851) (lf 1990851))) (node (node (lf 783713206245908618) (lf 3416479) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11879702697) (lf 7896107269240841109532) (lf 11879702697) (lf 11879702697)) (node (lf 122609439694991) (lf 17248190484) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727329169461) (lf 134150351650836) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 918844288233209928) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 9372062969021915398174) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834406036) (lf 945863684692525124) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 114852675792889672121417788) (lf 9002956957358282653738) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10478020867438799912972) (lf 7379481334988652527632) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12819325103) (lf 9372080996614564446262) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 765703205245239304) (lf 8389369941) (lf 8389369941)) (lf 3326229))) (node (node (node (lf 15944059559947) (lf 3391829) (lf 15944059559947) (lf 15944059559947)) (node (lf 11068532865974057410572) (lf 9298113859841822457880) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1486237360290619402) (lf 765700456734605324) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 68726792233005) (lf 6567806580245934718990) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82209907429036952849055752) (lf 878304191582781456) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 133603213615283) (lf 9372026939125384740892) (lf 133603213615283) (lf 133603213615283)) (node (lf 16174948559) (lf 10805755926) (lf 16174948559) (lf 16174948559)) (node (lf 136905775538359) (lf 1107978976888176662) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 118209782161559) (lf 1144030866671910996) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638576115755) (lf 8043744281021662281772) (lf 34638576115755) (lf 34638576115755)) (node (lf 999917878962176150) (lf 17248632906) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 17114816703) (lf 111063828348996) (lf 17114816703) (lf 17114816703))) (node (node (lf 10551816850933027094542) (lf 7896134284241535614992) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 499745) (lf 9298077857433082495048) (lf 499745) (lf 499745)) (node (lf 6376087639) (lf 9002956938666584981512) (lf 6376087639) (lf 6376087639)) (lf 3473695)))) (node (node (node (node (lf 1006706695) (lf 3227955) (lf 1006706695) (lf 1006706695)) (node (lf 1319069) (lf 6420178589958019465240) (lf 1319069) (lf 1319069)) (node (lf 9445588753034933305504) (lf 9372081009808703979598) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778333) (lf 747680010911006732) (lf 778333) (lf 778333))) (node (node (lf 774704907479523466) (lf 3285391) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 97318524510375) (lf 9150296715071022415900) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947084) (lf 725162012908371982) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114456239) (lf 765703206050545684) (lf 17114456239) (lf 17114456239))) (node (node (lf 14161436819) (lf 927848736091652124) (lf 14161436819) (lf 14161436819)) (node (lf 16443154581) (lf 8855256897381701435422) (lf 16443154581) (lf 16443154581)) (node (lf 8043744303020015894674) (lf 137450094542881) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153058410315055288) (lf 1125993376472055850) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6789122479188201341064) (lf 6420169578360718196752) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8389107771) (lf 7822338320538517733428) (lf 8389107771) (lf 8389107771)) (node (lf 16711885013) (lf 1157559260491448428) (lf 16711885013) (lf 16711885013)) (node (lf 3293443) (lf 9224471030620763357266) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79791760605864921497911300) (lf 3547567) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1333096279248805896) (lf 7527055291976643887128) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 647241) (lf 9372081028500401651824) (lf 647241) (lf 647241)) (node (lf 1810649) (lf 7453286323483111211020) (lf 1810649) (lf 1810649))) (node (node (lf 81605370651179753903570950) (lf 3449251) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 7010555477762724118670) (lf 9371756723147742019612) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707800064226900869260) (lf 725162013311025172) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662515) (lf 7453286327881157722132) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190675) (lf 954870334929666092) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505322663) (lf 8043735266125826129950) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510330785941) (lf 909824992068845618) (lf 121510330785941) (lf 121510330785941)) (node (lf 9372081034555501134010) (lf 2015398) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 14698143883) (lf 7822131135164449013776) (lf 14698143883) (lf 14698143883)) (node (lf 9298010295745849426076) (lf 9371783759039157452854) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 122610245066955) (lf 6567707497755597504520) (lf 122610245066955) (lf 122610245066955)) (lf 3162383))) (node (node (node (lf 5033517067) (lf 3293515) (lf 5033517067) (lf 5033517067)) (node (lf 102815948431499) (lf 7822320290746845429784) (lf 102815948431499) (lf 102815948431499)) (node (lf 972891882211803272) (lf 10805641224) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15906726091) (lf 7231790287708884205582) (lf 15906726091) (lf 15906726091))) (node (node (lf 927837191354310794) (lf 3539325) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11879686289) (lf 7896125283639350624284) (lf 11879686289) (lf 11879686289)) (node (lf 5436465229) (lf 1157559254585868308) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028083) (lf 801732003203792918) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 30238247673863) (lf 1135017070347386952) (lf 30238247673863) (lf 30238247673863)) (node (lf 8120639513) (lf 9372080988917983051816) (lf 8120639513) (lf 8120639513)) (node (lf 1761367) (lf 1062957271447273505) (lf 1761367) (lf 1761367)) (node (lf 139105067180253) (lf 137450362978346) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127663781805736230924) (lf 9371756716550672252944) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819292319) (lf 9298059835337991585850) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 7231889363602151653384) (lf 8389369885) (lf 8389369885)) (lf 3424537))) (node (node (node (lf 42333143965709) (lf 3391835) (lf 42333143965709) (lf 42333143965709)) (node (lf 11611234445) (lf 9371909843336049639448) (lf 11611234445) (lf 11611234445)) (node (lf 129207314800843) (lf 1157532865769537548) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091627) (lf 1107978976351305742) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 97316511015049) (lf 1135014318145765392) (lf 97316511015049) (lf 97316511015049)) (node (lf 1089971177462849682) (lf 7600833264370896437278) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14027432081) (lf 1157559254720086038) (lf 14027432081) (lf 14027432081)) (node (lf 140204310421687) (lf 107762206408726) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963857191877664914) (lf 1144046259834699888) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12685107379) (lf 8043591159733843034158) (lf 12685107379) (lf 12685107379)) (node (lf 1108007568553951382) (lf 1126010968322555978) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310257855) (lf 1108000970208067652) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 86441664369572614550765582) (lf 9372026932528314974224) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 96718788214909369626001440) (lf 9371927884122838220872) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054863) (lf 137448081276936) (lf 6376054863) (lf 6376054863)) (lf 3457321))))) (node (node (node (node (node (lf 141837671120900) (lf 3260715) (lf 141837671120900) (lf 141837671120900)) (node (lf 14966579343) (lf 6715317487938654404632) (lf 14966579343) (lf 14966579343)) (node (lf 2105535) (lf 9298113888429124780108) (lf 2105535) (lf 2105535)) (node (lf 105785658223678075989245982) (lf 747675612864430092) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 81000834017446539126980612) (lf 3375457) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686285) (lf 6198817663272125448220) (lf 11879686285) (lf 11879686285)) (node (lf 8634058123378647646346) (lf 1157540562351046668) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1135039063399416012) (lf 7453367389375915655182) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 7674638256168252850312) (lf 878297595049787416) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11363716799950966136882) (lf 7379481342685233922078) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 50033618231379) (lf 97867676262450) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117028513516011702) (lf 134150485868566) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 13745439023113) (lf 6420151563962208682000) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325107) (lf 7379517383576880857140) (lf 12819325107) (lf 12819325107)) (node (lf 5973401625) (lf 1098993765584617505) (lf 5973401625) (lf 5973401625)) (node (lf 1056889) (lf 115462277578826) (lf 1056889) (lf 1056889)))) (node (node (node (lf 188423) (lf 3424565) (lf 188423) (lf 188423)) (node (lf 12081004712) (lf 7526983234382605828120) (lf 12081004712) (lf 12081004712)) (node (lf 46734412161093) (lf 9371927890719907987540) (lf 46734412161093) (lf 46734412161093)) (node (lf 761937) (lf 882796795825520652) (lf 761937) (lf 761937))) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 11879702671) (lf 7600833263271384809500) (lf 11879702671) (lf 11879702671)) (node (lf 130305886871749) (lf 882794047180668942) (lf 130305886871749) (lf 130305886871749)) (node (lf 139653681889454) (lf 11141283860) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 29138736029701) (lf 1144021518205829148) (lf 29138736029701) (lf 29138736029701)) (node (lf 101717107957927) (lf 7822257243650597011486) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135158341) (lf 945849391041364010) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727731871803) (lf 945863685028069444) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10671595659) (lf 7822122127965194256400) (lf 10671595659) (lf 10671595659)) (node (lf 8389107741) (lf 7822347327737772490804) (lf 8389107741) (lf 8389107741)) (node (lf 9150562459341049888920) (lf 747674513084350472) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3449251) (lf 16779231354) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110512261243017) (lf 3342661) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824393) (lf 7527082313574408159256) (lf 97318121824393) (lf 97318121824393)) (node (lf 647175) (lf 141303082745889) (lf 647175) (lf 647175)) (node (lf 2105561) (lf 111060070252556) (lf 2105561) (lf 2105561))) (node (node (lf 113809185431691) (lf 3219847) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288703017) (lf 9371765730346996776988) (lf 3288703017) (lf 3288703017)) (node (lf 5436465227) (lf 801729254290505748) (lf 5436465227) (lf 5436465227)) (node (lf 16846315699) (lf 7453367392674450538516) (lf 16846315699) (lf 16846315699))) (node (node (lf 117110136316053) (lf 918841538447507508) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076626847213796245654) (lf 8043744273325080887326) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307415701) (lf 1098976176418750514) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727732084845) (lf 1107983376276930602) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 981871590655541386) (lf 9371657637358869921808) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 8523341883) (lf 9371864823832450269238) (lf 8523341883) (lf 8523341883)) (node (lf 16846119115) (lf 6567716504954852261896) (lf 16846119115) (lf 16846119115)) (lf 3440913))) (node (node (node (lf 1171595) (lf 3539279) (lf 1171595) (lf 1171595)) (node (lf 1053944578930204810) (lf 7896125281440327368728) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1663051) (lf 639588121557712908) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 6567716508253387145230) (lf 16846250187) (lf 16846250187))) (node (node (lf 26939175854089) (lf 3506559) (lf 26939175854089) (lf 26939175854089)) (node (lf 1466419) (lf 7896161312436369653788) (lf 1466419) (lf 1466419)) (node (lf 7583965261) (lf 141298385469462) (lf 7583965261) (lf 7583965261)) (node (lf 139104664330421) (lf 1062940781591756822) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256777031044749778950) (lf 1135019269370642508) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12416622761) (lf 8043618180232095678508) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415315) (lf 1157559257807093828) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445872510601273245884) (lf 111062620389426) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14832345229) (lf 7527172381168909221904) (lf 14832345229) (lf 14832345229)) (node (lf 9371806279240076607646) (lf 9298086856935755857978) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832804045) (lf 7453367386077380771848) (lf 14832804045) (lf 14832804045)) (lf 3391773)))) (node (node (node (node (lf 13020315786) (lf 3391789) (lf 13020315786) (lf 13020315786)) (node (lf 8191210140627843072142) (lf 7600761203478323494936) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105533) (lf 9371927886321861476428) (lf 2105533) (lf 2105533)) (node (lf 14967070879) (lf 78074720927756) (lf 14967070879) (lf 14967070879))) (node (node (lf 95118293049483) (lf 3490145) (lf 95118293049483) (lf 95118293049483)) (node (lf 15906349229) (lf 7379409283991684235292) (lf 15906349229) (lf 15906349229)) (node (lf 42336231399437) (lf 1157554856002420748) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135039063399170220) (lf 115458251046926) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 12013707411) (lf 954870333587488792) (lf 12013707411) (lf 12013707411)) (node (lf 12148170901) (lf 8043564129339985739806) (lf 12148170901) (lf 12148170901)) (node (lf 185823505596499) (lf 115459862306898) (lf 185823505596499) (lf 185823505596499)) (node (lf 1693423836756607032) (lf 1126035156840169494) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 84628054252200188107210760) (lf 7600743184681767469072) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12550824107) (lf 9371765743541136310324) (lf 12550824107) (lf 12550824107)) (node (lf 5973286937) (lf 1126015366369067090) (lf 5973286937) (lf 5973286937)) (node (lf 2105593) (lf 137452510462026) (lf 2105593) (lf 2105593)))) (node (node (node (lf 40133315338245) (lf 3350935) (lf 40133315338245) (lf 40133315338245)) (node (lf 100617059377319) (lf 8043492068447412797464) (lf 100617059377319) (lf 100617059377319)) (node (lf 1459212463857246212) (lf 9298140915524447191126) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 663585) (lf 1098969577939697676) (lf 663585) (lf 663585))) (node (node (lf 25839664226311) (lf 3277173) (lf 25839664226311) (lf 25839664226311)) (node (lf 105015105904783) (lf 7600842270470639566876) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724033677) (lf 10805690382) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577380161132188794928) (lf 1125991176240840724) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 46732801187861) (lf 900827138461597726) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841255) (lf 7896107270340352737310) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327672045589) (lf 1062942981353209898) (lf 64327672045589) (lf 64327672045589)) (node (lf 140204713140443) (lf 1126007670123216964) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 14698127507) (lf 6346391609265000529936) (lf 14698127507) (lf 14698127507)) (node (lf 16980091067) (lf 8043744285419708792884) (lf 16980091067) (lf 16980091067)) (node (lf 52232909905995) (lf 76974940848136) (lf 52232909905995) (lf 52232909905995)) (lf 3383707))) (node (node (node (lf 109962438312073) (lf 3457353) (lf 109962438312073) (lf 109962438312073)) (node (lf 1400875) (lf 9371756720948718764056) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 725160912994074632) (lf 5436416069) (lf 5436416069)) (node (lf 9445732885817342951584) (lf 9002956940865608237068) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 96217938911371) (lf 3342715) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583703081) (lf 9371783744745506291740) (lf 7583703081) (lf 7583703081)) (node (lf 14027448523) (lf 945837291111456788) (lf 14027448523) (lf 14027448523)) (node (lf 68727597867093) (lf 9224281845351552991252) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954862087250813074) (lf 1144021519950659638) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825655861) (lf 9371909846634584522782) (lf 3825655861) (lf 3825655861)) (node (lf 134704470204565) (lf 909834881834975265) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329366109) (lf 9002920928561263624234) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 981886983952547978) (lf 7600833256674315042832) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 4228243487) (lf 9371927874227233570870) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 8707538817509052563464) (lf 8389369947) (lf 8389369947)) (lf 3178773))) (node (node (node (lf 1663115) (lf 3277139) (lf 1663115) (lf 1663115)) (node (lf 33538124898317) (lf 7896134288639582126104) (lf 33538124898317) (lf 33538124898317)) (node (lf 12175256455500821782538) (lf 1157507577001721868) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 68727060930637) (lf 765703205647892494) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82208726765350394861289480) (lf 878288798419763216) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 168229171806259) (lf 8043744272225569259548) (lf 168229171806259) (lf 168229171806259)) (node (lf 7583965201) (lf 909809593067249686) (lf 7583965201) (lf 7583965201)) (node (lf 1135041812513849524) (lf 7453250300183650320406) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 100615582834835) (lf 981901280086278228) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622825) (lf 7600977387255553949740) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164759) (lf 945866977925742625) (lf 135804116164759) (lf 135804116164759)) (node (lf 1720445434923302974) (lf 134152364916786) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 34636696838159) (lf 7600977371862391160848) (lf 34636696838159) (lf 34636696838159)) (node (lf 516129) (lf 9372080998813587701818) (lf 516129) (lf 516129)) (node (lf 14832738461) (lf 111059801817096) (lf 14832738461) (lf 14832738461)) (lf 3522845)))) (node (node (node (node (lf 1409392645) (lf 3408175) (lf 1409392645) (lf 1409392645)) (node (lf 270361) (lf 9297861658262689251352) (lf 270361) (lf 270361)) (node (lf 1450145) (lf 9298140911126400680014) (lf 1450145) (lf 1450145)) (node (lf 17114587343) (lf 7748299120674179547148) (lf 17114587343) (lf 17114587343))) (node (node (lf 112710479126669) (lf 3244397) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 7895918118056491204636) (lf 1433647) (lf 1433647)) (node (lf 51132458639373) (lf 1125988426924900364) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114685647) (lf 7231799298206673846292) (lf 17114685647) (lf 17114685647))) (node (node (lf 14161207443) (lf 878300893853155356) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 7896017198347805163550) (lf 134702591025301) (lf 134702591025301)) (node (lf 133605361361107) (lf 134151559979124) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905775554777) (lf 11409866794) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 119307280507029) (lf 9371630615761105649680) (lf 119307280507029) (lf 119307280507029)) (node (lf 9224227824150620029098) (lf 8043681235024925491252) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711885015) (lf 2015393) (lf 16711885015) (lf 16711885015)) (node (lf 3195139) (lf 134154512400466) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40134926082057) (lf 3473729) (lf 40134926082057) (lf 40134926082057)) (node (lf 12215238823) (lf 9371657641756916432920) (lf 12215238823) (lf 12215238823)) (node (lf 116561655931074) (lf 9372026973210245202010) (lf 116561655931074) (lf 116561655931074)) (node (lf 1827025) (lf 7748398199865981878284) (lf 1827025) (lf 1827025))) (node (node (lf 43432789794827) (lf 3375481) (lf 43432789794827) (lf 43432789794827)) (node (lf 12819226791) (lf 7822230220953321111580) (lf 12819226791) (lf 12819226791)) (node (lf 130306960629901) (lf 1098966829294845966) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577896691) (lf 1107978976753958932) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981059645284720644) (lf 981891931754414110) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 135801968418983) (lf 7896134291938117009438) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400518164) (lf 1125993376136511530) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204578857147) (lf 135254024437842) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 12550660243) (lf 7379409277394614468624) (lf 12550660243) (lf 12550660243)) (node (lf 12684992669) (lf 9372026952319524274228) (lf 12684992669) (lf 12684992669)) (node (lf 12765696389844770185290) (lf 7231763262812585050120) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3244301))) (node (node (node (lf 5033271307) (lf 3195211) (lf 5033271307) (lf 5033271307)) (node (lf 1342104577746755594) (lf 9371765728147973521432) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 5973286921) (lf 909815644542287880) (lf 5973286921) (lf 5973286921)) (node (lf 16242262210) (lf 747678911533580302) (lf 16242262210) (lf 16242262210))) (node (node (lf 927828394321764490) (lf 3441021) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11879702673) (lf 9371846795140289593372) (lf 11879702673) (lf 11879702673)) (node (lf 13893197967) (lf 1157554856539291668) (lf 13893197967) (lf 13893197967)) (node (lf 1675407239156768852) (lf 16509992980) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 17044108140551) (lf 927851487487967304) (lf 17044108140551) (lf 17044108140551)) (node (lf 8120639541) (lf 9372080983420424912926) (lf 8120639541) (lf 8120639541)) (node (lf 9002984002601856041108) (lf 945863682545041476) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 114852675792886373586534460) (lf 129753781469226) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10478164982626875768844) (lf 7527055287578597376016) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12819325087) (lf 7527172404258653405242) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 882796795557085192) (lf 6241820701) (lf 6241820701)) (lf 3211543))) (node (node (node (lf 15944059559941) (lf 3424597) (lf 15944059559941) (lf 15944059559941)) (node (lf 11879686315) (lf 9371900836136794882072) (lf 11879686315) (lf 11879686315)) (node (lf 120410416455883) (lf 801729253753634828) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639378441600868428) (lf 7231889366900686536718) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 79724190736521) (lf 900827137522073616) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816619585683) (lf 9372080982320913285148) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027448465) (lf 17248206870) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672215) (lf 7453286328980669349910) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 100615985488019) (lf 1135024766928781398) (lf 100615985488019) (lf 100615985488019)) (node (lf 67624193450035) (lf 9298140892434703007788) (lf 67624193450035) (lf 67624193450035)) (node (lf 9076798002144061571222) (lf 1062960573539254346) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204578693311) (lf 9224281871739832057924) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 10551960966121102950414) (lf 8043708236831480463376) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 466993) (lf 9371864833728054919240) (lf 466993) (lf 466993)) (node (lf 6376087631) (lf 129751499767816) (lf 6376087631) (lf 6376087631)) (lf 3490079)))) (node (node (node (node (lf 1543577607) (lf 3277107) (lf 1543577607) (lf 1543577607)) (node (lf 1319065) (lf 6641539518842936737816) (lf 1319065) (lf 1319065)) (node (lf 1614019) (lf 8043744303011894837332) (lf 1614019) (lf 1614019)) (node (lf 778329) (lf 6567716507153875517452) (lf 778329) (lf 778329))) (node (node (lf 918820095555379338) (lf 3375473) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 97318524510351) (lf 9297870667660967264284) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114897932) (lf 91270270795790) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139654084772046) (lf 801732003069575188) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 1220629) (lf 954870333855924252) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 9150404802561591132190) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8929188018558074372242) (lf 137450094862458) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153058410180837560) (lf 11946737714) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 7969822190145161576596) (lf 6715317483540607893520) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094074909) (lf 7896125296833490157620) (lf 4094074909) (lf 4094074909)) (node (lf 14564368537) (lf 135255769227372) (lf 14564368537) (lf 14564368537)) (node (lf 3318163) (lf 16510713964) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605869319544422404) (lf 3178821) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1333096279248805896) (lf 7895990173451506008088) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 5302198279) (lf 9372081032898448162936) (lf 5302198279) (lf 5302198279)) (node (lf 1810641) (lf 97865930522636) (lf 1810641) (lf 1810641))) (node (node (lf 81605370723237347941498886) (lf 3473785) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3288719405) (lf 6863008536317934354460) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132620) (lf 1157507577538592788) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846348531) (lf 97866467393556) (lf 16846348531) (lf 16846348531))) (node (node (lf 117108257235091) (lf 918841538044854318) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505322647) (lf 8855392005370522796062) (lf 135802505322647) (lf 135802505322647)) (node (lf 134704470319301) (lf 945853789087875122) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372081034554964132026) (lf 16778575994) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14698373279) (lf 7895918111459421437968) (lf 14698373279) (lf 14698373279)) (node (lf 1564735) (lf 7600959378354602573878) (lf 1564735) (lf 1564735)) (node (lf 14967070923) (lf 7748299118475156291592) (lf 14967070923) (lf 14967070923)) (lf 3211535))) (node (node (node (lf 9597722763) (lf 3342667) (lf 9597722763) (lf 9597722763)) (node (lf 129205167038635) (lf 7896107267041817853976) (lf 129205167038635) (lf 129205167038635)) (node (lf 114362699776136) (lf 17248092168) (lf 114362699776136) (lf 114362699776136)) (node (lf 15906726059) (lf 7453151216593801478158) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (node (lf 16174686381) (lf 8043699236229295472668) (lf 16174686381) (lf 16174686381)) (node (lf 5436465225) (lf 141303754162196) (lf 5436465225) (lf 5436465225)) (node (lf 136905641320661) (lf 882796796496609302) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 47832447000599) (lf 1144024269602144328) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 7527055302971760164908) (lf 12416639157) (lf 12416639157)) (node (lf 48934106587159) (lf 1062957275004371012) (lf 48934106587159) (lf 48934106587159)) (node (lf 139105067180221) (lf 1108019660161187882) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537312397) (lf 7896026197850478526480) (lf 10537312397) (lf 10537312397)) (node (lf 17114325175) (lf 9371846811632964010042) (lf 17114325175) (lf 17114325175)) (node (lf 14832853205) (lf 93467615510536) (lf 14832853205) (lf 14832853205)) (lf 3473689))) (node (node (node (lf 42334217707533) (lf 3490139) (lf 42334217707533) (lf 42334217707533)) (node (lf 15906218155) (lf 9298140881439586730008) (lf 15906218155) (lf 15906218155)) (node (lf 120410416439435) (lf 909815644810723340) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104396091597) (lf 7231925395697705566222) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 114908697059465) (lf 1144021517400522768) (lf 114908697059465) (lf 114908697059465)) (node (lf 1089973376486105234) (lf 7822194193255813709854) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 16174948553) (lf 141303754178582) (lf 16174948553) (lf 16174948553)) (node (lf 135805995245751) (lf 111060741341206) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 963870386017198226) (lf 1144052856904466556) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 138001394393267) (lf 7600959373956556062766) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777753) (lf 14094180434) (lf 1777753) (lf 1777753)) (node (lf 9445881521099733975230) (lf 129755526299716) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10671546511) (lf 9372080975723843518480) (lf 10671546511) (lf 10671546511)) (node (lf 1564861) (lf 9298239987019668127816) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 1108015259832909832) (lf 8523604055) (lf 8523604055)) (lf 3506473))))) (node (node (node (node (node (lf 1204363) (lf 3309867) (lf 1204363) (lf 1204363)) (node (lf 14966841503) (lf 6862891440528599253016) (lf 14966841503) (lf 14966841503)) (node (lf 1548473) (lf 9371900864724097204300) (lf 1548473) (lf 1548473)) (node (lf 14967070935) (lf 6272532573176966791180) (lf 14967070935) (lf 14967070935))) (node (node (lf 81000834017453136196747268) (lf 3408225) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 15906250925) (lf 6346391615862070296604) (lf 15906250925) (lf 15906250925)) (node (lf 8634058124478159274122) (lf 10805673996) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399415980) (lf 107761669537806) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 7674638256168252833928) (lf 878304192119652376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11363716799950966136852) (lf 7527055295275178770462) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1522266157846528083) (lf 107763280150561) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1144050661371592886) (lf 16510009366) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 31337759301653) (lf 6715299469142098378768) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001528610995) (lf 7527091336166825705524) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901717) (lf 1098993768604794962) (lf 8120901717) (lf 8120901717)) (node (lf 1056881) (lf 129755928952906) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1122313) (lf 3424567) (lf 1122313) (lf 1122313)) (node (lf 1409192) (lf 7600770210677578252312) (lf 1409192) (lf 1409192)) (node (lf 46734143692805) (lf 9372026969911710318676) (lf 46734143692805) (lf 46734143692805)) (node (lf 761889) (lf 909818393589792780) (lf 761889) (lf 761889))) (node (node (lf 17043571204107) (lf 3506545) (lf 17043571204107) (lf 17043571204107)) (node (lf 105015105904807) (lf 9371720694350722990108) (lf 105015105904807) (lf 105015105904807)) (node (lf 112713566560397) (lf 1157532865903755278) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 1062940781457539092) (lf 1974385) (lf 1974385))) (node (node (lf 46730922074117) (lf 878296495940796446) (lf 46730922074117) (lf 46730922074117)) (node (lf 101717107957911) (lf 7896044219945569435678) (lf 101717107957911) (lf 101717107957911)) (node (lf 46734814781461) (lf 11408850977) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827243499579) (lf 13154697284) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 12550660253) (lf 7895909104260166680592) (lf 12550660253) (lf 12550660253)) (node (lf 12685107381) (lf 7896161325630509187124) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 6272523563778688778248) (lf 1794139) (lf 1794139)) (lf 3482023))) (node (node (node (lf 92369178460297) (lf 3211591) (lf 92369178460297) (lf 92369178460297)) (node (lf 11879653513) (lf 7822230218754297856024) (lf 11879653513) (lf 11879653513)) (node (lf 712711) (lf 725156514947497992) (lf 712711) (lf 712711)) (node (lf 1777825) (lf 1107996568403394572) (lf 1777825) (lf 1777825))) (node (node (lf 96217938927759) (lf 3244411) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288702993) (lf 7379535384781250838556) (lf 3288702993) (lf 3288702993)) (node (lf 6375989323) (lf 882786895388745748) (lf 6375989323) (lf 6375989323)) (node (lf 16309182643) (lf 107762072190996) (lf 16309182643) (lf 16309182643))) (node (node (lf 117110136348821) (lf 1144021519816441908) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 8855401012569777553438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206597) (lf 1157559256599134258) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727732084829) (lf 7453367404769078444074) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 981886983952629906) (lf 6420241635954756255760) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 4228309039) (lf 9371900852629469298742) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029675210) (lf 7231799291609604079624) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457297))) (node (node (node (lf 11476787339) (lf 3162451) (lf 11476787339) (lf 11476787339)) (node (lf 1053944579064422538) (lf 8043699234030272217112) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 50033081294923) (lf 725160913262510092) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250155) (lf 7453160223793056235534) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361898505) (lf 3539327) (lf 44531361898505) (lf 44531361898505)) (node (lf 32439284441139) (lf 8043735265026314502172) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448785) (lf 1157518572789252118) (lf 5436448785) (lf 5436448785)) (node (lf 1135043461982863572) (lf 135251071516694) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10256777044238889312262) (lf 1144026468625399884) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12416622745) (lf 8855274919476792344620) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748119) (lf 135253084872772) (lf 119311441748119) (lf 119311441748119)) (node (lf 1720445434923532350) (lf 1107996570953531442) (lf 1720445434923532350) (lf 1720445434923532350))) (node (node (lf 14832607389) (lf 7600959357463881646096) (lf 14832607389) (lf 14832607389)) (node (lf 516157) (lf 9371873833230728282170) (lf 516157) (lf 516157)) (node (lf 16980353237) (lf 107761266884616) (lf 16980353237) (lf 16980353237)) (lf 3440925)))) (node (node (node (node (lf 872488965) (lf 3457325) (lf 872488965) (lf 872488965)) (node (lf 1318945) (lf 7822122132363240767512) (lf 1318945) (lf 1318945)) (node (lf 1515697) (lf 9372026965513663807564) (lf 1515697) (lf 1515697)) (node (lf 14967038159) (lf 747678911399362572) (lf 14967038159) (lf 14967038159))) (node (node (lf 112710479093899) (lf 3514795) (lf 112710479093899) (lf 112710479093899)) (node (lf 15906218125) (lf 7526983236581629083676) (lf 15906218125) (lf 15906218125)) (node (lf 59928551710733) (lf 1098966829160628236) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114734799) (lf 134149948997646) (lf 17114734799) (lf 17114734799))) (node (node (lf 14161191059) (lf 963877532842246168) (lf 14161191059) (lf 14161191059)) (node (lf 16443154611) (lf 6715425577628246376478) (lf 16443154611) (lf 16443154611)) (node (lf 120410953392339) (lf 1360033) (lf 120410953392339) (lf 120410953392339)) (node (lf 13872528070710125068344) (lf 882798996593606698) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 84628054252200188107194376) (lf 7822104113566684741648) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001260109995) (lf 7822257255745224917044) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901657) (lf 17248911468) (lf 8120901657) (lf 8120901657)) (node (lf 2105585) (lf 9224434997425697816650) (lf 2105585) (lf 2105585)))) (node (node (node (lf 40133852209157) (lf 3375425) (lf 40133852209157) (lf 40133852209157)) (node (lf 100067236446375) (lf 8855148807692109463576) (lf 100067236446375) (lf 100067236446375)) (node (lf 117111747322053) (lf 9372026971011221946454) (lf 117111747322053) (lf 117111747322053)) (node (lf 106390194915959185433296928) (lf 135251071434764) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 25840603766799) (lf 3309941) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819226795) (lf 8043564128240474112028) (lf 12819226795) (lf 12819226795)) (node (lf 130306155323533) (lf 17248141326) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177937) (lf 7231889370199221420052) (lf 16175177937) (lf 16175177937))) (node (node (lf 46732801122309) (lf 918841536971112478) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015642841239) (lf 7600977379558972555294) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327135043605) (lf 1098971778372239402) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204713140411) (lf 13557350474) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 12550643851) (lf 6420178585559972954128) (lf 12550643851) (lf 12550643851)) (node (lf 12685058221) (lf 9298122882434240004148) (lf 12685058221) (lf 12685058221)) (node (lf 67626341195859) (lf 1107962483273990152) (lf 67626341195859) (lf 67626341195859)) (lf 3178761))) (node (node (node (lf 1138699) (lf 3490121) (lf 1138699) (lf 1138699)) (node (lf 32438747504683) (lf 7379517368183718068248) (lf 32438747504683) (lf 32438747504683)) (node (lf 5973286981) (lf 1157506477221642248) (lf 5973286981) (lf 5973286981)) (node (lf 1990891) (lf 134149814779916) (lf 1990891) (lf 1990891))) (node (node (lf 113811198697611) (lf 3375485) (lf 113811198697611) (lf 113811198697611)) (node (lf 7583703057) (lf 7527172387765978988572) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 945844442366623764) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867061) (lf 115458653700116) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 954862087519248530) (lf 918841538850160698) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3825655833) (lf 9150566932148176764958) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834406084) (lf 909834887673495620) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329366077) (lf 1107996570416660522) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1286173) (lf 7895981161854204739600) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 9372026953419035902006) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 1107967980832210952) (lf 6241869853) (lf 6241869853)) (lf 3277077))) (node (node (node (lf 13624500363) (lf 3293523) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964941) (lf 7896161310237346398232) (lf 59926403964941) (lf 59926403964941)) (node (lf 1486230763086635018) (lf 91270270779404) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 68727060930605) (lf 882796795959738382) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907429036952849072140) (lf 878296495001272336) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 102816619602099) (lf 9298122869240100470812) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448525) (lf 945838390623084566) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982617780) (lf 93468555034646) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 100615985504407) (lf 1117009268907638868) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622809) (lf 9371864818334892130348) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068439) (lf 945866983227408458) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114816759) (lf 16510238770) (lf 17114816759) (lf 17114816759))) (node (node (lf 52228882882575) (lf 7896125277042280857616) (lf 52228882882575) (lf 52228882882575)) (node (lf 499769) (lf 7600977402648716738632) (lf 499769) (lf 499769)) (node (lf 16980353181) (lf 9224281838754483224584) (lf 16980353181) (lf 16980353181)) (lf 3359007)))) (node (node (node (node (lf 4630618117) (lf 3162419) (lf 4630618117) (lf 4630618117)) (node (lf 270353) (lf 9371648634557661675544) (lf 270353) (lf 270353)) (node (lf 2105521) (lf 9371927887421373104206) (lf 2105521) (lf 2105521)) (node (lf 14966972575) (lf 81373255860236) (lf 14966972575) (lf 14966972575))) (node (node (lf 112711552868493) (lf 3309933) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637770743823) (lf 8043492070646436053020) (lf 34637770743823) (lf 34637770743823)) (node (lf 59928551661581) (lf 1157562552583929868) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114685615) (lf 7748308132271480815636) (lf 17114685615) (lf 17114685615))) (node (node (lf 1466515) (lf 878304192388087836) (lf 1466515) (lf 1466515)) (node (lf 12685058197) (lf 7379517371482252951582) (lf 12685058197) (lf 12685058197)) (node (lf 133604958691475) (lf 141303620092020) (lf 133604958691475) (lf 133604958691475)) (node (lf 136905775554745) (lf 1062942981688754218) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 119307280507017) (lf 5829873768000938803216) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548349) (lf 9298059832039456702516) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 2105590) (lf 14564384921) (lf 14564384921)) (node (lf 3227907) (lf 16510500946) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79790579942186610048679940) (lf 3506497) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 6641602569237720039448) (lf 1384489) (lf 1384489)) (node (lf 116561924366530) (lf 9372081016405773746266) (lf 116561924366530) (lf 116561924366530)) (node (lf 2105567) (lf 93467883945996) (lf 2105567) (lf 2105567))) (node (node (lf 43433863667727) (lf 3408249) (lf 43433863667727) (lf 43433863667727)) (node (lf 11745419407) (lf 7896017197248293535772) (lf 11745419407) (lf 11745419407)) (node (lf 8707854109071898132676) (lf 1157559254183215118) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846332147) (lf 9224137730163476873236) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981059645553156100) (lf 1144021518340046878) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 135801968418967) (lf 8043708244528061857822) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311307530389) (lf 882803388063301665) (lf 119311307530389) (lf 119311307530389)) (node (lf 138004481663163) (lf 15839051884) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 14698143891) (lf 7526983229984559317008) (lf 14698143891) (lf 14698143891)) (node (lf 16980091053) (lf 9372080995515052818484) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139091) (lf 78074452492296) (lf 138003542139091) (lf 138003542139091)) (lf 3293453))) (node (node (node (lf 2885804043) (lf 3244363) (lf 2885804043) (lf 2885804043)) (node (lf 1342104577880973322) (lf 7822257240352062128152) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 12101460473106039078920) (lf 945844441561317384) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1941739) (lf 6272559595874242691086) (lf 1941739) (lf 1941739))) (node (node (lf 927837190414786698) (lf 3473789) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16174686383) (lf 7600977378459460927516) (lf 16174686383) (lf 16174686383)) (node (lf 14966972559) (lf 1098959680723755028) (lf 14966972559) (lf 14966972559)) (node (lf 1675405039931916340) (lf 137448886583316) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 30238650343447) (lf 954873085252239432) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825541145) (lf 9371765736944066543656) (lf 3825541145) (lf 3825541145)) (node (lf 9003002017000365523092) (lf 13154656324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139105067245805) (lf 134151828045866) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10478164998020239958036) (lf 8043564121643404345360) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 17114325179) (lf 8043681238323460374586) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 945847190340386824) (lf 8389369933) (lf 8389369933)) (lf 3277079))) (node (node (node (lf 42332338626565) (lf 3424599) (lf 42332338626565) (lf 42332338626565)) (node (lf 97318390292621) (lf 8043744270026546003992) (lf 97318390292621) (lf 97318390292621)) (node (lf 113813212455051) (lf 882782497342234636) (lf 113813212455051) (lf 113813212455051)) (node (lf 1639371844329504812) (lf 7453250295785603809294) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 97316511015053) (lf 918841536031588368) (lf 97316511015053) (lf 97316511015053)) (node (lf 837769598330101906) (lf 7379472335485979164702) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14027432137) (lf 1157554856673509398) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672183) (lf 97866601611286) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 118209782210711) (lf 1144031966183538774) (lf 118209782210711) (lf 118209782210711)) (node (lf 67623924949035) (lf 9372026947921477763116) (lf 67623924949035) (lf 67623924949035)) (node (lf 1108004270019068054) (lf 1098989370558283850) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17114783967) (lf 115461874925636) (lf 17114783967) (lf 17114783967))) (node (node (lf 10551960982613844549654) (lf 8043735258429244735504) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 466977) (lf 7822347338732888768584) (lf 466977) (lf 466977)) (node (lf 8523604059) (lf 134149546344456) (lf 8523604059) (lf 8523604059)) (lf 3522847)))) (node (node (node (node (lf 73735) (lf 3309875) (lf 73735) (lf 73735)) (node (lf 1319057) (lf 6715326495137909162008) (lf 1319057) (lf 1319057)) (node (lf 1663171) (lf 9298122900026426048596) (lf 1663171) (lf 1663171)) (node (lf 778321) (lf 82472767504396) (lf 778321) (lf 778321))) (node (node (lf 918828891648401546) (lf 3408241) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879702699) (lf 9371657643955939688476) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082885) (lf 765700456868823054) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654084772014) (lf 882796796362391572) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 15944596496389) (lf 963877533110681628) (lf 15944596496389) (lf 15944596496389)) (node (lf 1499191) (lf 9297978755151535980574) (lf 1499191) (lf 1499191)) (node (lf 8929206032956583854226) (lf 801734202965245994) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2056315) (lf 1062947379735265330) (lf 2056315) (lf 2056315))) (node (node (lf 7969822190145161576584) (lf 6862891436130552741904) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 8043699249423435006004) (lf 8389107765) (lf 8389107765)) (node (lf 16711885001) (lf 1126034058066739316) (lf 16711885001) (lf 16711885001)) (node (lf 3326211) (lf 137454792163436) (lf 3326211) (lf 3326211)))) (node (node (node (lf 92919001391241) (lf 3227973) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879653543) (lf 8043564126041450856472) (lf 11879653543) (lf 11879653543)) (node (lf 712777) (lf 88520082333708) (lf 712777) (lf 712777)) (node (lf 2105565) (lf 107761535320076) (lf 2105565) (lf 2105565))) (node (node (lf 81605370723245044522893318) (lf 3506553) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3288719401) (lf 7379517370382741323804) (lf 3288719401) (lf 3288719401)) (node (lf 8707854107422429315212) (lf 91269397487636) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880275) (lf 8707664924895688933396) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136283283) (lf 954870335063883822) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968320663) (lf 9150539910550412492830) (lf 135801968320663) (lf 135801968320663)) (node (lf 117112149942421) (lf 11946696754) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298289549712696230074) (lf 7453286339975785627690) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698373267) (lf 8043492064049366286352) (lf 14698373267) (lf 14698373267)) (node (lf 4228341815) (lf 7896107283534492270646) (lf 4228341815) (lf 4228341815)) (node (lf 16846151899) (lf 81372987424776) (lf 16846151899) (lf 16846151899)) (lf 3244303))) (node (node (node (lf 1155211) (lf 3391821) (lf 1155211) (lf 1155211)) (node (lf 129204227498123) (lf 9298059816646293913624) (lf 129204227498123) (lf 129204227498123)) (node (lf 118760746287240) (lf 1157554855733985288) (lf 118760746287240) (lf 118760746287240)) (node (lf 2056427) (lf 81373390077966) (lf 2056427) (lf 2056427))) (node (node (lf 9346855575561) (lf 3383707) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879653521) (lf 9298077833243826683932) (lf 11879653521) (lf 11879653521)) (node (lf 7583965263) (lf 1125981278890631188) (lf 7583965263) (lf 7583965263)) (node (lf 134706483601589) (lf 909818394260881430) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 30238650327047) (lf 954875284275494988) (lf 30238650327047) (lf 30238650327047)) (node (lf 12416639145) (lf 7822230229749414133804) (lf 12416639145) (lf 12416639145)) (node (lf 52232641470487) (lf 1157554859760517188) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445872513900345131196) (lf 1126035158182346794) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12684861589) (lf 9371765723749927010320) (lf 12684861589) (lf 12684861589)) (node (lf 12819226783) (lf 9371864826031473524794) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 1107978975948652552) (lf 14832853197) (lf 14832853197)) (lf 3490073))) (node (node (node (lf 42333143932933) (lf 3211615) (lf 42333143932933) (lf 42333143932933)) (node (lf 103915460059277) (lf 9371927857734559154200) (lf 103915460059277) (lf 103915460059277)) (node (lf 8634058124478226456770) (lf 1157536164304470028) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104396091565) (lf 7453286324582622838798) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 97316510998665) (lf 878287699444989976) (lf 97316510998665) (lf 97316510998665)) (node (lf 1089973376620322962) (lf 7895981169550786134046) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14027399313) (lf 1125988427595989014) (lf 14027399313) (lf 14027399313)) (node (lf 140204310192311) (lf 9224281846451064619030) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870386419859607) (lf 5756068777307456864272) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107371) (lf 7896125293534955274286) (lf 12685107371) (lf 12685107371)) (node (lf 5973401685) (lf 17248698450) (lf 5973401685) (lf 5973401685)) (node (lf 2105473) (lf 134153572876356) (lf 2105473) (lf 2105473))) (node (node (lf 12819095703) (lf 5829873772398985314328) (lf 12819095703) (lf 12819095703)) (node (lf 1564857) (lf 9372026963314640552008) (lf 1564857) (lf 1564857)) (node (lf 6376054815) (lf 1108019657879486472) (lf 6376054815) (lf 6376054815)) (lf 3522857))))))
set_option maxRecDepth 524288 in
private def p30749 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c3c4863f0832103486090c3158a02640f450c38cd61e243c68bd10f1e2f3c3c58bd30efe191420c84130bb60e943aa90bd11a20fd41ac835b0f462d5c52a889f03421ab402284e9178143063c4878d17a21e2c5e986450c7e1b2c3668553178d42f61d285db209b1c4c3aa88b71777234c46846258f1e1e2c32b86850d0e19ac3c4878d17a22f3c5e9877f0c7e10642068bbb16ae0d64166904d023a43048618713116e22e43d187a511a22284356862509da1d544ef83a5012e42f2861c78f0f16195c34287890f1a2f4432486450b0e162c5e390bf17814306826811d0cae1e2c3c4878d17a22f4c4a68413081a1b2c3678b8d1a620c72826c7890f1a2f445dd8b5706b2140c3c7878b0cae1a143438bd30efe191420c8413209a2f1c86090c30e261b3c5c690c518ba42e44ef803114aa05140d050b98c92106420b90b8a18b1e243c78bcf059a1e345e883590cd61dfc013823d0ff21fec3d287a711421f74356862d09d213b40c78bc113be010452a50c38efe1e2c3c48bd30f1a2f442818bbb16ae0d648268bc70cae25342c18bcb0a221952860c7890f1e2f3c166878d17a20d643c586570d0a1a1c335877f0c92106420b88b9117a1e943d388a10ff61ab411e84ed004e277c85cc097020d413636685870ba61c4c299904d116d210e44088429a631b1c32a4bbb8f1e1e2c32b86870f121e345e88bd3129a103420290c10caa1b1c3618221171a1b3c85c8d31177542e632b878f0f161a1c14190b8a1831ae432a50bf885e11623f0c7ab0fc142f60f48ac4979b35cc6cc87890c7e18dc2e38d7f0b622f325ddc3951775351e2ed81da9a63368469883771a8d42ee08b800ca16b42d456250b78c7e106420690b6a1731e2431f8419081a32dc85a8ac5216f042c0f450b58f12191420c8413081a045c088810b063a067466d8b8d0242295265bc789129a00346488d1700ca32dc859c243046542c6035800ca15f197c39e4cb7996e1e243248419082e318408280df13bd42b63628391022e0bfa855c05908dd3eee35d8fbaa15301940e650a78f1e1e2c32b8684a14b1434436c00510da226c3cc4ff18f1e1e247f850a38722070a850c185213f001401e87910f5f230c3d7509d8232426e032800ca13316c428550978f0a160c2f9862ea0bb18dc3c4905c835f24040d5c1af03560032840c593210142561b583670451424e02f809ea0c7017c831508f8d820bfa3b4c62f211e1da2848c62f1fde423e8248884a11b06b40d8800ca1170b4c116824a91bb237446f88cea113086c1d583d10835421e2a6908582160532841c3d9045a416c417508189e2118283fc6b70ca941f616882928393017c00641c78392001c0e3507b883a13c4304906f20ce193423a8599086d41e627e8460a07f1e3c81f4c7b98f231ec20d50778c6e18e420d5075885e41ce2f284b8a0e3166423046b38f1e1aca837c5dd0bbe10da836c6bd1fed41ae23a84d8a0d3042c0a4506789e213625becb7d016602c45824b7d965602bc5be5065883a10d2831c221013d418620e8436a0bf1ad4381505d89b2198434f505b868e416636082fca0af017c04d5055a0921f8a829c37705d922463d58890905f08b41a04819879620ba3eac8190fa941463d288b8a09f18bc3f288d3110d14c62e485f30a6141161839045104514c62bf85050c5e14c4443904d91a621ca446c7a9111a18ba825c3a31021218631984d89023175c3398273093a20444478860905f0d341fd8fef105e412646f88dca08f23143ea50458f4622dc38750438b3e1c6a820c061001940fe27e86b2a07b1964345503b870e0cb481cc6c505fd40de217854ea06b08748088645083540ce0ed83070fce40c645d8824a05f1af432a502d875e0b6420d419b843a066a815c42f08c540a632c8654a04f0ad43b986a4a04b1dcc34f4d039a02340c20d5023862240861208228a03f194c0064fdb9fb61f5280ec36b2031406e44d8804a03316748085017861a052280ac46f1f6f3edc12a50138d8a19520cfc21d0b42067a808c21d033d403e20e800ca01b142c238900b90ae21aa804c6670ca9401e35e841d1fed40163348654a007198c32a47bf91661efa800c41f0cd2121a3b6c7810bfa1db27ffc55f0aba18ba7fec10f00193fee3628ff69ff3198c1c782669fef197c32a4ff58ede1c227f9c76f1fe3197c34e4fef8f021db27f6c8d30fc9231e45988c69fd7018413d809a90df1b0432a479d8a1621bc36c879d115d3fa640088939186224a7f3c8010f26224c33c4fe5863608aa3ebc89b0fad3f8e3248419082e025c0814fe19f7e11ca3cbc79700093f7e02d847310133edc12b47a18f4220227eec8070f3700143ce879a8f7b23143de4fdb918a21a242bc8b310ad3f2e3c7878b1f953f6620f84a7086d3f5e7d988669f9f1e3c3c58fce8f9b230c3e64fd585d63f1c2854fd3910221ba7e8c89b10d93f3e13e86869f9b04240064fcb894a1a127e4c50d05da3f1e4378881103d206646288189f8b04a466d47b391861eca7e1c89b10393f062388fbf800a215c45987969f7b016c2384fbb8f1a1e2c18786e89f733ed42144fb7900e216e440885a9f6b214c7d9c8c310793ec602e80f501ad3ebe08d82fe9f5b044c0064fab80ba0032423c8c5108d200e45988029f531e3c3c482ab0d3d3e9e27482cd0d55) (ReplayFast.packedGroup 6 0x1e3c3c486370832101427484eb09ba2d444fd8c1901920832425c6450c7e156420e85530f1e1e2432486370832105c202884b113e08345a68b510a260b241678b03138a040c044800c913f191431f85530232019480785589097108c31b8419080a212c44f820c90971e3c3c4877f16a2115c356884b1176228244fc0650232403a1fac78f0f1a1e2c3c4877f0c8a18fc5e98bcf17a22f2c5e084e90b16357c5e6894d14aa08541ad83f516c20b2433786ad11421e943ed884b113e063c5ab8456913f227c0388789129a29545e58bc10c92106420b80270066041c4ef489f8f121e3c5e78bcb178213a43c58bd307ea2d84337877f059218a6356889f0f462034312c3a304e50fd63c4878f179e0fd43c58bd30c4a18a25abc423023a1562312c789129a295410a878f179e32dc5ab80710132025c56289df059e18943e187a30fca430a5abccb70f121e345e8878b17a62f143678b8d129a29541ad878f179e2f2c5e0858b09d20fd4324863f0982108c110845716ae214416690b9847a41163d587fe978b1e243c68bd1129a29541ad8bcd0f1e2f3c5e58bc10b1613a41fa878b17a61dfc324863f1b361c4c33688bd178a1e9c4268cb708ae432421184c0996f1e244a68a5517962f0401380332172277a4a6cd5f0f121e345e88bcb1782162c3c58bd30efe43044a6811d028a2e341cf8355208925363c4878f179e1e2c5e98bcd07ea43046cd866d178a43146af894d0c8a18fc20c84130aa6067408a800d012232da860d0c5179a357c5e583f50f121e345e8878b17a62534322863f082e104c20686cf171a05142ac90c1063a046c3638fad05fe10cc048825b052543163c4878f179e0fd43c590c517a5432603887890f1e2f3c3c68bd117962f042c584e90efe0d6c38988b90f4a432410a87c5158a024c4ef82cf01e5432603887890f1e2f3c3c68bd117962f042c5878b17a61dfc85e90d30cda277c04b8bc49f5b191420c84131f5a06725e6c6cb0f121e3c5e7878d17a22f2c5e0858b07ea1e2c5e986490c7e363c337866d16c22f145e684c100e2025c04c89df158a432c8694bcd8f121e3c5e7878b17a60fd43c68bd117962f046c7866d178a19bc5b086cb1abe162c2a6853d21a201c4253809701322f344ef8ac50d6e434c3748359219143463c4878f179e334c3c58bd307ea363c3368bc50cde2d844a686490c8a18fc20c84170826103414984bd03d201bc56290d114aa436c0ce50d18f121e3c5e7878d17a22f2c5e0858b0efe0d6c0908713171a22f411087a716ae1fec16680350479357e3c48bcb129a10d46af50c596c242d63378d8e9abf1e245e3863f0c920fd43c4878b17a61e3c5e78bcb1782357c5e284c100e21e345e88d8f0cde2d8404b809913be2b1486590d09abf19b42128d5e97970fd43c4878f179e1e2c5e986291796009c324864520561e243c78bcf0f1a2f4485a8b5706b22f2c01383f50f162f4c4a6877f0c92191431f841908262f1c36685870ba61c4c45b87a310e643143378b612172277c0188a550342404408e81090a6a108c25b90d7098142d65e5802707ea1e244a6878d0f161924322863f0832104c20690b521b2366c231842f178e1bbc18d8cd5034229540918185158a33dc0f4808f21b7044400650d987ea1e243c68bd10f162f4c4a686490c8a18fc36586cd0d9e2f1c5c6842f0ab212dc260813f21af018c00650b59796009c3248645216a118a86ac13f0019434e3c5878917a60e942ed82170f1a2f443bf90cea1a31e2c3c48bd3074a176c10b878d17a21dfc3668587219f1c4c86788b6a16b1e2c3c48bd3085e2f1c3c68bd10d9a1e3c5e78bcb004e19bc5b083f5129a105c209840d0496088411a86ef05560a4c0488099216a0032866c06d0019430e3c5878917a6176c1d281d897970fd43c4878f179e1e2c5e986490c7e4314337866d16c22f1486690c31796130403880970132277c5628217059e176c1d286250f86433e3d187e503b143363c4878f179e1e2c5e9866f16c21e345e890cb86b20d545ab82211719430e62e87890f1a2f445e385870f162f4c366877f0e2622f43d387fb0f1e2f3c862866f16c2430c6c9823d0dde43261108b568c4b01c404b89df042e1892862c3f51b1d430e16682cf16ae010c4ef4bcb87ea1e243c78bcf0f162f4c2178629978a19b46c7462589da03ca311c18f21921f621fac6570cd61e243c68bd10f1e2f3c3c58bd30efe191431f86370d0e1a1431283f50c4618a42c185870b16163c5e58bc717822954217854f0aa21b2c0a18145158a1ba41d286b50eaa15d446881910f4642e444f89df059e1ab21fac78b0f121e345e88bd3218604741fa86cd0d9e2f1c5c68145028e295456282150bb60e9486290c98f461f940eb50c58f121e345e8835b0efe22dc38843f5a186047433587890f1a2f443c78bcf0f162f4c3bf86490832105c8628ac50426176c1d290bd0eaa0fd41ac835b11a223645ab8a550f461ea444f87eb0d5a076c27484ed00e22f044ef8045020d4316861811d0f1e1e2c32b86850d0e19ac3c4878d17a22f3c3bf90c50e2622dc45c88bf0f461e943d488d111421f7c8648a55042a063c01390b913be0b3c27686aca1931e2c3c48bd30efe050c0a08bc7171a174c863c39f0ea943161ad835514aa05045c650c38c4a1e3c3c586570d0a)) (q (ReplayFast.packedGroup 6 0x345e3c7878d0f161e245da8d171f521ba268bc78b0f121e3c61d878d18721b3c68b4fa98f1e1e2432286370826101435a86b9068e15d47d4503382ae0fd2312cc270c4a2ed27fbc78f0f12192482e86a29f8f08540c780f30fb622ec3e24fc5984e051c5da4fa9985e05741fa48c1823a1e243c6878f18721f0c540835b0b1e0854038878b187633ec0c586cd0d9e1f646138bb50f46051c3f28c1115e51f0e3e181111f5120a63c587890f1e30ec3c68c390d9a1b3c613814517690c8e46083230f5620a27d4c78f0f1225ec0e447c38f1e1e244bd805f001a10642098645021606720f8c78f0f121e2c61d85db09d61dfc2c58213110e18bc2ff8c2f10621f0c1d28645082603cc0778027006607c454083fb20220d440b983f49abf084c2fc8d47a09e07625e7c6490c7e2f3a66ac88f0fbd32de32b868698bf01a40064c458f1e1e2415b869e98631e3c3c486570d3930a624490a698230e940ed4c0f8f1e1e2427284db1831303636790c68f271e4c6ac4885979a22125fac62f0fb622ec4444bdf8216052a5e9c7a70f8d2f463aa88d90f521fac0eb4bcf80da12e25e6c8df0fdd2f2e3228637021e04242b94b6f837600325abc6570d3d2d4e0c7884b03b52d0e2848fc705d12cce3c6878b06362d0a581c10b001918a620e86288f27114462e474b8f1e1e2c3c4874b0f2630ea4f8c06f0525271608389fa907b0c6c114482383920a4a407c5730e0120363c587890c6e101420c820d16aa1e3461e877f0c92191422c8caf1ab233d460081ef089e18bc389905111111e4e3388b788e971e3c3c4874a806b1e3c3c48a8116b22ffc01a8c5c8e9719b43398b768c53153421b46258d9e3f12139c2a9046107b685387890f16304c3c78c0f03da42d45b741ed8e9609ec1398fbb03da35046958789081a10146cc839506ee2f7a0f6c78904e607b44e289671fed09ce3c490a712ce1e2c6098d931b1e1d146cc865f0f2619520f6c2290e9601c43c489670f1a30443c58c130f1e303c3bf81ed17ea162c274827316de08845d184330d9e0e7c1aa8713116e1e8c4118307023a364c164c78d0f16191431f86e90dde1ae42a84273859219bc31441ed8e9601c43c4878b18261e3c6078273004e010c4f88217059e13b407987c30f4620340f68ba304422dbc337862483db1e24139804514d6010c4f8878d18221e2c60986cf03d909ce3a5878912ce1e34608878b1826191431f8413081a09cc36586cf0d9a2e8c6038221060a051c2a9831d1017017c1bac11b00190c163248419082e028c050805d020909ce3a580710f1a1e24608878b182619243228419082e104c18289f1020a01741398ae10142176c1d2822117460d541ba811d024220f21bac213206509ce324841708320414052874b00e2429c3c4878b18261e3c607877f0c8a104c0498b6f059219bc1d18c451b36317c139880b101e08ac3d687a706361fbc46b81a119aa1d5453581850c3633dc0fa81fd16650c163a580dd20c61e2410b874b00e21e34608878b1826191420c841317460e7c1aa81ed14d6068408e8307104a1e943f381dd1a8e2b820f6c78d0f1230441aa878b18260e7c3c78c0f059e085c3a5877f0b1e07b40908ae100be2c0c3d1882311a20c141ba894d87f620cc3d288b90e1d0dd63c4878b18261dfc4a68b33034e06a45ef8c0d06ea17343a8494d8f12259c1e1894c96071e343c48c1106aa1e2c609839f0f1e303c167821712ce1dfc41883fb035600345ef81a307862cca0f6c78d0f1230442c783550f16304c1cf878f181e13b416782170e9601c43bf86370832101418388230f461f0c3ec883101de062c1fd80a502a607b41068b3295e3198c7d4483d834229aa3a5c40d214e105c3c4878f181e1e2c6098d8f0cde2dbc14989670e96364c3a28d9920121e4e35e8d968e97103485384170f121e3c607878b1826363c3378b6f0526259c33186550d961e243c58c13214e363c64489670f1a3044322863f0832104c20686b70d7236644e2874b17461bbc3c9854d03d2334c114843315c20484535804503411e4e29183551afe1dfc322863f0aa2356408e8017085a0c1c41e88230f261e8c43388b70a12160c38949c58d7235fc3c489670636334c36f8437180e149c6ac494d83562f7a425c7e511a61f62356c7a7114513760a983f502ae137408e834f0f1e1e343c587890efe18fc20c840d10961b2c4a68b5516a22d4c85e8713153e22e40f487a511421ab416482cf1606024c4e2494d90961b2c0a983f502ae13740ae811d069e18dc20c8405041a2bc45ab86df12992f063c687890e0525360a9878d0f121c0c032894d17822f1608c800c97831e343c4877f0c8a18fc31b85510aea108c6188b618e26115c45e88a510992d5e3c6878b16871ba435a8d9695e31b2c1fa815d02a604741a78af10f1a1e2c3c4877f024630ac85e8c2895e31e3c3c6878b0f12191431f863708321034373864f0d6a1ae42ba8af103d2363c52ac28f0d0d212e0a983f502ae13740ae811d0c6e1064202884b168629541064b438f1a1e2c3c48b5516a62d0c5a6c6cd1b2529561fa811d02a6055c0ae84dd10961e24209840d14aa045c0d1831d169a2bac0908baa969b04a40918aba94ab054c03283f502ba253400649df8d821c0a4a6c7890c8a18dc210857312ed227e0d1800c89bb) (ReplayFast.packedGroup 6 0x1d5433580e1182214d403d8423098207b2070c78f0f12191420c8413023a048c07040e38f121e3c32484170832022c08389fb0f1630ec1d285db0426191420981db1892047401980e183422a02067c78b0f121e3c61d83a50426022c3c68c390c92191420c84170fb203845da80cf1502163c1ad818d0316009c0918107184e27ec018803316b22ffc1108b7700f2118c1638423085e07b42738810819f1e243c780e1176a191420c8413019e0674414831b19f5033e45b808b0f121e343c78c390efe192420c841703e230bc2c180cf13f6041c01f8b5906b21c42067c7890f1a1e3c61c81f1185e160c44387f10f1630ec2ed821301161dfc06783e906b20d445ac83f502d605bc0c88b510bfe18bc0fd80e701c63122067c8b70f121e3c0708bb50f1a30e40f88c2f0b061dfc06788290e1d033e41882130f161e243c78c3b074a1dfc45b80e507f6221c20987890f1a1e3c61c858312f61dfc20680cf1f5a0c74365870e819f1e243c6878f1872160c3c58c3b0bb6084c3bf86490c6e07cc5a885ff079a18bc5c184e709c207b460c80cf08ee13620f9c78f0f1205bc1fa83bf03722faa0b5c419082619140d087890f1a1e3c61c8583110e1e2c61d85db042625ec3bf804517fe13ac31790970bfe30d45a8816b16dd07c63c4878f10621e2c61d83a504261e3461c877f02e205cc5a883f506a20f241fd87890f1e03845da87f10426022c3248419082e03944fd8103014a07ca072c78f0f120b2c1638b5904422dda070c8310fe21f643c587890f1e30ec1d2821301161e3461c877f0c92106420b86cf06aa07c454087c30c3a160c2c58c2f17fe0fac0b8817316a20fd41e483fb03f6029408189fb01c203921f5c6450832104c0ce8b3319f503863c787890c8a104c1f582cb01c22d640fd804516a205c480840e58f121e3c3c68c390f86162c5ff8583185e18743ec81f115020d5441887f10f1630ec1d2821301161dfc636817102e62d441fa83c907f607ec16580e516b2011462447c38f121e3c3c68c3906aa1e2c61d86cf116e1e9e3bf870e8dfb1e243c7897b03da10cc03d804113f518961098307104a1e943f381d683e30d54109858f0242062a045c78b0f121e3c61d878d187201c43e18a81042a163c1ad808b176a07c468b81f10f121e3c7d48b510f862a0410a897b00be06ac312800d17d6233c0d683c30f5a30d43f785f903ed18963c587890f1e30ec3c68c3901162ed4367839f12f61dfc02f81ab001a2fac0d68c350b9a1c943a841f18f161e243c78c3b0f1a30e40458bb50d9e3ea45a887c315020d6c2c7807112f61dfc209840502a605640ab8c2f07ea07c41a186fd0e1e22dc3d187e50f4e2bcc02f81dd001a046437486248f4f08542ed8121182107c63c787890f862a047d48b5102b230bc0a98bc112f6191431b83a3101615d2045c08b1f76022c3c4878f1f522d443e18a8112f607c402f800d02260bc48198cfa83e3022c0f887890f1e1e2c61d897b0f1a30e4322863f0d9a309c405855287471e343c4833513bd07c6186808b811619241d1864503e211823a6c2390fba0c1645287fa83e30c1404587c3004e011c0f880f5217a022c3c4878f12f6089c0498fe315e607b421b86df0f161e243c78c3b074a176c7d48b5117821e3461c87c31502163c038897b0efe18fc31b82310caa198432f86990b8e303c6af8c34860b022c1d186490c8a1162162c21516a507c63c4878f01162d647d48b510f1a30e43e18a8106b6163c10a8413081a0c7408e81f1031e43043ee83050f4e2ddc3fd82c504710e8e3e1804d00690c165e0878f0f1208cc7d48b510f1a30e43e18a810f1630ec4bd828f060a056461786fd0caa0e8c5a68c2687472f043c78789046204745ac878d18721f0c540835b0b1e01c44bd813f001a1a640448091183227ec0f684db00620b2c7e343058f161e243c78c3b19f623043a68cf683e31e243c7897b02120722045c7890f1e3ea45a88bc10f1a30e43e18a8106b6163c10a878b18761dfc67e811d04422ddc1d1808b02a604240c581790fb608b43d28b8310660f3415e83fa81171e243c7905f04422ddc5e0824319fa3ea45a887c315021e2c61d878d1872418c0458c270ba61b34460894d2065022e3c587890f1e30ec5bb83a3023a3ea45a887c315020854038897b0f1a30e409f8147001a2bcc182808b0bb6076c21789fb0fca2ffc16388d303e14306209840506860fd40ab8cf4a0bf0c6c67ec7890f1e3ea45a887c31502104c206831d04421b2c5bb894d07ea055c82f8cfd022205e282fc78d0f12417a85ec78d0f1614f485ac6b90dcd25363c587890f1e30ec1d18fa916a22f043c68c390f862a041ad858f042a1dfc1168b83079a0af44a650638f121e3c324864508c61e4c5ff505d87f60634419904f91761f6a7d4c05f0f121e3c4bd90bb00be1e243c7897b001a1e243c7897b00be2c0c3c68c390f862a041ad858f042a01c43c58c3b0efe068c08c8af30c4a176c1d286cb219d18963c587890f1e30ec3c68c390c8a18fc209840d063a154c3124d1795e6176c0908c111096062a5e0c78f0f1225ec5e08ce580be436a5e0c7890f1e1f0c540897b08261034672805f001a042c68b8513022e0c72289c78f0f1a1e2c3c486450c6e104c2028fbb1f520d0437383f502ba30bc2898bc10ae9))) (q (q (ReplayFast.packedGroup 6 0x1d2c3f88293192e199c1c685c30e79076e3f287a3116e1e243c7802701d6309c0728a810f1a30e42c7835b0f4d075e109862281cb033c0a9878b0f121e3c61d83a50bb6084c3c68c390c8a1064209819d028a04745da81d70fce1e9441280e481d71e243c6878f1872161c3c58c3b0d9a03840678153074a176c109808b0efe1924322863f0832104c0758a81033a04740eb87e70fd61e943d4887511b214d43aa8423097207b45998497192103ae2c3821306b6048c31140e18f1e1e240758c3500da033c07085c102a61e3c3c486450c6e1064209810b036e06745a88a8102b215cc617416b816232ca075c06d019e054c3c4878f12f6191431b80eb0be630bc5e2857281d7169c03681cf0f161e243c78c3b01d62fac0e58725022e076a075c06d02d603ac08b80e18f1e1e2407040eb80da1e3c3c4897b081a10141ca866903e62c0c067815301161e3c3c486450832104c0ce8c6901d62a020f9c0cf02a61e3c3c4897b0c8a1064209840d023a0674540812102462ed4613831d0dbe19520edc4650f161e243c78c3b074a176c109878d18721dfc209840d0b6a21e43d687e3119e075c3a8811d0d961b3c18e8bb482d7169c23280cf02a61e2c3c4878f18760e942ed82130c8a18dc20c8413080a1c7c1c886650b6a1ce443c86bd0d861eb41a185750fc60fd461781d702ba04740ce8a8081d71e243c6878f18720d6c2c7878b18760e942ed821301161dfc3248419082e075c3f287a30fb2221c0c7862f004e03ac4e240e192f60032067c0e1214e1e3c3c4878b18761e3461c83a5019e1e8c46885db0efe038433587550d9a309c3658c0d176a05ac045897b0c8a18fc2178bcf21aa1562070c16b01c2033c3d188730f161e243c78c3b0bb6022c4bd878d1872192431f8417081a076c26084bd084610bc61386cd0b0e14d40918a810f86011400689f1044d076e0b580e1019e1e8c322863f03da0fac0f981db0fe204642a78b330aa1076e0f980cf0f4603840b583eb03da1f943c587890f1e30ec1d285db0426022c4bd86450c7e105c209840d080a31b40ed8c7b191a0474245874b0aa231fc149811504b701bc00641f3819e1e8c070816b07d607b4045878f0f121e2c61d897b0f1a30e4322863f082e104c206861d0d961b3c5da81f3023a154c18e86c702361fc464687450e96003464b829304be096c39d47f181161e3c3c4897b0c92106420b840d00f602043f841f38f121e3c3c58c3b0f1a30e430e86cf176a1b2c070816b019e1e8c1f581ed0fca176c109808b12f6192420c8417081a30440f9807b010204fc3f8c9fb16ee040c14986fd80ce003230ec0e1019e1e8c3f287890f1e1e3461c87f10dfa2a042c7861c8fe31e2c3c4878f18761f761d285db0fb7084c0ec461d8f121e3c3bf80e1004e084c3c68c390dfa2a041ad818d0fbe1ea445f871287d707b4468878b0f121e3c61d83a50bb6022c4bd878d18721dfc20b840d184e1b342c387550e960a4c30e843707d5187643987e50bb6084c60884970a690fae045878f0f1225ec20b8413081a10140918a810f86010400689fb00de01ec63f848b18f505ae06787a311a21e2c3c4878f18760e942ed808b12f61e3461c877f0c9218fc5ff816b184e1b343aa866b086a13040f684250e96359437782210c390fa633586490c7e105c206806b00da0a4c25e874b03d905ae07080cf0f4623443c587890f1e30ec2ed808b12f61e3461c877f082e10340b5861d04860fac5da8c0d024219ac54087c3001a019403583e905262dda3e1c41908260474322811103391876070808b0f1e1e244bd86490832105c67a804b0206127603290da87d705ac08e80e1019e1e8c468878b0f121e3c61d83a50bb6022c4bd877f0c92191431f8419082608841218b7707d20fac36587550cd61d2c0f68065097a003424e866904c6099408881bf033a121c0658048893b033c3d187e50f161e243c78c3b074a176c109811103b209bc67343eb8f1e1e244bd86450c7e104c206831d0aa6046c84d43e98f121e3c04586490832105c08189fb00f231c20b5c0cf0f461f940b541f38f1a1e24322863f0826103465e831d0aa633742b683370e0d038e3c7878901ba01e40718b7681cb1b3c1aa830681c7088402540e1819e1e8c3f2878b0f121e3c61d85db0426022c3c68c390c92106420b810713f6038461383e90d961b3c5da80e3182201e45bb822103e62ffc01a814501c907ce04587890f1e192420b8419020e27ec3c58c3b0bb6084c06787a30fca0fa4365878d18721b3c5da80e3182201ec0f680e1184e191481540e38f1e1e240708c270c92105c20c808b020e27ec42f87e50f1630ec2ed86450c7e104c08e80e3034215645408423085e07b403d84e703e612721f4c78f0f12033c3d180e1184e192420b84190116041c4fd88d10fca1e2c61d83a50bb61dfc32284130eaa05ac08e81a1150204845da80e308c610bc0f6807b03e71d2c624822100622d62071c7890f1e10642098645023a06845408121176a192420b808b020e27ec5ff803501c607c6110807916ed05ae3c4878f0f1630ec1d285db01cf084c0eb40e58f121e3c32484170832022c08389fb0c8a104c0d08c4f00662a02070c7890f1e192420b84190116041c4fd88d110e61f943c58c3b074a176c109878d18721dfc31f86cd0b0e) (ReplayFast.packedGroup 6 0x1e2c3c4878d187a228c45488a510761ffc1fa8a83008a2d6c1ac823c87eb22f43c587890f1a30f43bf835b0b1e1c42166c0310f161e2416682cf16b6010c4fe43eb804e07443c587890f1a30f4018877f180213a42c583f508c62a0c0c88d9319a60fac22b884f111e229c3558fa7059e2d6c01f89fc87d707443c587890c8a18fc211852f07d5118e3c587890f1a30f43bf835b1802162c01383f502a608540c687df111e22fc38843f58f161e24600802703a2106431b8405041a2d542318a831b2632bc67a81ef07e9118e20c8645082606741f3c78b0f1218dc4be8649195e042c006806d07cd0fd6108878b0f121e3461e858b006213a40e8877f0c8a18fc1ad8711117222f445f88bb114a223c444884d0fbe18bc22b818f0a5a108c08e83eb8ab230aa1f3cd7309b2132460d42c9914e223c3e441d1881a2ccc31f841903a207a402f86cb0f161e243c68c3d12fa1dfc3228637082600340d58119034606b40888bed16aa30dc0ce83c3042217e4541835b0b1e1c3c45a88df0fde07dc0ac83ea83a31e243c586490c8a0f9c0e881f388c61e4c60041d18f161e241f38b3312fa07cc12f878b0f121e3461e82c90b1e0d6c0138af504261b2c3bf8713117e223c3ef818d02a62ccc1f381f31ab2334c4be86490c8a322422c811903a23004226909b10190b261f386490c8a116420c8413166619143c4878b1506067401383e705922bd4365878d187a00c43bf8c010b1607cc08a83f516b60b341ac871309bb22f445287fb04790fd63c4878b15062edc4be803f001a27f43c5878900be3224110807916f107ce3c587890c8a18fc2a881f318550f9e3c4878b16661b2c3c68c3d00621dfc21183e7180213a42c583f5004e115c427888f117e1c2a1fac78b0f12334c4be84190c92191420b8413034231745418033030a27f467a8107020a04447d543e78f121e2c57a86490c8a11843c587890f1a30f41f3835906b62d6c0228a8287cf1e2c3c4878d187a0f9c541858f004e42f41098b330d9600c43bf86450c6e334c6bf8713024622e445f8c2b1176223c21788890fbe304c0c684e50bb2054c7ff83eb8ae630ca1f3c02704261b2c3c587890f1a30f4018877f008227f416784ed1b2e1c3435a88b90dce22ec21787c5182601ec07942c98f161e2457a8b330d961e3461e80310efe1064322841306020d54164842307ce2a0c0d0802707ea0fac60043f589d2162c5b043eb96661064209864503420fa6022822887cf2ccc0908cd284bf017c5e241f399a635642938d7e83e335fc67a85611865074e10b80b10c0203bc3e087c711be22943f787e903f20f9c0e940eb8bb63044075875483b7017c58141d98bb60e945e840eb91b2039644787ea81c71ad432a40e191b607e4067c7ab0fed022e3c787890d3900d601a89ab0102274201ac07b00fa2a9a018c40d011618fc20c87890f1e00c457981e91666022c3c4878f00622bcc01a90b70f1630ec4bd800d03560fa40d88beb1b3630d43928da10cb21cf201ac40d011618fc20c87890f1e00c457981e90f1630ec3c68c390d9a1b3c7e2403181161e2c3c4878f18761e3461c86490832105c209840d080a033c0a980e3020e40d44fd8a81006a07b403d8c49030a00c46348b59166632443678bb504421a343a58c8c806b1e243c6878f1872105c202840d0826033c0a980e3206a2a0432484190116041c4fd80e10f1630ec07286cd0d9e309c5da907517fe00d401981f1189103960728649011603843c4878f082e10142068413019e054c07190351502106408389fb039e31846488185006600c403c8cdb17fe2d645bb907504420542072c6490116038431f84bd0cd61e243c6878f1872105c202840d0826033c0a980e3206a2a041ad858f0f1630ec1d285db0efe1b2c82640e381c21e2c3c4878f18760e942ed808b0f1a30e43bf86490c7e009c0758c2701ca2a042c7835b01c61b2c0ec81ed03e612f20ecc0e304261e2c3c4878f1876176c1d2802701d6309c0ed81d901ca2a043c68c390b1e0d6c0eb8121176a033c0a9808b12f6192420c8417081a01ec04089fb16ee040c12f829300ce088400682730a25097e3c4878f0f1630ec2ed83a5004e03ac61380e515021e3461c858f06b6038c365877f03e719ac82640e384261e2c3c4878f1876176c1d2802701d6309c0ed81d901ca2a043c68c390b1e0d6c0eb8121176a0474322863f082610342a9831d0236038c1f581ec81c71e2c3c4878f1876176c1d2802701d6309c0728a810f1a30e42c7835b03ae0474322863f0aa604845da8413081a0c7408d85590426076c0ec808b12f6192420c8417085e038c4fd909b0205076e3c4878f004e03ac61380e515021e2c61d85db074a1e3461c858f06b6075c0908bb5023a0384067808b0efe1924322863f082610343f587a911b2076c36585530ab20c7408d81f303da10bc25e8bff0cd613743a982ef17d61c9461a850f185e05645a881bb201d07ce3c587890f1e30ec2ed83a5004e03ac61380e515021e3461c858f06b6075c08e86450c7e076c365855302422ed4209840d063a046c045848903e6097c1f5d0a70fe1097e24490a7191907ce3c4878f0f1630ec2ed83a5004e03ac61380e515021e3461c858f06b6075c08e86450c7e1b2c2098121176a10342a9831d0236022c20b866b0e8a)) (q (ReplayFast.packedGroup 6 0x2cce7d98004961b0c7c11b823295e7090c1114af180361e7a553c80704a52a060c28011003a27f60b387d78fae1e624fdc79b103e0ba24f8c1fd01a5279e1be82fc93c70d7c1a149d1870627424efc3132041275e18182e893ab13ec08249d18716106a4e2c293045525ee18b822a929b08d411882410685237e08b8f6291a70a8c468c23f046123264148816918b0f6c10648c380221e6a460c0df010922ee18082ea917313cc17086b2916b0c7c11a48b3a0163ef2456c01d0f3522ae3db880691530adc11848a5876e1d92451c52906062d0a440c5271101226e00d80df001e1e5c3da8084912b017c8074891883a41fa447c2eb04aa222e1808269045522261d48292910f0c3c441488584de123c33c48838d8a0e443544881803221fe284887d9fae10b243dc05f021607740e54127800204bc09382e90faa059a43cc48f08dd21de362811305fd1aa608b82fc8c5f1aa4356862e8f8f01b43e340eb842603aa43ac5cf1abd21ce1af908283b3084c0ec477f80da1dfa1acc41d06b1217e3c28c0c90770d94816482f86be20ba388c7850e21075610981d48ed71e043b547678f021d9a076c21701d91c3e3c2870e81df085c077418f842a063a0c5c2150315063610a818c8ea31e0c3a847558f061d523a9c7830ea51aa63c386a88fdb20ec3f6482d911e21f23fac88f0fe91e7e416879e904320b441047d3905a1f4a3dcc82d0f711f4644087d08f6f22043db484f917621da426c8bb10e9209e45d88269073234c43d483791a6217a415c8d3105520d646f88789067226c45647cf91361f3a418c8b311291ed645987b49027231440947b1918a1ec2414c8c3115518be445862e904b2224317481d910e18ba302c8830c09204e43f860487f720dc1fd4791906a0fea002c79100091e7e3cf80048f2b1e540024811883a3eaa0fac21103e907de10881f683f308440fc40f1842e03c23d4c6650f51137e30484de87eb1e2c1fa480f8f1a410a272c21f09c9106610f841883a7107c0e943c387520f0a166c39f0599203620e906e820f087c0834105843e0412219c41d0865040e10f81028907107c241420d8432083228ec4210a39146e210851a8a33108428c480b8f0e3e9a218c41d0861147e210851e8a431084290447f883e11fa243c41f090d068610e81a0833b08740ce4481883e1202242c41f09091ffe32d8fca8ecb1e2c3b2471d8f1a1c7238dc78d0e351c663c687188efb1e243be47638f161d8a3b0c78b0ec11d7e3c5875e8f8701843e141d1843a07423fdc06f20011fe645d87f88fef0bb43f782548fe30fec317889110711fbe80d881c8fd707f406a47e5822207f4854470b80ca1c2a3efc89d0fb3237c40947cb863e0bb23e4c703067e203a0f9c06703e51f1e20f8487037a036a3e2c11506851f0e32e828304c91eb65938be10162278a3ccc79900091aae15482348c47188c368878b0f121aaa3d5c06701b51ea63c587890b8a1af439c47a78b4e0dc47e447a58d6a1b9a3d1caf11a211dfe2e084868e97226c464473d8c7e18dc389c1190b8d1c3608881fd03011c2e0fe80da8da31c9c392808c8d57188c60b87231829188e3c5878917c62f9c3908be48c3b016c80a45f996ca1c8c5ba458b93aa27b405b89b68a5b14b44df80b713ad14b605880b31619144e5f98b6b0cde2fc2274cb7d13cd07a6323863b076207a2272c2db0205117e308857088bb1174321845e89bf13bc835446389ee177c32644378f0e1aaa20cc4ff02050fd637285e70ec10fae10d81e88787096483e439b85b60a4a070c5cd0f0617e4108839b0e4a0f0c070875283a305cc1b081d087cf18c431a84bc86eb195c35241fb8c5e22140fd43598d0610da166c7830ba61b4c3aa41f18d72108408785410a3d074e031848083a3165c0ce408d811a1e2c3c4897d03a2334c0f8800c83a31e243c581d318561e3461e81d11b261b445db808d12fa104c206811d0a520c741ba8d7e83a702343c5878912fa00343c5878903a6334c0f8c109021e2f2c0f841d383a2364c3c587890c8a18fc209840d023a154c08d81d283e70aa4133408d80ca02320e9c31d1a820c0c5db40f38cba3f3a046c08d0f121e2c324841708320b3408289fd195e317406f8c88811b1e2c3c4897d083218dc202808d06b22d52046c08d0c92105c20c82cd020a1e2c3c4864501e605ac0f940f381e604743c58789011a2bd403880310c92105c20c82cd020a27f427682cf0c6e13640e98c1a82d7129c031809c81e71e2c3c4808d15ea01c4324841708320b3408289fd0f1a30f4018864508260684541816b084603cc2308c0081e7163c27682cf042e00cc07984570f9620ec428416b8f121e2c20c84130c8a068454181d10c9218fc22d8559180230ac0198123189d02363c5878912fa05ac1f38b55011a00321f3c78b0f1225f420c8637080a0d66672820c82d71e2c3c483591802192420b8419059a04144fe83e703a21e2c3c4897d0832191431f8637082606845418ce5023206b401985530ae630dc62c8c2b0a0a30ca046c7890f16192420b8419059a04144fe80310f1e18dc031808d011e13645bc868d1826306c338816a86b31924166864508c10b361f582cd00621e2c3c4877f083219243228637082e11641ac86ab09da137c27289fd1836304c08184a709b10d661f582cd004e) (ReplayFast.packedGroup 6 0x11dc3ff84590f2619c45f884df0a2a19bc5fc80308a2f34ac327878f0f121a7c14a813f011613543d18d99081a10141288801100a224c3a585170912137c33c87450bf20e545b4872116c917e62fc8d2a8a2f34ac327813f0f4636643c7840d080a417c2d387290e8a145c1ca85f98d76364a28bcd4716cd11de09f8d2b0c9e1e8c3c787890d3e40ac045841f0c92191431f87ff04561184219906508ee1b7c86a800d0a2e154a28ac6450c9204fc695864f0f461e3c3c4869f20561164045841f01e61e2c31f8477098211f43c98bdb2066003223ec7ff0486025c02542f3827e34ac32787a30f1e1e2434f902b0116107c32486450c7e0bcc219906120be118428a847d04862c0c11486df0aa50bce09f8d2b0c9e022c26a87a31b3203cc3c58417081a101426f84a7052617e411582f3072935662d3905e9a5704fc688c41f0cc21952657cfd3115d322611b8228988b09bc7d347698c060f3c3b4487f8a4a21fa5f9ca9502ae2842502ca8b02b2281245ec31f0ab6228a411c6bd20111f2e333839304f609923c6c1190b86071239ec0b1015e2d6a339c0f5009118de333839304c907b614a87ca811b02340f6462386b6163c38884370d5a22f2209c011003a42821d1c8c7100609543398728827f192431b862309b21e8c0798d111a56363c15b83a304de3eec6448413027e20421d1c6490c6e1364622865f1b3235cc3d18d2b09861cf43c6861d06ee35041d18d968f1b03cc6c78d730916123c6ac881119111cf6324863709b2311432f8d991ae61e8c69582b701e6363c261878d0c3a1224245873d1ab11e361bb81171a811cf6324864508663eec23046239a221e345f98caf10463fc43d18d990e7a40cc3114caf81e6363c3d18d2b1ae61924322863f082e103425b84591ab2122c5b68b5b17de0a4c14a87931f623fda5f9cd730f1e1e2426486a3056e32ba411c41d0f1a1e8c0798417081a2fcc41187fe97e71e8c6958d7301e61924322863f08c210cc24484bd102232bc7fb84c9052a2d6a3c6c0f31b1e1e8c695826904de32243ff8413083a04fc0e444138c92191423080f31b1e35cc31f84b71ab21e4c5f9413f84d21ffc324864508c208ac31f9065082604fc2a986df0f1a365a209c413081a046c85e810f06391fae03287eaa14f199c7e74bf98e422fe284ec38d05fd425e1998178a107018404f4ea98c8a104c7545051a0a2209283ac44b08553ede7db8fbc8f93017c0ee80a08f1b1e343c486450c6e1f22837c1dd20d7042c0a75063906219da82fc06d09090236018866d011941360378264a08701bc1334d478cda2d8a65bc063094e120a5fec2b71f7519c63c7878b0ce12fce2458bf08ce319c43398bfc97e31e3c3c58bf10cde2fca618c27b044d30a603d8d4696af090c0264a5584260e840408d468fff090c11340f381e6295461884c30ffe12cc85347ff9a5632243ff8b57052a1e3c3c5885d0f4232dc7d347ff8ffe35cc6958c291fc5295632b8a54996f09a465b503f850612e281ac4210d7e19525adc05b16b51f0e1c987c296b72d6c2375033881a10147e24a55a0661e3c3c58a54a0671ffc3c7878b0c9218fc25c8684a05b1ae45eec6570ca91b46368878b0f122f743908bdaa0571e3c3c48417080a0aec26a869c8fff1ffc6cc87a98f52365a3ffc65b0f1e1e2c34290210ffe196c5ab82950f1e1e242548c890d3a135400b80531b2e344465783a3004635041bb90259fba095a810c7a31a551ffe3ff8d58a0371974141806104c5405608d8520a0031ab43f44fff8b6214327f1c05b08dd3f3e035839304cd230602888c09137014444d4fcb871a099a7e3c5b111653f1608b83949f77090c11841c1838200327d6c65920fd3ea632d80630952120a7d3c05304a51fde02983770fed2d5e3c7878916ad3aa60b6819c9b87196c2414da186c61c6a6cdc6c5021a0c3417e4d7f876a0a4a653cca5194e19326b2c6c30b862f926afc0db01aa0b540834d17852a22d267ec3d9068533ee113822904d20c041a44cf599ea33cc20d4cf784060acc06d4ce78b2e068266ece990022372a66dc48b085a11c429185a70a3d334e7ee8254917722ec11548c3803a230a65ec5c302322f82659c241064a08ca64bc2d9052532463618654991b1acc204876484bf108412f4c858cbe1b0c210865498ff108484e4c7b875e0b4420d4c71990a320c20d4c6d8cbe0ad481246e58d6e1b9439f4c698a4a1b62617cc2f05c210cc630c4f90d6531762b8817a98b314947544c4f843a190410d86470a9e052a4f3c6c50616279a624c0051f66305261ec59d033930ee2648e8c9873215c2384c35861e0bea617d03f05c20b741134c27862208a260dc10b1d51306600c852f1829305e137808496b72d6c42e47cb8f9608d260ac48b0859304614a8256981f0bb4606cfc30f312ffe1d987648fdf046c17e434984aa1fbc175434586920ffc1a24bed8b4e147c2918beb966610b25f3c4fd0b3211625f2c1190a3d2f8e29e906097c31b0c2904bd181ee026a459c8b30a192f3e59984289797078c0e14bc1803a00443cc4bb588e6402c2854b83868608ba5bcc65f11212dde0e2821b03ca19325bac5290a112d8680584728f731ee44224b5b8f42094a5acc35b0fe11f7e3ef829896ab007c6e14b538fea0fea5a8c4890a4641825a6cfb508dd)))) (q (q (q (ReplayFast.packedGroup 6 0x154631447988f211d40278d2909aa11e423d91190b4e44d455081bf20860aac637805119392a86027913517e244c428186470c72087c10c821b043a070c1b88aa118c6326c2b98c6b0ac23f248818c6f227202a41558b0a9937086410e8c9a9543013c10d821903860dc489a8bf1226208745508c9b99360c7c0bc4c9b809e086c10c81c306e244d45f89131043a44ea550c0510a06191c31c8573193615848948fc8946f086c10e8a3702462a827d4cc6700a23262694c21f0436027223cc21f0432013c06a84790c9610546948cad00a2321c7d486b31a1e0aac3504d29995a015c6944479843e086c027866908f2449c04e9135a26a31cc02b8c62a2773f242ad817aa273087c10c821d014e05848814ca78c8e18e43258641194e015c6904bd580062f5289bc7450f3944d60298051193d44a610f821904360874894513384320874088833f02f144c663a912d80a23282894cbf300e6440a893c21f0432035288cd1190b824464894912f00a2448410f804f0432449c5bb8d0ca257087c10c82b109aa03625f8c11717e144a610f821b1fd6449e88c821f0432086c027912b224e44a4029912d225f10442058415080617046385129a2524462896c09d08ea0352895d11900ae44a62e08d24a24f4464890c5c11955446688c9121224b449402d8059193d449669180571951448688c912100aa01646319123843e086c7f55121a232087c10d8ca900a23fac63e5119a242446c88c805b04be349288cc25f1add340e88c8d02a237447488d5121843e013c10c911f8562034a88ec05b00a631f288dcc7300aa348a681c411081610542018d02a233016c68541f781ce07dc5e6cbcd0fc5445e30183cf03f144561d28750a227135406a51118432086c0e140cb89ea032a887c36506ba08ca886c64f075e0ecc345510b851e08aa884c08d06f60d0a883c06503fa1f9408881c3220b178c1f55103937a055c4c84ea9804613247548796a2030d74114457b859e13b421b45778af618cc2bb50ff8842107c30784d90c8615c287ec41d0c96191c22c5067883e419a845c35f211543ee30c820ca1f30a34143808ca1ef0a14145808ca1eb14247ebcfd7085543ce332902e86b30d6437750f18cc243be26a8482a1db0ce411a50eb8ac21422874c52302952d5e12187ff1f76234c11482b516ae00c2098c18502612d5e5ab90e786c208ca5abc04708322d5a872c4f5020d42ce579835d216511de13d8476a16f13cc349826304ea09f4359447784c6099423b90b681970b54065810297ab14945ea50e38cd20f841eb9042886b167c2cd8434a1c30f743be50df8d3a1a9486ec2d70d65436e30380f30b26164421a50d9a0c2121421985990c12177427880f2880b181c20250d589f6041a869c48d0851432613e868aa16f09ec61890b7219208aa868c7450db12ed62d88bb4a197099413182270456430c1d390caa1930e9c86450cf8cc6098a865c3d321930b4c04650c78bda0faa862c5e907d5430e1158365044d43061248226a17b092411450b784f630c41b2822aa14316442bc509781be00ea844c243206541ee15b8234a0bf11447b1504d8bca03ca819c227075e08a2815c06f090512fe1d3822a897712fc31e84baa04300fc0d050178e061c243ddc5950e391ebe3d787baa023061401e500b8b623ec26ccc0670552198c6cc81f2a0130aac1314ff78cc609927f8c6630d4910162c984049f6311cc7d3d00b0a190e061c082649d53215c8554dc38bbe12e26cbc2311b2e099a6ccc2311b2f098c1e88d9386be34aa6c7c2671a56098a6b9c3db02ee3566309820c9a8f185c30c86a49a8319a48264d2b85b20ea40464c7b8a5e10aa5edc21f043a2f6a5fcc219043a425a5f8c21904360e340e14bdb8486011a5ecc21f04322dda5ebc21b043a043480b4bd5966610b25bbc2a901a52da62a78fe50aa12d9e02b879e96cb2744650805104f631d2599cfd70a1529b61ca81c293a30ac410f821901a5272610f8219043a29b44c880b1145522e6363851c87eb0ecc33e83f520c122ae155823490771a7c35288b904611ea636282fc8f4701a4332848486c70d8c38e47938b2a1c6a3c7c1150ada1afc28e478b86da1c723c4c1210b0a062a36fc16f03391b461aa86cf0e1d075603d81d48ce318441ee86ff0ef919be2528dc28c9b0edc34187628c93168c1b781a08c8b191403d808113911916551807d134118fe2c985a102f917e62d1819c8a2f09bc60b88ab1f4d14562d1871c88fb12cc219447780c2098c1e9826488c7028404e82db0209106e0a7814b06ce4042018c03118f5105e0188b76881b00c44e844058062118a179c03120f504fe018883a827700c484440f380621932046c41b006304fc3d4803081172ccc2154031a04200c46cc83771a8234ac3608d96806303cc6c790211a56193c3c787890d3e0a546cc813f00620944400880511261d2c04586790e5212246ac408b8f46105c20680f30062145c149813f00c634ac327878f0f121a7c8158d99083e192432284050e8a17e41ca808b011a1c84179845908ee1e4c1218b57001a08cc114813b1d5111de5ec866d17a9022e09f8d2b0c9e1e8c3c787890d3e40ac04584d51b32192432284df094e116423e87930da22f5a018c13f1a56193c3d1878f0f121a7c815808b09aa3664324864504d2) (ReplayFast.packedGroup 6 0x3fc608d82fa9f9717742f28484807b060c01e46a982321482234c4690a15155e1c686a88aab155c31d85549f5f1c9436c438184fe0e02754c2950d49367e0a49019029d366629285271cc1365e13b829f04c533fe436850a99f3085c8bb48198f022062678c21520b933661e8910899770164754451780a6145a3b4c2110ed129562ec8a54882f017c20b4c17842a45725abcbdb16ad2fe620e90da97e3365c11a4bd9a1b2120a5bdc053182d03ae1d280ea8da313bc3684b7786be4402550c4a51541230600788c083ab17640ea478986a61e225b2c2a704612d660278b6483b31e0c0ec45878dc2161a2c1c36d0b052d3e2ed9114827b167409e4b498cb645325a3c54d20c92d063639014967f04248514b3d80c644c236fc3610dbd2ce66cc907a963f019c5ec4b1d82262fe258dc06716ed2c4635e8ff4955f0aac7f84a8b80d63f2a3bfc4210efd20be1ec882e8e9319a43a44a89876a4542371c59b0dc528fe033914a94630f8c89d4a2f87c643ea50fc06b17e122fe2cf878a8a2b0dbc28a4435883a10d231bc06b0c6d22e608d88b88bf30dbc2fc464d8bd6193245bc6692085217e3638fae8fdf1b1c3f747f1883e40123c3c36b033913d627a81028e9301bc2424735876e1be62f387628703199c1c046d189e210ca367c401081e0d0234dcb7b155e048451f4695854608d2317c33f046917d635d86ea8b0f0ecc1b487610c761c722c2c2d10575160e2cd871c886f0a3c11342c3858610da1adc2d307b208b415d43558b0a45b432386390432086c205864108061cd43be86b50d7e1be437d86c10de21d841ca806b038a042c2a9835b0b06161c2ed83548b0f190432385530432161c59d85f31671161e10c821d0d9a367c6c38cd90b5e048c5164583843208740bf8a3116922c745a78b3f02ba1414678435b8c82191c2a98219043a05fc58f8b4119e233e42948cba86ab1e1431c840322da1cd43be86c10816104435a821b04320e5403581c502160c7432086bf0c8e154c37d86f90b0a087c107821d06aa1a542c389bf145a13842c7905106b50d561d28785043e0864107821d0d1e1a6c2fa862f130228ac50e8a1b143e0b3c276858306aa0f1c3f84695843208745138b1102421b3c66c462f874a1e1410f8219041e163c1ad88b7117e3fb444680e709da04844d845878c72100c8b687350efa1b0420584110d6a086c10c839500d60714085831d0c821afc32385530df2193c2c284c30b0e1a8412c822a8b0f1e1410f8219041e192c20a869104c61acc340866b0c5e163c1ad88b7117e2eec446885f09c226c21adc35b0b1e161c3688b128c5f1e1410f8219041e08744c08a2b144a160c23391768beb086410e817f167a28bc5a38b1b0d9a057467c4585a2da086410d8a970c5e086410d874915122a742e68a910bea192c20a91650436087c10c8997059e16145448a9d0f062a44270820f111a229c21b462f8432086c54b916d12261a3c54c86950caa1e1c10c821b0e922a2454e85cd0b0a08744ff821f132e18e410784030e6a1df435a86f90df62a54545817f0be6057467c862f0e8a33fa544c40b0c821cbc3b147498432086c10f89970e9213b4270916115311d2610c821b12262a2454e85cd0f0619ac2c2821f132e18e410784030cae1d243478a990c5e17cc54a8b590efa1cd432a4b598432086c48986570df219523a4c2190436244c5448a9d0b9a1e0c3358585043e265c1078a910bea1d248bc4a898e5e45ea3a4c21b04322a4432b821d13fe087c4cb89130c72083c20186911512036416080b31882195439a877d22f645d465c86fb0de22a7465a87490e8e2a2c54d83c716b145ee205864122ea1d828bcc62f15312fd65fa818ca0bb163c1ad905c8a6b213429a517789ce01ec40e8837093545d631c84030efa2e0632b80e2966f1dbc3a0445988b201224fac21f04322cdc4fa80af170145ce26a8c9aa2e31354243462f859e13b43174b598b1e2d628b7c65b00c612a42424ac980f22b228b6c2190436071a8b5c64b0c82107c20e84b6a2d301a426a91269f4f3e9c2384b4b8432102c3258641082a12f41498af8963f086410e8a33163e05745a55001a002039a8b3c05d224d45963598a98a2c70a5406945858436086410e89ff0b0a163c54a86f5153545863478a908deb191c20886f50e35457e2b0850c909f20942b1c84f0ac545763c2835b0b1e4144388515b8c961054359413d827a06728acc33521591eee3b787030f763fd28abc11706f60bf2546c213042e08444cb80411519338e3038572997f009465f810919c545561b381450b3a06828a9c6630d41161e2c386cd0e1d40ae334902aa2a3026486346e386d21b8c38e514f85b6041a2a3c59d0a9d150e2a1854701e545362528484a297198c1588266a2930cfc83d514789ca13d428086a2a28b1af432c8740a287121427784869893016c62451418cb21adc3ab873ea27f177c25e4fb780a609bc2478fb687eb0a3c88584b30d120fd4345513d8a7e418289dc6190ef944e6156829d011944c625384809b270f441158d9304514466293850aa14714dc2b3851a993719842434aa18cde182424244798c8218e488c850308f2171c5508c9b1f9f199c1588fce9a07045c8514c9b809e087c10c80d3056e340a550c479224a448c23dc47b00a2016463e447b9952)) (q (ReplayFast.packedGroup 6 0x208441487cd10d21584181855f0db21b5c17581350e4a1c8c3a38c1702ae10ec409455f8a4e0c0c45187d313ae157c40f88170fa2210c4148137026a10ac36b85d909c6305a43fce99182a158443f8e59022e195c3308ebf183647ba72cc87f182a0ddc2b086570cc239647308807103e0bb418f823520f60a5412b805700b647ea730d18500b6478272ccea723fa306e2458fc690ff305460d8025022e002c00386551d861ad476091cd10fe21c424491f70f3e396402d90ef23dd306e60a83770016195460d85251fea467440f805705da0c7c8f3907b2321306e60d86b52475306e2b08007183648cc7e991850a1a015c02d85a71cc245c47655233900e207c176831f046a41ec14a8e6100ae095a60ad1dd0cc630525b2cb650119305674c811702a648cc8ee8c15001648f432a88ab05561bec41d523d982a002c003900318363a9c43f9219092e48de0858e0ea46748cc91e9009800e22ac155826704620e244f14c15982a47740039008982b48dc085924696672ccc60a525da43e37ea92dc66101c5496626a887ca0ab41547f750038d6a400a92bc6b524233f0c3a582eb24221ca2679ccf321963c0a8bec69704690a0632e828106fe09928b7c28f1fc912a68b784a9051e45f292ac2df02093afe0858ebe96bf008402c879a946f28dc5af487d8a4e006424184870912169c43e52538eae1bb243ec87d223149462468e28a49f0444783524d80421e7a925c65d01c5402632b827d2011382e0298e0aa4933d2c0298e44915b004c45650cb8cba432a923ccc12195491602d8377181d490e2d8805b16c24462920c05b08e5432e003827d219548fe35e90289d3b045c74e4e59822e042c72c523d82163ad291dc10b1da948e63308f2ea46f042c74d4eb782163ada730c10b1cc13ab60858eaca46b1f844734ec3822e3b0a919c10b1d5548069008e1a9cc704447314edf82223b7a74ec10b1d39487e5ed921ea463016c02c8e6c8fa7149c3e9522f80b20154702507f8cbe41fa5f8c2ab0cc62fc2916c0cf11cd48ae0858ed69d87042c7615229822e3d92913c0172401486e3609002a433486490d52258cce099a3e9c3030fa5488e0858ccea443198c13347358dd61cd437450138cca404a90fd0891f76090c3ff823304520b441ec910f0119434618190d0a43b443c018521b8cc611da808c01d2021486613d9188a42f0c64115521590ba3ef2909c00b20d948463a1921099231994648521186021bb2907c48b187133c63c28cf0a41b099c905c37105d948261d3831c9fd33fa433b44b5895e12d2903c7730e7548162e2916e88d3000c4218fd308d210b261ccc390859480e2e284849d83042c7604cf98bb233e25acc00718ea2d648c45201892e01445f551ffa0c610b289dc16105d91f4e00c8881085a21143e98821227547f60858ea0a3f7042c72e51f987b20aea765c10b1d9547de0108b66a3eb042c75e51f38a52142a8f8c0190a5e2faa43fc56110fd47be08b810b1d7547b61818c0ca3d7132423951e982163a7a753c10b1d4d479e0858ea48d4f1a9c7f951e58fb20a628eac11923a9478e0888efc9d33042c74c51e182163b2274bc1191f09213608c8e968a67213429951df8216046476751dd82163aca754c76f1d51476e02a8beaa3b3149422351d784de09523dcc7b9010d3a5e08581111d2d47560888f00a3a7112c02651d182223bda80ac527088e1e7c80a51cf822e3af28e6c52521d543d60858ec6888f111c22090f4a3970ed413251c9808e106402647c7947e0ac426a87c69da7149c2928ed2905b20b446c51c785ba1aca8e2c02317d5236e3f088da9d33044474c51c38a5243aa7fac5251fe947060888eeea37f01445e751bd8a4e40528ddc7bd017519ce2cc859d0ce5371e00f80251b8d46e62e28486a36f007c6eb4dc5803e37128dac80704a946ce14a862e9cdf008c73751af822246ba8d8c0f5013546be26a8e68a35b0cac11a4dc5804a37128d5c33f046546a61818134a34f001c23a81b701a931ee008845118f54176228852520b94696228852720bb4174215438f871e09928d1c52919fd1e1e3c3804aa34346640235063a0c620fa8cfc2d501194676012886d21d530e661c883ea3370cd47485199833606742d0804aa32f16442a851958c6218ec2b9519384ee099283bc08d20ee191c2b944b5896a03ca8c8c10b1cbd463e0ee814aa31b18f42f2846293ab026c4ea80a0a3170da438e51898436087c04d515d87620ebc8ae840907620ebc082809aa30f16442ac5185804a1e6a8c1c335045d44de2d891369faf43ac00984511fad46063a28728a2ff0f64018517d835a0282606cc0d05d545ee2288bcea2f30cec8bbc2b5046945d63219165896e118a8b0c3e10e05457605084fb013545461e8808ca29b0f448a5c3d3046944ee174815d026944c631886330ab1445631e86430ab12c3e3b7873894832e2c58781591481287650e8b1502ae2922884c361033928760b0815d1439436628e90d90a4144061ef820ca1f7087410d8148a1b70b5408250d98bba15622b2c56501e5428e220879a8703078c046429180c20e02144c29105120232821c11b2085232646486d8a0bb21047e890ea9fb73f6c0b34ff590863f4c7fa5051821a410e19a82faa0330cd408b82faa02b0064802c871108a3fd6284843f0855) (ReplayFast.packedGroup 6 0x2a2c82c803104c9168e1ed820d0a0306d451f404b86c2084c108804b0b3a06740b691e10b46244c85842e38a020b8a2d1c5e90b46018407f8093001a04ec32882648b470fac03583ab001a194479444dd842e08442f685e3136e26fc178c4250a0a3542025c213042e084402589bb152624c4178806b06c200340b6819d0c76190c1f581ab219a0ff420483b504c20d04154810285e308440258217137600fc618404b80960d840358281011e4194020804523c205b48cc428188422f12047c08f1aa233342978d84811f023c66385291ac1023e292852719ad012e8e8836104260844025828107fa137448985a3001a05b42fc808f05e20ecc3d283428b47084c1088a93151e2a342128217132e1024037806100ce1c3c6a68c7702060ebc1d9848f0a021a346ad44dd85020ec41dc86ed0dde1ad42d18da08503083c14084dd0dd61c3c1f585ef00d6407c376470f8426085c10891cb132d1bae10782810426084403086eb12260032375c361041e012c387808d07b204ec375470f84ee03fc84146cf8ca23a9a26ec20f05020d841098217042213740468ff907b20f7437586cf132e244c01f86fd228e089a375c06104f60982367d10500d6073226ec275054f091c113428186c2001c0b6819d0bf218ec04782f11102432c1a286cf06821ad47fc83d90dce48943b1408f800e1bac2fa864f0d6a0d141a182a70712099a025d1d10d960d8431583f907ee084c108802723c605b40ce85f90c76190c025803f011e2a1454d84dd0e1d023e04a90c705021302025d1d1011e478c0b685f90016001c10982170422265c0258a8923ce0bc441781ab04c1479e37585f50c9e20bc13151e38426085c10891e300c20034489809511d9478e12d8213042212ec32e91e109f612e42f685eb12261bf427282e30d0d478610b821111da42c2047c361042e08442258041008a13dc54688ed233217b40b6800d04b6023c25c51d186c210748328041008a46640b690b0a39f077c0a450b78d760c3c85b47d7876a023416c87d6a39b0b646bf51cb807e08a23ebc2db008d1f4e3eb87d2a3830f6c0e651b980c63f328d7c2ef02362d048c98147038e072c0328d72a2ff0ec41f551518762431289dc053002a1e527fcc35d22a13fa689d90a491a30a84468438f86ba0e3c8bf8ff894830ad487647d59fd2094a0b1c2e90faa058a50ec6bb05f90abe50e8a40828b05140ce429f855e0a7a8d2d18723271b1c08d851ea19319748645191861e08928b8c11b0ada0cdc0c04f338d820cd438447ab85621eaa794c06b2396070a62ccc591e4a3ca42948e9e98b33ccc62c8ea29e6714bc2938f32a1e70d9c0bc4ff18d8e3fc2877c38d00d60982866c06b21750b8e1718102a16f364c17e50898d72147a16bc3d905ae023209ac185002204d21dbc6890d0a0edc2f38760961f197c587504d8bba164430380f2880b1014832504380aa1234238503d83ba0272809c48b1e2d0dbe2d1836f0e3540461ca83d50389101683084050a3d3fd683284330b2241327e3c1c30c1a072a7d9c4a708653d0e20f90cc9dbf450c2f684c0903317f440c4ecb803246923b4c7810ed11f2e03087ca9923107c6484ec3883e43ca760c41f20253afe00890108f8f19843e340eb8f0603aa60ac06718293a9e03091929d331afc821438f8cce0e3a6cbc0611b2d2a8632d8aa093af01b44eb487f80da21fa140c06b0501398e10e821b02963302730c1dd0385278e2d381cc8d57019c00686510d5609cc0f98c1507a2278a12dc41f04b539663528b39a16e1a7a14fc29f01192c7e58f8b388e731d5c39c4cf3855622da60ac2a9163e46b460a447780c211da62fc0612431306e0338264982b09cc15488131b1d2d963a1879c90fb107c62f425190fa09449274b338eae40f2254c0070951228e18990bc84a3094400c88a2910342245ed82430ffe09d45b2443ba39e04348fa425190fa158412880071146149c440919d0912275c7c5848b00b610ea4ebc6652405228e43e923a90ff19948dc487d801641b412847d184fa18da128c2510fa2044478447d184a21f4400c91a524ba3cf23e8c251245510ae4018fc3111d094612880130032479c90f810b1b7d094608b842b23a221f41bb842b10fe46f445187a110420bac1768301063e1f44115826904a20a5411a8ede8fa319843e8487d8fa210ac33191c08fa3044443e87d1085621fc77e88a3a37a016c92184450f3d21f63e8842b10fe149c00391bd10fa111c5b391ae8fa3275c21591c1085621fc29388a30fa2478a4ebc42b238221fc215800710fa149c8de84471042228c088800709aa275c45582ab063e48324ebc0071cc6486490048a3822233ca215c87f0a4e10ac451802521d621c43cf89d700b6198491449d7914610ac43f8527022e19844eb87d10cc63cfa4ebc6570cc63d0a451c42b10fe149c875919d10d621c4401882111460ddc02d82ed05d60c7c180822b04d2094414a82352471228e29388a30fa2469433089d7243e37b24ebc6631e21228e32b86631ea9205e114822b048243da409c33b056608d23e9c211042a058a3e8c5b1166510ae43f81170856469478e8747a43e378a2afc88b0cf110ee7ac8d9521963e72215c87f00164694215865508761ad479d921f1bf110ee79c921f1bed10ae29390eb10ce3ecc215844d10e2))) (q (q (ReplayFast.packedGroup 6 0x85c4bf80c70682090c1c64095812a068c04a83db02720ec4107835d011a058c0d2809905b6012c0d381410489058e0a080950762085410b804b034e0f6c107835d011a091c3eb81f2827307a4579809507b604e40b181a703fa06c20b1c1e902820254025824d042a058c20483ab23f206941114163812a04e40f4814107b6012c10a820f034e02340d2816303560b54123c2d3008d04e60f4814102720254025840f06be47240d38047018e0304122c2150447058c0d5c1ab001907ce4c28983049e26220f4c141012a0f6c1078b770fad050609c809507b6083c1b0816f0346069c0a081b103d20ed4046824505a21f120f4c139012a05041ed836102de068c0d38af3036105060a081e90dbd06c682d8340827302541ed820f02720d840d880ff070106c604a8139034605bc1b083db0096083c10b81b1041a069c0f181dd1f5623cc046919905b20b4c477824f11e106c604a813902de18cc0ee91088273025410a8217027203d402e88e9113d04e604a83db041e04e407f83810272024c1ae85a28357240c127890482c7241c0064139812a0f6c025824d042a083c10b81f3008e260c1ad8985049e069c4c44095842a02541088217130204e40498a1901fe03d40f189010096093410781ab1442093c50d83d9013242cc15d4139842e084410a809513022404025824d041e2ddc09c8a19076a0e6c16d808d02760f745108a3502c608a48e98a23083242340328c7f215228b458181170e4e0fac863831d0bd241848a08a291ad2362c2938cde82c708541088095009609345bb8217130204e450c82db041e0ed404683dd146a04ec5108099073624041108243211a28b439381b102c612748a341b19106346a0b1c345228a346a09cc211042a0254480804b049a058c0d58a2102720de20b1c26900962ddc10b8211042a02544c08901041e088c1d880991436093c0d58a2082730d6c846849d2152045c4174095812a1c3c04a814104520fcc31380950282084410b89b102c6270c0a189bb0da60fdc08e8307206223543aa866b11da0774025824d048e06ac6bf81391359058e04a814107d2085c1088163036226b404a8143137605040ee804b049a26d4832822905b2090c6bf86830d1a26da0d8c2170422058c47681ab027309a410b8095042205040c88139009626cc12789af10e6088a0b1c70f012902661ec919e812b026401f8229013200fc04a8361009609341d8917f03d218f40ce820f044e0e6c2f190f907a2441a04cc09503a20d840258217042226f404c89af02c60ed41d583b9076226cc0d8859d033a084410b88ed049a127414d41b18422085c4d889c311da189c1f989bb0da642344df8725036220b43a841b18c4e188439285050b65058e1ec8211042e26f410783eb218e441416b808d0bd217bc4db89bf13820b444dd8519138619b42f64099812a07441b0804b042e08440d883eb0c7606740b68163136a011404c416387d617a4863844b0862058a0d8c3b5075626b412789b282c7084410b89bd07d644142f489bb0a36137204cc211042e07444de88ed06c2189c1f98621035646644d9816d049e2c144d6806d03620ed454489bf07d626dc2f485ef1376146c4e185050e4a32046b685b3091e20d44678752812b0d840e8809905e2017c0258217042202544768b0519ca06ac08b9199136620bc12789ae812b0d840e8809905e2078c025820f042203d402080ff012a04ec04683d902c624ac127892882c7084402588810f4a0d8418f816310561674672819c82c7017c2918425086233940068117042a08446748cc7194634dc02b80210fa604bc0b142f180be085c10889ad124e2bfc020809519ca097c0068af715f206b409e8b0115fa10c41784281884a354204cc05f03a20d8410b82110132024c4db88ed137a33940ce85a10b3a26d421882811376109467485611aa12c1610b821111da0032498c931001922e6496800c91032c841278b0490572c941278b088f8b0e3482c8231068d1e96583824f16451c3e01f814104511bae495800c8a3322e428d85190d7e1f12346c4251a0d17b634685051b01178e04984e486f3093c50d429b86b6088a025cd2700d6012a0d7c5e30205012e0d78213042a012c14d88ff001906be14d81af0096349c1f983ed0c42085410981b502ea06dc5038a130a0228bc50b872706f220ac470876a8bc70b54351429b8bda06bc0258d27041e069c0d1829b01263fda14dc3db0bc60b540638419001a0134328835f053517b669381af0bda069c7fb45ed835e0f6c025820f03e7011c1af87d6835f012c0f98211042a084c0d789fe8b470d7c11141f3842a0844025820f1a4e084c4ff8217130207cc33185a30535178e13082db076a02342d1c35d217907ce1ec83d12441012e693804b03e60f641e8806b04ce194458141f39a4e01ac0f9438d84620d0214dc26704ca0b541da808c83e7349c025810b001a012c085820f03e606441b08213042e0844328891311da178c2d181df233d07ce0c8836107b607cc106806b021618341c6800d0ca2168c14d808d03be0dfc0e545a39b1e08c21c6c10b00d60d841a08347071a41640a081ca83e70f6c0c883610b46042c0f945a38ca2042c37e404b86c2083c02583db0dbe05bc319820d0b46198c0f9c0670bc607cc60a838d0685178e1a08347071a) (ReplayFast.packedGroup 6 0x2ca40588bee8a27087c10d8c631962191428944f58d82189a044cd0f1b2a022483d823d066a189c27a40898c72192c26c8d951a1e02242db8007022e13a22dbc62b1b2a18b435f85b68c5b365431c82190436190421385c70d8213d40e2462b8c72086410d86410012002c21085c7038902263238bdb0c961184208821f0432086c2058641082a100c38f906d0cbe1dbc7f9841d001610841c086a521ba0a6c2a8824f20ee1a044aa88f5123224b44ab895d12b20224270857f0ed1189e35f86bd084d188610c821d0c42293c511816114b918863108bbf02b22c5a310c15d02ae2cb22fcc219043a2cac5de815714b117d669d8ccb060635da2f7c6390432086c32084270b8e045c2f6c0650389179e2b08d888b6f13d4006446788ce42922dac7b10f29168e3608c928a5b132464e424f849e355a28cc3910b8645b227ac009081610545ee805f052513a61fc842689bb04440e2445982ba058450d44578432086c55680af152110e63619028884f18e4205864108060e542e3916c8833019406943f98432086c205840302321e3453643f78c7219041c885c687db087c10d800701390fa602f809c8773087c10c852d13e90eae65a852f19310e6e83a8048871b18e410c821b0c8207140e183930b8d0e06323863904320874005842102f205ec19f857086fb158485243798c96190481f84b6868b1af4587432382324484897889b18ad0c1e18d90fa848b087c10c824485e3087c10e804885c7006400b8c6685af108c323821f0c96087422c4247a2da191c31c82190816192c20182468537191c10d8641043a43ec0a5831b0a9d0246048828f053645ac00682d184a235f214dc091051e45ac5e2424f88a2316a123c395022e105a122cb7d048a274c05b89b4848b087c10c84e8847b087c10c82b701a508ee00f917a8447016c0f9cfbf1fc507a612881191add074e2a2854901e50746191871083731b0417d41b585b2092a0d8c6bb186906be21a871a83571a5411a83df0119069e18785f4834b123461c41a38f9a04d20b1c163033905d63af87650b6e179c8c941738e361e4c2cd851c82db0d9c7f841638b2e167428e41458d821c0c7998595231505063609050820f0b7c083413d97021aca09cc5910bce03ca07ec7050ef903ee85a831c819717f4391876b11ba1d42061c4330aa1025627784b9097617ac34340898bb217544af404d86fa1ea2025c81d107216d2020c04b07b601341b0816f008202241a08117042e025410980c311d6426a061c20f007e03ec819808c81130134025816f07b601041b080c3011200fc063838c81130134025816f06c2085c109809500820224065800d0486042c8cc40cb80ca0102061c21704260254026804100960224060c11721350226475803f018e08c2025c041009a025410982170422265c4898a8d007e03d402580cb01860034454816d0426084454883d906c20d0408681d108722a52025c0c111aa08441098095004e012c0268041151a085c4cb80f501fa00fc54281391532244c1b0862d0c56189c1fc83f707e60c7c0448a91018a00340b6813d1526050422b842304a210942138a8f02c608c40a241638bf2442454d863b098219ac33e8a9d0d9a1d520a2c11d021e32fc6408cef00a61f4a0a0d0b910a1022606088e3012a084c108804d042e265c01f8a8d07da1884118808908723fbc54a86ff153d03061088213012a009c0268217132e00fc54287f9018102261b08439152a05cc2cb85790aee0d1c1a2860707a2464c0a287ee8083013404a8213042e084401380890082265c546803f05c62a1454c813981821fe4450880a81830fe41fb823c80830224026809500960fe41fb83ed0c42084c10b802707b605bc1068a2f0c6a18cc30686df0216030402089a111d626ac4d48045001a26640dc899f0e4e1dac11d904511cd0306026816f07b6083430b8635145e02240a0804d02de0f6c1068d730c2e02541098217134e10e44d140418082040c272891905aa2a8c0068aa9049e06e45634089809a022406083db02de185c10640c1812a0134546843f0181022604480c18426084404a804d01822a540e882110426244c0ed40c187b605bc6b9820d123e18cc0ed86de8113013404a82130422022454684391521022602680950426085c1ed816f041a18cc36f81db11d6246c02084391231013604a82150426085c10889ff12fe0f6c0608d73142202241068a2f0c6a183430b8a13141a058c0268a01012e282c0e9846719da158412f8d6c809b085404a8213042227fc06083db0112012c6b98a11145e083431a861702c6017c3068a13142e18cc47f824d0c4e0fb43108269014204e4501800d036a281c393876b11c220e42d98505141e0d6c85f804c82730854109821113fe23fc1278139140d058e1098215042e25fc0a0c2e3035d022604a80c10426085410889ff1ae6284410b897f11fe05d4006814114020b6c04484f50832283421c8a0882830854109809511fe08444ff817500960304006821712fe058c27f81a302060b540a041a38426085404a88ff19c9058e10a8213012a23fc10889ff02ea012c060800d049a01341ad81419406093c0dc8a068183084c10a8095042227fc0fe80c0827306d400640c196ee02541098215042227fc10b897f018223fc85d8213042a025410889ff07b6)) (q (ReplayFast.packedGroup 6 0x1a5c085831d1142358c6908d6b1aa633241bb8529113d22861288d871b1a349491183770a5e227e1818b8e884f102c201839508221054450866d084e0fb40858697113e31c41288c78913f19043238551113e005c00a8cc8913f001c10f8219222645b423c87d7113e09a446682511b1a34941bb9185236923363eb8d211ad632941bb802119a5227e8b684790b4e1f5c44f8d211ad632941bb80210f32495c6b3489fa2da11e42d387d704a232ac6c68d25004247dc1bb8799119a1ca444f92110e86360c327868a8d2f1a5c69c48a18816100c1ca916d08f2169c3eb8219043604640e187510e4e017c04488a111ce23a469c8d1f1a76328424680211f7e3ef2474c08922da11e42d387d711d234846918c9f091a00847e048e98fae45b42d388e91ad635ec65c848d23ee4852474c21f04360ddc4748ca5195212345b18ac913c123a61bb87d722da11e431c864b00421e6c4038257052a136422b48e7802e00547f28cc89143102c201839522da11e43eb8c6318ea31e464a8c730042228418382e291430ddc3cd88a0917b0ddc3eb8479115a2286403881f04ae414c68b8c6e913f125c1378b629103018c694480b8232202a43cc2ab219d21ce011879a90a3196420e8654906b087c10d864b0c823fac25c90c8905f089c3d480888d9b043c36647518432086c03687510389202e10c821b101520b610d821d17362b640908a62903b086410d881c9057022482b481d80ca070a405c5c100da07123fcc44b20c91fc60b590571fd602223ebc29b0822102c20a840319e91f4e35e87048f8b191c3209036805f087c10c821d136a00bc4c047a984fa089a3d3c3930b8a45b23d2c05510f11d9620f800b08420e32399c48908650bc62da803a85370bc450f829a85e30a6c178811104b51a5e1288d3c85e3044414d8219043a01ac178838c8bdb087c10c8067223d137610c821b0bd910be64a85b119050a6e21780890456044414d916d0d2e086410e817905de34fa217c29b0432086c03684dc85370a6c21781131e85162e2d390a48a0f269c4e7808113dd115e10f82190436115c2c5850716ba01e45554507815e02cc597442f8536044c58e84790b4e18e410c821b0c820874044842f0b8e340c856806500be0cdc0bd855b1af21ccc29185068e6311e42d387308a0f105420182bb1a1a32746808c6f0a0e21ac42b87308e67169c6868d0118de22cc244848d20c23422398cfbd08e6130c22b442f853608648b88b1d1a310a6e10c821d02220a6c178c73302f50a6e34b81110ea20a6c69c841d1a76022468f84790b4e087c10d864b084e12741159057194231d43d28fbd10ba1cc489f842f05e231440078af0885f1964208821b08160874217814b11220c72398c41d043e1cc46a1826f0eca272a3d2c41d0912123c6a187318cb21a2c39886548ecb11e42d38fbd10ba1e84129821919421cf40598af909be2bea3a8c5c10b8a19b214dc69702221cdc63a8d1f0b4e086410e8d3b091a3ef442c8fd102f6156c14d87338d2e15b46a4429b884634f414d8cc50a4e141a36fc6410c961cdc21184b91a76022463a8d1f0b4e086410d81c309d20dc439986df1f6e1a2c6a1473780be024610f821b2312024404e472780ca0fe2296c52d1a151a5e34b8115043208740bd856d1b29191610f821b0c8a2b3c4f2807916d51c4604480a28e1f086410d806b03891b7e20584030e6e0e52366c21b043a14fc0a54699894a10ca34bc6970dbe44cc686469782221b3436f8219043a1a5c0bc833f1cc61a6466046f5a14a1e6c2d3881f241645b2366c6cd0dbe44cc68a46df82221bd2366c1110dea1ad408882e50d9a19b434687f107191b368998d0d04320874088817902f6156c18f86df0d991bd632386390432087462e46df801241b2366c2190436070c3d381c48d3343ec2918301043208740bc817b063e156c5a14697843208740bc88bd02f51a36035866d8432086c2058403084e0e541c0c06d0385091631c821f0432192c26c869901a503ee07d8381217609122dbc48d23e10e0612280fb0c56086410d8d02848b091407d80890822087c20a821d09d241b4113824b21fa0122122c0fb011218e4208840b0c961054201824509d241b432f876f08420e04113823d20ee1364588882f0d49091607d84f50112087c10d840b0c82456419a907b0c56406432a8bdd061e1d8c04d8145048a1a5c8c140fb89ea0224004822b0caa03ec18785b7066a45f40a245b78012019432584f517ba18e426c85b68c5b190432584bd0112087c247846f10ba189c13789cb0e7a2d2a313ccc3002a1e7a2fccd77199647c46a745b78c82192c044821f0436415c25e806518de105420182bb0112327422b8d0b1a02344c264826f16d903ee004906d0c82102c27a8bdd0ec6192c044821f0436415c03282270456001c31c8219082a100c10e8427072a45b412282bb09b203ec0bd85b681f7104410d840b043a143c0a580fb0dea456c35145b78822100c1a0851d0dc61c1222bc21f0432115c2db85f9010226b405b89c68bf3087c10c821b133602dc4cb45b78432086c03e80b100f62a1a22bc51300f6115a289c21f0436273404089a2848b1ffc89984150c961acc32084bd0c8e18e410f821b09b21184219824f0a26091411685b70c8a31f463584c90bf116de10f821913ca) (q (ReplayFast.packedGroup 6 0xe4c3c681c304a232aa060cca90fae022464f80c1003a0f32136c21f043a28e403c898a81831e7c8f8885d196a3ef459985a7196245b4137837104d902f610f8219043602f45478079136d02f610f82190436020403e899681231f5c00e8c5517b6342a01ac3e9018200d405e84dd143e01b40488c7289bb0fa401a80bd143e116e10f821b0e2231ca1f4c0bd006a01c41f4845b143e348c060848d2236005c26e85a708e221741c0879e89bb045c50f84dd2326327c29187d700422faa22dca1f1a46446c69a85ef1a4a16c431343e98182005c01a80bd0fae086410d8a1f022e202c0368d25038a169c23c824d193e09ae010837c849b01a4878415b944a260403d89fe818300d405e8a1f1a4100d610f821b049a030401a8c79014622040444035818200d405e821f0432056c6a7811704d60fa4652426b8182056c126826b09ea359a135c15b0c5602f406081f3006a09aa1d5c21f0432086c57c8a8700f626b2135c7d70042014c669824f84de2f746ae415b818202f401a9169194a107c0ad81f3802a2f5c664415b8fae00840298797100609541378d671aba1b045ee40c1806a02f40ad824f0c5607cc13580c1195109ae1268089002e014c246826d04d63f8c20c885d07561e84608426b891a045c029821f0432130c13584dd01b2169c14a8809115909ae02987d704d6095c5eb88071932230c1e6cc4b17b63272136c7d70432087412a8a3915f21c4c403426b98821f5c10f8219041e0874135826d17ae326422d807913160f344db445b8fae0864107821b043a2a3c50583cd879a18040fc818716a5106610f821b13da2db403c8ad6875709343158089043e0864261861d04de106420586411962195c22d41f3849e0934044815b002e014c01a87d700420eac14a8457098635c424681f2884f086c10e8a0100f628e21d5c053002e1f5c0109024873701b4213424f817a168c01a815b00a6005c3eb839b00420eac127445b97ba1a2c35d8760849f191c3258bdb08b6093c32245a38cc2107c4378d18873732b40ad8035043e08640349163002e014c12b880707021e6a0adc0bd0736056c39b8c6300ca08f463743e980ca137406a80d30b4e130c14a8fde8737087c10d801907d22f5c633415b8fae008402b8035017a087c10d815b0736028c1d5c26919a50e6e2d18d1085c701b4241415b849a087c10d80890146321a01ac0bd0fae191c10f821d06e245b42d3847902b6046c36387ef10be0c7c3b2805f00d6202c40e862711d200d46318bd7061e0b8c63390d9191e156c29791f7150221141cd8c46806b02f41b8916d02b61fbc42f876500be046c035880b103a169c23c862711d2022400b8035091a22b442e88eb17ae0c3c1d58c3891d747dc3eb4035802e0dc40ad87ef0602217c363811b22da11e43eb8647043e086c6bd8ca900422f5c1878ccb21b235dc33891f10a5e47dc01a88b10e461b62474c089063e1b1c08d84790fae191c20a8c79194a353c5eb830f1992436400a855b23ee2a0442e8c530e622f6c8fc48ad891a3ef2313c7d71a4231cc64f8d23091a0084238885d17ae189a3b2c0bd06e2056c08d9110884f19842414381804a1f5a0add16d0c72086410d86410b8e045c1c040bd8432086c213806b017a056c1b881c30772046412888ac82b7109c035815b0eca003245bc30301c6361a0adc427017a056c0f486390c8204640df82510b8e22b645b82ab1a1907a6035821904361d240f481c4913f09446b7415b817a109c03584110432086c20584150806056c23c8055038a0fb408c883584a231c20adc0bd084e01ac44f815b00260244416415b884e227c23280bd02b6122c213806b0c5602f4048840b0c82322c649924b0ec220d20adc06b043e08640ad8b1b012232ec631489f884e02f444f831f043e086400b848d02b62c6c3eb88ad004201ac60788e8915b087c10c8b1b0fae3284176881f115a2f6c625489f843e109c10c80bd002e12340ad806b08ca0ee43eb821b113e23b40ab89b7151e01e44758af891db087c10d821d1416262c03c8a3911d7096411a48e98fae057c650924d10b9056e035829b0822100c1a0815b1a09227e03587d70432087458c8a5102aa1e5c42b889f02bf352c23882190436169c2d881c5023234f20adc7d70432087468e889f11d211c442e879f02b6057c51248e98432086c2d385b1038a0464686489f8fae086410e82ed1632294440f871382aa1e6a05ec0bd1a1101fe10f821b00fe01dc4ce43b98c72086410d864122da1c4c0e140bd884e0aac10f842704322c6c65280bd1a9e35ac315806b0c72192c26c83b9178a354a1dcc6390c82140c2d885c7077102f62138749017a0a5445b81bf04b502f621387490b4e40ac2e0912b08f201ac3eb8ca50042354c261829b0822087c10d840b082a100c83b8561214a14344348d09013a1ef41558c79017a01dc5bf4697a2563292213c4270d2e19b42058403072a45b410c821b03861d44393805f113e23a400b88cd801e22f662988a197b6342244fcc79192a31cc45e882d988e2f6c63744278d2e102c20183951a72109c8b684790b4e086c10e87510e6e34ec63a814b002e12342918c38884f34e42138d450d2e102c32384110c820c742ac8cc50a5e20b43a887371a76123463a4697884e04642058403072a191c20886410a9e) (ReplayFast.packedGroup 6 0x3f4c28585a70e1e3d0c07d402f843a086c834810b0296148c180830717ae00d4366800f083a1f5c14d86470c720864836866d0d1a1c3c0e185a706e2028c2b9824700fe093c01781590f8a2942127c21f04362b0c03a89dc848f1f5c10f8219043608740b08bf300ea440a051cc571faa3142016c035083a486c437866101f500ae123802b002a321a015c02b005a316c01a80a30d9a3342097c66110dd028e3eb829b0c8e18e42b980a3049e00be14d86390c8e15cc5ed87d70822100c5eb8341087e1882016c03518ce1b34097402b84320874017802b005a288a097c4030822102c20a8c710fae0a6c32386390ae61584097426ba00e00d2127c561199d091e323864b08c207ce5ed8d0e825f087c10c821d137a28ac015882c8257148c87540a3843e086410d89bd00ea2a52025c1171e8500d6051803510160b4402540a39e8600d2025c0350096087c10d8feb049e09ac05188cd18f1012e127826b0146012c63c801503e6332408587508097012c2d382190436018c123812b1a0634e2095c04b0b4e45b41b8826b1a42018c12780a3231209a412a88051f86191c10d8641043a0b941fc8751021633242a882eb025604940978a0e84d7087c10c804f006a09ac8898ca684d700d48918c7900a21a5a127c7d7003a22f20aacfc5038900d601a821f0436192c32081550971028e320864b006a028c25c84c10cb6107c02585a722da0dc410c821b0f36207c03681c50216045c6648d3905d6359c18180e31ac5028e02585a722da0dc410f821b0f2e200c82b826904aa3fac690404b814631e40258d53006a087c10d880b02ab055482b40a38096354c01a864b0c8201c440584b8809719043258035014601c425c806d0c82192c01a80a300e212e4281829b0c8e18e410f8219009615cc46680d50fae158410f821b08ea07a4576807313f1012e05188cd194a012c05180510fae00842818219043645b40e283710216045c127826b1a71028e01a8c790146055410f821b20ad05561bc8088814731e410c821b00c6028c0e28c790146107c281815503b6093e10d8219152e087451686470c8233242a88123167505561278c53043a087c02380a30a06191c10d8641021633242a88155132626a409189f682ab018c1278c532312055465280a3043e086c20a8403043a02bc7f58bdb04420aec34d426b8f36207c7f4424f8fae05546528021014645b41b886470c72087c10c864b043a105c0858117199234e40088185145a264c0538bc11f863fa20aac0a322da0dc420f85030fae0a6c3238639043208742b9856114ee2d140ab8bc91f9234e417a8faa8147028c20f88a118a600440ed8cc881832c2c0ab8a3c814700d423a804b22ce3292025c47904d61f5a01ac03513ae012a040c0811305024610f821b043a09b4500807d12fd012e01a80910d8a012c6a787d70432086c6818a1f07220024027805f00ca3484044916d18f232940f9802123ee1e6c42e88070e620a5412782528123012c01a80a30112024400588231acd028e0258d4f014631e41f480bd0756348402a8d39006a1f5c10f80c11ac6239c5998d5d091e09b44e5815702aa056439e86f5194a1c9c6a940c1809634e401a86470436190410e86cb018241a46648559060628da060c6cb0822102c180831d0182170c8b6837106910fa602583ab1a4200d4208840b04de3574599822b063a03041e6c42108710eae31b8034814700d410f821b07da028c04880888097012c00b8013075620b410f821b0146027403080888757275c01a404b806a275c02542d78ac207a601290a48097012c01a84110432086c2058415080607a403580910f1a0fb441a41e983d2012c208821f0436102c20a84030112116c051911d18fa319c16b8c7107561e7c8de43ab843e086c05187d7003a20b216bc7d7043e086c05180350c8e0864320878d1aca0194291855918c62ccc01082d683d3012c01a87d7043e086c10e810b0122022422d80a3223a31f40f4806520d2052c63183010a4600841d585190b8631d48b6837118190eae10f821b014600d40608b3305af312464541e9843600d410c878d1fca0302048c219043607a2025c0350432086c0258091021607a6035878d07190246025810b0fae022405e809104da05540f4821b043a43a45f540918112012c0f48035043608742468497012235d459980c10a32170c69d916d20d20dc41808c0c8183042c627404b83d200d438f87d70c8e083c32080c1091a125c24884951886332c6ba82d70112024405e8b330f3e15646bb88711aca14bc6b78509223217fc2ae804a85af086410d806b0f1a227c1c641e980e211e402a81e92235030601a87d7018217b4044826d017a05540ac81570f3e21742f68219043601943c68d0305ae094437a86df03890b5e89384c31a4a3f8c6b740bd817a0eaa136c21b043a09b450540c1806a03041e682d719961f5c0108089198623ac42e8456879b1f5c01a80c1004247c43cf885d079a02241f48b331a5e115c2fc43e981121f5c0108797100600143d983e91a4635d4137825316f602bc1d543e981121f5c010879f10ba0fa469684579fc63ef426185a708ae45b414a837120490fa63eb802100e2132431643cd806a030416bc219043601ac31b83930f1a09a40e1889b04a20b5c62b40c18432086c64c80c100d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56c0aa8d890fae287c33480250536086410d80910b4e40240e2415b8f4e287c405802b0fae0094054879f10921e6c44b881f006a191c10c821b0c82056c2b080910b4e07143fd810b0986154c3fc844882b734f46c18d8d1b0e1d142af82ea82ab1074071412b806a00b4252880b00561f5c01280a90f3e21c43cd8807190e086410d8bdb0256055408b81c50b4e457c0548d8323ae34920aac0a9006a10742058403072a19948178d3323ae3672095c80b0fae0094643802d043e086410d821d22da070c2d391a70122448462b82d101be2622072c15f1a7502fe45b82ea80fb02a4015858b018100b63eb807d025600940aa802d012244ba016c02d00fa01ac10f821918fa03941c680bf18c62c6c63740e580fa31f43eb8025005a01ac08c89d101ca318a0aac7d70256009403e802d00d6086410d81c502320244641412b80fa00b403582190436169c0e381c50e920e4c08c842f18f901f601685ed00f902463eb8561015207ca03ec07d015200ac3eb8381012232ac1be82190436169c0e38749072632a42d88cb881230e0403e809101cb00ac054879f109201ac232802f006a10743eb86470c82132483084330aa6112c22490030bcd02461c080a900561f5c048839313ae45b46b785a706f902461c080a9005600d43eb879f10e202442d387491ade04ac83040918702287c048866901ca03ee05487d71a7a158412340e5805602a43cf8871006a107410d821d01f614340728d8881f700d420e87d7043608742f3856101cb039418088b720d2333a072c0a9005627ec18f88ab1a1902463eb8d6f0ac2028a03eca1f00d602a401580350fae086410d880b0d9a046438781c30b4e0dc4012879b0f3e17b440f885d00fa024405f82eb17c617d205fc7d702321c3c2d38025015200ac05ec79f10ba47aa048c0a923d634ea03ec7d702321c3c2d380250432086c03581c306e21e3440580a9005632a465c91850f3e232c394885d0e8611c4864848f196100b60aa8cad02aa0e04054802b0fae0a6c3238639043e086c325802d187e02440f780bd190615cc2b0807d0f3e022426c8c7d109227242648cbb08922dc457189f309d6163452a40bd98e630fc1c080a9005600d43eb8639043e086410d864b043a202c36684d918fa319c264824f0f361e7c2d3880710ba071c7f18371204a0954057898d134602f40c483a109c621d2048c02d18e630fc0aa8381015200ac01a87d70c72087c10c820f0436192c10e809110161b3404484d918fa319c2648b2f15f6093c4dc8a910f2e0b1c1d085cb0f7e1f6c05f8a2701ca0a5c0c383fa812300b40aa87d70536191c31c82190c96320c2b9856100fa136463e84c9166901f63eb8561070202a4015858b048900b60aa8381006a0a6c3238639043e086410d840b082a0244036880b13ae09142b985a700fa09a4149866f098603ec0ad802d16622a5403d89bc805b1f5c2f3856102ba00b20adc21f0432086c10e815a81f700d4219844b043e087405e816b01f626420b5c7d70bce15840b0802d805a34946c687f71a7903ee10d821d142201ec53240bd815200ac3eb815901031e7c424844880fb02a401587d7017a020403e815903d235f2048c29b0c8e18e4325808909b202f40b580b1010203ec2bc40818fae02f40408159043e086c2834081843e087413680810121091603689d7018105560328155018208f60328035083a08f48368d1880fb09b403e842682d7086c20c851300fa01ec5524155849a019401a841d043e086406a824502aa34c439341558c7209340328155047a0a6c3238411080617bc1fb857306822c4468c415580ca00d4323821f0432086c32081c30772046408580d520c2154c12288908183086410d840b080605540e340a98432086c2058403009e11e40e381c5022e02a41f680c1226a446c3d183948183086410d804f08f2071405483ed0e92274423d40a985de00d40549125094e44d2054c2190436013c23c81c5022e02a48968b588153086410d804f08f2071408581c706e2087c054809b08f63ea40b58669060e22ea054c29b0c72086410d804f08f2071408c86470ae6042c0e38371006a1f5c10f821d04ba096417a84a702d63ea42b0830705da44a488180c10152318a183c7d7006a107440f8fd3238636540718d9085eb09ec23d42ef8432013c10f80d509aa013c4e8821f043620ac88d42d182321f5c911818518ad093e0158fbf08e631f2123c02b214a34f20b5c80b006a086c10f816b1956014464141f380564292051c29b0c8e18e42b986390c82171c8b683710fae0a6c20882190436102c201821d14ee2d145768157179207cc1ca834100d600bc12381850242048c5ed80a2848f333c7e48cc483e7087453b87d704322d140ab8bc904362bb410f89f922da191c31c864b05ea0bbc50f841721f62eb4044812116e601e46334131899242aa060c7d70432087406087d70432087422c407f805604c43eb40758b6211c2017c0350d9a042c1c6402b8056087c10d8feb006a05ac415402b8056321c0178015001e07cc626402f806a1f5c14d86470c72104410f82190436100c10e86cd17ae00bc1a1857500e900be007807f005d01d6123824f02b2281403a898680ff087410d810b0296148c834830117ae00d4366829b0822100c18f834117b6315c62882e9103e) (ReplayFast.packedGroup 6 0x173c116811705ed173e65982a3011a0c2c11283b5038d168e32188608b1b014400d80df23761e52152c05d03fa0444152808d01e62f2a152c05d054a03dc069458b88921414239457f8b421674321863b20ca12e20c5c34f02ba062a10ec3a7043915d62738c288acb04841ce87891096039a2afc60909de02a22aec275011a0f5c1f082668a87183c122416d894e09320b1c1630b3a44240b6453d84561a2c1808b648a730ff420482ba8a6b125c13786788a67107c8dc45318456089c1808237026a3afc296c5230ff11476195833b0311146603582638cba09f43d4826504c6144e11590c305a60fea283c36b049513d68618247219d13a681181ab062e473a26ec43320ca13bc0e944b5a21a08aa24ad0ed06720f7c0bc41c1838a07040e544918d42115c34e44878b4e30e223dc10701a511e607c809c88ef14fc6b2414b8b2e052a168c11305a108f6362806b215a08f42ab447585c20d7c046446d85c204f43c5445b8ede197c34f4459870e1d041ee82fe88af0f843be44398a724182217c3d1027d109e03d81211b450b262bd82c9066d00ae01581b08833005c8ed441786da023220ac1091f551046208841515b2172456e44158b96174457344118baa17642e78c02881b055c1a7818c8817070c0e3806d0b8d07de28285f3109d07061ea820c837f06fc0e0403589f600d20b0c5ff02c207da202c2cd0252174c369853511a90cde276833686f30d4c1bc4403917e1c6c35a86ec87f70e9c1e9808c87f308ac11482f707ef452c09f4231846208cc114822707b2093a1f6c06b041d0fa63378b4901ca1a621dcc661094e03ea1aac5cd042a04a43698354875707f40bc43a1a0be378a1c7c60703890e3630786110d490e0609181d686fb14146aa853086f304a40c743558be614142bf853310490d261a981d6866f0b3c07843238812103c18e430786ce066a17ac10f0a7e09aa179c4210d7e0cfc2b6818116de1482016c17b0302167401642ef83fa05ea168d1710ada01f40de8b40858f016c0298e26832304240c8817a853f1af432f8b3685371ae429e826a852f16442b8428980b21324805426b84d6147206bc00701ad09b64a98654805700ac85b426b80561012127c02b243902660158098848f00ac14f424580563fd20e9c02b03a504e60158138847b00ac1c7421f8056413210ec02b1ff106ae01581aa843700ac40b4219805612d2107c02b17e107ce015847683df00ac14441e98056150a0c4c02b21ed061e0158cd882d700ac87c415f805644e20adc02b1b2504fe0158d2a825700ac5fc40fb80562f62018c02b006103ce015840c81cb00ac17940c1805604fa054c02b01e50236015808c81472f54292900c812300ac35f84872286148426885648113004c82e407f8b623e9a03ec337211d01e60349172806b025c8a7402f80d22a82016c361034100ae01a821b043e1fc4054802b0fae086c10e802f000e0e0403c814b0a461e7c43890eb00fa00ac0178065070202a401a80790d9a1e7c42e806b005a12246558d2509923f8a03ec02b005e0e04054806d006a01e4366879f10e2001c10e821b0296148c3eb90eb1add01e6017806d00d600d4320802d0c9612f420e807909ea2f7203cc02f00da01f46bc8079005e01ac0328c9f00560e04054879f10ba00b424484c908dd01e6015802f00ca0e04054879f10ba1e6c4038641005a192c03684bd00d60224244821904363ef47f185a7038e0dc412a84c9045620bc180823700f2312c5ed852c80f30e04054802b0f2a1ec43cc87cf190e1f5c0c2807f00f200da03ec0350c8200b4325802f00da12f4032838100d61224054841d0056086410d8cc3199632645b3879b10ba201c7de8fe30b4e130c0e3865706e2095c32a8295016e0d54352402f805a1224054802b0fae009403e80910ac20304017837101f500be31c864b0a06274426c802f143e0a6c32385730fae1584015802501521e7c42e879b103e086410d821d02560e4c05180e5233a1bd41758bf3025a332c2d88ce081cb02a4072412b815200ac3eb821f043245b459387ad0b4e3fa465040c181221904016864b00fa12f40158c870912086410d812b06e20304681865902b6057c69d8cbb047a32820afc29b0c72191c28185730fae158401280a900561e6c403821f0432086c10e86f517e6440c03c825482b700d420e902f1a6504ae3eb80910ac200ac01280a901f7162c8b640918c8200b4325807d097a00ac3eb802501521e7c42e8489012203ec1b8916d0772169c2e18d6f1f7a349207dc02d091201f4320864b097a024401587d7004a02a43cf885d0432086c060878d0cb235bc6928fe3204a36242618ea881831904016864b00fa12f427483b901820fdc3638035017f10745ee4091806a00ac3eb802501521e7c42e879b103e287c017865d01220dc405f80fb1a760bac6bc81550be903ee08c870f0b4e02a423840bf80561f5c01280a90f36207c01a841d1a7a333c05f8d88812302a410c821b22da070c2d381190bda35bc65584c908d901f63eb8025005a122410f82190436202c03e837122da070c2d385c5022e469c07d80911b1a0ddc6928d4104d20c8c5ed8d0c80fb202c0958d0d006a00b4252812b1a321f5c01284890ac2056c135807c82b700d420e900302b504ae01a802d094a202c244812b0cd2)) (q (ReplayFast.packedGroup 6 0x4840eb442794ea263c52d84eb06a90f3e10b82131349030e27180c283172ae45cb818b175d0ea65cc89d909ce0d520c5c42509c612641aa8863149a2e343f0818a83b31b4c09681d886ab17f439e426d874a082c5358a6514a228ec4c58a4505822062105c3a50246076407386d30fce2e7433d8b8683f72e845348c0915be2f0c0ae8564829305240fd85d30baa2b7a0fdc14915b2176c60241498ba2175c2ec8ae8827b138c27389e881d729a42718a5e8197084410a808f145100ce2fe860314562c5459889bd152a2cb401984268187109424c40ad85c21acc32b836d01e2107c329842104561a0406186ed0a2a1c6438e88bf01d618ec319857d0b2a07ec06585c7015a03861c1873a8197002c00480cb076a04ec8e0808c8197002c0a686530dda108420e80090cd6104406580e1011e04f44bb895d12fa251c4b3897912221e0c2718354827b002c0048149027a3fbc39e88e11776082c166895b09c62592105c94309c6251209ec3bd078a0f3c09f86ea81c3002c004895712be25c44b9896d1262138c390876881870b84359822b0d0210741b6859b17ce1c6c10580c30bba03841b680090016032c09e41498bee180c49a413d801600240e240cb87b6032a070c2e10d6608ac1b6859b0e3603ac2c180c30a9618c4210800b0ca6195c384919501c240840bc813d0d4a0f7c06381ef09c904f620f80c909b10386061836d0b361c6c17086b3045603ac2ee85830a961a0420e8be701c103ae1b6877902d503861b6859b0e36082c004800b01960024005865322f2092c0248c3d067a1c240b881c4819704fc0e540c386da0b8411586b30d02166c20e8be70e36082c2c186cb0842002c07880a9018604740a480cb007e442c08340cb8d02195c335836d04da032c1d4813c81970b8404680cb07a604f2065c3bd0eee17c432986570cd6351c1ba860f0c121c241e8833b04960104065896511ee24f44978963129e02bc07040cb81d624544908923123e249448b839f0b96032a075c4e30bb2135c03d80eb12ea25f42c0873c89af23ec47988f911fa0e94065426d8ca609b448c858700f623d2105c421076a17a404680a90186050c10585e3009245e4125420b8012135c10582b901b5161e48c80eb12b507ee32990170e3103c6078822b03eb0b7433f86b2827b002c0048fc681e303c41d983690b0e1b8c370813d0a2a1c7431d85950b3e2ffc33e867f015a089a0acc6f70e5e0bfa056c57d0e3e194c328841f05c202343b78b11077a0f64320833d07b61a9412585a300820294056815912ee17fc49b41598c3e186c3b485fd126502b6005800903ea07ec0ac896b126225cc056890c83f7002c004895911722574056890882b3174420e84e3084a1cf44bb89371222056467581fa8e7b1e0484841f592c2242c4978967015b0564056922d03e91c4e26890de8b131a94236c60903990de62c483788643379c1288df0827b0da4370871881e304f483680f0827b03c42c3813d0d6a11b433f822a85cf0c841738ae114162b04094871286432b5455f8ac706422822173c5d109c6109436d8a17158a2b3409482e71d711b6e3c085fd21220f141e58abc86430d3436d83cb02ba0b9c471882706411ce61098a5b14ea298c52b84e30f0217f42ec83c52121062e091818a8e6f291c5cd8ab517122eac5c882150bb20f2c398c7810bfa138c8484727a46a1b6a389c6db246a062a36dc3cb0ed919ee827818a827b04f4236867b0ca911b635984090ebd04f62c380f10e2a04f423682dd044903c6389871b0e3218ec36d86550cf61acc204865f01e11c4e207836906da1acc33f822486fb138c212812906f903c63b087630db62f72056c3cf0ed500a601482c1015a03c2015c11700551c4608a86c70666133c17d470f8c6a190c2b94705893e02a237ac6b724a51b7e35b86590e7116ee7f884cf8d36217a260c1191e85120603685bb0c6a18c43bf84810cb61302017c02f00d207a4267866e834f06c46d081a68d370e9c8a686950d351b360ee81488c4f043418686268d37443c046469789e213fc06a45698ad215bc054468d899e120a068c0d1220116d62da803887f3198465b4109a0460424199830d07f119b603183b88c9305f432487048c9717940544647861a416230ec61d00be1842320c7790676405a313c15b05f5188634a808c8c3b17e40098df9028218746f14141861a050230ec5f920461884320861d0a4a43ac30888711042189c12881dd1b3e0c0418b82eb05d20dc418f81ab0385190631380131b95189e2fc862104a218743658611002600343298df9204618bc19f90170d2a0f8481186268c4317e40098621021e37c2310c6210842003231cc3d107b6070a315c3fb07be070a310c0131be1187630885f900261874315831b13be18e432086211b911916086802a8c8317e4315831b0c22290410d46218bf2054c08586208c7317e4315831b0c223f94147821b04a20034328862d856a20ec1ee82348c57004c6fb462784360c5c046462183ba367a30ec5f908423ff2308c017002636b22fcc019002636fa2fac05d17a117be20f90d68bdb0d1c11f808c8bcf1004196824a8b9f0d0c1fe831c86f732cc1f085cf05460dec04645cf87c232cc151808d0616220c1f08cb305460234185915707c232cc151808d06161b04518877d0c16) (ReplayFast.packedGroup 6 0xcac046417f8b86359444183910cbe1b920b0c4a50d3216648304151894a19bc550815082bb1afc2904151a0c210cc27881d280c7018c254800c82930c6c0a7413f8f4a003c24780df10a61ecc5bd413d8c6a1984389412d89fe10ca091c36b0335040e2de8b3c81e3077482b40eb8eae1d6425e40cb8c12071a062c44b0e65030e3ab8686815b108435f8bdc811f1084858407b87be3562019c03304550106088817c806702b417086b306da0104019857d0f162e0438d404186da203c5c088be80670b843598681015a19ac1b680f1011e1b2c01980eb0dda1bd435a86b90e361e4c31d863306de031403d8151029201045d48b9b148e2e445d38ab50f060e943aa821509c6236444685fd0bf62eac3478ba480830b8435986810cae010434080c3141e1ce453740c38d02052410a80c302423b52061caeb03f60f14565407b81d61bb41b6813f077a0f541eb86b50e3618ec3c986cb0196030c062814903f601ec53a8a5b14de1cc453140eb8dba2f72061cba917362c4c5c88bab0bae180c271873c80f70d4c1ce81210c4901063478a3105c6171c0e3403386da0b8435981d706da023c07882e10d66148c37686b50e3618cc31d879306de1ae437a807b085e0b8435986810a46195c07585c7049a0b8c347816b0b8e01b423285230cd60ff41ed8033035a442c0a683ea8067148c0a881491daa010408284630206109c0198fef11c22eec41b80c302520b3450a40c39566030c55841038426048a020c5230292009c0208103024704b4091824b1491040e2918149084e152c2fe83551fde238c827817f09c62acc0948a0a81d703ac1ed816a81d7071c062d085076a031203dc36d011e03c417086b30a461bb435a871b0c6618ec3c9836f0d721bd4340865700f61df43478a3107ae0ff417185c7038e4214062d10b07d501ee319863b05c21acc34085230862195c33580c50b8e1194126806d09061a4c075815102063b540a4813d042609b403d812302b901ee10985d109ce01ec24d88630fda1f740ea812d0315057610985d1132a0ea44c8413d89ae085c10a897e82070b84359910b020503ae1da81b303520f9404640c58cd6082c0138281027a03140ae80eb03ee08420aec16102ba17dc16688dd1fdd05861088161176207645cc421194f629840ecc505084a3dea062c281027a03140ec8a7f176610145fd41d982ba0b3446788d52092413c7f783790421031614080eb186d023e17086b30d0202b432b866b06da03c428a87190e3a160c437863b0c6616542188bdd0d7a1afc37886f30b02082c013808f076a02341de80c503b20a062e485d30ba2302a0ecc13d03b203ac0ae82cd119e2354824904f0ece3fbc1bc8721042317f453b415d82ba29245258a430a0a0a04125415d842a084430f84e31fde2e4c5c28b9511c614140ae856284231e041aa90910bee2eb2075c2111fde238c82780eb042a0de439e84e3172d03ae53c80eb14fa297c282828106a908462fb85fd185907660ec8c37150607de5db8c01186608541be41d98f0607645268bb317622e645c6821509c605740fb41d9859a1b4c46a904f06f229ec53f8a610a0a10947bc413d827a2e8c5358161182504f609e8ba1181229a45e1872706f104f609e8b9f14ce05861bc88db059904f62fb87211fde23844718bbb209e1d4c16683ef173a29145c3815d031903161da808d077a19ac0628c03180e30145cd85cd0bee1c847f7839f11ba1d4a062c3b5011a0ef4013866b02c2076409e84db09c6178c0498bf7018a2c0c1f541d983b2307c60e8c2114de1e0c2fb8215212107660ec8c25185629d45e38bab0be61e0c10a834d02ba2fd20ecc5fd06aa3fbc10a83f311c229c45398bbb0e421d4a0b0c5cb0bae308a065c211042a28a2047c2e10d661a0431d86330b02082c01384310cd610440a88161011e04fc1ea83bd019607640fdcad915ca2bac3988ad083b3109c2a585fd06aa3fbc471904f02fe138c5608a0b081a2a3a0bfca0906f22ac2047c15102fe023c213854b05ce1b6c55984e3156105fe0bf8a0f15b22b945758ad1042a1cc20b0c2e10d6605840ebc3bd02d505fe0bf83bf078a2f1a0bfcbe907962ee20b0c21302a20b8435986810c7618cc2c084110416009c218866b03f6442c27280a502d60ae41ba80c9018a00340eb834f02fe092c0ec839d025a28cc0b08a52849729145218731149905fe0bf812304960abc42682511d29092e1ce834883af126439b839d0496075c53a424b873a17f47f788e111ca3fb43fa80e7222e048451441fb8d021044170820b004e0f3c34082e10416009c33581fa8417092c8bb816a83f70d3c0fd839d025a159407385fd20a907ee1c081fb041629121c0c21307020d545d98bb713b617cc3c183a50ae9160617086b30d02195c2e3824d00da120c349823504960a3c27280488acb07641ce812d06922a0a1d4c7810bfa0d5467c84e3070207644f5426d84da07ea1c0c4e307510d3e2b28baf171629241d2834f070115960ec839d025a0d2453c44d7884e135c2a5cab715b62bbc508840515a5135e2fe83551fde23845dd84d703f60b3455944d789c6139c4d0442795c2285c56a8abb15ea10162128404879f05241e7842715b22b94575813d06a9109e0a484270933307c5d38a6f074a075a213c3cf0e6e0e7421381d786a6))) (q (q (ReplayFast.packedGroup 6 0x215c4228cda85bb0b7417d436586ca0fea1bec03f02f1018613f80611fed0de62c9857286df017c730435f8d8a0bfc39f82fd07660d740464355800e3f647d98cb71f96166426980a886a709bc44d434f89a202a21a6c05b00ae39fa1a4c36b21cd06de0c5823281b7135403c81b701b50cae5b091f285e7147411942ef916a414a09acbc10f9e04d2173d155060e0c440cf906485c7125c8df42e18dd21bb42cd8da085bb1a6c17f42d5800e05f2166c33f030106ce1bb8745036506e617e815b03710b2e200862a81231984048407f803a01fa0acc6f102b108ee1af85ec841b0d742e741f9802608ea0dfc00f0b1905ee13c855c82c71b1c0b14145866a05120b4c3ff0bcd059e362845882cb042c1794133883e496a097cbfd16ad048e08686468207042c3664063883e018a014c4eb005103be08b909c81a3044417740cf883e04ba05ac5df0abd01f6089807c8157198c6cb40a7822205ea021c4ff0086495203fc019030a16d2001c10b000501ce387821e806f1c2438191950e1e184c2ca80a88007007c43880030f3e21a42b09047006e07ac0b28185014e01cc03f8e0f00a6015474d8ea1036e1fea03fc0a700e621a4823801f0ac200dc0f58165030a05a418f887100061e7c099807e814f007c2b08869208e00dc0f58169063e054c2618617014e034411a40a790d2211c00f85610892112c823803703d605940c2887100061e7c12880a720ca10cc0fc8523091203ba039c25110d2158400f887100061e7c823803703d6059403980a7015602d40c28ea100b2140472a40b58cd232da055c25110d2158400f9047006e07ac0b28073014e0fe400f887100061e7c2b08869208e00dc0f58165030a3a8402d8e9a814f061474f407390d2411c00f8561006e07ac0b2818502d20c7c43880030f3e094403981bf20f6396a039c869208e007c2b0803703d605940c28169063e21c4001879f00fe054c052805700b208d41ef820d0206083c7584037803e21c4001879f0ac221a482387b1108e009c06782cb024600dc039844b0892029c0b380b5015605a4586803a82cf036c1078e5700b60fe472e40a7814e04cc701820f00a6395a099c05700a2083c70840a7800e1a5c6af40738596033c0918037003e21c4001879f059a033c09180da806f007c43880030f3e21a42b088670f9a411c3d88007030a059c0b2831f0502112c83282d50a4604cc1198237006e0374053807301aa3832140c01f05010b564349047003e15840c28167063e219c3e690650a4604d418082e10469048e16580cf003e21c4001879f10d2211c2b0815310ce1f3482387b1004e130c36884490896115422990650866150c29182d5030a04cc09a816702ca0c041ce831f046608d411b8123006e029c03982dd05c30ad410d42dda0f6137c632887514ed0b5636882cd163e0b5400382b708f622a216ac4330912130c435885700163ecc16a8eb51d6241b423585b11d6d0b5602d8ec8859b0b3410782d4859b015c02d8053059a397216ace5700b201447588fb31c21083e003820e8597033c00f887100061e7c2b082511d8e21a400f90470f6206140b38165063e08cc11b8037014e41ec74341bf84a2002c02b80591d5e3b143fd81bf19e5036e00382b701b5033e06782af84a23c9a067c01f10e2000c3cf8869108e158443387cd0f62033c224844b20ca10cc291848901de07e40c28133026a0abc797800b0cc23ecc32a8e2f0d821ad471183031c590abe1808073191200da0fccea11f660b52077c8710f3e21ac42b800b00aa016423585a90b6216b40778eab20da3ab2077c8670f9a21a48238185026604d40b38165073a0f240fc8bcd0fb5033e00f887100061e7c2b08869208e1ec426180cf00aa016c02c84c5098e0b740c2816702ca0f240fc87f317a60abc2258ebf00720b2c07742af800e10cc17080d5055d0b8643387cd10d21ec401380350a610b7674d87ab1ca9033e261801f10e2000c3cf8561019e3a843308cb705ab383c02980511d361f1c72a40cf90d2411c3d8801f030a059c0b28601016a033c265845309c200e2067c3c910ca033c0fc42cd9f66380a157ce6d18be3812001c10b04a21584008800321ea003c43888210016001c70b843b18be0ee48ee8ec91daa41b476b905305120c7c03fd07b1cbd000e008825123d215840088e9d001e48dc001886b118e200c128800b000e042c7558c5f077241b474d8ea11d5a0ddc80585b10e5201fc12b8255098a0af48254281830a1ec48238ebf161a059a136c48f00aa16c47e0424d88a20b220a5c5910295092e24b8516842f13cc352409f895e027a10ac5950b2e1c0c0bc857684233b9c2b08f3483ef016c12a41d98d6e07645ee41ef8c76190c25c41d98dea07dc11086b70eae1b9c37a836903ee0ebc32c81d90d0a08440f7800b001220f40b58437218e0f5c1f181c283df107420f86590eae1adc39d86df0716177c0f784b884231d5c32c86b70dce1bd41b481f7075e076434284ef0d3a196434284ef0c860da410880310d4108461b487710e35076632c87570d6e0b740ec420b863202320fdc00901b6035416a83fa83ef1d5c35b86e70dea0da411386590eae1a1c35b82e10632076604681d78ee603cc39d41d584de23020d9c8c905d506a674c8335099d066e3cf884910ba162c802418b8676) (ReplayFast.packedGroup 6 0x148c23f4467a0da37e2221c4c900b2152a0cdc01f08a2066c0fc844308cd1a2635b8d108a370144719416582ca146a340c443214919fe6f784511ee919ee00f8db288fb37ec2288f8283b710740ed4043896611f402190928b431684230467980b6382a178c01b00a20bc233ac4c30d4e1f5223fc50b0a92169c23f40e18cb20382337c6bd0f751996837859d02050bc606f82f0890b12944eb44258cca17144eb806d1dbe072a0a8ce8104a239f20a7c007196e129c0a88484829b014471a40838a46053c0a681cf0306020c212803889971a7c26586a08cd307f40e140db81b621f20f3c5b901e6079a32dd06d1f2d195600f8dcc8acb01942b2464b891607e2070c75d01c10bbe1bb82ee8c57125c0298bce89c308142e343a7872a0e9c27042578f2e200c12b45678bbe171a2abc0f5008d154e31e86430aa50aa60b586888277073409d81c481830aa4060864f1515057608a815c8a37045431543498a5246a20d5c33f035509ce02c8bb481df005c28d40c1855203bc2ab90ef065a030413942cd8ace02a20d5c2cd02fa0d240d5464980aa003c7f046478c7618cc2e345158d6a1c5428a4579a32642845a044818b82147c29085910af2183c240464188421272309c019202900f619f803d235502d627d80b50fd505762b6815c80e701cc2bc8613038918ae35f833f0ada192227fc4ff2385189e24780150445189629181b285df014c30f800f1fb9095e1bb825705de1e6230fc05323ad184602980150c21186e29490d08c233f7462243e9883e076a017c007005e0fa22b2c10b201d06fe02a801b037e15947f0426186fe09822dac31b0b690c9e00b83268c0700848fb8b5f000a217440387b30ac5180600b90d28bf717ec7a7805b00aa38e22ffc05b00aa3882163c2c71e21079e0f381ca8bef005c2fb4575802e15d20d2c017034917f600892448bf7016c0298e468bef12347dc90428be70e942d645f1801e27ea2f6c2df13a917ae0088de68bcf179c00880151b51179e6dd800f1c25178e707800f1b71176e2fc8ddb00223aba2ebc5f91baa004474f45c98b92003c71845d38c2237540078e248ba3378c0078e3c8b9f173c6f580171b61173e00780131c85172e2e58de9002e36ba2e5c00f002639022e4cda7002e376a2dbc5b71b5e00546e045b7801e004470c41b5845206d411545b5829e16b611491cd04550ee63a283b8864b10dc885830b07790bf602a805900b6381a0c3c325065a234c0c3808d06160bf22b1c7a5091e31140598b7a89d31d14247867482eb207c40384e8809b221c2e18391009a05d2274c377111d134e02a85b6888f042c2b143ef802e0fba1dbc4a5076d0d7e0b3835e83731b040dc42cb87fe0b2a000c001088d1166085918e87f317e41fc41638bd6116208dc11b02c5128e2ee84d2808b011441e4439894610e21b7c10b06dd030e32c80c280e7143c03943a587620e921b2c2d306c9100e08584e886db0db420145a987fe190220cc48d0831163677d8de715023b1a177c2951f860bba296c63522c9049e29690ea824b00040938b430a1204947ed408f8232023a2c5c4211f59161e02d80551c6d160e07891a08b030194807457d8bca1542152d0ad11060d7419782a48aeb1e7c42e848d17da410a2b1c3930ac6429a2b2c1eb13c5158e43d836f0b7e44022afcfe31f6a10b210bc65f0ede085c22d4531867a2c4220bc4f309b10d562478470864f1e7c298415181ca3eca034c4a7082e0d52017c06902a200ba033c0670562433a17dc32705f515762a681d88a97008c2a1c5b11fc114c642e90428a4b0dc414f451d88a2066a28dc48d1975145e210902c815702ac046451583d21b9a282c4b320c11406305836289ff3f445e044eb80b621b484c43b58a4a0ed2273c48b02610e0602d838087eb195c1fa435986363f942a68358807b05f411b803c89cb32cc0b591908347068c43342dd8d820cd416e44e38412034a022c31b168e011484341238d82189c09144e1880e367a26fc30d06673fc40ad87ee82d30c3c35d81b105c205a4199823b075a0bf226dc31121790b8e00b82e289af1e1c02444d589de192a269c50f232d0a7614e8f22899f13cc34f44cd8c161a92265c61507e50d8e38083630e1111fe330847f069f13341a744b9875a1be21dbc65b076d12be2199061243e41c2254c6310c66154a0d9c3030365126e32786a0893314fc83244879bda0614764447b89f6436a22cc64d0ec60ecc1154457864611561d7829288a7148428d86b9226110ee11590c3241110c616c8888885f3e347c387451f11109e2518704882f01a434644118f1e15b4291848702b9103629483030f3900de5178036880b1afc17a43fb80a238da1fcce5b002236d21f9c6fb21c10fbe24b906308510f56305813c879f437c22b877d0d42100463043cb802e1ee4214424f849e16121e4c01b213d0f16003808d22ba086a1dfc80710021edc4498085059219da1dec23f04820232105c23f0482082c10d402f80d212940b08b4920c2203401785528773122c33c43b5a3b20ea63cf9004855b0b6420b429d9e5a16c47924031853a0ab401883fb18350e960a390c482eb1b1432f873e809b046c0ba83b300990e7e8c9811910be1fbc0e591af22a10d4603685c50399074636b83bf06a207421cec19b084a40121c0c7970f3e)) (q (ReplayFast.packedGroup 6 0xc3c0a2837b046905f619d823282f738340298e7882a306040be81ff212a0d6c2bf878680a3010c02780508257081c0e3405184c6053a019c0331d1e0144272921f1d2202b46db862f1cbe3a3473481a323860c0c00182dd1d0500ce0db803306320d8c1de403380a206dc7488241006608aa028c1b704820ad40b58051045501ee6db8e871d1a3f5c73440519d2206dc12082b502d6195c1de83b30d0e1a4435783190d1605ec18583b106ca0c0411682ab047e139490f80ad03de0f1403d83f902a204ac02882511d1901ee0b0811100f507be27281b704820ad40b58657077a0ecc3438691045a0c6480b865306161abc345817b07620d9418082ab243e00340278e8302560fe40218161086a12c403d85690e0d04ae6db801f181a0db473c407b83de10d4258807b0e0e04ac0e341ef83de370c38e807b038d06de8198e91044e0a1c0db407b945e01ec38344e586b60d8e8bc8e9086b7408c0b58751044d05ee7488657205e3b0c3b7800922f205ec4698787221e05ac046822706320d6c1b141b18dbe1c3a0d3ce7103523a420b4c6b903620c3c8ab8335065a069c0b484e484430884118401d80a6003c00e81f48f1b487c0b242ff822e0bfa3c5c6ed0de119ee012867a8f130f841de4787845208ac14683bc8f03148c0ec8c58896b290414b875120650ca614b8bdd051a12d2112c1790302339c1b38224852f234c520808d06521e0210fc21f052e04e41a241138d8a0cbc089816a86730ca419c478194820ef4119477f80ae48c4788477d8eba0a3418b81df07751db608883aa8ed7009c00885e28ecf0d74879470b8e1643944f845138c8618d421380fa80df144c03746d18da239ea1adc24106b5082e4ef820b0cdd05ee1558b39155d01be037887905561d9c871817b235a1df23b4cdf1206a37e23b3c06f1cb11d9600c91ec8ec71b0c3af91150a3d1d7e361851f17c244c409c47558aaa1d523acc94b121e055c49947558aee3164108896a8ea7005c00c8e1886730ce40b54751877a05ac4bd45bd93be0a8c15a816b242e0232289c4d100da16f464d43c38786144c1134749914a2ffc115441180b605d42d884108e6b1cd4115473d80462d9a275c01109d51ce635f8be48bef01542fb8441064d1cde2a784588e67198492c47319146062490b86f68dbf1b7c1eb91408e1f228c387448182321202397c38b054d1c5e1ec91608e1f05ac90b82a685f71ad403382fb06261c5c39a42fb80ce09e427a422586d60892021c437051e010a02ec05d2361044e08982fa8d77023435882a88bf31cac089832f13ce0a9a184c5f90d76379217dc30905f50e1e39589e7070e0a9a0dac22b045206d42038c968d7717e40088ec4870f0e1c1989038865f0e1c197887688771dc480b42e188761cbc6de41a7861e28740d886bb05c212e43b1863b034d15fe8aa81a10afe41821bcc70f06f2091221ac43523151cbe21d80151b551cae18490bc8e53080c06941b9822e06e20d1c5290346470a275c52909d510c6115843104511c9e2d683b10e351c8640685c68e37431486390608e2b1b1c389c42117b91c1618591568e0300446d642a7811a05ac15343d387a61bda37dd193226215e237cd1a516811bde0468189054d1bd61988779202d0bfe1c282fe8de73e7c0568fa48cd330344458cd28873046421c44a585aa072a21dc011001e385214dc119053510e621c806d0b8219a422b917f0876072a0b0c4a502c115f60888f428adb07bc2be41f188423f340ae856d037606420a4c42103e242340a4410f821e3d0a280c06b04f20dfc7fb442b8c66181c2804033806605aa0fac7990f2e0ddc21540338cae1ad43bc83750d3e13cc0fa80330dd11bc60ee805f202221ea376c317051608aa315c0170c5515d60fc8ddc8a8301542ba4149821e15040a446eb811a03cc373c20306dd1b9677680571ccd0146028805700a63822028ce3100a239d2337c189044d0d6e1ad866e8ceb016c33a8b5a8a37116c10b91c686c71dbc35e82170d4a168c26c860f06c5053e0a7851a89c70ae427146e38cbe1dcc395816b0d0d1b7628284b3051e442c0a380a08db701742568478850b0a140c480f30da707fc1b745a188b20b9c83744998b421262355c38d0e0d193634f86a509f21362314c4c91d050db674983771d050d662a68fe5168e20f4314831b06b219341b6451b85fa146c73b46798b623ef2334c22b045216b421881ca8a0f0ddc30f42d980da03ea022c04505b1104642d8fd31f7a2d4484c42d99fca20f420882d90a0d17fe21a871c89eb091c331806b04cf13d41338275071202320f3c40703cd069602a81a482d3090c0b442f1801e0bc22cfc1110cd102d632180b48a2b18cc28a42c78bfe0b1a060c0c10d55053e02b867880d301a40a7452d80ca33da208c31b210d045608a841086db167c1b6449f8c6214b209ec777027909ce264827285ef13245da410d821a0bda241c42120d90f5632185a321bd0f3e3638d10876f198464d848307aa127c1e74161a0c210cc0b09079076d1b4602b80511c710fee02b83fa8d9b045c16e468f80b21a3a1cec4c900b2008c5b3839c8d4f1abc230447f82c211fa34bc6bf1a211a4e1c1829e873b0e7411140e18ede0382347c4c900461e7c1ce8cba8d1b015c02c8f468a9713243d2414d80ae053223fc4a520c2) (q (ReplayFast.packedGroup 6 0x1f0c1c9815f10f60dbc18a85b9018e153c04e8643096d0286055845903ba017c08580b70162028431d85e50bba1f2409d81c481430fa40558459016204a41c4837f0206097c0ee805f0216028407887c9020217d425b808d20360c54063854f0c8e0712050c3e901561164058812907120dfc018804702160304050810304be077402f82770506097412c808d06d20c542a786430c66052c32384b7038a027406490410ca603f435240b1816e02ac22c803107d2097c0ee805f021646340588283093e03a2058c25f0156040c02f81dd016e11648c6810b07d200c4076854f062a02c2055c10b006e00c41f4825f03ba017c08580ab0506047c223849f0382171c323918d0835047e055827f04ee0fa412f8fcf02ae066408f41579f9e042c01880ab07d2097c0ee805f083604a412e8259027607142ee85c70c12133209dc3e900620774085841b02520964141827700be081409d915309aa032404e413ba38e318423c412984be21ec1b785dd09c1047e323808d071221ea055c03107d2077408580f10f92040403084b72036019c23d40618c76179420d403180c2047c04983e904be077402f8459020600c413b827f050602341ae83150eda46348ba854e8063040c22c809307d2042c07887c90202179425b901b0cba11ec018835d0755018608f819300c20dfc05540618326047c0858061011a1b3c820411f87121b4a086c0d50126097c0ee805f06de167c0ff8463011a18f43218193062a1cda080c0f109f61f2207fd06f0a8e040a07ad1371e3503b631d863301d3171c0e040d583ba017c04e82db0f91034e17581d105d102de085803780be00da058c66300d6433c132837f048d02860ee810b00be18e41a0836106ba040a04dc4410f3d02660a990eb0a46168204bd19d13f604a44fe409380423392045c52701150176137801323fe10b441f87b510062dec46082530c3e03a42bd83c10fbd0126360833105fd011e08b805f03ba0c34114810304560dac0c483850c72043201fc0211f5500de006802180e2009c20f8651083a108490f81f3006e0ffc1a58249212a309c86088a3217a155c02382690126025c2aa8c5906ba0da41278e71123a24fc4a4890d12be24e44b7877f042617641e382bf0f0a163c11c818f0ffa0c1408f8cd50f2206341cc802119a6026a01bc651083e012402e80a1006e28bc1ef81970c2e026201bc421243e02847388049006e08442bb805d1dc6002c004893301a625a405b80b1128223e415d83d91296055c487803f044e024c0e140d380920284004841f0b46034c26c9067020213bc81e84d681a702842108049006e15dc90f8211126639c402e84011dc6002c00486510c6a182430a81cd05760f444a0869f129602bc0ab88f9121e00fc16e40a180ba0ae407a805d01a602940248421243e00dc108857700e2009c0768940806f0174004803701ea1ca401b82b900b900de024865103e600dc15d80fe8133133c26c403788421944024805d0ca600dc1e883d70e061c242ca838d0ae500de02e80370ef6081c00580090ca2162201bc049013200dc210800b0012107c0f281cd0556171a01bc4210ca6231401b409980ba0124210800b0ca6002431c809881373c4c7888f0f1d360064347405d8092108490f800b0ca6002439881890dee0c3c02e822b062e0ec418581ef0682026601b81c2809319440f98421243e1074004802702a6028402487310cde062437b830f00ba08ac1cb83170a720ec438c855518b2026c49f8951127625bc01f83c1057a33c4486404983fe0284210800b033a035402484210142002c3298009013206041be8215044e15c4049838e81330ff432880990d490356024810101420354200841f0b4643fc26c81910c12185409d40498142035400580090ca2107c024818107b20f741e881970d3e13cc11641978ca21a92024c0a10412065c2c980488413108400580090ca215c430381cd05760e3206ac00b01ea0824069818101aa165c0bc40a18012028407a84e300bb062437b805d0455028613184210ca6002420f82c5066a1cc40c486f7061e08ac1d882f90856159c05043358ca6194420f833d0ef21c24352869f071a105a187c189097e1bda17cc2c50016002417c81890dee08ac1d881ca85f30cf43bc81ff07c90b16131921f0ca207cc0058653001214e415d86f707c20f7c19e87090ade0b140e642dd886e1aca162c4210016002420f85c703ca070a131c6530ca21dbc16282bb04c61d02162c76f0ca2107c15582170d4a0a7c1a284d9075a0e3429886f6857719440f9921f0a720f4a131c2630557194420f876f042e1a9430484d884c7169c20f8421243e19440f98e710efe194c14a85390ede1bdc39d8717067a1c242ad90170dc23cc411582690a1a21ac40182531e2906761ee819d0302065c22f419d87c60f740bc413b8842487c0058653001204ec0c087091dc60674108875881db10842bb821111f2252c16080ed078e47943e0422d88da13620f7c421083a1d5206ac4210016002406a81810c1e15c207fd21f03de0aec2c280ff05a6160a0f7c4210016194c00483d90ef20f7c38b8709039a1654671405d87620172069c00907b20f6c06941b78e561c1437b4021804239c20c7c357058a063c1f8874c828b05147488cb30d820cd411982f907ee08aa0a2d19b1d22) (ReplayFast.packedGroup 6 0x8c26480ed03d603c42d385c3037a11cc3be88550f7a02ec7f083270ba601dc7878f2509b60a9c45981ff0ac23b72078c0230fa2027c078809f0ba6005c26d80e90efa0a9c1f191451e5503b679780d51ce238a43e882c7013e03b407a80171e4d03d601187d1013e03c63cf885d026212347878f2b0a4a19a2076cf2f01aa39c426480231c521f44163809f0b4e170c23988570f2e174c00b8f251f62156c2b081911dc503560858e290fa20b1c797809f0cb2019406a850301b2123400b83b51e721adc0ec8757016a20f418d828d0dd20ab41c582030dbe070c39d85a702861dc41ee8fa702f20842074c3830e5d036604f8f2681ab0f3479840c987c208d2063c6590d6e1d5c14389df03ae05aa060c18b046609041de86bd067610ea024c0490e7d02de35e85a8816b07645998fe50ad902c635b8757240e082a050cd65197a164408c809f001200c402f828f2216162c86183230ab2079c18e409f879a10740218095a0da3cea028c43320ca12ac0e9404b8bc61dac0504043813e487c021835b0a8a025463686a70865010e004841d247e027c5bc85530096010c32c8485095213648138787074a0144019821f0a46487c058831f046a02d40888150816b487c880869b038e169c2db802319fe3e5a025d21f083a234424e82b7095e253425990d5009502c65bc84a90aa6487c20e923f0cb200cc028804309b2409c3c383011ede008c2db89fa813f487c004841d247e1464242906120ca1414255809f022212745208033029e1e1c23083010c7e0c7c6fc801b1ede17c4728409fa0c212ac832921f08c208c411f824101e6487c83084ab0a0a041c05f841d247e14642428009013e02c415b804b129902c683084890a0a487c20e923f0cb200cc0a785a30d3a0dd433e82b5215e0d6c2d38f8b08e221746fc801b0b6e1e7a04fc6e30ee61a444a6409586b60e2c25581d30b7e04ac3ba8147215e1a0c115407d8036003c84b404b80ca0acc39440098d8a21441c88d9b00110126345868709f2370a004c1170cb2012403e8167064a0022024c11713ce221c32c80b1110642b41ae8301047a012c04a8049070e456404685d71e5e002479c8781058e169c358816b05521a1c244874308e230e405a8f24812b045c4f38883215a0d7404a903b02d60ef41134095812a221c362809e816b214c42c88291fa247cc6348e9e812b045c4f38883215a0d74025832f0226023404a82d3044d025604686590d761ac404a803480fb045c4f385bf0cb2220c856835d0096017c21b828f00fa02d419785f9011a11d484582df05521a1c4f8872d0c9902d621b8887022e279c36290ad047640ec04fc1ef205101f621b811713ce42b4024838708ea422c22d40098cb202c444190ad06ba1b141c8811722821d0439f816706be15543ad875d054e05ac00483eb00be10dc0e6847505a60b7c30c82a9013e086405a807d02b21bfc183845d0b4902d630c8883215a0d740258347006a0a9426c40098722045c0e580091ff502c63628391022e05fc2e187630e7d02a62418f3a814300546d2409d804a2d52030c8130415011e36086f4806f3c3c6e98ed91fae3c4a01ac65f0d4100c60ee805f021600dc01a81c5040600c40c48311212a040a018c03510f6042c0ee803700be07141018031007e011c0fe83a70706159412f87c90bea3f94030808d062203fa01ac3e9021600dc01f803104be011c0ee805f0b4e00d431985bf0c1a18241b7837101421f247f284890dda08ac8618395060207ec29684151e5e3ce420d80c70a461b7404e80b11f79028601a860d06de0dc430486070b7e18cc2d383e9021600dc01f803104be011c0ee805f04d20a3c145839507fe18e4296870d1e5e106c6cf852306020c6c79c809d03ee0284402409d9e2603d478b40358b4e0fa40858037007e00c402381dd006a1f24147828b013a18ec2dc85dd08b241bc830841b06ce0c0418d849d021a07f40c4837103f645342618f2f1e7202a4058c85901433f0c3a580a08153490423590131e1d027601a87c9006e027407b80b507d2097c2e380a90cca0c4407986e7031100d601b809d01ee0fa4085803f04be177c01a85c70dda430c375409d816a0fa40858037007e077402f9057013a0a3c2ef80b1096d02d60858037007e097c0ee805f0c7a190c36d80f9013a02d4277841b016e153c081901d107902de0ee9057006e017c08583110312080c16580d8806f00c412f804703ba017c0858037016e415c04e828b0de203042ef86350942171a060c05f03ba02dc04e8031008e042c01b905705161bc42ef828f03b617bc25b40b787d2030401b810b008e00c43c585df09f6076c25b8437016e4952063c06116d2106a060c0370062097c023810b0f92035414586f1016e041431e86350c86171c29980c681430bac0504037821600dc0ed81dd00be042c06080e90c76190c23180c90382171425b828f086e17b407840e98182031c064c0c9050a03c40809255044d03260c983110205031e0ed825f03ba017c085841b038217742a7831b107a040c1b58d9e8183076c12f81dd00be042c31886330b7e07141008617083621fc2a7916f093d02c602f81dd0156074c0548459032a1682055c4ad025a0272050cf1f23023c82018c10b112a0fa412f81dd00be00c405584590206028422390a70522))))) (q (q (q (ReplayFast.packedGroup 6 0x11e1ff8046807701ac05540378aba0d62017c0130335007602a86028017114406f807e800f2044001c069243e002c6fc923b00c6001c01b800321d6148c832844b041e3d6411882370ac2009414084132276016c728809f1f15002e0038503041e018c01d800b003a119c92e8ddd082237b4085802f026636fc6fa8df70a5206ca00ec007041e00dc2b0800321d6484c00e8f5b1ffe47747a5852902663d5a00ec063000e00dc00190eb0a4641942258231046e007404a8f8d013e036c72982f11d25025601b805b082648aa00ec007006e000c03185030ac200ec7ff801d012a00bc1fa8e44812b00dc00385611ffe018c875852320ca418427b84610b26054c1188241033e058c28a8095013e0264217848714f1025600380371c9e042c8e18e1680c7001c28180370ac200ec128800b1f02487c118832111a6083c836824100063d247c18fff003a3dcc71f866101b6018c31683c480d3001c28180951e5e02ec01780370ac200ec0058f371e76042c83681331d4a3cf479c806916e902ee1578006812b001c1288f270016042c04a80bb006e001c2b0803b00163cec79e8ea51e6e16c47ff886b10ce215c414861b1e72400c78a867906ee016c1d140bb800e00dc2b0803b017e3cec79e8ea50d6a0a242d88f391ce214a41818fd506e20ddc51f8f14816b199c1c987cb0d6e03ac39f4069995e186a01dc007022e3c7401b803b00061d1a01dc037000e158408b8f1d0176002c01d809f1eca3ffc7b8906d00d100ee08b8f1d243e045c71e8037000e02ec6f185d1024e045c78e8007006e009405a8f4100a608c411b87950f621e7c424856105e2112401d8e830986037415b80d68177001c12888de816b083c08b8f1c816337fc14d8de8800f046479880b1022e3da400391de816302d47cb81171ed23ddc005906d1f3200dc012921f0c3a07d4058805b1f0902c601b8025243e18740fa80570143036c7464007816202ec18f8f31006e0474469820f243e277c83d8235052a16f415a820b011a0b8418c822b04d2001c0a79185100e094c7a8400793be001c09981af014102ee05880071e62234c4ef80bb1d2e00bc0998661035e18b4050808c817702c479880b5243e2de401b80251f3217f46f840b5841e3d42058c00b0cb602c401b80251e62083c90f80b5013e3e647a88df10bfa3e1205ac037004a047405d82e1060627ec7a880531c9502c60588f31016a0c7c01b8025023a234c107921f20f608cc11a8241056a0f1417080bb060630340a6817a817700dc7cd8f531be6007472640b1816a3cc410780b0816b002c32d40b19f320ddc7a840a3881e101c14990c280d3045c7b74037822200dc08c8f072426028c0348efc8147028c0588eef1e02104478440b1841e3b8a055c27904c1028e08b8ef68143198407d851316f20c640b183b70dde13440f440699e0e00dc03480ad005d027e00384a71f6612bc05584f1035a2cf2037c0230cf501a601b81170016001c8368661026601a407d848900de027c76d8ef91c3a036c90f826f1cca226c6f1409f806e001c33080fb091201a404f80db243e387c05180a11e09028e7858e6b06a63742050c0771e05027e7748f391dca386c03bc74504de3f9c283406f9dc619840378eee806f3bec12891d48013005c1da4001806e002478e803700023b0c79d4037813e196401b800b023240bc7c082511f2d00de01b85c513ae0284051902306b603cc1a883e300ee42ba051c0370d12107c91f87d11922481404f8f810ea601267ac8e511f2e014c1da8fa0806f027c01b80490a2e031c05a4049a43e321402480a3016218747c58f97033637e2058c049013e3e02051c0370fa217ea024c0a1006e027c32c923f0d7a030420f828d0eba0e0c02440a1850e024e11f822680ef19f46364037801200c402f828f086e442c3ff90c3047e03cc01b831d07fa078c8ae859f20f60d0c35e80e0806f196405840019e5e01dc06c8037012606c404981d90a46028400087c30062027c2eb80a307510286049858b1e61024e3e180a300621f0c01b80bb1e7202840188ea3017a00948db80931dc102f63b28371053e3cd205dc0a30c263a92051c05b1e2900de018809f0cb2169c2e18781006e3ce479880a309120a3c29e40378062027c2e187810b72169c3e186b703b21d5c25185510b3616743748301006e02ec751801901863b8404980d1236e02f473840c3804a04d47f08dd7099219cc73840378b3a016c918867301a200da05dc031013e170c3c085a70a1621ac42b847109120a3c5994077813e1f441638e2900ee02ec06a80ed1e1e030c0788025003e39bc76e8dd50fca0dc4074824919f503c604f8e9f1e720c0c32c879f0f3230344fd88710f9e0dc418f80f11aca1e0479291a9026e14240c181cf0ab603d48ce8edc81eb044425240f18aaa445436181190ebe1cfa061c1d9228206c41b88dd5003e334c13480c3166613e483940ed81aa027c714807701761f4416383cd01da0ed479c86b70eae02d436f828d02d60c4c37482ad045103b605d82c71e5e1e047898ea301da3ce405a9141036209a41b891b719a503b624684d3088a157a06ac09f1c5201dc05d87d1058e3cbc2d385c30f02069404f85c30f02169c7928cff0a1621ac42b844508e502ee00a80171d3d01de71487d1058e3cbc04f80d51ce2) (ReplayFast.packedGroup 6 0x10045c140ef84863eec1198b7719f9035e00e80b50b960bd42db40b58032487c00e80b5080a02ee05d87011c2d02ee00a800f1b7d02d600e80190c3a00242e48085016a009424185cf1efa379c1778e3e810b02b400e8019025e195c2818e51001e1da200ec101003a035c05d80b5230a201c0048c85010a03bc28384c11f1903be00480ef1e95007605a802501ae1e5c42b9185017600242108503190a02142a5801d0227000c73c40859eaa05d47cf401d804a1e5c42b80050f66461444b88070a0e09bc247801d0c3e31143d28885010a3ef41b984c70b9a0b0414c85b310722052080c0d701fe006405a80250202321412b8fa48203006433580b5004a108491f82570de503fe00480ad1eb1035e05d800900a6035c077c6971eb1035e05d805300aa00247a540bb8176002471b40bb990a02d405d918502ea394a05dc05b00ae006472280db1c1902ae230863509e2124201fc2a10566023200cc4c100fe3cbc05a80250842035c7938f3b0d7e2f7401f80ab003202ea06bcc851e7a002c79c80d59e761afc20280ad01c23a943128f36816b02d406a8efc816b3b8c90f8009016a3bcc05a80ff1dc6016c06b801f04ae321478640d79b9e02d607780d700b602d464280ad1ba2192c78540b58e3e3b8c35f80ef05ca10845ee80b481ff3b8c07780f9a43e1872077cee301ae3bec02d8421243e3c1c6e5840520da007c66e81f51e11035e0048eee8187114408640a9884244f429f906509ee118424c8b3f211a2f7a04ec00b0d72145c12f809d052e321409784070632059406b8734813b097c28b814900163cbc3208e711e6e008c00484c91e2a3a943138e28801700ac04e800b0d720a6c0a480a90a2e321490f80b5018603162f58ec681870a6c005809d01521ae428b8c85016a3d8c14d800b013a02a490f86b90a2e321405a8dc700b6095c7c140b5a43e016c30e80b50186122c07f81f9004a372a061d21f0186009432a40c3a43e187412b8f9e816b371407f8f6a81530a6c793800b013a01d435c8421015200640558b811e7502ae07f8f3681530524752407598fe01d204ec0091dde002478a80250292002c14d80090a2e487c2ed8095015241ec04e80591cf102a60a480090536487c2ed8517004a0cec1058c7f05fa02763cb88571cf23d242738f54812b00247ac400b80123d2c14d800902923cbc642921f02020c2463f806f012a002c7b08e851eea0ddc346866880170524642800b1d760274766400b82920a6c797921f0612321428b800b1f1e37bc33f8e8b030a0b8c02b83c91c923e4411b817d0415002e797921f013a378473f834d001611442098e3b046e3d9c1798226813b0a6c0a48f2f243e0c241bb808f00ae3a2204acf2f1dea1b9412b8efe811f1e647e181ed204901fe0048f1480eb008c738406b843a056a033c89b018a0bc2025c56b008100261f68008807712f40e99060801301d40258009023e02ac7978c5f007639c42808023099213d445185d300ce01fc0558f2f0992008c035808f1baa03e43248393053901fe0558f2f023e012c03a800918be00ec73880230992140427a88a301de019e2e98e250a3a369201dc00918be198c03a804b00d6047c0558f2f1f9e0ac40338f3d007609f413a85b1114601fc2e9809d05ae045c70d4075801202ac797805500b239c462f806704fa0254717404b98be02ac797804b00aa002433181551c5d012e004804500ea02a40254075823e0024022841d018614640558f2f0f3e044c42e852320c2419424484f700ea44fc05a8f3c825316c43408fe08153228c054411f811e3cc208cc83f0852044622087968013023c79881110011045e0558f2f00aa3f3c79e85b105ae09b47724009822e3ce40558f2f00aa00247934113883a01ac0558f2f018633fc2d385b102263cf208bcf3901563cbc05d81170232389420e85191c5638bc08f8127a0da3cf208fc5290b621d1489b840d060206e471141198a5202ac7978613245e11a444b80671f9e09a413e8f3d077238aa08bcf39017614a40558f2f04f618dc79e806704e639c2052c0a51b49044e1c985010e360302088c06b01ed04362468b4d0c01030e01180c31ce102ee05d8e28821700c471440038006426a083c0030ecd041600182248207000c2da4101800605a207fc003070103f600184248107000c041403d800600f207dc003035503e600181be81ef000c80740f580061602039c00300e503ce001818681e3000c22940ed80061252075c003081500b6001802c8123000c04840e980060722070c00304d503760018d9e81b3000c84440d7800605ca06ac0031e850346001887c818f000c31f40c380061bf2006c0030019030600181ca817b000c31d851f0a4214dc8c340ab8006096a054c50109e902960188db8807f000c2a04021804231fc0018021015200fc7988e2900aa005c3098ea50002000c01f8e2900aa1dbc32f80a5004e1af479b8fcf1e2a09bc1df867504aa0a541b8851b0d3e085c39d87411fca178464640a9800600fc9284021815212342458f371c52008491f40a9815239c4011813110ba02ac02c8f311c52184c05dc0311d4902ae7388059002e1e7a04fc0030bdd02662468055002e210c42d879b0c0210f423740959f9e0bea045c019011501fe032870a807700ec13340698eee1aaa031c0170495)) (q (ReplayFast.packedGroup 6 0x49a00cc009058e04a479740139e62001600c80051e4e130400280131d4a31fc0028e711e5e027479c803300823cda00ccc7f00961b1c0708523000a004c1998ea506020b9400c8f2f053639c40168057006600a402382d10046132479b8ee3026a189c6ec81b7007d012e002829b1e723c740168c8501aa3cf200cc29b002600cc004866d079e10e2009c005002613047974013800a31fc00984771e7a44f4244840509be39c4016805701623c72009c029000a00cc79b84df000a012c00986971e5d004e0028f27003205742d3878f0a46001408e8c7f1ce200b402b920f034a004c0f880a48097001478e404189ce3ed460c402d800a01fa014cf3b000b097c002400b80be1024145800a801b017c120823f077a0624005c1e313a9001663f800d0f1a006402580051ec600343c680190066012c7b5800d0f1a0064005803e800b00343c680190096002401480051e8100a6006878d0032012c0198f6a800b012c026800d080a00a411b80090d2e053c3c68019243e179c01f800d0f1a01bc34b8019009600143cb87b31006215c741826f00ce158c6f040298066002411384570451003690f802d001a00a405480410afa00b2006ca41052e1bb4006821a8083108400180e900b90036019800d20f6321490f80630c9e00b4110910f04660414518857d00ca0684020851100aa30bc055906480cb00cc1ea4063801a41ec688805501ee017c02ec03300123d647488f8b1daa394426480230c4e3e72016c04b00323dba006c04b009a0d7418e83af0066321490f800d0c9e00b41138c2f2116132a016c00d0c9e487c64280330462422c41d83f30ce2182c078400d809601341ae831d07620834191821d001a1aa40bb81c6801b1084025804d041a003490f805501c2143c01640558842003402f8029809639447c080291edd013635c8d110139012e36381a90e2203cc2dd402d805a06ec354403f9c7a06a4714402980321e3400580331f39002e01f800b009614ac297804d188a00a430f404d84de014c24b8017100e20043db889316f6021c29a86770af61d3c8004029807e014c24b8017010a0f04005804b0a5e14ac01f826f00a6125c00b8b7b010e0b041cc80e70fc61fa43ec8bd30d5a0a642bd81d500520fba025c04b007f00fc2d385f700c500fe01f8739012900fe00586cb092e005c0388423006600242108523085a20fc4208857106220cc02e846500aa11bc09884bb098a00fc3638b41009a069c05e8065093a0e7c25c80751ebe1bec0398745077213a40a186d514d209c431140758a46017401f81a900ea106201fc017092e148c216883f10ae0174098805500f20454053803e80f300242108f451cf6127400c405d8012017429d80790122043c7a740918012057400c8f3f00da024203cc07108461b1c03c809b03520f3c797409b801212047a74079801205741e78f4e80bb005c24b852300e20024210805d093a057436891c51cf5017600b84970a4610b442088330016108c004801900ba00fc03c8025244e39ca02ec6cb226244545a085790df204e42f285e900b901e600480791e7d01762918033001201340d4811b00ba1d1436c8a6915be048474d405d80123c6a005c00900ba026c0058f4d0d2e3d72005c05d002e125c0058523085a20fc42b809b001210840988e8f093a3bc4053c0250831026e04d84650139026e35c805d001234447a5400b80ba00247ab800901b21704005878f1eb1018e00485c11e95017624b801700a609bc02e83cb010e1ed4088405d8096014c24b801700ba14d444b8843214610a202ec26f00a6125c00b805d169e235c0fc8bd300c610a41f7862b107e008c3da833716f5018e5a788d70d5a2f4c029849703f209bc00b844d0052018c5bd87b7112e0b0c33b402984de014c0148807100221cc44983370ced00a61378053188a00a43cd88970af619da02ec26f00a6125c00b80a716f601741f7867701362262053c053092e005c042c7b5023101760298497002e01742148085014e187a042c017092e01742148053010a029e8518806810b1c8c3928017092e0174214844f188a093427687830baa084c05980af0af6229c446873d087e181202ec2cf002e20fc4228803188a187c1e0857b113a1f6439e8298809709bc0298497002e10b48ff883f108a1ed45bd805d0e7a0b2201fc00900323baa019c7150096029c056803300321e347c0403381fe02b405380190066408c25a4033884200cc027800c8067029c05680f90066021400f8421003200fc3c68df8810b03e412b4033884200646728421003200fc3c680010066036c04280b5003e380205ac79f016900ce2108019007e00cc39e80b5908a000428b8fa31dae31ec6fd403f84861ffc006803f04d20ce40278033045e21cc14a8aa6815b02b479d40a78e261afc7b7404b815a3dbc05a8019243e000414d816101ee0fd42108657052e0ca45208407206612ac25887510f0e15fc025908b018a029c6a38a3118fe1932062c6710ad6091484086a480970b5402582cc816b02fc35f8f3a81630024098885b02ea3c6201fc227206608a419c822f007e0334083408580a6016c724401d8c3a031200cc25f016a394400e808500320b9405a80ef01ae1b0c30e85cb001e16dc89e8489001202c47008dfd00ee377a051c0a3044e08a4819845520fa) (ReplayFast.packedGroup 6 0x9c20f866101b6038c73c8f5707f60c0c00581a3052e3bba00bc013001e016c0298057002e3a9400d8f2f1c5239c40b68f26802f015c029805b0026005400780171d123b247c58e452292001c77e8ecb1ee5005e0028057002600540138009001e107c33080db02f63a4433680e319ca3a1c6cc807a8027001400480131ea2005c02d805701423e1200bc005001e3b3c0098f970d9a3da400a801100123d4400f879b002e3ddc20e817520da3e6200bc005002a007c0078ecf00263e5c36680110f3e21147b480091ea231ec0fc8f950266095c7c28f99091600047c94015800a005400b921f1be1005e00a8009001e005c6df8ddd1bf21b346f180191b6e036c8a4907b1bda372c18f805b004a158409280968033005c00a8df90d9a378c0048ddd001e36fc02b80230c26379c20e84671bf610440fa8ded0cda02ea00bd21f002b00240078f151d4a004c00d8f2701ea002478a800f1d4a004c00d8f27083a005c79d8e7100460084714801520da3cf40fa8019019e3c72010ce7100123c540078ea50026006c793841d002e3cec04f8f2f099241b479e85b108220cac78e802b1e71006e309804f00b6015c79787331ce1005e02d80571e5e0344738400f800a00b400b800f0c3a00cc0188009003600a401a801f00423d447c281f90912275c12b8f988043005c016800f0c3a00c400d8029006a007c01083b50f2e1e543cf87b50f62401401f8037000a003c01680170c3a00c400d8029006a007c3cf90050f2a1ec43cb87b50042002474880490076394201fce891c8a3e2401dc0df0636020a01bc017005a00cc007861d0062006c014803503f212241da801f0012107c33080e31eae275c12b8fa2806b00146fc8df11bda0ed4330841f01c637da014c0050042005c018801b005a003c30e8035005200dc6f8839d1b6d00de0028451005e30ec0864029800a00c400d800f005a00247a8802f1bb9008600b80310036003c016800911a2008401a8029091a15d201ac0050062006c007802d1b5a00bc7254029802e00b446880210062006c007803320f60c7c04c881f091a17dc0fc905305da169c6fc85251bf500860688f8b229222a440982410041006e004858707f605ec0689248801f00cc018802d002e002400d8f811bce3d2471f801f00a6003c3cb8857006a0dc41bb8f830052000414f8f731efa169c1aa4035801e014c0474033803600cc7b18017003605047c04033800a00b400b861d00620024019864502820122019c033000a00b401880091e823dbc77b8de31ed238f4044805303f23db424681331ec900ce018802d002e002400d81090afa0e847a08f6f1eca38f402d810d229218a2016d21f002d0086046831703be037200bc0130216005c029807e802f042c00d8f27002e0ed479c8f3b02663cbc01785f71bb216c40108f3c8053000407e401b8036487c018841d0052011479c8f3b002601fc0168e291e6e41b478e8f3d082201dc797923909120b62014c01b243e00c420e8f3b002601fc0168e2920da3c740298f3d082205d47978fd308fd006e0028029204600c4004801b1eb215940198297096a0c5c819822b086216b4617826920d641a42a48545007608d40b7803f006e03ac0e3803501ca137201fcd11069e126a01dce9100ae0a54129880710b615f47c58e510a963e7201bc63507ce12ba019c029204600c4004803305460ad41ad8051011900ce002801b0052408c0188037001200fc0208c2f00660c5c18682e7077a31b43648d11007618d431983e708c210ca01dc005006200dc0208c2f18da1b246888009008617cc0f0906120ca13dc01d4043806201045ef8549046a00146178c6d047e01ac1ee83db0d46032c0754041801208a418680a2807f006c0188029006e0d6c01f8235005100fe00280bf065a010c364401b806200a401b90230012006c468881306b6023418b85ad2292037201bc0090a9a00dc081401b807e00a40a090230062002420e85ff0082112c0238055235618bc34a80c7046e0a54230863d09fa13dc27890610a4601741ad83c30be641b41cd800501ee013c39081c703d6013402f801b0095017e0028e4b1c8a0bdc729401b8036037c03e87af01710176830862f07fa03b405b87170ec245543278685138901560028047006200a481185ff007e00241bc87070192408c1ad80510c41011e01490230062002419d833f06b6011c028c3170065011e014833b03160ef40498221045101060149023007e00c4004906500a217cc023833f01ba0c5c0204047800a00a401f90650a8a002401880510be6408c2ff80470ae60374383831704621e2411a4047800a00fc014843320ca15142138009006201442f985490e92122481185ff0c5e0f0c0238055200e03aa02ac1710805011e014862f052a0024018814f028203ec3e98317077609a4023804d800a3a0c7498e8d1cf210447444047800a011c025cde31be237ec6ee84111bd9011e0238253100e1edc42d88c102623912023c89b1c6d00fe01486330c6a11845a38433007e1a6409e404183160884049403fa04617fc01883e706b60cec3bd87030c9e0ad403440338b5a0372014c045005200c40048f3b00fe00b47618f1d1e7a05841bb81b506020bac40d88031c52141c79b40299e5e004c20e8f3b00fe00b40148f1c805b048c79d40298822))) (q (q (ReplayFast.packedGroup 4 0x1b439380c08007001c009800f000a000c20e800b1daa184c7c0400ba0f60c7c0038013002a009c0079149001a184c005400d800e004c00a800f1d9200bc763400b9df615842c640038006001600380130012003c00281451cbe3a443098e87083a41b40264005800e004c00a801f004e003c00684c9001602ec002841d002e184c11185431c7e123c7c180011ef9005e0038015001e385c0618ec6800b003c00a8027001a002c05d84c9000e007c0028e171daa04fc3668ed11d7a48fc12b8ed6800b003c00a8027001a002c05d84c9000e004c00f861304463f842a184890b4e00640028f811f063bec3498296800b001400f87950f62009c21990610896166404084610ab6154c5bc8fa5007a3c22006c007002600540078ec91f16004430986cd10e63dcc7b28175083a41b47c6400b800e004c00a8027001e005c20e801d11a6002c01086131f0245e40c5800d046500863478ec6802f001c0098015001e005c76a86cd1d7a00bc763841120da3b5a00bc4c90026005400f80110886088c2448019002e3394783401799ca005a00cc015003e001c00880130f3e21c430984ff21d6148c8308f8320fe3dfa00bd06d1e11001e00980150012003c00b807f1eb23acc00c8f4b00b2161c73c8061000e45247ab8f4901123bba00cc6cd1e82) (ReplayFast.packedGroup 3 0x4c00a8027001e001400e80010006001c00f8ec304ae11f476b808b1f0500160018661083e000407180070026005400f8027001e19b476180bb02c200140fa879f0f361e6476b8fa31162207c3e7800b89fe14a4181834901a6163c36b40058d9a007c75e8e3d1eda3dac27f861123663bda000c00301b6001c0098015003e009c0078ed51d2200443098f8110e62d9c3cb87950cda22bc43887b50f62394406f80011ede00ac7608fa102c23e9429491a316ea3e743a285ab0b5e10fc0ea86d50072124c60b40018006002400a801f001e3b5400880070026184c06d8e911f0219b443981750cd23e941b880010b8a)) (q (ReplayFast.packedGroup 2 0x6c0088f270f36000c78e80051e722de40ba8f3c800b000400a801f0026001c79d800f1d4a006c79380031e3a00443cc87cf0f36207c3cf88b10015000e20e802b019e41b479c8f2f09d63cf2000c015004e003c001841f0cc2000436680e3000a00740068f63002a007c003879f0026003c7699004801b) (q (ReplayFast.packedGroup 1 0x443098f410f3e3d24458841d20da3d6c0018f570a520c0c8f68faf2345000e8368f5b02663d2c22181128003001c0098015003e003c0008f3b1d4a) (ReplayFast.packedGroup 0 0xa801f0012003c0098007000201fc7ac8eb30d9a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30749 : (runProg 6 (evenMask 217) (s30749,get4 s30749 0) p30749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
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
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h35 h50 h51 h57 h66 h67 h77 h82 h99 h114 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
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
  have u52 := (R u51 (R u49 (R u35 Z2578 35) 49) 51)
  have u55 := (R u51 (R u49 (R u35 Z2587 35) 49) 51)
  have u59 := (R u51 (R u49 (R u35 Z2589 35) 49) 51)
  have u19 := (R u51 (R u49 (R u35 Z2591 35) 49) 51)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s30749 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u77 Z763 77),Z4906,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u96 Z1645 96),Z5788,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2410 48),(R Z6883 u59 59),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z267,Z3756,Z267,Z267⟩,⟨Z1130,Z5053,Z1130,Z1130⟩,⟨Z1919,Z6073,Z1919,Z1919⟩,⟨Z2776,Z7121,Z2776,Z2776⟩⟩,⟨⟨Z392,Z4056,Z392,Z392⟩,⟨Z1307,Z5217,Z1307,Z1307⟩,⟨(R u112 Z2076 112),(R Z6402 u19 19),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3046 u115 115),(R (R Z7377 u52 52) u116 116),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z564 u67 67),Z4734,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1501,Z5561,Z1501,Z1501⟩,⟨(R u48 Z2247 48),Z6633,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7757 u52 52) u59 59) u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3561,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u82 Z920 82),Z4926,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5842,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2460 48),(R Z6959 u19 19),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R Z298 u66 66),Z3828,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1180,Z5089,Z1180,Z1180⟩,⟨Z1954,Z6126,Z1954,Z1954⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z7219 u19 19),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z471,Z4172,Z471,Z471⟩,⟨(R Z1383 u59 59),Z5258,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2135,Z6454,Z2135,Z2135⟩,⟨Z3108,(R Z7587 u19 19),Z3108,Z3108⟩⟩,⟨⟨Z617,Z4758,Z617,Z617⟩,⟨(R u32 Z1533 32),Z5623,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2286 112),Z6708,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3328,(R (R (R Z7840 u52 52) u59 59) u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z185,Z3637,Z185,Z185⟩,⟨(R u82 Z1017 82),Z4979,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u51 (R u35 Z1775 35) 51),Z5883,(R u51 (R u35 Z1775 35) 51),(R u51 (R u35 Z1775 35) 51)⟩,⟨(R u112 Z2480 112),(R Z6999 u59 59),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z328,Z3864,Z328,Z328⟩,⟨(R u32 Z1209 32),Z5129,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1976,(R Z6182 u19 19),Z1976,Z1976⟩,⟨(R u113 Z2934 113),Z7245,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z497,Z4400,Z497,Z497⟩,⟨Z1407,Z5296,Z1407,Z1407⟩,⟨Z2172,(R (R Z6512 u52 52) u116 116),Z2172,Z2172⟩,⟨Z3157,(R (R Z7637 u52 52) u116 116),Z3157,Z3157⟩⟩,⟨⟨(R u77 Z664 77),Z4780,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u32 Z1574 32),Z5671,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u77 Z2339 77),(R Z6762 u59 59),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3677,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1089 u81 81),Z5020,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R Z1869 u99 99) u116 116),Z6020,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7050,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z356,Z3882,Z356,Z356⟩,⟨(R u96 Z1245 96),Z5164,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),Z6230,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2985,(R Z7325 u19 19),Z2985,Z2985⟩⟩,⟨⟨Z531,Z4600,Z531,Z531⟩,⟨(R u96 Z1445 96),Z5453,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u35 Z2204 35),Z6557,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3207,Z7689,Z3207,Z3207⟩⟩,⟨⟨(R u77 Z704 77),Z4850,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u96 Z1607 96),Z5726,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2377 112),Z6831,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3525,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z767,Z4911,Z767,Z767⟩,⟨(R u96 Z1649 96),Z5805,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2429 112),Z6891,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z276,Z3760,Z276,Z276⟩,⟨Z1137,Z5059,Z1137,Z1137⟩,⟨Z1924,(R (R Z6080 u52 52) u116 116),Z1924,Z1924⟩,⟨(R Z2783 u114 114),(R (R Z7146 u52 52) u116 116),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R u65 Z434 65),Z4084,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u82 Z1335 82),Z5228,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6410 u19 19),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3051 u115 115),(R (R Z7387 u52 52) u116 116),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z569,Z4740,Z569,Z569⟩,⟨(R u77 Z1506 77),Z5591,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u48 Z2255 48),(R Z6646 u59 59),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7805 u52 52) u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z148,Z3579,Z148,Z148⟩,⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4930,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5851,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2465 48),(R (R (R Z6965 u19 19) u52 52) u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z303,Z3832,Z303,Z303⟩,⟨Z1186,Z5105,Z1186,Z1186⟩,⟨Z1960,Z6138,Z1960,Z1960⟩,⟨(R Z2864 u55 55),(R Z7224 u19 19),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z475,Z4200,Z475,Z475⟩,⟨Z1394,Z5268,Z1394,Z1394⟩,⟨Z2146,(R (R Z6470 u52 52) u116 116),Z2146,Z2146⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7594 u19 19),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z648 77),Z4763,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1547 96),Z5636,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2300,Z6720,Z2300,Z2300⟩,Z3337⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3651,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u82 Z1029 82),Z4985,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5956,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u112 Z2484 112),Z7015,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z335,Z3870,Z335,Z335⟩,⟨(R u32 Z1216 32),Z5139,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u35 Z1990 35),Z6194,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z2942,(R (R Z7266 u52 52) u116 116),Z2942,Z2942⟩⟩,⟨⟨(R Z506 u66 66),Z4488,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1412,Z5300,Z1412,Z1412⟩,⟨Z2180,(R Z6526 u59 59),Z2180,Z2180⟩,⟨Z3165,(R (R Z7646 u52 52) u116 116),Z3165,Z3165⟩⟩,⟨⟨(R u77 Z668 77),Z4803,(R u77 Z668 77),(R u77 Z668 77)⟩,⟨(R u32 Z1578 32),Z5693,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2349 48),Z6772,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3699,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,Z5027,Z1095,Z1095⟩,⟨Z1880,Z6036,Z1880,Z1880⟩,⟨(R u113 Z2726 113),(R (R Z7062 u52 52) u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z365,Z3976,Z365,Z365⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5176,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2047 48),Z6253,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2994 u114 114),(R Z7331 u19 19),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z538 u9 9),Z4628,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1452 96),Z5463,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2225,Z6565,Z2225,Z2225⟩,⟨(R Z3234 u59 59),(R (R Z7712 u52 52) u116 116),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z723,Z4861,Z723,Z723⟩,⟨(R u32 Z1628 32),Z5737,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2387 112),(R Z6846 u59 59),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3533,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4915,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1653 96),Z5815,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2433 112),Z6905,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z283,Z3764,Z283,Z283⟩,⟨Z1141,Z5065,Z1141,Z1141⟩,⟨Z1937,Z6092,Z1937,Z1937⟩,⟨(R u119 Z2822 119),(R (R (R Z7161 u52 52) u59 59) u116 116),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4120,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u82 Z1347 82),Z5239,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2112,(R (R (R Z6428 u19 19) u52 52) u116 116),Z2112,Z2112⟩,⟨(R (R Z3077 u52 52) u59 59),(R Z7570 u19 19),(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨Z593,Z4745,Z593,Z593⟩,⟨(R u77 Z1511 77),Z5610,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u112 Z2269 112),(R (R Z6662 u52 52) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3317,(R Z7817 u59 59),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z158,Z3615,Z158,Z158⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4934,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1759 u114 114),Z5861,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2472 112),Z6972,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z309,Z3849,Z309,Z309⟩,⟨(R u119 Z1190 119),Z5117,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1967,Z6150,Z1967,Z1967⟩,⟨(R u119 Z2870 119),Z7230,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R Z480 u9 9),Z4228,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1399,Z5279,Z1399,Z1399⟩,⟨Z2158,Z6484,Z2158,Z2158⟩,⟨Z3137,(R (R (R Z7612 u19 19) u52 52) u116 116),Z3137,Z3137⟩⟩,⟨⟨(R u77 Z653 77),Z4771,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1557 96),Z5642,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2312,Z6730,Z2312,Z2312⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3660,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1064 u17 17) u53 53),Z4993,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u35 Z1822 35),Z5986,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u113 Z2516 113),(R (R (R Z7025 u52 52) u59 59) u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z346,Z3874,Z346,Z346⟩,⟨(R u96 Z1229 96),Z5150,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2017 119),(R (R Z6210 u52 52) u116 116),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2962,(R (R Z7278 u52 52) u116 116),Z2962,Z2962⟩⟩,⟨⟨(R Z511 u66 66),Z4528,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1420 32),Z5309,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2184,Z6541,Z2184,Z2184⟩,⟨Z3181,(R (R Z7667 u52 52) u116 116),Z3181,Z3181⟩⟩,⟨⟨Z689,Z4812,Z689,Z689⟩,⟨(R u96 Z1599 96),Z5706,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2359 48),Z6778,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3418⟩⟩,⟨⟨⟨Z247,Z3706,Z247,Z247⟩,⟨Z1111,Z5037,Z1111,Z1111⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6052 u19 19),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2750,(R (R (R Z7101 u19 19) u52 52) u116 116),Z2750,Z2750⟩⟩,⟨⟨Z378,Z3996,Z378,Z378⟩,⟨Z1283,Z5182,Z1283,Z1283⟩,⟨(R u112 Z2061 112),Z6266,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3026,Z7340,Z3026,Z3026⟩⟩,⟨⟨Z545,Z4668,Z545,Z545⟩,⟨Z1466,Z5482,Z1466,Z1466⟩,⟨(R Z2236 u99 99),(R (R Z6606 u52 52) u116 116),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3250,(R (R Z7722 u52 52) u116 116),Z3250,Z3250⟩⟩,⟨⟨Z744,Z4875,Z744,Z744⟩,⟨(R u32 Z1633 32),Z5757,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2401,(R (R Z6863 u52 52) u116 116),Z2401,Z2401⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3555,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4922,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1657 96),Z5834,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2437 112),(R Z6915 u59 59),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z293,Z3817,Z293,Z293⟩,⟨(R (R Z1173 u19 19) u55 55),Z5069,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨Z1945,Z6102,Z1945,Z1945⟩,⟨(R u119 Z2829 119),(R (R Z7182 u52 52) u116 116),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4152,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u82 Z1351 82),Z5249,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2130,(R (R Z6442 u19 19) u59 59),Z2130,Z2130⟩,⟨(R Z3100 u116 116),(R (R Z7576 u19 19) u59 59),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z607,Z4752,Z607,Z607⟩,⟨(R u32 Z1522 32),Z5616,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2279 112),(R (R Z6672 u52 52) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3323,(R (R Z7822 u52 52) u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z163,Z3619,Z163,Z163⟩,⟨(R (R Z1010 u18 18) u19 19),Z4957,(R (R Z1010 u18 18) u19 19),(R (R Z1010 u18 18) u19 19)⟩,⟨(R u35 Z1770 35),Z5870,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2476 112),(R Z6980 u59 59),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z321,Z3860,Z321,Z321⟩,⟨(R u119 Z1194 119),Z5125,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1972,Z6166,Z1972,Z1972⟩,⟨(R u113 Z2927 113),Z7238,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z486,Z4288,Z486,Z486⟩,⟨Z1403,Z5292,Z1403,Z1403⟩,⟨Z2167,Z6494,Z2167,Z2167⟩,⟨Z3152,(R (R (R Z7620 u19 19) u52 52) u116 116),Z3152,Z3152⟩⟩,⟨⟨(R u77 Z658 77),Z4776,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1561 96),Z5656,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u77 Z2331 77),(R Z6751 u19 19),(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3666,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1070,Z5013,Z1070,Z1070⟩,⟨(R (R Z1865 u99 99) u116 116),Z6004,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u113 Z2712 113),Z7042,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3878,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1238 96),Z5158,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2025 u99 99),Z6222,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7320 u19 19),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z519,Z4568,Z519,Z519⟩,⟨(R u32 Z1431 32),Z5414,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2188,(R (R Z6548 u52 52) u116 116),Z2188,Z2188⟩,⟨Z3190,(R (R (R Z7676 u52 52) u59 59) u116 116),Z3190,Z3190⟩⟩,⟨⟨(R Z695 u13 13),Z4828,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1603 96),Z5713,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z6812 u19 19) u52 52) u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3433⟩⟩,⟨⟨⟨Z261,Z3733,Z261,Z261⟩,⟨(R u82 Z1126 82),Z5045,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z1905,Z6062,Z1905,Z1905⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7112 u52 52) u116 116),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z383,Z4028,Z383,Z383⟩,⟨(R Z1302 u81 81),Z5213,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2070 112),Z6282,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3037,Z7348,Z3037,Z3037⟩⟩,⟨⟨(R Z559 u67 67),Z4708,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R Z1490 u13 13),Z5508,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R Z2240 u99 99),(R Z6622 u59 59),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u119 Z3255 119),Z7751,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R Z748 u13 13),Z4889,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u32 Z1639 32),Z5779,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2405 48),(R (R (R Z6872 u52 52) u59 59) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u77 Z764 77),Z4907,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u96 Z1646 96),Z5797,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2411 48),Z6884,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z269,Z3757,Z269,Z269⟩,⟨Z1131,Z5056,Z1131,Z1131⟩,⟨Z1920,Z6074,Z1920,Z1920⟩,⟨Z2780,(R (R Z7122 u52 52) u116 116),Z2780,Z2780⟩⟩,⟨⟨Z403,Z4064,Z403,Z403⟩,⟨Z1317,Z5221,Z1317,Z1317⟩,⟨Z2083,(R Z6404 u19 19),Z2083,Z2083⟩,⟨(R Z3047 u115 115),(R (R Z7383 u52 52) u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z565,Z4736,Z565,Z565⟩,⟨(R u77 Z1502 77),Z5583,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2248 48),Z6634,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7758 u52 52) u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3564,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4927,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1712,Z5845,Z1712,Z1712⟩,⟨(R u48 Z2461 48),(R Z6960 u19 19),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z299 u66 66),Z3829,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u119 Z1181 119),Z5092,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1955,Z6129,Z1955,Z1955⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7220 u19 19),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z472,Z4184,Z472,Z472⟩,⟨(R (R Z1385 u19 19) u59 59),Z5259,(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,⟨Z2136,Z6462,Z2136,Z2136⟩,⟨Z3109,(R Z7589 u19 19),Z3109,Z3109⟩⟩,⟨⟨(R u77 Z645 77),Z4760,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u32 Z1534 32),Z5624,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2287 112),Z6714,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3331,(R (R Z7841 u52 52) u116 116),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z186,Z3639,Z186,Z186⟩,⟨(R u82 Z1018 82),Z4981,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u51 (R u35 Z1782 35) 51),Z5923,(R u51 (R u35 Z1782 35) 51),(R u51 (R u35 Z1782 35) 51)⟩,⟨(R u112 Z2481 112),Z7000,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z329,Z3866,Z329,Z329⟩,⟨(R u32 Z1210 32),Z5132,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1977,Z6186,Z1977,Z1977⟩,⟨(R u113 Z2936 113),(R Z7246 u59 59),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z498,Z4432,Z498,Z498⟩,⟨Z1409,Z5297,Z1409,Z1409⟩,⟨Z2176,Z6514,Z2176,Z2176⟩,⟨Z3158,Z7638,Z3158,Z3158⟩⟩,⟨⟨(R u77 Z665 77),Z4782,(R u77 Z665 77),(R u77 Z665 77)⟩,⟨(R u32 Z1575 32),Z5678,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u77 Z2340 77),(R Z6766 u19 19),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3679,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1091 u81 81),Z5022,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1870 u116 116),Z6030,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z7055 u19 19),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z357,Z3883,Z357,Z357⟩,⟨(R u96 Z1247 96),Z5166,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2041 48),(R Z6241 u19 19),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2988,(R (R (R Z7326 u19 19) u52 52) u116 116),Z2988,Z2988⟩⟩,⟨⟨(R Z533 u9 9),Z4604,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1446 96),Z5455,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2212 u59 59),Z6558,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3208,(R (R Z7691 u52 52) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u77 Z705 77),Z4853,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1608 96),Z5727,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2378 112),(R (R Z6833 u52 52) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3527,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z770,Z4912,Z770,Z770⟩,⟨(R u96 Z1650 96),Z5809,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2430 112),Z6893,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z277,Z3761,Z277,Z277⟩,⟨(R u82 Z1138 82),Z5061,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1930,Z6082,Z1930,Z1930⟩,⟨(R Z2785 u114 114),Z7151,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4088,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u82 Z1338 82),Z5229,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6418 u19 19),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3073 u52 52) u59 59),Z7391,(R (R Z3073 u52 52) u59 59),(R (R Z3073 u52 52) u59 59)⟩⟩,⟨⟨Z588,Z4742,Z588,Z588⟩,⟨(R u77 Z1508 77),Z5592,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2259 48),Z6649,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7806 u52 52) u59 59) u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z152,Z3591,Z152,Z152⟩,⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4931,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5852,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2467 48),(R Z6966 u19 19),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z304,Z3842,Z304,Z304⟩,⟨(R u119 Z1187 119),Z5106,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1962,Z6142,Z1962,Z1962⟩,⟨(R (R Z2865 u52 52) u55 55),(R (R Z7225 u19 19) u59 59),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z476,Z4212,Z476,Z476⟩,⟨Z1395,Z5269,Z1395,Z1395⟩,⟨Z2153,(R (R Z6472 u52 52) u116 116),Z2153,Z2153⟩,⟨Z3132,(R (R Z7595 u19 19) u59 59),Z3132,Z3132⟩⟩,⟨⟨(R u77 Z650 77),Z4767,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u96 Z1548 96),Z5637,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2301,Z6724,Z2301,Z2301⟩,Z3339⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3654,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1040 u116 116),Z4986,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1818,Z5958,Z1818,Z1818⟩,⟨(R u112 Z2485 112),(R (R Z7016 u52 52) u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z336,Z3871,Z336,Z336⟩,⟨(R u32 Z1218 32),Z5141,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2001 u55 55),Z6202,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2946,Z7269,Z2946,Z2946⟩⟩,⟨⟨(R Z507 u66 66),Z4492,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1413,Z5301,Z1413,Z1413⟩,⟨Z2181,Z6530,Z2181,Z2181⟩,⟨Z3167,(R (R Z7661 u52 52) u116 116),Z3167,Z3167⟩⟩,⟨⟨(R u77 Z669 77),Z4804,(R u77 Z669 77),(R u77 Z669 77)⟩,⟨(R u32 Z1579 32),Z5697,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2350 48),(R (R Z6773 u52 52) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3399⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z3701,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1098,Z5028,Z1098,Z1098⟩,⟨(R (R Z1892 u33 33) u53 53),Z6038,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2734,Z7067,Z2734,Z2734⟩⟩,⟨⟨Z366,Z3980,Z366,Z366⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5177,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),Z6255,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2996 u114 114),Z7332,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z539,Z4652,Z539,Z539⟩,⟨(R u96 Z1456 96),Z5464,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2228,Z6566,Z2228,Z2228⟩,⟨(R Z3235 u55 55),(R (R Z7718 u52 52) u116 116),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z724,Z4866,Z724,Z724⟩,⟨(R u32 Z1629 32),Z5749,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2388 112),Z6847,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3536,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4916,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1654 96),Z5816,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2434 112),Z6906,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z287,Z3810,Z287,Z287⟩,⟨Z1145,Z5066,Z1145,Z1145⟩,⟨Z1940,(R Z6094 u59 59),Z1940,Z1940⟩,⟨(R u119 Z2823 119),(R (R Z7162 u52 52) u116 116),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u65 Z446 65),Z4124,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u82 Z1348 82),Z5240,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2113,(R Z6430 u19 19),Z2113,Z2113⟩,⟨(R Z3078 u52 52),(R Z7571 u19 19),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z594,Z4746,Z594,Z594⟩,⟨(R u77 Z1512 77),Z5611,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u112 Z2273 112),(R (R Z6664 u52 52) u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3318,(R (R Z7818 u52 52) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z159,Z3616,Z159,Z159⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4935,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5862,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2473 112),Z6974,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z310,Z3854,Z310,Z310⟩,⟨Z1191,Z5118,Z1191,Z1191⟩,⟨Z1969,Z6152,Z1969,Z1969⟩,⟨(R Z2892 u116 116),(R (R Z7232 u52 52) u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R Z481 u9 9),Z4232,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1400,Z5284,Z1400,Z1400⟩,⟨Z2159,(R Z6486 u59 59),Z2159,Z2159⟩,⟨Z3141,(R Z7615 u19 19),Z3141,Z3141⟩⟩,⟨⟨(R u77 Z654 77),Z4773,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1558 96),Z5646,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2318 u13 13),Z6732,(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3661,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1065 u17 17) u53 53),Z5000,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u35 Z1825 35),Z5990,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u113 Z2518 113),(R (R Z7026 u52 52) u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3875,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1232 96),Z5151,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2018,(R (R Z6212 u52 52) u116 116),Z2018,Z2018⟩,⟨Z2965,(R (R Z7280 u52 52) u116 116),Z2965,Z2965⟩⟩,⟨⟨Z512,Z4556,Z512,Z512⟩,⟨(R u32 Z1425 32),Z5311,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2185,Z6542,Z2185,Z2185⟩,⟨Z3182,Z7670,Z3182,Z3182⟩⟩,⟨⟨(R Z692 u13 13),Z4816,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1600 96),Z5707,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),(R Z6806 u19 19),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3420⟩⟩,⟨⟨⟨Z249,Z3708,Z249,Z249⟩,⟨(R Z1121 u18 18),Z5040,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6054,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2754,Z7107,Z2754,Z2754⟩⟩,⟨⟨Z379,Z4008,Z379,Z379⟩,⟨Z1287,Z5189,Z1287,Z1287⟩,⟨(R u112 Z2064 112),(R (R Z6270 u52 52) u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3029,(R Z7341 u59 59),Z3029,Z3029⟩⟩,⟨⟨Z548,Z4672,Z548,Z548⟩,⟨Z1477,Z5494,Z1477,Z1477⟩,⟨(R Z2237 u99 99),(R (R Z6608 u52 52) u116 116),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u119 Z3252 119),(R (R Z7742 u52 52) u116 116),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R Z745 u13 13),Z4877,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u32 Z1634 32),Z5759,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2402 48),Z6866,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3557,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4923,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1658 96),Z5837,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2456 48),(R Z6919 u19 19),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R Z294 u66 66),Z3823,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1175,Z5070,Z1175,Z1175⟩,⟨Z1948,Z6106,Z1948,Z1948⟩,⟨(R u119 Z2833 119),(R Z7215 u19 19),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u65 Z452 65),Z4160,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u82 Z1353 82),Z5254,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2131,(R Z6445 u19 19),Z2131,Z2131⟩,⟨(R Z3103 u116 116),(R Z7577 u19 19),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z612,Z4754,Z612,Z612⟩,⟨(R u32 Z1523 32),Z5618,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2280 112),Z6680,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3325,Z7831,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z164,Z3620,Z164,Z164⟩,⟨(R (R Z1014 u19 19) u52 52),Z4970,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨(R u51 (R u35 Z1771 35) 51),Z5871,(R u51 (R u35 Z1771 35) 51),(R u51 (R u35 Z1771 35) 51)⟩,⟨(R u112 Z2477 112),Z6984,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z322,Z3861,Z322,Z322⟩,⟨Z1195,Z5126,Z1195,Z1195⟩,⟨Z1973,Z6170,Z1973,Z1973⟩,⟨(R u113 Z2928 113),Z7240,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z488,Z4344,Z488,Z488⟩,⟨Z1404,Z5293,Z1404,Z1404⟩,⟨Z2169,Z6502,Z2169,Z2169⟩,⟨Z3153,(R (R (R (R Z7621 u19 19) u52 52) u59 59) u116 116),Z3153,Z3153⟩⟩,⟨⟨(R u77 Z659 77),Z4777,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨Z1570,Z5662,Z1570,Z1570⟩,⟨Z2332,Z6753,Z2332,Z2332⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3668,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1076,Z5014,Z1076,Z1076⟩,⟨(R Z1866 u99 99),(R (R Z6006 u52 52) u116 116),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u113 Z2713 113),Z7043,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3879,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1241 96),Z5159,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2032 48),Z6224,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2973,(R Z7321 u19 19),Z2973,Z2973⟩⟩,⟨⟨Z520,Z4584,Z520,Z520⟩,⟨(R u32 Z1432 32),Z5417,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2189,Z6549,Z2189,Z2189⟩,⟨Z3192,(R (R Z7677 u52 52) u116 116),Z3192,Z3192⟩⟩,⟨⟨Z697,Z4837,Z697,Z697⟩,⟨(R u96 Z1604 96),Z5715,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),Z6819,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3434⟩⟩,⟨⟨⟨Z262,Z3735,Z262,Z262⟩,⟨(R u82 Z1127 82),Z5046,(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨Z1911,Z6064,Z1911,Z1911⟩,⟨Z2762,(R Z7116 u59 59),Z2762,Z2762⟩⟩,⟨⟨Z385,Z4044,Z385,Z385⟩,⟨(R Z1304 u81 81),Z5214,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u112 Z2071 112),Z6284,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3038,(R (R Z7356 u52 52) u116 116),Z3038,Z3038⟩⟩,⟨⟨(R Z560 u67 67),Z4720,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u77 Z1498 77),Z5516,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R Z2241 u99 99),Z6626,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3256,(R Z7752 u59 59),Z3256,Z3256⟩⟩,⟨⟨Z749,Z4900,Z749,Z749⟩,⟨(R u32 Z1642 32),Z5782,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2406 48),(R (R Z6873 u52 52) u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3522,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u77 Z765 77),Z4909,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u96 Z1647 96),Z5800,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2427,(R Z6888 u19 19),Z2427,Z2427⟩⟩,⟨⟨Z270,Z3758,Z270,Z270⟩,⟨(R u82 Z1133 82),Z5057,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1922,Z6076,Z1922,Z1922⟩,⟨(R Z2781 u114 114),Z7129,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z404,Z4068,Z404,Z404⟩,⟨(R Z1329 u18 18),Z5225,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2084,(R Z6406 u19 19),Z2084,Z2084⟩,⟨(R Z3049 u115 115),(R (R Z7385 u52 52) u116 116),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z567,Z4737,Z567,Z567⟩,⟨(R u77 Z1504 77),Z5588,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u48 Z2249 48),Z6641,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7797 u52 52) u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3566,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4928,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1723,Z5846,Z1723,Z1723⟩,⟨(R u48 Z2462 48),(R Z6961 u19 19),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,⟨(R u119 Z1184 119),Z5094,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1956,Z6130,Z1956,Z1956⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R (R Z7221 u19 19) u52 52) u116 116),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z473,Z4188,Z473,Z473⟩,⟨Z1388,Z5261,Z1388,Z1388⟩,⟨Z2144,Z6466,Z2144,Z2144⟩,⟨Z3115,(R Z7590 u19 19),Z3115,Z3115⟩⟩,⟨⟨(R u77 Z646 77),Z4761,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u32 Z1535 32),Z5625,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2292,(R Z6718 u19 19),Z2292,Z2292⟩,⟨Z3333,(R (R (R Z7842 u52 52) u59 59) u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z187,Z3641,Z187,Z187⟩,⟨Z1021,Z4982,Z1021,Z1021⟩,⟨(R u51 (R u35 Z1784 35) 51),Z5934,(R u51 (R u35 Z1784 35) 51),(R u51 (R u35 Z1784 35) 51)⟩,⟨(R u112 Z2482 112),(R (R Z7010 u52 52) u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z330,Z3868,Z330,Z330⟩,⟨(R u32 Z1212 32),Z5137,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u35 Z1978 35),Z6190,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨(R u113 Z2937 113),Z7249,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z501,Z4436,Z501,Z501⟩,⟨Z1410,Z5298,Z1410,Z1410⟩,⟨Z2177,Z6522,Z2177,Z2177⟩,⟨Z3163,(R Z7641 u59 59),Z3163,Z3163⟩⟩,⟨⟨(R u77 Z666 77),Z4783,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨(R u32 Z1576 32),Z5679,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u77 Z2341 77),Z6768,(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3394⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3688,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R Z1093 u81 81),Z5023,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1871,Z6031,Z1871,Z1871⟩,⟨(R u113 Z2724 113),Z7057,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z359,Z3885,Z359,Z359⟩,⟨Z1254,Z5172,Z1254,Z1254⟩,⟨(R u48 Z2044 48),(R Z6244 u19 19),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2991,(R Z7327 u19 19),Z2991,Z2991⟩⟩,⟨⟨(R Z534 u9 9),Z4616,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1450 96),Z5459,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2218,Z6560,Z2218,Z2218⟩,⟨Z3210,(R (R Z7706 u52 52) u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u77 Z706 77),Z4859,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1624,Z5730,Z1624,Z1624⟩,⟨(R u112 Z2385 112),Z6840,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3528,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z775,Z4913,Z775,Z775⟩,⟨(R u96 Z1651 96),Z5810,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2431 112),(R (R Z6895 u52 52) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z281,Z3762,Z281,Z281⟩,⟨(R u82 Z1139 82),Z5063,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1931,Z6084,Z1931,Z1931⟩,⟨(R Z2786 u114 114),(R (R Z7152 u52 52) u116 116),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u65 Z440 65),Z4096,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u82 Z1341 82),Z5230,(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6422 u19 19),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3074 u52 52) u59 59),(R Z7397 u59 59),(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩,⟨⟨Z590,Z4743,Z590,Z590⟩,⟨(R u77 Z1509 77),Z5597,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R u48 Z2260 48),Z6650,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7807 u52 52) u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z154,Z3613,Z154,Z154⟩,⟨Z967,Z4932,Z967,Z967⟩,⟨(R (R Z1737 u33 33) u50 50),Z5855,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2469 48),(R Z6968 u19 19),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z306,Z3847,Z306,Z306⟩,⟨Z1188,Z5107,Z1188,Z1188⟩,⟨Z1963,(R (R Z6146 u52 52) u116 116),Z1963,Z1963⟩,⟨(R Z2866 u52 52),(R Z7226 u19 19),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z478,Z4216,Z478,Z478⟩,⟨Z1397,Z5271,Z1397,Z1397⟩,⟨Z2155,Z6474,Z2155,Z2155⟩,⟨Z3134,(R Z7596 u19 19),Z3134,Z3134⟩⟩,⟨⟨(R u77 Z651 77),Z4769,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u96 Z1549 96),Z5638,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2306,(R (R Z6725 u52 52) u116 116),Z2306,Z2306⟩,Z3341⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3656,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1042,Z4990,Z1042,Z1042⟩,⟨(R u35 Z1819 35),Z5962,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u112 Z2487 112),Z7019,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z340,Z3872,Z340,Z340⟩,⟨(R u32 Z1219 32),Z5147,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2006 119),Z6205,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2958,Z7271,Z2958,Z2958⟩⟩,⟨⟨(R Z509 u66 66),Z4512,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1414 32),Z5302,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2182,Z6537,Z2182,Z2182⟩,⟨Z3175,Z7664,Z3175,Z3175⟩⟩,⟨⟨(R u77 Z670 77),Z4805,(R u77 Z670 77),(R u77 Z670 77)⟩,⟨(R u32 Z1580 32),Z5701,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),Z6774,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3412⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3703,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1103,Z5030,Z1103,Z1103⟩,⟨(R Z1893 u33 33),Z6040,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2748,(R Z7095 u19 19),Z2748,Z2748⟩⟩,⟨⟨Z374,Z3984,Z374,Z374⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5178,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2050 48),Z6261,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2997 u114 114),Z7335,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z541,Z4656,Z541,Z541⟩,⟨(R u96 Z1457 96),Z5473,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2231,Z6601,Z2231,Z2231⟩,⟨(R (R Z3236 u55 55) u59 59),(R (R Z7720 u52 52) u116 116),(R (R Z3236 u55 55) u59 59),(R (R Z3236 u55 55) u59 59)⟩⟩,⟨⟨Z741,Z4868,Z741,Z741⟩,⟨(R u32 Z1630 32),Z5752,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2389 112),(R (R Z6857 u52 52) u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3538,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4919,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1655 96),Z5830,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2435 112),Z6910,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z288,Z3813,Z288,Z288⟩,⟨Z1148,Z5067,Z1148,Z1148⟩,⟨Z1942,Z6098,Z1942,Z1942⟩,⟨(R u119 Z2827 119),Z7178,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨(R u65 Z447 65),Z4140,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,Z5241,Z1349,Z1349⟩,⟨Z2115,(R Z6438 u19 19),Z2115,Z2115⟩,⟨Z3081,(R (R (R Z7572 u19 19) u52 52) u116 116),Z3081,Z3081⟩⟩,⟨⟨Z595,Z4750,Z595,Z595⟩,⟨Z1514,Z5612,Z1514,Z1514⟩,⟨(R u112 Z2274 112),(R (R (R Z6666 u52 52) u59 59) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3319,(R (R Z7820 u52 52) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z161,Z3617,Z161,Z161⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4936,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5865,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2474 112),Z6975,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z315,Z3858,Z315,Z315⟩,⟨(R u119 Z1192 119),Z5120,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1970,Z6158,Z1970,Z1970⟩,⟨(R u113 Z2921 113),(R Z7236 u59 59),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z483 u9 9),Z4236,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1401,Z5286,Z1401,Z1401⟩,⟨Z2162,Z6490,Z2162,Z2162⟩,⟨Z3144,(R (R Z7616 u19 19) u59 59),Z3144,Z3144⟩⟩,⟨⟨(R u77 Z656 77),Z4774,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u96 Z1559 96),Z5649,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2319 u13 13),Z6738,(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3663,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1067 u17 17) u53 53),Z5001,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u35 Z1827 35),Z5998,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R Z7040 u19 19),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩⟩,⟨⟨(R Z348 u67 67),Z3876,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1235 96),Z5156,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2019 119),Z6216,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R (R Z7281 u52 52) u59 59) u116 116),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z517,Z4560,Z517,Z517⟩,⟨(R u32 Z1426 32),Z5312,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2186,Z6543,Z2186,Z2186⟩,⟨Z3184,(R (R Z7673 u52 52) u116 116),Z3184,Z3184⟩⟩,⟨⟨(R Z693 u13 13),Z4817,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u96 Z1601 96),Z5708,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),(R Z6808 u19 19),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3424⟩⟩,⟨⟨⟨Z258,Z3710,Z258,Z258⟩,⟨(R u82 Z1122 82),Z5041,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z1899,Z6058,Z1899,Z1899⟩,⟨(R (R Z2755 u50 50) u53 53),Z7108,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z380,Z4012,Z380,Z380⟩,⟨Z1292,Z5192,Z1292,Z1292⟩,⟨(R u112 Z2065 112),(R (R Z6272 u52 52) u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3031,Z7345,Z3031,Z3031⟩⟩,⟨⟨Z550,Z4688,Z550,Z550⟩,⟨Z1479,Z5501,Z1479,Z1479⟩,⟨Z2238,Z6610,Z2238,Z2238⟩,⟨Z3253,Z7747,Z3253,Z3253⟩⟩,⟨⟨(R Z746 u13 13),Z4878,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u32 Z1636 32),Z5760,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2403 48),(R (R Z6869 u52 52) u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3559,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4924,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5838,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2457 48),Z6921,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R Z295 u66 66),Z3826,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1177,Z5071,Z1177,Z1177⟩,⟨Z1950,(R Z6118 u19 19),Z1950,Z1950⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z7216 u19 19),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z459,Z4164,Z459,Z459⟩,⟨Z1356,Z5255,Z1356,Z1356⟩,⟨Z2133,(R Z6446 u19 19),Z2133,Z2133⟩,⟨(R Z3104 u116 116),(R (R (R Z7582 u19 19) u52 52) u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z614,Z4756,Z614,Z614⟩,⟨(R u32 Z1531 32),Z5619,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2281 112),(R Z6682 u59 59),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3326,(R (R (R Z7835 u52 52) u59 59) u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z165,Z3632,Z165,Z165⟩,⟨(R (R Z1015 u18 18) u52 52),Z4973,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u35 Z1772 35),Z5872,(R u35 Z1772 35),(R u35 Z1772 35)⟩,⟨(R u112 Z2478 112),(R (R Z6986 u52 52) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z323,Z3862,Z323,Z323⟩,⟨(R u32 Z1203 32),Z5127,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1974,Z6172,Z1974,Z1974⟩,⟨(R u113 Z2930 113),(R (R Z7242 u52 52) u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z489,Z4388,Z489,Z489⟩,⟨Z1405,Z5294,Z1405,Z1405⟩,⟨Z2170,Z6506,Z2170,Z2170⟩,⟨Z3155,(R (R (R Z7622 u19 19) u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨(R u77 Z660 77),Z4778,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1572,Z5664,Z1572,Z1572⟩,⟨(R u77 Z2336 77),Z6757,(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3670,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1077,Z5015,Z1077,Z1077⟩,⟨(R (R Z1867 u99 99) u116 116),(R (R Z6008 u52 52) u116 116),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u113 Z2714 113),Z7045,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z353,Z3880,Z353,Z353⟩,⟨(R u96 Z1242 96),Z5160,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2035 48),(R Z6228 u59 59),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2975,(R Z7322 u19 19),Z2975,Z2975⟩⟩,⟨⟨Z522,Z4588,Z522,Z522⟩,⟨(R u96 Z1440 96),Z5422,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2193,Z6550,Z2193,Z2193⟩,⟨Z3193,(R Z7685 u59 59),Z3193,Z3193⟩⟩,⟨⟨(R u77 Z702 77),Z4843,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u96 Z1605 96),Z5716,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2375 112),(R (R Z6823 u52 52) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3436⟩⟩,⟨⟨⟨Z263,Z3739,Z263,Z263⟩,⟨(R u82 Z1128 82),Z5049,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z1912,Z6070,Z1912,Z1912⟩,⟨Z2774,Z7118,Z2774,Z2774⟩⟩,⟨⟨Z386,Z4048,Z386,Z386⟩,⟨(R Z1305 u81 81),Z5215,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u112 Z2073 112),(R Z6288 u59 59),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3041,(R (R Z7371 u52 52) u116 116),Z3041,Z3041⟩⟩,⟨⟨(R Z562 u67 67),Z4732,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1499,Z5543,Z1499,Z1499⟩,⟨Z2242,(R (R Z6630 u52 52) u116 116),Z2242,Z2242⟩,⟨Z3260,(R (R Z7754 u52 52) u116 116),Z3260,Z3260⟩⟩,⟨⟨(R u77 Z761 77),Z4903,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u96 Z1643 96),Z5784,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2407 48),(R Z6876 u59 59),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3524,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u77 Z766 77),Z4910,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u96 Z1648 96),Z5801,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2428 112),Z6889,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z272,Z3759,Z272,Z272⟩,⟨(R u82 Z1134 82),Z5058,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1923,(R (R Z6078 u52 52) u116 116),Z1923,Z1923⟩,⟨(R Z2782 u114 114),(R (R Z7131 u52 52) u116 116),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z405,Z4080,Z405,Z405⟩,⟨(R Z1333 u18 18),Z5226,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6409 u19 19),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3050 u115 115),(R (R (R Z7386 u52 52) u59 59) u116 116),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z568,Z4739,Z568,Z568⟩,⟨Z1505,Z5589,Z1505,Z1505⟩,⟨(R u48 Z2254 48),Z6642,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7803 u52 52) u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z141,Z3575,Z141,Z141⟩,⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4929,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1727,Z5849,Z1727,Z1727⟩,⟨(R u48 Z2464 48),(R Z6963 u19 19),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z302,Z3831,Z302,Z302⟩,⟨Z1185,Z5101,Z1185,Z1185⟩,⟨Z1957,Z6132,Z1957,Z1957⟩,⟨Z2840,(R Z7222 u19 19),Z2840,Z2840⟩⟩,⟨⟨Z474,Z4196,Z474,Z474⟩,⟨Z1389,Z5262,Z1389,Z1389⟩,⟨Z2145,(R (R Z6469 u52 52) u116 116),Z2145,Z2145⟩,⟨Z3121,(R (R (R Z7591 u19 19) u52 52) u116 116),Z3121,Z3121⟩⟩,⟨⟨(R u77 Z647 77),Z4762,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1546 96),Z5632,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,Z6719,Z2295,Z2295⟩,Z3335⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3644,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u82 Z1027 82),Z4984,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u51 (R u35 Z1785 35) 51),Z5954,(R u51 (R u35 Z1785 35) 51),(R u51 (R u35 Z1785 35) 51)⟩,⟨(R u112 Z2483 112),(R Z7014 u59 59),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z334,Z3869,Z334,Z334⟩,⟨(R u32 Z1215 32),Z5138,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u35 Z1988 35),Z6193,(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨(R u113 Z2939 113),(R (R Z7251 u52 52) u116 116),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z504,Z4468,Z504,Z504⟩,⟨Z1411,Z5299,Z1411,Z1411⟩,⟨Z2179,Z6524,Z2179,Z2179⟩,⟨Z3164,Z7644,Z3164,Z3164⟩⟩,⟨⟨(R u77 Z667 77),Z4799,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨(R u32 Z1577 32),Z5692,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2342,Z6769,Z2342,Z2342⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3697,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1094 u81 81),Z5024,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1873,Z6034,Z1873,Z1873⟩,⟨(R u113 Z2725 113),Z7060,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z360,Z3886,Z360,Z360⟩,⟨Z1255,Z5173,Z1255,Z1255⟩,⟨(R u48 Z2045 48),Z6248,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2993 u114 114),(R (R Z7330 u19 19) u59 59),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z536 u9 9),Z4620,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1451 96),Z5460,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2219,(R Z6562 u59 59),Z2219,Z2219⟩,⟨(R (R Z3233 u55 55) u59 59),(R Z7710 u59 59),(R (R Z3233 u55 55) u59 59),(R (R Z3233 u55 55) u59 59)⟩⟩,⟨⟨(R u77 Z707 77),Z4860,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u32 Z1627 32),Z5731,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2386 112),(R (R Z6842 u52 52) u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3531,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z777,Z4914,Z777,Z777⟩,⟨(R u96 Z1652 96),Z5813,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2432 112),(R Z6904 u19 19),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z282,Z3763,Z282,Z282⟩,⟨(R u82 Z1140 82),Z5064,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1934,Z6090,Z1934,Z1934⟩,⟨(R u119 Z2821 119),(R (R Z7160 u52 52) u116 116),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u65 Z441 65),Z4100,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u82 Z1342 82),Z5235,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨Z2110,(R (R (R Z6426 u19 19) u52 52) u116 116),Z2110,Z2110⟩,⟨(R Z3075 u59 59),(R Z7568 u19 19),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z591,Z4744,Z591,Z591⟩,⟨Z1510,Z5601,Z1510,Z1510⟩,⟨(R u48 Z2261 48),(R (R Z6656 u52 52) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7811,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z156,Z3614,Z156,Z156⟩,⟨(R (R Z984 u81 81) u115 115),Z4933,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1749,Z5859,Z1749,Z1749⟩,⟨(R u48 Z2471 48),(R (R Z6969 u19 19) u59 59),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z308,Z3848,Z308,Z308⟩,⟨(R u119 Z1189 119),Z5110,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1966,(R (R Z6148 u52 52) u116 116),Z1966,Z1966⟩,⟨(R u119 Z2869 119),Z7228,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z479,Z4220,Z479,Z479⟩,⟨Z1398,Z5277,Z1398,Z1398⟩,⟨Z2156,Z6482,Z2156,Z2156⟩,⟨Z3135,(R (R (R Z7606 u19 19) u52 52) u116 116),Z3135,Z3135⟩⟩,⟨⟨(R u77 Z652 77),Z4770,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u96 Z1556 96),Z5641,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2307,(R Z6729 u59 59),Z2307,Z2307⟩,Z3351⟩⟩,⟨⟨⟨Z194,Z3658,Z194,Z194⟩,⟨Z1044,Z4992,Z1044,Z1044⟩,⟨(R u35 Z1820 35),Z5964,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u113 Z2515 113),(R (R Z7024 u52 52) u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z342,Z3873,Z342,Z342⟩,⟨(R u32 Z1221 32),Z5148,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2007,Z6206,Z2007,Z2007⟩,⟨Z2959,(R (R Z7272 u52 52) u116 116),Z2959,Z2959⟩⟩,⟨⟨(R Z510 u66 66),Z4520,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1419 32),Z5304,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2183,Z6538,Z2183,Z2183⟩,⟨Z3176,(R Z7665 u59 59),Z3176,Z3176⟩⟩,⟨⟨Z671,Z4807,Z671,Z671⟩,⟨(R u32 Z1582 32),Z5704,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),(R Z6777 u59 59),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3704,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1105,Z5036,Z1105,Z1105⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6050 u19 19),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2749,(R Z7097 u19 19),Z2749,Z2749⟩⟩,⟨⟨Z377,Z3992,Z377,Z377⟩,⟨Z1281,Z5181,Z1281,Z1281⟩,⟨(R u112 Z2058 112),Z6265,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2998 u114 114),(R (R Z7337 u52 52) u116 116),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z544,Z4664,Z544,Z544⟩,⟨(R u96 Z1458 96),Z5480,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2234,Z6602,Z2234,Z2234⟩,⟨(R u119 Z3248 119),(R (R (R Z7721 u52 52) u59 59) u116 116),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z742,Z4870,Z742,Z742⟩,⟨(R u32 Z1632 32),Z5753,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2390 112),Z6862,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3553,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4920,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1656 96),Z5831,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2436 112),(R (R Z6911 u52 52) u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z289,Z3816,Z289,Z289⟩,⟨Z1162,Z5068,Z1162,Z1162⟩,⟨Z1943,Z6100,Z1943,Z1943⟩,⟨(R u119 Z2828 119),Z7181,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z4148,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨(R u82 Z1350 82),Z5248,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2119,(R Z6440 u19 19),Z2119,Z2119⟩,⟨Z3082,(R Z7573 u19 19),Z3082,Z3082⟩⟩,⟨⟨Z600,Z4751,Z600,Z600⟩,⟨Z1519,Z5615,Z1519,Z1519⟩,⟨(R u112 Z2275 112),(R (R (R Z6668 u52 52) u59 59) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3321,(R (R (R Z7821 u52 52) u59 59) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z162,Z3618,Z162,Z162⟩,⟨Z989,Z4953,Z989,Z989⟩,⟨(R (R Z1763 u66 66) u114 114),Z5868,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2475 112),(R (R Z6976 u52 52) u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z320,Z3859,Z320,Z320⟩,⟨(R u119 Z1193 119),Z5121,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1971,Z6160,Z1971,Z1971⟩,⟨(R u113 Z2924 113),Z7237,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z484 u9 9),Z4252,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1402,Z5287,Z1402,Z1402⟩,⟨Z2166,Z6493,Z2166,Z2166⟩,⟨Z3151,(R (R (R Z7618 u19 19) u52 52) u116 116),Z3151,Z3151⟩⟩,⟨⟨(R u77 Z657 77),Z4775,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u96 Z1560 96),Z5652,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2327,(R (R Z6742 u52 52) u116 116),Z2327,Z2327⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3665,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1068 u17 17) u53 53),Z5005,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R Z1844 u52 52),Z6002,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7041,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨(R Z349 u67 67),Z3877,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1236 96),Z5157,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2023 119),Z6221,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7282 u52 52) u116 116),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z518,Z4564,Z518,Z518⟩,⟨(R u32 Z1430 32),Z5362,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2187,(R (R Z6546 u52 52) u116 116),Z2187,Z2187⟩,⟨Z3189,(R (R Z7675 u52 52) u116 116),Z3189,Z3189⟩⟩,⟨⟨(R Z694 u13 13),Z4821,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1602 96),Z5712,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2362 48),(R Z6811 u19 19),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3427⟩⟩,⟨⟨⟨Z260,Z3719,Z260,Z260⟩,⟨Z1124,Z5042,Z1124,Z1124⟩,⟨Z1901,Z6061,Z1901,Z1901⟩,⟨(R (R Z2757 u50 50) u53 53),Z7110,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z382,Z4016,Z382,Z382⟩,⟨(R Z1301 u81 81),Z5212,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u112 Z2067 112),Z6276,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3032,(R (R Z7347 u52 52) u116 116),Z3032,Z3032⟩⟩,⟨⟨Z557,Z4692,Z557,Z557⟩,⟨Z1484,Z5505,Z1484,Z1484⟩,⟨(R Z2239 u99 99),Z6618,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u119 Z3254 119),(R (R Z7748 u52 52) u116 116),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R Z747 u13 13),Z4884,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u32 Z1637 32),Z5761,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2404 48),(R (R Z6871 u52 52) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3560,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4925,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5841,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2458 48),(R (R Z6926 u52 52) u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R Z296 u66 66),Z3827,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u119 Z1178 119),Z5072,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1951,Z6122,Z1951,Z1951⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z7217 u19 19),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z470,Z4168,Z470,Z470⟩,⟨Z1360,Z5256,Z1360,Z1360⟩,⟨Z2134,Z6450,Z2134,Z2134⟩,⟨Z3105,(R Z7583 u19 19),Z3105,Z3105⟩⟩,⟨⟨Z616,Z4757,Z616,Z616⟩,⟨(R u32 Z1532 32),Z5620,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2285 112),Z6706,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3327,(R (R Z7836 u52 52) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z184,Z3635,Z184,Z184⟩,⟨(R u82 Z1016 82),Z4974,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u51 (R u35 Z1773 35) 51),Z5879,(R u51 (R u35 Z1773 35) 51),(R u51 (R u35 Z1773 35) 51)⟩,⟨(R u112 Z2479 112),(R (R Z6995 u52 52) u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z326,Z3863,Z326,Z326⟩,⟨(R u32 Z1206 32),Z5128,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1975,(R Z6181 u19 19),Z1975,Z1975⟩,⟨(R u113 Z2933 113),Z7243,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z495,Z4396,Z495,Z495⟩,⟨Z1406,Z5295,Z1406,Z1406⟩,⟨Z2171,(R (R Z6510 u52 52) u116 116),Z2171,Z2171⟩,⟨Z3156,Z7635,Z3156,Z3156⟩⟩,⟨⟨(R u77 Z663 77),Z4779,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u32 Z1573 32),Z5666,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u77 Z2337 77),(R (R Z6758 u52 52) u116 116),(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3385⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3672,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1078,Z5019,Z1078,Z1078⟩,⟨(R (R Z1868 u99 99) u116 116),Z6012,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R Z7047 u52 52) u116 116),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z354,Z3881,Z354,Z354⟩,⟨(R u96 Z1244 96),Z5163,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),Z6229,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2982,(R Z7324 u19 19),Z2982,Z2982⟩⟩,⟨⟨Z529,Z4596,Z529,Z529⟩,⟨(R u96 Z1444 96),Z5436,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2202,Z6552,Z2202,Z2202⟩,⟨Z3206,(R Z7687 u59 59),Z3206,Z3206⟩⟩,⟨⟨(R u77 Z703 77),Z4848,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u96 Z1606 96),Z5724,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),(R Z6827 u59 59),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3437⟩⟩,⟨⟨⟨Z265,Z3752,Z265,Z265⟩,⟨Z1129,Z5050,Z1129,Z1129⟩,⟨Z1918,Z6072,Z1918,Z1918⟩,⟨Z2775,Z7120,Z2775,Z2775⟩⟩,⟨⟨Z391,Z4052,Z391,Z391⟩,⟨(R Z1306 u81 81),Z5216,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u112 Z2074 112),Z6290,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3044,Z7376,Z3044,Z3044⟩⟩,⟨⟨(R Z563 u67 67),Z4733,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u77 Z1500 77),Z5553,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u48 Z2243 48),(R (R Z6632 u52 52) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3264,(R (R Z7756 u52 52) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u77 Z762 77),Z4904,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R u96 Z1644 96),Z5785,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2408 48),(R Z6881 u59 59),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3515⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30749 ok30749)
