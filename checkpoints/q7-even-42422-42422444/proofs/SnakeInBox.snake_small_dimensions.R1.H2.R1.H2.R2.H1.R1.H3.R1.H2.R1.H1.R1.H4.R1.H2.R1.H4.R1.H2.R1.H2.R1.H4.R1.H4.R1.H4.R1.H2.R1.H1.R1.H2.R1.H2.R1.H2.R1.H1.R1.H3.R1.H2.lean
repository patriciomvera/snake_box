import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s18297 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1125977980355592200) (lf 90119) (lf 90119)) (node (lf 12685058205) (lf 1125993373518610470) (lf 12685058205) (lf 12685058205)) (lf 16846250155) (lf 9371864809538799108124)) (node (node (lf 30238650343447) (lf 78072305057806) (lf 30238650343447) (lf 30238650343447)) (node (lf 1486230763086635018) (lf 1062942977796407338) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 139105067032763) (lf 9150666036628746534988)) (node (node (lf 1441961) (lf 115454224138260) (lf 1441961) (lf 1441961)) (lf 64327135158341) (lf 3326245) (lf 88520752660502)) (node (node (lf 134152768102578) (lf 801723204023762966) (lf 134152768102578) (lf 134152768102578)) (lf 8389369885) (lf 3277173) (lf 945849391041364010))) (node (node (node (lf 22541666230281) (lf 97859890610184) (lf 22541666230281) (lf 22541666230281)) (node (lf 1564861) (lf 135247849619494) (lf 1564861) (lf 1564861)) (lf 9298240007367613317292) (lf 9150485872852442087464)) (node (node (lf 48929945329673) (lf 801718802353274894) (lf 48929945329673) (lf 48929945329673)) (node (lf 14027432139) (lf 1107983372787712050) (lf 14027432139) (lf 14027432139)) (lf 9445872513899808129212) (lf 10804690952)) (node (node (lf 26941055131685) (lf 801734195516096532) (lf 26941055131685) (lf 26941055131685)) (lf 119311441748167) (lf 3359035) (lf 93469293232164)) (node (node (lf 135801968418967) (lf 1107967979624923158) (lf 135801968418967) (lf 135801968418967)) (lf 17114587295) (lf 3383707) (lf 1157559256599134258))) (node (node (node (lf 112161730035856) (lf 134148203528200) (lf 112161730035856) (lf 112161730035856)) (node (lf 46734412161093) (lf 1126015363751493670) (lf 46734412161093) (lf 46734412161093)) (lf 1675407238955171892) (lf 9298239971626505338924)) (node (node (lf 1302559) (lf 7305712371992677990414) (lf 1302559) (lf 1302559)) (node (lf 122609439694991) (lf 9076707920249398837318) (lf 122609439694991) (lf 122609439694991)) (lf 3260675) (lf 88520215658510)) (node (node (lf 12819226795) (lf 111057654333460) (lf 12819226795) (lf 12819226795)) (lf 8120901657) (lf 3162443) (lf 93469293232166)) (node (node (lf 9150418326558640242840) (lf 945849385739436068) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 1777825) (lf 7379400274593406222360) (lf 1157554859894734918))) (node (node (node (lf 44531361898505) (lf 108858631045128) (lf 44531361898505) (lf 44531361898505)) (node (lf 14362984647) (lf 9224173771055123808298) (lf 14362984647) (lf 14362984647)) (lf 139654621749462) (lf 9298239979323086733370)) (node (node (lf 160532187676709) (lf 8707809036785230168078) (lf 160532187676709) (lf 160532187676709)) (node (lf 16174948557) (lf 1107996566927245386) (lf 16174948557) (lf 16174948557)) (lf 3293461) (lf 10804838420)) (node (node (lf 168229171806259) (lf 765694402843951126) (lf 168229171806259) (lf 168229171806259)) (lf 138003542139091) (lf 3408225) (lf 10805379110)) (node (node (lf 12550824107) (lf 1098993765584617508) (lf 12550824107) (lf 12550824107)) (lf 7584161865) (lf 7896107267041817853976) (lf 134151224066152)))) (node (node (node (node (lf 2617319431) (lf 4563566600) (lf 2617319431) (lf 2617319431)) (node (lf 4228341807) (lf 945853783786012710) (lf 4228341807) (lf 4228341807)) (lf 68727060930605) (lf 7527091324072197799966)) (node (node (lf 47830836371463) (lf 675618011981463566) (lf 47830836371463) (lf 47830836371463)) (node (lf 129207314784459) (lf 9076897056040585953322) (lf 129207314784459) (lf 129207314784459)) (lf 1135045110511911098) (lf 9372062994310682837068)) (node (node (lf 32438613270539) (lf 137447141048340) (lf 32438613270539) (lf 32438613270539)) (lf 102762974726248130400632852) (lf 3162411) (lf 1157522970835828758)) (node (node (lf 31339772796951) (lf 82470351962134) (lf 31339772796951) (lf 31339772796951)) (lf 14832804045) (lf 3408249) (lf 1157562554597195818))) (node (node (node (lf 9740061028098951421958) (lf 6979616776) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 2105535) (lf 108858631045158) (lf 2105535) (lf 2105535)) (lf 139654084542638) (lf 9371864816135868874792)) (node (node (lf 14698373279) (lf 945833992576614414) (lf 14698373279) (lf 14698373279)) (node (lf 1695823) (lf 1126008766681628740) (lf 1695823) (lf 1695823)) (lf 9445881521099733975230) (lf 93469293232136)) (node (node (lf 11879686315) (lf 1107978974740693012) (lf 11879686315) (lf 11879686315)) (lf 122609976631495) (lf 3440961) (lf 17247535140)) (node (node (lf 1107989974287310998) (lf 108856349081636) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 729169) (lf 7822122127965194256400) (lf 115459526115396))) (node (node (node (lf 43431850270731) (lf 891806189405683720) (lf 43431850270731) (lf 43431850270731)) (node (lf 178126521434181) (lf 137447141605414) (lf 178126521434181) (lf 178126521434181)) (lf 139104664461493) (lf 8855256909476329340980)) (node (node (lf 1318945) (lf 9224173755661961019406) (lf 1318945) (lf 1318945)) (node (lf 13893165199) (lf 9224317901636362715206) (lf 13893165199) (lf 13893165199)) (lf 3350935) (lf 765700456868823054)) (node (node (lf 3288702993) (lf 1098993765584617492) (lf 3288702993) (lf 3288702993)) (lf 14564384921) (lf 3293515) (lf 4563714081)) (node (node (lf 34638576115755) (lf 1107978974740693028) (lf 34638576115755) (lf 34638576115755)) (lf 1925349) (lf 6641584554839210524696) (lf 111057654333473))) (node (node (node (lf 14026940559) (lf 1107996566926999560) (lf 14026940559) (lf 14026940559)) (node (lf 57729259986953) (lf 93465468239914) (lf 57729259986953) (lf 57729259986953)) (lf 113643749955258445145505848) (lf 9298077857433082495048)) (node (node (lf 3154436103) (lf 1098956382189453326) (lf 3154436103) (lf 3154436103)) (node (lf 1728595) (lf 1108000964973756498) (lf 1728595) (lf 1728595)) (lf 3326231) (lf 97867339808788)) (node (node (lf 12483723443) (lf 909809593067290646) (lf 12483723443) (lf 12483723443)) (lf 138003676356819) (lf 3539297) (lf 141303082745894)) (node (node (lf 9224227824150620029098) (lf 137447141605412) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 66528037642313) (lf 9371864807339775852568) (lf 141304022384744)))) (node (node (node (node (lf 4764852231) (lf 135247849226248) (lf 4764852231) (lf 4764852231)) (node (lf 12819292335) (lf 1107983372787269670) (lf 12819292335) (lf 12819292335)) (lf 1639378441399271468) (lf 7379517376979811090472)) (node (node (lf 10256777044239291965446) (lf 7748308128972945932302) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 128657491869899) (lf 97863514751026) (lf 128657491869899) (lf 128657491869899)) (lf 114852675792889672658288700) (lf 9298276025712291807322)) (node (node (lf 1342104577880973322) (lf 108856349081620) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 134154915848402) (lf 3326251) (lf 88520753217558)) (node (node (lf 65424633258023) (lf 891795196571336726) (lf 65424633258023) (lf 65424633258023)) (lf 6376087639) (lf 3187075) (lf 909824992068845618))) (node (node (node (lf 5033287691) (lf 93461307244552) (lf 5033287691) (lf 5033287691)) (node (lf 2105533) (lf 1126008766681628710) (lf 2105533) (lf 2105533)) (lf 16174948529) (lf 9150666016837537234984)) (node (node (lf 14631256220) (lf 1107963581577871374) (lf 14631256220) (lf 14631256220)) (node (lf 114912858300559) (lf 115455700910148) (lf 114912858300559) (lf 114912858300559)) (lf 1056881) (lf 108862456250376)) (node (node (lf 1433647) (lf 111055641018388) (lf 1433647) (lf 1433647)) (lf 135804653068487) (lf 3178821) (lf 10805379108)) (node (node (lf 8120639541) (lf 129749620146212) (lf 8120639541) (lf 8120639541)) (lf 2105567) (lf 7527046280379342618640) (lf 141303082745924))) (node (node (node (lf 43432789794827) (lf 97863514603528) (lf 43432789794827) (lf 43432789794827)) (node (lf 4899528711) (lf 1126034055449444390) (lf 4899528711) (lf 4899528711)) (lf 1135043461982617780) (lf 8855337975369133785142)) (node (node (lf 270353) (lf 7453376396575170412558) (lf 270353) (lf 270353)) (node (lf 5436448841) (lf 1126008766681907270) (lf 5436448841) (lf 5436448841)) (lf 3178761) (lf 891801246435426318)) (node (node (lf 11879702701) (lf 135247849914388) (lf 11879702701) (lf 11879702701)) (lf 16711885001) (lf 3195219) (lf 108862456250406)) (node (node (lf 103916399648939) (lf 134148203773988) (lf 103916399648939) (lf 103916399648939)) (lf 974953) (lf 7379481339386699038744) (lf 1098989370558283850))) (node (node (node (lf 46732801155093) (lf 134148204068872) (lf 46732801155093) (lf 46732801155093)) (node (lf 118761216090310) (lf 891806191687614506) (lf 118761216090310) (lf 118761216090310)) (lf 1153058410180837560) (lf 9298239987019668127816)) (node (node (lf 31338833174565) (lf 82467935666196) (lf 31338833174565) (lf 31338833174565)) (node (lf 185823505580115) (lf 1126035154961088616) (lf 185823505580115) (lf 185823505580115)) (lf 3473693) (lf 141300800765972)) (node (node (lf 33538661834789) (lf 1098960780235423766) (lf 33538661834789) (lf 33538661834789)) (lf 16846119123) (lf 3244397) (lf 137449758998566)) (node (node (lf 4094074925) (lf 93463052107814) (lf 4094074925) (lf 4094074925)) (lf 1941739) (lf 6641584557038233780252) (lf 675618010907656200)))) (node (node (node (node (lf 13745036271623) (lf 82470351585288) (lf 13745036271623) (lf 13745036271623)) (node (lf 17114325151) (lf 115454224400422) (lf 17114325151) (lf 17114325151)) (lf 139104127590605) (lf 9297996775047603634216)) (node (node (lf 117659959230615) (lf 891790796242845710) (lf 117659959230615) (lf 117659959230615)) (node (lf 51132458688581) (lf 945853785262669874) (lf 51132458688581) (lf 51132458688581)) (lf 139105067180253) (lf 9372081032898448162936)) (node (node (lf 128654538801323) (lf 129749620146196) (lf 128654538801323) (lf 128654538801323)) (lf 65426915254355) (lf 3277107) (lf 1157560354231730198)) (node (node (lf 101717107957911) (lf 945838392099880982) (lf 101717107957911) (lf 101717107957911)) (lf 14967070927) (lf 3391869) (lf 97863514603553))) (node (node (node (lf 1417373) (lf 111055640772616) (lf 1417373) (lf 1417373)) (node (lf 1450145) (lf 115455700910118) (lf 1450145) (lf 1450145)) (lf 66528305913909) (lf 7822203208151649861676)) (node (node (lf 1279072873855819796) (lf 7748398200965493506062) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 122609439695047) (lf 137447141605444) (lf 122609439695047) (lf 122609439695047)) (lf 2105585) (lf 17247830024)) (node (node (lf 97318524510351) (lf 945864778902454292) (lf 97318524510351) (lf 97318524510351)) (lf 5973401673) (lf 3293509) (lf 141303619682340)) (node (node (lf 12416639129) (lf 801734195516096548) (lf 12416639129) (lf 12416639129)) (lf 2105565) (lf 7896107262643771342864) (lf 909835987185123398))) (node (node (node (lf 113260302041231) (lf 135247849619464) (lf 113260302041231) (lf 113260302041231)) (node (lf 118211393167559) (lf 7453286339975785627690) (lf 118211393167559) (lf 118211393167559)) (lf 8121147479) (lf 9298077849736501100602)) (node (node (lf 1319057) (lf 9002902898769591320590) (lf 1319057) (lf 1319057)) (node (lf 14027448525) (lf 945866979402203210) (lf 14027448525) (lf 14027448525)) (lf 3440913) (lf 1098966829294845966)) (node (node (lf 32439284441139) (lf 891795194289356822) (lf 32439284441139) (lf 32439284441139)) (lf 52232909905995) (lf 3342675) (lf 141300800765990)) (node (node (lf 16845873339) (lf 1107994367903711268) (lf 16845873339) (lf 16845873339)) (lf 974887) (lf 7527091320773662916632) (lf 141301337882706))) (node (node (node (lf 1243039680132481045) (lf 675618010907705358) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1663051) (lf 7748542331546732412970) (lf 1663051) (lf 1663051)) (lf 68727731871803) (lf 9372081006510169096264)) (node (node (lf 57727112224777) (lf 2550431764) (lf 57727112224777) (lf 57727112224777)) (lf 14631469267) (lf 3195173) (lf 17247830036)) (node (node (lf 64324987297813) (lf 765694407004733462) (lf 64324987297813) (lf 64324987297813)) (lf 6241869901) (lf 3285391) (lf 891806195512819754)) (node (node (lf 8389107757) (lf 93465468026918) (lf 8389107757) (lf 8389107757)) (lf 2056427) (lf 7379508363183486566428) (lf 78069889089544))))) (node (node (node (node (node (lf 17314168838) (lf 2416082952) (lf 17314168838) (lf 17314168838)) (node (lf 16980091061) (lf 97861098684454) (lf 16980091061) (lf 16980091061)) (lf 15772246187) (lf 7379454321087469649950)) (node (node (lf 47830836387863) (lf 1098956382188765198) (lf 47830836387863) (lf 47830836387863)) (node (lf 1486237360156401674) (lf 1098971775352242218) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 1144052860663447770) (lf 9298239989218691383372)) (node (node (lf 1507497) (lf 6979616788) (lf 1507497) (lf 1507497)) (lf 46734814781461) (lf 3211559) (lf 88520752676886)) (node (node (lf 134153036538034) (lf 891795194289618966) (lf 134153036538034) (lf 134153036538034)) (lf 14832853205) (lf 3309941) (lf 93469293740074))) (node (node (node (lf 40133852274697) (lf 4563697672) (lf 40133852274697) (lf 40133852274697)) (node (lf 1564857) (lf 137447141310502) (lf 1564857) (lf 1564857)) (lf 139654084772046) (lf 9298059825442386935848)) (node (node (lf 118757994471574) (lf 78069889286158) (lf 118757994471574) (lf 118757994471574)) (node (lf 14832738507) (lf 1125997771565629490) (lf 14832738507) (lf 14832738507)) (lf 9445872510601273245884) (lf 88520752545800)) (node (node (lf 33538124898341) (lf 891806189405683732) (lf 33538124898341) (lf 33538124898341)) (lf 135804250415315) (lf 3350935) (lf 141298653020196)) (node (node (lf 855785096552530070) (lf 93461307244580) (lf 855785096552530070) (lf 855785096552530070)) (lf 778329) (lf 7379382255796850196496) (lf 1157560356110778418))) (node (node (node (lf 1171471) (lf 135247849373704) (lf 1171471) (lf 1171471)) (node (lf 1459212463857270853) (lf 129749620686886) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 139104933028069) (lf 9298276000423524368428)) (node (node (lf 10551960982613844549646) (lf 7748434229762512535566) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 13893197967) (lf 9224281872839343685702) (lf 13893197967) (lf 13893197967)) (lf 3293443) (lf 725162012908371982)) (node (node (lf 11745452175) (lf 1107996566926999572) (lf 11745452175) (lf 11745452175)) (lf 14564384981) (lf 3195211) (lf 141298653020198)) (node (node (lf 1531963) (lf 93465468026916) (lf 1531963) (lf 1531963)) (lf 2105553) (lf 7379409281792660979736) (lf 1107994370789785670))) (node (node (node (lf 10035244966473436872712) (lf 1062958370958917640) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1646665) (lf 891806189405896746) (lf 1646665) (lf 1646665)) (lf 139654621749430) (lf 9298276008120105762874)) (node (node (lf 3691323431) (lf 9002956941965119864846) (lf 3691323431) (lf 3691323431)) (node (lf 16174948553) (lf 9076897073632771997770) (lf 16174948553) (lf 16174948553)) (lf 3326229) (lf 17247289364)) (node (node (lf 102816619602099) (lf 801723200399786006) (lf 102816619602099) (lf 102816619602099)) (lf 14832853203) (lf 3440993) (lf 8657895462)) (node (node (lf 138001260109995) (lf 129749620686884) (lf 138001260109995) (lf 138001260109995)) (lf 8121032777) (lf 9298059816646293913624) (lf 141303619682408)))) (node (node (node (node (lf 4764803079) (lf 115454224007176) (lf 4764803079) (lf 4764803079)) (node (lf 4228309023) (lf 97863514603558) (lf 4228309023) (lf 4228309023)) (lf 68726792233005) (lf 7600878300367170224158)) (node (node (lf 47832447049751) (lf 6272568603073497448462) (lf 47832447049751) (lf 47832447049751)) (node (lf 119860593524939) (lf 9224480015829785559082) (lf 119860593524939) (lf 119860593524939)) (lf 1144052309766652090) (lf 9372081008709192351820)) (node (node (lf 10994520702001000833034) (lf 93461307244564) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 134704738771155) (lf 3244331) (lf 88520752922646)) (node (node (lf 34638307680295) (lf 1098960780235669526) (lf 34638307680295) (lf 34638307680295)) (lf 16980353237) (lf 3424633) (lf 97867339956274))) (node (node (node (lf 9740205143287027277830) (lf 134148203511816) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1548473) (lf 1062958370958917670) (lf 1548473) (lf 1548473)) (lf 139653681889454) (lf 9150566937645734903848)) (node (node (lf 12483543196) (lf 78072305205262) (lf 12483543196) (lf 12483543196)) (node (lf 43435743043599) (lf 945866977925742660) (lf 43435743043599) (lf 43435743043599)) (lf 2105473) (lf 141298653020168)) (node (node (lf 12684992683) (lf 909824986230177812) (lf 12684992683) (lf 12684992683)) (lf 135804116164807) (lf 3473729) (lf 108862456250404)) (node (node (lf 1107989974220161174) (lf 111055640772644) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 106390194915959185433296928) (lf 6715326490739862650896) (lf 141301337702468))) (node (node (node (lf 17043571204103) (lf 93465468026888) (lf 17043571204103) (lf 17043571204103)) (node (lf 178126521466949) (lf 1108015258624950310) (lf 178126521466949) (lf 178126521466949)) (lf 139104664330421) (lf 9297978767246163886132)) (node (node (lf 270367) (lf 78072305451022) (lf 270367) (lf 270367)) (node (lf 14966972559) (lf 1062958370959196230) (lf 14966972559) (lf 14966972559)) (lf 3449251) (lf 801729253887852558)) (node (node (lf 7583703085) (lf 1108000964973576212) (lf 7583703085) (lf 7583703085)) (lf 14564368585) (lf 3342667) (lf 10805084198)) (node (node (lf 67624193450027) (lf 111055641018404) (lf 67624193450027) (lf 67624193450027)) (lf 1917156) (lf 7379454317788934766616) (lf 111061479784522))) (node (node (node (lf 936845490254913678) (lf 1126010965704917000) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 44535120437257) (lf 1107978974740906026) (lf 44535120437257) (lf 44535120437257)) (lf 113643749955257345633878072) (lf 9371864833728054919240)) (node (node (lf 3691307015) (lf 1107963581578412046) (lf 3691307015) (lf 3691307015)) (node (lf 50033618231379) (lf 1108015258624950376) (lf 50033618231379) (lf 50033618231379)) (lf 3375389) (lf 10805084180)) (node (node (lf 12483739827) (lf 945838390623125526) (lf 12483739827) (lf 12483739827)) (lf 14967070923) (lf 3359079) (lf 141303619682342)) (node (node (lf 4094124085) (lf 1126029657402867748) (lf 4094124085) (lf 4094124085)) (lf 66528037642281) (lf 9372026936926361485336) (lf 1157560360003092588)))) (node (node (node (node (lf 2617434119) (lf 82465922400264) (lf 2617434119) (lf 2617434119)) (node (lf 12819292319) (lf 1125997771565187110) (lf 12819292319) (lf 12819292319)) (lf 139104127639725) (lf 8855256902879259574312)) (node (node (lf 118209782210711) (lf 675618016410648590) (lf 118209782210711) (lf 118209782210711)) (node (lf 1679437) (lf 7748524321546269409330) (lf 1679437) (lf 1679437)) (lf 114852675792889672121417788) (lf 9372063002007264231514)) (node (node (lf 102816082665643) (lf 111055640772628) (lf 102816082665643) (lf 102816082665643)) (lf 134155184283858) (lf 3457325) (lf 141297311350806)) (node (node (lf 65424633258007) (lf 9224263832052555104278) (lf 65424633258007) (lf 65424633258007)) (lf 6376087631) (lf 3219847) (lf 1157536166854606898))) (node (node (node (lf 5033517067) (lf 97859890626568) (lf 5033517067) (lf 5033517067)) (node (lf 1515697) (lf 945866977925742630) (lf 1515697) (lf 1515697)) (lf 1153054011597390000) (lf 9372026945722454507560)) (node (node (lf 14631256222) (lf 1125977980355788814) (lf 14631256222) (lf 14631256222)) (node (lf 14027448519) (lf 129749620686916) (lf 14027448519) (lf 14027448519)) (lf 2105599) (lf 111061479538696)) (node (node (lf 26941189349391) (lf 6979878932) (lf 26941189349391) (lf 26941189349391)) (lf 135804116066455) (lf 3195205) (lf 17247830052)) (node (node (lf 3825541145) (lf 134148203528228) (lf 3825541145) (lf 3825541145)) (lf 1826977) (lf 7822230214356251344912) (lf 134151224066116))) (node (node (node (lf 43433863536647) (lf 1098976173398310920) (lf 43433863536647) (lf 43433863536647)) (node (lf 5839118407) (lf 1126035154961088550) (lf 5839118407) (lf 5839118407)) (lf 1135041811574325428) (lf 9150485880549023481910)) (node (node (lf 1319071) (lf 7748524301755060109326) (lf 1319071) (lf 1319071)) (node (lf 5436448785) (lf 9003074066341757288518) (lf 5436448785) (lf 5436448785)) (lf 3211529) (lf 909815644944941070)) (node (node (lf 16174686383) (lf 137447141605396) (lf 16174686383) (lf 16174686383)) (lf 16711884953) (lf 3227987) (lf 108860308766758)) (node (node (lf 12685107379) (lf 135247849619492) (lf 12685107379) (lf 12685107379)) (lf 860231) (lf 7379508360984463310872) (lf 1157559258209747018))) (node (node (node (lf 46732801187861) (lf 135247849914376) (lf 46732801187861) (lf 46732801187861)) (node (lf 13960290502) (lf 8707755008982864412714) (lf 13960290502) (lf 13960290502)) (lf 2056315) (lf 9372026963314640552008)) (node (node (lf 22542605918217) (lf 945838390622994452) (lf 22542605918217) (lf 22542605918217)) (lf 185823505596499) (lf 3490077) (lf 115459526115348)) (node (node (lf 29140480991253) (lf 1107967979624382486) (lf 29140480991253) (lf 29140480991253)) (lf 16846119115) (lf 3260781) (lf 141304022384678)) (node (node (lf 4094074909) (lf 891806189405683750) (lf 4094074909) (lf 4094074909)) (lf 16846266603) (lf 7379454319987958022172) (lf 78067875823624)))) (node (node (node (node (lf 22541129293831) (lf 1125982378402168840) (lf 22541129293831) (lf 22541129293831)) (node (lf 516145) (lf 6979878950) (lf 516145) (lf 516145)) (lf 9298240007368016167084) (lf 9371783751342576058408)) (node (node (lf 117659959279767) (lf 945833992576598030) (lf 117659959279767) (lf 117659959279767)) (node (lf 59928551710789) (lf 9076743938051301589042) (lf 59928551710789) (lf 59928551710789)) (lf 139105067180221) (lf 10805583892)) (node (node (lf 128655344107691) (lf 134148203528212) (lf 128655344107691) (lf 128655344107691)) (lf 65427317907539) (lf 3309875) (lf 2550431777)) (node (node (lf 135802102669491) (lf 9002956946363166375958) (lf 135802102669491) (lf 135802102669491)) (lf 14967038159) (lf 3416479) (lf 97867340251186))) (node (node (node (lf 1679517) (lf 115454224154632) (lf 1679517) (lf 1679517)) (node (lf 2105521) (lf 1062964968028782630) (lf 2105521) (lf 2105521)) (lf 68727329169461) (lf 9298059827641410191404)) (node (node (lf 1279072875734892573) (lf 765690008958222350) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 13893198023) (lf 1126035154961088580) (lf 13893198023) (lf 13893198023)) (lf 3162371) (lf 141303082745864)) (node (node (lf 11879702699) (lf 108858631045140) (lf 11879702699) (lf 11879702699)) (lf 5973385289) (lf 3342661) (lf 135247849357345)) (node (node (lf 16711622839) (lf 93463052107812) (lf 16711622839) (lf 16711622839)) (lf 1810593) (lf 8855355968876922372112) (lf 945864784204152902))) (node (node (node (lf 113261375783055) (lf 137447141310472) (lf 113261375783055) (lf 113261375783055)) (node (lf 117661570236615) (lf 7748434245155675324458) (lf 117661570236615) (lf 117661570236615)) (lf 13798732086666477617206) (lf 8855419042361449857082)) (node (node (lf 29140078370853) (lf 9224263827654508593166) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027448521) (lf 9076743951245441122378) (lf 14027448521) (lf 14027448521)) (lf 3457297) (lf 88520752545812)) (node (node (lf 1378133375436881971) (lf 909809593067274262) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 67626072694859) (lf 3424597) (lf 115454224154657)) (node (node (lf 105015911276715) (lf 111057654333476) (lf 105015911276715) (lf 105015911276715)) (lf 581671) (lf 7527172385566955733016) (lf 1157554860700041298))) (node (node (node (lf 1243039680132513813) (lf 78067875872782) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 50033081294923) (lf 909820590197129258) (lf 50033081294923) (lf 50033081294923)) (lf 69827243499579) (lf 8855419052257054507084)) (node (node (lf 89464347826477860678582280) (lf 93461307228180) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14631485651) (lf 3227941) (lf 129753177489428)) (node (node (lf 134702591025331) (lf 9076563778673043652630) (lf 134702591025331) (lf 134702591025331)) (lf 8389369941) (lf 3457393) (lf 909820588183601185)) (node (node (lf 8389107741) (lf 1062942977795899430) (lf 8389107741) (lf 8389107741)) (lf 1925323) (lf 7379517370382741323804) (lf 891790796242665480))))) (node (node (node (node (node (lf 1006706695) (lf 2550300680) (lf 1006706695) (lf 1006706695)) (node (lf 16980091037) (lf 891810587452260390) (lf 16980091037) (lf 16980091037)) (lf 1941613) (lf 7379508364282998194206)) (node (node (lf 30238247673863) (lf 1107963581577723918) (lf 30238247673863) (lf 30238247673863)) (node (lf 1486237360290619402) (lf 1107978974741200938) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 1144052860663447738) (lf 9372026965513663807564)) (node (node (lf 12349472937) (lf 134148203511828) (lf 12349472937) (lf 12349472937)) (lf 64327135158293) (lf 3309863) (lf 141297310810134)) (node (node (lf 134153036562613) (lf 909809593067536406) (lf 134153036562613) (lf 134153036562613)) (lf 14832853197) (lf 3211639) (lf 141298653528106))) (node (node (node (lf 40134926016521) (lf 111055640756232) (lf 40134926016521) (lf 40134926016521)) (node (lf 1564849) (lf 909835981346619430) (lf 1564849) (lf 1564849)) (lf 139654084772014) (lf 9371846801737359360040)) (node (node (lf 118759605141657) (lf 891790796242862094) (lf 118759605141657) (lf 118759605141657)) (node (lf 15906480331) (lf 909835981346619460) (lf 15906480331) (lf 15906480331)) (lf 2089087) (lf 10804822024)) (node (node (lf 59926403964965) (lf 909820588183601172) (lf 59926403964965) (lf 59926403964965)) (lf 119311441748119) (lf 3375425) (lf 97867339808804)) (node (node (lf 1107989974287311026) (lf 97859890626596) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 778321) (lf 7822104113566684741648) (lf 108862456250436))) (node (node (node (lf 17043571204107) (lf 137447141064712) (lf 17043571204107) (lf 17043571204107)) (node (lf 1459212463857270853) (lf 134148204068902) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 136905641205973) (lf 9298113871936450363438)) (node (node (lf 10671546511) (lf 801718805977251854) (lf 10671546511) (lf 10671546511)) (node (lf 14966972615) (lf 945864780378947654) (lf 14966972615) (lf 14966972615)) (lf 3318163) (lf 88520215789582)) (node (node (lf 855780697969082510) (lf 115455700910100) (lf 855780697969082510) (lf 855780697969082510)) (lf 14564384969) (lf 3244363) (lf 97867339808806)) (node (node (lf 33539064487979) (lf 1062942977795899428) (lf 33539064487979) (lf 33539064487979)) (lf 1712289) (lf 7526983234382605828120) (lf 1126008766681628705))) (node (node (node (lf 10035389090458612408334) (lf 1098987168514752520) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 57729259987013) (lf 909820588183814186) (lf 57729259987013) (lf 57729259987013)) (lf 136356019486902) (lf 9372062984415078187066)) (node (node (lf 2751782919) (lf 9224317870850037137422) (lf 2751782919) (lf 2751782919)) (node (lf 14027399313) (lf 1062964968028962898) (lf 14027399313) (lf 14027399313)) (lf 3211543) (lf 93469293232148)) (node (node (lf 102266796671155) (lf 82467935797270) (lf 102266796671155) (lf 102266796671155)) (lf 16846135515) (lf 3473761) (lf 17247830054)) (node (node (lf 16845856947) (lf 134148204068900) (lf 16845856947) (lf 16845856947)) (lf 8121032745) (lf 8855355973274968883224) (lf 135250735710312)))) (node (node (node (node (lf 1543626759) (lf 6979485704) (lf 1543626759) (lf 1543626759)) (node (lf 12819325111) (lf 1062947375842476070) (lf 12819325111) (lf 12819325111)) (lf 1639378441600868396) (lf 7379508369780556333096)) (node (node (lf 47832446984199) (lf 6567716508253387145230) (lf 47832446984199) (lf 47832446984199)) (node (lf 128656686547147) (lf 891810587452407858) (lf 128656686547147) (lf 128656686547147)) (lf 2072701) (lf 9150666044325327929434)) (node (node (lf 1342097980676988938) (lf 97859890626580) (lf 1342097980676988938) (lf 1342097980676988938)) (lf 134705007206611) (lf 3260715) (lf 891801246972297238)) (node (node (lf 34638307680279) (lf 1125982378402545686) (lf 34638307680279) (lf 34638307680279)) (lf 14832803997) (lf 3449251) (lf 141299190104114))) (node (node (node (lf 9740205152083657170950) (lf 135247849357320) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1548465) (lf 1098987168514752550) (lf 1548465) (lf 1548465)) (lf 1974385) (lf 9298140890235679752232)) (node (node (lf 14631026844) (lf 1062927584633077774) (lf 14631026844) (lf 14631026844)) (node (lf 114912858300615) (lf 111057654333508) (lf 114912858300615) (lf 114912858300615)) (lf 1056893) (lf 97867339808776)) (node (node (lf 15906218155) (lf 945853783786012692) (lf 15906218155) (lf 15906218155)) (lf 118211661586583) (lf 3522881) (lf 111061479538724)) (node (node (lf 8120639543) (lf 115454224154660) (lf 8120639543) (lf 8120639543)) (lf 1827037) (lf 7379409277394614468624) (lf 10805379140))) (node (node (node (lf 25840603766799) (lf 1107978974740693000) (lf 25840603766799) (lf 25840603766799)) (node (lf 1630279) (lf 1126029657402867750) (lf 1630279) (lf 1630279)) (lf 134705544077493) (lf 9371864822732938641460)) (node (node (lf 270365) (lf 1107963581578117134) (lf 270365) (lf 270365)) (node (lf 5436465225) (lf 1098987168515031110) (lf 5436465225) (lf 5436465225)) (lf 3482023) (lf 88520216051726)) (node (node (lf 3288670225) (lf 129749620686868) (lf 3288670225) (lf 3288670225)) (lf 16711885013) (lf 3457357) (lf 17247535142)) (node (node (lf 67623924949035) (lf 115454224400420) (lf 67623924949035) (lf 67623924949035)) (lf 16443613413) (lf 7379472332187444281368) (lf 111059332300874))) (node (node (node (lf 29139004497941) (lf 115455700910088) (lf 29139004497941) (lf 29139004497941)) (node (lf 57729259970569) (lf 7453376411968333201450) (lf 57729259970569) (lf 57729259970569)) (lf 1153058410315284696) (lf 8855419050058031251528)) (node (node (lf 10846928735012546469894) (lf 1125977980356329486) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1522266157846528083) (lf 1126029657402867816) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3391773) (lf 108862456250388)) (node (node (lf 1482805) (lf 82470351716374) (lf 1482805) (lf 1482805)) (lf 138003407855819) (lf 3424615) (lf 135250735710246)) (node (node (lf 4094124077) (lf 1108019656671526948) (lf 4094124077) (lf 4094124077)) (lf 62129453998121) (lf 9372080980121890029592) (lf 1157562559026380908)))) (node (node (node (node (lf 4764917767) (lf 801723200399654920) (lf 4764917767) (lf 4764917767)) (node (lf 17114325175) (lf 108856349327398) (lf 17114325175) (lf 17114325175)) (lf 139104396091621) (lf 9150404808059149271080)) (node (node (lf 100066162573463) (lf 78067876003854) (lf 100066162573463) (lf 100066162573463)) (node (lf 44535388921925) (lf 891810589734125618) (lf 44535388921925) (lf 44535388921925)) (lf 114852675792886373586534460) (lf 9298276037806919712880)) (node (node (lf 129205167038635) (lf 115454224154644) (lf 129205167038635) (lf 129205167038635)) (lf 134155184308437) (lf 3162419) (lf 1062938032812687382)) (node (node (lf 65424633159703) (lf 909809595080851478) (lf 65424633159703) (lf 65424633159703)) (lf 8523603999) (lf 3244411) (lf 945853789087875122))) (node (node (node (lf 1286289) (lf 4563714056) (lf 1286289) (lf 1286289)) (node (lf 1515681) (lf 111057654333478) (lf 1515681) (lf 1515681)) (lf 2007157) (lf 9372062974519473537064)) (node (node (lf 1286173) (lf 6567806580245934718990) (lf 1286173) (lf 1286173)) (node (lf 114912858267791) (lf 134148204068932) (lf 114912858267791) (lf 114912858267791)) (lf 2105597) (lf 115459526115336)) (node (node (lf 25841409253391) (lf 137447141310484) (lf 25841409253391) (lf 25841409253391)) (lf 8191327264458147414166) (lf 3227973) (lf 129753177489444)) (node (node (lf 8120639513) (lf 135247849373732) (lf 8120639513) (lf 8120639513)) (lf 1810649) (lf 7600878292670588829712) (lf 141303619682372))) (node (node (node (lf 113811198713999) (lf 1125997771565187080) (lf 113811198713999) (lf 113811198713999)) (node (lf 5839052807) (lf 801734196724121642) (lf 5839052807) (lf 5839052807)) (lf 2023543) (lf 9150666024534118629430)) (node (node (lf 1319069) (lf 891790798524825614) (lf 1319069) (lf 1319069)) (node (lf 7583965257) (lf 9224434995226674561094) (lf 7583965257) (lf 7583965257)) (lf 3293449) (lf 88520216346638)) (node (node (lf 16174686353) (lf 1126034055449444372) (lf 16174686353) (lf 16174686353)) (lf 1794139) (lf 3277139) (lf 141300532297766)) (node (node (lf 138001394393267) (lf 137447141310500) (lf 138001394393267) (lf 138001394393267)) (lf 860199) (lf 7822230218754297856024) (lf 1157562556744679498))) (node (node (node (lf 1243022086335823893) (lf 137447141605384) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 14497161414) (lf 9076689890457726533674) (lf 14497161414) (lf 14497161414)) (lf 69827377979483) (lf 9298276015816687157320)) (node (node (lf 57727112241189) (lf 82470351585300) (lf 57727112241189) (lf 57727112241189)) (lf 120410953392339) (lf 3359007) (lf 141301337702420)) (node (node (lf 64324987412517) (lf 1125982378402299926) (lf 64324987412517) (lf 64324987412517)) (lf 9224371956933029675210) (lf 3309933) (lf 93469293445162)) (node (node (lf 8389107765) (lf 909820588183601190) (lf 8389107765) (lf 8389107765)) (lf 15906726091) (lf 7822176177757792567324) (lf 765690004797243400)))) (node (node (node (node (lf 22541666164743) (lf 2550431752) (lf 22541666164743) (lf 22541666164743)) (node (lf 499769) (lf 129749620391974) (lf 499769) (lf 499769)) (lf 9298240007368015970476) (lf 7822320299542938452008)) (node (node (lf 13745439023113) (lf 78072305188878) (lf 13745439023113) (lf 13745439023113)) (node (lf 59929625469003) (lf 1062947375842918450) (lf 59929625469003) (lf 59929625469003)) (lf 9445872513900345131196) (lf 17247289377)) (node (node (lf 128655344124075) (lf 135247849373716) (lf 128655344124075) (lf 128655344124075)) (lf 47834326425623) (lf 3326259) (lf 10804838436)) (node (node (lf 135802102669463) (lf 1062931982680129558) (lf 135802102669463) (lf 135802102669463)) (lf 17114587351) (lf 3506557) (lf 141299190399026))) (node (node (node (lf 1679533) (lf 6979633160) (lf 1679533) (lf 1679533)) (node (lf 2105505) (lf 1098993765584617510) (lf 2105505) (lf 2105505)) (lf 1675407239156768852) (lf 9371864818334892130348)) (node (node (lf 1548445) (lf 9076563774274997141518) (lf 1548445) (lf 1548445)) (node (lf 113813078204559) (lf 909835983359918150) (lf 113813078204559) (lf 113813078204559)) (lf 3195139) (lf 134151224066056)) (node (node (lf 11879702671) (lf 1098987168514752532) (lf 11879702671) (lf 11879702671)) (lf 8120901717) (lf 3342663) (lf 137449758998564)) (node (node (lf 12416622745) (lf 891806189405683748) (lf 12416622745) (lf 12416622745)) (lf 1777873) (lf 9298077826646756917264) (lf 108862456528966))) (node (node (node (lf 113261375897743) (lf 909835981346619400) (lf 113261375897743) (lf 113261375897743)) (node (lf 13826064583) (lf 801734199140040746) (lf 13826064583) (lf 13826064583)) (lf 136905775308983) (lf 9150566947541339553850)) (node (node (lf 160531650773029) (lf 909805197034340366) (lf 160531650773029) (lf 160531650773029)) (node (lf 14027448465) (lf 1062960569982451786) (lf 14027448465) (lf 14027448465)) (lf 3178773) (lf 10804822036)) (node (node (lf 168228903354419) (lf 945838390623109142) (lf 168228903354419) (lf 168228903354419)) (lf 12765696389844770185290) (lf 3391835) (lf 115459526115366)) (node (node (lf 138001528610995) (lf 1107996566926999588) (lf 138001528610995) (lf 138001528610995)) (lf 1612353544764571686) (lf 7600959361861928157208) (lf 1108000967859552338))) (node (node (node (lf 1237015) (lf 801718802353127438) (lf 1237015) (lf 1237015)) (node (lf 50032947060747) (lf 9076707904856236048426) (lf 50032947060747) (lf 50032947060747)) (lf 1702428837122097210) (lf 9150566957436944203852)) (node (node (lf 12349472937) (lf 4563697684) (lf 12349472937) (lf 12349472937)) (lf 1744981) (lf 3260709) (lf 137449758998548)) (node (node (lf 134702859460787) (lf 9224137731262988501014) (lf 134702859460787) (lf 134702859460787)) (lf 6241820701) (lf 3482023) (lf 909820594022334506)) (node (node (lf 16980091067) (lf 1098971775351734310) (lf 16980091067) (lf 16980091067)) (lf 1925291) (lf 7896107269240841109532) (lf 945833992576417800))))) (node (node (node (node (node (lf 1543577607) (lf 97859890479112) (lf 1543577607) (lf 1543577607)) (node (lf 4228341815) (lf 909824986230177830) (lf 4228341815) (lf 4228341815)) (lf 68727060930637) (lf 7822230222052832739358)) (node (node (lf 30238650327047) (lf 1125977980355641358) (lf 30238650327047) (lf 30238650327047)) (node (lf 120410416455883) (lf 1125993373519118378) (lf 120410416455883) (lf 120410416455883)) (lf 9372081034554964132026) (lf 9298276018015710412876)) (node (node (lf 1400875) (lf 135247849357332) (lf 1400875) (lf 1400875)) (lf 64327135043605) (lf 3424553) (lf 765700457405693974)) (node (node (lf 1499191) (lf 945838390623371286) (lf 1499191) (lf 1499191)) (lf 16980353243) (lf 3252619) (lf 1157554858015686698))) (node (node (node (lf 40134926082057) (lf 115454224138248) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564833) (lf 945864778902454310) (lf 1564833) (lf 1564833)) (lf 131957100495022) (lf 9298077839840896450600)) (node (node (lf 14698373277) (lf 909805195020779534) (lf 14698373277) (lf 14698373277)) (node (lf 1062970472298815690) (lf 108858631045188) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 17114816759) (lf 10804838408)) (node (node (lf 11068532865974057410602) (lf 93465468026900) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 135804250415255) (lf 3408193) (lf 10805084196)) (node (node (lf 1107986675685277846) (lf 4563714084) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 761937) (lf 7379400270195359711248) (lf 111061479538756))) (node (node (node (lf 25839664226315) (lf 801734195516096520) (lf 25839664226315) (lf 25839664226315)) (node (lf 178125984563269) (lf 135247849914406) (lf 178125984563269) (lf 178125984563269)) (lf 139104664461525) (lf 7527091336166825705524)) (node (node (lf 8191210140627843072142) (lf 9002812826777043746830) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 122609439662223) (lf 8707809067571555745862) (lf 122609439662223) (lf 122609439662223)) (lf 3326211) (lf 88520215805966)) (node (node (lf 3288719401) (lf 1062964968028782612) (lf 3288719401) (lf 3288719401)) (lf 16711885015) (lf 3260747) (lf 141299189956646)) (node (node (lf 67624059232299) (lf 1098971775351734308) (lf 67624059232299) (lf 67624059232299)) (lf 9445732885817342951584) (lf 7822131139562495524888) (lf 1157540566511796298))) (node (node (node (lf 11879456911) (lf 111057654333448) (lf 11879456911) (lf 11879456911)) (node (lf 40136939708425) (lf 945849385739649066) (lf 40136939708425) (lf 40136939708425)) (lf 139654554370230) (lf 8855355999663247949896)) (node (node (lf 3691372583) (lf 1062927584633618446) (lf 3691372583) (lf 3691372583)) (node (lf 16174948497) (lf 1098993765584797778) (lf 16174948497) (lf 16174948497)) (lf 3277079) (lf 141298653020180)) (node (node (lf 12215287987) (lf 891795194289373206) (lf 12215287987) (lf 12215287987)) (lf 122610245066955) (lf 3514795) (lf 129753177489446)) (node (node (lf 16845856939) (lf 135247849914404) (lf 16845856939) (lf 16845856939)) (lf 7047028777) (lf 9298077831044803428376) (lf 141303753916520)))) (node (node (node (node (lf 2617368583) (lf 134148203380744) (lf 2617368583) (lf 2617368583)) (node (lf 12819325087) (lf 1098976173398310950) (lf 12819325087) (lf 12819325087)) (lf 1639371844329504812) (lf 7822230227550390878248)) (node (node (lf 10256777044238889312262) (lf 7305586271203111387150) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 128657491853515) (lf 909824986230325298) (lf 128657491853515) (lf 128657491853515)) (lf 68727732084845) (lf 9298239996915272777818)) (node (node (lf 1342104577746755594) (lf 4563714068) (lf 1342104577746755594) (lf 1342104577746755594)) (lf 120960776315090) (lf 3309867) (lf 909815645481811990)) (node (node (lf 30239992635415) (lf 7453376400973216923670) (lf 30239992635415) (lf 30239992635415)) (lf 16980353181) (lf 3539321) (lf 891810593559330866))) (node (node (node (lf 2885804043) (lf 137447141048328) (lf 2885804043) (lf 2885804043)) (node (lf 1548449) (lf 1107994367903711270) (lf 1548449) (lf 1548449)) (lf 13577380161131920359472) (lf 9371927866530652176424)) (node (node (lf 119859250970780) (lf 1098956382188912654) (lf 119859250970780) (lf 119859250970780)) (node (lf 14027448523) (lf 1107996566926999620) (lf 14027448523) (lf 14027448523)) (lf 1056889) (lf 10805084168)) (node (node (lf 1062952877965025450) (lf 97863514603540) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 135804116164759) (lf 3547567) (lf 115459526115364)) (node (node (lf 3825639465) (lf 6979633188) (lf 3825639465) (lf 3825639465)) (lf 1827033) (lf 7379454313390888255504) (lf 17247830084))) (node (node (node (lf 43432789811215) (lf 909824986230177800) (lf 43432789811215) (lf 43432789811215)) (node (lf 5839069255) (lf 1108019656671526950) (lf 5839069255) (lf 5839069255)) (lf 1135043461982748852) (lf 9150539922645040398388)) (node (node (lf 270361) (lf 1125977980356034574) (lf 270361) (lf 270361)) (node (lf 7583965263) (lf 1107994367903989830) (lf 7583965263) (lf 7583965263)) (lf 3547567) (lf 141296774184974)) (node (node (lf 7583703081) (lf 134148204068884) (lf 7583703081) (lf 7583703081)) (lf 14564368537) (lf 3162451) (lf 108856349081633)) (node (node (lf 11585104751533025091626) (lf 6979878948) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 16376496357) (lf 7527046284777389129752) (lf 141300801011786))) (node (node (node (lf 46731190542357) (lf 129749620686856) (lf 46731190542357) (lf 46731190542357)) (node (lf 99135754527527676485877768) (lf 7748524317148222898218) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1153058410315055288) (lf 9150566955237920948296)) (node (node (lf 26940786663461) (lf 82465922400276) (lf 26940786663461) (lf 26940786663461)) (node (lf 185823237144659) (lf 1108019656671527016) (lf 185823237144659) (lf 185823237144659)) (lf 3440925) (lf 111061479538708)) (node (node (lf 31339638579237) (lf 1062931982679588886) (lf 31339638579237) (lf 31339638579237)) (lf 14698569931) (lf 3178861) (lf 141303753916454)) (node (node (lf 8389107771) (lf 801734195516096550) (lf 8389107771) (lf 8389107771)) (lf 66527500509225) (lf 7379409283991684235292) (lf 78066667864072)))) (node (node (node (node (lf 4765048839) (lf 891795194289242120) (lf 4765048839) (lf 4765048839)) (node (lf 17114325167) (lf 111055641018406) (lf 17114325167) (lf 17114325167)) (lf 132507057823949) (lf 8043618178033072422952)) (node (node (lf 117658348617879) (lf 78069889269774) (lf 117658348617879) (lf 117658348617879)) (node (lf 59928820162635) (lf 909824988243640370) (lf 59928820162635) (lf 59928820162635)) (lf 139105067245805) (lf 9372063014101892137072)) (node (node (lf 1053944579064430763) (lf 6979633172) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1761367) (lf 3227955) (lf 1098966829831716886)) (node (node (lf 93696104730989123407757334) (lf 9076707893861119770646) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14967070935) (lf 3342715) (lf 1157540564901183538))) (node (node (node (lf 1417361) (lf 108856349081608) (lf 1417361) (lf 1417361)) (node (lf 2105529) (lf 1107996566926999590) (lf 2105529) (lf 2105529)) (lf 68727597867061) (lf 9372080988917983051816)) (node (node (lf 1279055281669775380) (lf 7305676343195658960910) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 14027448463) (lf 135247849914436) (lf 14027448463) (lf 14027448463)) (lf 2105593) (lf 10805379080)) (node (node (lf 34637770743823) (lf 909835981346619412) (lf 34637770743823) (lf 34637770743823)) (lf 1777753) (lf 3260741) (lf 141303082745892)) (node (node (lf 12416639157) (lf 137447141064740) (lf 12416639157) (lf 12416639157)) (lf 1810641) (lf 7822320286348798918672) (lf 141304022384708))) (node (node (node (lf 95668115996815) (lf 6979878920) (lf 95668115996815) (lf 95668115996815)) (node (lf 12027664488512367419398) (lf 7305712387385840779306) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 8523817079) (lf 8043699252721969889338)) (node (node (lf 1319065) (lf 8707754993589701623822) (lf 1319065) (lf 1319065)) (node (lf 7583965201) (lf 9224480031222948347974) (lf 7583965201) (lf 7583965201)) (lf 3326217) (lf 141296774479886)) (node (node (lf 1466419) (lf 82465922514966) (lf 1466419) (lf 1466419)) (lf 51133398278219) (lf 3293523) (lf 111061479538726)) (node (node (lf 138001394393259) (lf 108858631045156) (lf 138001394393259) (lf 138001394393259)) (lf 974919) (lf 7379517368183718068248) (lf 115459526295634))) (node (node (node (lf 1243039678521868309) (lf 1108019656671526920) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 14497218761) (lf 9224263843047671382058) (lf 14497218761) (lf 14497218761)) (lf 69827377979451) (lf 9372062992111659581512)) (node (node (lf 57727112241161) (lf 1098960780235292692) (lf 57727112241161) (lf 57727112241161)) (lf 14363033811) (lf 3178789) (lf 10805379092)) (node (node (lf 64324987412501) (lf 7305676347593705472022) (lf 64324987412501) (lf 64324987412501)) (lf 6241869909) (lf 3342701) (lf 141298653233194)) (node (node (lf 4094009373) (lf 945849385739436070) (lf 4094009373) (lf 4094009373)) (lf 15906726059) (lf 7822203199355556839452) (lf 801718802353078280)))) (node (node (node (node (lf 40133852209159) (lf 93461307228168) (lf 40133852209159) (lf 40133852209159)) (node (lf 96718788214909369626001440) (lf 134148203773990) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 9298226494919463764140) (lf 8043681228427855724584)) (node (node (lf 48929945346069) (lf 765690004797440014) (lf 48929945346069) (lf 48929945346069)) (node (lf 12249124504285802504266) (lf 1098976173398753330) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 9445872513900345000124) (lf 88520215609352)) (node (node (lf 1417261) (lf 137447141064724) (lf 1417261) (lf 1417261)) (lf 65426781003799) (lf 3522871) (lf 8657354788)) (node (node (lf 105015642841239) (lf 1098960780235964438) (lf 105015642841239) (lf 105015642841239)) (lf 14967038111) (lf 3539325) (lf 1062947379399721010))) (node (node (node (lf 13758734493) (lf 129749620146184) (lf 13758734493) (lf 13758734493)) (node (lf 9445588753034933305504) (lf 1108000964973576230) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1675405039931916340) (lf 9150666019036560490540)) (node (node (lf 1810589) (lf 801718803561332750) (lf 1810589) (lf 1810589)) (node (lf 14966972619) (lf 9002920943954426413126) (lf 14966972619) (lf 14966972619)) (lf 3227907) (lf 135250735710216)) (node (node (lf 105015105904783) (lf 1126008766681628692) (lf 105015105904783) (lf 105015105904783)) (lf 5973286937) (lf 3424585) (lf 141304022384676)) (node (node (lf 16711622809) (lf 909820588183601188) (lf 16711622809) (lf 16711622809)) (lf 2105561) (lf 9371864802941729341456) (lf 141300532576326))) (node (node (node (lf 1187857) (lf 945864778902454280) (lf 1187857) (lf 1187857)) (node (lf 14362935495) (lf 9002812842170206535722) (lf 14362935495) (lf 14362935495)) (lf 140204310192311) (lf 9150666026733141884986)) (node (node (lf 160532187643941) (lf 945833994053369870) (lf 160532187643941) (lf 160532187643941)) (node (lf 14027432137) (lf 1098989367538286666) (lf 14027432137) (lf 14027432137)) (lf 3277077) (lf 17247272980)) (node (node (lf 168229171789875) (lf 1107967979624366102) (lf 168229171789875) (lf 168229171789875)) (lf 121510733439179) (lf 3318163) (lf 6979633185)) (node (node (lf 16845889723) (lf 115455700910116) (lf 16845889723) (lf 16845889723)) (lf 8121098345) (lf 7822320290746845429784) (lf 141303082745960))) (node (node (node (lf 17044108140551) (lf 945833992576466958) (lf 17044108140551) (lf 17044108140551)) (node (lf 12175256455500821782538) (lf 945849387216158762) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 1702429936633724986) (lf 9298140910026889052236)) (node (node (lf 12349472937) (lf 111055640756244) (lf 12349472937) (lf 12349472937)) (lf 48933972369477) (lf 3309861) (lf 141304022384660)) (node (node (lf 103366442524850) (lf 7748434234160559046678) (lf 103366442524850) (lf 103366442524850)) (lf 6241755165) (lf 3178869) (lf 909820591874850858)) (node (node (lf 12685058221) (lf 1107978974740693030) (lf 12685058221) (lf 12685058221)) (lf 16846250187) (lf 9150485866255372320796) (lf 78072305008648))))))
set_option maxRecDepth 524288 in
private def p18297 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10362b183aa86f715841d540038976000a19ec4c70005032e25e80028187032c061406b81b201aa063c0d3018d053e258814e814b035c05240a381ae028a18dc4b509450c6625b8470859f12dc2374297896e11b213ac4b30951087e25a84a0839312d424f41c5896a12720b8c0d904e903ee07d8171043d05be0c9813107ae0f44514896d02de11ec455416f824a00cc0b7855f09fe143c087815901c105c6294858d0a0d05be26182ce82ab04c41eb83d114521d941fc817102de22ac164805b084e09741728155086505be18c835906aa00cc092852f039207140e183f90ec61d7c0988133067a0c6c17785550aae15e42af85730a360a5c0ae83a902de10bc14e840c86371d8c3af8131059e12f426384c30b26148c2af85850aee0c6c14b42cf907a001400142978a3615d40ae816f052e103c1678280867b0fe42a185450a920dec2c985870abe16142a9857505de0c6e243833d094a116a18cc2f30aaa15e42a38517161105c601981250a5e07241fc87630ebe0c5c18d831904c20aa416488ab026605c41aa852c8a5f058428c810e8a5b0aa40928033038607141bd82810a2f0a6c50d437b8ec615142a485870abe145c2ba815d02de0a5c208829d891a12220b8c2850a8a15242c3855f0a2e154c2ba815d05e205c40b78175043e14b4297859f052e10441bd8490852f0a7414b442d885a0aa42134297852e0a6c3a48569843e0eac2b4852c8a4b149410f465382c2044428ccb3f0a3119461648260890f0fe4243848d081a10b4212447b859211ea02ec29101520172326c3f7025a046a260c4c1000519260f384b50966121231ec3550386192a31ac6350eaa0f4c3b2463587b60f543df462f896e12d433a84750cdd18ae1f586228c3f0dbc14846158c560fa430f4613896e12cc2c4869307d618ba255c4b9096a162434784770cb506560ca87050956064c3a344db896e12cc2c484db0c6a0fb433b447f88fe2cac1794597818a026a288c51108fe148c2cb4611897212dc30886550ca20fac3294195895606440ca87088c2312e425b86130c2a0fa4308463788ee11d45824635896e12cc26d863488f7031402e447988f611e42bd4447896a009432c84750cad0b9e22383ca84eb0b9c0aa806a84e709cc1de827485bf0b7c1c283c68bdb07ec2494437886e09222bdc4b5096612dc34c8589047608dc5a685e90cf217b4082857a8c670494399461b865a025a2b3c59d09e7159c279441b897212d41e683f70835163e2c484b7096619941f5861a85eb0bd4187423d83f60e0405dc0cd017501561e1823d0476015403545898bd208ec11b8b4d020a162228fc529043d133e25c84b30e85065e2c78197099e147a314c145084917a61df823d046e02922dfc4b909660fc421144db897212cc26d83e90bd1136e25c84b30b7e19ca266c4cd09b513d62d084f48c4b0fc4212460185de19240ae45eb896e12cc19984608bd30fbc319457b8c6e0fa42bd45bf87d618922c4c4b9096e12cc34b85eb0c6619cc1f7857b804e1ae2255c7a30e321dba24ac24b06832d6c06f4025896e12cc34484b90d0a0d04579862907d62d3401b866b0d7200942df4341868212cc25b8689096a1a2c25c8685047608dc31e84090fbe0fac0828628859f0b3c217446b848e10de5ad80dc884313342bd4341896a12e420e8405096e12cc344868b09560efc11e8237046200e43008421014a10dc2f4864d068206d423584350309108625b84b30d1212e434283e9169a19aa20ec4210792107221bc4b709661a240d884b50d1610dc20284ab077e08f411b80390c02029423583410bd111ae0fd838108d612542c485998b3616625aec24b0a7614040704b5b89fe14e62af853896b307940b54b5780620a025aac2f316a7000c2aa857909812d460f280aa969f03140564b4d87860efc13b4b4b813a2d26001802d097613462c884d0968f0cb41304b4582f203825a1c35b05e11cfe25c873e8dbf12e421946dd8dbe1b7411f4b41896e0d44238474387fa1092293c527043d162e0e681608ad3133c2b444cb8996162a272c59309c91cfe17184328e7b0fcc20f46e38e7a1cfc11f441388260f2a370c6e10dc608fa3a0c7410e8608fa59fc5790a191b9e37286e7047d2cf658f8552967710041e54b3988060f2a59bc3fd07952cd625381a89667100c14845218b421482598c3fd03c60472597c3f907952cb625384668a57129c1fc842289db166c276442f896210bc10f857b0afa14aa595c5530b2b161c2ca44c585e2155c22084c50b0515be2c8856e89cf15e42734b2996160a1225fc4bf00052c9e0198b05850a2c140884b25805e04d408844c989921442591c50f1643000c26284c28cab12e425b83ed07de195258fc5870a8914062648500963b13dc2844b1b8a62153a57bc00315ee038226ec59109b92c660af864905e12c5e2af8556962b15e42aa464b85e60584324c5570abe146a323c4b9096a191c32484070c951c660c787189627145427bc59109ed2c460ba815e961f15e428c4b0d85062c2e00185450b0e12fa584c03305052c1e57f8246960b143c581c55f0a912c0639c80f50fc52bfe2a085318b2214c257ec4b709660cac2304afb81be2be60018af789ee164425d450b8b0e142a57ac32d05f5140e2c98502829f0b540a783ed085d2bce11d823701fd) (ReplayFast.packedGroup 6 0xbf420e811f01c205b433184510e09198e18386f88c4b00cc3128131097212d42858b1f021a1c4c3a4466188d61c8a28bc41b048a145c3f1441b825a106a28bc2450a2e185a32ec4b9096a0a4c096841c8c2f1f9c1ec87648a2f10d412287af10be1f3c31a8afd0fb21d0c2b582490fd214dc1ad8b1505e1091630b864d0ede12cc25b84b9096a185c312811308c20c5c20e863508360a4c57e81e1048a1e5c3c687a10dea1162122c85f0ede185c31a8afd0c4a044c20d84b3096e12e425a83f708c20c5c231818703c2107432e8293038619243df81610a36145429c84f7048a1ce438287b4848b145c3d586f50489145e325851706b61bfa32ec7930fa61f1c28b86f08c9318d457e83b9076219241ba462d90be18661ea87588c2f184c31a45bf855216fa140c0330501163e1e683ca8ad7079c32642818ad60a02255c4ab0b1d184e31284b9096608ec114814507e20b24211458f8b1e11e430944ab897212dc25a84ab08f211d4330866307d61862255c4b5095619741f5862d08ee185a32ec4b7096a1a4423b865c8edf0f441ea876e95ff091c57f87488e0b12e425a824705261c1420e811f01b92cfe1f883ca965714c41244b05897212cc11d8229028a0b0c211485f90be18d23aac3d507a61d52580cb230221217e1fa8817897212cc15d84228a23144408847bf896a12cc24142ed86020bb23d1c3f7025a046231bc0330c6d1dae57e83748e27047c3894035815600d402b475b86b60bca3a4c03305011d1e0f3811c8e871f6418087e28deb0c0418386f48e83078408e471987b61d02389c29308391c261fa82a50519189625c84b30c491c16580876a859f06ec16746cf8d9a1b3c1e346b98012217a34ec0090026205a34cc26304bd1a5e3898711047d149e2cc85268d27142c2b4468f8536092c16ac28305fa0b52345cb23021d1a26006842c8d0b0cb433cc37105f505460ff8151047d19de002842c8677122c24283870675112e22584888ceb0c0422042e185c21b7a2cdc3011235090e1218535163e0a04154859b04c1030600185310a310246060809082cb061c0b2467380120cf2335cb1f0505199618b82608cab0f6432a465b8ae6155a32cc35505e1090e121826304be166e18b859a8aff0bbc2bbc263062e097a2b5c57f0a9515a600384be8a330a6c125451382620442216c4bf0b222c7c289439382c20dde58784c086d32be406e41fd8916120c0fe831a8677080c18d42d586aa0be2166c37105f109ae0c981608357043c28c815e834f06ac11181a682df0d541498b08829f0f640a784d682ab15cc125414f82aa00cc09285a105360f5c1ec83d106d21d4c3a783f9085a15dc27d853501c20374125833b04d6143c2848b030ade0a04141840f059a0e4c1bb816f029d09ae19d81af05360494019810f021a07ac10482d5028e150407d8281050609ac1c983770ad10da6019829b0cb2196c0928033021a043c14d83f90aee098c12e825f05520acc19082810a8215bc16a856b01921a741b4465b824a00cc086810f05361d6c1fc82d50aee150428946598a1e195e29c8b03048e144e289828086d30d841b483c68cab0f5c1e88a288c03019c02d45ed87160be22d0c3d90b3f0f4450d459b85de154c2a78b1f0a620a0428982428b27098c12e45918ae6091a05ec0bd0155163600384c08b0f0a1459e82f08b0b02b406a80bf078d160618282ee885f064c2ba42d5841213dc298856f01c20374123840f03d606bc0a382d5085d15fe264810c8afb03cc06e45798016204a2bbc29b048e10b429a457582ea05722b9c5310005055620283d902a915c609280e08adb04d4086456b821e10440e1829c8acb0274003808f09ce13022b1c00516411586590851b02b9157e062805683b307640ef823e85af0b5c217455d8386043a2adc1250aa9155e14d83030495155607c80dc8a9b0a142a4c317055209822a2c16d09bd150e25f80030a1613dc29fc10f01c2070c26a452f84ba154c1548b1f050914b60038b208a532c5c27f452385920972216c0330a162c7c237810d0502103c098842c8a3b05cc2744517860a05dc300451384c60aa412e450d86061162283c17509d30574271cb1301c1138618082ee89bf07940b4415582aa135e1e889ae88b30bbc224cb1b049505560aa83aa884310ac1aa82a905090556092815500660f4450583f908421164224810e88b3049428484f703ca1162224c3f90796070c26a84d706aa12245ac8169036e080c224818489af0494179854f09ee038226ac16d02d111660b4816d01c110861eb83d114520f2c0928033062e116413082a903ca05a40b680e109fe13f45818487050a0d541758489087e1124522415582aa0eae1e88a4282df10841d54155806604940aa810d0a1213dc1e8846901c105560b78125006611cc0aa810d0a1a2c3c0ae83d108d305cc48b40d1895a17b2066c4af08d102de06680b68173033405c406381a2018a032c0d100c912462568490892712b4249433d8a460cf2269c5230a39131e29184e88987148c27144bd8a46135a25dc55f09c112c62af84d4895315f42a644a38afa144a219c58d086512862c6855a893f163429f449d8b3615721eec5a107b9121e2bc858088e315e426f446f8b0e15c2236c59309a5116e2c8857e87bb15ac1ee44338ada0f721d5c5650755)) (q (ReplayFast.packedGroup 6 0x173e17785c9963609222dfc2bd051916f61a282768b770ffc1e545b187f60b0c1464595863a0bba2c4c387043d16160dd81828af70994123454386021142106c4030422083408e44db8846133e21581530dbd12f6201828d166608fe12e8261072e08fa25cc3fd023112de0f380b0896b0ccc04c44b3897a14ea255c09d005908fe1a2823e85e72cf4179447d87ee0f2a23cc1bb0b1e0c620ebc1d7023511de29a839f963e2d5a049c21301260e7c06344758806046a230c3070491117e06980d508af07840554451884a092a223c02f0679106e08f840708361b2a212cb1b05e1106e39280d500621e443c580d3015a0d541b787950d5a1ba418182f10a9e13dc2be8744881707a4055440987b61e3a203c14301b2034c02b43eb82c602aa1f4c7b907b61d5a1f1c34307c30e6c11543df894e11821e3c36d051d0f0e14d8748877f0cbc17b43b98702102c05d856709250ec61ce821508be09d21a9c353037e02921a0c33304c10b7e1a9831885af1724307806f0be105461c2838905f1008e01181508503008c2c241d98046076211fc02305bd08ae01183c68307008c11f4181830608ac0c040258ae60922011c02500462ce401284b909660fec2c442598a72160a122c0e1047714a4178423789a6057a067c3410491009606780250ccd08a61b880ac839710040f3811a822b133427840cf819e18d2012c635004a2bf43b78635004a2bf430b4025883604543ec835b004a1e1425c84b3099e0ff43b2814308461b5c1548031001e2ca208ac023022a0ee423983b106ea106c12283c3047608dc0e58479054e04141ad84750452189a012c23b046e04140124229848a1f6c14d87aa804b009411483550046045425c84b5169a11e431784750c5619c2114c02508e60ee41d8822906ea18d457e876e8453009412284b9096e0f0c1dc82a70cd2009420d82290c3108c614282a90c260982114c29b07aa1d320e5c4b9096e08ec11b8b4d0cde19b408283eb0c29071e2ca847c836b0a6c5838282804b18d401282a9169a0972012c2450fbe106c012874905361eba012c41b006611cc1dc83b10a9613240128375036a09143ef841b07860ee415387af0536111a0dac57b021d00962a584c90c6a2bf43f382450fbe106c01984b9096e12d41e183b9054e1ebc14d802508ae1a1c34084770812043a0a5c18f02b9033e01185be81670ccc0d240238c66008c20d4055824a150a011c02300aa0f2425984b5090a1fa402a86288047015401181e70ccd015631a8245096e12d41df83b9046e08c411485e900aa17ac05981a502fe0264196830f08a102ce01181e102d605a431a80550bd608ec11b80fd08e618cc1dc83b102c62d3412f832d06ea12ac30b40558476008c11b80fd00aa0f2425c84b3084a050c31984b7076208a406380cf0296118c32480b30345052e25983c90972108c31a8259046e08a40d4814b032b07840b5414b846e08a40d48245046206540bf86110fbe1ccc37c879d02e6191a067c635169a097a02ac3c30c660ee412282a6804718cc12283c307720a9c0118033079212cc25c8423055210940988625096e12d41f082810e9200941f1854b0c6e132434186870222052c0e381cb0bd20f7c02a85e70b7a033c0da82d687c3008c1e484b30972108c15484250262189431983e1046208ec122812f00460f2425c84b3084a04c421182a9096e12d426d829b080e1ebc3948637024a2d34320864307d218ea26dc4b3079212e421182a9084a04c40118245096a08ec11b87b10fbe1cdc5a684790d76041431b80f904da188a23cc23b046e2d3408284da87c309141f087ec888f070c23c844680471ddc1e1863307720914153867b0f0e0f2425c84b3084a108c1df85e900aa1aac2d885cf0812179401185ba8b9f12cc1e484b90846109402a83c30c660ee412282a7096a0efc2f385bd0047008c13b862c8b631aac118823b048a04bc2d885cf004600843304447896a009433f8477088d19ee122878705361dda334c67d07be19ea333c6290fd1186612286188cc70c04124465f961e0572313c4b9096e12d4341862707d61a1a319c3c90cbd162658284248af7091431987de880f1624203857a81670784059465f902e18d232ec36f051d18fe01d80b088a311441e7463186de0bea316c4b9096a199c2048668822b1d5408a85bf0c530f543b945bf967616fa30cc3d50ed116fe25c84b307f2108c25c84b3047608a416483f90c510f8e122823b046e08c411487ed0dc604943c443e18faa0a6c3db411587c204541f18245097212dc1e183b9054e1a0208ac5bf0c320f842c48477097212dc20583e30cbe18fc122823b04620f2c08a812e8c330f8425c84b7096a18622dfc3e1097212dc25a85bf0c330f8c34a45bf87c2162423984750b7d184e18b82f28b7f091425c84b707720ec41e983d107c61f043f5876b0d19106e30c87ce848b217c122862d0f9d091630986350b7e0b24154865d048a1e1436b861716ae2bf42a085310836198a122c245097212dc318465d8c26091425c84b70cba18c61f183e107ce2bcc318465d8cba1e12309c635020e184a331c7af0e86092a312c4b50966120c242835503862c9a2dfc593048916060bc80de8a2f15642c042458b7e217c12287cf0a2e1e14312853509f61ebc25c84b7096a1ccc12382490526) (ReplayFast.packedGroup 6 0x34c02480510b55032606487c307b21d42064c3db07ae1db2061c30308a102e61e083b3078a0eec367802f0ee902de0ba848f0989022e06c80d300b1022606c80d3057a0162041c17300c501ce247830702f21102030c06100e6020c15d83c1078a09dc12e407380e60182041c08307820f14138808900961ad2044c36f00c1020e030836f0f7501ce1b787a880df0a1c02c406580ca00cc01886c880cb1df401786d280c7138c0af406180c2018c01886c707aa1b52031c75707aa1f2a030c3c101b2034c1e28059080e0b241f480330ef209c43ba86a90097099c0004047808e012a027c17302bd013606980d70c35012e11a822f0472089c38c8778808f00cc1f4403d8ef2099c35440198eba0f6c3dd400181b2034c06a80d70002169c2d1801900de16dc01e82f5015900f606c80d30b5a035c2d180d50b4e08d41178239044e025c2dc80830e021a8c385861301f21a5a00cc235045e089c11c86dd0d42000402380d9046a08e407e85ae800308d41178239044e000435086eb0dba00f400c802100c201341d3837d019e10dc0f98149009e012c0228065022a02da027c6a1004208d411c80d3009d0136000803d00c2034c06a804d015901863508021046a035411c85f2809b0004350803d0042006411a823901a60134027c0fd0c050136375822f046a08e411386dd01b2034c06a83c50776012c02286c10172016402b80ab09e2128c254804d08d6047c0fb814900820a1c15386ef080a00cc093404d846a036406a822f0472089c14982d30082044c373812f0066101414f404b81b20354001859109ee0a4c22e80dc807b035c06a85c1045e08d411c822700021b7435080d3015a012c1be803c8097035c06985c30dd608d41178239044e177c12482f50a66025c2f0846d0db60224016804781e61b8201ec0d301aa02b401e8371046a08bc1dd80d7008e10d40c281c90ba610ec2f140478002035c06a85c1017213c426684ef094213ac27a803d05d2034c2e1830907460ea402380c304360192023c0d301aa02b41b786ef06aa035c2e1804b008a013c594403d81aa034c00080ab015a035c2e185c10dd60f041d980d907761bcc18785df06fa0c0405c84f30b3a01841ba803d008e013402786e50ba2177408982870081018623984810bc607ec24840478002035c06a85c107820eec18785df06fa02e427686f30dd60bfc06980ab038602b41aa85c30d361a8406483730dfa00f4026804500c214441ca837a807b034c00080d90d82006e1618058800317ac06b80d300c6170c06a85c10036011411a80d9045e000436280ad0156016402b83550366070c1548131007a177c03983030ba61cbc0bf836f03c21cb45938720807b1c0406c80d300ae04c402c82a901aa02ac0e180ad06aa035c2e183c1046a0eec113830f05ea0dbc2f0872d01162c9c2eb872108be068a000c0d701a6018c2e180d5003601141e080d90776000434f804700b202b405582a906aa070c01e85df04920c3c29d836f09861acc03c8b2702e61aa422f86ac807b070c1aa80d701aa170411a822f00e60c0c2e986b502fe0dbc0f086b3164e1aa2000c0d701a6018c2e180d50b82006c0228001046a08bc055803d06fa01cc2e9817f02c6175c105814d03ee052405d84eb09e213d426680c3074a01920a6c0630036000407084f908da00b407c80f30ec100f612485330a7611b4261802d00f205340f980db0b9a00f42ed837f05a602ec08a80648037034c06a80ab01a6035405683eb01ae034c2e180d50b8206cc22b80730bbe0bd42f084d90b960094044801b0d45136611a82390209115e11a822f0472035c2e9817f02c6115c38086a3020a035c2e580f30e05115e06b85d701a6170c043800309a213dc22b84d90d4a1c7407b873089b3000c27b80d901aa1644070829308bb047c0204457805a037c35243eb8d5e1c9c040809f03661c2c003800309a200b4079874a8367035c06a85c1046a034c1178097012a0bd42ef80730be2174a04fc0d301aa02aa040c0d30c21018e2f580d301ae187401080630d46025c35383db07b21ac419986be80e3003c35340638c3a0084353806307d601b403782490a761874010823501a60354117801300e2020402284470c0a1aa422b817e81030364069869f00b20f6c16486b0808f03640698131008e015c34f40638c3a053401081b307d608d406980d5044e17bc04085f90bf61a8c03f8083013e1a9c0d480710bfa03d422a845d008a17fc03180cd099613622fdc08103421a9c1ec86be8bf308d406a822f0bf21ab2038c0d901aa0cf400185910a7613dc1498249008201c408f80e08103035406985ef01ae02542fd80810d4518761f5823501aa08e430985f28bf305fc0b985f887d708d406a82390d4a00841f585f381fa17ca1f5c6a5013a1c040108235047201b41f580fd0c190fae06b80d3012a08d406a822f07d605fa30cc53109ee092403880de8c2f034c06a8615838602aa309c06f00da033a17ac3c107760bd2308c0d5015917c60b1817e8bd70f0411a80d301aa0eec11c80d70e961abc39380fd0dd603cc2f985cb013a01bc385861d015a0bd404b426584da099435845e983aa121200fc4bb0a722c8403c801f04910e7e00882ab073e12fa206c295053210322f3c00f000a20da1a5c34b0686097a2f2c32904c1))) (q (q (ReplayFast.packedGroup 6 0xe2414740498092056e0ad83d907a222aa0adc8b102970f5447540b9855e0a8414640a786da0b7c05c82908093012408a83cf0902052c0ad819b07520f5417e80a711bd066e17e83e882b7052c21b815b0752128c1ea88df0daa0cac0cd84e3168e0efc57a820b06960b14247c3830455066e29d83a482b70f24094864d0386123c26681c307aa0f2409488df0daa0cac0cd83a5118a14ec0ba850109a6037c071815a891f236436888d5033603d424788c0886f052c45388af114a22a419583a50a6a14ec29b8b1f0a02121c21b889f00660984154828506aa0bea21bc8ab0d8e0f24094819b114205d41f2c0df07ca10fa0a5c3eb086e11e41d484a3099a0f5445d803302960e141bf88c504c605d4124853b09a60cf4075815c8297224c271814b0ab22314178835b09be23b2271c8931176004c26cc033067911e645388af114a22ac26c83a50a6e2c541e482f106b6097c4598b2d07be0d4423c44d9862e0bbc2a784f70a6209241f3858110f510de32687a302820fac21b44bd899a22ba21bc4a9097a0ea421b84cd87aa23a221bc1c3079204a426683a50a7614dc2698b15038e2c4417886cb06b610dc46444cd862e0bbc2ac84d316220f540e388c4897b0f2409486c7115e229425e843711660d6c21283a4897b070c18b82ef0ab2134c58881c7114112a645384a387aa2372247c17501be13dc28a8b10890322541ea889c886f2cb40eb858507bd0fa645280a711510ed62a58282874b1a64124414b8026052c28d8539162e2c84189c24b062309f417842a581c605720a5c1750295071e0f08168816f0c4c1da8310814f0cac17b409387aa2312035c48709f9012604980a7022a12f415283a507d201ac02480b711a60aec1a087091122071c0c78506809310dc25e83e902ea120402488b911ca0914470448191b6235c45b8245839a0912035c06b079d0fa646c804911c50e96461804911810a9645280491151071e0e388b8816f129c25140a7816e129c1b980a6816f045404983c9074a0a9424080b70602115c46c40b787d202dc21bc70907aa0aec46a43e98792231c46082bb051a0a4414983550a850e9608a809307d201ac24080b70602236436c83a480d70f24094806a816f0f2405b8355051e0a4414982bb0496236446d88d70a6e05d424784870ce902de1e482f10a9e14c41258293051a0aec46c88db016e235a1f4c6cb074a23021cfc1871659029e17f80a6854b227c44a88af114222cc1808175039a057c58c851b06aa14e41478293049504561ed839e814f0f2408a828e80d70a9432682ff025a029c03541d78256075a151c2a30455024e21b83e907b6059c0b484df0952024a0e3c12511c1024e0e183c90126238c46988e505760a343848291052623841aa824b091e071c29a44bd9132012444d44a98126238c183887e80d70f24146806b0081128e1b682df05fe0456151811489430aec384448188ae226221bc43707d1115e15d8709079d10de1ed83d5086e10ee18088e8886f0f2446a82bb08370a34148829306aa11421f5c3010606220a024c2bb0091024e1e4836f0c3e07cc17d82bf01260c8c14043c786aa0f1a1f4c6c707920e7c45283e385760a3411fc23f05210f1e149828e87730f6c1d4c3d511a9066e0b4816703b607440cd8182825304a409d8118874f0e7c45243a5857612f21d1cb5305e10e7e1e988aa83f300c41cf410383f20ee2080c103046604021c0c0110bcd0b7e1ff83c681a30e04068421988060a3a09fc219027d06fe0df82de8743100c08e439584da09220ebc40103ad0e160d0816685bb08440a2406b85ba01aa1bfc33304bd0df61f8858e863f129c24543098586011a17fc3f5054a0a3a057c0d301aa02ba179c2f305050bd608f811a85db100424441a9836e06a216cc25d04c20b4e13183170b9d0a7e14f89050606274214fc301060a23f2144c02f0ad90916092806284370ff40a1811c8417097c16d826083f7043c0fbcb1d01c107ce14782d90521030601980c083930fcc24b8488836701041c282a682ff2c54030415183c211d209fc3a104e904e609f8139030505360b481b702d5049e0b980e102be047c0e1811a822b0ffc0fe40b985b2054417d83e305f1018618182f080930cac130404787f60a4201ec3bb07660184174803d06ea012402380658802050c3a3404781b2034c02c82c9008d012603082e907760ecc01e837501a6035403281e7015500f60a68127049a012414380610782036406980d5078a0d54020811f04e2000401e80b90e4e1bac055845f0386020c3c5403d823e0934133869f0d4a1a840178303007a045422f841a829b0b0c024412780920b0c024812705761b42093c04901aa01840698355005e0aec3d2872b0dda1de418180ab08be070c3c78173163104560b98244816708d4069822701ae02540598096809303640698059024e045436a845f0f3608d41178239044e1d841ec83db0fca1ef41a081a30d2e063c0244115822a018406980d5078a08e41aa83d307aa1d4438483730dbe1dc421184a50cca185423f414987760f141d983c10d9e09dc34f826d0001049e05c83c1078a09dc000825d007a099401786d4822b036406a822f04720fd42018289025e0102089c3010b920bb207ec31f0c95014618b80968093036406980490b6a0114305404981b2) (ReplayFast.packedGroup 6 0x1864016429786a20a5a39fc09d00f107ce1a181f2899b0fe4266473d89a601ec0af80b5038602c238ec71d13e51ce618085ce8aff27cc281c3d313f10aee0e68b1884b70f5412d4291857a148212dc3db07f60a44009825b13ad0a461fd818f00260a4412d893a831b063c009818c852305cc181815d09a60f1a02ec3fb00b9029e1ff80a6851b10042bf40b987f602e212dc2bb05220a341aa829304b600f41f1425b96aa164418b826304b5063601780cb0cfe140c09a80ed01b60a2207dc189031a03ea09dc13b03051cde4ff873387a227e2396ca370e570f54570472987aa2a12392c3d515e10f3e1ea8ace85bf0f3c16f472387aa22ea390c3d710851c761eb89fe8e330f5c4da45138a26015a17ac1c305ea2bda389caf90af919fe009867e8e1312141aa848d09890f1e2ac853b078d1c1615e825c8dff125c39e45c3801e223a20fc48d023e107a147c3ff051d14861ff85c2839f14840e7442586b6109428c46fd87a6292237cc3d515a11bd61fd83ca8de30b0c22440fd832603f2376c30105b11b960188b208dc70f4451f42a5854a170236fc3d513cd135e26b89b488930c0c146829105260d5422446dd801e111a224c44900c10eae1d58a4a811f001c04e808e8db300cc22146d78cf627da336c3f70b1d161e009866c85b3161c16c46d586021812369c35b0a9b0cf45aa854b0a990c461808310872700cc0e683928da300cc14246cf87aa2662365c00f0d07073401786828d8b001442246c184c62caa259c3030966161e1ad82a90b0d086618182f10432092a1c4c3890b811afe2b8862d09fd1aee15e8260851300bc144421986aa0862334c669122d1ab60198031113d12ce18182d8895709b407b8395096612aa355c3d915d11a6e1ec89508957001c255463b800e18ea1f1c3fb07c51a66349810e8d2b0ccc328469187a22a6a346c303072a19cc29d46898a021a02144c00f0511086614982188d0f0ccc232468396462c92340c3030c0919fe0c785608cfb0f544ed467b87aa29fa338c3d5127519be1ea892e8cdb063c1c9466b87aa277a334c3d11239199e52283d1149d199650583d11421198613680070b21197e1ea8ad88caf0f5446f4649824a0432323ca3d079a28ea321c32b0ca113be1ea8a70893f127c2774641800e09b404e80f9169118ee13684aa8c6f2a041e68a828c6b05cc49d4633915a0f34457462f91ce0f34474462d8536195a163cacb079a2b3215ac2c7056a08aa198c331058e0982315c3d51589126607c84ff0b81120e1b982fe882b0f544eb43138a722c5c18943e587ca092a162c0b500f50a3e1b9828e85670f24253841509060b141598499045518a618186128c4f0f5452e462587aa2a52311c3d5152d187e1ea8abc8c3b00c432d428996420a2230dc01302a9184614d82428adf0a6c30843ed8a62091c2b784f707d90da600983688c270b2416c46118066090a305c0310d1108fe044823e8c0b156429d83108c07180c4eb43c784960f1c178460387aa26a22dfc00d088d08fe2df82bd047d17fe18282f08bfb0c1c0aa436981ea0da223cc177077910c6295847908621cfa2fdc11f0386018a2fcc3d312d917ce4f183cd13c917c64ce83cd133d17be52183cd14890426084815e8bd72b941e68ae68bcf25341e6894e8bcb2b741e68ade8bc70f4c51a436d860e0db22f0ca9d079a2a7a2efc3cd15d917761818251067a093a12ac4dd0a29094612a82510b9d06ee0dd81a280bb086c0a182c300b9176e589815e8baf0c0c12745d387b623e22e8c3d3122d17361ed83d31489170e1b982908b8305cc06f45b9802e002c41d446b801611aa2dbc17315ed16d6287810e8513143c14445af8022005c451429d853a11022d6cab5079a2aca2d5c3db07a6286a2d3c173048915c60b985708b470f4c505446b802a2052207c26d01f211aa1f6c40f07da03722cec30302e61252294c5290b01007600e80788b2b099c23042af84ce0c0c15782488b0b0d24051457f83c6046a258c3db07a626ba134c0f904d212c42c0456d800e2be42ad45078606133e07c8007013a09b41ca84b3005911e61e484a7099e14aa134c01504d203e4255445786020c0c49e4443872a001c2b9443b85861c221f2c66b0a690f3e2218484874b14e458b83118afe0922024c3a90622012417e82f70656056a0a5c3d90295012602483a9062212040b683a507b20f54475832b0a661a6406743a5915e22ac1e888b106560e9429d85370a02121c1f2431180920ea4188850707aa10ec46f4311879e120422b824d02da11e41ec83d511d6237c46e85330ffe033c24a80df04c613fc1bf8b1711260c442964479915222ac1e88479116114ce07a80f30ffd14461e481db02d6084408e41d183a207fc08d4507915e0c0445444f584da03e4067425984b201ca279c343062912c625884fe89e3005459044ed81c2104423784fa875304541d488a489d706845ac44e38422008a1f0c3db11a50ef61bb815e8547099c2c842a185420a8a1d7c2b90bc90d2e190834b05ed07ce14881f307c10eb61d683af06290ede1db83bd062913362538482882b0f242118415090510de29d824887070bdc17d838306290fa606f83898cbe13f21b6c4f70a62116c06f824907de10fa16fc4a708c50abe29b8b150b29093e2ac853b05de093c124419b8706)) (q (ReplayFast.packedGroup 6 0x2d5418b831d04c21e9200cc019051e006405780d301aa08a42f6404d879a1bfa025c007001a1a7a00cc04d009601fc00c80d901aa08bc11c805308be01143c08041055e1284097405380fe117c057404d809601fc22f87748097185c04281070042036406a80410102047c029803d0096022434f869306c1012e040803d0042012c358804d0b690216010800d005e185c06c80d50082047c345407f81a6035430a802100fe020401e8085008a1e442c38756810b102c04f8081007a0d5401080b3010a1ba40308559067a004c3a240858bda0f041dd830f010a0084113822f04b608e411a86e0810b008406980d700c20c0c2ac84d3067a058404280870b8d02ce040803d0042036406a87950082047c39786b501661bca03fc0d301aa13ec205809f00fe0a6c0a480d901aa0104096811f0e6a1e7c28e86fa8293102c01080d901aa0104096879f031e1d9a03fc019046a089c0d1807f00421d140a4801316150526036828280ff008406980d700fe01b4141854b067a021404385c480ff008406980d702c218242ec851b00fe2c8204fc0210f161d2c34c809f0386161a064c2a9165102ce00385b6809713c42da40218032012c38780210526036406a81e90e1502be06c80d50d41012e34c80210526006406c80d500821c04351811f00961c34044858909fe1554388407180222c82010c01900421c3c38586a300961c3404486c3000a1a64038859080430204057827900a60064010871701b203541e2837d036502be0368279016602bc06482830a82006438a8279046a036406a822f078a0eec11c82270d2e1c0438582a708ba0fb2059c149003202ca064c019004219b438b406d86aa0202010c435004208d41178184808b034c06a80c8804300841498019034a1b0c0f1870b086a0f0406c80d301aa0eec02086db062a047c03687010d4605e45a2860709fe011400f41e985361c54020812d00a500860f180190e1610d41e083bb01ae1b6c18a806d049614ec28087010d4605e42c080210ba9078e00c870b060e1b6a0d2c0190db61c040bc81a5011202ca025c0190e16012c35141a5803210d436d83c107760c54385830700da036406a80d70baa101c029804105261c043518021092903261b780ac80db036406a80d70b6616a403685a48167104c38140af80321b0c018870e80e3006411a822f0472089c351869704da1c2a028c1e30435013600c852d0e19006e01680028033006422f801a80330064026401b878a0ecc00d83c101a60a02026c7450166102200dc0d901a6032400d80af009a034c06b805100e2069400780090d3d069603880af06d2193c1ec87dc80e300f41aa875d0d8e01c45aa40c9815e0ecc06980d5077603245a88374819302bc026c0d30b36013406440af80321e2c00c803d06aa036406980d5045e089c05580af03d21e541b986e900a61e44181804105260f92025c3c1078a0934138804a803300640ab823501a6089c06b81a5012d1a860298040871305cc1c4469981a6035427dc03d0159069604a832f034910e60798afa86ef0ddc58840198872093400c80d301ae025404b8317030e13ea327c355007a2d5221cc64f030e10e2327c0d301ae025221cc43901a6035c02884fa8c7b0fcc2c746218dd605cc39344fb81a60354055863d015910e63dd84fb0871102e06980d5045e089c2054027804e01e21b4c0d301ae0da230cc7d10dde17f43d344fb81a6035c199809688731f741e887d684f709ec5aa40cb88da032a209c3db0e190da60d0809485af0f543ff414981b2034c1648058815f034c06a822f044e08a42054053847208bc21c8619025e047c1e083c5077609dc00082650c420b5c13686a50d661a84019805302da05e435e8413061e013435183690d4d014e01980d901a6038427f84fb1606142c087810d038604c4057805706aa0524142805315ed0b5e13282350472041408f822f044e1cc43e586b70dee00cc16b869901c21b2427f83030a5a193a34cc6f7023e0f041dd816d02e6104c3cd830f02d201340e186990e211b26070801f09fd193e34b804d0fad104e209845285af1bdc39883c1046a035411783bb01ae0c540c282d70fc110e630c8239045e04bc1e0823501aa0f141dd80d7079a0c640828277062a061400083ef0e621f8435b86f705af05e418385d5004e0b5a1f7c235045e061406a80d704da1a9435e86a1087205e432783ef05ad18863c1826d0d5118360028af90aa910e618386a101f209b430684390c41186611c822f025e2cfc37586af0e4e0f0411a80d5045e0eec11c80d7079a1ecc18a8185020a1eb40bc80f905ad17b61d980d301aa0eec05680ab03ce0dd22c4cb210a5a001436144e380121c4a038c00500e10d8608786c8855f08d41178239044e1de43548707055e1b9a132c2650d6e099c3de42a380160a8a118cb17160608c20cbc1970199084e1078212838b071418d83610bd9087e0e28589061a087a1a4c349069e0bda24ec343071608aa0eac1d502d10d761bd849d06b90e3e1c7831a861b0c3417c428d836e0a342718b3083e70c1c25541418aca16340c3847102ce05b439f413b828204ea0cdc19b03e5166e19781a1013506a60b581a902d10d461a88a19143e0c14487435186a2166c48a4351860e0c0c51e41bd833206f404a4213842605aa016c4d101e6) (q (ReplayFast.packedGroup 6 0xdec265859903ea033410e81b1092611020fac43f087a07d42494237895a12bc21e410b96422c0427f802d8386135406f402b805a17ba010c00705262bdc1728021023e090405a802b00be0102016c02d001208da016c23707b60b1c01686370bce17cc07985ad021617ac1b485e102a31a242e0410b8be603cc02980d3062e17c41b485e10b82063c27c84e5011d00b61ed82c70be616b408585e501e600cc0a885590a96179c2608003085a139c27b802d01be1704131824102da178412f825d02ce0c5c1548187050a023c1aa85f115ea0bbc2f54151821613642f2410b86ea0b1c2f3810b0b5a02cc34085ea82370c0c1e3410b8792042c317823f06ea0b1a085c10b001e17ba085c11b0bc2042c0a884470c6d08de43883cd10dd046e08585f30792111c31b811b038608dc2f3410b8bde132428085f3023e03840b6810b0bc205cc2f3410b86d205a431b81c3005e04d4085437587b617ba1b4c3c90a2205321b2c4bf067a2c7c29d868e83fb0f240fe436182d612240b48203036e01d2160c2c100fd0d7e1ea89e886af0f544f2434f8cd626b21a6c4ff09761cfa0dfc1bf00260d320dfc1bf111200243f841bf801e00341a7409986661a1c0df8098869f0014409434d801a001c3f94205840a0e3a1a5caf90b810d16118851a866305cc2ed85c0864f0cc429180d501ae0d9403f423782e608da191c523059210c218fc5290bfd0c661ea8a14862b0aec29684fe83bf0aec2b184fe8377035c59683df03be06ea15bc18f056d0c3e1ec89d285d7070c1aa80d685cb1634238873e85bb0aa400981ee85b70f5453442cf86be01fa165c44f08a60d3416742bb81f2037a015c007005500b6004802c857300cc324412987fa04a20f7c033165100ae04e802a821b0a6c092803307ca14641ab85350a76142c2378501021e043420880dd01c208240a381ef092206bc29342b78326288215ac3d714410ace1ad8b0c855f0f6c1ec8a74855b275c1ed89ae854f0d14172807e834b016416581a485430b0c290427f945e0f4c523424f92e60f444b641cf839e14920d2c2b700fd068e0d1827f034907461f983ca82c703dc42b80f5106904762a584c90a8213dc092853e80030ff40db816303a2000408e414d83c21d040a6811a846b0cf429e854b046a093a0bdc17b02fa01d212ac371059a137c0f283f9089508ee12a841f04762d1214fc29b0a850a761e88972852f079c06b428d8b2a2d6c2c0428786de0a2c15c82ad05f20bec0568343071a01fa140c02f0c9109fe07980f9122d09de13b88f713160c0c4cd427784ee23cc183898684ef0c1418088f084e30f6c55340f79046273c07b89a6834720340d1880284cb225c07987f884c326cc42080f91489096e4e089c7060226ea12bc901129205d44964255860a05e426240cb8792137c0f2816d053900ae065802a84730dbc1844153867a1b5205ec3f90a5610ac0a982dc814b0d6c15d4095839a06aa033c597012a0c9c0524057818a015c03a80810179015e09e806700ad08d612b82eb050908be195805284570ccc0d0846506a612d2113c15d04aa1cfa106c5d112210516110822d0289008e0b4802302d5031e17c82f706be0c8c03f4023836e0e8423a820d004502b605680c70161085e1b881cb03ce00e601c80b0842b03d406f420f86e612da059c36f05f60f241b780b280a7014c17d420b85f602ce05982f8829b05a40a68022815f2d6405781c683d3111414b41dd83ba122c10a816a83c7085c13a41d9832215820dcc3d5132106ce55481cd14c5031e10780c6834b23e407b8902834703d4402419b87360e7421541838b3e28820a4c3d5154104ee14f89cd13c20c1c4804139827205cc0bc8a9e8273253c0ba892e825f03cc07a884a8137070c244409787320982022c09701360d3c022412d818a025a082c59b065e012c05482fa81b30364410882b02ee200a06cc0d910a605e440340d982ea05cc40740d787f20c7a06ac2db05c614aa069caf5065a014a000c0010275030e000849c816700040cd40af80020a32053c0010569027e00082b281170004053408980020a82043c00107c5021600081388047000401140818002076203fc001045501d6000818280df268c1ed89bc80a70004130839904160bdc1a5848e809706840b540458372029201ec32b0cf100661ad82828003000400c80d301aa02b401e82870032011414983c1078a022c02582770b2209741324021813a1634238807480031a64000843500320a4c040835500a60cf41da8618800300640408045007a0a4c01080010d6619843e54001810200f41aa801905260a0c040800101a6035405581c3007a152c2648b1f004203640698569097e1aa4289804a800300041dd83c5003211f4153400187760f1400c8045054e0f0411a8239079a09dc08283190fc20c541f7800080db0d6c06140538042004c00386a68097012c010404580da00641498021008a1b3402987a701160aa43578007010200f403f405381020114366801901b2034c037404580a61ea40228021001a006414987a700622c32029c3c10766034c1e28053050101fe585827e80a70eec00c80530f4e0ba414983b301a603541ba8b510f1602ac2f681c30eea2c242a38b0f0c42057a029c0d301aa02b400c828700a6022c366405380320a1c01e8021001a) (ReplayFast.packedGroup 6 0xf5434d40b5841e0f542758994812302d40c780910451048e091880a803700cc00d418b80660e6a06dc00901b502f610e83030179048e0b9839902dd03be0ac80da817700cc19e84c115ee0554590853b08e2048c14c829509fe092403c807b067e02ec24f821480af2d6426f81b7033e015a064c3db0c3d027e4c484451265024e1ed809f01de024c00487f88127027c07780c9041e024c2518033164213fc13287f9165e15f457d83d5024a05d42d640ef813e03bc0c58009031a1ff434281be831b00243fd418b8192083c049809f09460b1c0b7c033054103be1078093013e03bc251415981d603941c440c9813e032413a81590e46085c32b4159812603be077800905ad03be1ea888101b70c0c0b982a1062613fc28d82a48193027c1f040bd81b613fa04fc093041e027c0648135005e003c0c68b210a1e0f641ea828107b62af456e899515c218f404c409f841e024c07780bd02b21004018837b013e049c404415981de0b6a05eca650396047c498851d030e063c0c88985155e02f425a83530d0d03be107809301de00c4007838f02e603c41ea809f101903c61ea892681df03bc07883d5042e2b62078c0f1124903be23983d50f921f34077894081e311cc3bd877f01de29e41ed83d914da00f453e40ef82e60c0c06d84ff0a36170407080f101de056206dc539162e092c12482ef01b60bc20acc15d02be062c0e740db87220de419c82d106b903260498135005e003c1bd8289160214141c780db02b203b205ec3db1549027e0e5811f09c5024e04f80bd0192024a0a2c3f9094e108406b40c987aa027c05e820f152e032454c8371059a051452e840103ce0bb405882e70409051617e8a9d080e14e428c8a908193027c05e8a9d041e2a5c0078a910c3a24ba05ec0c907aa083c0f28b59015e237445d88e7029e23ac02584a701ae224c05e835505b9032610780af09be05b41ea814503ca032409a81f7165e0fe4015843506760f642538aea8193083c05784df02da2d6400783d5028a00c40f283d901922a120a2cadd14f607541f7409f828a024c0a2809f07aa117a026c1c902de013222fca99085600f4229c3db1529027e1ea809e889f0f6c52b409f88a60514227879900622a441be8a9f07b62a5459f8099013e2602229c439028b137c5ac81b703ca0fcc229814488bb125c1014145889e052c26f8b59036e07140f283f307aa0514355845386fa129c2428203893606120a2cb59001e00c40f280af028a032625380d7017a0d54064414596b2137c00783d5006206dc0e280af080a11cc1ec8a85165e0df409a802b156e0c040c280b712a2051410181ff040217dc32285fd020618e2227c20f0c46083c0e284df02da07941f9840507aa2b6459785e5155a0c041ec8ae1094e1c2406b40cd853203320fbc2b903ab04940fb41c586e2095426f8b5903ca07540db818509360712225c173058911160b9867e88830f644d0438787aa214218dc4a707f2035c2428387063510f61ec872888730f54215c3d9154110a61ea8872846f0f6411b4413841e10361ec872a880f04d4287840c87c3083c25140f581e603d2137c3d5080d085621c821504dd0a860b9838e841f0f6c04384150542083a16ac3db0c55083e04582d5041e021c1f0420f85aa120c107808707b60b84563420f841e021c1ed8a6e85ab0f6c20983db05420b5201dc03b169d0b562148483010e0f541d4842b05aa2b2a214c20f03620a3c1498087085110ae3fd82e110c510a6531884914ae03cc2ce8922841f0a3c107803f0395106620c84cc884f0c0c0b98b5c883f09b42c8425b8c7a096a209c087082910461ea8a90881b0f541408a9c851b211c079828c85eb2c8428d817505ea2c42205c3d91179102609284e2880f0f6457743ef826a0a021f6c4a701790f3e1ec83ce824f13fc28d812687d30f5455343e3828612e20e7c1ed039d0f7e1ad803116510f160bc82e4878300441ddc35b16510ed600280310a990ece0c9800d0ac10e862eb839d8a02134c0934337801210e2199c30308490c8e0b9815c835b00c4007838e833b0c8c597409986660dfc04c83df033a2d0204fc301080a11cc22a80130c3606b4260829906aa0d64243809f066e03321cdc38f0733039407583e8871f2bec071856085ab049409a8281163a15f20b4c3170eb5045e0e1811f022d047609280330536047416a816886f7003c372437580660d921b4c1cd005e0dda170c12505110b3e2b98394858b03cc0c783e8818f0c2c06341ef806607bc2a48b54858305cc1de42bd8642029a103c207142d05fe0bf84c081470d2405140f5907621b407a8826818f031c1b382f885630844214428785620b020b1c36f05162bd40b1423f858a02c2044c3210111058e15e828681ef058c07b823f01f2286a163c3d511010a161ea898884eb0f54465425f84be0f54371425f8d5628e2112c367059d078e26d81e304ea109c11282e084830f4441e423f81e603da11ec3d510d908de1ea8ab6843b03cc06f41db816a01020b4c24b16ba14d40b6850b0aba05a2068c0d10ace08f203ac1db00e9081e511835b143101c60178070835b0c040d641f582ea00aa0eac3f9091107160e2820303a906c60f2828f06e618fa0d6c2f10a9e1b0429741098a02134c19e810901c1065e10381ad032d033611b8295081a))))) (q (q (q (ReplayFast.packedGroup 6 0x1660408133007a024402c832106520af403f80690a460df40d2805b05c6084c09f813d02d6108c0bd81d30792059c10f82ca80b3020401e82fb05ee025c185807f014e01a402c8213015206a2099c1c5010300f402b8080816306540b9819e81030204332814901020f643324081816203040588081039e021c0b040b1810204cc0e78087049e02c45278a53146e07340198843000e0ddc4da41338102073c04381330182058605a81cd037104ce1be8087049e06240588a37108600cc00381328163064c1e88a49146a058441e4081839e02040d380b10386030404381b98b0e00cc20641a7807a148c131824f059a02c417e81c3037209ac28d85390492167a040c1a7165e00f429182cd03d20fe41668371165e00f432883290a460b2404882e7089a0a9c2c284890202016c0e0813d0101073e21e8736816319e41b882cd01620e3427941b9859a021c17e81b88313285c41a8007031106e65108a47146e1b6442141ad860e0f120b0c00707250086010842c807b021c01e407386de082a01ec03d02c206b2035c06b00e506b6117872c82c300f41e883d91469045e27f851b01ba045c0b0416b82d606a41d882b0833f05dc4d9419591f205d448d418d87b210a20a5c241108502d61ec8724813f0aa41318afe807b08bc0a5803d0322027c05a8001013e00c401e800f07aa2a1409a887301e6042a04fc03d031a0654069809f033e223445f88c510fa0cac17b82fd09561fda0cfc031001e0df41ea8a9106ca2a7204fc09f0902027c01e80d307aa224c440818f0a660e2204fc18d01a600f41be8031001e027c1ea89cf06ca278a04fc3d50062003c04f8365071e05cc4a64195832a052e0a5803c832b00f41ea818d06fa00f4018800f07b22bac1b28ab6831b08bc0c684390079063601e815b031a06461ec86de831b09bc0ba81ac816b0f6401ec03d038a034c05a413386ca0eaa05ac22f0266064405a4133845e04ca0c5c0f90c7504ce0df818d0d5a000c1b284d1016a062c1e8891d12e6210c31d813306fa0c1c130418d800200f2099c44307a2210a029c2a904c611dc123403d831a00f40c1815b0266014c1e889b480a706540998053065a067c018836507a20df452541958266063433c832d032a067e006829c832b00c400183d1149e04e448e4133806206344d78a0b148e0654342896d001a04ca0cac031148a05d41d9868512d9063611780d3016a0a7405a818d03230f44510418d831a02d414d83d10c1622c20c6c0b503162cfc05a83cd07a226d452788b1142205d401881df1085062e1e88a4a8313288c15b8392829b00141b44029800e00a20a0c1dd06c104e60bc836c812f0e5c04b413787b60f3a097c3050475015e1fe8056816b034c05a8a0b135e22ac50d896d006200340978a4502670df41b28a42825f1304587842f045e291a05ac0b513f200060e38001032904660ca814d04221d0205aca1b00a602d44d7811d14860c5c196896d06fa036e5228033122e20f41838140816b034c50580b50066093444a89b712ae1c7c38d81cd001a2c045908393026e04cc287851b0312064c087815f03e20f7429240b5941600cc4b688ab1492003437281cd0a1e146c0878b11024a2914049c37d148502461b1830c80af0b240a1805b006e0462028c3db00ae0f54028809106e20b3417e821714e2249c57a817312f2063c113884a8123015c1ea80b50126019453f405787b6015c1ea820f157a02d456c822f0819015e1ed83d5016a015c048800910da0dc457a88608123015c01983d500a202d4049809106e219e457a832f079d0246562894502e6076434a8ae880af00cc1ea80570122004c1ec80da812301441ea803300ae024c019812f101a1304273800309ba0b3417e8679062e05cc0ec807b0122036a097c679059a0d0c18b83d901b6063c2c38565038624ec193895081b7264401e89a080af0f5402880b5133211144a24029813a00a2028c3db07aa02d40288a99152a08bc2154051838a024c0288057016a083c56c8a7f006625140288a7f158a004c02a833d0a762cbc291802b04c61184558405787b6015c0e280db0d0a063206dc057038a189202bc0b50126015c54c8a9312fe1a543484057816a024c02b86ce816b024c03283d5025e02d406d8a69006603dc42b893300120d2a06dc0b5025e036c0c580ef0066055c406813909c604941be894c81b7212c06d8926825f024c10783d507b6103455e80d58a46194406a85bc817b05cc18184f4816b024c03283d5025e02f405a801314ba2a440198453000614c42608b15125e0c4432d8a9f06fa2a72097c0bd016a083c5478a97109e141c49540bd816a0f541ed80bd0026137c0b6812f0066015400980030a62130458a833710c2215c5978311005504be5348927025e212c181834d01bd02f61078aad041e1f343e4847309be05b44a080bd10cd02d61ed8093016a01440c8818d0126050c23d4191812602d40288624831b0f544c040c187aa110205ac0b5032208dc05ac18d0126083c0e780b50c4e188c01986250d2a26043468814816b0c0c0cf80b5037208ac1ea80331032002419b80c102f2267431e899e837313ac0dc41cf887210f420983d907aa00cc4398545066d064620883e904560a120c6c66f032206320cfc3d514e208ac4bc419187aa24ec11588f4831b) (ReplayFast.packedGroup 6 0xb41ea805b0012014455681171571016e291826307aa016c060c0f3001200f41158ad9133225140198b4a816700b40438067005a02cc1ea8051031a219c43a822b00660d6c0f8854c8167029c016408586fa23a2033c02d010e019c1ea80cb0a461944131831701660304019808511fd0306065852304c620a448183030ce610da033c0cd07aa02cc1ec88290012030403389cb0da62752066c033139503060658651062e240c4f286730a2d02ce01e89de80cf0df406582c90a462cbc21889d280c30c0c2e48060805b069c0d283db03aa00b403383d5016610d4060800f005e015401586f481830fec0e282c3089207ca059c45701661b740a540b388ae0fec37a841b05860122033c02d07b60f540598ac4805b03240ea81a5018200cc02880cd01ca03a401681f306062d0c105820f00ce06a2066c03300a20cf42ac81f306062d0c0de40c183aa0f6c0d280c105aa0f5408e837d1595030606481ad019a00240fd886501d203940198051005a0c042708b43062e082c10780c1035100b62a9854f0a1613dc0168110819b00cc1ea83d900a207a4566833d0a761564590858309c2198c180833916860e8c0aa85190f8a0d6406641e985aa06b60d68abf023a2b4c1ea802b167d06b60f480c900660f54109893b035a218210ac3fb0de1078e019802f11a102e606383fb06120b0c2d8843b01720d9c0f1421387aa0f6c4c84095806602520bbc177060e092c2a1853b06aa130c39e4211806222d200bc017001e235a107c0170026264a105c017001e236a102c00f00121fba0fec0170d3907ee00b86b883e70f6c33841f18012004c40c41ef8012004c40d41e9820a04da0efcb3f15d907761ad85fe8373003c004880081cf06e452b407f8066073403f81cd00660e4c0738b0083b300f406441d787aa021c55641d587aa09c20e9c0871555073e00b80130b85071604383a883830f6c27741bd87b61be20ddc3d5010e29ea0dcc08714b106a61ec83db15ad069e1ea8452833f021c54b4123807a048a065c48101a60d3c25880cb1352021c4d580f5134e2074018813f135d064601786d2819712c420a80870cfa00c40cf80cb03520df40078191067a152c0d0828307aa069a0d4c1b9006206a20d3c9cf0536278a0cfc0870cfa021c06581a706fa0fe41e5819f001e06ec09a8b01038607041aa81bc8383003c09a8b0103862ca4154819107f2129c1f682de837b035c0c841bb9376271432d88fa834f069c0dcc0870cf906a600786d306bd069e0078087033e032c1be86d313aa27ac32d89088277075c0f3856b0635032e2588415034e06a401881a708e6003c06980cb02760dec19e85830ab20bc41778355062e06ec18781b9067a14ec28c855905e20d6417783d50cc6092c19c83d90e7603320ddc099037506e61ec89ec81970d5c0d38b2f01a604ec018800f06f60cf42c185590cb2032a0d4c20f0cf9069e25883d513ae069c1ea835f0062273c37689e4834f0f544ed8087034b0f5415641a186aa0a5a0cfc02f006226fa069c03d01a506661ed8718832b257401e8958832705b40e18189824a07ea0bdc86f06fa21c20b1c4a702c60be20b5c2ab00620f020b3c00b04ce08d4151825304f502ce05986f482c713341c581fc82c309642ca415180620bd20a5c3fb078d05260e681250d1504fe00282ce81530a6c05440ab818a02aa099c29b0545048e52d802114f1045e1ad81ee80d704940358b4481eb23e418189a6810b0c0c2e74035810a00d205fc223017d03ae1b782fe808b0cbc1df80c5008902fe119819901d500ee1b78b4f007602fc318828b064a0a1a075c17b02cd036e0f0864c81a712c430140c787f602e410580c70449019e1c281a1018a06f403340c18342165a00ec01d00420f6406080ef10220024069835b076a1534019892900ae2212069c0510169030600e83d900a2008442c8abb00120d6c2a683b50066233402b8a6a81770c0c16940a9806219da00ec01d00ae056c018814b000a060c010833d0d0219a200ec14b0042060c00e803313f202f4485401d8296060c010866902e60c0c0a886810986007419e40818606007a010c03d004219ac0108080813f14140768131022d008601e80a90042015c46f8031013e029c00480f515f605cc4a240a987aa027a053c03d0479027e010803d1472015c4548031007a20ec0ef81731229025e04b837e804300f41a7809f0152029c0198157007a008419b817306fa095a010c03d0066286448a8173004225ac05d8005115200f434a825e817700f40198afb01f228e2054c09f014e00cc01e80a902e60cdc50c86bf147502a648a8409128d029e01e81231075027e01e86d68043001c0104097813e0d02048c303074902260288a86810300f44d6407f81d603a4329406987aa01444ef405b807a097a02cc19109ad00f6069803d0c8600f402b805900b60934040807f0122025c053806910d22b844cb8ae30112250a053c0c10066029c1ea8951035a2bba053c013102221dc0bc83070175025e4f3895f120e20b40f989ec80ff01a402d807e81232a14494884d12f62a244e48089860e133a040c05b156e0f54510407f93fe28845238a37136a24744b988430066190202dc03d00ae0f6402d4069875e18c4044816280b7021c3998081007a168402c8651062e0f444b680db1469)) (q (ReplayFast.packedGroup 6 0xb9440e883d02720f9c28a80030e7202342ba401f9352285402083f3012e289c04582cd042e0dc405082fd13e600cc0b18911003e0df40ae812301362c4204bca15122220dc05e8a288083137c5ac81b702da02bc0d881e507e611cc202809703a20f3405b818508ba0884116820103fe17a406280ff06aa010420e8293026202ac0d2807b015a02840c88025021a0f9406880f70be904c626f8b59036e06141108b348083137c5ac81b703ca105c020817101562cd2086c28307ca28642a0854708b62c542ff8675121d03161f984df16b206dc0f281c90406122204bc1e504aa0dc40918488809b0c0c174804d004a05ec1aa835b049628c429d84c302ee281426f81e5010305b411f404d809a0204502404d886a1d3c3a983031352092c036853514622c7c26f81e5015e05b44f98b5d021a047c0268a2a810310d44d4842700da047c51881cb13e602040984035806a23bc4028007053602a4216807b0066015c485403591f20a6c01a890d003a025c0298147121500d601e8915045624740cb829f004a02fc0cd80330062242c03d81c703c203140be803483370a6c17985770369065e01e891506b6247c0a780af1215014e1a0805306fd06260fe8188832707f42358a04831300542bc416b8dfa28c20b1c91102e628120afc3d307ae291a0a2c17909ea28e209dc05b1409030601e871c803f146c00f8836810300cc0b980c102be146c41b8081142903060e680c0808f001c41b403f82e628ac1228571146213f4587813b0142057c0b981c3007e27cc0e68a3107fe0dcc14781c909120a4c515848d024a13b201fc07d008e11d4201821b007e289c1ce85590a76086450a413b922204c60198a2b1352053c0b98571145e06240fb84ff038604c45818144821f016c019852d0a7220142ab88348167049401980b306b6073411885b48167049401980b3038606ac08781730a1e1424402862d09ee156c50d40b3806602cc1aa823109fe15c4402855b122d02ce00e824d006602cc06b84ff108a158c296807b0d2a045a059c01d0ae2035c48f40258cce287c420819301421734516803d147a02cc4fe8033148a09b409d8025123504ee002800700f61a544b8412f86e2058a059c1970002283c0c980a1136602cc097813b14a102ce527801d016504be0c980a1025e01ec1ad816b145a0ed4420416b83260284097816b00f504be02b812e832f057451e4073880601ca0c9c087025d057601e812f8b9a28b2050c0a1142e26ac51a815d146a0f4c1e88a25146e08ac097896882bb281c41c80bd122504be2f18a25007a28cc41c89130a0e28d2050c12f146501e618383d302ea165429d85370986134c243873f00f2057c0ae843f0142065a012c303004904260848680828f015c03d404b870a064c025412f946a00f41e98a248207040c519411588c6119c1a3819b0669040e14d8a3a80cf055c03340e98412051c28f407b914607144538115114a06a4454887b060603a41d2807a81d306a4454887b060622cc074812f0c660b6459b86ac80f7160c27f81a9115221ec18180cb08e607a414d88ad06fa12f436a8179168a130c33a810300f507a60d488a90606090c35680af0802049c450412f835222a41ad829f115a032c0d488a9086a012443d835b0a860a4c09786ed07ee1ab20d6c1a9007a0ee203fc07f00b506a601e83a682c70fe40b183ca834b014406541918c7a0d420c6ca1500ae228a0bdca270a8628b209ec00b027902b601786ad13e900fe1b7865d007e02b20adc1750295048e06183b705f1030e17c82fb075a030a089c113024604ae02881a4824701440aa411380a2032c239812b0226194418b89c502ae09e409189bb0536143447d411380a2055c13c881f0012048c065803d06fa148c32889c704c60c5c4dd825b0daa044c22c827d0679006e004882f0372015c0ad83d502ae006c543416582ae016a0adc009010e21ac0f788550d2a00720aac0570195052e10d85fb07c5011e15f836b008d04f600288a4826b275c0288ad0825726f40288a7682530f4c0438966822f25944b389571026045c4b7808712d20a6c0948961024a103c4b6412992ae259408b896f010e25a414d881300ae22240df896d0062107a08bc03d12d6204c1be8971060205d427a896c8223259c4b286ed006600c44b080571111042e51380ed87a628e2024c04911450036008800d12cd03a6212891f1166021430e40e5807a008451940c1945a18f451840b5856a2852059c3d71459029e00283a2810b1b14459407582520f8c10d812b00e9019e0e0805b805a0f5402d8087152e00b403383d500b60214053800900a200cc2a6835b1545029e01e8a98810b0e1c02dc01b00ce00b405a80b300b603cc004808707aa0214254802f026a042a042c00900a2029c01988ed00aa1bb404288e6816b00b4033801b00b6021c1ea803d15b2029c46f40b380b6021c1ea8aad1196029e09a803301e6002419b86e5160205b428281c302ca03b202dc0a7010e0f541ec805100b6056c57080b5001e064202dc0a700b60f54028822b010e219c43a81bf00661bb402a817a80b70f5442b401b805a021c059802d00ce016c1ea801b0c52002402880c0819b04f430040c192a6045c4a0401b87aa0f642918263001200f40608adb0036252a060c52304c6030202dc0670166) (ReplayFast.packedGroup 6 0x61c08a4083800202b40028023014200dc032821b07c602140e1811f0b4602bc04188ee815f0c743ad855909a6013c2e8403782860f8c01b855e80170014008807b0016000440e8805106605cc0a540ad800a017407640a3800202d2002c0ad000a055201cc833081e282a002c0a301aa02140e581e7000a0d5401c400580460284056800500ae01ec01883fd015d035601180a1015a001402b807b00620ff41ad80af876a08c441981271009028e06d80230142041c05680a3015e021406a829b000a0d6c41f83b5028d035601180a1000a0d6c056806d0a86009433680d1806a2462002c0ad0046028403481070046028c02e80a103c2034410d807b006210b4002883a81a3017401180db0205013614d804c815b017451380230142007e50a8911009a0a6c00f8a2a813701641ad808480bb00f402e809b1456285401180a1015a01ec018838106c9026e02e803d01a2008c05083f70b1e026a068c03d01a2041406240d1807a017450a8023014202b403d8031001a0d9406d8a2a815b0174174808d007a01ac50281630295017600083d3004602842d58a0b166e0174015829b096207e403d8469029501761e98001141612c41fe80230142056c06a807a8047008c03980870215008e02e81e10046017602e8087140a168c02ec05d015a055c201808701ba034448840dd87a60e8448b40d186060f1c043839d1409031632a827e810b288c0b580dd018a034404240dd807a290406e80d100f6021c05080310c22010452640d1807a034452040dd807a2904181891e810b0374042410987aa04a2080c1bb038103fe01e81d281f31b2c02d40e987b6057a072c24d03110026004813c801b003c00640dd834a06e2021c043019503560088150818b288c06a807b108a00f4520891f06060374062802f027e292206ec0d500f6284c01e8a4102e603740848a0081bb021c1fe80a10dca049a06ac03d1482288c068c629123d03160aa8a008187021c051c0a113e200f450c824d106a05540518a03015e081c1da818c817f0f6c07640b987b6028205bc11712c5017602e80ca816b269c50e8a03016a014c50a40b5934e280c05a821b07c6070c08f806302e6243a05ac9a7143a01ec01882ab0b5e0f5c51080b513e204941dd8b290d160bac51140b580f60f5c51085af055600c41dd8b290342288a059c0870141029e01e80b480fb288403e80a107ae029a056c5ab014f021c50a40538166014c05180a900f6015c314890a8147007413c803d049a27c40c683b50342081a029c01d106220d402b829b00f600c402981bf085901a601e80211411001e051803300d2001c5058041148501a601e822b0d2a0d045068a0900f60aa400283bb00b2284a003c24d0066029c003896f06fa009402c8068800f00cc003833d000614ec26880ad140602c60208a1c815b062c1368663004a0df448c40a7807a25ac51d8315167e191c0bc8914814700f401980a30456029c51c856d12d5029e051822b024a11541268033014e1d8c3af896d021e001c27f850f0d162bdc06e82b903d606bc21980e8814f08ac09284050066156c306856d09fe01ec58b819d0ca205a44ba40a3824a00cc50580a30c1a1a5403d40a392c620cc2b68a0a80fb28840a78a22803f007c1be8a2c803f28544888303003e28c45a1854f135204e4514407585360aca035c07500d610ec515406b922201d40458a31142a01cc05c89f300d6009203ac0a1014e28b403e8967017e02b403a89f280fb20dc488809d00fa028c50a88371452040413980f904da172a056c0a7145a2854055c11d06fa28aa053c837122205e450a830709ea28a204dc025140a26a404d803102b6229204dca0502ea0ff417a8837029604f204bc02f04722292046c9ad007a26a2034c11112e9010604380a100d200cc1be8025008200f41a8809b012e14c4046807b0a46098c1248207134e243c07b831e8137286448a883b028a26b204bc54f010e028404b8b43123d025e2a78087014207740018a230c520212046c03d011a286441d83951471023604380a1011a21145118395149102361ad82f106b6009412685530ab22c7c2df86d102220aa41a0825d04c609240c1406981b6010401e8a0113ee20c4485835b06fa00940ee83050a9e14c4034807b0d5a029a034c0db007a27dc4858025060a148c131824913e100b601689b880b30234126803d012e0a4402c805100d2026c05589db139e20a4089800900660df40a989e481570f5402c409b80b20144020805b0ad626e202cc08d0082025c126805914160f4406a8a10812f023401e824d0082069402c807b1412280c505837d010e009441980a1060200c409f408d811a04ac00fc041003e2812046c12b0082168c095808d051e0dcc0af84190b750236050808d06fa025a04cc57b1471025e2b58059013601642b58099015600941f980ad059a19e404b84f30162070c1c683bd049a004403d8b4f031102b648a85b908f20f5c0e180d7147d02ae04d85dd0ba1026e0198502813315ac02c835506e2064407682f10a9e094429883a3049200cc1338830812f02dc1db80c3091102362d58059803e120c050808d003a0162046c01f0082120c050803d032215ac1f9858f01ca04040128181016e02c430781a301ee025c0468099022d025e0198313134627e424c8830811b))) (q (q (ReplayFast.packedGroup 6 0x92011c015002e028401e802300b20342011c023002a005c050800500b200dc4fd8053134500de00a803d0046005c02c80a1006e15bc41f89b1017a290a01ec023002a005c05089a700a600ee02c8a1c806f000c0118015002e02840c8802d143a014c4d3402d86060342011c157002a005c03480a0802f021c00ac003000a003c4888a2713e62854181801500b228ac02680a107fe0f1c28085711351005600780851352000c007800513e607344888a27142a0c0c0b98063024a2c640528a2b06aa0bfc0504013868a013a007c3db049a003c00a83d307b6245c00985aa802b000c05f401387b61774019802f0142085403d401180062864533805b004203fa007c0050afd003616d890a801703c44854003800600f41d4800b007a003c0e0800c8017003406982e1000600340d2800b001e00f400b801115aa29cc46b868300b500461ed800d800601ec0068011002a034c005800f007a0f4c01589f91486004c01780551415003600a803d0056000c03d803d001e27cc017800b1456034c009813b00960032009c0d3024a004c2d3851d065e0e7c042400d801a015200ac03d0419000e0168003002a008c11c802d0142000c0058033006e292c4218133144100de1eb8023847200b405080230006002c007803d05d227cc5158a05145e02340a78125010a058c04a402d8472000c007803d07b60f644ec8a7500a20172011c003001e00f401182390006028401b8015033200b408e80a6805b002c01e803f1455008e0b282ae802b003c06040038472002c007803d008a004c00a812f0006019c02d800f007a01cc0168a5f12420a3452a4003802600f40508025010a000c0c980228007002c007803700ca000c48589a313f620c40b089f08007028401180030142002c48c85d3023a243a001c0330016000c298803b143a01544d3403b80160dd42ca883e8047004c005800f13de28341ba8a0280170df4005802302ca00ec07580a08077002c0118165008e04140328025006600ec01e833d0b5614ec106859500f1008e01180af007700ec011c023001500ee01e891105d20234023803d001e27cc005806b008606b4082802f001a000c1be8a2902720092005c00b001e00f4049800b007a00ec18c8aa6807700f4015803d0016180c005807300260efc17e803d007628a401e883702c613d201dc03d00b206f40058073002600f403f80f907aa235401d8abc801712c41ed8059010a02bc1e98a0b039a004c1f8858f004a2c4428d83cb001601c4024407987a620f2032c03d001a039401b400b807a00ac197800b0259011e01e802b826e031200ac0c70055004e00a8047010601940098015008e01e41ea803d06de0bfc31a818f007a0b14274812510c501e611c80ca808f0f6c00ac0470026022c0428015001e025c03d80cb00f2009406380e880f305341eb89f100f2242a04bc2390025011e009808b010a003c418881d100a169c075883e802b019401e8047007a003c4f98013011602140e6809705d202341608910802700f400a80131352004c00a803d106e01940518013014200cc29684ff002a055c01e8163057628a2009c0a3002a019401e818f002602ac05b839310ba112c49b40b780a22b0c0b7893e815700f400a841481470054007803d012727cc041c00f007a13ba00ac08307b6024c032802b004a028401983d3002a26bc3b1875f02ea2bdc57d8561077a07b409080fa812700ac03280b909620f6c012801507ae05d40498377062a2bdc05181cd024a021402c812f1495028e00789f88127003c019890b04d227e2032c0650bf20f6c032c065007a263c084899080cb01942fc83db00cb003c01e82e912ee045c0ca805100fe264a021c00f007a298c0b28a14807f0f5c525402b814601940158165007e010c2fc801502ca0dd41e980928087059401e82e90156023201fc02b00ca05940518033001e00f40218a1512ca005402a837d143900ae0518065005600fc01e82e9082a023201fc02b007a03240288059016e281401f891081930324015803d01aa01fc107837507aa2b542ef8b3e81ab00f405b8a0512220df401f40c9805600cc007803d13062a3406481b30b0e2852064c03d00a22852015c0e5096200ac05a837d00662c8427f80c900a228742b8890e819300cc1ed80850292287205ac05b140500ae01984c1161e10d41ba83d300560df454e899d1486063c028858b03bd02b602d89a480cb0194007803d0106019c4f9406580ca003c01e80ad010627cc4bb892302e60b1442440af801e140a056c00f13de003c01e844e814700f406480a08107003c1ed8502801b00340e7807a80e7003c01e806f8276295a032c00f007a01ba02ecac100fe2b5a021c9a702ca26ea01bc03d05d201ac0464023801e00f4033400f800a003c1ea83db007a000454a400f801e00141ea83db007a275c1d483e30436047c0e1806302e607ca007c00507aa0f6c01e8043001e008c0188037166e2a9c1c7836503e900de0008005007a069a011c07303b20012005c3490705001600580ad000a008c050803700f600c4155805d0e420eec042816700b2028a02ec0ad000a008c050803700f60aac018800b07762ca40d08084806f00040568005049a017401180a1010626941fe80650436050c042803703860d6c4ab831d01fa11fc32589b5094a) (ReplayFast.packedGroup 5 0x7c51340098006007441b80a1144e006c4f98a15004228ac1fa89110876002408d4021803a285400d89f3002604ec050801b13e626a409280211221002603d8009088d007600d8013003a01ba011c01300b500860018a270606006c4f9802b07f60f1c22485010586038403d816d0b7e0e144b3401d80ce006e1fe8013000a04640d34017800a27e2009c00f00220f54009893b0022003c00983d5026a005c0b980130022007400d814b0381006e0108023002e006c00780130022073419880f3006e217200ec0210046005c0b9801d0036003c0098011004e00dc0f18a6c806f0fec08d81d48043005c00885010041009e00b802307fa0e7429d85590036004c00883d5001e2af410c81d48047000c008801305a9006e0018011002e01440078013003624e45648173003a01fc0188a6f0296234a010c4d3004e170200ec0170736004200dc011001e004c1ea813500220d6c03f80110026003c00b83d5038207cc553815902e605fc0a580310751005e0078013082a0042009c01107aa004c00b89030196006c3148020802f0044009801b004203bc008805107aa254c00180110026006c0108157004600741ea807f01e2015c1fe81bf002e00dc06c827707d603cc0c786e5013d00de1be894d110200c403a40238022004c00d80210c26008a00bc38f0062005a011c0110026006c028802107aa0b1c01882d912a5007600d801d00a200841bf826300461a5401b82050c0a092419e853700622c545a18886806f00dc0ba8023003600741a082a900a200841ea8695040a00f41be894d110202a4406403d92aa0f7c1f540378046006c00e83d507320e3c01886951101008e00d801d06fe098c01f8020803700dc00d808707b200f44a1886902e6008a01ec03d010e0f541bf8263128200dc00d803f82e60c0c04880cf0a36009a01ec037010e0f5401e899502e60f541628866807b0f544a040378036021c1ec8825019623fc4ee86510d2a1a0418b895b098e063c047402781c60c8a011c6890439006e04380030cbd004e008801303ad005e43c82c50fdd004e008801307aa005c03f8a69126603dc02b815902e62bec01888ca802f0074028885b126a006c079817315f60b14018898d0d2a233a00ac0cb00ae270a009c3d5139d00460018005002a008c04280170022030c4878087040e073405080330026269a00bc0030046021400a8005006e00f44fb83031062005c05082d916860c4c2a784ff09ba14c412489a302e6009c06f403d802a02cc0118085006e00540ab8033096601a201bc015006e03440594037802a02cc001891500460214002890b002a00cc376802586fa)) (q (ReplayFast.packedGroup 4 0x1c1ed8009002201b42598b43052600c418985510a9e13fc23684dd0606005c30987f4802f001c079809d0afa00a403b811f00be076a008c00707aa0222003c005002e009c00880210142005c00d80070cc9005e00d8087003a00b40128017003a0284019801f010a243c376802a803b028400b8033003e0214015801d096602c200bc02b003a00144fd89f1002e242c017806104da20c2017c09b014100ae001800f001200740208a3a803f000c00e801f00b228ea00fc01f00560164016c01d123100ae181801d00b2137c0b6883f09ea290a00fc03b003b000c00f802b143200b40078009010e028400e8355040e0d6c0f280d700f90076001802b003e28640168125001e002404380a1006608c400e402d8056007c00880b4800f001c419402b800a27c400fc003080a001400f89f70042028414d800f0012004c485802d13de0ccc2ab8451010a14ec1aa84df03ca130c0404027802227ba00fc027003e04940078009005e0c0c2b7802b014100be01a80b2805700ac03d802f074a0072015c70501761aea013c0110036049404380a1053600e200fc003003e0044504401f803e0284010c0870035007e001812500660a6c00e8539003e0264004401f96060f0c154829b0a72164c123401d89fe143c29f401b801e002600e80030012) (q (ReplayFast.packedGroup 3 0xfe40a04005804600060098001001a002c208800480030004005400d8016003c0048155000a004c1ea8001001a003c0088001001e067c0044011800a004c1ea8009125e00140288aa300ae12cc01888c4801b000c002800107aa004c54c400b8016268c007800900160f5400a400b8022005c006801300162482006c00d002f001c16d80110606001c028800f0012004c00b8a6101ce0b643148210802f002c008c0030cf6001a005c00702020044003800b07b60024115800706060f6c0048051002e00c41ec84b31515005e003861308150046003805100160c0c1ed8009002225f425980310c26222a008c00b0606) (ReplayFast.packedGroup 2 0x130006016c0004003800e00040018005134e0084050800b00b226dc4d6803311f203d42ee82d90011002e0008003000a008405089a713620a6c0098033015a26b4065800f0012148c1648263048e14d458f8019161202141aa80cd03ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18297 : (runProg 6 (evenMask 217) (s18297,get4 s18297 0) p18297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h57 h66 h67 h70 h73 h77 h82 h83 h116 h119 h121
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u70 (R u66 (R u65 Z62 65) 66) 70)
  have u74 := (R u70 (R u66 (R u65 Z66 65) 66) 70)
  have u98 := (R u70 (R u66 (R u65 Z68 65) 66) 70)
  have u6 := (R u70 Z247 70)
  have u13 := (R u77 Z618 77)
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
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s18297 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6747 u68 68),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u96 Z1557 96),(R Z7577 u83 83),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u113 Z2725 113),Z5164⟩,⟨⟨Z518,(R (R Z7047 u74 74) u116 116),Z518,Z518⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7673 u116 116),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z3141,Z5811⟩,⟨⟨(R (R (R (R Z1038 u68 68) u82 82) u83 83) u116 116),(R (R Z7208 u74 74) u82 82),(R (R (R (R Z1038 u68 68) u82 82) u83 83) u116 116),(R (R (R (R Z1038 u68 68) u82 82) u83 83) u116 116)⟩,Z2144,Z3496,(R Z6238 u82 82)⟩,⟨⟨(R (R Z1357 u74 74) u82 82),(R Z7347 u116 116),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,(R u48 Z2364 48),Z3847,Z6466⟩⟩,⟨⟨⟨Z158,(R (R Z6795 u68 68) u82 82),Z158,Z158⟩,⟨(R u96 Z1643 96),(R (R Z7595 u83 83) u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2786,Z5379⟩,⟨⟨Z580,(R Z7096 u83 83),Z580,Z580⟩,⟨(R u70 Z1954 70),(R Z7721 u116 116),(R u70 Z1954 70),(R u70 Z1954 70)⟩,Z3208,(R (R Z5962 u68 68) u74 74)⟩,⟨⟨Z1096,(R Z7227 u74 74),Z1096,Z1096⟩,Z2217,Z3589,(R Z6354 u82 82)⟩,⟨⟨Z1402,(R Z7386 u116 116),Z1402,Z1402⟩,(R u112 Z2437 112),Z3881,Z6524⟩⟩,⟨⟨⟨(R u70 (R Z297 u69 69) 70),(R (R Z6815 u68 68) u83 83),(R u70 (R Z297 u69 69) 70),(R u70 (R Z297 u69 69) 70)⟩,⟨Z1723,(R Z7617 u83 83),Z1723,Z1723⟩,(R (R Z2971 u50 50) u57 57),Z5504⟩,⟨⟨Z724,Z7119,Z724,Z724⟩,⟨Z2018,Z7774,Z2018,Z2018⟩,Z3323,(R Z6102 u74 74)⟩,⟨⟨(R u119 Z1189 119),(R (R Z7266 u74 74) u116 116),(R u119 Z1189 119),(R u119 Z1189 119)⟩,(R u48 Z2261 48),Z3661,(R Z6402 u83 83)⟩,⟨⟨Z1463,(R Z7505 u82 82),Z1463,Z1463⟩,(R u112 Z2483 112),Z4911,Z6584⟩⟩,⟨⟨⟨Z360,(R (R Z6850 u68 68) u116 116),Z360,Z360⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z7642,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R (R Z3046 u115 115) u121 121),Z5748⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7153,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2070 112),(R Z7806 u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3418,(R (R Z6182 u74 74) u83 83)⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7320 u83 83),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z2327,Z3759,(R (R Z6426 u83 83) u116 116)⟩,⟨⟨(R u77 Z1509 77),(R Z7549 u82 82),(R u77 Z1509 77),(R u77 Z1509 77)⟩,(R u51 Z2634 51),Z5015,(R Z6662 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R (R Z6754 u68 68) u74 74) u98 98),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1574 32),(R Z7581 u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2749,Z5249⟩,⟨⟨Z530,(R Z7055 u83 83),Z530,Z530⟩,⟨Z1905,Z7685,Z1905,Z1905⟩,(R Z3156 u121 121),Z5815⟩,⟨⟨Z1050,(R (R Z7214 u74 74) u82 82),Z1050,Z1050⟩,Z2159,Z3517,Z6252⟩,⟨⟨Z1363,(R (R Z7356 u98 98) u116 116),Z1363,Z1363⟩,(R u112 Z2385 112),Z3859,Z6492⟩⟩,⟨⟨⟨(R Z162 u2 2),(R (R (R Z6800 u68 68) u82 82) u116 116),(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u96 Z1647 96),(R (R Z7599 u83 83) u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u119 (R Z2838 u115 115) 119),Z5389⟩,⟨⟨(R u77 Z660 77),(R Z7100 u83 83),(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1977,(R Z7740 u98 98),Z1977,Z1977⟩,Z3260,(R Z5982 u68 68)⟩,⟨⟨(R u70 Z1124 70),(R Z7236 u74 74),(R u70 Z1124 70),(R u70 Z1124 70)⟩,Z2226,Z3616,(R (R Z6364 u82 82) u98 98)⟩,⟨⟨(R Z1411 u83 83),(R (R Z7492 u82 82) u83 83),(R Z1411 u83 83),(R Z1411 u83 83)⟩,(R u48 Z2465 48),Z4761,(R Z6542 u98 98)⟩⟩,⟨⟨⟨Z304,(R Z6820 u68 68),Z304,Z304⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7622 u83 83) u116 116),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2990,Z5594⟩,⟨⟨Z777,Z7127,Z777,Z777⟩,⟨(R u119 Z2022 119),Z7781,(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3328,Z6122⟩,⟨⟨(R u32 Z1215 32),(R Z7275 u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2275 112),Z3668,(R (R Z6409 u83 83) u98 98)⟩,⟨⟨Z1477,(R Z7510 u82 82),Z1477,Z1477⟩,(R u113 Z2507 113),Z4939,(R Z6605 u116 116)⟩⟩,⟨⟨⟨(R u70 Z383 70),(R Z6861 u68 68),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1828,(R (R Z7646 u98 98) u116 116),Z1828,Z1828⟩,Z3077,Z5759⟩,⟨⟨(R u51 Z955 51),(R Z7160 u116 116),(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z2083,(R Z7821 u116 116),Z2083,Z2083⟩,Z3430,(R Z6190 u74 74)⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R Z7324 u83 83),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,Z2333,Z3764,(R Z6432 u83 83)⟩,⟨⟨Z1514,(R (R Z7556 u82 82) u116 116),Z1514,Z1514⟩,Z2645,Z5028,(R Z6672 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z6762 u68 68) u74 74),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1603 96),(R Z7586 u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R Z2759 u50 50) u53 53),Z5353⟩,⟨⟨(R Z538 u9 9),Z7061,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7691 u98 98) u116 116),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z3181,Z5866⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R (R Z7218 u74 74) u83 83),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,(R (R Z2186 u74 74) u98 98),Z3525,(R Z6270 u116 116)⟩,⟨⟨Z1375,(R Z7364 u116 116),Z1375,Z1375⟩,(R u48 Z2402 48),Z3866,Z6502⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z6806 u68 68) u83 83),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1651 96),(R Z7604 u83 83),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u119 Z2876 119),Z5412⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),(R Z7105 u83 83),(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨Z2007,(R (R Z7748 u98 98) u116 116),Z2007,Z2007⟩,(R u48 (R u32 Z3284 32) 48),(R Z5994 u68 68)⟩,⟨⟨Z1148,(R (R Z7249 u74 74) u98 98),Z1148,Z1148⟩,Z2232,Z3632,(R (R Z6378 u82 82) u116 116)⟩,⟨⟨(R u32 Z1426 32),(R (R Z7496 u82 82) u83 83),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2475 112),Z4804,(R Z6552 u98 98)⟩⟩,⟨⟨⟨Z315,(R (R Z6833 u68 68) u116 116),Z315,Z315⟩,⟨(R u51 Z1775 51),(R Z7631 u83 83),(R u51 Z1775 51),(R u51 Z1775 51)⟩,(R Z2995 u121 121),Z5668⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7137,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u48 Z2041 48),(R Z7786 u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3351,Z6134⟩,⟨⟨(R u96 Z1229 96),(R (R Z7281 u74 74) u116 116),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2285 112),Z3699,(R Z6414 u83 83)⟩,⟨⟨Z1497,(R (R Z7528 u82 82) u98 98),Z1497,Z1497⟩,(R u51 (R u49 Z2577 49) 51),Z4969,Z6618⟩⟩,⟨⟨⟨Z475,(R (R Z6871 u68 68) u116 116),Z475,Z475⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z7654 u116 116),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,(R Z3104 u116 116),Z5784⟩,⟨⟨Z991,(R (R Z7178 u74 74) u98 98),Z991,Z991⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7842 u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3455,(R Z6204 u74 74)⟩,⟨⟨Z1312,(R Z7329 u83 83),Z1312,Z1312⟩,(R u77 Z2340 77),Z3813,(R Z6446 u83 83)⟩,⟨⟨(R u32 Z1530 32),(R (R Z7568 u83 83) u98 98),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u119 (R u113 Z2708 113) 119),Z5075,(R Z6732 u68 68)⟩⟩⟩,⟨⟨⟨⟨Z146,(R (R Z6773 u68 68) u116 116),Z146,Z146⟩,⟨(R u96 Z1608 96),(R (R Z7590 u83 83) u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2777,Z5371⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z7086 u82 82),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1929,(R Z7712 u116 116),Z1929,Z1929⟩,Z3192,Z5872⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R (R Z7222 u74 74) u83 83),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,Z2192,Z3559,Z6288⟩,⟨⟨Z1389,(R Z7377 u116 116),Z1389,Z1389⟩,(R u112 Z2429 112),Z3874,(R Z6509 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u66 Z290 66) 70),(R (R Z6810 u68 68) u83 83),(R u70 (R u66 Z290 66) 70),(R u70 (R u66 Z290 66) 70)⟩,⟨(R u96 Z1655 96),(R (R Z7612 u83 83) u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2962,Z5424⟩,⟨⟨(R (R Z693 u6 6) u13 13),Z7111,(R (R Z693 u6 6) u13 13),(R (R Z693 u6 6) u13 13)⟩,⟨Z2014,(R (R Z7758 u98 98) u116 116),Z2014,Z2014⟩,(R u112 (R u96 Z3310 96) 112),(R (R Z6008 u68 68) u116 116)⟩,⟨⟨Z1177,(R Z7258 u74 74),Z1177,Z1177⟩,(R u48 Z2247 48),Z3639,(R Z6392 u82 82)⟩,⟨⟨(R u96 Z1445 96),(R Z7501 u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2479 112),Z4862,Z6570⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z6846 u68 68) u98 98),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1796,Z7635,Z1796,Z1796⟩,(R u51 Z3007 51),Z5723⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7142,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u112 Z2058 112),(R Z7797 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3394,Z6158⟩,⟨⟨Z1255,(R Z7311 u82 82),Z1255,Z1255⟩,Z2306,Z3706,(R Z6420 u83 83)⟩,⟨⟨(R u77 Z1502 77),(R Z7537 u82 82),(R u77 Z1502 77),(R u77 Z1502 77)⟩,(R u51 (R u49 Z2590 49) 51),Z4993,(R Z6632 u116 116)⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),(R Z7037 u74 74),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1871,Z7660,Z1871,Z1871⟩,Z3115,Z5788⟩,⟨⟨Z1005,(R (R (R Z7202 u74 74) u82 82) u83 83),Z1005,Z1005⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3489,(R (R Z6212 u74 74) u116 116)⟩,⟨⟨Z1327,(R Z7337 u116 116),Z1327,Z1327⟩,(R u48 Z2350 48),Z3823,Z6458⟩,⟨⟨(R u32 Z1534 32),(R (R Z7572 u83 83) u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u119 (R u113 Z2718 113) 119),Z5117,(R (R Z6738 u68 68) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R Z6750 u68 68) u74 74) u82 82),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1558 96),(R (R Z7578 u83 83) u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u113 Z2726 113),Z5198⟩,⟨⟨Z519,(R Z7050 u74 74),Z519,Z519⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7675 u116 116),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R Z3152 u121 121),Z5812⟩,⟨⟨(R (R (R (R Z1039 u68 68) u82 82) u83 83) u116 116),(R (R (R Z7209 u74 74) u82 82) u116 116),(R (R (R (R Z1039 u68 68) u82 82) u83 83) u116 116),(R (R (R (R Z1039 u68 68) u82 82) u83 83) u116 116)⟩,Z2145,Z3500,(R Z6242 u83 83)⟩,⟨⟨(R (R Z1358 u74 74) u82 82),(R Z7353 u98 98),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,(R u112 Z2375 112),Z3848,(R Z6470 u116 116)⟩⟩,⟨⟨⟨Z159,(R (R (R Z6796 u68 68) u82 82) u98 98),Z159,Z159⟩,⟨(R u96 Z1644 96),(R (R Z7596 u83 83) u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u119 (R Z2834 u115 115) 119),Z5380⟩,⟨⟨(R (R Z613 u68 68) u74 74),(R (R Z7097 u83 83) u98 98),(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u70 Z1959 70),(R Z7722 u116 116),(R u70 Z1959 70),(R u70 Z1959 70)⟩,Z3210,(R Z5966 u68 68)⟩,⟨⟨Z1100,(R Z7229 u74 74),Z1100,Z1100⟩,Z2218,Z3613,(R Z6356 u82 82)⟩,⟨⟨(R Z1407 u83 83),(R (R Z7489 u82 82) u83 83),(R Z1407 u83 83),(R Z1407 u83 83)⟩,(R u48 Z2457 48),Z4741,Z6528⟩⟩,⟨⟨⟨Z300,(R (R Z6816 u68 68) u83 83),Z300,Z300⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7618 u83 83) u116 116),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2983,Z5506⟩,⟨⟨(R Z748 u13 13),Z7121,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u119 Z2019 119),Z7775,(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3325,Z6106⟩,⟨⟨(R u119 Z1190 119),(R Z7270 u74 74),(R u119 Z1190 119),(R u119 Z1190 119)⟩,(R u112 Z2269 112),Z3663,(R Z6404 u83 83)⟩,⟨⟨Z1466,(R (R Z7506 u82 82) u116 116),Z1466,Z1466⟩,(R u112 Z2484 112),Z4927,Z6594⟩⟩,⟨⟨⟨(R Z374 u6 6),(R Z6851 u68 68),(R Z374 u6 6),(R Z374 u6 6)⟩,⟨Z1818,(R Z7643 u98 98),Z1818,Z1818⟩,(R (R Z3047 u115 115) u121 121),Z5750⟩,⟨⟨(R u51 Z945 51),Z7155,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u112 Z2073 112),Z7815,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3420,(R (R Z6184 u74 74) u83 83)⟩,⟨⟨Z1281,(R Z7321 u83 83),Z1281,Z1281⟩,(R u77 Z2328 77),Z3760,(R (R Z6427 u83 83) u116 116)⟩,⟨⟨Z1510,(R (R Z7552 u82 82) u116 116),Z1510,Z1510⟩,(R u51 Z2636 51),Z5019,(R Z6664 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R Z6757 u68 68) u74 74),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1578 32),(R (R Z7582 u83 83) u116 116),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2754,Z5250⟩,⟨⟨Z531,Z7056,Z531,Z531⟩,⟨(R (R Z1919 u69 69) u97 97),Z7687,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R Z3157 u121 121),Z5816⟩,⟨⟨(R Z1063 u17 17),(R (R Z7215 u74 74) u83 83),(R Z1063 u17 17),(R Z1063 u17 17)⟩,Z2165,Z3521,(R Z6254 u98 98)⟩,⟨⟨Z1371,(R Z7359 u98 98),Z1371,Z1371⟩,(R u112 Z2386 112),Z3860,(R Z6494 u98 98)⟩⟩,⟨⟨⟨(R Z163 u2 2),(R (R Z6803 u68 68) u82 82),(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R u96 Z1648 96),(R Z7600 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u119 (R Z2839 u115 115) 119),Z5409⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),(R (R Z7101 u83 83) u116 116),(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨Z1990,(R Z7741 u98 98),Z1990,Z1990⟩,Z3264,(R Z5984 u68 68)⟩,⟨⟨(R u70 Z1129 70),(R Z7240 u74 74),(R u70 Z1129 70),(R u70 Z1129 70)⟩,Z2229,Z3617,(R Z6366 u82 82)⟩,⟨⟨(R Z1412 u83 83),(R (R Z7493 u82 82) u83 83),(R Z1412 u83 83),(R Z1412 u83 83)⟩,(R u48 Z2471 48),Z4772,(R Z6544 u98 98)⟩⟩,⟨⟨⟨Z305,(R (R Z6823 u68 68) u116 116),Z305,Z305⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7625 u83 83),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2991,Z5596⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7131 u98 98) u116 116),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u119 Z2023 119),(R Z7782 u116 116),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3333,Z6126⟩,⟨⟨(R u32 Z1216 32),(R Z7276 u74 74),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2279 112),Z3670,(R (R Z6410 u83 83) u98 98)⟩,⟨⟨Z1481,(R (R Z7523 u82 82) u98 98),Z1481,Z1481⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),Z4942,(R Z6606 u116 116)⟩⟩,⟨⟨⟨(R Z404 u68 68),(R Z6862 u68 68),(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1831,(R Z7650 u98 98),Z1831,Z1831⟩,Z3078,Z5760⟩,⟨⟨(R u51 Z956 51),(R Z7161 u116 116),(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z2084,(R Z7835 u116 116),Z2084,Z2084⟩,Z3451,(R (R Z6194 u74 74) u98 98)⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R Z7325 u83 83),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,(R u77 Z2336 77),Z3784,(R Z6440 u83 83)⟩,⟨⟨(R u32 Z1520 32),(R Z7560 u82 82),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2646,Z5053,Z6684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z6766 u68 68) u83 83),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1604 96),(R Z7587 u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2769,Z5359⟩,⟨⟨Z557,(R Z7062 u116 116),Z557,Z557⟩,⟨Z1924,Z7698,Z1924,Z1924⟩,Z3182,Z5867⟩,⟨⟨Z1070,(R (R Z7219 u74 74) u83 83),Z1070,Z1070⟩,(R (R Z2187 u74 74) u98 98),Z3531,(R Z6272 u116 116)⟩,⟨⟨Z1376,Z7369,Z1376,Z1376⟩,(R u48 Z2403 48),Z3868,Z6504⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z6807 u68 68) u83 83),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 Z1652 96),(R Z7605 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z2892 u116 116),Z5414⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R Z7106 u83 83),(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u119 Z2009 119),(R (R Z7754 u98 98) u116 116),(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R u112 (R u96 Z3300 96) 112),(R Z5998 u68 68)⟩,⟨⟨Z1151,(R (R (R Z7251 u74 74) u98 98) u116 116),Z1151,Z1151⟩,Z2235,Z3633,(R (R Z6380 u82 82) u116 116)⟩,⟨⟨(R u32 Z1430 32),(R (R Z7498 u82 82) u83 83),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2476 112),Z4831,(R Z6558 u98 98)⟩⟩,⟨⟨⟨Z319,(R Z6836 u68 68),Z319,Z319⟩,⟨(R u51 Z1782 51),(R Z7632 u83 83),(R u51 Z1782 51),(R u51 Z1782 51)⟩,(R Z2997 u121 121),Z5669⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7138,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u48 Z2045 48),Z7788,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3352,Z6138⟩,⟨⟨(R u96 Z1236 96),(R (R Z7282 u74 74) u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2287 112),Z3701,(R Z6415 u83 83)⟩,⟨⟨(R u77 Z1498 77),(R (R Z7529 u82 82) u98 98),(R u77 Z1498 77),(R u77 Z1498 77)⟩,(R u51 (R u49 Z2578 49) 51),Z4981,Z6620⟩⟩,⟨⟨⟨Z478,(R (R Z6872 u68 68) u116 116),Z478,Z478⟩,⟨(R (R (R Z1867 u68 68) u98 98) u116 116),Z7655,(R (R (R Z1867 u68 68) u98 98) u116 116),(R (R (R Z1867 u68 68) u98 98) u116 116)⟩,Z3105,Z5785⟩,⟨⟨Z992,(R Z7181 u74 74),Z992,Z992⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3456,(R Z6206 u74 74)⟩,⟨⟨Z1315,(R Z7330 u83 83),Z1315,Z1315⟩,(R u77 Z2341 77),Z3814,(R Z6448 u83 83)⟩,⟨⟨(R u32 Z1531 32),(R Z7569 u83 83),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2712 113),Z5078,(R (R Z6735 u68 68) u83 83)⟩⟩⟩,⟨⟨⟨⟨Z147,(R Z6778 u68 68),Z147,Z147⟩,⟨(R u32 Z1629 32),(R (R (R Z7591 u83 83) u98 98) u116 116),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2782,Z5372⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z7088 u82 82),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1930,Z7716,Z1930,Z1930⟩,Z3193,(R Z5887 u74 74)⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R (R Z7224 u74 74) u83 83),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,Z2201,Z3560,(R (R Z6349 u82 82) u83 83)⟩,⟨⟨Z1390,Z7380,Z1390,Z1390⟩,(R u112 Z2432 112),Z3875,(R Z6510 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u66 Z291 66) 70),(R (R Z6811 u68 68) u83 83),(R u70 (R u66 Z291 66) 70),(R u70 (R u66 Z291 66) 70)⟩,⟨(R u96 Z1656 96),(R Z7613 u83 83),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2965,Z5471⟩,⟨⟨(R (R Z695 u6 6) u13 13),(R Z7112 u116 116),(R (R Z695 u6 6) u13 13),(R (R Z695 u6 6) u13 13)⟩,⟨(R u119 Z2015 119),(R Z7768 u98 98),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3317,(R Z6012 u68 68)⟩,⟨⟨(R u119 Z1178 119),(R (R Z7259 u74 74) u116 116),(R u119 Z1178 119),(R u119 Z1178 119)⟩,(R u48 Z2253 48),Z3641,(R Z6393 u82 82)⟩,⟨⟨(R u96 Z1446 96),(R (R Z7502 u82 82) u98 98),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2480 112),Z4872,Z6574⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z6847 u68 68) u98 98),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1812 u97 97) u115 115),Z7636,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R Z3022 u57 57),Z5743⟩,⟨⟨Z894,Z7144,Z894,Z894⟩,⟨(R u112 Z2061 112),Z7801,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3395,(R Z6170 u74 74)⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R Z7312 u82 82),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,Z2312,Z3710,(R Z6421 u83 83)⟩,⟨⟨Z1503,(R (R Z7540 u82 82) u116 116),Z1503,Z1503⟩,(R u51 (R u49 Z2591 49) 51),Z5012,Z6636⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z7040 u74 74) u83 83),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1873,(R Z7661 u116 116),Z1873,Z1873⟩,Z3121,Z5807⟩,⟨⟨Z1014,(R (R Z7203 u74 74) u82 82),Z1014,Z1014⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3491,(R Z6214 u74 74)⟩,⟨⟨Z1337,Z7341,Z1337,Z1337⟩,(R u48 Z2360 48),Z3829,Z6461⟩,⟨⟨(R u32 Z1535 32),(R Z7573 u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u119 (R u113 Z2719 113) 119),Z5128,(R Z6739 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),(R (R (R Z6751 u68 68) u74 74) u83 83),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1561 96),(R Z7579 u83 83),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2734,Z5237⟩,⟨⟨Z520,(R Z7051 u74 74),Z520,Z520⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7676 u116 116),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R Z3153 u121 121),Z5813⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R Z7212 u74 74) u82 82),(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,Z2146,Z3505,(R Z6244 u83 83)⟩,⟨⟨(R (R Z1359 u74 74) u82 82),(R Z7354 u98 98),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,(R u112 Z2376 112),Z3852,(R Z6472 u116 116)⟩⟩,⟨⟨⟨Z160,(R (R Z6798 u68 68) u82 82),Z160,Z160⟩,⟨(R u96 Z1645 96),(R Z7597 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u119 (R Z2835 u115 115) 119),Z5381⟩,⟨⟨(R (R Z617 u68 68) u74 74),(R Z7098 u83 83),(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u70 Z1960 70),(R Z7733 u98 98),(R u70 Z1960 70),(R u70 Z1960 70)⟩,Z3211,(R (R Z5974 u68 68) u82 82)⟩,⟨⟨Z1102,(R Z7230 u74 74),Z1102,Z1102⟩,Z2219,Z3614,(R Z6358 u82 82)⟩,⟨⟨(R Z1408 u83 83),(R (R Z7490 u82 82) u83 83),(R Z1408 u83 83),(R Z1408 u83 83)⟩,(R u48 Z2458 48),Z4744,(R Z6534 u98 98)⟩⟩,⟨⟨⟨Z302,(R (R Z6817 u68 68) u83 83),Z302,Z302⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z7620 u83 83) u116 116),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,Z2986,Z5570⟩,⟨⟨(R u77 Z761 77),(R Z7122 u116 116),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u119 Z2020 119),(R Z7776 u116 116),(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z3326,(R Z6114 u82 82)⟩,⟨⟨(R Z1195 u83 83),(R (R Z7272 u74 74) u116 116),(R Z1195 u83 83),(R Z1195 u83 83)⟩,(R u112 Z2273 112),Z3665,(R Z6406 u83 83)⟩,⟨⟨Z1471,(R Z7507 u82 82),Z1471,Z1471⟩,(R u112 Z2485 112),Z4928,Z6597⟩⟩,⟨⟨⟨(R Z377 u6 6),(R Z6853 u68 68),(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1821,(R Z7644 u98 98),Z1821,Z1821⟩,(R (R Z3049 u115 115) u121 121),Z5751⟩,⟨⟨(R u51 Z946 51),Z7157,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u112 Z2074 112),(R Z7818 u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3424,(R Z6186 u74 74)⟩,⟨⟨(R (R Z1302 u81 81) u121 121),(R (R Z7322 u83 83) u98 98),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,(R u77 Z2331 77),Z3761,(R (R Z6428 u83 83) u116 116)⟩,⟨⟨(R u77 Z1511 77),(R (R Z7554 u82 82) u116 116),(R u77 Z1511 77),(R u77 Z1511 77)⟩,(R u51 Z2637 51),Z5025,(R Z6666 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R (R Z6758 u68 68) u74 74) u116 116),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1599 96),(R Z7583 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R Z2756 u50 50) u53 53),Z5342⟩,⟨⟨Z532,Z7057,Z532,Z532⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7688 u98 98),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z3158,Z5863⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R (R Z7216 u74 74) u83 83),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,Z2168,Z3522,Z6258⟩,⟨⟨Z1372,(R Z7361 u98 98),Z1372,Z1372⟩,(R u112 Z2387 112),Z3861,(R Z6496 u98 98)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R (R Z6804 u68 68) u82 82),(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R u96 Z1649 96),(R Z7602 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2840,Z5410⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R Z7102 u83 83),(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨Z2004,(R (R Z7742 u98 98) u116 116),Z2004,Z2004⟩,(R u48 (R u32 Z3280 32) 48),(R Z5986 u68 68)⟩,⟨⟨(R u70 Z1131 70),(R Z7241 u74 74),(R u70 Z1131 70),(R u70 Z1131 70)⟩,Z2230,Z3619,(R Z6370 u82 82)⟩,⟨⟨(R u32 Z1420 32),(R (R Z7494 u82 82) u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2472 112),Z4774,(R (R Z6546 u98 98) u116 116)⟩⟩,⟨⟨⟨Z308,(R Z6827 u68 68),Z308,Z308⟩,⟨Z1765,(R Z7626 u83 83),Z1765,Z1765⟩,Z2992,Z5624⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7135 u98 98),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u48 Z2035 48),(R Z7784 u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3335,(R Z6130 u98 98)⟩,⟨⟨(R u32 Z1218 32),(R (R Z7278 u74 74) u116 116),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2280 112),Z3675,(R (R Z6412 u83 83) u98 98)⟩,⟨⟨Z1484,(R (R Z7524 u82 82) u98 98),Z1484,Z1484⟩,(R u113 Z2553 113),Z4956,(R Z6607 u116 116)⟩⟩,⟨⟨⟨Z471,(R (R Z6863 u68 68) u116 116),Z471,Z471⟩,⟨Z1834,Z7652,Z1834,Z1834⟩,(R Z3099 u116 116),Z5779⟩,⟨⟨(R Z957 u17 17),(R Z7162 u116 116),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7836 u116 116),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3452,(R Z6198 u74 74)⟩,⟨⟨Z1307,(R (R Z7326 u83 83) u116 116),Z1307,Z1307⟩,Z2338,Z3787,(R Z6442 u83 83)⟩,⟨⟨(R u32 Z1521 32),(R Z7564 u82 82),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2647,Z5056,Z6688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z6768 u68 68),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1605 96),(R (R Z7588 u83 83) u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2771,Z5360⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z7082 u82 82) u83 83),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1925,(R Z7699 u116 116),Z1925,Z1925⟩,Z3184,Z5869⟩,⟨⟨Z1077,(R (R Z7220 u74 74) u83 83),Z1077,Z1077⟩,(R (R Z2188 u74 74) u98 98),Z3553,Z6274⟩,⟨⟨Z1380,(R Z7371 u116 116),Z1380,Z1380⟩,(R u48 Z2411 48),Z3869,Z6506⟩⟩,⟨⟨⟨(R u70 (R u66 Z284 66) 70),(R (R (R Z6808 u68 68) u83 83) u98 98),(R u70 (R u66 Z284 66) 70),(R u70 (R u66 Z284 66) 70)⟩,⟨(R u96 Z1653 96),(R (R Z7606 u83 83) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2946,Z5416⟩,⟨⟨Z671,Z7107,Z671,Z671⟩,⟨Z2010,(R (R Z7756 u98 98) u116 116),Z2010,Z2010⟩,(R u112 (R u96 Z3306 96) 112),(R Z6002 u68 68)⟩,⟨⟨Z1160,(R (R Z7256 u74 74) u98 98),Z1160,Z1160⟩,Z2237,Z3635,(R Z6382 u82 82)⟩,⟨⟨(R u32 Z1432 32),(R (R Z7499 u82 82) u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2477 112),Z4841,(R Z6560 u98 98)⟩⟩,⟨⟨⟨Z336,(R Z6838 u68 68),Z336,Z336⟩,⟨(R u51 Z1785 51),(R Z7633 u98 98),(R u51 Z1785 51),(R u51 Z1785 51)⟩,Z2999,Z5702⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7139 u116 116),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u48 Z2047 48),Z7790,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3357,(R Z6146 u116 116)⟩,⟨⟨(R u96 Z1247 96),(R Z7291 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2295,Z3703,(R Z6416 u83 83)⟩,⟨⟨Z1499,(R (R Z7530 u82 82) u98 98),Z1499,Z1499⟩,(R u51 (R u49 Z2579 49) 51),Z4984,Z6628⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),(R (R Z6873 u68 68) u116 116),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u116 116),Z7658,(R (R (R Z1868 u68 68) u98 98) u116 116),(R (R (R Z1868 u68 68) u98 98) u116 116)⟩,Z3108,Z5786⟩,⟨⟨Z993,(R (R Z7182 u74 74) u116 116),Z993,Z993⟩,Z2110,Z3460,(R Z6208 u74 74)⟩,⟨⟨Z1316,(R Z7331 u83 83),Z1316,Z1316⟩,Z2342,Z3816,(R Z6454 u98 98)⟩,⟨⟨(R u32 Z1532 32),(R Z7570 u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2713 113),Z5081,(R Z6736 u68 68)⟩⟩⟩,⟨⟨⟨⟨Z149,(R (R (R Z6793 u68 68) u82 82) u83 83),Z149,Z149⟩,⟨(R u32 Z1632 32),(R (R Z7592 u83 83) u98 98),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2784,Z5375⟩,⟨⟨Z567,(R (R Z7089 u82 82) u116 116),Z567,Z567⟩,⟨Z1932,(R Z7718 u116 116),Z1932,Z1932⟩,Z3206,(R Z5902 u83 83)⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R (R Z7225 u74 74) u83 83),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,Z2204,Z3561,(R (R Z6350 u82 82) u83 83)⟩,⟨⟨Z1396,(R Z7383 u116 116),Z1396,Z1396⟩,(R u112 Z2433 112),Z3878,(R Z6512 u116 116)⟩⟩,⟨⟨⟨(R u70 (R u66 Z292 66) 70),(R (R (R Z6812 u68 68) u83 83) u116 116),(R u70 (R u66 Z292 66) 70),(R u70 (R u66 Z292 66) 70)⟩,⟨(R u96 Z1657 96),(R Z7615 u83 83),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z2967 u50 50) u57 57),Z5480⟩,⟨⟨(R u77 (R u70 Z705 70) 77),Z7116,(R u77 (R u70 Z705 70) 77),(R u77 (R u70 Z705 70) 77)⟩,⟨Z2016,(R Z7770 u116 116),Z2016,Z2016⟩,Z3319,(R Z6018 u68 68)⟩,⟨⟨(R u119 Z1184 119),(R Z7262 u74 74),(R u119 Z1184 119),(R u119 Z1184 119)⟩,(R u48 Z2254 48),Z3651,(R Z6398 u82 82)⟩,⟨⟨(R u96 Z1451 96),(R Z7503 u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2481 112),Z4874,(R Z6578 u116 116)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6848 u68 68),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7637 u116 116),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z3035,Z5744⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7146 u116 116),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2065 112),(R Z7803 u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3412,(R (R Z6178 u74 74) u82 82)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7313 u82 82),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R Z2319 u13 13),Z3735,(R Z6422 u83 83)⟩,⟨⟨Z1505,(R Z7544 u82 82),Z1505,Z1505⟩,(R (R u51 Z2600 51) u55 55),Z5013,Z6646⟩⟩,⟨⟨⟨Z512,(R Z7042 u74 74),Z512,Z512⟩,⟨Z1880,Z7665,Z1880,Z1880⟩,(R (R Z3130 u53 53) u57 57),Z5808⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R (R Z7205 u74 74) u82 82) u98 98),(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,Z2136,Z3493,(R Z6230 u74 74)⟩,⟨⟨Z1340,Z7342,Z1340,Z1340⟩,(R u48 Z2361 48),Z3830,Z6462⟩,⟨⟨(R u96 Z1549 96),(R Z7575 u83 83),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u119 (R u113 Z2720 113) 119),Z5151,(R Z6741 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),(R (R Z6753 u68 68) u74 74),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 Z1573 32),(R Z7580 u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2748,Z5240⟩,⟨⟨Z529,(R Z7052 u74 74),Z529,Z529⟩,⟨Z1899,(R Z7677 u116 116),Z1899,Z1899⟩,Z3155,Z5814⟩,⟨⟨Z1042,(R (R Z7213 u74 74) u82 82),Z1042,Z1042⟩,Z2156,Z3510,Z6246⟩,⟨⟨Z1360,(R Z7355 u98 98),Z1360,Z1360⟩,(R u112 Z2377 112),Z3854,Z6476⟩⟩,⟨⟨⟨Z161,(R (R Z6799 u68 68) u82 82),Z161,Z161⟩,⟨(R u96 Z1646 96),(R Z7598 u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u119 (R Z2836 u115 115) 119),Z5388⟩,⟨⟨(R u77 Z654 77),(R Z7099 u83 83),(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R Z1971 u98 98),(R (R Z7735 u98 98) u116 116),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u119 Z3248 119),(R (R Z5978 u68 68) u83 83)⟩,⟨⟨(R Z1119 u6 6),(R (R Z7232 u74 74) u116 116),(R Z1119 u6 6),(R Z1119 u6 6)⟩,Z2225,Z3615,(R (R Z6362 u82 82) u98 98)⟩,⟨⟨(R Z1410 u83 83),(R (R (R Z7491 u82 82) u83 83) u98 98),(R Z1410 u83 83),(R Z1410 u83 83)⟩,(R u48 Z2462 48),Z4758,(R Z6538 u98 98)⟩⟩,⟨⟨⟨Z303,(R Z6818 u68 68),Z303,Z303⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7621 u83 83) u116 116),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2989,Z5589⟩,⟨⟨Z775,Z7125,Z775,Z775⟩,⟨Z2021,Z7777,Z2021,Z2021⟩,Z3327,(R Z6118 u83 83)⟩,⟨⟨(R u32 Z1206 32),(R Z7273 u74 74),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u112 Z2274 112),Z3666,(R Z6408 u83 83)⟩,⟨⟨Z1475,(R Z7509 u82 82),Z1475,Z1475⟩,(R u112 Z2487 112),Z4930,Z6604⟩⟩,⟨⟨⟨(R u70 Z382 70),(R (R Z6857 u68 68) u116 116),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1822,(R Z7645 u98 98),Z1822,Z1822⟩,(R (R Z3051 u115 115) u121 121),Z5757⟩,⟨⟨(R u51 Z954 51),(R Z7158 u116 116),(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u112 Z2076 112),(R Z7820 u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3427,(R Z6188 u74 74)⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R Z7323 u83 83),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,Z2332,Z3763,(R Z6430 u83 83)⟩,⟨⟨(R u77 Z1512 77),(R (R Z7555 u82 82) u116 116),(R u77 Z1512 77),(R u77 Z1512 77)⟩,(R u51 Z2638 51),Z5027,(R Z6668 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z6761 u68 68) u74 74),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1601 96),(R Z7585 u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R Z2757 u50 50) u53 53),Z5345⟩,⟨⟨(R Z536 u9 9),Z7059,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7689 u98 98),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z3163,Z5864⟩,⟨⟨(R (R Z1067 u17 17) u53 53),(R (R (R Z7217 u74 74) u83 83) u98 98),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,(R (R Z2184 u74 74) u98 98),Z3524,Z6262⟩,⟨⟨Z1374,Z7362,Z1374,Z1374⟩,(R u112 Z2390 112),Z3864,Z6498⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z6805 u68 68) u82 82),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u96 Z1650 96),(R Z7603 u83 83),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R Z2865 u55 55),Z5411⟩,⟨⟨(R u77 (R Z667 u73 73) 77),(R Z7104 u83 83),(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u119 Z2006 119),(R Z7746 u98 98),(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R u48 (R u32 Z3283 32) 48),(R (R Z5990 u68 68) u98 98)⟩,⟨⟨(R Z1143 u82 82),(R (R Z7242 u74 74) u116 116),(R Z1143 u82 82),(R Z1143 u82 82)⟩,Z2231,Z3620,(R Z6374 u82 82)⟩,⟨⟨(R u32 Z1424 32),(R (R (R Z7495 u82 82) u83 83) u116 116),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2473 112),Z4789,(R (R Z6548 u98 98) u116 116)⟩⟩,⟨⟨⟨Z309,(R Z6831 u68 68),Z309,Z309⟩,⟨(R u51 Z1773 51),(R Z7630 u83 83),(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R Z2994 u121 121),Z5635⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7136 u98 98),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u48 Z2038 48),(R Z7785 u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3339,(R Z6132 u98 98)⟩,⟨⟨(R u32 Z1219 32),(R (R Z7280 u74 74) u116 116),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2281 112),Z3697,(R Z6413 u83 83)⟩,⟨⟨(R Z1490 u13 13),(R (R (R Z7525 u82 82) u98 98) u116 116),(R Z1490 u13 13),(R Z1490 u13 13)⟩,(R (R (R Z2574 u82 82) u98 98) u116 116),Z4957,(R Z6608 u116 116)⟩⟩,⟨⟨⟨Z472,(R (R Z6869 u68 68) u116 116),Z472,Z472⟩,⟨Z1843,Z7653,Z1843,Z1843⟩,(R Z3103 u116 116),Z5780⟩,⟨⟨Z990,(R (R Z7175 u74 74) u83 83),Z990,Z990⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7840 u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3454,(R Z6202 u74 74)⟩,⟨⟨Z1309,(R Z7327 u83 83),Z1309,Z1309⟩,(R u77 Z2339 77),Z3810,(R Z6444 u83 83)⟩,⟨⟨(R u32 Z1523 32),(R Z7567 u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2648,Z5063,(R (R Z6731 u68 68) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z6770 u68 68),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1607 96),(R (R Z7589 u83 83) u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2772,Z5368⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z7085 u82 82) u98 98),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1927,(R Z7706 u116 116),Z1927,Z1927⟩,Z3189,Z5870⟩,⟨⟨(R Z1090 u81 81),(R (R (R Z7221 u74 74) u83 83) u116 116),(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z2189,Z3557,Z6282⟩,⟨⟨Z1385,Z7375,Z1385,Z1385⟩,(R u112 Z2428 112),Z3872,Z6508⟩⟩,⟨⟨⟨(R u70 (R u66 Z285 66) 70),(R (R Z6809 u68 68) u83 83),(R u70 (R u66 Z285 66) 70),(R u70 (R u66 Z285 66) 70)⟩,⟨(R u96 Z1654 96),(R Z7610 u83 83),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2959,Z5417⟩,⟨⟨(R (R Z692 u6 6) u13 13),Z7109,(R (R Z692 u6 6) u13 13),(R (R Z692 u6 6) u13 13)⟩,⟨(R u119 Z2013 119),(R (R Z7757 u98 98) u116 116),(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R u112 (R u96 Z3309 96) 112),(R (R Z6006 u68 68) u116 116)⟩,⟨⟨Z1162,(R Z7257 u74 74),Z1162,Z1162⟩,Z2242,Z3637,(R Z6384 u82 82)⟩,⟨⟨(R u96 Z1440 96),(R (R Z7500 u82 82) u83 83),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2478 112),Z4861,(R Z6568 u98 98)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R (R Z6842 u68 68) u98 98) u116 116),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R Z1787 u33 33),Z7634,(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u51 Z3004 51),Z5720⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7140,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u48 Z2050 48),Z7796,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3359,(R Z6148 u116 116)⟩,⟨⟨Z1254,(R (R Z7307 u82 82) u83 83),Z1254,Z1254⟩,Z2300,Z3704,(R Z6418 u83 83)⟩,⟨⟨Z1501,(R (R Z7533 u82 82) u116 116),Z1501,Z1501⟩,(R u51 (R u49 Z2589 49) 51),Z4992,(R Z6630 u116 116)⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),(R Z6881 u68 68),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u116 116),Z7659,(R (R (R Z1870 u68 68) u98 98) u116 116),(R (R (R Z1870 u68 68) u98 98) u116 116)⟩,Z3109,Z5787⟩,⟨⟨Z999,(R Z7185 u74 74),Z999,Z999⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3488,(R (R Z6210 u74 74) u116 116)⟩,⟨⟨Z1317,Z7334,Z1317,Z1317⟩,(R u48 Z2349 48),Z3817,(R Z6456 u98 98)⟩,⟨⟨(R u32 Z1533 32),(R Z7571 u83 83),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u113 Z2714 113),Z5108,(R Z6737 u68 68)⟩⟩⟩,⟨⟨⟨⟨Z150,(R (R Z6794 u68 68) u82 82),Z150,Z150⟩,⟨(R u32 Z1642 32),(R (R Z7594 u83 83) u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2785,Z5377⟩,⟨⟨Z569,(R Z7095 u83 83),Z569,Z569⟩,⟨(R Z1948 u6 6),(R Z7720 u116 116),(R Z1948 u6 6),(R Z1948 u6 6)⟩,Z3207,(R Z5958 u68 68)⟩,⟨⟨Z1095,(R (R Z7226 u74 74) u83 83),Z1095,Z1095⟩,Z2205,Z3579,(R (R Z6351 u82 82) u83 83)⟩,⟨⟨Z1398,(R Z7385 u116 116),Z1398,Z1398⟩,(R u112 Z2434 112),Z3879,Z6514⟩⟩,⟨⟨⟨(R u70 Z293 70),(R (R Z6813 u68 68) u83 83),(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u96 Z1658 96),(R Z7616 u83 83),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z2970 u50 50) u57 57),Z5503⟩,⟨⟨(R u77 (R u70 Z706 70) 77),(R Z7118 u98 98),(R u77 (R u70 Z706 70) 77),(R u77 (R u70 Z706 70) 77)⟩,⟨(R u119 Z2017 119),Z7773,(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3321,(R Z6022 u68 68)⟩,⟨⟨Z1188,(R Z7264 u74 74),Z1188,Z1188⟩,(R u48 Z2260 48),Z3654,(R Z6400 u82 82)⟩,⟨⟨(R u96 Z1458 96),(R Z7504 u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2482 112),Z4875,(R Z6580 u116 116)⟩⟩,⟨⟨⟨Z353,(R Z6849 u68 68),Z353,Z353⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z7640,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z3044,Z5747⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7152 u116 116),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u112 Z2067 112),(R Z7805 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3417,(R (R Z6180 u74 74) u82 82)⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7318 u82 82),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,Z2326,Z3756,(R (R Z6425 u83 83) u116 116)⟩,⟨⟨(R u77 Z1508 77),(R (R Z7546 u82 82) u116 116),(R u77 Z1508 77),(R u77 Z1508 77)⟩,(R u51 Z2633 51),Z5014,(R Z6656 u116 116)⟩⟩,⟨⟨⟨Z517,(R Z7046 u74 74),Z517,Z517⟩,⟨(R Z1893 u33 33),(R Z7667 u116 116),(R Z1893 u33 33),(R Z1893 u33 33)⟩,(R (R Z3131 u53 53) u57 57),Z5809⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R Z7207 u74 74) u82 82),(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,Z2138,Z3495,(R Z6232 u74 74)⟩,⟨⟨(R (R Z1354 u74 74) u82 82),Z7346,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,(R u48 Z2363 48),Z3842,Z6463⟩,⟨⟨(R u96 Z1556 96),(R Z7576 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2724 113),Z5154,(R (R Z6742 u68 68) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18297 ok18297)
