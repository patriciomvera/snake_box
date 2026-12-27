import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s31953 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 130304812884109) (lf 8855355999663247949896) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302214671) (lf 1044909887320129544) (lf 5302214671) (lf 5302214671)) (node (lf 16846315731) (lf 8707809049979369701414) (lf 16846315731) (lf 16846315731))) (node (node (lf 96216999387271) (lf 9371765730346996776988) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702859460773) (lf 9298276025712291807322) (lf 134702859460773) (lf 134702859460773)) (node (lf 134155184283858) (lf 9224173754562449391628) (lf 134155184283858) (lf 134155184283858)) (lf 69827243630651)) (node (node (lf 14563877001) (lf 9150548923247225389096) (lf 14563877001) (lf 14563877001)) (node (lf 8389107741) (lf 90170758299668) (lf 8389107741) (lf 8389107741)) (node (lf 16980353243) (lf 909817289648668692) (lf 16980353243) (lf 16980353243)) (lf 3260687)) (node (node (lf 1324087980348211239) (lf 7896161325630509187124) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 127008023060679) (lf 1157533967831318578) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621361843598065704) (lf 1098962979258925082) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3244363))) (node (node (node (lf 11208302727) (lf 981891933365026870) (lf 11208302727) (lf 11208302727)) (node (lf 7583703081) (lf 9371873843126332932172) (lf 7583703081) (lf 7583703081)) (node (lf 5436448841) (lf 801715505026449416) (lf 5436448841) (lf 5436448841)) (node (lf 1135043461982863540) (lf 9224317890641246437426) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 26939175854089) (lf 7600842271570151194654) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819292339) (lf 1157515273314795528) (lf 12819292339) (lf 12819292339)) (node (lf 16577650887) (lf 9224434963340837355532) (lf 16577650887) (lf 16577650887)) (lf 68727732084845)) (node (node (lf 120409073885339) (lf 9298140892434703007788) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341871) (lf 141303082745876) (lf 8523341871) (lf 8523341871)) (node (lf 14967070935) (lf 97861098684436) (lf 14967070935) (lf 14967070935)) (lf 3359007)) (node (node (lf 1384489) (lf 9297996782744185028662) (lf 1384489) (lf 1384489)) (node (lf 128107668906183) (lf 141303619682372) (lf 128107668906183) (lf 128107668906183)) (node (lf 1941613) (lf 7453286336677250744356) (lf 1941613) (lf 1941613)) (lf 3375457))) (node (node (node (lf 110512261111943) (lf 1144046259834699888) (lf 110512261111943) (lf 110512261111943)) (node (lf 168228903354419) (lf 9298122896727891165262) (lf 168228903354419) (lf 168228903354419)) (node (lf 50033618231379) (lf 693631310173995020) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775308983) (lf 1108000964973576260) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14161436819) (lf 9298140884738121613342) (lf 14161436819) (lf 14161436819)) (node (lf 12416639157) (lf 1157515273583230988) (lf 12416639157) (lf 12416639157)) (node (lf 16711885001) (lf 8560027918612425900046) (lf 16711885001) (lf 16711885001)) (lf 8523833439)) (node (node (lf 990895282853224588) (lf 8043699246124900122670) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564857) (lf 1157552657918656538) (lf 1564857) (lf 1564857)) (node (lf 1827033) (lf 945864778902454292) (lf 1827033) (lf 1827033)) (lf 3457321)) (node (node (lf 128105521160359) (lf 9150566945342316298294) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410416455883) (lf 1157562556744679498) (lf 120410416455883) (lf 120410416455883)) (node (lf 138554371571884) (lf 7748524313849688014884) (lf 138554371571884) (lf 138554371571884)) (lf 3244397))) (node (node (node (lf 112710479126669) (lf 9372080975723843518480) (lf 112710479126669) (lf 112710479126669)) (node (lf 1482805) (lf 9372026969911710318676) (lf 1482805) (lf 1482805)) (node (lf 8929206032956583854226) (lf 9224065668171392303116) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775554777) (lf 9224480033421971603530) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14429708435) (lf 7379535391378320605224) (lf 14429708435) (lf 14429708435)) (node (lf 12685107379) (lf 141296773791758) (lf 12685107379) (lf 12685107379)) (node (lf 138003407790235) (lf 738675003700232212) (lf 138003407790235) (lf 138003407790235)) (lf 2105593)) (node (node (lf 270353) (lf 9298276001523035996206) (lf 270353) (lf 270353)) (node (lf 1663171) (lf 1157560355171254308) (lf 1663171) (lf 1663171)) (node (lf 16242229442) (lf 1108013059601661972) (lf 16242229442) (lf 16242229442)) (lf 3522871)) (node (node (lf 1425580) (lf 9298086856935755857978) (lf 1425580) (lf 1425580)) (node (lf 121509793849485) (lf 630578715964833800) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194665) (lf 8707908128071660404772) (lf 7584194665) (lf 7584194665)) (lf 3277175)))) (node (node (node (node (lf 106505) (lf 3506557) (lf 106505) (lf 106505)) (node (lf 3154436111) (lf 9298086864632337252424) (lf 3154436111) (lf 3154436111)) (node (lf 114912858300559) (lf 6125057697579801018376) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007157) (lf 945853783786160178) (lf 2007157) (lf 2007157))) (node (node (lf 96217938911367) (lf 9371864809538799108124) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098979476296319140) (lf 9372063014101892137072) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 65426781003847) (lf 1044912086343778316) (lf 65426781003847) (lf 65426781003847)) (lf 13946297033705294348346)) (node (node (lf 32437673631771) (lf 9371927866530652176424) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091067) (lf 97867339808788) (lf 16980091067) (lf 16980091067)) (node (lf 14832803997) (lf 1098968476816801812) (lf 14832803997) (lf 14832803997)) (lf 3490065)) (node (node (lf 100617059377319) (lf 9371900851529957670964) (lf 100617059377319) (lf 100617059377319)) (node (lf 7896134315035445444742) (lf 1157554858552557618) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803241) (lf 7748524308352129875994) (lf 136905372803241) (lf 136905372803241)) (lf 3293521))) (node (node (node (lf 13355835527) (lf 1144026468625399884) (lf 13355835527) (lf 13355835527)) (node (lf 11879702673) (lf 8855419052257054507084) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 891787497708224520) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 9224434984231558283314) (lf 2023543) (lf 2023543))) (node (node (lf 79724190736521) (lf 8043591150937750011934) (lf 79724190736521) (lf 79724190736521)) (node (lf 16577388723) (lf 1157536164036034568) (lf 16577388723) (lf 16577388723)) (node (lf 8120901719) (lf 945833992576466958) (lf 8120901719) (lf 8120901719)) (lf 114852675792886373586534460)) (node (node (lf 837756402579759250) (lf 9372080991117006307372) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325087) (lf 135250735710228) (lf 12819325087) (lf 12819325087)) (node (lf 14967038159) (lf 1044932977064558612) (lf 14967038159) (lf 14967038159)) (lf 3178789)) (node (node (lf 57728185999399) (lf 9371846809433940754486) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906121) (lf 1157536168196784198) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930605) (lf 9002812838871671652388) (lf 68727060930605) (lf 68727060930605)) (lf 3514795))) (node (node (node (lf 110512261243017) (lf 9371729694952907980816) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617462112403) (lf 9298140911126400680014) (lf 100617462112403) (lf 100617462112403)) (node (lf 185823505596499) (lf 76970377510924) (lf 185823505596499) (lf 185823505596499)) (node (lf 9372063017957968363734) (lf 1099008059235991620) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 3557007381) (lf 9298275992726942973982) (lf 3557007381) (lf 3557007381)) (node (lf 12416622761) (lf 1157522970164740108) (lf 12416622761) (lf 12416622761)) (node (lf 67626206978123) (lf 747675608032788494) (lf 67626206978123) (lf 67626206978123)) (lf 140204578889919)) (node (node (lf 10551960982613844549658) (lf 7896134300734210031662) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1548473) (lf 1157562553523453978) (lf 1548473) (lf 1548473)) (node (lf 1810641) (lf 1107994367903711252) (lf 1810641) (lf 1810641)) (lf 3391789)) (node (node (lf 128104447385737) (lf 9372026953419035902006) (lf 128104447385737) (lf 128104447385737)) (node (lf 119860593516738) (lf 1157560358258262098) (lf 119860593516738) (lf 119860593516738)) (node (lf 7584178223) (lf 9224263839749136498724) (lf 7584178223) (lf 7584178223)) (lf 3285391))) (node (node (node (lf 112160656195725) (lf 9372026936926361485336) (lf 112160656195725) (lf 112160656195725)) (node (lf 64324987412517) (lf 9150566962934502342742) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610195) (lf 7453223273088327909388) (lf 64327403610195) (lf 64327403610195)) (lf 9445854497302812360888)) (node (node (lf 14429905055) (lf 7600959370658021179432) (lf 14429905055) (lf 14429905055)) (node (lf 12819325083) (lf 1157522970298957838) (lf 12819325083) (lf 12819325083)) (node (lf 9224371956933029609626) (lf 891797393312530452) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3252619)) (node (node (lf 1319057) (lf 8855256909476329340980) (lf 1319057) (lf 1319057)) (node (lf 5704851525) (lf 141298384797734) (lf 5704851525) (lf 5704851525)) (node (lf 16577781959) (lf 1126034055449444372) (lf 16577781959) (lf 16577781959)) (lf 3522881)) (node (node (lf 90673421238059478307602444) (lf 8855401027962940342330) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062970472298815690) (lf 8707493781512778776584) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507057856689) (lf 9224434976534976888868) (lf 132507057856689) (lf 132507057856689)) (lf 3424633)))) (node (node (node (node (lf 172045) (lf 981891931754414110) (lf 172045) (lf 172045)) (node (lf 97318524477583) (lf 9371909869724328706120) (lf 97318524477583) (lf 97318524477583)) (node (lf 999913480378728646) (lf 7453223270889304653832) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 68727329169461) (lf 1125997771565334578) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 927828394321764486) (lf 9150566931048665137180) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 31339772796967) (lf 17247535137) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415303) (lf 1125976880844406796) (lf 135804250415303) (lf 135804250415303)) (lf 140204578660539)) (node (node (lf 1270064574955225115) (lf 9372062974519473537064) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12684992669) (lf 108862456250388) (lf 12684992669) (lf 12684992669)) (node (lf 9298154428528259072156) (lf 91264028819476) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3490073)) (node (node (lf 127004935774343) (lf 9298140896832749518900) (lf 127004935774343) (lf 127004935774343)) (node (lf 1646665) (lf 141300532297796) (lf 1646665) (lf 1646665)) (node (lf 1117020816129196200) (lf 7305658340891777351716) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3277139))) (node (node (node (lf 1122313) (lf 1144027568137027662) (lf 1122313) (lf 1122313)) (node (lf 16174686381) (lf 9298239989218691383372) (lf 16174686381) (lf 16174686381)) (node (lf 14027448465) (lf 1062924286098440200) (lf 14027448465) (lf 14027448465)) (node (lf 69826975031351) (lf 945866977925742660) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7674638256168252850316) (lf 8855355976573503766558) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16577388711) (lf 1157559253780561928) (lf 16577388711) (lf 16577388711)) (node (lf 8120901657) (lf 6051225688587089690638) (lf 8120901657) (lf 8120901657)) (lf 9445872513900345131196)) (node (node (lf 1286173) (lf 7896026214343152943150) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 141304022384660) (lf 17114325175) (lf 17114325175)) (node (lf 14966972575) (lf 111055641018388) (lf 14966972575) (lf 14966972575)) (lf 3162407)) (node (node (lf 89464347826477860678582280) (lf 8855364996966898057270) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1044953874296258696) (lf 1157559257941311558) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13429788193594314407980) (lf 909817289648930852) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3228003))) (node (node (node (lf 900812294652502150) (lf 7896134284241535614992) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 102816619585683) (lf 9372026966613175435342) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410819158163) (lf 1044912086343385100) (lf 120410819158163) (lf 120410819158163)) (node (lf 9372063017957162926262) (lf 9224281872839343685702) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12282175635) (lf 7895990182247599030312) (lf 12282175635) (lf 12282175635)) (node (lf 16711622825) (lf 1157536164304470028) (lf 16711622825) (lf 16711622825)) (node (lf 67626072629275) (lf 7748434229762512535566) (lf 67626072629275) (lf 67626072629275)) (lf 1153061708849987774)) (node (node (lf 12819095707) (lf 9298086850338686091310) (lf 12819095707) (lf 12819095707)) (node (lf 1515697) (lf 90168611078180) (lf 1515697) (lf 1515697)) (node (lf 2105561) (lf 1062960569982205972) (lf 2105561) (lf 2105561)) (lf 3277107)) (node (node (lf 8560118009301034123428) (lf 8043681238323460374586) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 51132458688581) (lf 1157560359734657128) (lf 51132458688581) (lf 51132458688581)) (node (lf 8523702351) (lf 9002920925262728740900) (lf 8523702351) (lf 8523702351)) (lf 3457393))) (node (node (node (lf 918828892453732493) (lf 8855193845887406506012) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 93091568025198314593337364) (lf 9298239994716249522262) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 46734814781461) (lf 9076536751577721241612) (lf 46734814781461) (lf 46734814781461)) (lf 2056315)) (node (node (lf 963870386419859602) (lf 9371864816135868874792) (lf 963870386419859602) (lf 963870386419859602)) (node (lf 138001260109979) (lf 1157540562485264398) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241869901) (lf 1062934181702746132) (lf 6241869901) (lf 6241869901)) (lf 3416479)) (node (node (lf 1315079681447624741) (lf 8043618184630142189620) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 47834058006599) (lf 1157552658723962918) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 7748371185964799000602) (lf 1908841) (lf 1908841)) (lf 3211591)) (node (node (lf 12684992677) (lf 8855419042361449857082) (lf 12684992677) (lf 12684992677)) (node (lf 1062970472097464460) (lf 6567680476157833232392) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1153054011328954544) (lf 801731997700866086) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3539321)))) (node (node (node (node (lf 565269) (lf 927848737702264884) (lf 565269) (lf 565269)) (node (lf 855780697969049742) (lf 9372026963314640552008) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999912930287337614) (lf 9076536749378697986056) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905641320629) (lf 7748542335944778924082) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1187857) (lf 9372026939125384740892) (lf 1187857) (lf 1187857)) (node (lf 12416639155) (lf 1157502079175065608) (lf 12416639155) (lf 12416639155)) (node (lf 135804116164807) (lf 8707908114877520871436) (lf 135804116164807) (lf 135804116164807)) (lf 1144052860663316666)) (node (node (lf 87421711769747) (lf 8043699245025388494892) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341791) (lf 141301337702420) (lf 4228341791) (lf 4228341791)) (node (lf 8523604055) (lf 1062940778772611092) (lf 8523604055) (lf 8523604055)) (lf 3326235)) (node (node (lf 1035927981531660455) (lf 9298276004821570879540) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57729259970569) (lf 141301337702468) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 8707610890496253411364) (lf 7315742795) (lf 7315742795)) (lf 3359063))) (node (node (node (lf 40134926082057) (lf 1080983770423492698) (lf 40134926082057) (lf 40134926082057)) (node (lf 8855234388183685070992) (lf 9372081008709192351820) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948553) (lf 9224434961141814099976) (lf 16174948553) (lf 16174948553)) (node (lf 1684415537855774774) (lf 1107996566926999620) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1466515) (lf 8855364983772758523934) (lf 1466515) (lf 1466515)) (node (lf 8120639543) (lf 88520081440780) (lf 8120639543) (lf 8120639543)) (node (lf 14564384921) (lf 738668408778031118) (lf 14564384921) (lf 14564384921)) (lf 2089087)) (node (node (lf 121506572230797) (lf 7600959373956556062766) (lf 121506572230797) (lf 121506572230797)) (node (lf 516145) (lf 141297579491354) (lf 516145) (lf 516145)) (node (lf 761937) (lf 134148203773972) (lf 761937) (lf 761937)) (lf 3309863)) (node (node (lf 128104447402149) (lf 9371900852629469298742) (lf 128104447402149) (lf 128104447402149)) (node (lf 12175328519692063703115) (lf 1157552661139882058) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 139104127393965) (lf 1098968476817063972) (lf 139104127393965) (lf 139104127393965)) (lf 3178857))) (node (node (node (lf 42333143965709) (lf 9298239956233342550032) (lf 42333143965709) (lf 42333143965709)) (node (lf 1089973376620331187) (lf 9150566961834990714964) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 133605361344659) (lf 1125976880844013580) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955258445950812216) (lf 9224317901636362715206) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282175623) (lf 7379517376979811090472) (lf 12282175623) (lf 12282175623)) (node (lf 33539064487963) (lf 1157559254048997388) (lf 33539064487963) (lf 33539064487963)) (node (lf 138003676356763) (lf 1062927584633323534) (lf 138003676356763) (lf 138003676356763)) (lf 1056889)) (node (node (lf 8191210140627843104910) (lf 9150548926545760272430) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105521) (lf 1157540563961659428) (lf 2105521) (lf 2105521)) (node (lf 2900074) (lf 1044950569250865172) (lf 2900074) (lf 2900074)) (lf 3424565)) (node (node (lf 8560118009301034107016) (lf 9371864826031473524794) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928551661581) (lf 1157562559026380908) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648386740367212590) (lf 8707809048879858073636) (lf 1648386740367212590) (lf 1648386740367212590)) (lf 3277173))) (node (node (node (lf 43433863553039) (lf 7822230220953321111580) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915996995749) (lf 9372081014206750490710) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098999269854716114) (lf 8707610877302113878028) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 68727732002907)) (node (node (lf 10330573028833030774804) (lf 9150512894450206359592) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4094074909) (lf 1157560353694859278) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 747687700647411732) (lf 6241820701) (lf 6241820701)) (lf 3547567)) (node (node (lf 12080971941) (lf 9150503893848021368884) (lf 12080971941) (lf 12080971941)) (node (lf 179226167328839) (lf 1157562554328760358) (lf 179226167328839) (lf 179226167328839)) (node (lf 66527500509225) (lf 909811792090791962) (lf 66527500509225) (lf 66527500509225)) (lf 3342663)) (node (node (lf 15906349229) (lf 9150666026733141884986) (lf 15906349229) (lf 15906349229)) (node (lf 5436465223) (lf 747672307484491784) (lf 5436465223) (lf 5436465223)) (node (lf 16443662515) (lf 1062940778772856870) (lf 16443662515) (lf 16443662515)) (lf 3244411))))) (node (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488437388) (lf 9371864833728054919240) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989319) (lf 1062924286098046984) (lf 6375989319) (lf 6375989319)) (node (lf 16846315699) (lf 9224434977634488516646) (lf 16846315699) (lf 16846315699))) (node (node (lf 113809185431687) (lf 8043618171436002656284) (lf 113809185431687) (lf 113809185431687)) (node (lf 846777897163571364) (lf 9372063002007264231514) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 134155184308437) (lf 891789696731480076) (lf 134155184308437) (lf 134155184308437)) (lf 69827243499579)) (node (node (lf 119309428007049) (lf 9371909852132142661672) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685107381) (lf 141298250317844) (lf 12685107381) (lf 12685107381)) (node (lf 14832853149) (lf 945846087204503572) (lf 14832853149) (lf 14832853149)) (lf 3375377)) (node (node (lf 161631296618535) (lf 8855392017465150701620) (lf 161631296618535) (lf 161631296618535)) (node (lf 127007083520135) (lf 1157536166854606898) (lf 127007083520135) (lf 127007083520135)) (node (lf 136905372803303) (lf 1107970178647883802) (lf 136905372803303) (lf 136905372803303)) (lf 3260747))) (node (node (node (lf 13355786375) (lf 1144021519950659638) (lf 13355786375) (lf 13355786375)) (node (lf 7583703057) (lf 9371900864724097204300) (lf 7583703057) (lf 7583703057)) (node (lf 7583965261) (lf 7453286321284087955464) (lf 7583965261) (lf 7583965261)) (node (lf 1117027414004367540) (lf 9003056040948131495986) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 82209907429036952849072140) (lf 8855220868584682405918) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802505322675) (lf 1157522969896304648) (lf 135802505322675) (lf 135802505322675)) (node (lf 9076798002144061571270) (lf 738668406630416398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 68727732019293)) (node (node (lf 102815008776339) (lf 9372026947921477763116) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341855) (lf 134151224066068) (lf 8523341855) (lf 8523341855)) (node (lf 14967070927) (lf 891810587452260372) (lf 14967070927) (lf 14967070927)) (lf 3408159)) (node (node (lf 22542605918217) (lf 8043681236124437119030) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125705) (lf 135248588226628) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930667) (lf 7748434241857140441124) (lf 68727060930667) (lf 68727060930667)) (lf 3408225))) (node (node (node (lf 92919001391241) (lf 1144052856904466556) (lf 92919001391241) (lf 92919001391241)) (node (lf 168229171789875) (lf 9371909873022863589454) (lf 168229171789875) (lf 168229171789875)) (node (lf 1522266157846528083) (lf 738667307118788620) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204310323415) (lf 1126015363751493700) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 29139004497941) (lf 9371927861033094037534) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639145) (lf 747686058225090572) (lf 12416639145) (lf 12416639145)) (node (lf 14564270233) (lf 9002749776382260445198) (lf 14564270233) (lf 14564270233)) (lf 8523833407)) (node (node (lf 1302559) (lf 9298077843139431333934) (lf 1302559) (lf 1302559)) (node (lf 1564849) (lf 1157554856941944858) (lf 1564849) (lf 1564849)) (node (lf 1827025) (lf 1044943972181000212) (lf 1827025) (lf 1827025)) (lf 3506473)) (node (node (lf 128104447402121) (lf 9298140897932261146678) (lf 128104447402121) (lf 128104447402121)) (node (lf 981897982156300482) (lf 1157552661676752978) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1135039063399170220) (lf 8707755005684329529380) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3211631))) (node (node (node (lf 112711552868493) (lf 7600842268271616311320) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638579237) (lf 9298276022413756923988) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929206034056095482002) (lf 6125057699778824273932) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775456441) (lf 9003056058540317540434) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429905043) (lf 7600896320263237877800) (lf 14429905043) (lf 14429905043)) (node (lf 12685107355) (lf 1157509776159227918) (lf 12685107355) (lf 12685107355)) (node (lf 9224371956933029675210) (lf 747682203089190932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105585)) (node (node (lf 1319071) (lf 9372062977818008420398) (lf 1319071) (lf 1319071)) (node (lf 1728707) (lf 1125990077601628196) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 1099008059235991572) (lf 16577798375) (lf 16577798375)) (lf 3350935)) (node (node (lf 1523884) (lf 9371873833230728282170) (lf 1523884) (lf 1523884)) (node (lf 130305886871693) (lf 6051162634893771505672) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584194641) (lf 9076843009546522525732) (lf 7584194641) (lf 7584194641)) (lf 3342711)))) (node (node (node (node (lf 172041) (lf 3383707) (lf 172041) (lf 172041)) (node (lf 4228243471) (lf 9371873840927309676616) (lf 4228243471) (lf 4228243471)) (node (lf 122609439695047) (lf 6567779555349635563528) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727597867093) (lf 1044932977064706098) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113811198697607) (lf 8855401011470265925660) (lf 113811198697607) (lf 113811198697607)) (node (lf 1098981675319574692) (lf 9372081028500401651824) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12618104422856315822162) (lf 1062926485121695756) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 13946306040904549089338)) (node (node (lf 50029859676187) (lf 9298239969427482083368) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058221) (lf 141299189956628) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 1107975676205760532) (lf 16980353229) (lf 16980353229)) (lf 3522833)) (node (node (lf 96218610196615) (lf 9298122882434240004148) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486430125394151096454) (lf 1157559256599134258) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664621465800) (lf 9224263834251578359834) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3162451))) (node (node (node (lf 1368199) (lf 963883583041880142) (lf 1368199) (lf 1368199)) (node (lf 16174686383) (lf 9150566957436944203852) (lf 16174686383) (lf 16174686383)) (node (lf 101553901283135817486237712) (lf 909801896486141960) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 69827109511255) (lf 909835981346619460) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 97316511015049) (lf 9371765731446508404766) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819292327) (lf 1157540562082611208) (lf 12819292327) (lf 12819292327)) (node (lf 5973385289) (lf 1044913185855012878) (lf 5973385289) (lf 5973385289)) (lf 139105067245805)) (node (node (lf 981886983952629915) (lf 6715425586424339398702) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325179) (lf 135248588226580) (lf 17114325179) (lf 17114325179)) (node (lf 17114587351) (lf 1062947375842476052) (lf 17114587351) (lf 17114587351)) (lf 3195173)) (node (node (lf 57727112241161) (lf 9371864823832450269238) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874766045382) (lf 1157540566243360838) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 62129722466349) (lf 9076599815166644076580) (lf 62129722466349) (lf 62129722466349)) (lf 3539297))) (node (node (node (lf 756688309946753158) (lf 9371765723749927010320) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 102816485367955) (lf 9371927887421373104206) (lf 102816485367955) (lf 102816485367955)) (node (lf 120410953392339) (lf 891789696731086860) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372063017957968363702) (lf 1108015258624950340) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 46732801187861) (lf 9372080983420424912926) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 88520081833996) (lf 12416622745) (lf 12416622745)) (node (lf 67626072694859) (lf 801718803561332750) (lf 67626072694859) (lf 67626072694859)) (lf 1153061709118619870)) (node (node (lf 86441664369572614550798350) (lf 8043708253324154880046) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548465) (lf 1157516374705487908) (lf 1548465) (lf 1548465)) (node (lf 2105565) (lf 1126008766681628692) (lf 2105565) (lf 2105565)) (lf 3457325)) (node (node (lf 128104984289417) (lf 9298276005921082507318) (lf 128104984289417) (lf 128104984289417)) (node (lf 1679437) (lf 1157562557281550418) (lf 1679437) (lf 1679437)) (node (lf 8523751503) (lf 7748542328248197529636) (lf 8523751503) (lf 8523751503)) (lf 3309935))) (node (node (node (lf 112161729937549) (lf 9372080980121890029592) (lf 112161729937549) (lf 112161729937549)) (node (lf 64324987412501) (lf 9298140915524447191126) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995625029) (lf 7748371178268217606156) (lf 51132995625029) (lf 51132995625029)) (lf 9445854497302812229816)) (node (node (lf 14429905031) (lf 7896107275837910876200) (lf 14429905031) (lf 14429905031)) (node (lf 16845889723) (lf 141296774184974) (lf 16845889723) (lf 16845889723)) (node (lf 9224362949183415074970) (lf 909811792090447892) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3285391)) (node (node (lf 1351717) (lf 9150404814656219037748) (lf 1351717) (lf 1351717)) (node (lf 5704884293) (lf 1157533967026012198) (lf 5704884293) (lf 5704884293)) (node (lf 16577781927) (lf 738675005847797786) (lf 16577781927) (lf 16577781927)) (lf 3547567)) (node (node (lf 11879686309) (lf 9150548933142830039098) (lf 11879686309) (lf 11879686309)) (node (lf 990906280989769868) (lf 9224002615577585745928) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1153054011597586640) (lf 9076897052742051069988) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3449251)))) (node (node (node (node (lf 303117) (lf 981891932425502760) (lf 303117) (lf 303117)) (node (lf 12819226791) (lf 8855419050058031251528) (lf 12819226791) (lf 12819226791)) (node (lf 936862535504150670) (lf 7748371176069194350600) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1675407239156768820) (lf 7453376416366379712562) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 927837190414786694) (lf 9298140883638609985564) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 65424633258023) (lf 141300800765985) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384967) (lf 7748524300655548481548) (lf 14564384967) (lf 14564384967)) (lf 138005018534075)) (node (node (lf 10404369013426501156891) (lf 9372080988917983051816) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16980091053) (lf 141300532297748) (lf 16980091053) (lf 16980091053)) (node (lf 8523604059) (lf 909818389160312852) (lf 8523604059) (lf 8523604059)) (lf 3244315)) (node (node (lf 100617059360903) (lf 9371927873127721943092) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 111055641018401) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621220008) (lf 7453232293481722200100) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3293523))) (node (node (node (lf 4899282953) (lf 1080980471888609364) (lf 4899282953) (lf 4899282953)) (node (lf 11879653521) (lf 9372026965513663807564) (lf 11879653521) (lf 11879653521)) (node (lf 14027432137) (lf 1107960283043233800) (lf 14027432137) (lf 14027432137)) (node (lf 1684415537923154006) (lf 1044946171204288580) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 7674638256168252850312) (lf 9298077834343338311710) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9076653869361651925158) (lf 1157560353292206088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384981) (lf 693632412504244238) (lf 14564384981) (lf 14564384981)) (lf 9445872513900345000124)) (node (node (lf 15944730714125) (lf 9150404811357684154414) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819226783) (lf 1157515274522755098) (lf 12819226783) (lf 12819226783)) (node (lf 17114587295) (lf 115454224400404) (lf 17114587295) (lf 17114587295)) (lf 3211559)) (node (node (lf 89464347826477860678565896) (lf 9150512902146787754038) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560262142083443769480) (lf 1157560357452955718) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429734148749316948012) (lf 945846087204765732) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3260771))) (node (node (node (lf 900812294652559497) (lf 8855364976076177129488) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 133603213631667) (lf 9298276019115222040654) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605361377491) (lf 1062926485121302540) (lf 133605361377491) (lf 133605361377491)) (node (lf 9372058511608756486326) (lf 8707809067571555745862) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14429659283) (lf 8855220874082240544808) (lf 14429659283) (lf 14429659283)) (node (lf 16711622809) (lf 1157540562351046668) (lf 16711622809) (lf 16711622809)) (node (lf 138003542139083) (lf 9002812826777043746830) (lf 138003542139083) (lf 138003542139083)) (lf 2105473)) (node (node (lf 14966579355) (lf 9371873826633658515502) (lf 14966579355) (lf 14966579355)) (node (lf 1515681) (lf 141298250580004) (lf 1515681) (lf 1515681)) (node (lf 2105553) (lf 1098989367538040852) (lf 2105553) (lf 2105553)) (lf 3309875)) (node (node (lf 8560081976655523119240) (lf 8855337977568157040698) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928551710789) (lf 1157562558757945448) (lf 59928551710789) (lf 59928551710789)) (node (lf 8523702319) (lf 9076707901557701165092) (lf 8523702319) (lf 8523702319)) (lf 3482023))) (node (node (node (lf 1171471) (lf 9371702679952213475356) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 9372026971011221946454) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135158293) (lf 9224110704167666089996) (lf 64327135158293) (lf 64327135158293)) (lf 69827377979499)) (node (node (lf 963870386017157254) (lf 7896134297435675148328) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 16845856923) (lf 1157552657113350158) (lf 16845856923) (lf 16845856923)) (node (lf 8389369947) (lf 1098962979258581012) (lf 8389369947) (lf 8389369947)) (lf 3449251)) (node (node (lf 99517413531813) (lf 9297996781644673400884) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757857351) (lf 1157554857747251238) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 66528037642313) (lf 9224110711864247484442) (lf 66528037642313) (lf 66528037642313)) (lf 3227975)) (node (node (lf 11611185293) (lf 9150566947541339553850) (lf 11611185293) (lf 11611185293)) (node (lf 1062970472298815628) (lf 639585918440816648) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16577896691) (lf 891803990382641190) (lf 16577896691) (lf 16577896691)) (lf 3187075)))) (node (node (node (node (lf 565285) (lf 954870335466537012) (lf 565285) (lf 565285)) (node (lf 3288702993) (lf 9372062992111659581512) (lf 3288702993) (lf 3288702993)) (node (lf 5436465229) (lf 9224110701968642834440) (lf 5436465229) (lf 5436465229)) (node (lf 139104664576181) (lf 9224281861844227407922) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9346855575561) (lf 9298275991627431346204) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639143) (lf 1157503178686709768) (lf 12416639143) (lf 12416639143)) (node (lf 14430134471) (lf 9076842996352382992396) (lf 14430134471) (lf 14430134471)) (lf 1135045111048782010)) (node (node (lf 102815008792731) (lf 9371864818334892130348) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341883) (lf 127554154201108) (lf 8523341883) (lf 8523341883)) (node (lf 6376054815) (lf 1098969576328445972) (lf 6376054815) (lf 6376054815)) (lf 3391773)) (node (node (lf 1035923583082487942) (lf 9372062981116543303732) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 57729796874249) (lf 127552006717508) (lf 57729796874249) (lf 57729796874249)) (node (lf 1007723) (lf 9224119724561060380708) (lf 1007723) (lf 1007723)) (lf 3490135))) (node (node (node (lf 92918464454791) (lf 1144034165206794330) (lf 92918464454791) (lf 92918464454791)) (node (lf 1466419) (lf 8043744299713359953998) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 639588114242846732) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672231) (lf 1126010965704917060) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1728659) (lf 9150512888952648220702) (lf 1728659) (lf 1728659)) (node (lf 8120639541) (lf 141296639574028) (lf 8120639541) (lf 8120639541)) (node (lf 14564368585) (lf 7305649321597894688782) (lf 14564368585) (lf 14564368585)) (lf 8523833463)) (node (node (lf 846764701413228684) (lf 8855337970971087274030) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 466993) (lf 1157533966220705818) (lf 466993) (lf 466993)) (node (lf 729169) (lf 135247849619476) (lf 729169) (lf 729169)) (lf 3326247)) (node (node (lf 97318121824393) (lf 8855401025763917086774) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486246156383649867) (lf 1157554860163170378) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 138554573168844) (lf 1107975676206022692) (lf 138554573168844) (lf 138554573168844)) (lf 3211625))) (node (node (node (lf 42334217707533) (lf 9372026932528314974224) (lf 42334217707533) (lf 42334217707533)) (node (lf 1089971177462849682) (lf 9298140914424935563348) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8929206034056162730178) (lf 6051225687487578062860) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 113643749955258445145505848) (lf 9076743951245441122378) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429659271) (lf 8855256902879259574312) (lf 14429659271) (lf 14429659271)) (node (lf 67624059232283) (lf 1157560353560641548) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003407855819) (lf 1107963581578117134) (lf 138003407855819) (lf 138003407855819)) (lf 1056881)) (node (node (lf 270367) (lf 9371909855430677545006) (lf 270367) (lf 270367)) (node (lf 2105505) (lf 1157552658589745188) (lf 2105505) (lf 2105505)) (node (lf 1990887) (lf 1062964968028782612) (lf 1990887) (lf 1990887)) (lf 3506485)) (node (node (lf 12550791341) (lf 7896134307331279798330) (lf 12550791341) (lf 12550791341)) (node (lf 130306155323595) (lf 1157560360539963508) (lf 130306155323595) (lf 130306155323595)) (node (lf 1648379043382935598) (lf 9002956954059747770404) (lf 1648379043382935598) (lf 1648379043382935598)) (lf 3309941))) (node (node (node (lf 43433863667727) (lf 8043591149838238384156) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702859460787) (lf 9150666044325327929434) (lf 134702859460787) (lf 134702859460787)) (node (lf 120960776315090) (lf 9224119711366920847372) (lf 120960776315090) (lf 120960776315090)) (lf 68727732002875)) (node (node (lf 10330573028833030774792) (lf 9298086847040151207976) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107765) (lf 1157562552718147598) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 801730896981164052) (lf 8389369885) (lf 8389369885)) (lf 3383707)) (node (node (lf 12081004709) (lf 9371864822732938641460) (lf 12081004709) (lf 12081004709)) (node (lf 118211393167559) (lf 97861098684449) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621361844068098120) (lf 945840589646626842) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3539273)) (node (node (lf 15906218125) (lf 9298239979323086733370) (lf 15906218125) (lf 15906218125)) (node (lf 5302214727) (lf 74771354255368) (lf 5302214727) (lf 5302214727)) (node (lf 16846348531) (lf 7748542329347709157414) (lf 16846348531) (lf 16846348531)) (lf 3277179))))) (node (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 8855365006862502707272) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 1098953083653881864) (lf 5302181903) (lf 5302181903)) (node (lf 16309182643) (lf 891810587452407858) (lf 16309182643) (lf 16309182643))) (node (node (lf 113810124972175) (lf 9371783744745506291740) (lf 113810124972175) (lf 113810124972175)) (node (lf 9002857885867424759972) (lf 9372081016405773746266) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 909804095509397516) (lf 1761367) (lf 1761367)) (lf 67627146502203)) (node (node (lf 972878685320454280) (lf 8855419032465845207080) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107373) (lf 91270269943828) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 1044925280483049492) (lf 14832804045) (lf 14832804045)) (lf 3408145)) (node (node (lf 161631833489447) (lf 9150539922645040398388) (lf 161631833489447) (lf 161631833489447)) (node (lf 127008023109831) (lf 1157540564901183538) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608430249) (lf 1125984577425801242) (lf 128108608430249) (lf 128108608430249)) (lf 3293515))) (node (node (node (lf 1171591) (lf 981894683016511560) (lf 1171591) (lf 1171591)) (node (lf 11879702701) (lf 8855401037858544992332) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 7748434226463977652232) (lf 7583965257) (lf 7583965257)) (node (lf 1135041812513849524) (lf 9224416969833048768562) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 82209907429036952849072136) (lf 9371729702649489375262) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12282388647) (lf 141296371531784) (lf 12282388647) (lf 12282388647)) (node (lf 5973401685) (lf 801718802353127438) (lf 5973401685) (lf 5973401685)) (lf 68727732019261)) (node (node (lf 120409073901723) (lf 9298276000423524368428) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 141303619682324) (lf 12819325111) (lf 12819325111)) (node (lf 17114587355) (lf 909824986230177812) (lf 17114587355) (lf 17114587355)) (lf 3490079)) (node (node (lf 57727112241189) (lf 8855337975369133785142) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147913) (lf 141303753916484) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478797) (lf 8560090981101837107236) (lf 68726792478797) (lf 68726792478797)) (lf 3440993))) (node (node (node (lf 110511187435657) (lf 7895918111459421437968) (lf 110511187435657) (lf 110511187435657)) (node (lf 168229171806259) (lf 8855419053356566134862) (lf 168229171806259) (lf 168229171806259)) (node (lf 185823237144659) (lf 747674506507747340) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204310323383) (lf 1108013059601662020) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 46731190542357) (lf 9298239963929923944478) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639129) (lf 1157516373094875148) (lf 12416639129) (lf 12416639129)) (node (lf 16711884953) (lf 9076536752677232869390) (lf 16711884953) (lf 16711884953)) (lf 115457138711704186634616894)) (node (node (lf 52228882915343) (lf 9371864819434403758126) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564833) (lf 1157559254988521498) (lf 1564833) (lf 1564833)) (node (lf 2105567) (lf 1062958370958917652) (lf 2105567) (lf 2105567)) (lf 3522857)) (node (node (lf 97318121808009) (lf 9371927874227233570870) (lf 97318121808009) (lf 97318121808009)) (node (lf 113263389532354) (lf 1157554860700041298) (lf 113263389532354) (lf 113263389532354)) (node (lf 8523751531) (lf 9002902910864219226148) (lf 8523751531) (lf 8523751531)) (lf 3244399))) (node (node (node (lf 112711552966797) (lf 9371765728147973521432) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864371) (lf 9372062998708729348180) (lf 64325255864371) (lf 64325255864371)) (node (lf 1744981) (lf 738667309266403340) (lf 1744981) (lf 1744981)) (node (lf 136905775325369) (lf 9076843034835289964626) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12282224775) (lf 8855274917277769089064) (lf 12282224775) (lf 12282224775)) (node (lf 16845873339) (lf 1157515273717448718) (lf 16845873339) (lf 16845873339)) (node (lf 8191345281055680184474) (lf 801725399422943252) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3187075)) (node (node (lf 1319069) (lf 9372080992216517935150) (lf 1319069) (lf 1319069)) (node (lf 46734412161093) (lf 1157562554194542628) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 1108015258624950292) (lf 15638257863) (lf 15638257863)) (lf 3408193)) (node (node (lf 1523886) (lf 8855392020763685584954) (lf 1523886) (lf 1523886)) (node (lf 130306155323533) (lf 6567671468958578475016) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194609) (lf 9224416962136467374116) (lf 7584194609) (lf 7584194609)) (lf 3375481)))) (node (node (node (node (lf 303113) (lf 3506559) (lf 303113) (lf 303113)) (node (lf 11879702695) (lf 8855401035659521736776) (lf 11879702695) (lf 11879702695)) (node (lf 113813078204559) (lf 738665110243147784) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867061) (lf 1062947375842623538) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113811198828687) (lf 9150548916650155622428) (lf 113811198828687) (lf 113811198828687)) (node (lf 1098981675520925860) (lf 9372081032898448162936) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12618104422856315822150) (lf 1098955282677530636) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 139105067229371)) (node (node (lf 50031738724379) (lf 9372026945722454507560) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058205) (lf 10805084180) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 1125990074983677972) (lf 14832738461) (lf 14832738461)) (lf 3408153)) (node (node (lf 127005338443943) (lf 8855419039062914973748) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 1157560356110778418) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664621465768) (lf 6567788577942053109796) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3195219))) (node (node (node (lf 1630343) (lf 981897981551394894) (lf 1630343) (lf 1630343)) (node (lf 11879686313) (lf 9298140910026889052236) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 945830694041976840) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511223) (lf 1107994367903711300) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 97316510998665) (lf 9371783745845017919518) (lf 97316510998665) (lf 97316510998665)) (node (lf 135802505322663) (lf 1157552656710696968) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901717) (lf 1098956382188765198) (lf 8120901717) (lf 8120901717)) (lf 139105067245789)) (node (node (lf 981886983818403986) (lf 7600869301964008489006) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819292335) (lf 141303753916436) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 1098976173398310932) (lf 14967038111) (lf 14967038111)) (lf 3260709)) (node (node (lf 57727112224777) (lf 7896134305132256542774) (lf 57727112224777) (lf 57727112224777)) (node (lf 972891882211819656) (lf 1157552660871446598) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 68726792233005) (lf 9224173767756588924964) (lf 68726792233005) (lf 68726792233005)) (lf 3162467))) (node (node (node (lf 900803498022609030) (lf 7600959357463881646096) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 133603213615283) (lf 9150666037728258162766) (lf 133603213615283) (lf 133603213615283)) (node (lf 118211795902611) (lf 909804095509004300) (lf 118211795902611) (lf 118211795902611)) (node (lf 9372063017957968232630) (lf 1126029657402867780) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 5704687637) (lf 7379481348182792060968) (lf 5704687637) (lf 5704687637)) (node (lf 16711622837) (lf 141296639967244) (lf 16711622837) (lf 16711622837)) (node (lf 50033349713947) (lf 7305712371992677990414) (lf 50033349713947) (lf 50033349713947)) (lf 9445881521099733975230)) (node (node (lf 10551960982613844549646) (lf 8855364992568851546158) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1548449) (lf 1157522971775352868) (lf 1548449) (lf 1548449)) (node (lf 1810593) (lf 945866977925742612) (lf 1810593) (lf 1810593)) (lf 3162419)) (node (node (lf 128105521160329) (lf 9372062982216054931510) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535388921925) (lf 1157554862176436328) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523751471) (lf 8560199067492894195748) (lf 8523751471) (lf 8523751471)) (lf 3408241))) (node (node (node (lf 918828892453732493) (lf 6641539521041959993372) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 64324987297813) (lf 9371927891819419615318) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327672045651) (lf 8560027917512914272268) (lf 64327672045651) (lf 64327672045651)) (lf 9445854497302006923448)) (node (node (lf 819742003801768070) (lf 8043681228427855724584) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 12550824091) (lf 1157533965415399438) (lf 12550824091) (lf 12550824091)) (node (lf 9224371956382669815962) (lf 945840589646282772) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3318163)) (node (node (lf 29140078370853) (lf 9297978767246163886132) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459212463857270853) (lf 1157536166049300518) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 15503777959) (lf 7305649328194964455450) (lf 15503777959) (lf 15503777959)) (lf 3178821)) (node (node (lf 11879686285) (lf 9298122885732774887482) (lf 11879686285) (lf 11879686285)) (node (lf 1062963875027697804) (lf 639585915219591176) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1153054011597586608) (lf 9224471005331995918372) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 3473785)))) (node (node (node (node (lf 565261) (lf 981891932693938220) (lf 565261) (lf 565261)) (node (lf 11745419407) (lf 9150666034429723279432) (lf 11745419407) (lf 11745419407)) (node (lf 999913480378728590) (lf 8560027915313891016712) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1675405039931916340) (lf 7748524321546269409330) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 927837191354318991) (lf 9371927859933582409756) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11437512784544570728486) (lf 141303082745889) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16577667287) (lf 8707773006888699510796) (lf 16577667287) (lf 16577667287)) (lf 1144052860663513306)) (node (node (lf 1270064576834273307) (lf 9371765739143089799212) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 16980091037) (lf 111061479538708) (lf 16980091037) (lf 16980091037)) (node (lf 6376087583) (lf 945847186716147732) (lf 6376087583) (lf 6376087583)) (lf 3277083)) (node (node (lf 127005875364007) (lf 9298239976024551850036) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 111059332055108) (lf 40136939708425) (lf 40136939708425)) (node (lf 893035) (lf 7748380198661611896868) (lf 893035) (lf 893035)) (lf 3342675))) (node (node (node (lf 22541666230281) (lf 1135023667417153620) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686377) (lf 9298276018015710412876) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 8707773004689676255240) (lf 16174948557) (lf 16174948557)) (node (lf 1684415537923153974) (lf 1062960569982206020) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 7674638256168252833928) (lf 9371864810638310735902) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1515577) (lf 1157562552315494408) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 6125057700878335901710) (lf 14564384969) (lf 14564384969)) (lf 9445872513899808129212)) (node (node (lf 85837127663781805736280076) (lf 9371765740242601426990) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325167) (lf 1157516374034399258) (lf 17114325167) (lf 17114325167)) (node (lf 778333) (lf 127550328700948) (lf 778333) (lf 778333)) (lf 3227943)) (node (node (lf 101716168335525) (lf 9371873831031705026614) (lf 101716168335525) (lf 101716168335525)) (node (lf 1044953874766045320) (lf 1157562556476244038) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 13429788191944845393964) (lf 1044925280483311652) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3309923))) (node (node (node (lf 1155085) (lf 9150512881256066826256) (lf 1155085) (lf 1155085)) (node (lf 133603213598867) (lf 9372062995410194464846) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410953375891) (lf 1098955282677137420) (lf 120410953375891) (lf 120410953375891)) (node (lf 2039929) (lf 9002956972751445442630) (lf 2039929) (lf 2039929))) (node (node (lf 12282224793) (lf 9150368779262130241576) (lf 12282224793) (lf 12282224793)) (node (lf 9150418326558640242840) (lf 1157552656979132428) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 121510733373595) (lf 891790796243107854) (lf 121510733373595) (lf 121510733373595)) (lf 1056895)) (node (node (lf 12819095695) (lf 9371900848231422787630) (lf 12819095695) (lf 12819095695)) (node (lf 2105529) (lf 1157533966891794468) (lf 2105529) (lf 2105529)) (node (lf 1712289) (lf 1107996566926999572) (lf 1712289) (lf 1712289)) (lf 3326259)) (node (node (lf 8560118005452542083208) (lf 8043699252721969889338) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 42336231399437) (lf 1157559260491448428) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523472943) (lf 9224281854147646013476) (lf 8523472943) (lf 8523472943)) (lf 3539313))) (node (node (node (lf 25840603766799) (lf 8855220867485170778140) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973740197) (lf 9298276023513268551766) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 747674508521160716) (lf 64327135043605) (lf 64327135043605)) (lf 69827377979483)) (node (node (lf 963870386419859590) (lf 8043708250025619996712) (lf 963870386419859590) (lf 963870386419859590)) (node (lf 9224227824150620029082) (lf 1157554856136638478) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241820749) (lf 1107970178647539732) (lf 6241820749) (lf 6241820749)) (lf 3482023)) (node (node (lf 98967590600869) (lf 8855337974269622157364) (lf 98967590600869) (lf 98967590600869)) (node (lf 179225630408775) (lf 1157559255793827878) (lf 179225630408775) (lf 179225630408775)) (node (lf 66528037642281) (lf 747682205102555162) (lf 66528037642281) (lf 66528037642281)) (lf 3260743)) (node (node (lf 15906218149) (lf 9298140900131284402234) (lf 15906218149) (lf 15906218149)) (node (lf 1695823) (lf 693629111150739464) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 909818389160558630) (lf 16846332147) (lf 16846332147)) (lf 3195259)))) (node (node (node (node (lf 9597689991) (lf 981891933230809140) (lf 9597689991) (lf 9597689991)) (node (lf 7583703085) (lf 9372081006510169096264) (lf 7583703085) (lf 7583703085)) (node (lf 5436465225) (lf 747672309497905160) (lf 5436465225) (lf 5436465225)) (node (lf 136905641074869) (lf 8560235103986494619698) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 26939175854093) (lf 9372062967922403770396) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802102669479) (lf 141296371138568) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650899) (lf 9224416948942327840780) (lf 16577650899) (lf 16577650899)) (lf 1144052310303523002)) (node (node (lf 102814874558611) (lf 7896134299634698403884) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309039) (lf 141302814277652) (lf 4228309039) (lf 4228309039)) (node (lf 8523604047) (lf 1107976775717404692) (lf 8523604047) (lf 8523604047)) (lf 3440925)) (node (node (lf 1035927981128999046) (lf 9372080995515052818484) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 99135754527527676485877768) (lf 141302814277700) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 876619) (lf 801730898189238308) (lf 876619) (lf 876619)) (lf 3539287))) (node (node (node (lf 110510650499207) (lf 1117024662070427760) (lf 110510650499207) (lf 110510650499207)) (node (lf 32439284441139) (lf 8855401038958056620110) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948497) (lf 6051171644292049518604) (lf 16174948497) (lf 16174948497)) (node (lf 140204444672215) (lf 1044950569250865220) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12013756563) (lf 9371873817837565493278) (lf 12013756563) (lf 12013756563)) (node (lf 8120639529) (lf 1157509776025010188) (lf 8120639529) (lf 8120639529)) (node (lf 16711885013) (lf 7453223274187839537166) (lf 16711885013) (lf 16711885013)) (lf 69827243728991)) (node (node (lf 990895282853224602) (lf 9150485876150976970798) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 96718788214909369626001440) (lf 1157536165243994138) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 106390194915959185433296928) (lf 137447141310484) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408169)) (node (node (lf 128104984289447) (lf 9371909859828724056118) (lf 128104984289447) (lf 128104984289447)) (node (lf 1486246157188956235) (lf 1157559258209747018) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 138554573168812) (lf 1125990074983940132) (lf 138554573168812) (lf 138554573168812)) (lf 3228009))) (node (node (node (lf 42334217805837) (lf 9298275985030361579536) (lf 42334217805837) (lf 42334217805837)) (node (lf 1089973376486105234) (lf 9150666041026793046100) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 8043744303020015894674) (lf 693631312992616460) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 113643749955257345633878072) (lf 9224317903835385970762) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14429905049) (lf 9150404808059149271080) (lf 14429905049) (lf 14429905049)) (node (lf 34638576115739) (lf 1157562552583929868) (lf 34638576115739) (lf 34638576115739)) (node (lf 120410684874907) (lf 1125977980356034574) (lf 120410684874907) (lf 120410684874907)) (lf 2105599)) (node (node (lf 270365) (lf 9150666020136072118318) (lf 270365) (lf 270365)) (node (lf 9445588753034933305504) (lf 1157554857613033508) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1892547) (lf 1108000964973576212) (lf 1892547) (lf 1892547)) (lf 3359031)) (node (node (lf 12483674284) (lf 8043708259921224646714) (lf 12483674284) (lf 12483674284)) (node (lf 114912724082829) (lf 1157562559563251828) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648386739964330030) (lf 9076743930354720194596) (lf 1648386739964330030) (lf 1648386739964330030)) (lf 3211639))) (node (node (node (lf 1216014783430656015) (lf 9371756723147742019612) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 134702322573477) (lf 9298239996915272777818) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269854716114) (lf 801717704049704972) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 68727731871803)) (node (node (lf 84628054252200188107194376) (lf 9371873823335123632168) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094009373) (lf 88521021014036) (lf 4094009373) (lf 4094009373)) (node (lf 14832853205) (lf 90164517175316) (lf 14832853205) (lf 14832853205)) (lf 3211535)) (node (node (lf 1368103) (lf 7822347327737772490804) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 97865192472626) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621361844068098088) (lf 1044919782925172762) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3162443)) (node (node (lf 130304007577741) (lf 9372026955618059157562) (lf 130304007577741) (lf 130304007577741)) (node (lf 43435743043599) (lf 909801896485748744) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 8707773021182350671910) (lf 16577880275) (lf 16577880275)) (lf 3309947))))) (node (node (node (node (node (lf 13020315782) (lf 3473789) (lf 13020315782) (lf 13020315782)) (node (lf 3288719399) (lf 9150512912042392404040) (lf 3288719399) (lf 3288719399)) (node (lf 114912858300615) (lf 1125974681820758024) (lf 114912858300615) (lf 114912858300615)) (node (lf 9224480056519836713138) (lf 909824986230325298) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 113811198713999) (lf 8855355975473992138780) (lf 113811198713999) (lf 113811198713999)) (node (lf 1098981675520925874) (lf 9298276037806919712880) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 65427317907539) (lf 945832893065232396) (lf 65427317907539) (lf 65427317907539)) (lf 13946306041455445885018)) (node (node (lf 1269787) (lf 9150566937645734903848) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 141298384551956) (lf 12685107357) (lf 12685107357)) (node (lf 16980353237) (lf 1062939679260966932) (lf 16980353237) (lf 16980353237)) (lf 3440913)) (node (node (lf 161631833538599) (lf 9298113875234985246772) (lf 161631833538599) (lf 161631833538599)) (node (lf 127007486173319) (lf 1157552659529269298) (lf 127007486173319) (lf 127007486173319)) (node (lf 136905372803273) (lf 7453376403172240179226) (lf 136905372803273) (lf 136905372803273)) (lf 3342667))) (node (node (node (lf 11208351879) (lf 954875284275494988) (lf 11208351879) (lf 11208351879)) (node (lf 11879702697) (lf 9298122895628379537484) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 9224173752363426136072) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982617780) (lf 9003074055346641010738) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 82209907429036952849055752) (lf 6862999530218191224862) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135801968418983) (lf 1157533965012746248) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401673) (lf 78069889138702) (lf 5973401673) (lf 5973401673)) (lf 114852675792889672658288700)) (node (node (lf 120409073868947) (lf 9372062976718496792620) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325103) (lf 135247849332756) (lf 12819325103) (lf 12819325103)) (node (lf 14967070879) (lf 945853783786012692) (lf 14967070879) (lf 14967070879)) (lf 3522847)) (node (node (lf 57727649128487) (lf 9150485880549023481910) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035209) (lf 141304022384708) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727060930637) (lf 8707664933691781955620) (lf 68727060930637) (lf 68727060930637)) (lf 3490145))) (node (node (node (lf 110512261177481) (lf 8855220860888101011472) (lf 110512261177481) (lf 110512261177481)) (node (lf 102816619602099) (lf 9150566958536455831630) (lf 102816619602099) (lf 102816619602099)) (node (lf 185823505580115) (lf 801717702841499660) (lf 185823505580115) (lf 185823505580115)) (node (lf 135805189939383) (lf 1126027458379579460) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 46732801155093) (lf 9372026940224896368670) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622839) (lf 801729253753634828) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 9224110705267177717774) (lf 1794139) (lf 1794139)) (lf 140204578889951)) (node (node (lf 10551960966121102983182) (lf 7822347324439237607470) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 2105535) (lf 1157560354500165658) (lf 2105535) (lf 2105535)) (node (lf 1810649) (lf 1098987168514752532) (lf 1810649) (lf 1810649)) (lf 3375405)) (node (node (lf 101716168319113) (lf 9150666024534118629430) (lf 101716168319113) (lf 101716168319113)) (node (lf 119860459299010) (lf 1157559258746617938) (lf 119860459299010) (lf 119860459299010)) (node (lf 7584178255) (lf 9076689887159191650340) (lf 7584178255) (lf 7584178255)) (lf 3260783))) (node (node (node (lf 94568470151309) (lf 9371864807339775852568) (lf 94568470151309) (lf 94568470151309)) (node (lf 29140480991253) (lf 9372081013107238862932) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369477) (lf 7305649320498383061004) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641107641) (lf 9003074072938827055186) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14429708423) (lf 9150422822457658785832) (lf 14429708423) (lf 14429708423)) (node (lf 12819325107) (lf 1157516373229092878) (lf 12819325107) (lf 12819325107)) (node (lf 9224371956933029675162) (lf 84666958954516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3219847)) (node (node (lf 1319065) (lf 7527091336166825705524) (lf 1319065) (lf 1319065)) (node (lf 5167980613) (lf 1157522971909570598) (lf 5167980613) (lf 5167980613)) (node (lf 15638257831) (lf 1126029657402867732) (lf 15638257831) (lf 15638257831)) (lf 3440961)) (node (node (lf 1417261) (lf 8043744288718243676218) (lf 1417261) (lf 1417261)) (node (lf 130306960629901) (lf 630578719186059272) (lf 130306960629901) (lf 130306960629901)) (node (lf 111225898279994892218925104) (lf 9076861023945032040484) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3408249)))) (node (node (node (node (lf 565257) (lf 981891930814890000) (lf 565257) (lf 565257)) (node (lf 11879702671) (lf 9150548940839411433544) (lf 11879702671) (lf 11879702671)) (node (lf 122609439694991) (lf 7305649318299359805448) (lf 122609439694991) (lf 122609439694991)) (node (lf 66528305913909) (lf 1107983372787417138) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 783713206245908614) (lf 8855419025868775440412) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1499191) (lf 141296773898254) (lf 1499191) (lf 1499191)) (node (lf 14564384979) (lf 1107962482066489356) (lf 14564384979) (lf 14564384979)) (lf 139105067032763)) (node (node (lf 50031738740763) (lf 9298275998224501112872) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091061) (lf 17247535124) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 801731996492808212) (lf 16980353181) (lf 16980353181)) (lf 3424537)) (node (node (lf 127005875314855) (lf 9150566944242804670516) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466157489704943750) (lf 1157562555134066738) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080992019110232232) (lf 747687702660694052) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3227987))) (node (node (node (lf 13356032135) (lf 1135020368882270286) (lf 13356032135) (lf 13356032135)) (node (lf 11879686289) (lf 9150666036628746534988) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 1044909887320522760) (lf 16174948559) (lf 16174948559)) (node (lf 66528440148023) (lf 1126008766681628740) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 114908697043081) (lf 7600959365160463040542) (lf 114908697043081) (lf 114908697043081)) (node (lf 16577454263) (lf 1157554855733985288) (lf 16577454263) (lf 16577454263)) (node (lf 8120901705) (lf 1125977980355641358) (lf 8120901705) (lf 8120901705)) (lf 139104127525053)) (node (node (lf 981886983952621714) (lf 7600878309163263246382) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819292319) (lf 137449758998548) (lf 12819292319) (lf 12819292319)) (node (lf 17114587343) (lf 108856349327380) (lf 17114587343) (lf 17114587343)) (lf 3326245)) (node (node (lf 57727649128457) (lf 8043708257722201391158) (lf 57727649128457) (lf 57727649128457)) (node (lf 1044949476249747592) (lf 1157554859894734918) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13429788193594314408012) (lf 891802890871013412) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3195235))) (node (node (node (lf 900812294115631238) (lf 9371864802941729341456) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 133602810945683) (lf 9298239990318203011150) (lf 133602810945683) (lf 133602810945683)) (node (lf 133605361361107) (lf 945832893064839180) (lf 133605361361107) (lf 133605361361107)) (node (lf 9150697582724241866934) (lf 7748542346939895201862) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10671562899) (lf 7600842277067709333544) (lf 10671562899) (lf 10671562899)) (node (lf 12416524441) (lf 1157533965281181708) (lf 12416524441) (lf 12416524441)) (node (lf 67626072694811) (lf 7453286324582622838798) (lf 67626072694811) (lf 67626072694811)) (lf 1153061709118423230)) (node (node (lf 10671579279) (lf 9150512897748741242926) (lf 10671579279) (lf 10671579279)) (node (lf 2105533) (lf 90170758561828) (lf 2105533) (lf 2105533)) (node (lf 1777873) (lf 1044946171204288532) (lf 1777873) (lf 1777873)) (lf 3195187)) (node (node (lf 6789194545579406164104) (lf 9372080996614564446262) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928820162635) (lf 1157559260223012968) (lf 59928820162635) (lf 59928820162635)) (node (lf 7583948847) (lf 8707773020082839044132) (lf 7583948847) (lf 7583948847)) (lf 3441009))) (node (node (node (lf 112161730035853) (lf 9371657643955939688476) (lf 112161730035853) (lf 112161730035853)) (node (lf 93091568025198314593337380) (lf 9150666042126304673878) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135158341) (lf 8707601870102859120652) (lf 64327135158341) (lf 64327135158341)) (lf 9445854496202495295672)) (node (node (lf 963857191877623942) (lf 9371846801737359360040) (lf 963857191877623942) (lf 963857191877623942)) (node (lf 16845856947) (lf 1157536164438687758) (lf 16845856947) (lf 16845856947)) (node (lf 6241869909) (lf 1044919782924828692) (lf 6241869909) (lf 6241869909)) (lf 3350935)) (node (node (lf 3557105701) (lf 9371765743541136310324) (lf 3557105701) (lf 3557105701)) (node (lf 1630279) (lf 1157540564095877158) (lf 1630279) (lf 1630279)) (node (lf 1108013067185733798) (lf 7453223280784909303834) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3293509)) (node (node (lf 15906250925) (lf 9371909862027747311674) (lf 15906250925) (lf 15906250925)) (node (lf 8707854109071898132620) (lf 6051171642093026263048) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1153054011597390000) (lf 9224480012531250675748) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3506553)))) (node (node (node (node (lf 303125) (lf 981891932828155950) (lf 303125) (lf 303125)) (node (lf 12819226767) (lf 9298239987019668127816) (lf 12819226767) (lf 12819226767)) (node (lf 999913480378695822) (lf 8707601867903835865096) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1675407238955171892) (lf 9002902918560800620594) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 927837191354310790) (lf 9298239962830412316700) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 101717107957927) (lf 141304022384673) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967038163) (lf 9224281840953506480140) (lf 14967038163) (lf 14967038163)) (lf 1144052860663513274)) (node (node (lf 1270064576834289691) (lf 7600977387255553949740) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228341815) (lf 115459526115348) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 1044926379994693652) (lf 6376054863) (lf 6376054863)) (lf 3293467)) (node (node (lf 819750800968704134) (lf 9372026952319524274228) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 57729259986953) (lf 141300800766020) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255283307) (lf 8560036937906308562980) (lf 8255283307) (lf 8255283307)) (lf 3391829))) (node (node (node (lf 40133852274697) (lf 981902379597906006) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686353) (lf 9372062994310682837068) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 9224281838754483224584) (lf 14027432081) (lf 14027432081)) (node (lf 1684412239320891446) (lf 1098989367538040900) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1269907) (lf 7896134291938117009438) (lf 1269907) (lf 1269907)) (node (lf 3825655861) (lf 1157503178955145228) (lf 3825655861) (lf 3825655861)) (node (lf 16711885015) (lf 6567779558648170446862) (lf 16711885015) (lf 16711885015)) (lf 9445872510601273245884)) (node (node (lf 85837127663781805736230924) (lf 7600896323561772761134) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325151) (lf 1157522971104264218) (lf 17114325151) (lf 17114325151)) (node (lf 778329) (lf 129749620391956) (lf 778329) (lf 778329)) (lf 3260711)) (node (node (lf 92919941079177) (lf 9150539923744552026166) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 1157540566511796298) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 1062939679261229092) (lf 139104396091565) (lf 139104396091565)) (lf 3342691))) (node (node (node (lf 24740957921293) (lf 9371873810140984098832) (lf 24740957921293) (lf 24740957921293)) (node (lf 837769598330101906) (lf 9372081009808703979598) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 133605092909203) (lf 1107962482066096140) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528440393833) (lf 9076743949046417866822) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429708441) (lf 9371729708147047514152) (lf 14429708441) (lf 14429708441)) (node (lf 1531963) (lf 1157554856002420748) (lf 1531963) (lf 1531963)) (node (lf 138003676356811) (lf 945833992576860174) (lf 138003676356811) (lf 138003676356811)) (lf 1056893)) (node (node (lf 14966579343) (lf 8855401021365870575662) (lf 14966579343) (lf 14966579343)) (node (lf 1450145) (lf 1157536165915082788) (lf 1450145) (lf 1450145)) (node (lf 9445732885817342951584) (lf 1126010965704917012) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3391797)) (node (node (lf 8560118009301034123400) (lf 9298077849736501100602) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928551710733) (lf 1157560360003092588) (lf 59928551710733) (lf 59928551710733)) (node (lf 1648386740367212622) (lf 8560235096289913225252) (lf 1648386740367212622) (lf 1648386740367212622)) (lf 3178869))) (node (node (node (lf 43432789811215) (lf 6862999529118679597084) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702591025331) (lf 9372062999808240975958) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400518164) (lf 7453232280287582666764) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 69827377979451)) (node (node (lf 963870386419810438) (lf 8855364989270316662824) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 4094124085) (lf 1157559254183215118) (lf 4094124085) (lf 4094124085)) (node (lf 8389369941) (lf 1125984577425457172) (lf 8389369941) (lf 8389369941)) (lf 3514795)) (node (node (lf 11544101029) (lf 8855355988668131672116) (lf 11544101029) (lf 11544101029)) (node (lf 179226167279687) (lf 1157560355305472038) (lf 179226167279687) (lf 179226167279687)) (node (lf 62129453998121) (lf 7305658335394219212826) (lf 62129453998121) (lf 62129453998121)) (lf 3293511)) (node (node (lf 12684992653) (lf 9371927876426256826426) (lf 12684992653) (lf 12684992653)) (node (lf 5436465227) (lf 738665108095533064) (lf 5436465227) (lf 5436465227)) (node (lf 16443662547) (lf 945847186716393510) (lf 16443662547) (lf 16443662547)) (lf 3219847)))) (node (node (node (node (lf 1122439) (lf 963877534855512118) (lf 1122439) (lf 1122439)) (node (lf 3288670225) (lf 9298086866831360507980) (lf 3288670225) (lf 3288670225)) (node (lf 7583965263) (lf 8707610875103090622472) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982863572) (lf 8707809056576439468082) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 44531361898509) (lf 9372080982320913285148) (lf 44531361898509) (lf 44531361898509)) (node (lf 16577405111) (lf 738665108095639560) (lf 16577405111) (lf 16577405111)) (node (lf 16577716439) (lf 9076861010750892507148) (lf 16577716439) (lf 16577716439)) (lf 2072701)) (node (node (lf 120407060603027) (lf 8855419034664868462636) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228309023) (lf 129753177489428) (lf 4228309023) (lf 4228309023)) (node (lf 8523603999) (lf 1125991174495322132) (lf 8523603999) (lf 8523603999)) (lf 3490077)) (node (node (lf 1035927981531652230) (lf 8043618185729653817398) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99135754527527676485861384) (lf 141303082745924) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8255266891) (lf 7305712384087305895972) (lf 8255266891) (lf 8255266891)) (lf 3318163))) (node (node (node (lf 92919001325703) (lf 1135039060579942512) (lf 92919001325703) (lf 92919001325703)) (node (lf 1378133375436881971) (lf 9150548944137946316878) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1728595) (lf 639588117464072204) (lf 1728595) (lf 1728595)) (node (lf 140204444672183) (lf 1062964968028782660) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14161240211) (lf 8855419026968287068190) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 738678858970333196) (lf 8120639513) (lf 8120639513)) (node (lf 14564368537) (lf 7748371179367729233934) (lf 14564368537) (lf 14564368537)) (lf 69827243728959)) (node (node (lf 8117414157133615939724) (lf 7600977388355065577518) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564861) (lf 1157540563290570778) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 909835981346619412) (lf 1827037) (lf 1827037)) (lf 3424553)) (node (node (lf 101716168335497) (lf 8855419040162426601526) (lf 101716168335497) (lf 101716168335497)) (node (lf 1486246157188972619) (lf 1157560357721391178) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 131957301805228) (lf 7453376408669798318116) (lf 131957301805228) (lf 131957301805228)) (lf 3178861))) (node (node (node (lf 95118293082253) (lf 9372062961325334003728) (lf 95118293082253) (lf 95118293082253)) (node (lf 1089973376620322962) (lf 9298239993616737894484) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8929188018558074372242) (lf 8707556834106585333772) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775554793) (lf 9224434997425697816650) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282224787) (lf 9371765736944066543656) (lf 12282224787) (lf 12282224787)) (node (lf 67623924949019) (lf 88520215658510) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003407855771) (lf 9224480000436622770190) (lf 138003407855771) (lf 138003407855771)) (lf 2105597)) (node (node (lf 270361) (lf 9372026949020989390894) (lf 270361) (lf 270361)) (node (lf 1630403) (lf 1157559255659610148) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1099005860212703252) (lf 1990851) (lf 1990851)) (lf 3506487)) (node (node (lf 12483674284) (lf 9150512904345811009594) (lf 12483674284) (lf 12483674284)) (node (lf 130306960629963) (lf 1157562559697469558) (lf 130306960629963) (lf 130306960629963)) (node (lf 1974385) (lf 9224317882944665042980) (lf 1974385) (lf 1974385)) (lf 3252619))) (node (node (node (lf 1216014783430770703) (lf 7896026204447548293148) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 134702591025317) (lf 9372026973210245202010) (lf 134702591025317) (lf 134702591025317)) (node (lf 134154915848402) (lf 7748434228663000907788) (lf 134154915848402) (lf 134154915848402)) (lf 69827243630683)) (node (node (lf 12416393353) (lf 8855401018067335692328) (lf 12416393353) (lf 12416393353)) (node (lf 8389107757) (lf 141297579147284) (lf 8389107757) (lf 8389107757)) (node (lf 14832853197) (lf 891802890870751252) (lf 14832853197) (lf 14832853197)) (lf 3244303)) (node (node (lf 30239724216359) (lf 8855364995867386429492) (lf 30239724216359) (lf 30239724216359)) (node (lf 113812943986823) (lf 141299190104114) (lf 113812943986823) (lf 113812943986823)) (node (lf 1621357445551554600) (lf 1062934181703090202) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3195211)) (node (node (lf 130303739076749) (lf 9372080998813587701818) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 945830694041583624) (lf 6375989323) (lf 6375989323)) (node (lf 16577880243) (lf 9224281855247157641254) (lf 16577880243) (lf 16577880243)) (lf 3342715))))))
set_option maxRecDepth 524288 in
private def p31953 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b1c57b8eaf0ac606140d08ed11d293abe0be86e30dba0d541a382b317b612245d8840d1dee18ac4e489b50b8e1562529c6e10dba0a3c149864d17b526562ad86e10dbe1b743c687930dce1bb43b88753048a090c147829304c218845ed85690ac619345d88bcf090a0ddc1c98ba092c31214224492789123b9a492c3b310bf007c003485d8c1a182c31ac2431dca111a2e4c79f0f25016e2a5854509ca0b5c11d834f068e18d430484c702fa1b8c37086df0dba0d641aa885d0ea21d4c37586ed0f661e4c223846f0ab21654492896115122a342e385c90c2229544b1899b0782076c10c8087050a16ec51b8eaf124e217c02d8ad692c3249430486df0dba0d541a7860f0c160a1c4ce49258b2a182437186df06aa0d3c2e285d1124a183c30582871329249637186e10dbe29341e085bb173d21761a382d70a96151427284c702fa1b8c37086df0dba0d641218ebf1dd63c047818a87151a17342e5896114a6076c10c8087078216f4492885d146a016c2d58ad71d5e2d72781c60f1dfd3bf677e85589e03184477fc559088e3bf63d98efb8f921e42775c2610dc61b8436f86dd0b2a3bec77e85c91dfe3bac4b14eff8c121b7c36e85510a96183c306847d14cd3bf637186e10dbe1b74544860d15153bee2ca86090dc61b7c2a8854b0b8a174c77d860f0c1a11f452f4efb84c21b8c37086df12ba3bae0ed85bd02f62d7231ac55b0dc61b8436f86dd0c6a15a42b18bab17863bac147864d090a3bbc3b886e70e9e1ebc75f855916b216545e28ef583ea16f2777c37707262e62775c6e30dbe0914756874f0b2a1b9c5e287330b7a07d40c281a516b118d611d817d0dc61b841aa834705662f2414982450e9e1d4437386eb0e661dc43ee87b31dbe2f0c32b86351dde271a76fc6e30dc21b742b28bab030a061c0d0859307220dd42e785d513912b6e49f823b0a961514272817d0dc61b8436f86dd06aa0d1c77585f50bf61a4c1598adb17922f1c1498edf17563bd477b86571786162c2c683910342061439987390dce1bb43a7877704820ddc306862b139d3bd614986e30dbe0f042dd8ef517893b7e0be834706c20d6476f840d1df308640f24edf97920a4c0be823b068e0d541598edf17323bdc32b8bc3074a003c5554ef78dc61b8436e89cd138e172c4d94edf805a0e2a56dc54b0a8a139437186df15b63b7c77a8bd50b760f8c5d0801515b13bd62ca85590f5e1b9c0f287331de93b7e56d817d04760d1c1aa82b3098e3b7c375873703ca3bd610281869dbf1b8436f87510f22090476f84469de70604778c5590e661fdc3d74adb898e0a4c5ed81e315b61bac3c88eed088d2b6e3d985590b2a2f5c0fd8adb002a2e92777c5c50ab13bb62398b2c9dd724fc2a5854509ca3ba61b085609dcf11241228ee58f261e7c3a94ee397323b3600d8b589d8f08240c3493f86c6180449f85609d8306940c24eb585263ab62ac8eb50489259e37086dd093a192249fc6df0dba180434b84db05de131c371893f170616744b38b891d5a16ea4b3cb83098e3af41e98b7e88a31144003493f8c02136c36f86dd0d2e0bbc49f84c71d8e0b5c2ca8ee312ce180426d86df0dba1a5c17784c71d8e0b5c7668ec09dbf183c30889ca9d9b098416b8179034206144b6c7330dce1d3c1224969818e2c924b3c60109b61b7c36e869705de24fc2638ec70b42152c2a9817d05ae3b0476683ef069e16541b18355068e3b7c1438ee312ce0acc32380bb08bd259e37186df12ce25a42d3896c9dc70a3c1498ee3165a3ae45ed4ee38c021b8436e849d0c993b861eb8ebc9dbf24fc76ec5510a96120a768c28702f124fe2638ec70b420b5c7608ecd06c61b8436f861f0c42112c22882611da224fa76dc1871db339c43a7493f85ae05dc0ed8007004a154c2a284151db624fc1498ed89db71b8436e864d051e3b6611f874f0dce1ccc0c3820915d600645704ed184c206840b98ed103c13b5e1208ed58e9e1b9c3998184927f16842a5855307de2efc57c8adb080208241eb893e9da30b5c10281830e661b9c3a782429d9b154c2a583e91d5d3b062ca8ec11d9a3b0c7688bdb1da70a4c1224ed1977a05f437185530a8a0d641aa85690ac610445d881d11d2a2f3c1fd85e111ed3b3e3d985589d9b15643d986eb0ea23ae475f8b029d8f1b8c36f8ec7177616f40fa81fb16ae004c5684ecb8fe61ca2763c2d70dc61b7c2ce8e99079616ec7638eaf1d932b5c1ea8b9e9d5f152c1ad834f03e63aba763cb5d1d822f54762cebf1d873ad42ac4ec18dc21b7c1aa834f0506188275fc26904853af62cc8e989d7739cc3c04eb984d63ade2ac82431d6b1ecc759c7c90ea13ac6054801d01253abe09e806e9d5b0f2c74c4eab8c62258a754c62f14a93a9e37086df04fa1882752ce93077d3a8e2ac83fb0f6a3a7c1df4ea186c6158274fc79f0f093a765ab81a517713a6e1e983bc9d333a4c1de4e978052001a74acb5f034a2f3a749ce7d0f013a461bc8e8f9cfe1dfa3bec77d1d1b1fcc3b644998dc21b7424c86489d1706840c04e8981723a1e01280069d0b00740034e838ab20de4740c7af1cff1fdc3b84e7d8dd239ee3d885589cf31b8436f892d129e18344a84e77949617345224e758b5616b453e4e738fbe1ec2738c7f70e6539be1fd83789cdb0fec1df4e6b83e62c2c734c0111591) (ReplayFast.packedGroup 6 0x1b8c36f8fa70b7a1b7437189c90dc227342ba88df06aa0d3c23c8faf82e60a3223cc6dd0dc2273436f89cf12de18345e385510a9611e45d089b91f5b11c45924fab80ca3e727d3c6dd0dc6272437089cd0ae626a42ba88df0ae2208c36f85530aa216f41d58fa90bf23e9a7d4c6e10dbe0d641aa85610c4215b40b981d09f4f15442a5847b0dba1b844e686e3139215d446f86df06aa0d3c3138fa582e60a0a7d1cb2d0cae2c727d0c5590eda1fcc3d64f9f8aa20d6c1aa801f02093e6636e8823000e2b6436e8f9d1f3222027cec54b06b60d3c0a04f9b828222027ccc0b7168a04cc5924f9795ee1b742a9835b06b22ac4059809b10953e561a7834700b60bd27c9c26716493e263008f889f23180c17880bd04bd3e3e2ce85589f1b0fec5da4ea78bf23a9a7c5cef1030d3e2636f86dd0d2a137c02d4f87817e001a7c2c6e30dbe16ea7c1c22d02e6073a7acc4a90db20ae418e862f067a196c7ac87669f030d7c1c74f7f88660eb27bec545082d3dee1a3854502b1047608e80069ef30c347bbc16502793dd62ff825e8f4f14f43d384769ee70c340b2811f02793dc625d847c959b2b2c566835c9edf14141f54f6d96062c041ae4f6b8bc2176a7b4c1cf03b2159c0cf4f67831608627b2c5f30c953d8e1af837f000d3d8611381dc8c9b19342ad86509ebf157c0034f5d8df21eaa7adc52702593d6637987e89eaf14f438d88050f453d560b2850d00ca04fa3d3c7a3100a1e5a37bc6f70f4e14f27a9cddf099a37527a8c8050ead3d3e260866c96cb045c5b1c78f0e271f7c3894ac18426079255fcac1157e0d723accb6316ca0d7238ec13704e61c743f587589e9b17ec2b04f4b8bea15827a4c1731e8f0c2c1424f45861608b41ae4f43960a2c1c1ae4f4186be3cfe01780069e7b002c6804f3b8ada158237ec6fd0fee1dfa79cc7810f1d1ff63cf87fc9e6f0d841e44f35879601a2799c0c11a051bfe17781e48dd31bfc374873503053cc6402871a9e5f045c38a86eb0f060efa796c8050f993cae3c78f298fbe1fe2793c1f300cd3c962ff85608f33202c3cc46ed888e1e4c30b86ed0fb51efe3f987be92cf1b943df85ae92bf3bc40c148e78f5e1562472c6e30dbe1b7452b85cd149d238637186df0dba25944af85a712891a162a58545018202f42734681899e26da33dc55306b60d6403180b08ce71b7c36e86730cf61a043428a848cff1b8c37088e711c215cc47246798bfa259a339c6df0dba19cc4fb867913fd19ce33f867313e93c8e1b18f218182001a786cf0d06e91dde3cf87769e3f060c377c73b08921bbc3ca47319d961cc278ec007003a075a78dc143022d3bae37186e11dd53c661df8e8f06e93c5e377873a9e2b1cec1bc86ef0ef13c4e3fb86fc9e233c1c5b0496d92da061a76dc2931db63b4a787c6e30dc2162c2c6839103420dd40c18f0d8eee1e7c39c4f0b87262e92784c5f50c3d3bd60a180f6938f1b8c37085770af2271a775c5770af229ba766c0bb000d26de244893f86f21124495c7710fee1e323c0c7df0f01016e36f86dd00b61a6434a855b0abe17d42fd86010c0624ac5c58b8d170a2dfc23789b71e062e2456d893e936f1eb43d986e50dd61db43c88447088a3b7c2428489078e2e041e5802d06da0e441c6492b8a96154423c834702fa0d5415982d71d9a24ac7758ef50dc21b7476982930ea21d4c37586ed0f661e4c78189b7173d3bae5ed82931dd524ae0be834706aa0acc16b86e30dbe0d3c2de8adb03b607ec142892b1e0b2e8400d8b5e92573c1436e892b05263c1e00d8ba49e0b2d4c00a8ac0925709a44b7892b0ba63ab2766cb9917920a4c7568595178a2b6c7664f038b2a156277acbd70b2a3ae45964eef88e62c2a775cb8b1da22f5276fcb83099a2cda768c5951d5939ae23e89b8936f11bc22289b70c5626e2529c46f1dfd1cbe377872e927f006c5a6405b94a6016c2a58545127e13941b084c70ac217d43018693170a2e2c5bf81e308de111c3c886eb0f6615642ca8b8903f600545644e698c061582529c6df0dba156c34b82ef00b6152c2a2893f09ca131c5298b8517161b8c36f8b0b08e6111c3c886eb0f6615642ca8b890b760f8c7344adb8dc61b7c77a4a53927e016c263855b0dbe1b84310834f170a0d54585828314a608140f081f31cd1294e2ad86df0dc2187c23284470f1a1b9c3998e6b10eb060c438c1a102ed016e2a58545127e139426386e10dbe1b7411d8adb0ab61a5c16b805b132a2f1c3108a53051e0a4c5e485690ac619345d58bc3090a21c443a87390dda1ddc7774eaf82660452438c355069e08140bf81e1050607d44388ad38bc22f12438cb3f0dc6152c1ad834f02e607cc09e8b1915a604cc4384875967e1b8c2a5835b069e060c0d081a516b204f458c817703b607d40f98bc515a61784099887494a7156c36f86e10c42098430f823b02fa1b8c2a8854506aa0d1c11f874d0e9e1b94373876d0e661dc43ee8eaf05662f245298edf090a128c5e186390c6e0e141c089b1030215d42bc89a4936317542e689b09d5f158c5e18187030a08140d281e116b207cc56980111631294e7638af108ca0d840be8355068e0acc76f856f005210341e2838907960e441b68b98932b156c11d86e10dbe0d541a789950892111c24284650c3e294c122874f0ea21b9c37587330f66)) (q (ReplayFast.packedGroup 6 0x1b7437189c90dc2273419d89a90ae612bc10386df139e154c2a58bcd0b52169c48a89ab07e601540318065109622040a282bd0576237c4b781731f251c1605c885e889b02dc42f403f8dbe1b744e786e1139a26e430586e313920cec4d48573040e154c2a58355069e1c144d583f300aa00fc4de8bd50b52245403180651096220422682bd05763e5c46f403f8a96154c10386dd0dbe273c37189c9067626a438289ab07e6015437089cd0ae6208c1ac8355069e2f342d4891500c601944258881089a0af415f82bb11be21944b7817303b200fc00380b9050526f637186e10dbe187c2ad858a8e0b169c1b28b9e8677081c36e86e1139a1b8c4e486df139e1c144d585a7067626e43058bd5173e187c2fb8bc5136b11c4590493583e601aa19dc33b006215442a983ad005a152c1ad8355020a11ec05d849b01e522ae05b80068e0b081c382833b0f4b003c5cf4705867600c410386dd0dc6272436f89cf0aa615442a585a91f722454398884b07e60ed402a80650ae2220422689b90e0a26d40a24705867600c436e86e1139a15441ad8355096224d20a2c6df0dba273c18084fb0dc62724214822302c21b844e686d306b60512226c6df0dba273c18084fb0dc62724214822302c21b844e686d306b6182c25681458cba1f9c3f486f10de61c6c38387a5026a028c29e8107028a01cc7bd88aa8677154c2a8833b0ae20ed436e86e313921b844e6833b0aea237c7d88fb70092011c432884b02be12c421487051356113436e86e313921b7c4e785a7040e2b5c02c89bc8e0b1b7437189c90dc2273419d857511be011c425804910ca3edc7d882070aa6152c38283f2937b3e7444047058dba1b8c4e484290dc22734258815f089b0154053841f8e0e1bcc38780fa8677081c36e86e1139a1b8c4e486df139e208c2a985510a96107c2d485a7122a26ac7dc8fb507e601540318065109622040b0822309f60c0419d87050de21c6c09a81371f4e11ec25484b1089a26f27dcc6dd0dc227342a8835b06aa0afc7db89349f6b1b7437089cd137212b436f89cf0c161b8c4e4841f0b4e26ac2d48915040e1b4c1ac834f0cba1fa437987071f6a2ab43988ab11096088c313861f0676156c10181730b193ed636e86e1139a26e425686df139e182c369865d0fd21bcc38386e31392107c2d389ab0b52245410385530a963ec41f9833b80aa018c42581610675107e10386dd0dc2273437189c90dbe273c3698aaf179a0e947d8841f0f9e1bcc3f48fb71f6a26e430584ad0cb93ed636e86e1139a081c5578fb7179a0e9437189c91f62107c3e786f30e7e2e7c7da84b110ca012446f801b03653ede15e82bf11be01244324fb5840e2abc5e683a50dba1b8c4e48fb1083e1f3c37987e90dc2273436985510a9619744dac6090905107e10386dd0dc6272436985530a9615142f38423083e10a44d589b510960fcc05484169f63088411188df008e212a7d7c55106b60d540824fa7820e081c36e86e1139a1b8c4e486df139e1b4c2a985510a960d6c1a78483027a1824440865d1f3204cc3f485a90b4e1bcc48a89ab0e0e0fcc031884b04460cee21480a6840f1b7437089cd0aa2152c103833b095a11ec4dc4f9b89a22eda735c2230852179a23cc2fb0d510cee10386e30dbe16ec2de86dd0a960d6c1a78e6b067622040328140867711e42d086dd0dc2273437189c90dbe273c369855106b60d5427d83010d523e64401833b057a0afc37888df10ca1f3408285e7009210944d44e6b8dba1b844e686df139e15442a586090c1639aa7ccc30109f6197435487e7100a200a103c6e30dbe16ec2de84790b421b7437089cd1392273c369854b06b60d3c10388df057a08847cc8fa70cba1f9c3f486f10de6200c3e785e70a7210a4354884b0602018c7cd4fa78dba1b844e68823095212b425889bd13721136432844d1f3e001a7ccc6df0dba1b844e689cf06aa0d3c304860d12de2b6c1464935820a2192398c55306b60d6403180b4840f1b8c36f85bd03ce11e436e88230dc20d641aa834f068e068410385f70c42158413081730506030412f82d71f26159c2b18935002e3d0c0b88731030924d61ac8355069e0d1c5a58b611f1224d43ac4f9396b6005c58e476f8f3e1dba103c6dd1f261b8c36f85bd06aa0d3c1038f979f5e25ba49ac1850b361ccc39b86e70dd61fd43f0868b0c72131c2428462840f1b7437089cd135212bc37189c9084a1b7c2dd85bd08f216844e786d306b20d1c30682fb05762f3c32e858b0ace1f9c3f48b750de21bcc40187cf0d52179c27d82070446220449a884b00ca08640408f989f271b8c36f85bd0dba1b844e689cf10460d547c98fa70b0a15843028f4912de183437186df0b7a0d641aa8adb03f63e6456c80411f2e009c0e74fa78dba208c37186df0b7a3e4c23c86e1139a273c1aa8bcf0c1a25bc7a480c11f4d3e4e2a985510bee15842c28fb088f31b7437089cd0dc6272441186df0aa615442b885750ae6237c4d484791f2617dc2de8fb19f520eaa7c9cfb10dba1b844e686df139e1b8c4e4857511be0d542de8f4912de18345c58adb0dba1b844e686df139e25bc3068f929f6718345c58f939f262d7a7d8c4790dba1b8c4e486e1139a15cc4d4857511be15c441186050182096c7d3c6e30dbe0d641aa85bd02e60764020800688f3) (ReplayFast.packedGroup 6 0xec4d481ce84e3183417d82710cba1d5c40287e681b31b8436e8a37057e0ae443380d9007d14d636e86df147207a43708a3706aa0d3c1428fb312f510960158006883f3e140f48b5d002e2c82105c6e30dc2159c0e1858c80e307a47c286e30dba28cc36f8a39069e0d64101891b0416213c0388f9d1111082e36e83591052154c1ad80b50162007400386dd1f3a22247c286e314661b7c51c834f06b207a4101891b0b522b5c5ae8355164204cc5a180bd083e2e220d1c6e10dba28dc3718a33041623c42ba842503d22d6c4148007003e00ac55681a316e1109605c86e10dba28dc3718a33041623c42ba8b8703d22d6c1aa834f163a107e1418424841707a410583590dba20a43708a370dc628cc1aa81d903a20084003841f140615cc29a80b9170d14d60f48355069e08ec14181e906b2082c1aa81d90dc21b7451b86e31466107c501857316b625ec1338b1c884b099c4bd441f9f0a0d3c1ac81e904061b7402a80310dc228dc3718a33008e0124427886702c2088c21480a709620afc20f420b83d23e1436e86e1146e1b7c51c86e314660d641aa891b0b522f342b98575140623c40ec8047109e01c4444806b1f3907a60f4817703e6082a137ce810ab107a6105805502d61b743708a370dbe28e43718a330da614d450184af084a15cc0f4891b02e625ec30682fb057619743f386f10eae09bc10e8bcf1f4e162a10ec6e10dbe15442a586210c4e17dc23d41e9843a16a417f81e90bce3cb43a445358dba14d402386eb109d14d610586dd10521b8451b86df1472154c2a8854b06b60d641aa834f0a6a1824306860b12f6288c0b9847d050e03040358007004a02ca29ac20b00aa05ac37086dd146e1b7c51c855106b60d54375884f0a6a222403784fb060205cc4bd82bb0dea030c4de46f582ba1c7229ac55306b20d6c0598073041601540b58f850dba1b7c51c86e314661b4c2a5834f00be246c10e85a905fe2a540f487470e961bec37a8721100e04f435481070a6a051c0a788b48dd7026449a820b82d63e1437086dd146e1b7c51c86e3146615442a5835b06aa0d3c10585730aea280c4788585109e1cfc0b086eb02e625ec17d814111121db4082886701861784590476d857600c402488670962030c07e82731ea21c323a0c02f03ad1bae36e86e1146e1b8c519820b0ae6280c2ba88f10b0a213c7c286df1472152c1ad834f123616a456b80570dd51cfe36e86e1146e1b8c519820b0ae6280c2ba88f10b0a213c7c286df1472152c1ad834f0c1a25ec0b9891b00e21baa2c2c55306b60d6402380b484171b742a5835b069e082c2c286eb82822222105c6eb0dba1b8451b86df147215442a5820b0c16120c511473d85e6016a105cebb0dc61b8436e8a3711e20af42c986e502d6082a375cebb0dca1b740b586e1146e1b8c2a5835b069e18240a088890b0a23c42c982bd04171b7436f8a39069e152c1ad814111120c0427d815d0aa20d54375884f041600c44e6420b8dc61b74519842904421b7c51c86d306b20d1c0d9873d0e7e1bc437988030e0e1d9c35480a5067a01cc105821911c11bae37186dd146608843708a370da6154c1ad8359016a00c402281b310ce1d0425886f50fda19722c2c6dd0b0a25ec75d8f850dbe28e43718a330aa60d6c1ac81730392246c05a8071109d1b9637186e10ace06e42c645859d763e1437086dd146e1b7c51c86e306aa0d1c130860d0b0a2f5475386211712156c2f9858d17ae06e42d1cf9916e5161637086dd0dbe28e41308ebb0dc628cc2a9835b06b20d541a385a30b0a3a9c310855b0be617dc2c6858b039206e405a82b3109e00fc0b082230ab20e4413086df0dc2189c23286dd0dc628cc51c85a912360bec51b87ad0f661b94375876d0f220db478e823d13b2076c4708f59088a2e6278ec465171a3c745c245858dba1b7c51c86e1146e0aec17d860d04c23aec0b586d31f6209bc3ab86f10fce19742578a0302f216147c94fb19d761b8436e8a370dbe28e43068f931f4f08ec1aa83470ace158c5ba8bdb1f330acc7cbc293007d3e4e37086dd146e1b7c51c860d15b23aec371858d039200245584f1d8c5e111275dcad500222c72552c7ad0ab12886254865c939f156475d83ba939b00d44de49c98e36201438649c5928a01e451049bd820a219a4d5c609051926a601380b282630d541a7828c80e304c40f385a900ae01c456b49158dc61b842c680490b15237e37186e1179e2d7c0e4859291032a9c5528393155921f606380c510f9219601d80069097009c003414586b20d5478e403f8aa2152c01f81450905208e37186e102e6164a3e6c5530a960fca19dc9b9050d081e0e48176828b1b7437189c90dc2273419d89a90ae612bc21286df139e208c36985510a960d6c1aa860911be162c2ad8621028a245410e85a905fe179c3e687cf0de21bcc40187e90d52197427d84f3057e22044e288651ee6217c082414591be1b8436f86e30676162c2ad86210ace164c30482070dba208c1ac8355069e3e0c0b980310406051443289b90505051602a86dd0dc6272437089cd067626a42b984af084a1b4c15f865d0fd21bcc0a2815f0e0e220402f884b0446029a0a2c0550dba1b8c4e486e1139a0cec4d48573095e1b7c4e786d31f3205142d3884b00c626aa4dccf9f12df02e400348df8c12))) (q (q (ReplayFast.packedGroup 6 0x1b4c0248a19084e14f428d88c7019e001a050c0d301b624d204ec7650e461c3436f86dd0dc62a2c180815d035e1b8454486d30aa60d6c1ac82bb05f621a43798537095229cc06b80dd118e00fc18f833d029a01cc058885b01421b8c36e8339013a053406b88c681431b7437186e115121bcc2578a19095229cc29b870d05f621a415d87650e461b7c545830102ba06bc36980d701ba231c01f831f067a053410f80a1121a012454c46f38dba1b8c3708a890e1a0bec43482bb0dbe2a2c30687e710821b4c32c8f9f062e001a353c043008a107a04fc7a30e461b7c36e86e3151613ec0ae81af0dc22a24369855306b60d64317803f01aa231c28d853d028e01cc04f80b110b50c5e36e86e10dc62a2406980d114e618bc01f42fb8576057425880c301f106be36f86dd0dc62a2c3708a8900aa246c434815f09620afc0d789970de61b743718317118e25ec48d886902be21042a5835b069e04f4083811d05f6001c4fe8801023e0c6437d8a7f0e4214540a442fb8dbe1b743718a8b0dc22a240d789970c1a0bec4bd88410da6047400389fd023e29fc279867d0d4d06be0d786dd0dc625ec420896e90fb3e8c592484f8dc21b742b582a70bfe192a0d7c1af06aa0d3c14187e583e605da10dc15f109d06be0d78355069e0a0c37281b702e6086a3b3c6e10dba3d923aec5f70c3d086e36e86e3124606bc4bd88410aa615441da8a19034615b41c5838d04360bfe071800684371b7c36e86e315160bfc18b88c7035e25ec3708a89123621a415f84b102be1b4c01f819f063e1d7442d821b006e0cf407d87670fd61c3a3aec55306b60d6404380b2862f25ec36e86e3108225bc4bd86e30dba210418b80df000d0c5e01f897b0dba1b8c4208317000d1bce44c84fb018604dc4e480f8862f1b7437086e315120c5c31780e114e50c5e05b83168233152c1ad834f023204f218bc1af02fa1b7437086e31512246c43482bf09621b7c54586d30a960d6c1a7834710fa04f430488990cb213ec18087e50fce1bec378875d10060a5435383170ce20bd44fe41af92f61b8c36e88410dc22a2400380b9016e06bc46380df01c200fc539864d0c5e2d1c5bb8b8d00b63e545ef82df13f906be36f86dd0dc62a2c1a7897b1082001c05b854b06b604f444c8301123621a443e860901721b8454482bf0962057c369835906aa0d1c4de86f10e1a1d943f380fb0cba196401885710c52075c159890d007e06bc37949bd8dbe1b743718a8b069e25ec4208007016e152c1ad813d11320c0427d891b10d221f430480bb02be015436985450e36200c09a86a7021619c42738a7e90fb1b7c36e86e315161b8454485510a960d6c1aa834f017202ec05b828708fa04f44cb8a6110fa183459249a981820a1a4bdc97b004a154c1ad8359003e02ca4bdc01f0dba1b8c42d891b10d200b44bd8a19006e009454d8aa70dc61b742a98545082e1014528497b805a15442a983ac92d30d641a38f66928b057c07e80a70e1e1fac383491b9f3e24d43b0c6e30dba1b7c54586e115121b4c067891b01a6034405c80bb016e231c44c8a73007e1934254862f05720c7c5a38bc9171a042c084885d13fa19647ca87f1052a1be43b049358dc61b7442080069237152c1ad834f016e04f2478cf57026923863f787a90e2122d61c98ba509122e62440cab1072a2e82379c31f067904de180813688f3183423c41a3834622045c883971739107e37186dd083e15cc379441f8dc61b7420f8a1891130fec52a486790161c82373c6e70ee20dd2427c0fd139204da414c7f70fb9201e16f8eac900b1b8436f86dd0be619243258621090a0a3c130876d888a3b9412047578dc21b741aa8347056617cc2b484a10c91068e4408399034509c62a2855109461b741388a110e932ebc5e2848917ad09c637186df0dba28742d38a1883171b8c36f86dd031609c454545a397122f5c1aa83470b451bce2bc890c8dd72e941e98bbe883f15d4477431d8dbe1b743708a8d0dc62a2c2a98551076a28742b98037155909c62d5892883d325942e78a5683171b8c36e818a83470e545d640398dc61b842c986dd151221a44868a190af200e4556418b8b4e16b449140d981b209c4304807100aa068c2b881e90dc21b7451b86e314661b4c2a9854506b20d543a48f9f10ce057c258865d0fd21bcc383831d0dd6213c1118429014e028c0188073039e00bc0c5841713890c763a481a304e207a437186df069e0d643708355068e16342ad85670c420a0c18e8247004a3be218ec34f06aa07a413886e103461b7c371858d0ab6188414186dd146623c41108a370ae2182406c86d30e923e7c43384b10cba1fa4379876702be000451c841f0b52246c2a5835b007e097c0ed82ed128a04f418e888906020cf23a4c6dd0dbe20a400382710dc215442a587490bf203043a5c47b0c3d1d2613881e90e8f0d3c1aa828304391cfe1a7834703121c7605b853585ea079206cc1e90dba20a43708a3706aa0d3c15d82b912f600fc06c800704920a0a138c2710a6a07a436e86df147220a43708a370aa2152c1aa834f051a26e423e897b10ce288c306896884e314d411d81e90dba1b7c51c834f034615c441486e1146e1b4c2a5835b06aa181406080071f3e0a34433897b04ba12c415f82ed04e204f406188888dd7154c1ad835906aa) (ReplayFast.packedGroup 6 0x28e111842901451c8e36f86dd0dc22a3430480a11f3e21ac15f821d0ae21b4c258865d0fd21fac383815f00720d6c2a8854b069e050444f80fb10c2088c21487230eae01cc01480a3014a016401b8a391efe28723abc0390dba1b7c05085530a8a0d641a3802d0056105c10c81e88e97173c4b24723803e028207dc35b0aa60d6405a801d0161028610e87230dbe1b7437088430aa2152c07d886b122a156c050861e81f71b7c36e86e1151a12c415f87230062057c304821d0ae203ea391c21d0ae2182436f86dd0dc22a34369835b0aa20d54082886b04961c7e36e86df10d6210c1ad85510a960d3c455813d113e03140508a668df317dc2b0421d8df20d3c2a5835b043a04f436f86dd108622aa386c5f30e951be600f870c843b1be400f821c8e37154c2a883aa8df31b7436f86f904391c3636e86df0df33e7c43586f38dbe1b741ad85530aa20d641da831d143a21840d180290165087636e86df0dc22a3442180390aa6154410e83b5143a15cc76686f2843b1b7436f821d133a227c3708a8d108600e42a985510a9600c437c82bf09621c342b98575143a244c1d58047013e218402a8223085225140628a6708f6001c1aa834f01823e94033470d8dbe1b743708a8d0df212c415f8031113e057430480fb8da619743f787a90e2203ea37dc3d907e628e237cc0310dbe1b7444f815d0c121b8454680390da6154c2a8886b0df20eac0228049013e21844898055044610a42ba82bd014e1bcc384849b0f5229e43f78a208df31b7436f86e1151a00e450e8573163a00645ce46f38dbe1b742a8854b08f61a9c53346f1857a0afc489804910d50876130821c8d4f2c745ce8471178514de2f985630ac1027e04f835f115511e605e8006884f0bb412f438f8be62014232861e8497057c15f84b101f2238432e41af8f521c7a09fc5f30ac1030e0a78218813f0d7c37086df069e0d1c04f80c305ea17e4310824b000d030e1af803900b617d406185610dc61b7c2b685650b7a0e3a061c5f500b60d7c2b0856d0aca2dc42b8803900b617d437080c30a960d3c1ad813f06be1b741ac8355068e15b47d48ac51e8604cc0d7438f96e2062e2f08b7281870d7c061805b0bea3cec59a40c3957a0d1c1a7809f05ea3a9c23c409f8a960d3c1ad813f0dbe1b7423b84270186156c0f181e5071e062c5a4853703ea027c44f88950cfa22120c5c18b112a2214087886e871f0d7c1ad8f7b011a0e3c07080068a6f2af423cc0131665027e1af8477084e027c0f281e300721b742a9854b06b60d641a7834707de080c18b8f7b04321b940c582fb1685062e0c588ad021627da17dc5e11681027e2a5834f06b604fc01c86e30dbe1b7406c83c70b7614dc17d85a708f2027a29bc0390dbe1b7444f8895110a19f42d38bd8818711dc213854b069e0d6c09f835f00721b8436f86dd0aa60d641a381e303ca187c2b085690ada086418b80c31d4e07d41f785a301b2169c04f889f08f32a1408689fe8187154c7b780c288ef1b7c36e85f50d2d109e2a5854509ce17dc1af86e10dbe109a228cad5168204cc58e442788a2187a19cc685000d0c5e1af840d07910c0637c872685f72d0c56b8133164106be44e857510e5062e08681091185030e1ac834f0185036e5b88bd105262e1a01cc6e30dba152c1ad834f035e00e40a0889881873e14101409f967a0f5c55e4043956e004c57240398dbe1b743718a8b060213ec3708a890da60d541a780430de2200c01c809f0b4211e435489ab132d027e04f81af0f99027e01c81af0dc61b741ac834f01b23e1410189230316017456b40398dc61b7436f8a8b0dc22a2418080430de2200c27d86d300721684354860b14c2182476e4039835e154c2a583f300861bc401c809f0dba1b8c42085510a96007c050cecd08f5027e06c88030dbe1b743718a8b060213ec3708a890da6298430584ad0d52027c3cb871b09f6057409b83d908ed027e37186dd108203144348f9f0ec2001a04ec0b705e901c624e82a90c9900e602186f10072182437186dd013e3b7453040398dc61b7402186f1013e29842a988030e361b7c545830109f61b4c2a886a90b4201c401c809d076900e636e86e306b60d542a8810510d2030c4cb855306b206bc05a885b143200e4050817300ae248a038c6dd0dc6154c1ac835b035e02d442d86df151613ec0ae854b00e1027e36e86e30aa60d641ad81af016a216c401871b0dbe2a2c18084fb02ba1b8454486d30a96182c35485a1013e01c609b805907e601c204fc6e30dba15441ad8355018a027a050c6dd0dc6154c1ac835b035e02d442d855106aa2a6401b809f820a21a204ec6e50aa615441d685510a960d6c1aa802d020a11ec24180bb09363a9c3ab80f280871b74371815d035e1b8454486d30aa615442a5835b06b21c343f3804310d212c415f80fb01f200c406280b514c2216c01b8a19076a120c30485710cb9010e3f381af0dba1b843718a890da6154c1ad8359014229cc254809d10b602d43538043008a24342c982bd15aa2c7432d8133013d027636e86e10dc62a240508a73013a0af406d890c813b1b74371809d132e028453987e71f3e0d5436e86e10dc62a2425488410da60d3c00389b9062e0a1c304865881b70d6c1aa8551020a3e7c36e86e10dc62a2425487a30dbe2a2c27d815d1082)) (q (ReplayFast.packedGroup 6 0x3e424180578282020202ac6dd0dbe154c1ac835b006e02d4430831d0ae200e40b0803d00e61b4c38387cf0146015c7354037807a01cc36f86dd108600e41ad854b069e00dc018801d0152001c430815f02c2088c21480a5113e1c0c09e811d0232047c405810713fe232c5428721063214540a540378dbe1b7401a85510a96120c533803d10860d6c2a98355020a21ac01b889f02be03140038b0f153a00a41d68b13072a287201bc03506aa0d3c36e86df0aa2152c2418a670dc22a340f4860f133a0a1c1ad810510d6029c01e80551086154c09e80bd000e00a437983ad143a208c01b892910c2018429c41e98dba1b7c1ad83550aa2041443580350a96120c533803d10860d3c59280c5113e04f40d9c025115506c62fd869682bf00d436f86dd108615442a58355069e120c5338131019603144ce833b10d504c636f86dd006a15442a5848314ce1b845468355069e2c94587860f08de26744d48b1881fb001c00e83b2814308540f2408194ce031444f40458ad203f201ec03d008a028404083a5014f00d436f86dd06b615442a58355069e0a34082821d09062674435813116490206050803d006a1b7c36e86e1151a00e42a8854b06b20d541a7828d014e26742ba891303b207440248081090621ac098c0c714cd028601e86df0dba1b845468039143a15cc05080a7806a2f3c5ad86df0dba0d541a7874a81431b8402286e30141016657b8af30cae2be202bc0550dbe1b742a9854b0b423e741f9889f00b228e201ec16b008a00d436f86dd0dc22a3401c86e306b6154c1ac803d10c202cc02b8a1d0ae6237c0af80a18aca162a02bc0350dbe1b743708a8d00720e94023815f122615d45e7403d808a00d436f86dd0dc22a3401c835b0aa2152c1a780a1014e050444f803d074a120c0af8a67179e2c9456c80cb0aea015c4ce891302e624a201ec6df0dba0d3c2a5835b0142029c0a0889f0072026401e86e1151a210c50e804f0ae607244558450814f00c401c842904460584022836f0dbe1b743708a8d00aa029c385876b0ef604c450e8573095e0e72098c045007a00d436f86dd0dc22a3401c85510a960e942418a670262057c5e785751226012438f415f8dbe1b743708a8d006a15442a5848314ce04c41aa834f08e61c8c3078b99173a267432b8287174a18142b4849882632c94587887d08de15a407e8b18814300f401a86df0dba1b8454688430aa2152c1aa834f026202845928483161e299c237860f16322674790828681fb17f424c40a18dbe1b7402a8037143a0d6c1aa8551020a21ac01e80350a96028407e40378dba1b7c1ad83550aa2041443580350dc22a3401c803702be2ac43918a9c82631b7436f835b06aa1544082886b006a152c1a78141013603f63ab889e81372aec54e809b15c1011636f86dd01fa227c2a9835906b60114059813110c1057e2588429044605842b98037014e0e7c385876b0ef504c636e86df06b60d542a8810510d600d42a9854b075a120c50e8a67006e031454e40fd807a1b7c36e884306b6152c1a788ab0279028601a86df0dba210c1ad85510a960d541a78105027a21ac00380bf017a3dc41438a67018e2672022c6df0dba1b8454680390aa6154402285710ae60eac50e4081806a1b7c36e86e1151a0d541a7887d164a0a34581884f133a09a458540458dbe1b743708a8d06fe1bc41bf82210e36108c36e86df008a21840b0803101421ea438480a5014e03f43ea876b0e8a1f443e987ed0dc22a343698081122601240e4886b0962087432e40fd80aa00e436f86dd0da6154c2a585e703d2168437d8b90810306c40be808081431b7436f837f0e36088401886e1151a1d0c040817d0386244c15e81b0808b0dfc1108031006a1b7c36e86e1151a0d6c2a983590162011c0228055122621ac15e815f0962028427c8a670a7224a402f889f018a086c07e82f90e2226743d481310e8605ac0d945398dba1b7c51c803500721b8c0f385ab0b862f545cf8723164113e601a8edc81431b7c36e86e1151a12c402a80350aa2152c03180611252227c17e80a10437031427c821a884700c401a86df0dba1b84546803906b6154c2a8854b06b214ec29c84290846218451c80b1008e0114031806100aa244c4358929113e0af417e821b0eaf0314050471b8e360dfa3a5cb1d051a09b44ce422180721b7c36e82210446244c023886086ff0dfc5798bad03d31b7c36e85530a8a10140f44723806a1b7c36e85510a9611d4050437f8dc21b8c2c981c30103154c2a28359068e020210ec0350dbe1b743708a8d0aa2152c1aa834f051a120c4ce860f14cd07a620b8a568143120c533403d8a8a0d1c01e80210046154c1ac8081882e0864050403d805a02042a98359007a1b8c3708545068e164c20b8f6701431b7c36e8a570e9600e2040c6dd0dbe00f40d18a1c807b00f436e86df14ae1b7c36e803906b20d1c2e789650056086201ac6df0dba1b8454680390da6182410e857101423e7c435815f057e12c432e87e90fd61c1c3918055010200ec43082230852029c01b8035143a244c01e8a5712d21d2a01ec5530a8a0dfc20b403b8dc61b841ad855306b202cc01e803b0b25020639180550dbe1b743708a8d0c1202847cf886b057e08742b886d3096219743f487eb0e0e057c01c807301462184040808303d1) (ReplayFast.packedGroup 6 0x3e345e048d397be2f2c5a48bc1099a26da379c59b0d761bca465c6bb0d1521f62cf84d1077d1dee0a385530a8a0d641a38afb15ce2bb43bd85630432105c57981e505da2b8c46584c710fa0b5c2cd856315e61b8c37086dd0c9a0a3c2ac87af0f621fdc3ef87710e661fe40c381850d1608742e6837511a315e452648cb8aba1b8c36e83c915de0fec26888c39cee252a43ec48503ca0b5c2cd86e30dc2131c2ac87af0f621fdc3ef87710e661fe41bc83770d1608742e5895d0af2060a24cc6df0dba12644f3477b828e1dec57d479d8b361aec16b86f28ef72be4576855d0dba154c2a28359068e086420b81e50b361aec16b877b07922bbc1fd8a4b05da1344571477b898e1bce3458e7d0ff1051e2ae86e10dba051c3ce887d004a1dec5da859b0de6193414788ab1185231e16b8eac91872e045da88a3900e2cea379cbb50b3612143798bab176a228c59d477b804a1574455877a915b166c2ac48858b363a0a3bdc87d0ac61b8436e854b0a8a0d3c1a382f509ce2214147864d090a1dec339855d1d060fd41fd83c9176e2cf4451c4cf0e891dee1a7834705ea079410280250de2034c598877b16f20d641aa81a103a2060c56d873b17b21d8c450c59508451dee2a985510ef60ecc02580a900222b723bdc0510ef5227e37186e1142629ec2bc8904910b0d3c1a382f503ca08142a2854b09ce22143398f8b16ce201c59a4885869e0d1c17a81e5040a156c37086df06b20d5444247e98dc61b843f4489d85be2d023cec1470aa215141aa8347056621f4251879d112b00943e7479d8aa21514251886b0dba152c273879d112a22741498b7911332dbc44c8b34913b15142a584e70dba2e3c59b8b8511331aec24484cf14d922562a2854b09ce0d3c1a382f50dc61b8436f86dd0aa62f7c5bb8b8d17922d1c26782df13e227d44f989f70b96217418a899508211e761a7834705ea0794102835505661e742ad86e10dbe0d641aa834f068e00fc35d888596f22e3c0c3873b0e661d8c3fb87b70e9e0904130862117ba3c0c1348bd915b61d6243ec55d0e4521ae1a3835505662ed45d98b6b0fa22e02434c7730b361aec3eac7df0f8a17723cecbdf16ee2e345a382df12d9051e37086dd0aa615141ac834f068e2bec5768ae90fa6086420b81e50b360b5c17a814715e2191c3a284850e4f1d8432646478aba131c26583c915dd146e3718868828f041c0f28629151e15742ad86e30dc21b7421f80bf10d6191c3ea846315de04941fd821b0bce146c0a387270ed61e7424584a910e729544a7886f8b9a29322f3c6e30dba179c4a4486b8dc21b7424e864c90d325b44d8803e8fa71f4c57d4861840a25b242dc6e10dba00e453b85731421211e4d6862d147d210e37186e114de18b44dd4797883e1e5c2e687038dc61c0a420c55d1095208e2ae8e9690172e1c5d68bd101b620164938bc28cff107c37186e1073e19dc33f89f90af2274a1cfc6e30dc21b7c1cf48038dc61b7c0bf85cd121619d448248018eee0de2381c8ff1dd6283220fc6e10dba00e420f87030aee286a3f6c68b1e5611223cbc6e30dc21e5a3f5c5750aee24f23f4c95d11a615e449d47e78cea24fa3eac55d0ab6137423147d3868e0d541598ae715f22ba43e8c6bb1f2d1f3e05b814f01ed1f3637086dd007229dc2ba89028f9702dc0a7812e8f2f2564468857512ad1dee0058ab48ecb02e412f4761851e3ab23abc771075d1d2e2428e828e8b3bf422447118dc61b8438889c7134a15d44d346ef97be2e3c5e5829309121bbc0c347438c422dd2391c0251d991c865ef8edb171d1c7e5b880db0e3725b45c347118dc61b8446d88dd0ae62362387c5530aa21c141d9470b8aba0d641aa870503ad1c2677881848cbb197434146f3804a1bca32ec65d0b9a23dc526857914091c1e47b88f90ae623a2381c6e10dba107c48846fb8d761772379c0b70de3157400340c58dc21b7406246838dc61b844a7894d0ae624e232ec6e10dba107c52a45e79486173451e40c5818a179c316862b1261179e36e86e1018a00fc317895a8bab00940a780968b571dfc2ee853b8fee1f0a29cc355068e0acc06d803e8a2b3c540c344f98ae62402258c29317091266535867714d910a62ae8e8688471edc2ac43b18c621a2a1d7c48506f10e7e543890b0af2285a07ec55d0aa6154407e439d96e62f5c1498b8886ff1b7c01f899f0cea268219dc6830cfa00d218ec315149619dc524431987f62eba18ac6df0dba27744f1867513c10afe36f80d913ae19d44ea422387a62ce2110c5cb108e01dc451421d8baa173c01c421b8dc61b7445e88b90b9a22820f4ca2d145216a448c41618ab23a041ba415f8b96245c2d48a1e828324e450585cd140904c611780b0823f3a7c3e541198a4a1b4207cc52b094503164998eab12b1029e1d7854f0761029618a86b4814710cc27f8556810310ec058406182ca050202bc0f701e2007c165810480ab14fc2a183ee807b0094047403784d209b46914035869e0d542a5855106b61b7436f8843006a01544358483006e00f45338141113e032c19d899c80ab015c01ec03d00aa007436f86dd108604c40034057806a1b7c36e835b0aa2152c1a78483006e015a02ac0350dbe1b743708a8d06b6154c2a8854b06b20d3c01b80b510c205847d7886b057e12c402a87eb0e1e)))) (q (q (q (ReplayFast.packedGroup 6 0x179c3a4864716d62ec41048e788c8f236444086bb0d4200d227cc401080a2ea202bc0b9008601cc2ad835b0aa2096c12f82ed1ef6015a138c55b0dbe1b7411fc2ef0d2d0256021807306b20d1c10c8094834712245e540958aba1b8c370835906aa079437f82ed012a0a3c123856f01fa0e442c98705039d03f62a2854b09ce154c0218073082e3cdc2ad86df0dc2188407e8b6b17522ec410484011cf103f62a2854b09ce15442518043080a236444c820911bd02d637087031dd613e204ac5450a961bfc0f282ed09ce15442518043018a08245b5889916f1010e2ad86df0dba03f42b680430d2a131c04a8aed016a136c57780cf8b3a3a8a05ac0430dba156c36f869705de025457480fd0ad62be42b68aed0d2a131c16b86e115e2122422487930f3e1d4c12182610c422b841358af6812b03f42ae8027000e02ec07e821503c2009c36e855b0dbe010c34a84c70d2e0bcc17782d70ad615b42b386e106b6154c2a8854b0a8a0d641aa834f09461394067828f031e037c0688097011e02541fa81a303e605e405a8261050e014430f839108ca09c45d98b8d0c8e08fa138c6e704e22e1a373c2450ea61e7c3c98647088e2eaa323c6e70e9d09c61a7835b0a9604f43718b81166e2c2c5c28ac9171204cc24485e11115068e2a280430dba156c36f869705e6152c34a84e501fa085404a84c705de0b5c2b5856d0ace1b842a9855106aa0d3c3238283076618840d18271171a2cb45eb8bdb0b2a3ae2138c271175a20145c342718aa2151425186e30dc2107c3cb87490c56178450a40cf81fa15b42b586dd0ab61b7c0218695098e08540f080270ace1b8c37085530aa2065c0678bd117662f241388adb036e05cc5eb83b3156618842f08595072e2f6c50b8f0112e909c607e856b1e21033e07e8215004e065c2b6856b0dba156c36f80430d2e0bcc34a81e10a8a152c27285510946159c37186e106b6154c1ac80c5043a033c56d81b703e60ecc05a80930782068c42082710b9a210c3158a1490831b8c06c85cd1401033e07e856d0ad61b742ad86df00861a5c1798695042a15142a584e50aa2128c01385670aa60d641aa81d90c8e033c1d5804d010a179c0a0871d091222d45e1471d9626005c5aa464781fa08540f080270dba156c36f80430d2a1a5c1ac834f011e02540548202808703f42ae8043004e191c003404381fa15ac2b386e30dbe010a323c64701fa0d3c1a382150e39191e07e856b0ace1b8c36f864700872bec5798af90d7600e42f08af50b7a2b6c0fd80428c8f191c060884101f91a163818a0f0aea23aa323c0fd0ab6152c2a286470d0a139c17681e5032a097a323c0fd0ad615b42a8854509461b742a988e115f62bb420b8af915e2191c35d848914d9238607e802701721bc207ec55b0dbe1b7407e86970d2a0bbc179805b03161d543b187b71046136c7c78b6c9047131c4708b6e83172d9c16b855b0dc21b7c48540fd831603f42ae891b1046248a48dc0fd031615a42ae891a904703f40c585650d7600e44118af30bc22bd456d8ae500362baa214c54b0a8a0d641a384e705da0794214821892473a5c57d491b9d2e2be248bc9151f362cfa48ac4cf09962cf2484c6e10dba00e454185751211062e07e856901721f4c0c580bb0a961514489c0b709cd24362a5854509d202fc271418b862e02ec0c5437f86fe0cec486418b816e15a436e834f068e0bd40c58b7916ce2cd45bb8b6f05be1aec47dc4cf13ed062e1a7834705ea15a41aa82b30aca1b8c370818b17a62f7c5a48bcb17822e3c2668293007e27044df85cb0ae626bc1be89a28317078c2b4834706aa0acc2b286e30dbe154c2a588fb0e86243406d85e103160e72488c6e10dba1aec3178a82921b1b7c01f837f0cee270a47dc33b06fe23ec1498b4709a22efa47dcedf17091d0e37186df007229f433b89f0831716ec0a3c1fb07d503f62ad86e10dbe1b740a386970d2a0b5c17782f3098e016c5738b67166a1d0c2b188fb01fa062c26d8b6f11c2242e12182610c422dd41358b0691c3156c37086df0ea61e7c3c9844708ca187c5ba846f16d1062e5b88b6b05ae1b8c36f85530a8a10445b6859d07f60efc3bf87830fee1f243e18715022e050c470820503b6176c2de818a91f72d9c26386e10dba152c2a280bb09ca2dbc47d864d090a038422480950f222dcc3e489058b2a3b3a47dc2d7051e037c04a8ed116e51d0e21486dd0ab61b7c34b82ef05e6016c5b38b7716d61a5426382d70dc20d641aa834f068e23ec26d8b6f091211243c9879f0ea63d0c121826104d61d0a47dc54b0a8a02ec2724869898e11223bdc8fb0aee28220a3c14710d21dea07dc393173d025637186df0b7616f40fd83c103b6025c07d80949207166c3508f030d123ca43d848e191c20502480cadb03f62d5447fc013159d23e62e685cb0a2923de2f08a449007107c38885cd1006227c5b784cf1669050637186dd028123a636f86dd1482290c33a8a3a91c3025c00e81a291bf3c340c344998dbe1b7424c833b13de19d44f64869817210a23eac86906f11dce3ea877291bb1f7c3e248db899a28ea045c08b000d226636e889891871b8c36e8bbf17920fec26588c291b315142a584e70ab61b8436f8bdf179612244698f3707ea0de43b887f70f1a1114232861f17ba11bc5d348d391a6) (ReplayFast.packedGroup 6 0x1ec24285690aca0d540ca82090e062f44062828f0566061c138873b17a61d8c2cd8422832b0d541a38b7116ee107c31886bb0e222de437f82b2831f0d6c2a28347016e05620a0c4e100b5036e45584e680f7010c03980570ada0d1c1ac82190aca15741ad855306aa07840f2814101b607440eb81f3004602c4003818f032a0fd403d418f86b615141a3812302b1036e0a083f5008601cc02b856d068e0d6410c81e505ae15a42b2855d031e0e0410e84010e062ee45e183c9098e0e145c380db1dcd0e1602b856d04e202e4214418f8282010c03980570ada0d1c1ac82190dc61b7410e87e88283010c03980570ada0d1c1ac821903c215942ae835b0aa60d540a081d103ae07cc01180070162063c2f381958702034c026418f808601cc1ac835b0aa615b41a3821903c215941aa81d103e602c42ae81d70046001c56d81e50ad20df41c2804d031a0acc05b8f9516ee2dcc5b8885b0bc2210a0c6c55d13710506021807300ae15b41a38359043207942b485650dba01e42f38381016a2dc45e8820912a61aec39e8bd2816b050437186e10eca107a03cc04300e615b41a38359043215a42b286dd06aa0df41c280b516e22f4410480c512b60acc35d827117a5015e2a8854500ae15ac2518553008601cc20b85670ab61b8c37086df0dba0d6c2a58355069e1a1433f86970d2a0bcc16b84e51ef601e4466818f031a076c2de874902ee17842ca8283007218840ca840517662e043188eac832b0d541a782830dc61b8436f8a4d149e3ecc4bf418f8a8a1b742ad86df0cfe1a5c179854b0d2a13941ad804300e63dec2ae8553082e0f1437181e10cf6063c10e8221109201dc452418f8aba15142a9804300e6015c20b86dd0ab61b7c33f869705e6152c34a84e5078a078433d856b0aa2128c1ad8f7b00f200ac2b388cd06aa06540c780f5020a06dc0248141116a1c720cac02b0a8a154c0218073082e159c37186e1032e065432e47658e0e234434141958aa615441d9889901a3034402540798aba15142a9804300e6105c1e2856b0ace1b8c36f855100f206540c681db0b7a1d9447183ab016901e6021807303c2201433d80790ef722dc03a88508cff15142a9804300e6015c20b856b0ace1f9c0f2818d108e23340d188eb016e226433f841f0b961dea475c0570ad6211c0d187e70a8a154c0218073082e1b7c36e854b09ce3cdc27c89170639211e02b87e703ca06340ca85510a8a15ac2518553008601cc20b85670a96211c273889f016e226405a88e3880a2eb244fc6e30dc21b7c36e89db147a290c51f8a4111e615d433b8bd2908f15142a9804300e6105c37086dd1e6e126427c8bdf108b211c52147e78d0a015c2ae834f068e0bd401588aa8ecb1b8436e8a43147e26b42d4862d17ad01ee402807980f201ec422468580ae156c34281e5032a1d92342c2710aa2151402b856b0946154c0218073082e159c37186df0a960bb42738f3709f21c6c3f381db0b7a1a1446681a30e92245c47b46858d0a16a45ec47e78aa2151425186df0dba179c4a98951129619d40d1471b8a8a152c273855109461b8c36e82050bce068c48b8e7680af010c039834706b2227c10c80570ab61b8436f86dd03ca0b5c3f384850c9a0a3c38d869505e63e545b3882304891c6e36e86e1113e1f9c242864d051e010c039834706b208640f282d700ae158c1a782f5016e226446a88e30e061c6c5b848e3913e158c46a889911c6010a3f3c04300e60d1c1ac821903ca015c2ad86df0dba1f9c34a82f3098e3e545b58b6f110224fa3f3c04300e60d1c1ac889f043207942a28553082e015c2b186df0dba0d3c17a80b7113223544758703175a2f4c5e1840512a61f9c4a847038dc21c0a475c0430ac6238e10488e180e60d1c1ac82190a8a154c20b86e30dc22dc44408141083e1c1c468c5cd11a11c1e37186e10e0d227e0218073068e0d6410c85450aa6105c02b83550566154425186e10dbe1b742a581e505ae227c43588df0c8e068c2028209018a254c4a78951171a2f2433a894b10ba2654271489f808601cc1a383590432079402b82f3113e3e5444048df80e60d1c1ac82190a8a154c20b8551094621ac20285e68ef719fc37086df0ef619dc471857513bd23660d0895e83472ed40d18bde8c8f191c5bb48d58aba0d641aa885f03ad16a637186df147a29042d4891c919b2eb45e8848917851b9e37086e6913f015c2ad86df0dba1a5417984c71f2a2dac07e8b76913315742a98551124922062028b6a908315142a9804300e6105c2ae86df0dba0f2427c895312a2252c73c867517b9201637186dd12921fa64ab85cb12b5015e0218073068e0d6402b82190a8a154c20b85630a9609c40f282ed09ce3cdc27c870b0fd21fae2a2854b09ce1b8c370894d129e252c46789170aea2f4a3f4c5450a96139c2a98073082e1b8c36e820916d62dbc5bc8405122a39da381c7e90fd623542b988cc80af015c5d9804300e6154c2a5854506b20d1c1388bdf082e08640f282ed09ce3cdc46146e7913e241c2b988ec8d0b1b7c36e854b0a8a290c52088e90cee139c17689da8c8f2dac2448b6e816b1b8405a868481fb26dc5b740958aea2f3202bc5510a8a128c02180730aba154c2a58359068e025456d8ea704e2105c10c81e505da139c79b80570e0a0a3c12380fd09f2)) (q (ReplayFast.packedGroup 6 0x62e2b1804300e60d1c1ac821900e2068436f86dd070a2ddc5df8bdf12a625440c1859b0cea1cec1df87630f0d00ee1a3807706aa158c159804300e60d6410c87650dc61b8436e803b0ff61f9c31689b08077010c039855d0076001a0b9c34700ee0d5402085630566010c0398359043207942a28553082e3e545b58b77070606547484041808601cc1a38359043207940f085450aa6105c03b807100ae15742ad86e30dc21b7c36e835b06aa07440eb819115b607cc0b980b10c42086c7ca80bf0fd6001c020820912a625444a686830315086e039834706b208643718b7116e62dd410d85e11cf201d4429419180e2010c039818f11a901de03880570aba030403b8191000d01de02b80c100e215741ac835500ee15940eb80c78046001a03bc5450aa6010c0398417068e0d6410c855d06b607840f282ed1ef6092c06384f9078a19ec0218073068e0d6410c86e30dba09c403b8221109109c637186dd04422292063c24b008601cc1a38359043207842a28553082e01c40d086e30dba254c4a680c704e2158c5bb85c512bd09c60218073068e0d6410c8057018201c42ae835503a2075c75381731cf2001c5e780410d05031e1258271008601cc1a38359043218a438f80c6849708741ad804300e60d1c1ac821903ca0bb47bd81e10a8a154c20b8057018201c42ae86e30dc20d5412583850ac607440eb81f30162001c3f380410ef608245b8477b8ef601d4426857310a51dee45c8573115d0e161048b7684970d6c0218073068e0d6410c81e505da3dec0f082710a8a154c20b80570182157437086dd0a961f8427483c50cf6092c3f387fb0c560e143bd47fb917a01d442b47e7917601d442a47e180ae03042ae855b08c60e14125c04300e60d1c1ac821903c2015c06080710aba156c1aa825b0e0a3e0a0cac6e10dba0654754803e832b18ac31889b283171f845b840c78a8a154c0218073082e1b844a780570ab61b7c3698765032a062c3f38949048e037431088411cf224b4431844b0496031c4a347e78dbe1b744a98951126e062c33b8b790a2a2ed238fc5710add01c603885938b2602ec02b47078bc22eba2c9c02b0de1126e010800680e3010c0398359068e08640384381913a1c7a1bec3810a2901ee32b863680f31b8c38380790af215d450240798dc61b845268577140d01c602b804300e6157437186e10dba0d6c0f0807900e215942b48b7717a20824381837d031a10045df83c50fd619ec7bd822100f501c603c804300e6154c2a2849b00e22ddc2b18417110206345b84071893601e40f28057008601cc2ae86e30dc21b7c36e85530a8a3e240388f95082e1fac27c8953031a25444a687e10ac6164c5d98bdf177e0e442e286751e311f8602184f900ae3e2437086dd0ade2eb45e98bb90b8a19d41df877f0fee1dc439983791d8e19fe242828f0c9901c602b8f89008601e437186e100e2158c2c98bb317be0e44202859b02c101c602b86e10dba01c42b7449b80f2079402185530aa21f9c5b58b770ac62204470839107660dd43b887f70efe1ebc33f855d0e0901e603c87e1093618a41aa83470566015c016855d1e41126e02b849b01891f8603c8629008601cc36e85530a8a0d541a387e1082e22044a987650d760acc1388b788fc301e431481e500ae010c039855d0aa615141aa83470fc20acc7ca84170eca13e43f5c4dd07911f8602b807903ca15742ad86e10dbe03043f082470c420e1402b855d0ab615442a5848308bd1f862a28553008601cc20b80571f1215742ad86e10dbe1b74062876509f210141e48bb508961aec30f803512c625543058bb08ecb24bc0cac6e10dba254c316894e80f3079402186e30dc201e42b28593072206543f38b6b11020dd43b887f70efe1ebc33fc38305e622b45bc43838ab61b7c36e834f068e0bd434a8765098e2db42ce83be870318ac4d9419580f215942a28553008601cc20b81e50aba1b741ad835904e20bb47bd87e711022de410d86bb00ea215c38280b2816b154c2a58adb03e60fca03cc62903ca015c021807306b60d541a387e10fd60acc3f38b71043a01e433f80b505e60e0c1c08f7b017603da03cc37d032a01e23f5c7e10c52010c13887e716e22de433f86bb06fa107a3f4c02d000d1f9e10480428fc318a42b7476580ae156c39ec6df0dba1c7626d86948e171f243f0465d8f921fea1c2c0eb000d063637186e1119e253c2ba894c83171b8436e89530c56253a03dc03912c615d446b405780f61214021807300ae15b41a383590ad215942ae8355031a062c0eb8023000e0e240c78049070a0acc07a43858316015c2b2856d0e15062e021807300ae15b41a38359043207942ad86df0dba19741c2869505e63e540c5438580ae0d1c2b6865d070a0e0c021807306b208640f2855d069e1a1645582f48cff1b8436e821d04122dc45bb8b790d7600e452a857511f919760c6804300e6015c2b6834706b208640f285690aca152c2a2827105da139c79b865d04121fac2008bb917822efc35d8917121119765b88b7716de2db45bc84cb0d762422214c8ab1f290636021807300ae15b41a38359043207940f085650aba156c36f86dd06b6154c1aa834f06fa0e1c1c281d103ae07cc00380b1009a063405b82f51f2a1a540c5c82303150e16021807300ae15b41a383590432) (ReplayFast.packedGroup 6 0xf2438dc1b309cd1bbe0f2820507ea19fc3fb87af1159146e03b803b0ca20d8429c86790dc21b7416b8f95016e166c28d83c9098e3a1c339840515e22ba475687650e8919ce37086dd0ab21ebc3fb87710cfe0de410484850ce5146e29c8f950ca202dc1b085530a8a146a328c6ef00ee19445da870380b60bcc0d846518dde154c2a2841100ee00ec0be86790a9619440d88bcb09c62f042ce80c317a62d242668f8d0e05030e1ac8347016e030a381c6e30dc21b745258a47148a15d42e6895e83631b7c36e81b08ca31bbc03b803b0a721b8436e82d71f2a0bcc5e08b8f1f1a167432846ef8dde2ea403b803b02fa19e45d584cb175a152c2a2867109c6154c208835906aa1c0c18a87430e0e172c56d81d112111c0e3778ba900ee00ec29c86791756132c5d6854b0a8a19c4271855308221b8c36f834f068e0b5c17a870309f22bb42ea81db0b7a2ebc3838903107204fc5d84703975a154c2a284110dc6051c3838a448ddf14e403b803b0cf21bbc18ec54b0a8a19c4271855308220c5427c83fb17062bbc3e5854b0a8a19c427186dd122e2cf43a182df0b9627da18ac31506760c72377c545007619c42a984110dc21b741a7834705ae0bd405b86ef09f208741fd8b8315de25b4012828f1ebe192a377c671069e0d1c17a82d70b361b8436e85590f5e1fdc3b8867f06f2081410484850baa19ce3938ae88b471b7c36e882d105e19d441841478aa61b8c36f854b0b76051c2de453980ee01c601d86e10dba01c21c0c6a1179d0c7636f86dd06390c6601c85390bc2168a03bc077063202fc1b185530a8a0e043f5851b9d0e105a1c0c17d068e0d5403b803b06c6158430282b30bee3e2437085530a8a10441c08bc1171e2f7c5e98bdd1f1a0a4c32b89b28703154c2a2841102fa01dc7c4803b06c61584302886b0bee166c1c08bd1177e0fec2ac87af0fee1dc47858374870305f41a3835505661b8436e86bb0a7200fc1498b8b1706195c444431986323e540be834700ee0d640f2821906ff0d8c391431980ee092e1b1803b031b18142b040c597662eb45da870701171aec01c407782fa154c2a880770756092c045818d0aa2154c1d5817d049603140f2418d82fa0d1c1aa82b30aa2151425183590319022e02d808a849700141b0854b0a8a0d641a3804309c6022c17680c3825e030c0f2408b8a9615141b084e30dba022c5d98bb50d76245c41d408b8a9615141b084e30aa610442a884a311a6245c412882d06e220da03bc5510a8a128c0be835906aa0d1c045824b056601dc126c18d03c901de0be834706aa0acc2a885450946152c1a7805b09ce21ac0f2820500ee078c1268b8f11a62d245ef872103461bbc1e38293021a3d5443f424d8a8a152c02d84e702fa0d1c1aa82b30dc61b84339849906fe0e045a38bc9171a0b7c26789f313e215d44af4089817a04bc0448006849705f404581e5068e0d647448218811715442a284a302fa0d641aa834701160acc7ca80c5031b225410c40c582fa3e5417985510a8a128c435834706aa0acc16b80c504963cdc2638125024e202c0c68405112a1f4a0c6c17d0aa21514251824b068e0d5415983590baa03dc3e9801f0412075c0c6424b82fa0d1c1aa82b30aa215142518553112a3df2062c17d0aa21514251886b068e0d541598553082203145c78bdf0526146a062c54b0a8a138c0be834706aa0acc46186bb018a00fc10e83810bcd022e01d85610dc21b742a5854500860bb42fc84e701162ecc5d68bb516762eac5d886bb0cae133c541408b8a8a152c02182ed09ce00ec2b082550aa6092c12683c903c2022c20b424d8dc61b7c12585bd00860bb401d8561049a094c12a85f905ae05f41ac834711a61c6c48b8205043205140ba859b0ab21ebc3d887f70fbe1ccc3fc81830d123a7474a86a10e920c64442424b8a8a152c02182ed09ce00ec2b0825304aa05f42a981db04961fdc3b8871b07920fd47be837506f205141c888cd0346200c381424b8a8a152c02184e70aa2128c0be85530f5e1c6c1e48f7d028a22b45e981a304961e5a38dc5450a96139c2a884a30aa6104446988c3018a087438d4757848609ac58946519d5a156414787af0ca21fdc3ab4765851e1214328473b84c2090a33fc6e10dba1dc439983790cfe061a38fc2f30d311c3e1c9836c8c4f2ddc5b586df0dba15442a284a316de191c1bc87710fee1d3c3c68449088a131c313824305ae0cec34c8b788c4f119437086df04c2189c5ba86570b27184453a44b18dbe1b7417981410d310e0e1ba839710be2aca1c0c489096109c6307860b1315092e1b0870e81d700ec37086dd0c96192407582fe847f1b8436f854b0a8a016c7ca84e704362ed45c08b3b17622eac110c2df099e27cc42e89f4843700ec7874191807619e45b38b6f166a2dc437085530aa2152c2a2834f068e0bd45bc84e705be133c3a189f30ae60eac4e8418b84d205c20b9c03b0ac101de5e98381170d01c62ff82a90c95015e01d86e30dc21632021c6df0dba180c11f4041899e112201dc03b0ada1594020403b8b2600ea020c07100ae02ec46a403b80ee015c02180730aba154c2a28359068e105c10c81e5007613e444087eb1f2900ee0218073068e0d6410c81e50a8a154c20b80570aba156c0208173017e1fac179818b0076049423180e7000d))) (q (q (ReplayFast.packedGroup 6 0x1d242a285510946154c313802b02e617d434981e503c619ec341818900f20ecc06880068d072f6c0158bc9171a00ec2a8854b06aa06747a48b2d08fa09ac239897c8c4f154c2a883ab0d05174e0ec80770ba62de2138c09506c204f42d481d900ee09c43e185d3812a0d8409e83c9098e15442a284a300ee00ec37186e10dba2dc45bb864716de11243c887c90f6615842fa8b750cae156453785c514ed09c63958b78827b15442a284a30b5202541b0803b0dbe154c1aa83f5082e189c10a80270e0e066c0f281e1051e0b5c39587e10bea3d2409e8b8717a223345e18bcf048a1d3c3a987f70f3e1f743c9863704e2111209ec09506c216a42a885450946154c20b83f50c4e1cac10a81e50fc21a4c1e385f500761c1c14782d705e607840f38027033606842e9813d171a2f6c1228ead0ea216543e48bd70e5a2b6c0c58b60827b122409e45d3970a2f1c1228ead0ea216543e48bc50e5a2b6c0c58b58827b001c14786e301be023c0318731008e04f442d8ead0b8a174c4ab47e1812a0d6e01d8ee8827b0d3c1ad854b027a1b845c58b3716162b2432b81331119189e2d4807716e2189c5b345a9812a0d8401d818d00ee07640218b79012a154c2a285a9082e1d2657d84050fc116a61b0803b042a1c1c0f28251109502560ec80770076154c2a28411063202541b181930ef6107c2d44683832a1b8c37080790eca06242f386830c5621ba2d4cbdf17a62f042ce8e93077e0eec26383cb0b521d2c1b180bb08c516a637186e10bee3e145ee8bd90cae1784526419386c61f0a04ac07703b20c642a9854508221b7c36e855109461d243bd87e1012a0bcc34b869903ca157c2638193032a2efc2ce8ea48327064c455409583b201dc18c87490ef602545e48bbf168e167422cc4cd1d4902560ec85530a8a104403b831908b21d243bd87e10dba1b7c2a584e50d320b5c2a884a3032a0a3c04a8489170a2edc2ce8eac812b1b8c37086df147e179c51e818903b623cc2d485bd01291f862a8854509461b8c3708bdf17a6068c0ca8a3f0bce28f42ba818911e51d262a98545082200ec36f86dd0a9608540138707012e1ca406f84e50ca23d7c34a46518aa615142088bc11f1a1d2222cc07703b20c6432881d900862f7c03b83190aa615142088551094611643bd81a30bce1d240ca818905da227a3a4c5450a9613942a884a317822f2c0d188db169111662a885450946154c20882150dfe2f040d18f8d0bcd10961b1841f8c02158218cc5530a8a104436f86dd0aa20d541a38b7716da2de42ce83fb00860acc0ca84a30c021a542638ea4832b065437086dd108907662a98545069e0d1c33881d906c60c6420f87490eae0bd40f28215082e0f242128363007611642b047658dc21b7401c8a550ae6282a20fc0770aa615441ac835516e22ddc35d80390bc22dcc56d81d10756107a18cc6710a8a0c642a9841103b20d8c03b87650f861dec18a890d08491f0e01d8215004e1c1c04b80df10950c6603b81d90aa6151420887650f8619c41a7834705ea02fc18c47cd8d161ff43c247c380ee07642a98545082219443b247ad854a097a3cbc1fb03c51dee27c83fb15dd1d9637086dd0aa615445b88b7716da1aec1fd803914aa15cc1d58a0a88ab1154212475786c6154c2a287eb0e56105a3a4c24b03b11946060831986c610920ecc6510ce2154c2a5854503b20d8418c802b0e92079410a841701b7036c1e447498ca20c6401581d906c219c41a783470d091cfe36e85530aa2290c2028af30756216a395c03b042a009c383819b07071cfc00343198aa21514251807706b20d545b88b770c8e1aec18c87cd15b607420ecc6510aa21514251867100ee1b8436e85530a960d641aa834f068e104427187210e56233418e82f5016e0e0c35d848900722edc2f083fb178a168c52a8adb0aea23f442f81d88707152c2a2867109c6166c5e48bbf07f6132c2d183830e8b3a3c1df472b8aa615142088671069e0d1c474849909f20fec17a8aef0e5308542ea47218a96151433884e30aa2128c3238b6d07f623a233fc02b01ed194633f86508e0f0854013819e8cff15442a284a300760d6c01582a50172067c07b82151ef60bb47af825e8cf3152c2a2867109c61b74474849907f60bb45df89170d7629b2328c5510a8a128c03b835906aa2dc45bb86470d7619443e6865703a23a9c5ba46518ce21b8436f86dd0a96151453a8a770cee19d44f58a690a730bb4273437d807e1b8c37085530a8a10445e089b11f1a0df228dc4b100b510a602d88d280ef00ec2a5854500ee14e433c865106c215842fd851b17a610a41e484e7016e3a1c0be8077007614e433c85450a9619441b085610bf6146c5e984290792139c05b8bb50aa615441ac834704322bec1048405124a1a0a214c03b0ac217ec5da85f317ba2e3c2a9854506b20d541a7834707ea105c21481e303ca079c102867f0fee1cac3d78f0317b22b6c390875888530094214451b80ee00ec32883610ac217cc29c86790a362eb45d58bb10b3615643d787b50f5a1ecc3fb879f0fe61f243e187930e521d4438383c9098e111c391c46f17211c1e5c083f50dde078c0f281e7040a176c3838adb16aa1c860d2818a8ddf2e0416b87568a3701dc01d865106c215842fd817d0cf2152c2a28359068e146c0f282190dde) (ReplayFast.packedGroup 6 0xd641a3886b03120d840c98417043203120c9c07710d602e40c4819186c23a1a0c4c07716d62ed45d986bb0aa215142518bab0b361b742a9854b08222ea427184cb14da292c488821d03120684779418980ae016203bc19300b2082c5bc807715f610140c8407784162de403b80710346016406d818903b1082e03b807100b2068c1b085370aa6152c2a2835906aa0d1c105841704320f141e481e503c219ec26384e705ae049402b81a11e92166c10d8405043a257c573421b8dc219cc5b78ae716ce2dd473c88e510ba1f9a105c1a306c20094455807700e2068c06d83f500b20d8429b86e10dbe152c2a2834f068e139c17a81e5040a086c5b78b6716ea088459a40db804a0d842a5854501b507660128361069e0d1c34281e4834701640d181d916f22bec3bd819083b30d1c1ac81a30432152c2a284e30aa6104403b807100b200ec37186e10aa20d3c0f2877b05ea168c05b858b10be0eb20d1c5530a8a104403b807100b20d3c1a381a316f22f047c6821b040a07942ea82f4834701dc03880250aa61514208805900761b8c3708551069e0d1c18e82f5029e02442c5858d008e0eb20c9c08900b101de02c8077011300ec37186e10aa615442c5820b075901de044805900ee1f4c46f84050c8e0646104821a80ef02241a38359043215142a984170a9601dc1b080c5879214e40f2407781120d1c1ac82190a8a154c20b8551094601dc0d1877b0bcd022601d808906c20314013870701421cac1288006818b15442a284a30dc60d541a380c5056606445bc8b8f17be068c149803f11f226ea0c8c34706aa031415985510a8a128c04480590a960d3c01287cf09ce0bd40f284990c8e3cdc0c4c20500760fd478740c5811202561b08e88811300ec2a98545069e0d1c20880890e0e0284152872905e902262a5854509c6154c2088355068e02241598095016b2de45c78bdf05260df204ac34706aa0acc390809507f62efc3e88b82812b15442a284a3062a22547ca40898a961514271855308221544251807703462f043288f8d05da179c415808880ef152c2a284e30aa610442a884a30e4219e42cd85590f5e1fdc399807701860c5448b821d07f6061c4888bbe80ef1ec43ef87f90f6a1e7c3c2859b05ae0bb448b868b0d7639b45df405980761b8436f86dd00b2062404a80430c022e0434a869709b60b5c5d4859d00ee1d84325407780b2062404a86dd0dbe180434a84db00862e042a9854508220d8c03b8b6b1766064c576845503b1025602c8bb50b3606241b1807716d600ec37086dd0aa6151404a841715da031442785fd1702192c14780b50fd6228a05ac59b016a2ea2062c059012a2bb42a28553082e2ed40c483631766031435d8adb16aa064413884f883232eb42a9855107561d9204ac18900ee01645b58191109e02520c8c07700b22dac10a81e1120203120c4c07700b22dac01d86e10dba06440c485fb0562192a0c4c19100b20ecc57685450aa6105c5d5818917022eb403b8b6b0aa22ecc25181d906c20f2431384c709c22cec2d485590f6a1ecc3cf87c90e2e1e4c3a884470b8e0b5c23b85748b8f090c08a80cb162516a62e885c70071076636f86dd175213e42ce81950ab20a3c3da8ead0f3e0b5c3c28699098e0efa0c8c05907662bb42a28553082e2eac01d86e10dba2ed42cd85590f6a1e7c3c28793032207641b083c9098e112422384850c9217cc2bac723176107662cd8ba909f2132c1df419180b22eac5da859b0ab21ed43cf879307662bb42a28553082e2ecc35d819106c20f242638b9103b2111a1d9c07700b22dac01d82150e0e0a3c0c48b810142078416b82450eaa1d8c3db85590b2a24045d7418980b201dc5b585530a8a010c4278bb51766031435d8adb16aa062420b8aed03220d84138c3c507c623fa0ecc471162506465da8bab0dba152c2a28ba909c613e42658a4a8313016403b8b6b00760a943834173842a009c04b41458b361014741409586c60d3c1a3802701423e1c17a405980b200ec04a813d8bfa3a8205ac4f91d5a3a4c19d83be812b016403b803b0dc21b7c36e8071012a17ec0d886950c96192416b84c7051e12141588b671dce2dba04ac05900761b8436e8095016a04f424282b10c96157c2a28553082e05145e58afb080a24fc1bc84c70ee21fdc3d785590b3a3cdc5e041458a8a154c20b859b028a0f2426385590f5e1ed43fb879f0ee21e4c1bc840508922bc20a2c59b0ef63a0a09ec0b500b21b8436e82b10c990346265893e816b15142a98095082e0164038807706b20d1c5bc8b6716de0864573859b080a079416b80b5090a24fc26384cb1e6e2db205ac6e10dba1c9a04ac059007602d404a836100b201c403b81b30321025602c803b012a02d61588706812b152c2a284e30aa6104402c807100ee1b8c370834f068e2dc45bc8b6f16da132c18e83fb105a291452382f50aea02dc0a288f480b31b7c36e809500b202d4300871c816b01642d4809506c2076403b85530a8a0d641aa834f068e2de43ab82f503ca078c10a8417078a2e9c05a801b0eb1016604a8361027a0f24263827100b22f445e18af300f310144db4059812a0d8409e827103b2174c3a485510a8a128c01d86e30dc201e42028af115f2122439f85cb14de3d2c02c4079812a16a41b0813d078a0f2413881d90ba6)) (q (ReplayFast.packedGroup 6 0xe4c5cb486f87c60f12435c021033511de5e7847717a5218e16383ac90b713f427448578456117a42ac02f033d214e199815880930124167810490a317843cf85b2909b1ae42eb484b8cae15f2424c3910b1d211e00c8c46908b0fec1dd47c589120de23bdc1c9074a1f140bb838b04621dea421c29303091cee39d817a9083121423284549063137c05f879a905f079c438482b82ea0d2c1a88286904b0d8c7c34823861608941ae480b836e05da0c0c29303012016237861690070a4c12047fd87ae0f4c63e47fb87ae0f4c63a47f98462117a3fbc26102f11fce7678eb311ce39c43c4c293030a06843c447e7839205e239bc70b0e6d1e263c481788fa7159c3e947e181da12e425147df87fa0eea3eec4cd1d351f6624483768faf10bc1c547d38372066a3e8c27d04b51f3e2668e7b0a721e042e486d08f9309fc0bc47c583920e942c747c38182097a3e0cf331b451eee263879b090a39ba3dcc0171a811ede3db800f001633f23dbcc0d00322fda3dac2c707091ece060825c8f6336cc3d7c0191a051eb600d87ab802e34ca3d4c20511b11e8e0078c128e5b007439647a1802e2fb23cfc7bf15491e6e30084108f27003c60746b3888a1e3c3c587811d1a0eec359836c8383159c0e0479187fa20020e0c1c1053606723c4c26104811e160078c0a8efb0fec4e7477b885e117a3b8c3bf0edb3ce4223476b90d21a623b4c5e10afd1d9e00d87628ecb11cc22246cb899a1b2a3b1c0171a5d1d6623284468eaf005c688475584de39ba3a8c01919f11d2e0068bf28e931724222836906ed1cfe13783768e670f4c4e74731896e0e12395c72b0e5b30240078d8e8e57006c0068c1c8e5309a412047279ad61c9600c8ce08e470e5c1bb4721851e06840ce46158cae185233dc67b0a711c7649584448e3310dc059471784c205d238ac39506ed1bee6ce86f5803233ea377c46f08e633f236ccdb908e2342236acdaf003233fa368c66b077e1b3e24283f51f011b36266838b071a0fd424286cb877e3ce433546b7802e1ada362c31307911ade00d8d348d6b11cc135876c8d670e441fa838a8d5b17d4356869a8d63006468246a98c0602e43d646858c060bc4341c0bd04b919ee2e484448cf33ce41de467386be19a2337c3bb0efa0db2336c2450bd61e1a335c4cd089119a601688aa8cb70ff41bc42f985f21bd209bc15d026d19661648f448ca31b6432d413582ba04d2323c6d50d89189e36c86588be31b5c35445ef8f521e6a2f6c7a90e4917ae3b187548bcf1d8c38c442b8f3e10aa2e9c79f0e2d171e3e487d88b531f2438a45a38fbe1f022bac7f70f7515663f987d68a7b1fcc3dc45398f6a156229ac7ab0a7913e63d1853c89631e8429e442b8f1210aa0a4c15b0291052e0ad814a829b056c0a641198dba046224cc6e11e9d029636f80a4826305a4098408182d20202231c2c91e9102ce0b480b2816305a4058413b82ca04ea1e2c3610789118637185f088bf1b8c2f7445d8dc617b222dc6e30bd511561b1845e88530d8c22e441986c6116a1c6c35f07190e261af838887170d7c1c5441386c61182208c36308c504160b3810487870d841e143c786c20f1a1e4c6df0d6d0ece370866e87631b7436843ad8dc219b21c2c6e10cd50df6370866882b3058c0ac43738dba1b3a19ec6dd0d990c7636e86ca86331b7c35a43158dbe1aca138c6df0d61093601d87668497140c7b9423f8d3e1a6a110c33d0a7a3d743b4421b802e349a105c4cd077d0766149818c83630cf43b58768834706943844195829e02420c9c0a900d506362ac87af0f661fdc3e487330ea206140c4c16f048105062ac8ead0f6a1ec43cf87df0f261fe41d8844881a3122406840fd8ab239cc3e240578832150c209403f807e015c075c03b0279015e01f83630076107c02b40b587a63af2044c59d0b2a2eea03bc363000d01662cd86fa80af0164044803f06c600ec02b818d10d5015e01f83630aa615141ac834f068e02d402b8077082e08643f5853481b708140f240c5850e05ea05ac5530a8a104403b80570fa613e405a80590b360d1c1aa82b30e9600ec0ca8b77070a3c3a05ac34706aa0acc05a407786fe00fa02bc24b007f1b7c36e854b0a8a015c01f85fb03621a5417984e506c203aa01fc059011200fa038cead170900fe2a885450946015c021855306aa0d1c159807117022ecc5b5829300b600fc2588411032a3bdc2e5862b108501c602b8043068e0d5415985510a8a128c2a9807106c201dc20b83c902822ddc5738405032901de038805700860d1c1aa82b30aa215142518059112a016c5bb864716de01dc26384490f221f243d980fd0b521562061c473130101de0218b6700761b8c37086df0dba1a6434a8f3705ae17d41fa858b16ea0e441b987710fee1d3c3d78ebf1e062d2c56d8b7280e3015c021834706aa0acc2a88545094619c41ac831908520bcc126405780b2022403b8bb50b3601645b585590f5e1fdc399807115da08240c181a100ad01c603b80c500e22dac061836100b214dc06d81d907ea08140d9823e818703140388077176a2eac2a9854b0a8a10445d484e309962ed406186e30dba168c41d85cb1071030e5c0859b00b214dc5d885590f621ecc3ef87c90ff21d44377831501861d0c59d85cb05be1a2a062c059011201dc2a9854b0a8a) (ReplayFast.packedGroup 6 0xe4401d80fb005e0e2c15dc1470076154c2a28043057210540508b89033e0224111c2d70ec103ee1af80eb0722051c01d86e10dbe1b741aa834716e6016c2b080430e060bcc2fa8601115e2e245eb839d05661a640f18bd5178a08144e389cb0e22131c0c084630e7225ac2e48611088d03ae02e803f06be0cec2ca82fd007e0d7c07584c70ae600e4111805d0b2a0bf401f80eb0ae20e445e08b790a723a7c15d80fb026b0fd409a83ba85772a5c1af85730072144c1c8803b0da623cc27982bb156a008c1c6805101a6001a15dc4231e2e12bc2bc839b0dee257c0c2880d06420aea111c03b0dbe1b742b08699008617d42fd82d705e6088c02d8b768677051c01d8bd90236158217fc5950412257a17ec03f072200ec017838b071a0d7c15c82ff033d0aee31686468573154c2a282150829052601081488447195c3168ead171505260db805081d701740a3803b01d62f6408d803f06be158208dc1470bea17ec5ea865717ad03ee01d835906aa03ea075c59501d6017409a803f06be046a09acbc107a62e9a08dc03b026a0f4c2b085f50bf6046c5d04135807615842fa85fb177a046e32b86ea81d73a6407540fb8716008c3a040eb828e154c2a583e900ba2f042b983910ae200ec37186e10dbe28a47678efb10e22e5c1cc8aa900460e3424280eb176e1804022844b0c3e238c5df40eb8dc21b7c22188c308ca3c245de405d828e1b8c37086df0aa6152c2a286710c6600e407d859700ba19d435080eb02360fa451484e3026a3a643ae8bbc826b1b8c2a9854b028e0fa42a28a2909c600e401d86e10dba113c4758649144a18ac74c8bbe8237051c37186e10aa6152c1f48a2e81d703ec02e86a10c6600e433a86710dc61b840758a7b0a96151427186e10dc620f401d85610dc61b8422785f705722972075c05d01f618cc01c86750ce200ec371854b0a8a0d3c1a380eb020e13a441c874305ea15842ff86bb0dd503ae319805d01f6165c01c80eb0a3a046c01c887f172d046e07d85710c66017401c80eb0d7a1bac35086e10dbe15442a583d310e22ef4022870c81d703ec02e8135029212bc21086a30da613e40758f310235052654883d3152504d61118b3c8237152c3388545072218cc07d803900ba19d435186a50236138c350857100761b8436f813507320f4c4388bbd155217dc30f802311d60e3209ac54b0a8a138c01c803b0dc61b8436f86dd172e2e841eb85f70c3e04d44758649111618ac375411b8dc6223c09a83d907ae2e5a075c0fb00ba1a8c25786d3084212c443386f70af216b43508633007219d433883910dc6152c2a280eb0576138c3a1811b0dd622fc35f81488577017431980390cea1b8c15d811b024222fc1918148857703ec02e86a10c6600e433a86770ce21b8c37086df0e861bac31589e908a623ac30f89e505730d945d040eb8fde19c42a585450c52189c15c82bb05fa03ac27142fd8dc60d541a786e70e86247c4df898d048e3e9202ec0fb0b2e18cc01c86710dc61b8436f86d30a96151454384af073e138c53e833b0a26245c55289fb020e1efc2d785b1084213c402e889702361e7c462405d82ba0bf402e88f08f3f056c191814906030c0429a439f8c6622b42b883910f3e0e7a456c6710dc61b7c1a78347017e030448682f5107f29f419d89fa8f3f00fc36f86e3107e0d641aa879f1e7e075a3cfc03f0dbe1b8c41f803b0aa61514011838b1d0a105207dc633028e1b8c36f8bbb0f3e03ec53e84cb178a022c0758bd681f71b7c37086e30c661e7c54380390ce2051c2a5854509c603ec5eb86570c562f5453885f711d6187a07dc54b0a8a138c0a380fa8f3f051c5dd859f0c6600e401d86e10dba19d401f879f0d762f5c0228bc508463b3c2f58efb110a2e242ff89610c91221633a8677028e1b8436f888504862f5413085f30c411e7e01f8147007219c437186e10a96151453d84e3008a1e7a319c8ff072215cc2f0803f0b3e051c01d85530a8a21cc20a8029071a12144738ecf10523bec3198bd7008a22dc5e246338d7618ca439c03b115a21ca10ec03b07ea22b410e40fb808a03ec5d7479f8d762f5a2dac79f0b6924062ac8aa491ff051c2f08bba91fb0a4c28a48f996d2016c5d348f796ea016c5ee48f5834a060a479c3910dc21b7c1cf85770ae6243a456c8d3071516ee0078aa0828f16ec0a348ab915a2e844558b9908e62c3a476c6e10dbe1b744c78991110a264a475c54b0a8a112c27148e99f420db2472c2f30f2d1fde0d087f691c7195c5de411d800200fc1af854b069e04747bb48e18dc21b7c540867713e5237e07e80588e3b1c741bc48db851e1ca246cc39302c116ee56d85bb16a6005c587473d8c021cf2467c0350c2229922ddcadb0dc61b7c2dd83e306b20d541a783470036233a46bcf8108a63cda46ac77706e9234e1ac8347005200bc10c48d188de19ea467c015157d23361048182918711bc22148bd83f6078245dc0c1082122e61ea89ce808f011c0594873843a1b8c37086dd10e522de2658448916b3b0c12048af85e60792456c8ab1f5a2f1a455c46f08ea2c62452cbc90d762f2a451c2ed03c9227e00d87b6913b2f4c35d8bd09133171429c488d89421932444c3f50771221633b885c910306dc435487f8cea3a9210ec21d0dc61b8436e895d0b96258a438cbb91752))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaec0cd841501be161401e405d8dc22dd458380cb04d625e2023c03f016e02ec02e851301c60dec15d80fa807300ec01f835f0ac217d41aa80b9069e0a1c36f86dd0a9602dc2a280bb09ca1a6402d80390a263e0407180e1008e076c0cf8b07003223e2023c54b0a8a139402e80d90dbe0a140af81e9057d010e01f835f0a26114c01d86df0dba154c2a5854506b20d3c02180bb016e02e4272805b1eee158434c85f505ae0bf41c58f8101c603841c780cb02e6067c0ce81db008e019a1c7c45300ba16641c742fd817202ec05b845300ba166417e838f96162e145c58edf060311cc77f42fd8a9602ec05b854509ca114c02e859901961d8415d40cb8aa2152c23e86df16de2dd459a8b07099a11cc42e8a5a8087032c01d803f06be15842fa82fd0086114c02e85990dbe1b742a8854b0a8a0d541a780b709ca3ddc23e82870d320b5c180838f16322e1475c8bc6871f0d541a7828708a61b842668edf15fe2d14239826b13090c063708a591122263c3088300819700fc1af845300761b8436f85510a9615141aa834f00860bf42b085f5016e13947bb847d050e2a0444d8a631332032c57f84cd16310cee46e87bc8603032c59242bf889e2d1215ec8e70aea1da215dc51300760ae40cf41e98dc61b7c0af88b10216221a0a5c14b1661073e01c8b310072052e00c8ba6811302a4026407185e6078a02ec147007600fc1af803917b2017420f8bc480bb051c01c8bd908a61b7c36e805d011214e42e4866b16860bcc3b5405d807e051c01c8bd906be00ec7a5814717aa01c401f8513007612147c0805d00722f642a9854506aa0d3c1a3841502962dcc02d889505660a34342414b828e01745ae803917b202247678eb30aa600fc289803b090a3e042a2841500861c1c46d8b8880bb051c01c8bd90086051c01c8bd9007e0d7c01d805d1e962f5202ec14700722f6401f8513007601742428f810576144c01d803f090a3e040a3807100722f642a9854506aa0d1c5b982b300b6225420a405d828e2e24038805d073a1ad4590405d828e01c45eb851300761b945e6805d0cae052c04488e6829715d441485810e4218da038c039028e2f6401f835f00763d32022c4cb023900e60a3803f00720af42a9854b028e00fc01c83e90dc600ec370858b074a0d641aa858d0ce2114c2a280d90d7601c40e7814b0dd612bc02284e30ae6132c0f982848297154c2a5814707d219c42a2814b03d213a42b884e2829701c42a9854b028e00fc01c83e901b21b0c36086e300761b842c584530dbe1b4c1ac83470992134433a8a31146a17342f185cb1286287c10c808d06f601cc4598a2702b6052c254830080e3154c2a58147007e00e41f480d90d761b8c01d86e10b160e9437280710b762d4a06cc39b01b10a1637186df0676246449085a7123d01c621580390dca154c2a58147007e0fa42298355069e0e3c0f483d30dd60114427857316fe01c45d0828504d223b20f4c6e301b207a415f8a2903b617344a0442b807e00e4371803b0dc2162c1d2845309963c1c02283cf9556003c5cc438f807e19c41af8513121a001a19dc1e70dc61b7c73a81e8857b1b8c01d86e10b160e943d28aae807300e405d8251807e0d7c289800681171784045424d87a623a210fc1ab030500e601c8bc308a6132c2cf8bc30d4e3bfa08ece7b0f023b3c77d851d077101c601d86e10dbe0e3a01cc03f007219cc48b40398a9619c42a284e308a6167c01f835f0a26051c37186df023a2f142f0800700721d0c53e88a505ae1a845e3824d051e0944038411d80ba152c338854509c6114c2cf803f06be144c01d86e30dc21b7c369833b0bc200e43a18a7b14fa1aec36086c30d4a1a8435188e71d9e14e477f85751df612b4003857f023a0af4224888f0c4e12140ae87ef0fe23e0437b81b107ea0f3c10f842a8677114c2cf8eff028e0cea2b9c147178a0f4c5cc45718a26209228ec3f512c23e02289c02d007d114e5cb801b16ae114c007801515522b440db87e488a7144c0a38bbb0b2a08145b6803b0dc61b8473d85a312be06842c68bb91d3a17843f28ad1172e05dc1ec84528a2700fc37086e30076144c2c58b97074a003c554451396da051c5dd8595177214745df8513051e0aa45c188c703c914760a38bbb0bc200e435d8bc1115e016a07ec0fd1ed5144e37086dd111913e64fa8109112513ce2fc856089e302f409742bf8dbe03645168677057d07a637186df03d112be1ac8355069e0d1c25783d7159a0f4c257c1471d91114e0f385b2889f1b8c37086df146228bc3068976889713342234089828e0222221cb87109e2272210c02f03390eee7598240873f0fd47b5439b8072169c01a4381807200d42f08380867726d45cf43218d761fb20b0c3fd02c104d62cc877c80bb017401f40eb805e0e3202ec05d01d6051c5ec8bc10b320e4473d8781028e2f645e08599007600b409a838a81f700ec02d8b3516de2db42cc86cc81d70cec07d8595064203ac1c885530a8a0874439841500521b8c37085e10076152c2a28e7b11ce23742ba8f6b0afa08140d088af0336016c2728b3516de133453d433b81f616541af80eb072200ec2a985450bc20874439841500520e3424285610bf639ec4738bbf11ba15d44148f6b0afa18dc10281a102fe066c5b6432186be0bf601d841e81f7) (ReplayFast.packedGroup 6 0xec1b085610bea2f1c2fd8bc90116195c47385750a76212c2bd81a10722066c10e80e0808700d401d803906c215842fa85fb00862f6c776803b00720d8401a8561008617ec28d8b77028e2f5c01f80c317a217842fa8bdb01962e342ca85390b92108c2f58e7b0b46239c2ba802f0dbe1b7433d8447090a131c1c68699078e0e4416b83cb008e3afc5b040c3806a00ec01c83610ac217ec021803f0dc61b842c583a5174a003c559404381f600d401d803906c215842fa8671028e010c5ea88f701b21a4c0f181e503ce081408d80c308ed046e2ca803910a2239c1e5853b073e0f1206cc035007600e41b085610bea051c5ea85951e6e0f1c1fa83cb01b22f3c42888e703ce14ec0f080e1840a3daa06cc035007600e41b085610bea19c407d88f701871b947824043819600fc021803b0dc61b840618b870b160e945bf800f1545030e02180c3019600e401a8147171200ec1b085610bea1cf437186e10aa2152c2f0865708fa2972061c0cb1ddd010e06182d701b211cc070846d08d21b7c01a86dd0d32131c01f803903ca234c10281e301f600ec1b085610dc21b4c2a28359068e165448288e71d663bec29d844900861214243815904323e0408d83f505ee0994780860f0bb6177446485e30bca0c6c0ad8220823700d42fa80cb00761b8436e8241051e18c4317819d08c6266a070c1471641036636f80350dba030c16b8699098e00fc01c81e511a6078c0f3803b0a36051c223878b0f2a3bec76585590bd624145b980e1048218541478bcd033a1b940d0818b16b9030e01a803b00720d842b085f501961cf40a386e30dba15442a58355069e052c3498f3708fa0a1c06180d901c22c8412184731d6626244c185c51d9d036637086dd0b2a24147568eb30c6218bc4678242818700e401a873d00760d842b085f5007e1b8c37080c306f6162c06c8595115619ea06cc35501960d3c01a803b00720d842b085f5050e15442a5873d08fa051c37080e116422f34239811b1309030e1aa80cb069e00d401d803906c215842fa82870aa2152c39e847d028e036448280e101862c820a5c6df006a1b7434c84c7007e0794469803b02963e0424284490f2a3bec2f58243120a03820a5c6df006a1b7434c84c703ca08141fa815f0b2a052a0afc6df006a1b7434c84c7028e038431a846f173d052e47385391d5a14ec2e485dd0c62112207dc03500721b7c36e84e10e3d036637086df1d663bec12184450c1e164a065c039006a0d8401d8e68813f0fd41e2409d8bda1d7a045c14715a500d601c80d906b20d1c01a803f013e08640f0854b011618142a288a309ce0f1c0f282551e6e3d8c2fc85ff0dc600ec370858b0796079c04e814b0b360e04428889c813f022c01c803f06c2103401483391e6d027606c808b0c0a00d40a581470b360d641a38bc50a72172404e8043043102760a3814b0b3603640458605178a39ec79485ff17ae1aec0f288a305ae2d0c267868a808700fc01c803b081a00a40218f3681370b5c0f2408b807200fc06c83610076152c2a2808b081a00a479b88d70e35022e01a803f00720d841ac834f068e08640f2866905e900d601c803f01b20d8401d802f006a07940cf819b04a60e0a01ac03f005e00e41b080070a9615141a78347011610fc05c80b705ea139c065808b006a10fc06c86070072078c04e8215031e052c0a386df06b20d3c1e3809b1f5603ec09582030dca0bec26784f91181027605c808b087e152c2a28913069e0d1c04e80d900720f1c065808b006a10fc3038215031e00fc017814b028e1b8c1ac834f03c63eac09580fb0406027c37286770cea27c444185e108a103ee0f98746806b032c06c884f0be600d40a586a10b360d541a78b25050e03ec00b8b5e81f7057c0bd403581b217cc427808b006a02dc07d415f83e6057c56c83d91741057e372817b179e079c42840fb971610fc0a586df0a9615141a7834705ea2d1427384cf05be27d204dc6e30dbe20fa01ac03501b217cc427808b087e032c10a86e30dbe15442a58355069e0a1c23e809b161603ec239826d14be2d342f086e50885026e37186df0aa60d641aa834f068e03ec13582691eda1b940bc817b163a06dc0f985e10166026c42c40fb8aa2152c21f847d0dbe03ea045c0cb01b2052c36f85510a960d541a7808b109e17cc2fe8b85178e1a8458c828708fa09ac07dc8ab130d022e06c814b0dbe0d541a7834701162f242fb8605017e0a1c5ed8b8d165a0bd45a386a104d60b7c4b9408b8296022c05d8bc30dca3b8a065c215007e00bc01c8361028e001c0c780cb01762f12065c0b9069e0d1c04e81471712078c07d815f088e1e542f580b7087e052c0a386df0a9615145a184e701960b7c47089f50d7622145eb415f828e2e2421f80d902961b7c2a58545016e2d0c27380cb05be23844fa86bb0c162f5c2f98bd481f7052c01c8147098e133c1e38b431f5604aa070c14704d62c82065c14b028e2d0c16f80ca81b30d6c01c40cb828e2d0c0a586dd0a9615145e284e711f501762e487da80b7165c75b40478afe20bc2d940439f02131c4b04039839e09440218f9d028e154c2a583ef007e0d7c289845300761b7c36e854506aa0d3c05d80b70172139402d85610d3217d416b8287095e00e4023838d019601745b340cb8a2600ec2a985450572)) (q (ReplayFast.packedGroup 6 0x36479b47f180460e941c6468385da1a0a3f6c4a1090300b41c6447f8902151c23f47d781b609121b8c59907a614e43b7836d08860dc430747c38996167c77f40db830e0b5c06d467d8cfa185a090c1f702411ece16f84cf1dcd1d1e1f080c28c6b0b7c26786348e67006c3eb46598cb21d7207ec59501f90d6e2ce835a850f156c14342bd8b2a0af2221c5990e6502060db8080869f084c1a7438f871e110a19cc20d06711c362b187468b1b158c2c644fb804e1c320eac6051175074e0ea835103a5139e0fa84e683d317e40f444f185da13c209bc4fb026d1e7e015879e8f3702e43cd469186561a4230ec4bd0c3911a62b6846889831594260433d866e0cf2075c56d01d503d616980f482e712dc0b942f781820bda2a9c32b0aa5160630287c2838300ac0e0450f8c0a1eca052c50f0149087610e85808fd7131c24284108fb707d40bd47d78032328a3e6c3130a0e0c623dec35f1e750a0614081748f6b0c0c14647a585c21b92276c0b904b513ae276853f09d51cd646e87348f3f15ac158819e8f3717fc154825a8d1b0c2434683148f1707fc0bb46918d221df629283728b13162423041df83ea077a084c10910f51dee55285590c2d1dc62b5856088a31a6c34c85fb08a11dae2cd88de8ecb22642ed47618d7618e23aec3e3078d1d260b4816500cd1d1e32f858a8b1b197c2c647438a7617623a0c4cb1d3116d62cb85b48e7b17d434e472189121d9238fc59d05be134443e86bb0f991c6e11282028d5b13fc35646d98dde1b620c7c503031d1c461c9873e820b0b2c25f81048e1b08540cd461d859a18741d9435b880208241ad442d878e10b479b47038bea1aac34d46fd85da078a19ec53306791bae13e85f90c491b9e1b087ea8dcb085c107808a8dc7187c16686248dc302f412e82c104bd0e0e192817b070605e2120c3fb1cde3a3c43e40d9885a180406c86010f36090420946df88e2111a36ec59515491b4e2238f2b0d111afe2fa86ab0d361a5c19a81188a8b0cfc17585510a891af60b4816500d11ad62cd85388d4f081402c46a38b36257a342c27d02f119de2ca88508643166c190467382d2058c338c029081a0242334c65f0c4116d635085b48cb305a42a683e300d9191e32f85908c8300840df8053058a06722b9c4310ae518de0df810300a518ce16482c1033918660ff817a87e3071c04581f107e2078a030c1290a060182260c3a500460e2a143c58d0b1e13041668619070a17fc143462d880a0e4c1ba462b8b3a211208dc2270456046a313c55f0c3e188c18782c9011518461af85470a920eaa25ac36306be12d4251460f8eee1d2224bc01f01ed03a6060860501d2097c1948159092e183a074c60501820cbc07481590c1f149c208460d899e111a305c40d078911f623e87d708c10ed62b6802f05163e0425a83b48c0f08ac15c847d051517b62b58f4c8bcb00ac155819e8bc710c429184168b9b0f8c0ff806a8b97067419682c1006902060108081059605e20a4c1f303c5020602580810291171613883c90a7e14041d8869c8b27164c20084051c2516ee28083188b670c64312446d83b611b22d6c1e303ca07c40f582130115164e66683fb199d13260f984c88b0b15940e4802302ee07d43bd45798ac63d32264c1e103c6038426445738452021c058457183e607d41f945578a7e0fca2a9c5250d220cf22a8c335065607921a3c32d068d152e19a84508a8b1a6434e85f5079114be1e28f3707163e041f7c52107dd14760fa85c08a3714b442944c983e61f9425484c902f5144e350861689f3132c3b844e783c607840bb817b09860c0c27344c986061322274c1e303c2139e19384c9844e022a261c17b059205da257c1c702ed0176223805d0c2912b60e38178895307cc3f282c902f5121e2968158851700bc145447d8872118223bc1b702ee0c2c0bc446d837205da234c02f1f01118e0f881e287e30c0c0bd43ed87e215241f6445b83e23c9c186817a88a7192c32984b70765114629783b0859f0b3c076444f804206fc0cb44438ada21521cfc4cb073d01262618048885f1224365442b83ca0c140f04415838621aa1f7c4b501450f3e20083be873f0efc79c8448873b0fac2df439b83f2048617281e280db07ec3cb806d060e04847bb438f8ada00bc0f2819b03c20c941c1c2c306b10e060f2835903c10d76200835b877e1bf403f4359845a0c14045435589a21a2a19dc33b0ed10d3e0cb8347864a079219cc1eb03c10bee01382fa863705a40b38021036e012a17ec16902c60bee10a808e828f15a40a342f78c0a115215fc5bd0b7e0c3c15dc50b06290ae6217822b08c10a2e2b6838a85131704142c5bd04a710d423042518872116a120c4b3045f14a4061421d9ce239fc1bb862f030907a613e8258839f02a40c98069031f0c447bb418b845207820b9c6410f69057e05d849d0bfa11520a5c1e503c20c141178202828f00b42508f8081eb13141d940f181e2000407a411b8aba163207dc4db078d03860f0832703c5036627f8505082500d601a8822814700d405140cb806a1962061c0350aad022e01a835c80870a2c1a48288807f009408080888077118422d822b007307bc0f04035807200d439e803b0dc61b8401f804301162f0c2c583a5079d022e01f8039006a146c39e804316de00bc0a38bc50b2a) (ReplayFast.packedGroup 6 0x1b043528273091a17bc3ad438d8a721dbc00280010ac217d4684846f0cf60e3477f49d38b2a27462118ead139b3c5c06d4889800209147738753090a3a7c4448f80930b16644c249618cbe192208ec019138a00042ca8d0107a6258408e498587a62612071c0e30339272e00081b9033a09240bc47cd8c461f3431049c9800a3d2a4e3c00f17f1220623b8881036e202c0ce8179044a0cb4319808a8b971f4c0dc81790b9605da289c26b0a25271600c80bb13762c5c26480151269270e2648015188d270658284c9002a31124dfc695137b0cac1d849bb803225724dcc50b07e5269626481f30e91214e00082fd85fa08541c7404980921e7c4d281470a62214a4bec17912fa06724dac2df1d6926c634f89b093673ad414982d7116a079413082051d1605e24d8c2610c4926be16f86f2935b15a47a649ab87960f124d4c0171ad91d361358dc48c2b1d342ac861491d302e447449a7853603fc07849a5828e0124046879e934702e467d460f822a183c12148518036341a3f6c29b10a1128600d895c86f70b7c0a040498562128402487ec81a700041bd80d30926013442785728093067402480f080ff082403f498183e626040a44861917a21843cb49a1802a31aa4cfc26b11691f0600c87c0933b16547b5487388ea35021f2c3e510e5225e2ca8896933716742114999864a265e3198282932b13843ae49938b3a100475249918b3a14e24c7c0191aa1263627083c68a7f083429f498b899e3bfa29fc2130a7d26260008468871b1214263838d078e0e441e5836c930f005461d486d802a3142427c84f09ae134c43646b3899a02d2337c6b3090a0e347c0839107ea19ba4c2c4cd0239260e00d8cfe93030784430c2d710c1213e79b884f078d124624883a3071925fe5b2844692fb0a3c13088b488d31034339852e87df068415e428b9e6e0a2c1e243c180363402145c3c105160fbc234445d817211724bdc0b91a4119e62cc867892f334940608d4c88bb02ec7044251803224c211bc45d04a208dc11a804e8cf30f4c33c42c7858e0eca49cc0bb127125de1fe87450cb5225e2f0889692eb005c6984973817602dc6b84971817636ca4b7c0b71ad525ae0088c8492d302ec6994965817634524b1c5990845025e00081e5012e0b5c78d4961899a2382307c2b705f10dc61e985391d32183c220837092bb02ec681495b8176356a4acc0b719d519e626686790895255e1fe8442889711bc2254955803200546204953803233aa4a8c015189d253e00c894d802a31324a5c5971aad252600d891a928f005462d4945802a310a4a1c0191a011f5e78b85eb0fad211e00a88469283005449d493d802234ca49dc019189d24e605c8d26926f005c62749358176313a1d7c3f5075d24ce0088d20925f004c497493198ca24a60098928925f005c624492d84da389a2eec5dd0ca521e609d8878925702e46234929802233f2493c26b10f304cc43c413b82760c1c492c31103c5248e4918015002234da491cc8b0032314a48fc91f002a24860088d3c923f324400c8c58923b133c16f89029237005400c8c428e731ce43a987d6923311c42378d62922f02dc6714915816e3102489c7ab018223ca488cd6b121f005c673490d8036368a479c8f31b39242e69c80171b711bd600d86f48ea3006c3a849098036006468449078032349a3d5c7ab1b6523fe2708f368fdf17bc3f748fb801a308247cc01b11e5201e4038d0491e7005c690409f8796027c1ba4807803236d230bc597100d08fe11f8616909b0fd4426418589120a4c479818491ef165c29c47178846257c2f581a10e2e090a47ac5951a6d23ce41287388bbb1ae42ee48f18152012a476c0a900cd23ae0078c00900b1a8440248e9816e3392471c4cf0b2e3bfa470c0b719c1237e05b8cf291b71de43ca882291af02dc67848d3816e33ba467c5950e2123261c98c14918b08543cf48c38b2a166c6f448c18b2a346245fc00f182d016e16f805a9177006c69748b385be165c76248b18bd61ffa456ccff0016303a455c0171a9922a600d8d30914f005c0068bfc9137003444d48a5872a0dd244ec4751ccd226e00b8bfe91330bbc0f14891801a006c44848978bb61cd447a4893801a224600b8bfa911f11bc2388d46911b11cc33d488b8036220a442c01719511cce3998cb91107005c653487f896611ea43dc06700d614347bb487783da078a439c3e7018521b608580c3080e0f12427c40b02151c66033871900dd1dee00083a500a11d562ce875487bb0f8c1ee886e8e8f1a842cb877a83330a9c0cc43dd8a46213c2a48416864b0c2c18181e284970cb401a410f849601ba086c3250115042e1ee87468213042c084886d021a22a2084c10f0211042e43b89710216229a438c3071eed21a63478309062908be79b842d045d0b3e015829b059e067229fc08b053a2142241c53f0a82120a433c021033921460df819c88ab1154428841090bb0fec38f48598b2a14e242ac2290165212e4258cad04ce334a428c4fd0905080619a837283fb08040fe808a909f148c0368431082d212e134826d19490ef626683bc908b0b441d9483f8d421b4a41ec0c104b50e8601683a109260e3241cc4fd0a0a0f1a1dcc3d307711cde39b807a905f09a440148258eee1724411c37907ea21a479b480d85de143a06cc4db01f6))) (q (q (ReplayFast.packedGroup 6 0x34e0698357111106e60fd83e30b7d059e16b87971289034e00c80d282c7166c46540d3803606bc1ab83bd0ada342c0698d0d05be133c1e6859b0d760c843458d01090a1fd43ff853b0bd60e2c122816702c606e2069c357008a341c42983bd020e15b4000839b11023404580838f0516003c106821308162fdc7b6815901a6269a2edc5df0bb5222600d8cf8910316743e743bd803623821abc019077a0d5c2b6884d008a1d7a426c4e70ce60d1241fcb631d5d1e6635589bf0e05186e355862486af0ef430d800108d201140be834500321d7a1a2c4e703ea0d141ab821903c1186e00c823b008a1b3c30d8d188d9f02dc00288808c3700043ad883e891b359459484e688cf0a4c76343bd877a011423385650b3a0e744c74467877a0064022846704760f42233c59d1aa10e76273839d0aaa00ea1e8c00509ce07d41e880c4877b00641de43d59a322c1427343d18ac215342aa817b0e920fac30d85c0879b1334000871f0d9e0c821dec1af109a01141b783bd1aaa1fcc68943bd9112108c78b85390b923a7c26683bd0cd63a9477f83cb07a20f541e6851708ce238c4d9848d0f322cac59384b091c7346427386bd158522262118f17044226cc48b439d89ce07d41ce484d803215b411d8005016e2134440c4e703ea03147a5834d868a0d3417a81e2909b00042b6875b10990e762a685550e920e72426c045107f003c60143538b36380a062c4e703ea0d341a980c48fdf16742cd8e5e8edb13343b683bc8e17101c2058693018506be0228015003600640d7895d126a256c132c1ff0e92139a0d7c569000a15842fd85f3002a006c00c800f035e099438587dd899e0b7c2cd87dc8ebf248c58f84c88e1715a400285610bf601146868b2f09ce359a132c01b0032011438588d6835f15a431487ef107e11bc09b80491a3d04de16f84cf0c6a18344bf82650f1e1e5438985eb022a091418f82950ebe06bc09b859b0da520fe0008d1b1a121d6c60247ef80022384337875b122d1f7600c801b002a39ec7678ead14a63bfc3898eb3052211ac08a82f904851f4e3cc848c8f53099c23886348e1702dc4708afd09cd1b062cf84cb14a51a9e284847a809315a400080b700911a4e1ef84d5078d19e61358634808b006c02245af8a560dca223c00111e10f0e05d8d5c87170a2c1c783f50d4d0d9605b8cf683730a3c078404580320e2c4d1838b037201142b285690ada156c4e28d0b1a0a16542f08e7b0dba3b3c3c085a311ba14f47598efb0fba340467c8eb510060b5c16f82611a1a0d9422384c71e6e213434e436588ca11bc68486230c4a195434f857b06ca16ba1c5c01907150ed600a8b290992315a1c5c0b907162c24264838d802a24aa1c5c0190b2a0e2c3f980450ada27021c5c019138a16540dc80451cf61e043ee88dd0b4615942b4856d0ab634746aa8d610bc20e2c4718eff098e3cdc1e383f5081a0f2c07e85d70b5e082435c869f0d2a337a1c5c0450ad215946b0859511ce15d473d85a306d60da4139c59504e5093e2e487388373006447080450ada093c0dc88e8849f01142b48221816e33d20dcc59511ce245c73889b2823b11ac2338220808b00644e2811d008a06e42ca8ee91346093c685838d1a1a095626789ae849f268c0028f4d0be6343468484cf05be11bc41f41b98032011447040478e161d82022c019138a047402282550b0a093c0dc80471a2d095612781b9138d011e2ca824f0372000402383f501fa08140f081e703e619dc124c3d91889011e36e85e10a7a1efc7678efb008d06e600c80010eb606e44e588eb00021d6c0dc89cb04aa0fd400080fd040a067c0cd8249034205ec15e81e706ce19da0dcc0190b420004774838b0b961f4c2aa885703710e2e0838ee900021d6c12a8407071608141fa80fd11d50e2e1c781e503c210ac1a2854d05ea15c434983c684ab0ed42aa828a849f006412a89c0808f0e2c7c08391090a011c127844884ab006412a41b98b9606e41a6828702f109562d0800104aa172c0dc83570aaa0d340bc845f050e3ba212ac0010eb619bc47487a911a5047608e8255078600043ad8019001e19be05b8bf48ca31fbc32843c3938a011408e88810785095605c804504aa006448b4255800a2714022811d07860f4c2cc80010cf21f74337878308d611c42d48eb31a1e005412a82df1a363d2c68f43c387860064000875b0d822ff43d48d4f162a172a440c00113091ea62ca800107320fbc4be475b863622021e1c0191a2509ce2f0804684ab1334307888880b717cc12a404584e6016c022424f898e0f2c1e1405b8b2a0064127805b016e2bf426480151229016e00c800108d2001400a859508463c5c3ad88cd034205e43f28261188e108c78b89b318ae016c7a68c588eb72b7c2648c3a84ab197c311424f9dd2093c12a81790f520792022c9c500021d6c00c89590b320f4c05b89d5008a33da4eac0b707a6166400289d508de3d2c67949d5800219ba3adc273138a00044c280190eb61b042ca8e7b0a723ca42e48d57099e183416f805b123a1194379868904c2354c6aa869f0be618923adc0190d8200142ca84231e2e3d344d98d548d8302e469245ef83e605ea139c01911c200644d189c5023a0dbc2ca8e7b0a723ca42e4838d1a1a133c48e82df11c6016c30b804102821a2c3448467056e) (ReplayFast.packedGroup 6 0x35ba41ccf5309a2133c6e547c785ce2b02276c6050182104a117c839045d0416060815f093a0aa43cd8497020a03c2167c68b0cba1f1a14bc297017200ac16788d709d923863bf853b00b1237e492812891af0a6416580ec919f07c413c817a907b181441e4867804e065a276c55b09d9201601582a5032d0e0e1c1825c8ff317dc20947f18ab60f1c20984110a0a08be259822e8ccf199c26280f301de0cbc15947ed9eb604a23eec4850ca519a611286688faf15a409f453f8ad614fa1f8c1c507e10c6e010831a883f0d8420f478986c239a23adc0210eb51da6484890a81030d44040475f803e1fb2248c56909211cde00a89288113007404443a18aca0e82359c5650fe119a60978333043119661b080068c7300bc2b6875a8c1f0d7c74b45db8032311206dc1f502f6036c0bb45d986c23d322e8c5f50f790bf601782fc8b971aac34a457b874a1642264c4390ff112361b0849a88d30d842b38f4a87ab159c0e1886687830d7c06343b5826e001a1d4c01916010e761b08578871b003c60d4029805211a21b4c01518e50d5e00a8c3c868b17cc334417f8bb605fa139c6ab0b8104de00c8137002a006c47089a5122909261d4803e82cf040422341378032059c09b89a50719059e00c8659026f00641398737026e059c12483450b3a1b2a1a2c4891a260d146a7839d119e35421a2c001162a172a139c13705261cdc24487d70ef21f8c1bc86390ba2108a09bc73704e6092409b816706d6239c6a780150aea0e4c1ce8d510ed206843f28c4c84e7092409b81670b3a0e74264424982ce1b3c1e0413782ce001409b85791aaa006c68586b30919060e78b878882ff39fc738837504aa060a0b3c17f0e6e059c2ca836882ff1d7c09b81af0e6e059c337801b000a05fc7a586ab07aa159c4a281f506720a220bfc137035e006c402416780361cdc0b3817f076a342a0bfc13702fe0d1400285790bda345c67c83930dba0af429e87bf034209cc3f28248868b00143ee417f800a16841ea85ed06ad059e00d8737026e0d14307817f076a00142bc81670726165436e85390a7a1efc3bb809f04e5059e00a816682ff001468585791a0a16542f086dd072639ec21187110a7a0af446e87d7090a15ec147817f0caa1764465c6b90c991d7e00d860f8ebe341a1abc48d1a150d1609b801b035e2014355817d000a183c2bc894503ea0d5c1a24805847603144a2466f891219ba3eecd650bda346233dc29b089d19be14987d711b5183e09b81af0b9f005462b431b88ee0c6c0db880b03d6173a264c5951aa10d960e682d482cf2c6c68284c918a104de09b816700320d921a6c5d10c71059e09b801b0032059c22280b9069a165c1b4860f04410da629c877709120ddc1b4867a8c1f04dc00d8019001e059c22280b9069a165c552855911ce15d473d85a30a721ddc33788e10c1e234c1c9837507ea09cc1fd83cb078a2562307c005039214dc0bc88df04c220121a6c34d11ad173e1a7808a869b238405b834c88bf164411a845e888b02dc67443bd891211121c5c5cf0afd04de09b8015003600646868b2f0992316209bc137020e02e41de8597003600641c543bd826e02e41de438b93460d341c543bd899e0ef400d8b091386268a09bc59b122e005409b860900360b7c2678eff1d9e3ab423585a91d66183a0a0c489064104de48b87dd02fa0b7c2678015119611bc0a081369197006c46547dd8fba006c471859700320f561ea8cf891c71f7447182df099e23ac48bc471131523ae0a088531a3923a62f98ee88d1b093c3cb875d0a021a32471c59b0036133c52984cf077a232e6848b23002a132462a424f83f6093a2e5c5670b95214e2f988531dfd222623285f31099214e2328ecf109b3acc32e824313621a223b8c5f30ee10f761ee875c869b139c0fa834c909317fc2b18ee88feb167c1b5c4cd06d63bfa39bc1670e6d1e6600285608e6f2c4400a8c4b0992260a365c48907f61b2a068c3fb01a10f462678e5082cf006403d83d102ce19642b68045109a0e2a368c59b1ba9177e35d868682cf01ec1e8856d0aca006405c804511d20e2c0b385df0d9f13342ce8eff0b3a13341b5c36b1d31196600d89a28bbf006c6d043d18172006400d801500f6177c67d84e707a2196456346bf83f20b8c0f142a3854607a2087c75d07c607fc0878618846708cc059468f8a560c72339c4cd0f2a1e1c36845df808a006469543cd8ab61aac381869705120d0c08c43bd9dfa1b7a1c5c0b91a550d5e0f0820f051101ee00c807a84ab0684424424f87c617020d7c1fb0f2e1d741f1868f0b81036e13081a11dad01ee03d84a100f6036c022895b0ada15940b3c84d0739036e022807b12b608ec367407b803201ea069c0db1da501ee00d807a812f3c5c0c0407b81a60d5c0d7824f0ab6159402288e11a16341c682829304aa343404b8d0100f612140b38001081a182c3398f370712135c05183a30f6d01ee685829300f6131c79b840b081a1e646518d090e6e3b1a03dcd0b08923b9c3c682d710520e2c03d8d08812f238468582551a1a13342ce899313223ad45298ea51946174c16b8d0907ea1afc04b424f81a60d5c0d780451a16341c149824f1a0226240b3cca30412059c4b6424f8526238400280010f9e167c6868f4b1a12093c22540d38032034a1c5c6bf03c9)) (q (ReplayFast.packedGroup 6 0x86219bc2830c45094600b8250829b147c0a6432b887a16fa051c0a308e611d470441ef803630ba01bc1ef1c2e00dc6cf42738032323a123cc190016342a0f7c1ef04ce09a46a341ef8e9a33fa0dec7d30961049619a83270d2d046629589bc81f31a6c292869681ef135c79b403b8bea1aac2e5861f059a00ec18581ef01160bac34b81e5066a00d201dc5f50d56187c13985bd086a091c1b08363007603dc2998337079a1a6c35680c30cc2046207bc6ab0bea1a5c19584ff0a4e0494272403b8bea1aac30f82730b7a10d4123835f06c603e400180050aba172c21a86ab0bea03dc0de8697007604320dec2cd066218fc24c81bd076103e625b8553065618f407c455389fe148406142478bea158435585bd0bea187c2c183cd0d361a5c31d8246879b0bbc2e585f50d56187c18182cd050609cc2fa86ab0c3e16f421a858902ed091e2a983cc837b1aac2fa8543037a149434b810d03de16f401dc5e9007506f6166854106561c0c19886c7048e043443182b30bd206f42c744d38a46134c20380c2891f03041548131093a1a44247461d87f61d14737448f907a18140ea82f7091e194c2b1861c855b262c125880c853b0bb445186e103c509ee156829d011509de13b827b01150b3e2cd82ce924b165436e85e112cd21962fe8410907f133c41f860c90031e2c08788650b991d463a887578eae363a3f6c0bd0bfe0bb415c425785da095a3a4c35f005e1b1603d80068c670d240fb8748833700bc2b6819a846308c42c645f183c61a6428586c489ef13dc2f8461b800a1fb2051cd271a5a11bc69040558146135c02a45cb8bea186a247c5810d2219321dfc20901f90cae2fa85ca831f193c325832b0b5d0456492819f0c6626c2064c2df09a20efc3c185a91d660454064824280d301a40c7806a873f125424f80c282bb2164202880082b702ec247810101e504460ae815b022103ae2cf839e81c700b42b680e301d5021e218808693c712143aa473b83e6242416b873a88b7116c43d45bf886e16fa0b2c0c102c9227e4ef89a5113d0ebe2ea83af1129277e4ef8019002a27860078be093bf277c5fd80091891277e008800b17cd27764d8817a93b7100407e49d9802234ba4ebc275006916ae2ce85ab079f16741e7435d8b3a0d7242ac60310a927560a1848501ed272e0158196821b0c0c0864343844e0d441a1838092c3158c4b0461584d61854401485585de0ae612e89cb04bd06e645e81b9057221ba043c08710a9272e16081e503c60d1c01a44218ada108221dc051009610ec1d540e781ce04ba3a4c1e303c20ba417187488903124c1d184808e93083404544ed83aa08bc276410581721d2407481048197095c06581e28dc302f412e86e10069271e161808a938b007c05b86588b1308d42c4453f804214fa4e1c2f5064e0782184c30901151f461b183610a4a138a298c003000a14c429480ee82cb05943e849c18e3622ba4dfc3050b0f0bac04544998b0e1262262c4c505a60e124d8c303064e022a4d7c8ff09c20bcc22849a784de1f624aec00f002a2f8a0eec34b067e08640ee415582aa053c04681e508560bd2464cc0f11923032296c52d0945245e48b8158925b02a479a491984d633f2470c6d91b66376c23a8d02913b134c1e3484f91c2213c48c889c91c338fc72484731a6d09b6470826704da388a470cd5f04d234a246fc01b11ad213e69b89191ab51fc63f8826712591fc669582691ac51e96012814f01dd1d26082849d026204940ea474385c6237a385c59b080223841df41bf8bc21d0c47341bb837606fc04546e5874a008c027439f89963a921c1c3fd073d05960b2838289670594259422f82ca08ba35ec1650fe1092e0b2824a821b059408643e582ca0f92313c1650e150a2e0b2828a8a7f059429f45ad82ca213a06cc16501b1042e0b2810a83fb05940fe457182ca1e921f8c16507e115560b286268a9b05942d644e782ca139a297c1650dc90e060b2838089d30594274435982ca0d621c7c1650a5d062e0b2838e806b059401a40a382ca028a065c1650195030e0b280c281170594045413185523dd2058c0b10262062a20cc0b90552125a1f5c56b1e490ea6300841882d30fec43e41658d7a05941d485550a9a05a43a483f282d305a435e83e3135d05a62a685550d7a0fac4d3816582d205944d88f270ae11af64ae86bd1361257635e895c936326c4565439f8b3e0e7a4d9c02f0cb126be4d780151363004458649af92ba2b2a4d3c6bd07521d224d1c1f502ed263e30182ef04bd262e177858093131004105c59d0415261601586588dd31ba403e498383560af22b8cb4f002e2c321d4c5550a9a15c41d4497f803e19621d4c01b075125f61b08e8492bb006400a8ab892b317fc12d4945845a075a3e8c5f90fa124ae0da827502f124a629281d4833315ac0cc4925833a089c0cf44b38966141c061428d865a0c9c1a0833f051a0a0c2fc825e922f0cbc0794915861e0c52485c01f01d90f464858d8707a2393a485c90b1cb213446c4490b899a132c6c54111899a0442484c1f303b907160f581c502ed0e0e2fc827d07050436160810c84970b0444c824b0dfd19e62398678859f016435d82ce91d70ac4015819c91af235c471c8e3099a133c71d48e39c86134471848d79b0a35ec2658d78907320e46b98d710996) (ReplayFast.packedGroup 6 0x3acc40142ff879a07820e6ccd919b622146654093835e226437f8063040a0f141fa80171a6e225c69a40558746153c2b284b70d65014e0298013002e00345f040538ece03dc10d8023039a182c20684ff062e131c17f83db0186015421b83890ce2024c24280d7040a014c0d08f1e85ff103401183a309260e220e6c76701ee12e443583db0036073430e80130c8a322c0d282fe839b130420380b10982101c1d286b306c215947a586e5039a1764398845e89731d9c0be80230a9e0e8c05884b90207013402781030686074225cc3a300461acc25c804c8d1b0e8c01f46458036004c64442598c8a096210dc68d0e521ee410d823b00360034489843518590e1e00d89128437086c49b40f7881603da10dc56904360f141c3801b002e25a432c421b87c6086c00d8e411c7e221614989d28f731ee4394c0bb01b11a361b087291e96107c2b085d90f12221472a8e571c2a09a414988b50b2a394c34689e4910b1e244f6888507430e842d64885910a01ec4f349ed886a226a4f5c00d184927a60098c7e910b31fc0088d268e53107c3dc8029110a17643c483610ac217d41048729034a257c2ca893700361a3471f49e78026321a394ce651c3a398c14984671db21ca249bc013126d27960098c928e17082438549e1826e35d24e6c01b121d1eee2ce87ba806b00d40f24059841201623ddc3fb0a723a943bb87ba93931de473747078a820dca27dc4fb0e0e085414d82ab0701045601580b902291e463c88538937b045400183ea937312243aa49b1880203aa4d0c3fd028a3a9424284c710c915ee0e1857a8497180c3cc824a8237046c01c498f87f603aa4c5c5ff031e097a3accefb0eb221324b3c1310552063a247c49d091d25861fd895d82fe239a125c24b131d254e00d891082ff14ec0bf48b78526267a392c72512211f7e3598485116d1dd61e987de8497092c0028e688e4b006c392424b8c060bbc125825c8a3703b428d80f2808f011c3ba41158bfe0a9c08a493d83e214ba2c8c4c90b2124ee1b1885e891f123c0ea44b7896e117a42dc9531af1120e241885a898b13142c8404586be011406347739cde0fec3b9491986c214da158c2b107a91a8e10486a2922f166476744bf878e10b44dc44bb897e12ec02648b987f622e2333c4b70cc2199a3d0c7a117dd17f648b80ee882717f4209822f10c9236e1cb8f0d043d235609b804500f6387a30ac6151a5d234e0fa81e2858f19241638652911f0d2c10c474585be090a204c4090e890656012819490f3181406082b88e1f008c1c446bd897611ea214c411085217dc24143ab88660eaa1acc60506b113a605f86bc86b30ae438782e105ce0d6427448738d36046434a48718aca3d2a435c3c509a60f1a27fc60b09fe0c5a434c859080a2352376c47304d61bb235ec4dd0d79218e12f830304b50f7e00d89a087b70f7c1ed80c290a3004463e4841927a321a41ec0111a7520364068011002a34ca406c93b190d1d063a08013001230323a0c74118c91e8e00d87a2870b0e1426284b701e520063cd813104ea0b9c04547ef817221523e9c0c101b1196e244865a8f8316543f747638ec6223c4398e548f4b083c10b80351362078a3bec20d05c2022a3a6c9e118911d060068be688ab127422a43318bfa10442b183308e37121444a45b98912236a1b6c01910a1027e3bb876f013e0db2126c5990499045608a825a86130c9c18441dd83ee0772189c3130b721c6a387c2c3059220f2279c1bb10d5115e22b84f30e1e36bc6da87410ac636ec3be848907ea3cdc26384490b921d323bec48906f21ddc3a6c70305261ce23a2c40f01851d066da85671b1d1ac63588cf88e1f13cc4b840d38526034a358c01118c513ce35885630ace13cc377c0191a1513ce09b80bb1b2a13cc149801518d621844e98dd889e704dc3e0445789e6115c6da8d05008a37840dc86ee88af1594387800508ad1c3e6d9807b0f81115e2b084570d661eda377c01118d913ce27986e1826e25ba279c137000a1b846dc8db50aca27246de84cf0dde0fd42068cb90e1e36ec2798d9d05be0b3c10282090316363a387c0050a6d1bbe2b28001071d1b8637081370dde1c0e05c8d9c8ddf04dc48c46e18dde18240838137087e36d405c8d9d0c6a36f41d08cfd008611fc2d6887918c91b1e00b8d228d5b00345f84691801a004c5f2467f802e344a0dfc595037d18fe31f8e2109a2386231fc4cd099e386a31ec01711a5177e14985de8c77005c4bd411f8802262408f899c8c47004463a461f899a264a30ec013187d185600b8dae816721c42a480b28bbb0a3c2ee460785263ad44e684228bbf3b5439445cb802e34ea2dfcd35002232222d5c0171a79162e0d588cc88bf117c2c545759386078a198c65f0a3e193c198877c822b045412f421d872e06ac2ba821c8b1f0894114887a8b130ac433f437787261c3c42083768147182405145838b3a18722a9c4010b5514ae23986148a4f167c3a044f98b3e13e21dcc59b0bbd0c8e2cc83b8809301247a0414d86460532292c3611001056e00f815a84af02f412b451f8be62582272c01b12b9109e05e8426896302dc3d244998a0221a2098c0b9026110562b384148923008c248430f8cbe17cc30f830f00b511d6327852b0c9510f610680388337181c0cd4435804619621e6c22901c2)))) (q (q (q (ReplayFast.packedGroup 6 0x1d1233fc0bb0cb1120e00d85aa8863250c6d842f78cfe364a0eac1d509060bda034c43100d11a3641e8c8e8c47188c68845458a8a006c37746719b1e004c63a466d8c8e19a64d289de8cb716ac6de464791221eda322c35f01761fa231ec7090fee22d231dc89f183a002463a425184a2252439b8c488c3b187400d87848c3b23ec6ce45df8bbe30fc0088ca68bbf00644c345dd8b3e26d21abc09306ad176e3d0800d0016328a2dcc847126631f22c7c89f1842002c690457b802a176a2b2cdbd003234322a2c5cb1b7514ee0bc894502f5143e2cc859f1c9901fe200807e89e308243b544e58672022c13c82e10a1d018617684f1119e0182262c1a1134512de2ff896689570d2c2c740c98b3e0322204c6e112e50f862b589bc8787084c3be413d8ac604f21acc0c106b10e86272874087170d8c37c41158ad604521c3c56b11d5025e0b58096853b0b7c336887c844315942bd41cf884e0a7419688a2818f0d7c06387a2831b0fd446c41898f62025e0e780970a8a02ec04b40e7817e039a055c0ab0079025e04b87ac830304dc6974097812e06342dc4097898a16e41c3818903021c9445782050c7a069400b8445096e266c04b82208303005c0c483870b7213141d081a5099a04dc000859d1322266c5528ea50b923c5c29e83f50892121469784b7071234ec1c8838b03010e8600b81371a690e1e1f08409031b062435b81a50b3a033c4af84cd040a22bc39241898a7606241c383a1000a15e400b8013126a0f0c1498861031a256a1d0c4ab070e14ec00285790312176400b801b074234ea255c1890a7612ac2ecc0b70e49160e6a0807b1a650e1e29d84c5070d12ae00b859d095513be2668582898b0ef429d44ab826e34bc006831317f50ef609b863a831314ec01683bd0bb206240028579026e38e409b8e37105e177c0068753034230ac2e484ab1c561c8469844ab8aca1dec1d284c4883b04dc4ba43bd8a7600b41de80bb11550ef62ec853b000a00b42ee8579026e18245ca8b931c72122414987390eee17243ec8379077a112420e84ab080613bc00b87a68bbb04dc00288711c551766016853b0b72005c4bc45b98a7604dc01689748a77224429d81cf005a183c1e481cf115e005c45d859d11ce39fc73784850b7113262ce8960825704ac264858c8b73053c258874301fe14ba2c9c60f1c29154e2ce88b88a77073c29d87ad0a8b0d8c74288908a771c941f084b90813003400b801b039e10243078c2889ff165461a4231839608c20e7c1cf0e4a02dc27f8017003600b40e7872502fa34c41f784c7019d13fe00b801b1a5e006c1e0889289bf0824202895c81cf0bcc1b184df01ce20c2260c3f5028e164a1f7c2f3115e19a4038426f84de196a073c0e7000d073e1f780bb039d12e626680ce896f00144d644938912160a105c3fb0415111e00b893887df0fbc44840d39e2e17ac0694409878234ba1f7c93b039d0f8601683c8874312241d0866a839f222c3d6802d039e0f2600b88a887431e542f5878d1ce2210c0b78802873b1a5c28083c8831b16640c6431380460e942b286cc85e315a4124c0230f9d073e2668989041210042ce877f1d3e154c29d8764830b16643ba412b8ac6191a072c0ad10f50366202820902fd023641781bc805b1ca40164053872e260a016c02d0f62023406c8053017e2732046c7ad005b0394016898d11fe13840c282f3115e01c40468065025506160be898d07c213844ca82f3115e151443b8218805b00b4393802d12a50396072802d00fa251c6b5410388ae216201fc0bd007d0396270898d05e622bc0388313135e0cd434c403f89c20d847c882f1000e0394097402d80a610fc01681850216151c0838361004a001c3db8137039e00fc12481011b6a0f8c1c8844707de36da01cc39b011614bc01c40998ad200a2016c02d07420264029839d0cde040a1ceccb9026e003c32c801f17dd040e02984930bf60e740d78db700aa36d42b18102873b04dc00781af073a102402a897f182d124e6dd8137001e25fc60c435786ae32e204cc053126204dc4bf84e480a336ec00a8c70805b014c0c284b7197236bc2d68209005a124c3db810107460144026870f034202641fa86e8896f014c09b800f0cb2007c0168c0e830b014c0c2893088bf15a42ec44578b921ddc2448822886f3a143c9440f8aca00a21d0c0530fde368c1d08d9c881325fc60a43a1826e014c007897f18150bfe232803b11c1086e22b8798830b014c48d410b830a0f1479b84d702150616207840902162272029c053030a03640c4c01b002e25a20c2c0530f59040e202820902ba165473d848513a223742ee405380fa06bc090805306c2041c0c481030036005c44981851a6e34ec054887b0af2079c69a8677079622740e741cd9d0a2fea0c4c07d035e014c1b081030036005c6538d37030a34ec2bc80551a6906162dc8185052617ac0c441038036005c449897b12fd024e0098017187501f600d892e80ab10141df40538ece014c2d681af00aa00a4346801b0fde15a447d800d18622214619405580a6015400d807d035e1d2c104800d002e30040d2895f0b2a300a03ec05307421d9a02ac053035e1d9c2d6821b02fa008c21a849107460154081817d05fe018c1e283f5013204dc0d78093039a0824374807d034a05bc3808e0b1c8a) (ReplayFast.packedGroup 6 0x32e402a8db6813f00b411b809f034f0e346de409f813e047629c877704ae0fd443783a0813f027c45f8db6813f14e43bb825707ea0f141e583f90806108c78b8677124a079c36b86a503c2078c1028571043e257c0df82b5181a2a7c46481a70d86047404f425791b20dd41cb8c0c846f14e421187771e2e176c2c5862d1819074e0c980a70df6201c1b081d308463c5c4518205043e08763828c0e83a702f40e987ed114608144be821d0726269c4af81ab18310876606821d1b75074e05e86fd1146089410c8347051a095a082c605039d029e2188193014e367c6e0823703a604146e3423781820d8421b8dae83a700b43478dc8814f1ec40c986fb0182029c32c41a980223192053c1a9014e00b400f8bef1836041420282090ed63062053c02d0062074c0538105063a08dc6f28cc11bc6092620284f0846f0e5c0d5823711dd087610e88e6846f08dc202820911b508de66386bb198906a600e81a9036330540078db4835300740d48c0d01821814473853911b239fc3b783f513560dda0d4c1ab072e007400783a112be0af410288bd1b6d064e6c981930e5a36347918d9506c20ed46c74193996a36442028d9711b2363a06dc3b70476036c448408d811a064c1e086450352139c46a41a99a4226944284193811a0f040c9808d0c8a1d4c7044193826e23ca046c08d01b6047c42d414781b6051c6d8807b0dc9051e1e480db8492047c0a3808d03261c943228d7b134a317406d8d8509ce35fc1eb852681b735f41af81b10ad2360c14980db19661cdc0d440db88020efc06d8d7e83633d346c18293036106f629781e4836318f406d85991afd051e1248146832716143924147828e023408f8d74828f023431c8725023f0d7c22640c79972276c6da408d818e023439c40c78492031a083c107107237541bd8dd2818f031c046835f023e15a47a68e3b0ac217cc71b86791a61047e08f808d018e38e40a38db11c720a4c06d81830dd1051e14980971c760b7c3d98ed3090a1d3c3598e711d8238ca08fc08d028e092408f4147803602344ba413387b219da08fcdf50c7236c2088c4711a01033675a82df1cb9031e04686451c62023432282491c31028e04582130bc9023606380a3011a04dc307408d811a191406680a3018e041c08888d5023e005463f411f815207fc30c819300ce0f9c7bc41118c8a0234063836f0b250336051808d0de9028e04686451c12167405184e71c1a133474c89a50ff9028e046859d0c8a38242668b7b16fa008c6ce80cd1be2025c70883131c1606944c88e7b0f9e149c3e180eb0b923ca42b4841b09ea0fd41ff866b1c1e1214252835507720e2437b82db0722202405182bd09ed03362ce8645028e3822046c0c706be04cc04680cd018e008c31c84e70b3a047c440856906de04420d4c1b11da5044626685391d9e3bfc7528e990ba6172475983ff07ee13d40888449094a06a475a81b190060b5c13081e303ca12b449e41a9974606f208fc59d099a37e474c89a50ff50236063835f02660334063874b05fa008c2ce87cf0ad21d5c26680230c8a0dbc77f8e7b0a723a9474c84f50e2617241fa841b0222112424284a50a2e0e241c881a9011a047c6dd8eb505be0bfc6de41a99d9e3acc5cd8db51c8a005c41787a6823f12940468db716a236ec29a82bd1d6a06a40d382dd05b206c2046c4a5154a14f47678eb3002e06942bf86db011a1e9a066c11f09ce033208fc0c7023e0d7c099c07b1d09047e06380cd0b0a191471e8e3f0bc2008c11b810706be3a144b4845b07da321c1eb81330276221a066c0c70f2601ec30740c78b561b3c063811f0c7216ac0668ccb098a37c208fc5ab0d9e03342d580c71c1a332c2c28e0b023e082431c8df08b5703343228e090c8a241a066c0cd0d9e16aa178c01118f5033606380cd0b56177430f856906be3d34178859f04ca248464842f1818e03342d585dd05e2187e2ce877b0c3e336c14987208c3f13143bd41838bd6060a262c4c50f0e2622262cf17098a23322eec5ab018e008c1af86c5099a187c66c85991d320f5c4d28c3e8b57092406680c70c8a37dc3228cd70b5639042b4864506be3d3447189928b57191414989811081033631c80c78c8a031c06685ab0c7e006c3c245ab819a092603d83c0828f15b412440cd8c8a031c47187750efa1e4c01185ab1b7a32e46c7859f05be1c2c6dd8569028e19cc1fa8cfd0bd613e406682428b571e4c2ee82f10b3e16aa2eec9931992336c2ee8cdc8f2719143d54775818e1dd43228cd71c1201243228e431c82100438f474b8b3a0c4a063c0c70e9604dc1e04785932632da3bec99319951d2e322874b012e1dd43bdc61f19911dd6011856d1101031e3ba8753018e1dd63228db300460d7c00b876592d2001a3a9c6451219031e322807b018d1d2e6d9861f19711d062588895058a0d1c159442180360054631427b84f606ec21047399a4a0064703445b83e602a422d47378bd6266a398c59d1bf91b462ce86d08e43231c46943538b2a0d4a1aac6bb06a91c3e0f081e3064e223c4e147018df21dac72280fd1c951be672380fd1c991bce2cb8e348ddf165464a46e9914238d2347c8790dd213b218ec68f12520c72374c2d7098e1bca372cdb1001e0f0460846e183160e3c10283f50ed51b3600b8d568d6f004c640469784ce)) (q (ReplayFast.packedGroup 6 0x16742ca8dd31b9e122401d871c814714e43bb811d06ea374c1b389ce80e3044c2fd8cbd0b3a0f9c051836b11b21c9466088af00e20fbc2b182250705028e65e859d07ce1e7c10683570242028c1c64113997a26e466240d992fe227a028c0511b5a03644c78da081b325fc30e4051804a01441f386d10066006429c877706ea0d9c4e78d0080ff10f40514051804a00cc028898500fe166c461836903f61d7408384d50e1d01fe1b0800f000e007c2ed872b080a08dc60a85630a72239c3bb88a501b23022028c0250066044c4c2870f00fe07ec02841138066261403f869300a2041e3ae81fb07c622f41e6806c80a31084337805080ff25fc03f8389020e379c16e8c18820f12240a240c7878e3cdc2168557082d01fe65a866f1989009601980250f5d011e0238e6e804b00cc0c8802500fe031c0898da0818f36842ce83fb06de36ac244842f0e4a0bcc45780a10f9608146c684d9072e145203fcda10b3a0fec0ae8dad0996294c6d4836b11b217cc3928da50ac6197c03f8da7018e046c09f407f87f6216474f8322804b064403f80250066041c089c59d07f60dac1ff872480771194237803b1ba1041e4a18032804b01fc0c886d1006600941b58725029e1d0c3aa8485112a0a3c14f8ead0a5e026a012c02503221b440198dd50a723b3c2e985c91d66041c392883905be0054020860d0e8a294c36f8ead090a11ac15b82f9051e3bd408941078a721ddc0a78743020e14bc0f28223075d041e0a78025053e2254076848501fe1c5460840c78d7e031c0f2818f05d20a7c04540c7842e14bc14f88950b5e192a03fc191006601fc04f80c70b3a374c6c984890526034c3bc87e3069a0de2063c0c707f60dac392836f029e0bcc45787430f9614bc26384d9127e0c4c24282c50961031e6e986071b25027e01386f109f502561b58dd280ff064401986d100fe025404f8dd307f6132c49f84850e821fd4392409f81a2364c14980d30fc6074a04acdd51b3637bc24480d3139101fe10a80a105ae3ab429c828f0eee3a7c1d787250416041a019c0c70e06031c6d98d9d012a027c65c8db10b3a0fec42a8dbd01a2132c6dd8977079e0454242877f1b1e39fc7898e7100fe23341ba814300661064606409f9b6216741fd88551b7a03442658dbb004a17fc1548131084e0b5c39281a9048102560638d9d10aa36f42cd83b706de025465c8405130a363c04f820910920b6a04ac0c7012a36720d4c9d51e5d05766d68dab01a23682063c0c702ba36c42ce83fb1b661164204415d835236f46d9800507220b640ae81af04a1057667e802d1b1e00046db8595111a36e42fa821b10b205743bb8cb90e4602840928c0d05ca0bac08580a90376040402541a99b66166c0d48db107f6132c06884091b760b7c105878309f2222436c41a99b660d6c20484cf05be050467e8dbb0cf236e448c81b903510d6e6db896f0b36133c48e82df1b7205044298dba814707042b380a28073028410a82eb0cf600e21aac73d0be1080e6f784931ba9052e33a8758824b000410a81e1029610ac04782030686037c4e540c7876a0f046d98db107f60ddc65c835b1b7a031c3928989099a0d5427740c7915e08141ae80c71b6e0e6c4728c65024a002429f8c0c86bb01c445782250bf6158c1ae83ef070708642638335055e1f7449f435d856207041098c0d011600243198c6486b70fec6d984cb07060f3c1aac4850efe39fc738837506aa363c1ad8ec7119a050c1478033092e30321aac79f06aa08140a1835c86ef36c41fd83f906ee0ffe17988af029e1f2c3a184c70a5e24fc14f871a87f336c44c78dbc824b17ec03888af07de08942638219127e0cfc19a8333055e049424289c10c9a03c435580f4831306246ca43c187820ed46de819112fe32e42cd89851b1e08dc6da83f78ac6137a1f3c3fb080a32f21dac3b51b660b646dd83c11b620fec2ce842f1ad60bcc457820511fa363c01580a1197201e43b984c70d723d7c34e43c1805a26146c743b59b7a36ec6d980d1076a36c21dccddf1bba21746e542b5998a0ad465e43b588ae1ad21cbc28f06250e5609b89ba872300b42f68d8e80b3119c39a8058871b2364660422f845e10421c4cc1b198e0b746f4437b86c606ca1bbc4b90e490d56242858905b10c7614781d2835712240d54313804a053c3f0889485bb0e5443442db85b21f546dd42d99b6612246dd42bd893a219215ac0d1198d0a3614789d4843b3acc3a241d389121d820dfc4730a2506c62b184b70f3604c4331865f0f6906ae20282090fa901662028058823b10143e240a788620474053411182221e5a0c9c1b904a1047608e859b0b2a366c6cc81af0d610476016859b0ac904461f1875d03f612642e040a7814e027c6df8da1023a10fc6d8813710aa20e40888efe823b37346d88393134e1fb46e9409f814e027c6da813712fe06c204fc193014e027c6cf811d043e367208ecc0b072e06ac15e811d1b4d027e0e98193014e027c1b0821d1ada06ac0df8dc31b5e257c00a8205117a319a0dfc1ab005a372426785e110b21b7473d895f0e12172429e8f29040a0a3c020857d03ca121432a862f05ae371c465868a813f064c053809f037e0d84146813712f90a363818e84837f06fc14688d907ea10144378356851b1c0c4bf41bf837e087e09b897e837f) (ReplayFast.packedGroup 6 0x334409b8cca800300a40c582050ada00147a5864500020e3c1fa84070c3a04fc05388d51c1a03f4705409f80ee027c01940b18676267204fc077136600a203bc09500ee1d9c06d809f028e229a04fc0050bda062c10980f70762027c32340a7822202c4081409f81ee15b424085ad10d60f6c06f407780ee1b544d9809e80ef01dc0178659014d040e0c5820d042603dc2b6839b011619041d183db10d5037e0c5820d042615b4017838f09021d7c269808b097e0b9434c40ab8b2a30c2053c077013f051c32340778c8e008432c80130042006c6978cd51c56320c1338121093615744cb80570802206201cc7670da900ce3638d9e804f009405d8025004e01da014c08d0c39009617e8033004a085401480a108560bac04f889b004e06ec0cb829b01be029c0454033805200cc01c8215117a0e82019c8c5013e04dc0198e2d118a01fc09b85ca8067027c09b8615026e00a410a86ff01420bac16b88af08562314013807f01561c9408181bb032e0a3c0858e0d1c0e1664019410b9d5a09142ce8eb3120a38d2081c137001a30ac36580d18b3a13fa055c07f0052028417582150856049408580ab0376059a055c137001a040c61840338d96383a014c0290f5a1ec2014c09f017200cc2b68029013b02343234073801a309a019c09f017200cc04f813700e6381446280aa80e700cc04f813701a2185404f812300fe01cc0be85d902d202743c182630439048e03f841d013d034604f81370cb502762cf82df099e03440b487830b523acc32e8117048a1a2c18f814d013a0a52019c09f0172027c1288215085607840f2802703da048c17a8341068e0d3c19480331ed1048e10a81e103ca048c09382fb00c60f1a064c013002e3162012c0251b8102ae7088e0f01a2381a053c21101550256064835f012a029a0a2c6030f7905061af83ea8277156c0e740cb8426032a08fc0bd0cb1029e03f811f014d046e05d82bc814f029c32380c9011a00b408d808d004615b44cc86fb0e920a2c1fa818b040a04fc67e8db501fa36dc0d782ff0ba2044c632813b08fe36e44938d6a8237363408d8d8e827f0884359846902e60f52098c02f0ada066c11a847c814f029c03f811f8c8a1b52028c64500a1029e37d80a70c8e023408f81310aca04fc3d8802306be05043628cfc8283050400c867905be363c6dc820912da0a4c6dd81438ad223a20a0c02306be1b1465c413f823e15940538647004602342b6818b071e08141fa87b105be008c1af84cf059e1b140248dba8263047c0538647011a0d7c2068f3701320bf42638e8500f636f46c78dbb05be3b4c4588162823f047c39340a7823e01fc67f8d9f1b9237046b684cf014e04c465d8daf026e1b7c00f878f0f0219644c48dbe826333fc6e08d6d0cf23714267859b05be00746d7813708e21b7c41f86350da61e3c3ca8c6704c21a7c79485eb000e19643458163048a15742af8dbf0d72371c14786250ca61db424a847b0a1224b208fc647023e032208dc07b0869044e35f818b051610f410985730c4e022c1d18636819301fc36a40a780fe22b204ac7050c8d01fe012807f01822154012807f06c61c14012836300fe03242478095014e176c3958249048d032638281a6814f03041b1849b0c8d028e4028297078501fe01280bb004a01fc49d889e812b009405d80a3004901fe01280bb004a01fc39487bb1b6101fe0128d9d1b7a02546d883fb00fe02fc67e80c90e4901fe04a8db11b7a166c1b1807f0146268465c40a386c63a1a03fc3fb1b7a36746dd871f1ad606cc003807f1971025621f89711b3a36f41b1865906fe32e403f8071082635ac26382df012a36dc09e8192812b10142cd89031b7214dc6da885900aa1ddc6c7802104ad01fe6de8d9d1b7601640158d8e80e302fc26e841280a302fc26e86e7085a105c2948428806702a417d402580660e54012403b8a960d52012c0250f5e00ca012c03b004a00cc1b788550da201442ff82a9084e1c941b58115047601c2028c85500a20ad41f380a280a3215403f80510e4a20e410186810129014642a82ed029e1f2c09484c70a06294c271852300a237446f580d11bd901fe42a83f507f637546e9848911a237442fc80510e4a20e402083210f1a0b5c414831d04bd01462fc84270d0606542ea82a1045209da01dc025006600ec02883b704760dbc1f08849014d01c60d880a680a321541b089850032003c3828d0b0e5606ac60d403b804a00cc0c88855198e166c1db836104760dbc01d8cc50fda32c42678a53198614dc08a80a680772154663859b0912234466185f90572073c16b8cb1099e0502012c033004a00ec65f805100e20624019800f00fe304a06cc1210a7e079417584f280ff372c2ce8cbf080a00cc46c8dd703820f5420a82ab041a022c09083de80e3368c2028dcb0b3a23646eb84431bb201c42b1800f182601fc1588d9480ff082426440719bbe37741dc80590e4a365435f807e80a30d84028802d1b2a126c3d14051997e10146ef859b0a721ddc452897f182500ee012803300a20364019803b0b3a250a01dc3e700e2236401d81131292046c1b584430e4a23941b6411b9b9a0fdc17b4113802a2364089889f06d6110c39288af0a7e048435f8c6e822737343cf81c10426083404581211b9a31a41588009182100ee03883e70146))) (q (q (ReplayFast.packedGroup 6 0x6408f811d0276223205ec12318a5018601782ef119e01840f486ff065a03ac4e3868480c300bc30188cf05de02f408180610762171407c4061805e01841254103866a1bfa030c2ef0c06233c44c86ff017a03644eb8258805f00bc030827d0fce17bc4ef4061805e018413e85f90fb60714092817b03e21f34045812f05ce0a8c1d64061805e09f42fc87db02fa05ec0bc853b05a21f32017c4e702622694087813100c2040c017813f123e167c4a7413f928204fc29c85c9023e112c4a7413f90b6006467b86c119e501864d280608263227c081c6690206043e1b08704820726943348125038a00bc03084eb0206235c09887e70392081c13c808b05ce02e400f810f05420e1412f855b0b220a1a098c02f02620fb409281c5021e0df477f884f023e16fc34683010cae34c462483d7145504ee244868c8263321c7188ee11c7d043e3cd8279100101860e282ed00c2233c45181e30666275c256808a8107043c29280830b9a1e2c0ff860f065608ca097c547097a0c6437541278f86247a092c2750959048e0088009180500be30281cf005d04860088c02801704843a3800b17d104860058bea818331843a38c5e805f191409280c110aa00bc09080c106c6048c742816512aa03043028d8519663604015885b10f213b427382d7098e240c6bf402f8242191408e802f0242059408f402f855a0484093812f005e21e427684e705ae131c00a8c591206314a017c1210246049c06083631d0a00bc4a6812f8032049e09180c106c63a1430281271a7a329c0158d3110f213b427382d7098e240c69b412781820d8c0918e85024200bc0088126805f18241db81d5090a247c01785de824f32143e98c85192221e4276835905ae131c48189a319150496090811c8247277c090c60502420bb446784a9084e2424075832d011504860be85ef10f207cc0f0832504ea0b9c29784ab0431047e08f8c8d0032315208fc015002234e208ec117189600646414117802a276208ac4cf0eb1044e0e4812b040d04464aa8c5c8217165c48081be820b16542cd8c388207143c3798e3a81ef32442cb8c8a81d707ac7b0817681d30afc23082530a92245428e40cb862a16f2041c0cb021e196443780830b99038e1fe89cf06ce058206fc9bf037902d61c98599016a1c4206cc5fb05d61b2405e40cb90de17342f1875c816b093422080b4817b0e7434e40a38f4a0782040c2e902a204ba03ec20510e901e6210867080e724ac2724061817a018200ec01d11e100060408000804f009c0004025804a0002034c50507e500fe17181dc8057167c0534001812a00040158105007d00be2cf802e807f000401580e90c0a0304152858110c6028c17381bb112100be26889768057006c3d6888300020454034803f005e0dbc0008057001a005c11d897b0056235c275807307fa26dc416849b186501ce03c8e3880d3000417786a8807f000411d803f088e123444d403f8e66000401f80690ad61e22034c2a70bfe15ac3e387991316256412f82cd07860e040cc403f800200bc01f80171122151469e8021080a047c3408910807f00bc000803f002e0dbc1288545023a01a473f88f511cd00ae09d82ed017a00ac152819d0196067a017c0171a5e00043d6814106be00bc0a284790ada005c0398725110234c2039c02f0ada005c69d86e11a790006000807f0e66005c00d8d21112201cc00b801b06c610fc010876480e701cc000807d0f5a0f241fe80eb090501f6000889100e601f406f856b01b1037e1e487ad0b3a09bc2a24073912201cc010867e80e7224400080df00e601f400d8361002e1dc469e87ad0036005c246836f07ba34dc05b801b122224743b440cf8b2a166c650407381be2244000807d091a005c00d836f07ba038c067807280d31d741f1886f09ae01a420b40df86c2005c00d88910042000432c85ed01be038e4738e7f1a7604744b440df8002005c00d836f04a20f7447a40db898e00ca067c5950b36393409b848c816302fc32c40a787fa1e443f58ea4813f1d543f580ce80e7166c721404984d21d12000c09500021d9a019c5f7045e1fe2014c1810b0500060008033005202343564029805e1914014865880030004046804880030004053804980661872000c00100661914024808d13d600cc00080490066023400689b118450126017856d0c8a0d7c0248e1d03160e3c10283f500e606e47048e1f11aa02c424d8c2480e719144f44049805e15b4024861d091a04dc705818b071e06e410283f501fa3832024c01b026200bc2b686911c16062c1c786e1040a084c10683f5080e102c70780fd092209ec70680c303f20f6c35785c2800300cc0008049013e029c0394049800200cc024809f811a01ca024ce250c8a3884017856d06be062c1c7820507ea1adc0dc8e111c5204dc058849b184d010616f84cf0082027c12240338066012444880a783860e94071897e813f0a3408b4049813e0004009801b0ada00bc1c783f50316081406d80490b3606e405381131d8a0b7c62e40498ada00bc1c783f503160814024870081b71be40dc8c9081630e640d680b0813f003404f40a7805e15b41af8c91191a1dc43708c8e813f027c00d83a1037230c204fc56d005e0e3c1fa818b040a03f40f740778b36167461b4033828e2242000c0770066027c03b80008053) (ReplayFast.packedGroup 6 0x30ea046c89f00a701c403e800b005e014c6908d371a5e34ec33782931a660e2c03484e91a7a185c673405380e2014c69b408585be0452029c00b00a6044c0388d2f1a6a02140628055194d021603e800b00e2014c0898d350bc234bc47a802f1a42031c0f881e7010a17cc69e86770dba3b3c02a8e7b07961efc65388dd078a16c41bf852f07ea34cc04d814b0bad014e038807d06c2002c29b8d371a5e2fec0298d3480e30064008807100c2323c14989d10b2a322a038c07d00e2050c0054071823a006403e807100d20184046862900220262046c68d124601c403e83610af200440058c8900a601545f380c5187d01c608e801100fa0184038808d00320266643866f191d02360308071003201f4005838b09d2324462e8c8f05be034c3ff81630176036a038c011023a01f400583610a6e0304030807100fa002c06785f3011a0f2c1e283c707ea131c46c8c911916321c76780fd1dfe0814232809b1099023603e8361001614dc030809903ce07840f1820505ae1c5a038c07d06c2002c29b802f02fa01c405f80b503ce031c046870e817f01f400583610a6e0f2c1e283f5017e030600c8c88817f033c46c8c8b077e0dfc61f40b586c214dc04cc019124619dc2df408d83c215d410780d880fb139c4d2809901ee269401780c11246026403e80e7011a026405f83d70132023405f80b513be1f9c130800b0226037a05fc0b500161d344b181830226315a05ac0bf1892314405a8c4e80fb026403e80e7822e312a06fc0151a7618ac14983bb0f0501f604c807d017f0f5c09a407d86c610fc624895700f9023604c802f1a56023401780991a42348c05f8d270b320dc205fc099005e348c690895706fe329204cc9a501310236046858e8133026401780c08133269408e8099017d03661a481d705010266273801901b2018400589df0022026410381c902561a3424481831391026600589df010a248c644898f00aa324404c85de81b3004400c8c87001617dc04fc0bb013d026604c81eb068605da062c1c5010a026604c80a383e2037a04cc0a302f502160e387c8801726940be802f010a031404c8923010a031400589df0b0a011469a80c703ce19dc1e583c50c160fd41df8ca6818b2694017808501830dbc0754085934a021408e406981f6136c3008425085a12fc34d806907521a543218118810b047c060800b018a277c2738085043e34da042c9df043e00bc00589df01f219bc06381f103ce139c0e283611a76271400f8ce7123a34f42bc80d91a6a0fc4045867710b2015414f80ff079620942ef804b078a121404280f0818b039c060802f13be16e406381e7018a040c2d0812f1019040e06085a102fa048c40640c58016040c1e583c5078e0fd426380c51a7a0f6462c41038b6a247a063c1c503c2078c25789dc818b23dc2cb86a112061ddc73d8aa511ce0b5c1ba83790b463ca42ac8e7103ca078c2538687040a079c28c818712be16c41498291047a15dc24586510c25030608f80c1023a002c07b802f018e031449140c7887e11fc00585a10b320fb429c8e9f0206031c62441038b3204dc23783d301c6209c74385de81f3043c62340c180160304625800b005e34fc07c80c51a8903e60058d41005e348c2cc8ee1098e046c3f98d488183002c06080f7929a34c2060c0c101cf139c49140c18016166429c8e9f018e313c1b180c0818f0f5c31540c19892061403ecc3b126a3a1a02ec5991295002e4d2807d005e05f4005805d013307d40f081e301ce083c18b840f09320a2202ec103001601742c289de80bb004403080c1001601f4063843500f6017404c8c8a818f031c645800f17d1031e03e80c100c2026402ec07d00160304030826b00ba00bc0be80e703ce031a04cc3cb078e131c18085a50dd901762398317013200642638c8f00ba3222073c1e103c60c9c10c82271055031e13584730222117c0638c990a56327a063c5950cee267c1498c9a8183002c322880c8017139c08e811f002203dc017807d06c2039c07c866f001603042bc8272818309ac23980c10cf2247a005c0f7005e01f407c826b08e6031c4e2800a81cf004407340c785e623fc27088af097e031c10b845081cf047c273801901ee11cc0178c7d04d63224645852b120a16540858c8f0b8e3bfc75c80e71921044609380cf1dfe108c76786770bd6171c650867d048503de07b81038032004464640f789ce0064088812500fa04f40978103002203dc45b8c8e825f04f430084db01f610b425f806910e60ea2093cc990e8e3272088c019022204960088c8682230064273810300fa05f4091801104d604446458c9108ca1d1a091c4db01f610b4034860109b6107c1d484bf0d2a190c2b7411181ee267c149815f191d040e017885080fb269405f811f005e01f4075c9df011a047203ec4e700220dbc03e802f020609ac406892308e6166448b8eff1d72049c07585c701cf131c16b812280fb269403e80bf929e25aa03ec9a5023e049403e80bf0c02167413588b505260a3c00c89df0d1a02ec0ad8454817f02fc2cf891e817f09ac7678eb3123e00443a2811080fb02fc073812503e6099400c850f1d9e108c7598f1700fa1cea05fc0bf06c6217c4ef4125934a0182091c5fb047d043e00a8d208207311c07cc01918f901862dc802f805e018417788d281d7)) (q (ReplayFast.packedGroup 6 0x42201bc04b03ce00fc04d83630042000c002855f06be0d842ae80370116074418883050252186c09684e30a8e0ecc21d80d501ae193a01bc00f0006157c1af855d053e03fc039864f090a125421d81a1001202541af836108461cbc0b8884b006e01363c883c8809700fc001855f06be15740fb808b053e03fc039864f092a023c21d403f8136003c1b180030abe0d2c1a880ad009600fc0fe8231045a013c30882830d7a16ca01fc04b015a0d441a5801f0006019c02681cb007e013a033c00f0006157c25d8661066d0136056806b00ce012c1a8834b0136003c1b18003000a157c1af83ab009e068404382830d4e189405283e502a6127c24b828f00121c22025c0ad0696026c001855f06c21574025822d039608d403580670a1a0aec2de83e90a86153c2198845009a0dcc32580dd0c91012e00f80ad0006013c025810103da00fe1af8361047201ac03384390a1a0eac2f483e8803f026c001835f06c2007c1a580ad044a089c115804b009e01ac033810107561434219858d01960fa200fc083040a026c04a836300420d84045803f03ee07742758303013201f400f409981360d8c1b088de811f0d441b1855f05921554310850710fd020e2ae855f00e60a7c32784950136001407f80c708ea0814007808f00b6140427e8082811f03fc1028003011e01f4025408f81fe081400780050abe02bc0618139025a076c03785050a16020e371804305aa01f60d080798012257a03bc1a304d901ce001835f05a20b4c33286630875016e1b1855f06c2157427187d10a42194a01ac81b104e20d441985a70fe100be29781f7005e078a018c09700fe0d7c36a401f903a204c0b68814801f00c4002855f001e007c14c805b04b5003e002855f001e097c12e82a1006a078a007c03105ce0b84007808a80d30d8c010875080b70b2c164801c80ab000c196832f011d00ee00480e28063157c0e740218aba02f2008c00911cd003e0f680e480131674008805b001e00240348d93134a0152004c021004e07d44d2833900b6003c00884c30062036c00440318672037c0ef400f804200ec007801100d200840188d8f010618ea034c01100c3003402ec00b012900b66fd800b012e372a004c009005900ee2738026805b166c64b402180420174016802700d206d403088af05e6138447f898d070e00ea030c07300c200b4013805d00d20d2419c8011006207cc0a48719016621ea039c0110062277a030c02d004e017403481b5042a0a6c433402d801e00b4030405d805a0d4c0138011134a0024067402d802200340058021005a230a02dc00d0021003e007801080ab002463b40218042167402a80110fca016a010c0550042031419c859d0f8200440da80db0292016e00486ee80ab00840088027001a0302010c7c10b3a025c0058f3d0023008402a801100ba016c2cb8dff001601e202dc05d002202ac0108dfd0016025402a805a80bb015405580110042167c2cc8e030016025402dc01700b9007e1a0801f01720a6407f80f3090e03b2029c5f30cbe016c1a2870d08ea193c1d384b280430044013802103ea202c03b4021802201543e040118022269404c40118022008403e84e70ea1004603e802100aa00442cb80b48043008402a802500a602fc000c1b7063605e400082c1042a219a029c33903ea07840f1846d00a60c240da817504fe03a2029c1f5050a1472010c07300fa015402980ab06a602fc0db802108ee0c6c058800101420d3c17a40bf80aa0412055c07d09ce014a039c07d00aa21e41ac82e700a601cc4d1835280fb002c04c405380aa009c04a807d00a60d4a02ec05d1aa2167c6b340a3803634f204cc02700fa01542cd8595012a005c064806d1acd01f602a80798da216742cd86cc80ef01dc02ac055004e015403481b5134601e402a84a900d101e602a80790042165405f407980aa01a40da8079042a0a6c0cb407980aa0364055805501b2227a034c33901a1015604c80a300f2034c02a806901ce01f2034c9a500d1039e10f806081a70264051807901a616546cc40d38132028c03c80171182028e005802c80f3026427381af00f1026604c80a301a5034606d854c8147026405180d901ce06d44d180d081cf026405180d90672036c07381df01a1039e19c80df8426118c04540db85ca161a06cc31b134a0002051c09901b20ce410a80a103c207d405180d1089e043425640d98132034e00584e70189026604c807b0129031e00f829f0a3503162ca8730818336642cc8d92817f04845f440bd8eb60092008cc790022346205ac2f11a3d026e0058099812e0252046c00b1b5e025c7174087869608b443d405380a601b645e824f07c61d74437850100da041c054808680fb1654700407b82d6009c038c16b0ea101862ca8df880ab165460f40538026166c63d404580fe367a017c30711d90056128800b934a139c03e8071002a00bc0058045086a01ec69b404580e202f4005c071002a00bc005807d06c21f5c4ef8585008a031c69a88f51a76079c21182930cee3c5c76383cb0c16329a017c071005e03e200ac92300e2018400a8053110a173a00ac9230b2a014c038807d0016023408980c703ce005402a867707960f641e2818d1895015610f8d58802b014c038800b011a044c06381e706fe005462581331a850056436801500aa) (q (ReplayFast.packedGroup 6 0x4007898f0012000469980111cfe0fec452855317fe313c003803b195100060028009001602540018d41001a2ffc011800112a234ca001c005001e000c00a8019001600e200cc00500160254007802d1df61f7c448401580421e0426583cf1a86007c655400f800a002c04a809701450026002800b012a006c0048019002a191400180050016025404b8d351a5e34e46988d3b13c60092004c019000a191400580950012181400d8d2f013e34c2004c00f0c5200643228005001600ac6978d211a620a4c02c83fb008e0a74653848500121c92007c019002a003c00286450016025404b8d4b1a7a35a46ab85f70aa6007200cc0050016025400d8027002a0d8c00180050016025404b8d351a7a34e469080190a6e21e4263879d1a75009e00a8363000600140058095005634d469c8537007e34ea00ac0050c8a002c01c80050016025400783630006025c0158d351a7a00a46988027002a329a014c0050016025404b8d3d000634d40108f29005234842768879098e0b5c0b188491a7500a6002800b012a025c69e802d1d6601240148ce6804f0fec0088209004e156c018402b800a002c00d8094803b301c6ab8c59003a001c657400f80c20012001c0050016025404b801b1a7a19b4002800b012a003c00281a50d46000c049400f800a002c0038250800b003c002875080530dec0284005934a003c2bd8622800300040024027800200aa012c0010661007e000860e803b000401b4019800200ca00ac0010399004e000897e800f0004003400f807a009a001c0010005002601387408003002405b80bb000200946bd40018002002c00480bb002611744b48971012e099c0078e4280270004005800900321282000c009000202ec0208964801304dc009800b012a02dc48781370012004c00f80150052002c04a8097007e0072014c0b9001623ca00fc0b90016027200ac0150027000409b807b0026363a004c001001201c4014807f001204dc0008013934a188a004c029001601fc014804509720ef404b8029008a04dc017866f003a025c09b8013002e0024648401d826e00040368017004200b469d8d3d1a6e3ca426782df1166007c00e80351a7100be04b8d31008638ea004c2df005e004c0168c5700123152022c04500161762022c001016e2782014c001016e00a46bb8445001626a2014c137000202ec05c8e05005237cc005808d008636ba004c5f30011009600c8cec800302ec01289a501760004012400f801e1d12021c00f0d2d00d62f98034808300646fb403d934a000600089de8013002404240378012029a01ac009029500c6004817e805f0024762402d80123b3a010c0091cf5007e0048688803b002434540038006217a007c0091d85001e0018e84800b001c001c9a500d2003c1af801f0006001404b8044800b0014017802101fe0072001c01f001e000c01880218152157c2ae8005005e0a7c07f8073006e0804325400581523ac40aa803c8007007c054800f06c600841af8361003a03fc08080410006053c2968005006a025c0168dbf1ba61224149881e806b00241b183610e4a00d40668e5a806b00d41b087250086355473087a91ba5010e1b0836309d60d7c149881f104212241e8403586c60d7c1b08db11c5638c471c8097091213ac46b8836800b0d8c0a78361000a026c19e84eb11ae20dc41d88210c621512002c72506c6001404b86cf0f5d001600483610e4a0d8c275801b10722084149836b1bb9000e1b18003000a0d7c04884970a52128a00ec0a906c600840018005003a022401b84b501e600d4020c055056500de00181570a62024200fc00f003e00da01fc00903b100de04a88f9001202540ec8544806b000c00280ff058603ca00fc00f003e0cfc1a08283003e0abc1a0855f0aba00d401b855108a500de01b83630042007c04d8095001e000c002855f01c21f3433380410c4a1a9c23d804d09fa00fa020c33f013602542dd80a5009a00fe392804106c600fc3d6404186be0d8402b8363098218fc416403f80123b3c77d84230bd6179c04d8003000a005c02080a2806f007c0fd80e0806b007c070801f055e026c04a800f06c600141b08037006a013439284eb0096010c1938329007e125c057839e808702540f282050666010a026c00502a20ba4094404b867e026c0fd827106c611fc04a83610e4a13ac2888063007e08141998327008704240b78078807f0d8404d836309d6010a01ac09b003e0abc01b800f03f60254032805f007e15242818139006a010e0f28329013220744078817102201d44254035867e09c41b1847f000a1574102833310ae125c01a8485008601e412a806680870d8c1af8762807f0abc19f800500b602047bb40378abe157432f83450f9a16dc029401f803e00fc01b8043009610ac0454043806e00fc04d800f06c60134045830b061a01bc021804f061d01360018005053e03fc07984850099019e004873e809b002404a835f06c21d9c026873280970a7c07f804a809f141443f847b0e0e147a025c07306c900de00f81e1007e003c0258037009e127c24a815900ce03fc0fb808a80cf0d8c0108003000a0d7c21d890b053e0742027c003000a157c2ae804f0bfa03bc2a08533058d013e004836101360d8c275855d0e4a02542af80ff01ea022c7a3864f06220c1406a828f00ee) (ReplayFast.packedGroup 1 0x402e80048003005c00280010006002c1e48094800700140058095001a006c0098bfa8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31953 : (runProg 6 (evenMask 217) (s31953,get4 s31953 0) p31953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h55 h57 h69 h74 h75 h85 h98 h114 h117 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s31953 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1141,Z5757,Z1141,Z1141⟩,⟨(R u55 Z1993 55),(R Z6758 u74 74),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u113 Z2936 113),Z7613,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z332,Z5137,Z332,Z332⟩,⟨Z1351,Z5866,Z1351,Z1351⟩,⟨(R (R Z2187 u74 74) u98 98),Z6991,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,Z3120⟩,⟨⟨(R u75 Z600 75),Z5405,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1535 32),(R Z6178 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2377 112),(R Z7207 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3386⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5632,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1799,Z6500,Z1799,Z1799⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7450 u98 98),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4496,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u32 Z1219 32),Z5795,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2041 48),(R Z6829 u98 98),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2994 u114 114),Z7717,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z359,Z5227,Z359,Z359⟩,⟨(R u75 Z1398 75),Z5976,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u75 Z2235 75),Z7030,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3163⟩,⟨⟨Z654,Z5501,Z654,Z654⟩,⟨(R u32 Z1581 32),(R Z6216 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2428 112),(R (R Z7238 u74 74) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3460⟩,⟨⟨Z989,Z5661,Z989,Z989⟩,⟨Z1852,(R Z6560 u98 98),Z1852,Z1852⟩,⟨Z2734,Z7514,Z2734,Z2734⟩,Z3758⟩⟩,⟨⟨⟨Z177,Z4720,Z177,Z177⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5826,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2084,(R Z6902 u74 74),Z2084,Z2084⟩,⟨Z3035,(R Z7752 u98 98),Z3035,Z3035⟩⟩,⟨⟨(R u65 Z452 65),Z5305,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1440 96),Z6048,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2285 112),Z7089,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u55 Z3225 55)⟩,⟨⟨(R Z723 u74 74),Z5554,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1644 96),Z6328,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2473 112),(R Z7258 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3512⟩,⟨⟨Z1024,Z5699,Z1024,Z1024⟩,⟨Z1899,Z6628,Z1899,Z1899⟩,⟨(R (R Z2785 u114 114) u117 117),Z7532,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3813⟩⟩,⟨⟨⟨Z288,Z4903,Z288,Z288⟩,⟨Z1307,Z5849,Z1307,Z1307⟩,⟨Z2134,Z6945,Z2134,Z2134⟩,⟨Z3081,Z7817,Z3081,Z3081⟩⟩,⟨⟨(R u75 Z551 75),Z5363,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u85 Z1497 85),(R Z6104 u74 74),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2341,(R Z7188 u74 74),Z2341,Z2341⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5584,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6396,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R Z7281 u74 74),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117)⟩,Z3579⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5730,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1959,(R Z6714 u74 74),Z1959,Z1959⟩,⟨(R u55 Z2841 55),Z7552,(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3878,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u55 Z1167 55),Z5766,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2007,Z6793,Z2007,Z2007⟩,⟨Z2946,(R Z7690 u98 98),Z2946,Z2946⟩⟩,⟨⟨Z343,Z5164,Z343,Z343⟩,⟨(R Z1357 u74 74),Z5870,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2203,(R Z6995 u98 98),Z2203,Z2203⟩,(R Z3130 u57 57)⟩,⟨⟨Z621,Z5411,Z621,Z621⟩,⟨(R u96 Z1549 96),(R Z6190 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2387 112),(R Z7212 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3397⟩,⟨⟨Z967,Z5637,Z967,Z967⟩,⟨Z1813,Z6516,Z1813,Z1813⟩,⟨Z2672,Z7454,Z2672,Z2672⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1235 96),Z5807,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),(R Z6839 u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2999,Z7726,Z2999,Z2999⟩⟩,⟨⟨Z380,Z5242,Z380,Z380⟩,⟨(R u75 Z1402 75),Z6000,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u48 Z2248 48),(R Z7046 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3184⟩,⟨⟨(R Z665 u69 69),Z5508,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1601 96),(R Z6226 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2432 112),(R Z7242 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3488⟩,⟨⟨Z998,Z5671,Z998,Z998⟩,⟨Z1864,Z6572,Z1864,Z1864⟩,⟨Z2749,Z7519,Z2749,Z2749⟩,Z3763⟩⟩,⟨⟨⟨Z187,Z4825,Z187,Z187⟩,⟨Z1283,Z5830,Z1283,Z1283⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6907 u74 74) u98 98),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3046,(R Z7760 u98 98),Z3046,Z3046⟩⟩,⟨⟨(R u2 Z476 2),Z5310,(R u2 Z476 2),(R u2 Z476 2)⟩,⟨(R u96 Z1450 96),Z6060,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2303,(R Z7097 u98 98),Z2303,Z2303⟩,Z3250⟩,⟨⟨(R Z747 u11 11),Z5560,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1648 96),Z6348,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2478 112),(R Z7263 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3528⟩,⟨⟨Z1031,Z5704,Z1031,Z1031⟩,⟨(R (R Z1923 u69 69) u117 117),Z6648,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u55 Z2791 55),Z7538,(R u55 Z2791 55),(R u55 Z2791 55)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5053,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1316,Z5854,Z1316,Z1316⟩,⟨Z2139,Z6951,Z2139,Z2139⟩,Z3100⟩,⟨⟨(R u75 Z557 75),Z5374,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u85 Z1506 85),Z6128,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2345,(R Z7193 u74 74),Z2345,Z2345⟩,Z3322⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5594,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u2 Z1727 2),(R Z6412 u98 98),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u113 Z2615 113),(R Z7291 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3619⟩,⟨⟨Z1121,Z5739,Z1121,Z1121⟩,⟨(R Z1971 u98 98),Z6726,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2879,Z7560,Z2879,Z2879⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4236,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1180,Z5778,Z1180,Z1180⟩,⟨(R Z2024 u119 119),Z6798,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2965,(R Z7696 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R Z348 u69 69),Z5184,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1362,(R Z5914 u98 98),Z1362,Z1362⟩,⟨Z2223,(R Z7000 u98 98),Z2223,Z2223⟩,Z3147⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5416,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1559 96),(R Z6198 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2399,(R (R Z7217 u74 74) u98 98),Z2399,Z2399⟩,Z3437⟩,⟨⟨Z972,Z5645,Z972,Z972⟩,⟨Z1818,(R Z6536 u98 98),Z1818,Z1818⟩,⟨(R Z2678 u114 114),Z7492,(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3703⟩⟩,⟨⟨⟨Z141,Z4648,Z141,Z141⟩,⟨(R u96 Z1242 96),Z5812,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),(R Z6843 u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3018,(R Z7741 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z403,Z5281,Z403,Z403⟩,⟨(R u75 Z1406 75),Z6020,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u48 Z2261 48),Z7068,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3206⟩,⟨⟨Z671,Z5526,Z671,Z671⟩,⟨(R u96 Z1605 96),(R Z6232 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2436 112),(R (R Z7249 u74 74) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3498⟩,⟨⟨Z1014,Z5683,Z1014,Z1014⟩,⟨(R Z1868 u98 98),Z6592,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R Z2756 u50 50),(R Z7523 u98 98),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3769⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4877,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1292,Z5834,Z1292,Z1292⟩,⟨Z2116,(R Z6911 u74 74),Z2116,Z2116⟩,⟨Z3050,Z7775,Z3050,Z3050⟩⟩,⟨⟨(R u75 Z541 75),Z5334,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u96 Z1457 96),Z6072,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2315,Z7121,Z2315,Z2315⟩,(R Z3262 u119 119)⟩,⟨⟨(R u75 Z762 75),Z5564,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1652 96),(R Z6363 u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2482 112),(R Z7267 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3559⟩,⟨⟨Z1037,Z5712,Z1037,Z1037⟩,⟨Z1929,Z6668,Z1929,Z1929⟩,⟨(R u55 Z2801 55),Z7543,(R u55 Z2801 55),(R u55 Z2801 55)⟩,Z3829⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5084,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1330,Z5858,Z1330,Z1330⟩,⟨Z2145,Z6957,Z2145,Z2145⟩,Z3105⟩,⟨⟨(R u75 Z561 75),Z5389,(R u75 Z561 75),(R u75 Z561 75)⟩,⟨Z1511,Z6144,Z1511,Z1511⟩,⟨(R u48 Z2350 48),(R Z7197 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3331⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5603,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1770,Z6428,Z1770,Z1770⟩,⟨Z2628,Z7404,Z2628,Z2628⟩,Z3644⟩,⟨⟨(R u85 Z1126 85),Z5743,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1975 u98 98),Z6737,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2891 u119 119),(R Z7578 u98 98),(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4440,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R Z1199 u119 119),Z5785,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2029 u119 119),Z6804,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2976,Z7705,Z2976,Z2976⟩⟩,⟨⟨Z353,Z5189,Z353,Z353⟩,⟨(R u75 Z1389 75),Z5956,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2229,Z7022,Z2229,Z2229⟩,(R Z3155 u117 117)⟩,⟨⟨Z645,Z5476,Z645,Z645⟩,⟨(R u32 Z1575 32),(R Z6208 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2407 48),(R Z7222 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3449⟩,⟨⟨(R Z984 u81 81),Z5650,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1834,(R Z6544 u98 98),Z1834,Z1834⟩,⟨(R u49 Z2687 49),Z7496,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3716⟩⟩,⟨⟨⟨Z161,Z4696,Z161,Z161⟩,⟨Z1250,Z5816,Z1250,Z1250⟩,⟨(R u112 Z2073 112),Z6877,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7746 u98 98),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z5288,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u32 Z1420 32),(R Z6034 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2275 112),(R Z7085 u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3211⟩,⟨⟨Z706,Z5543,Z706,Z706⟩,⟨(R u32 Z1629 32),(R Z6312 u98 98),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2462 48),(R (R Z7254 u74 74) u98 98),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3505⟩,⟨⟨Z1019,Z5692,Z1019,Z1019⟩,⟨(R Z1892 u33 33),Z6608,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2780,(R Z7528 u98 98),Z2780,Z2780⟩,Z3793⟩⟩,⟨⟨⟨Z262,Z4899,Z262,Z262⟩,⟨(R Z1302 u81 81),Z5844,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2128,(R Z6916 u74 74),Z2128,Z2128⟩,⟨Z3075,Z7781,Z3075,Z3075⟩⟩,⟨⟨(R u75 Z546 75),Z5353,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨Z1472,Z6092,Z1472,Z1472⟩,⟨Z2337,(R Z7132 u98 98),Z2337,Z2337⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z774,Z5574,Z774,Z774⟩,⟨(R u96 Z1656 96),Z6376,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7272 u74 74),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3566⟩,⟨⟨Z1041,Z5724,Z1041,Z1041⟩,⟨Z1943,Z6688,Z1943,Z1943⟩,⟨(R u55 (R Z2809 u51 51) 55),Z7547,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩,Z3847⟩⟩,⟨⟨⟨Z310,Z5120,Z310,Z310⟩,⟨Z1338,Z5862,Z1338,Z1338⟩,⟨(R Z2183 u98 98),Z6966,(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3113⟩,⟨⟨(R Z588 u11 11),Z5394,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1531 32),Z6164,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2361 48),(R Z7202 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3339⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5622,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6448,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2648,(R Z7445 u98 98),Z2648,Z2648⟩,Z3651⟩,⟨⟨(R u85 Z1130 85),Z5747,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u55 Z1983 55),(R Z6751 u74 74),(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R u113 Z2928 113),(R Z7592 u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1147,Z5760,Z1147,Z1147⟩,⟨(R u55 Z1994 55),(R Z6759 u74 74),(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u113 Z2937 113),Z7626,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z333,Z5143,Z333,Z333⟩,⟨(R Z1354 u74 74),Z5867,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z6992 u98 98),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,Z3121⟩,⟨⟨Z611,Z5407,Z611,Z611⟩,⟨(R u96 Z1546 96),(R Z6180 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2378 112),(R Z7208 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3392⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5634,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1801,Z6504,Z1801,Z1801⟩,⟨Z2659,(R Z7451 u98 98),Z2659,Z2659⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4512,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u32 Z1221 32),Z5801,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2044 48),Z6831,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2996 u114 114),Z7720,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z377,Z5231,Z377,Z377⟩,⟨Z1399,Z5988,Z1399,Z1399⟩,⟨Z2236,(R Z7039 u74 74),Z2236,Z2236⟩,Z3166⟩,⟨⟨Z656,Z5505,Z656,Z656⟩,⟨(R u32 Z1582 32),(R Z6222 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2429 112),(R Z7239 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3462⟩,⟨⟨Z992,Z5667,Z992,Z992⟩,⟨Z1853,(R Z6563 u98 98),Z1853,Z1853⟩,⟨Z2736,Z7515,Z2736,Z2736⟩,Z3759⟩⟩,⟨⟨⟨Z184,Z4732,Z184,Z184⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5827,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6903 u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3042,(R Z7753 u98 98),Z3042,Z3042⟩⟩,⟨⟨Z471,Z5306,Z471,Z471⟩,⟨(R u96 Z1444 96),Z6050,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2286 112),Z7092,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u55 Z3226 55)⟩,⟨⟨Z724,Z5557,Z724,Z724⟩,⟨(R u96 Z1645 96),Z6332,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2474 112),(R Z7259 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3514⟩,⟨⟨Z1025,Z5700,Z1025,Z1025⟩,⟨(R Z1919 u69 69),Z6632,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2786 u114 114),Z7534,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3820⟩⟩,⟨⟨⟨Z289,Z4971,Z289,Z289⟩,⟨Z1309,Z5850,Z1309,Z1309⟩,⟨Z2135,Z6946,Z2135,Z2135⟩,⟨Z3087,Z7820,Z3087,Z3087⟩⟩,⟨⟨(R u75 Z554 75),Z5365,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u85 Z1500 85),Z6112,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2342,(R Z7189 u74 74),Z2342,Z2342⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5585,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6398,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),(R Z7284 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3613⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5731,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1960,Z6717,Z1960,Z1960⟩,⟨(R u55 Z2843 55),Z7555,(R u55 Z2843 55),(R u55 Z2843 55)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3881,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u55 Z1168 55),Z5767,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z2014,Z6795,Z2014,Z2014⟩,⟨Z2958,(R Z7691 u98 98),Z2958,Z2958⟩⟩,⟨⟨Z345,Z5179,Z345,Z345⟩,⟨(R Z1358 u74 74),Z5871,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2212 u11 11),(R Z6996 u98 98),(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R Z3131 u57 57)⟩,⟨⟨Z622,Z5413,Z622,Z622⟩,⟨(R u96 Z1556 96),(R Z6192 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2388 112),(R Z7213 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3399⟩,⟨⟨Z968,Z5641,Z968,Z968⟩,⟨Z1814,Z6524,Z1814,Z1814⟩,⟨(R Z2675 u114 114),Z7460,(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3697⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4628,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u96 Z1236 96),Z5808,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2053,(R Z6840 u98 98),Z2053,Z2053⟩,⟨Z3005,(R Z7733 u98 98),Z3005,Z3005⟩⟩,⟨⟨Z385,Z5257,Z385,Z385⟩,⟨(R u75 Z1403 75),Z6004,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2253 48),(R Z7047 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3189⟩,⟨⟨(R Z668 u69 69),Z5509,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1602 96),(R Z6227 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2433 112),(R Z7243 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3489⟩,⟨⟨Z999,Z5679,Z999,Z999⟩,⟨(R Z1865 u98 98),Z6576,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2750,Z7520,Z2750,Z2750⟩,Z3764⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4848,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1286,Z5831,Z1286,Z1286⟩,⟨Z2110,(R Z6908 u74 74),Z2110,Z2110⟩,⟨Z3047,(R Z7761 u98 98),Z3047,Z3047⟩⟩,⟨⟨Z478,Z5312,Z478,Z478⟩,⟨(R u96 Z1451 96),(R Z6062 u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2312,(R Z7118 u98 98),Z2312,Z2312⟩,(R Z3258 u119 119)⟩,⟨⟨Z748,Z5561,Z748,Z748⟩,⟨(R u96 Z1649 96),Z6352,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2479 112),(R Z7264 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3531⟩,⟨⟨Z1034,Z5705,Z1034,Z1034⟩,⟨Z1924,Z6652,Z1924,Z1924⟩,⟨(R u55 Z2795 55),Z7539,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3824⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5056,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1317,Z5855,Z1317,Z1317⟩,⟨Z2141,Z6952,Z2141,Z2141⟩,Z3101⟩,⟨⟨(R u75 Z558 75),Z5376,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u85 Z1507 85),(R Z6132 u98 98),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2346,(R Z7194 u74 74),Z2346,Z2346⟩,Z3324⟩,⟨⟨Z883,Z5595,Z883,Z883⟩,⟨(R u2 Z1730 2),Z6416,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u113 Z2616 113),(R Z7401 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3620⟩,⟨⟨(R u85 Z1122 85),Z5740,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1972 u98 98),Z6730,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2887 u119 119),Z7564,(R Z2887 u119 119),(R Z2887 u119 119)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4296,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u85 Z1185 85),Z5779,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z2026 u119 119),Z6799,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7697,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z349 u69 69),Z5185,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1375,Z5922,Z1375,Z1375⟩,⟨(R u75 Z2224 75),Z7002,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3150⟩,⟨⟨(R Z641 u9 9),Z5417,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u96 Z1560 96),(R Z6200 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2404 48),(R Z7219 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3445⟩,⟨⟨Z979,Z5646,Z979,Z979⟩,⟨Z1821,(R Z6537 u98 98),Z1821,Z1821⟩,⟨(R Z2680 u114 114),Z7493,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3704⟩⟩,⟨⟨⟨(R u2 Z157 2),Z4660,(R u2 Z157 2),(R u2 Z157 2)⟩,⟨(R u96 Z1244 96),Z5813,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),(R Z6846 u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7742 u98 98),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z404,Z5283,Z404,Z404⟩,⟨Z1408,Z6024,Z1408,Z1408⟩,⟨(R u112 Z2269 112),(R Z7072 u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3207⟩,⟨⟨Z676,Z5529,Z676,Z676⟩,⟨(R u96 Z1606 96),Z6296,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2437 112),(R (R Z7250 u74 74) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3500⟩,⟨⟨Z1015,Z5684,Z1015,Z1015⟩,⟨Z1869,Z6596,Z1869,Z1869⟩,⟨(R Z2757 u50 50),(R Z7524 u98 98),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3771⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4879,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1293,Z5835,Z1293,Z1293⟩,⟨Z2121,(R Z6912 u74 74),Z2121,Z2121⟩,⟨Z3051,Z7777,Z3051,Z3051⟩⟩,⟨⟨(R u75 Z542 75),Z5336,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u96 Z1458 96),Z6076,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2329,Z7125,Z2329,Z2329⟩,Z3264⟩,⟨⟨(R u75 Z763 75),Z5565,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1653 96),(R Z6364 u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2484 112),(R Z7269 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3560⟩,⟨⟨Z1038,Z5713,Z1038,Z1038⟩,⟨Z1930,Z6672,Z1930,Z1930⟩,⟨(R u55 Z2802 55),Z7544,(R u55 Z2802 55),(R u55 Z2802 55)⟩,Z3830⟩⟩,⟨⟨⟨Z300,Z5087,Z300,Z300⟩,⟨Z1333,Z5859,Z1333,Z1333⟩,⟨Z2146,Z6958,Z2146,Z2146⟩,Z3107⟩,⟨⟨(R u75 Z562 75),Z5391,(R u75 Z562 75),(R u75 Z562 75)⟩,⟨(R u85 Z1512 85),Z6148,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2351 48),(R Z7199 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3333⟩,⟨⟨Z920,Z5606,Z920,Z920⟩,⟨(R (R Z1786 u33 33) u51 51),Z6432,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2645,Z7410,Z2645,Z2645⟩,Z3645⟩,⟨⟨(R u85 Z1127 85),Z5744,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1976 u98 98),(R Z6738 u98 98),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 Z2921 113),(R Z7588 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4444,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u32 Z1215 32),Z5787,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2032 48),Z6805,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2979,Z7711,Z2979,Z2979⟩⟩,⟨⟨Z354,Z5190,Z354,Z354⟩,⟨(R u75 Z1394 75),Z5960,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u75 Z2230 75),Z7025,(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R Z3156 u117 117)⟩,⟨⟨Z647,Z5480,Z647,Z647⟩,⟨(R u32 Z1576 32),(R Z6210 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2408 48),(R Z7224 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3452⟩,⟨⟨(R Z985 u81 81),Z5651,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1837,(R Z6547 u98 98),Z1837,Z1837⟩,⟨(R u55 (R u49 Z2692 49) 55),Z7500,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3722⟩⟩,⟨⟨⟨Z173,Z4708,Z173,Z173⟩,⟨Z1254,Z5823,Z1254,Z1254⟩,⟨(R u112 Z2074 112),(R Z6884 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3030,(R Z7747 u98 98),Z3030,Z3030⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z5289,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u32 Z1426 32),(R Z6036 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2279 112),Z7086,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u55 Z3222 55)⟩,⟨⟨(R Z718 u74 74),Z5547,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1636 32),Z6316,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2465 48),(R (R Z7255 u74 74) u98 98),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3506⟩,⟨⟨Z1021,Z5694,Z1021,Z1021⟩,⟨(R (R Z1894 u5 5) u33 33),Z6612,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7529 u98 98),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3794⟩⟩,⟨⟨⟨Z263,Z4900,Z263,Z263⟩,⟨(R Z1304 u81 81),Z5845,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2130,Z6932,Z2130,Z2130⟩,⟨Z3077,Z7801,Z3077,Z3077⟩⟩,⟨⟨(R u75 Z547 75),Z5359,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨Z1476,Z6096,Z1476,Z1476⟩,⟨Z2338,(R Z7135 u98 98),Z2338,Z2338⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5576,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1657 96),Z6380,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2512 113),(R Z7273 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3569⟩,⟨⟨(R u85 Z1070 85),Z5726,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1953,Z6704,Z1953,Z1953⟩,⟨(R u55 (R Z2810 u51 51) 55),Z7549,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,Z3848⟩⟩,⟨⟨⟨Z320,Z5122,Z320,Z320⟩,⟨Z1340,Z5863,Z1340,Z1340⟩,⟨(R (R Z2184 u74 74) u98 98),Z6970,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,Z3114⟩,⟨⟨(R Z590 u11 11),Z5395,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1532 32),Z6168,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2364 48),(R Z7204 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3341⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5624,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1796,(R Z6493 u98 98),Z1796,Z1796⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7446 u98 98),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3660⟩,⟨⟨(R u85 Z1131 85),Z5748,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u55 Z1989 55),(R (R Z6754 u74 74) u98 98),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u113 Z2930 113),Z7605,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,Z5764,Z1148,Z1148⟩,⟨(R u55 Z1996 55),(R Z6761 u74 74),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u113 Z2939 113),(R Z7688 u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z335,Z5147,Z335,Z335⟩,⟨Z1355,Z5868,Z1355,Z1355⟩,⟨Z2189,(R Z6993 u98 98),Z2189,Z2189⟩,Z3125⟩,⟨⟨(R Z617 u74 74),Z5408,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1547 96),(R Z6182 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2385 112),(R Z7209 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3393⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5635,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1808,Z6508,Z1808,Z1808⟩,⟨Z2664,(R Z7452 u98 98),Z2664,Z2664⟩,Z3668⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4572,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u96 Z1229 96),Z5803,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),Z6832,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2997 u114 114),Z7722,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z378,Z5234,Z378,Z378⟩,⟨(R u75 Z1400 75),(R Z5992 u98 98),(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u48 Z2243 48),(R Z7042 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3167⟩,⟨⟨Z660,Z5506,Z660,Z660⟩,⟨(R u96 Z1599 96),(R Z6224 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2430 112),(R Z7240 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3465⟩,⟨⟨Z993,Z5668,Z993,Z993⟩,⟨Z1854,(R Z6564 u98 98),Z1854,Z1854⟩,⟨Z2742,Z7516,Z2742,Z2742⟩,Z3760⟩⟩,⟨⟨⟨Z185,Z4778,Z185,Z185⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5828,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6904 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3043,(R Z7757 u98 98),Z3043,Z3043⟩⟩,⟨⟨Z472,Z5308,Z472,Z472⟩,⟨(R u96 Z1445 96),Z6052,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2287 112),Z7093,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3234⟩,⟨⟨Z739,Z5558,Z739,Z739⟩,⟨(R u96 Z1646 96),Z6340,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2475 112),(R Z7260 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3515⟩,⟨⟨Z1027,Z5701,Z1027,Z1027⟩,⟨(R (R Z1920 u69 69) u117 117),Z6636,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u55 Z2789 55),Z7536,(R u55 Z2789 55),(R u55 Z2789 55)⟩,Z3821⟩⟩,⟨⟨⟨Z293,Z5001,Z293,Z293⟩,⟨Z1311,Z5851,Z1311,Z1311⟩,⟨Z2136,(R Z6949 u98 98),Z2136,Z2136⟩,⟨Z3088,Z7821,Z3088,Z3088⟩⟩,⟨⟨(R u75 Z555 75),Z5369,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u85 Z1501 85),Z6116,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2343,(R Z7191 u74 74),Z2343,Z2343⟩,Z3318⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5586,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1723,Z6400,Z1723,Z1723⟩,⟨(R u113 Z2604 113),(R Z7285 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3615⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5734,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1966,Z6720,Z1966,Z1966⟩,⟨(R u55 Z2844 55),Z7556,(R u55 Z2844 55),(R u55 Z2844 55)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3885,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u85 Z1175 85),Z5775,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2016,(R Z6796 u98 98),Z2016,Z2016⟩,⟨Z2959,(R Z7692 u98 98),Z2959,Z2959⟩⟩,⟨⟨Z346,Z5180,Z346,Z346⟩,⟨(R Z1359 u74 74),Z5872,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2214 u11 11),(R Z6998 u98 98),(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3138⟩,⟨⟨Z628,Z5414,Z628,Z628⟩,⟨(R u96 Z1557 96),(R (R Z6194 u74 74) u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2389 112),(R Z7214 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3433⟩,⟨⟨Z969,Z5643,Z969,Z969⟩,⟨Z1815,Z6528,Z1815,Z1815⟩,⟨(R Z2676 u114 114),Z7490,(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3699⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4632,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u96 Z1238 96),Z5809,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),(R Z6841 u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3006,(R Z7739 u98 98),Z3006,Z3006⟩⟩,⟨⟨Z391,Z5267,Z391,Z391⟩,⟨Z1404,Z6008,Z1404,Z1404⟩,⟨(R u48 Z2254 48),(R Z7050 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3190⟩,⟨⟨(R Z669 u69 69),Z5513,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1603 96),(R Z6228 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2434 112),(R Z7245 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3493⟩,⟨⟨Z1005,Z5681,Z1005,Z1005⟩,⟨(R Z1866 u98 98),Z6580,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2754,Z7521,Z2754,Z2754⟩,Z3765⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4860,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1287,Z5832,Z1287,Z1287⟩,⟨Z2113,(R Z6909 u74 74),Z2113,Z2113⟩,⟨Z3048,(R Z7762 u98 98),Z3048,Z3048⟩⟩,⟨⟨(R u2 Z479 2),Z5330,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u96 Z1452 96),(R Z6064 u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2313,Z7119,Z2313,Z2313⟩,Z3260⟩,⟨⟨(R Z749 u11 11),Z5562,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1650 96),Z6360,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2480 112),(R Z7265 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3553⟩,⟨⟨Z1035,Z5706,Z1035,Z1035⟩,⟨Z1925,Z6656,Z1925,Z1925⟩,⟨(R u55 Z2796 55),Z7540,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3827⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5060,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1327,Z5856,Z1327,Z1327⟩,⟨Z2142,Z6953,Z2142,Z2142⟩,Z3103⟩,⟨⟨(R u75 Z559 75),Z5377,(R u75 Z559 75),(R u75 Z559 75)⟩,⟨(R u85 Z1509 85),Z6136,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2347,(R Z7195 u74 74),Z2347,Z2347⟩,Z3326⟩,⟨⟨Z894,Z5596,Z894,Z894⟩,⟨(R (R Z1733 u33 33) u50 50),Z6420,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2617 113),Z7402,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3632⟩,⟨⟨(R u85 Z1124 85),Z5741,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1973 u98 98),(R Z6731 u74 74),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2888 u119 119),Z7565,(R Z2888 u119 119),(R Z2888 u119 119)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4352,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u85 Z1186 85),Z5783,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2027 u119 119),Z6800,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7698,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z350 u69 69),Z5186,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1385 u11 11),Z5934,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u75 Z2225 75),Z7011,(R u75 Z2225 75),(R u75 Z2225 75)⟩,(R Z3152 u117 117)⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5453,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1561 96),(R Z6202 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2405 48),(R Z7220 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3446⟩,⟨⟨Z980,Z5648,Z980,Z980⟩,⟨Z1822,(R Z6539 u98 98),Z1822,Z1822⟩,⟨(R u55 (R u49 Z2682 49) 55),Z7494,(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,Z3706⟩⟩,⟨⟨⟨Z158,Z4668,Z158,Z158⟩,⟨(R u96 Z1245 96),Z5814,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),Z6858,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7743 u98 98),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z405,Z5284,Z405,Z405⟩,⟨Z1413,Z6028,Z1413,Z1413⟩,⟨(R u112 Z2273 112),Z7082,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3208⟩,⟨⟨Z695,Z5531,Z695,Z695⟩,⟨(R u96 Z1607 96),Z6300,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2456 48),(R (R Z7251 u74 74) u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3501⟩,⟨⟨Z1017,Z5686,Z1017,Z1017⟩,⟨(R Z1870 u98 98),Z6600,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R Z2759 u50 50),(R Z7525 u98 98),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3773⟩⟩,⟨⟨⟨Z247,Z4880,Z247,Z247⟩,⟨Z1299,Z5836,Z1299,Z1299⟩,⟨Z2122,(R Z6914 u74 74),Z2122,Z2122⟩,⟨Z3052,Z7779,Z3052,Z3052⟩⟩,⟨⟨(R u75 Z544 75),Z5337,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1463,Z6080,Z1463,Z1463⟩,⟨Z2330,(R Z7128 u98 98),Z2330,Z2330⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u75 Z767 75),Z5571,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1654 96),Z6368,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2485 112),(R Z7270 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3561⟩,⟨⟨Z1039,Z5720,Z1039,Z1039⟩,⟨Z1931,Z6680,Z1931,Z1931⟩,⟨(R u55 Z2807 55),Z7545,(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3832⟩⟩,⟨⟨⟨Z308,Z5111,Z308,Z308⟩,⟨Z1335,Z5860,Z1335,Z1335⟩,⟨Z2156,(R Z6961 u98 98),Z2156,Z2156⟩,Z3108⟩,⟨⟨(R u75 Z563 75),Z5392,(R u75 Z563 75),(R u75 Z563 75)⟩,⟨Z1515,Z6152,Z1515,Z1515⟩,⟨(R u48 Z2359 48),(R Z7200 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3335⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5613,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6440,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2646,(R Z7413 u98 98),Z2646,Z2646⟩,Z3647⟩,⟨⟨(R u85 Z1128 85),Z5745,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1977,(R Z6749 u74 74),Z1977,Z1977⟩,⟨(R u113 Z2924 113),(R Z7589 u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4452,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1216 32),Z5788,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2035 48),(R Z6808 u98 98),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2988,Z7712,Z2988,Z2988⟩⟩,⟨⟨Z356,Z5191,Z356,Z356⟩,⟨Z1395,(R Z5964 u74 74),Z1395,Z1395⟩,⟨(R u75 Z2231 75),Z7026,(R u75 Z2231 75),(R u75 Z2231 75)⟩,(R Z3157 u117 117)⟩,⟨⟨Z650,Z5482,Z650,Z650⟩,⟨(R u32 Z1577 32),(R Z6212 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2409 48),(R Z7225 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3454⟩,⟨⟨(R Z986 u81 81),Z5652,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1843,(R Z6548 u98 98),Z1843,Z1843⟩,⟨(R u55 (R u49 Z2693 49) 55),(R Z7512 u98 98),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,Z3724⟩⟩,⟨⟨⟨Z174,Z4712,Z174,Z174⟩,⟨Z1255,Z5824,Z1255,Z1255⟩,⟨(R u112 Z2076 112),Z6887,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3031,(R Z7748 u98 98),Z3031,Z3031⟩⟩,⟨⟨(R u65 Z449 65),Z5291,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1431 32),Z6044,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2280 112),Z7087,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3223⟩,⟨⟨(R Z720 u74 74),Z5548,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1642 32),Z6320,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2471 48),(R (R Z7256 u74 74) u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3509⟩,⟨⟨Z1022,Z5697,Z1022,Z1022⟩,⟨(R (R Z1896 u5 5) u33 33),Z6620,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7530 u98 98),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3795⟩⟩,⟨⟨⟨Z267,Z4901,Z267,Z267⟩,⟨(R Z1305 u81 81),Z5847,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2131,(R Z6936 u98 98),Z2131,Z2131⟩,⟨Z3078,Z7802,Z3078,Z3078⟩⟩,⟨⟨(R u75 Z548 75),Z5360,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1478,Z6100,Z1478,Z1478⟩,⟨Z2339,(R Z7136 u98 98),Z2339,Z2339⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5581,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1658 96),Z6384,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2513 113),(R Z7276 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3572⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5727,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1954,Z6708,Z1954,Z1954⟩,⟨(R u55 (R Z2813 u51 51) 55),Z7550,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,Z3852⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5126,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1342,Z5864,Z1342,Z1342⟩,⟨(R Z2185 u74 74),(R Z6982 u98 98),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3115⟩,⟨⟨Z591,Z5396,Z591,Z591⟩,⟨(R u32 Z1533 32),(R Z6174 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2375 112),(R (R Z7205 u74 74) u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3384⟩,⟨⟨Z936,Z5625,Z936,Z936⟩,⟨Z1797,(R Z6495 u98 98),Z1797,Z1797⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7447 u98 98),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3661⟩,⟨⟨Z1137,Z5749,Z1137,Z1137⟩,⟨Z1990,(R Z6756 u74 74),Z1990,Z1990⟩,⟨(R u113 Z2933 113),Z7607,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3877,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u55 Z1155 55),Z5765,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z2004,(R Z6763 u74 74),Z2004,Z2004⟩,⟨Z2942,(R Z7689 u98 98),Z2942,Z2942⟩⟩,⟨⟨Z336,Z5161,Z336,Z336⟩,⟨(R Z1356 u74 74),Z5869,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2201,(R Z6994 u98 98),Z2201,Z2201⟩,(R Z3126 u57 57)⟩,⟨⟨Z618,Z5409,Z618,Z618⟩,⟨(R u96 Z1548 96),(R Z6184 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2386 112),(R Z7210 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3394⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5636,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1810,Z6512,Z1810,Z1810⟩,⟨Z2671,Z7453,Z2671,Z2671⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4596,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1232 96),Z5805,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),Z6838,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2998 u114 114),Z7724,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z379,Z5236,Z379,Z379⟩,⟨Z1401,Z5996,Z1401,Z1401⟩,⟨(R u48 Z2247 48),(R (R Z7043 u74 74) u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3181⟩,⟨⟨Z663,Z5507,Z663,Z663⟩,⟨(R u96 Z1600 96),(R Z6225 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2431 112),(R Z7241 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3467⟩,⟨⟨Z996,Z5669,Z996,Z996⟩,⟨Z1863,(R Z6568 u98 98),Z1863,Z1863⟩,⟨Z2748,Z7517,Z2748,Z2748⟩,Z3762⟩⟩,⟨⟨⟨Z186,Z4822,Z186,Z186⟩,⟨Z1281,Z5829,Z1281,Z1281⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6906 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3045,(R Z7758 u98 98),Z3045,Z3045⟩⟩,⟨⟨Z475,Z5309,Z475,Z475⟩,⟨(R u96 Z1446 96),Z6058,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2295,Z7094,Z2295,Z2295⟩,Z3249⟩,⟨⟨(R Z746 u11 11),Z5559,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1647 96),Z6344,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2477 112),(R Z7262 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3527⟩,⟨⟨Z1029,Z5702,Z1029,Z1029⟩,⟨(R (R Z1922 u69 69) u117 117),Z6644,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u55 Z2790 55),Z7537,(R u55 Z2790 55),(R u55 Z2790 55)⟩,Z3822⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5028,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1315,Z5852,Z1315,Z1315⟩,⟨Z2138,Z6950,Z2138,Z2138⟩,⟨Z3094,Z7824,Z3094,Z3094⟩⟩,⟨⟨(R u75 Z556 75),Z5370,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u85 Z1503 85),Z6120,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2344,(R (R Z7192 u74 74) u98 98),Z2344,Z2344⟩,Z3320⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5589,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u2 Z1725 2),Z6408,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u113 Z2605 113),(R Z7286 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3616⟩,⟨⟨Z1095,Z5738,Z1095,Z1095⟩,⟨Z1970,(R Z6721 u98 98),Z1970,Z1970⟩,⟨Z2866,Z7559,Z2866,Z2866⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4032,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u85 Z1177 85),Z5776,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2018,Z6797,Z2018,Z2018⟩,⟨Z2962,(R Z7695 u98 98),Z2962,Z2962⟩⟩,⟨⟨(R Z347 u69 69),Z5183,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1360,Z5882,Z1360,Z1360⟩,⟨(R u75 Z2219 75),(R Z6999 u98 98),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3141⟩,⟨⟨Z634,Z5415,Z634,Z634⟩,⟨(R u96 Z1558 96),(R (R Z6196 u74 74) u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2390 112),(R Z7216 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3434⟩,⟨⟨Z971,Z5644,Z971,Z971⟩,⟨Z1817,Z6532,Z1817,Z1817⟩,⟨(R Z2677 u114 114),(R Z7491 u98 98),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4644,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1241 96),Z5811,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),(R Z6842 u98 98),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3009,(R Z7740 u98 98),Z3009,Z3009⟩⟩,⟨⟨Z392,Z5269,Z392,Z392⟩,⟨(R u75 Z1405 75),Z6012,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u48 Z2259 48),(R Z7052 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3204⟩,⟨⟨(R Z670 u69 69),Z5524,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1604 96),(R Z6230 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2435 112),(R (R Z7248 u74 74) u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3496⟩,⟨⟨Z1008,Z5682,Z1008,Z1008⟩,⟨(R Z1867 u98 98),Z6584,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2755 u50 50),(R Z7522 u98 98),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3767⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4875,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1290,Z5833,Z1290,Z1290⟩,⟨Z2115,(R Z6910 u74 74),Z2115,Z2115⟩,⟨Z3049,Z7769,Z3049,Z3049⟩⟩,⟨⟨(R u75 Z539 75),Z5332,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u96 Z1456 96),Z6068,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2314,Z7120,Z2314,Z2314⟩,(R Z3261 u119 119)⟩,⟨⟨(R u75 Z761 75),Z5563,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1651 96),(R Z6362 u98 98),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2481 112),(R Z7266 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3555⟩,⟨⟨Z1036,Z5707,Z1036,Z1036⟩,⟨Z1927,Z6664,Z1927,Z1927⟩,⟨(R u55 Z2797 55),Z7541,(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5072,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1329,Z5857,Z1329,Z1329⟩,⟨Z2144,Z6954,Z2144,Z2144⟩,Z3104⟩,⟨⟨(R u75 Z560 75),Z5381,(R u75 Z560 75),(R u75 Z560 75)⟩,⟨(R u85 Z1510 85),Z6140,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2349 48),(R Z7196 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3328⟩,⟨⟨(R u2 Z897 2),Z5597,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨Z1765,Z6424,Z1765,Z1765⟩,⟨(R Z2626 u119 119),Z7403,(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3639⟩,⟨⟨(R u85 Z1125 85),Z5742,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1974,Z6734,Z1974,Z1974⟩,⟨(R Z2890 u119 119),Z7566,(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4404,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u85 Z1188 85),Z5784,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2028 u119 119),Z6801,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7702,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z352 u69 69),Z5188,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1388,Z5950,Z1388,Z1388⟩,⟨(R u75 Z2228 75),Z7015,(R u75 Z2228 75),(R u75 Z2228 75)⟩,(R Z3153 u117 117)⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5473,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),(R Z6206 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2406 48),(R Z7221 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3447⟩,⟨⟨(R Z983 u81 81),Z5649,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1828,(R Z6540 u98 98),Z1828,Z1828⟩,⟨(R u49 Z2686 49),Z7495,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3708⟩⟩,⟨⟨⟨Z159,Z4676,Z159,Z159⟩,⟨(R u96 Z1247 96),Z5815,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),Z6862,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7745 u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z5286,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u32 Z1414 32),Z6032,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2274 112),Z7084,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3210⟩,⟨⟨Z697,Z5534,Z697,Z697⟩,⟨(R u96 Z1608 96),Z6308,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2457 48),(R (R Z7252 u74 74) u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3503⟩,⟨⟨Z1018,Z5690,Z1018,Z1018⟩,⟨Z1871,Z6604,Z1871,Z1871⟩,⟨Z2775,(R Z7526 u98 98),Z2775,Z2775⟩,Z3774⟩⟩,⟨⟨⟨Z261,Z4882,Z261,Z261⟩,⟨(R Z1301 u81 81),Z5837,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2125,(R Z6915 u74 74),Z2125,Z2125⟩,⟨Z3054,Z7780,Z3054,Z3054⟩⟩,⟨⟨(R u75 Z545 75),Z5339,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1466,Z6084,Z1466,Z1466⟩,⟨Z2335,(R Z7130 u98 98),Z2335,Z2335⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u75 Z768 75),Z5573,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1655 96),Z6372,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2487 112),(R Z7271 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3564⟩,⟨⟨Z1040,Z5723,Z1040,Z1040⟩,⟨Z1934,Z6684,Z1934,Z1934⟩,⟨(R u55 (R Z2808 u51 51) 55),Z7546,(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,Z3842⟩⟩,⟨⟨⟨Z309,Z5116,Z309,Z309⟩,⟨Z1337,Z5861,Z1337,Z1337⟩,⟨Z2162,Z6963,Z2162,Z2162⟩,Z3109⟩,⟨⟨(R u75 Z564 75),Z5393,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u32 Z1520 32),Z6160,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2360 48),(R Z7201 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3337⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5621,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6444,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2647,Z7414,Z2647,Z2647⟩,Z3649⟩,⟨⟨(R u85 Z1129 85),Z5746,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u55 Z1980 55),(R Z6750 u74 74),(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R u113 Z2927 113),(R Z7590 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4492,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u32 Z1218 32),Z5794,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2038 48),Z6813,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2993 u114 114),Z7713,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z357,Z5192,Z357,Z357⟩,⟨(R u75 Z1396 75),Z5973,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u75 Z2234 75),Z7029,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3158⟩,⟨⟨Z651,Z5499,Z651,Z651⟩,⟨(R u32 Z1578 32),(R Z6214 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2411 48),(R Z7226 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3456⟩,⟨⟨(R Z988 u81 81),Z5658,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1844,(R Z6552 u98 98),Z1844,Z1844⟩,⟨(R u49 Z2698 49),Z7513,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3756⟩⟩,⟨⟨⟨Z175,Z4716,Z175,Z175⟩,⟨(R (R Z1275 u9 9) u17 17),Z5825,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2083,(R Z6891 u98 98),Z2083,Z2083⟩,⟨Z3032,(R Z7749 u98 98),Z3032,Z3032⟩⟩,⟨⟨(R u65 Z450 65),Z5303,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1432 32),Z6046,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2281 112),Z7088,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3224⟩,⟨⟨Z721,Z5551,Z721,Z721⟩,⟨(R u96 Z1643 96),Z6324,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2472 112),(R Z7257 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3510⟩,⟨⟨Z1023,Z5698,Z1023,Z1023⟩,⟨(R (R Z1897 u5 5) u33 33),Z6624,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z2783 u114 114) u117 117),Z7531,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3810⟩⟩,⟨⟨⟨Z287,Z4902,Z287,Z287⟩,⟨(R Z1306 u81 81),Z5848,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2133,Z6941,Z2133,Z2133⟩,⟨Z3080,Z7811,Z3080,Z3080⟩⟩,⟨⟨(R u75 Z550 75),Z5362,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨Z1485,(R Z6102 u74 74),Z1485,Z1485⟩,⟨Z2340,Z7172,Z2340,Z2340⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5583,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6392,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),(R Z7280 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3578⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5729,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1958,Z6712,Z1958,Z1958⟩,⟨Z2840,Z7551,Z2840,Z2840⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5132,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1348,Z5865,Z1348,Z1348⟩,⟨(R (R Z2186 u74 74) u98 98),Z6985,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,Z3119⟩,⟨⟨(R u75 Z599 75),Z5404,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1534 32),(R Z6176 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2376 112),(R Z7206 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3385⟩,⟨⟨Z941,Z5628,Z941,Z941⟩,⟨Z1798,(R Z6496 u98 98),Z1798,Z1798⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7448 u98 98),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3663⟩,⟨⟨Z1140,Z5752,Z1140,Z1140⟩,⟨(R u55 Z1991 55),(R Z6757 u74 74),(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R u113 Z2934 113),Z7611,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3872⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31953 ok31953)
