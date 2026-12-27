import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s36042 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 954862087988478004) (lf 2113542) (lf 2113542)) (node (lf 101716168319113) (lf 7453124193896525578252) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893165199) (lf 1099008059235991572) (lf 13893165199) (lf 13893165199)) (node (lf 16980484285) (lf 135253218738246) (lf 16980484285) (lf 16980484285))) (node (node (lf 1207006484530069517) (lf 5829873772398985314328) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 33538661720085) (lf 7748515293456293724172) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901705) (lf 7748524306153106620438) (lf 8120901705) (lf 8120901705)) (node (lf 3473695) (lf 8707773038774536716358) (lf 3473695) (lf 3473695))) (node (node (lf 47830836387863) (lf 1098993766457311314) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107765) (lf 8707610878401625505806) (lf 8389107765) (lf 8389107765)) (node (lf 136355549610152) (lf 8707755000186771390490) (lf 136355549610152) (lf 136355549610152)) (lf 3359067)) (node (node (lf 10478020867438799912972) (lf 7453223270889304653832) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 5839069255) (lf 1062934181702746132) (lf 5839069255) (lf 5839069255)) (node (lf 1135041812513849524) (lf 9224471005331995918372) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 954852741401444376))) (node (node (node (lf 13221798021) (lf 981891933365026870) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 82472767504396) (lf 103915460010125) (lf 103915460010125)) (node (lf 133605092925651) (lf 9076491721079005593622) (lf 133605092925651) (lf 133605092925651)) (node (lf 3227907) (lf 137455463252086) (lf 3227907) (lf 3227907))) (node (node (lf 7527046286980976582788) (lf 7527109346167288709164) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 65425170161703) (lf 675618010907705358) (lf 65425170161703) (lf 65425170161703)) (node (lf 16846119115) (lf 9224470997635414523926) (lf 16846119115) (lf 16846119115)) (node (lf 3227955) (lf 9076743951245441122378) (lf 3227955) (lf 3227955))) (node (node (lf 118209782161559) (lf 7305550239107557474312) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341815) (lf 945833992576712718) (lf 4228341815) (lf 4228341815)) (node (lf 132507057627309) (lf 7305658340891777351716) (lf 132507057627309) (lf 132507057627309)) (lf 3506545)) (node (node (lf 104464276209806) (lf 9127215112) (lf 104464276209806) (lf 104464276209806)) (node (lf 48933166948361) (lf 91262820859924) (lf 48933166948361) (lf 48933166948361)) (node (lf 140204310421719) (lf 1098969576328544294) (lf 140204310421719) (lf 140204310421719)) (lf 954870333855924252))) (node (node (node (lf 40134925950983) (lf 1117004868713644108) (lf 40134925950983) (lf 40134925950983)) (node (lf 105015105872015) (lf 7305649320498383061004) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544308436063486509076) (lf 7305658333195195957270) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3293453) (lf 1098989367538040882) (lf 3293453) (lf 3293453))) (node (node (lf 113811198828687) (lf 9127075848) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825655833) (lf 675618012786769934) (lf 3825655833) (lf 3825655833)) (node (lf 1679517) (lf 7305658335394219212826) (lf 1679517) (lf 1679517)) (lf 3506497)) (node (node (lf 84628054252200188107194376) (lf 1062924286098046984) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819226783) (lf 9224263827654508593166) (lf 12819226783) (lf 12819226783)) (node (lf 131957100495022) (lf 882795691481907236) (lf 131957100495022) (lf 131957100495022)) (lf 3309947)) (node (node (lf 774711505958748292) (lf 1125974681821003784) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8043708269824413548682) (lf 16509747220) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905708437688) (lf 7748542329347709157414) (lf 136905708437688) (lf 136905708437688)) (lf 810740302842593320))) (node (node (node (lf 900812294115631236) (lf 1135024764781297750) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16174686381) (lf 108861046964236) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038939215052822) (lf 882787994900512790) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3375385) (lf 9076689904751377694788) (lf 3375385) (lf 3375385))) (node (node (lf 96766755192968) (lf 891803990382395425) (lf 96766755192968) (lf 96766755192968)) (node (lf 1531963) (lf 90169483231246) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 882790193923768346) (lf 1925315) (lf 1925315)) (lf 3244363)) (node (node (lf 102815008792731) (lf 9224047651573859532808) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 882787994900283412) (lf 1613893) (lf 1613893)) (node (lf 68727597867093) (lf 9002902910864219226148) (lf 68727597867093) (lf 68727597867093)) (lf 837759150552727568)) (node (node (lf 31338833174565) (lf 9076707886164538376200) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906480331) (lf 1126007667169984532) (lf 15906480331) (lf 15906480331)) (node (lf 9298289549712696230074) (lf 14093533234) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 954870334929666092)))) (node (node (node (node (lf 1597573) (lf 981883685752750132) (lf 1597573) (lf 1597573)) (node (lf 12416524425) (lf 738667307118788620) (lf 12416524425) (lf 12416524425)) (node (lf 7583965263) (lf 1126034055449444372) (lf 7583965263) (lf 7583965263)) (node (lf 14093889002893308837950) (lf 134153975529546) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 112709673787531) (lf 7822230218754297856024) (lf 112709673787531) (lf 112709673787531)) (node (lf 103366442524836) (lf 7453376395475658784780) (lf 103366442524836) (lf 103366442524836)) (node (lf 52232909905995) (lf 9224263832052555104278) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260709) (lf 8707809067571555745862) (lf 3260709) (lf 3260709))) (node (node (lf 30238650327047) (lf 7305541231908302716936) (lf 30238650327047) (lf 30238650327047)) (node (lf 12685107381) (lf 9529868302) (lf 12685107381) (lf 12685107381)) (node (lf 2056427) (lf 7748542322750639390746) (lf 2056427) (lf 2056427)) (lf 3375457)) (node (node (lf 12684861581) (lf 9076536749378697986056) (lf 12684861581) (lf 12684861581)) (node (lf 5302181895) (lf 747687700647411732) (lf 5302181895) (lf 5302181895)) (node (lf 8121147479) (lf 108862791794726) (lf 8121147479) (lf 8121147479)) (lf 981891931351760920))) (node (node (node (lf 2617319431) (lf 963872585778118714) (lf 2617319431) (lf 2617319431)) (node (lf 846773498580074636) (lf 6051225687487578062860) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8929206034056162730178) (lf 738672805616582678) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 3326211) (lf 1062957271447273522) (lf 3326211) (lf 3326211))) (node (node (lf 43433863667727) (lf 9371864818334892130348) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669479) (lf 9529622542) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 738675004639838234) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359031) (lf 9224434997425697816650) (lf 3359031) (lf 3359031))) (node (node (lf 819742003801809042) (lf 9076437670186895654920) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228309039) (lf 7305793436785970806798) (lf 4228309039) (lf 4228309039)) (node (lf 1135037413930401964) (lf 9002758795676143108132) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3342709)) (node (node (lf 270361) (lf 115457848393736) (lf 270361) (lf 270361)) (node (lf 110514274869385) (lf 945847186716147732) (lf 110514274869385) (lf 110514274869385)) (node (lf 1144050661371822294) (lf 7453367402570055188518) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 1144003926019784732))) (node (node (node (lf 9740061028098951421958) (lf 963883583041880142) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 855780697969049742) (lf 9002749775282748817420) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16443416773) (lf 9002758787979561713686) (lf 16443416773) (lf 16443416773)) (node (lf 3375377) (lf 1098993765584617522) (lf 3375377) (lf 3375377))) (node (node (lf 927837191354318991) (lf 945833992576573454) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639529) (lf 7748308128972945932302) (lf 8120639529) (lf 8120639529)) (node (lf 6376087631) (lf 9002758790178584969242) (lf 6376087631) (lf 6376087631)) (lf 3195205)) (node (node (lf 12349284502) (lf 5682272789415183171592) (lf 12349284502) (lf 12349284502)) (node (lf 96718788214909369626001440) (lf 9224281842053018107918) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1657395039200477232) (lf 1062939679261081636) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3416479)) (node (node (lf 30239724216359) (lf 8707745983091911983112) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 111055640870932) (lf 1679437) (lf 1679437)) (node (lf 68727731871803) (lf 9224281855247157641254) (lf 68727731871803) (lf 68727731871803)) (lf 954855490918711336))) (node (node (node (lf 10403029131) (lf 1117012567442522202) (lf 10403029131) (lf 10403029131)) (node (lf 32439284441139) (lf 134149814779916) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116066455) (lf 1062931982679687190) (lf 135804116066455) (lf 135804116066455)) (node (lf 3490073) (lf 9002920942854914785348) (lf 3490073) (lf 3490073))) (node (node (lf 14161240211) (lf 13154394180) (lf 14161240211) (lf 14161240211)) (node (lf 67624193450035) (lf 7453223274187839537166) (lf 67624193450035) (lf 67624193450035)) (node (lf 133056612024482) (lf 1062934181702942746) (lf 133056612024482) (lf 133056612024482)) (lf 3457357)) (node (node (lf 6862900449933387776138) (lf 7231817306008113594376) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 178125984563269) (lf 1062931982679457812) (lf 178125984563269) (lf 178125984563269)) (node (lf 1675405039931916340) (lf 8707773020082839044132) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 963877532305375248)) (node (node (lf 10920724715757726105608) (lf 9076743914961557405704) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13758931085) (lf 1098987168514752532) (lf 13758931085) (lf 13758931085)) (node (lf 14020102025499227619436) (lf 16778215474) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 1080958479508570156)))) (node (node (node (node (lf 1335443) (lf 1135006073083625524) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 882782497342128140) (lf 59926672416805) (lf 59926672416805)) (node (lf 7583965201) (lf 84672461881366) (lf 7583965201) (lf 7583965201)) (node (lf 17114783935) (lf 134154512400466) (lf 17114783935) (lf 17114783935))) (node (node (lf 95118293082253) (lf 8043591149838238384156) (lf 95118293082253) (lf 95118293082253)) (node (lf 134153036538020) (lf 9224263826554996965388) (lf 134153036538020) (lf 134153036538020)) (node (lf 67626072694859) (lf 9076707893861119770646) (lf 67626072694859) (lf 67626072694859)) (node (lf 3457321) (lf 9003074066341757288518) (lf 3457321) (lf 3457321))) (node (node (lf 10256632915856673923078) (lf 639585915219591176) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12685058221) (lf 115458251046926) (lf 12685058221) (lf 12685058221)) (node (lf 68727060930637) (lf 8707809043382299934746) (lf 68727060930637) (lf 68727060930637)) (lf 3514795)) (node (node (lf 86441664369572614550798350) (lf 7231871349203642138632) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 963883583378350274) (lf 891802890870751252) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 8523800631) (lf 134151559610406) (lf 8523800631) (lf 8523800631)) (lf 774708756574732316))) (node (node (node (lf 4764852231) (lf 1135009371618508858) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763625100) (lf 7748326142271943819276) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8929206034056095482002) (lf 7748371183765775745046) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3514795) (lf 909835981346619442) (lf 3514795) (lf 3514795))) (node (node (lf 81605370723245044590043142) (lf 7822338320538517733428) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 135801968320663) (lf 909805195020632078) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794261) (lf 7748371185964799000602) (lf 1794261) (lf 1794261)) (node (lf 3522871) (lf 9224435001823744327762) (lf 3522871) (lf 3522871))) (node (node (lf 963870386419851410) (lf 738665108095533064) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341855) (lf 9002893891570336563214) (lf 8523341855) (lf 8523341855)) (node (lf 17114734799) (lf 107763145932836) (lf 17114734799) (lf 17114734799)) (lf 3449251)) (node (node (lf 1351717) (lf 137448081276936) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1125991174495322132) (lf 1663051) (lf 1663051)) (node (lf 1144050111280234678) (lf 9076680881059448520742) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 819744752982736926))) (node (node (node (lf 92918464454789) (lf 981901277938794580) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583703057) (lf 7231871351402665394188) (lf 7583703057) (lf 7583703057)) (node (lf 48934106587159) (lf 107762206408726) (lf 48934106587159) (lf 48934106587159)) (node (lf 3277077) (lf 1108015258624950322) (lf 3277077) (lf 3277077))) (node (node (lf 82208726765350394861289480) (lf 115454224113684) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416639129) (lf 84671925010446) (lf 12416639129) (lf 12416639129)) (node (lf 6376054815) (lf 107762474844186) (lf 6376054815) (lf 6376054815)) (lf 3342661)) (node (node (lf 32437673631771) (lf 675614714251886600) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548473) (lf 9003074035555431710734) (lf 1548473) (lf 1548473)) (node (lf 16577896691) (lf 7453367401470543560740) (lf 16577896691) (lf 16577896691)) (lf 3359103)) (node (node (lf 3691372583) (lf 7748524298456525225992) (lf 3691372583) (lf 3691372583)) (node (lf 59928551710733) (lf 135247849472020) (lf 59928551710733) (lf 59928551710733)) (node (lf 1702428837122097210) (lf 9224317884044176670758) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 1116999921246863400))) (node (node (node (lf 13624369291) (lf 1144052854756982908) (lf 13624369291) (lf 13624369291)) (node (lf 168229171806259) (lf 891789696731332620) (lf 168229171806259) (lf 168229171806259)) (node (lf 135254360244374) (lf 7305793441184017317910) (lf 135254360244374) (lf 135254360244374)) (node (lf 3293467) (lf 9002956971651933814852) (lf 3293467) (lf 3293467))) (node (node (lf 46732801155093) (lf 13557047370) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001528610971) (lf 9076536752677232869390) (lf 138001528610971) (lf 138001528610971)) (node (lf 16712081609) (lf 7305793443383040573466) (lf 16712081609) (lf 16712081609)) (lf 3195219)) (node (node (lf 8043618171440365453450) (lf 9002704737087451774984) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 117111747289221) (lf 738675003700232212) (lf 117111747289221) (lf 117111747289221)) (node (lf 139104664576181) (lf 8707809048879858073636) (lf 139104664576181) (lf 139104664576181)) (lf 734173610880778264)) (node (node (lf 92919941079177) (lf 9076897037348888281096) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 1062960569982205972) (lf 1695823) (lf 1695823)) (node (lf 139105067245805) (lf 129755526299716) (lf 139105067245805) (lf 139105067245805)) (lf 954870335063883822)))) (node (node (node (node (lf 11074084997) (lf 954863187500105782) (lf 11074084997) (lf 11074084997)) (node (lf 11068532865974057410572) (lf 1062926485121302540) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 185823237144659) (lf 7453178242589612261398) (lf 185823237144659) (lf 185823237144659)) (node (lf 1056889) (lf 135255768875116) (lf 1056889) (lf 1056889))) (node (node (lf 7526974222789667537028) (lf 8043591150937750011934) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65425170161715) (lf 8707809035685718540300) (lf 65425170161715) (lf 65425170161715)) (node (lf 12765696389844702937114) (lf 9076743922658138800150) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3522863) (lf 9224471024023693590598) (lf 3522863) (lf 3522863))) (node (node (lf 100615582834835) (lf 6124958618387998687240) (lf 100615582834835) (lf 100615582834835)) (node (lf 16980091053) (lf 137448483930126) (lf 16980091053) (lf 16980091053)) (node (lf 1639378441600868396) (lf 9224470999834437779482) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3342701)) (node (node (lf 105014031999119) (lf 8707610875103090622472) (lf 105014031999119) (lf 105014031999119)) (node (lf 1646665) (lf 1098968476816801812) (lf 1646665) (lf 1646665)) (node (lf 136905775538359) (lf 891803990382493734) (lf 136905775538359) (lf 136905775538359)) (lf 837759151358033948))) (node (node (node (lf 1122313) (lf 954875282128011340) (lf 1122313) (lf 1122313)) (node (lf 1360121175480778766) (lf 6125057699778824273932) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 46734814781461) (lf 9224110709665224228886) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260681) (lf 1107994367903711282) (lf 3260681) (lf 3260681))) (node (node (lf 96217938927759) (lf 7896161326730020814902) (lf 96217938927759) (lf 96217938927759)) (node (lf 1107986675685179542) (lf 1125977980355641358) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1745101) (lf 9224110711864247484442) (lf 1745101) (lf 1745101)) (node (lf 3375425) (lf 9224480052113669275756) (lf 3375425) (lf 3375425))) (node (node (lf 48929945346069) (lf 882780298318872584) (lf 48929945346069) (lf 48929945346069)) (node (lf 17114325179) (lf 7748524301755060109326) (lf 17114325179) (lf 17114325179)) (node (lf 15772278959) (lf 129753378816036) (lf 15772278959) (lf 15772278959)) (lf 3187075)) (node (node (lf 160532187676709) (lf 945830694041829384) (lf 160532187676709) (lf 160532187676709)) (node (lf 181425459003467) (lf 13556596756) (lf 181425459003467) (lf 181425459003467)) (node (lf 13872528070710125068344) (lf 8707755006783841157158) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 963877533244899358))) (node (node (node (lf 110512261177481) (lf 1135023665269669972) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702673) (lf 8707610877302113878028) (lf 11879702673) (lf 11879702673)) (node (lf 65426781003799) (lf 129752439291926) (lf 65426781003799) (lf 65426781003799)) (node (lf 3211543) (lf 7453376426261984362564) (lf 3211543) (lf 3211543))) (node (node (lf 79724190736521) (lf 11006148641) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622837) (lf 8707556835206096961550) (lf 16711622837) (lf 16711622837)) (node (lf 105785658223678075989245982) (lf 129752707727386) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3424585)) (node (node (lf 1270046982769180699) (lf 7748308125674411048968) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1614019) (lf 693636807732150292) (lf 1614019) (lf 1614019)) (node (lf 16577880275) (lf 9076680879959936892964) (lf 16577880275) (lf 16577880275)) (lf 734170311808974864)) (node (node (lf 100066833784994) (lf 9224263824355973709832) (lf 100066833784994) (lf 100066833784994)) (node (lf 12249124496039062568972) (lf 945863679390810132) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 140204578857179) (lf 9224480013630762303526) (lf 140204578857179) (lf 140204578857179)) (lf 900814494413422636))) (node (node (node (lf 42333143965709) (lf 6641602564839673528336) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538661834773) (lf 1098955282677383180) (lf 33538661834773) (lf 33538661834773)) (node (lf 5973401625) (lf 9002893895968383074326) (lf 5973401625) (lf 5973401625)) (node (lf 3440925) (lf 9076861041537218084932) (lf 3440925) (lf 3440925))) (node (node (lf 1243039680132481045) (lf 16778215457) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 137451705688218) (lf 7231871352502177021966) (lf 137451705688218) (lf 137451705688218)) (node (lf 16644964552) (lf 9076680874462378754074) (lf 16644964552) (lf 16644964552)) (lf 3342675)) (node (node (lf 33537051025429) (lf 90169080578056) (lf 33537051025429) (lf 33537051025429)) (node (lf 954875284410613892) (lf 882790193923571732) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 139104664330421) (lf 9003074047650059616292) (lf 139104664330421) (lf 139104664330421)) (lf 878300893584719896)) (node (node (lf 12416524455) (lf 78074720927756) (lf 12416524455) (lf 12416524455)) (node (lf 12322848423588720590862) (lf 1062964968028782612) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139105067180221) (lf 111063962566726) (lf 139105067180221) (lf 139105067180221)) (lf 1135014320159031342))))) (node (node (node (node (node (lf 1138821) (lf 954870335466537012) (lf 1138821) (lf 1138821)) (node (lf 12416524453) (lf 7748272099076415275020) (lf 12416524453) (lf 12416524453)) (node (lf 113813011087502) (lf 1108015258624950292) (lf 113813011087502) (lf 113813011087502)) (node (lf 1139548161054703804) (lf 137452242026566) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1207006484530167821) (lf 6641539518842936737816) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 64324987297813) (lf 9002893890470824935436) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973286937) (lf 8707754997987748134934) (lf 5973286937) (lf 5973286937)) (node (lf 3178789) (lf 9002920943954426413126) (lf 3178789) (lf 3178789))) (node (node (lf 30238247673863) (lf 5682227753418909384712) (lf 30238247673863) (lf 30238247673863)) (node (lf 4094009373) (lf 9002758783581515202574) (lf 4094009373) (lf 4094009373)) (node (lf 1941739) (lf 9002902905366661087258) (lf 1941739) (lf 1941739)) (lf 3391835)) (node (node (lf 103914386186381) (lf 7748371176069194350600) (lf 103914386186381) (lf 103914386186381)) (node (lf 4899528711) (lf 1098962979258581012) (lf 4899528711) (lf 4899528711)) (node (lf 1135043461982617780) (lf 9224480012531250675748) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 954870333587488792))) (node (node (node (lf 882795696314450053) (lf 1135007172595253302) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 130304812884133) (lf 675616913275142156) (lf 130304812884133) (lf 130304812884133)) (node (lf 120410819158163) (lf 9224065673668950442006) (lf 120410819158163) (lf 120410819158163)) (node (lf 3260675) (lf 891820483057057842) (lf 3260675) (lf 3260675))) (node (node (lf 1171471) (lf 8855274919476792344620) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 693632409685622798) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698504347) (lf 9224480004834669281302) (lf 14698504347) (lf 14698504347)) (node (lf 3277107) (lf 9224317903835385970762) (lf 3277107) (lf 3277107))) (node (node (lf 100615985488019) (lf 7453124191697502322696) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228341807) (lf 1062927584633176078) (lf 4228341807) (lf 4228341807)) (node (lf 1135039063399416012) (lf 7453232293481722200100) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3178869)) (node (node (lf 104464276177038) (lf 107761266884616) (lf 104464276177038) (lf 104464276177038)) (node (lf 99135164195684672269221896) (lf 882796790993436692) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 140204310421687) (lf 1107976775717503014) (lf 140204310421687) (lf 140204310421687)) (lf 981874339434151964))) (node (node (node (lf 22541666230281) (lf 1135019267223158860) (lf 22541666230281) (lf 22541666230281)) (node (lf 12819226791) (lf 7453223273088327909388) (lf 12819226791) (lf 12819226791)) (node (lf 14295916741) (lf 7453232285785140805654) (lf 14295916741) (lf 14295916741)) (node (lf 3326221) (lf 1107996566926999602) (lf 3326221) (lf 3326221))) (node (node (lf 783713206245908618) (lf 9127862280) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8120639543) (lf 7231799294908138962958) (lf 8120639543) (lf 8120639543)) (node (lf 2072733) (lf 7453232287984164061210) (lf 2072733) (lf 2072733)) (lf 3522881)) (node (node (lf 101715094462601) (lf 1098953083653881864) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325167) (lf 7748542316153569624078) (lf 17114325167) (lf 17114325167)) (node (lf 139654084542638) (lf 891802890870865956) (lf 139654084542638) (lf 139654084542638)) (lf 3342715)) (node (node (lf 810740302977712260) (lf 7305793433487435923464) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8634004080183119200394) (lf 16778215444) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2056315) (lf 8707773021182350671910) (lf 2056315) (lf 2056315)) (lf 878301994170105896))) (node (node (node (lf 900812294652502148) (lf 1144031966183538774) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879653521) (lf 111060070252556) (lf 11879653521) (lf 11879653521)) (node (lf 135804116164807) (lf 891795194289471510) (lf 135804116164807) (lf 135804116164807)) (node (lf 3408153) (lf 9224263857341322543172) (lf 3408153) (lf 3408153))) (node (node (lf 96766755176584) (lf 891803994342080550) (lf 96766755176584) (lf 96766755176584)) (node (lf 33539064487963) (lf 738668407570071566) (lf 33539064487963) (lf 33539064487963)) (node (lf 1925283) (lf 891797393312727066) (lf 1925283) (lf 1925283)) (lf 3260747)) (node (node (lf 120407194820755) (lf 6125012661583527231496) (lf 120407194820755) (lf 120407194820755)) (node (lf 46734412161093) (lf 891795194289242132) (lf 46734412161093) (lf 46734412161093)) (node (lf 68727329169461) (lf 9076689887159191650340) (lf 68727329169461) (lf 68727329169461)) (lf 918823943845543952)) (node (node (lf 22542605918217) (lf 9224281838754483224584) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980237) (lf 909835981346619412) (lf 13758980237) (lf 13758980237)) (node (lf 9372076526007534436538) (lf 15838576690) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 963864889196724268)))) (node (node (node (node (lf 1204363) (lf 981891933230809140) (lf 1204363) (lf 1204363)) (node (lf 6789194545579406164104) (lf 747674506507747340) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465169) (lf 1126035154961088532) (lf 5436465169) (lf 5436465169)) (node (lf 17114816759) (lf 135253487173706) (lf 17114816759) (lf 17114816759))) (node (node (lf 112711552835723) (lf 7896026202248525037592) (lf 112711552835723) (lf 112711552835723)) (node (lf 1098981675520925860) (lf 7748524300655548481548) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 67626341195859) (lf 7748542320551616135190) (lf 67626341195859) (lf 67626341195859)) (node (lf 3309861) (lf 9002956972751445442630) (lf 3309861) (lf 3309861))) (node (node (lf 47830836371463) (lf 7453115184498247565320) (lf 47830836371463) (lf 47830836371463)) (node (lf 12685107373) (lf 107761669537806) (lf 12685107373) (lf 12685107373)) (node (lf 1925323) (lf 8707773014585280905242) (lf 1925323) (lf 1925323)) (lf 3408225)) (node (node (lf 1302559) (lf 9224110701968642834440) (lf 1302559) (lf 1302559)) (node (lf 5839052807) (lf 11006148628) (lf 5839052807) (lf 5839052807)) (node (lf 8121147447) (lf 111061815083046) (lf 8121147447) (lf 8121147447)) (lf 1134996726496591896))) (node (node (node (lf 4764803079) (lf 963877535123947578) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877965025444) (lf 6125012663782550487052) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8043744303020015894674) (lf 7231862349700968775702) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3350935) (lf 1098986069003108402) (lf 3350935) (lf 3350935))) (node (node (lf 9961448981879765196806) (lf 8855419034664868462636) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 135802102669463) (lf 78068681179150) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407855771) (lf 7231862351899992031258) (lf 138003407855771) (lf 138003407855771)) (node (lf 3424567) (lf 9076897073632771997770) (lf 3424567) (lf 3424567))) (node (node (lf 963857191877664914) (lf 9224011622776840503304) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8523341879) (lf 7453367389375915655182) (lf 8523341879) (lf 8523341879)) (node (lf 17114734827) (lf 9076545771971115532324) (lf 17114734827) (lf 17114734827)) (lf 3252619)) (node (node (lf 270353) (lf 129751499767816) (lf 270353) (lf 270353)) (node (lf 13490512009) (lf 1062940778772611092) (lf 13490512009) (lf 13490512009)) (node (lf 1144050661371822262) (lf 7748515307749944885286) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 774708756708950046))) (node (node (node (lf 9740205143287027277830) (lf 981897981551394894) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3288719405) (lf 9224110704167666089996) (lf 3288719405) (lf 3288719405)) (node (lf 134154714497220) (lf 9076545764274534137878) (lf 134154714497220) (lf 134154714497220)) (node (lf 3457297) (lf 1108000964973576242) (lf 3457297) (lf 3457297))) (node (node (lf 927837191354310794) (lf 945833995731091470) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639513) (lf 9002686725987477143566) (lf 8120639513) (lf 8120639513)) (node (lf 8523604059) (lf 9076545766473557393434) (lf 8523604059) (lf 8523604059)) (lf 3227973)) (node (node (lf 101165338640520) (lf 6051207670890045292552) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564861) (lf 8707809036785230168078) (lf 1564861) (lf 1564861)) (node (lf 13577380161132188794928) (lf 1107975676205875236) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3441021)) (node (node (lf 30239321546759) (lf 9076680864566774104072) (lf 30239321546759) (lf 30239321546759)) (node (lf 44535388921925) (lf 115454224252948) (lf 44535388921925) (lf 44535388921925)) (node (lf 69827243499579) (lf 8707809049979369701414) (lf 69827243499579) (lf 69827243499579)) (lf 954870334661230632))) (node (node (node (lf 13624254603) (lf 1135026963804553306) (lf 13624254603) (lf 13624254603)) (node (lf 1378133375436881971) (lf 135249326424076) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 135254360342726) (lf 1098960780235522070) (lf 135254360342726) (lf 135254360342726)) (node (lf 3195163) (lf 9076707919149887209540) (lf 3195163) (lf 3195163))) (node (node (lf 115459056910483) (lf 13288128545) (lf 115459056910483) (lf 115459056910483)) (node (lf 67623924949019) (lf 7748371179367729233934) (lf 67623924949019) (lf 67623924949019)) (node (lf 974919) (lf 1098962979258777626) (lf 974919) (lf 974919)) (lf 3490125)) (node (node (lf 8043492070650799079562) (lf 7305604282303086018568) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 178126521434181) (lf 1098960780235292692) (lf 178126521434181) (lf 178126521434181)) (node (lf 1675407238955171892) (lf 9002920925262728740900) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 981874338628845584)) (node (node (lf 10920724719606218145800) (lf 9224317867551502254088) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 130305886822541) (lf 1107994367903711252) (lf 130305886822541) (lf 130305886822541)) (node (lf 14020102025499227619388) (lf 108864805060676) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 1116987276527599660)))) (node (node (node (node (lf 1597587) (lf 837769597188259894) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 891789696731086860) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 693636809342795798) (lf 1728595) (lf 1728595)) (node (lf 140204511772862) (lf 135254024044626) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 112711552868493) (lf 9297996768450533867548) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 7748542315054057996300) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 9224281846451064619030) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391789) (lf 9076861042636729712710) (lf 3391789) (lf 3391789))) (node (node (lf 10256777031044749778950) (lf 5534662808028219293704) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12685058205) (lf 129751902421006) (lf 12685058205) (lf 12685058205)) (node (lf 68727060930605) (lf 9002956948562189631514) (lf 68727060930605) (lf 68727060930605)) (lf 3178861)) (node (node (lf 86441664369572614550765582) (lf 7305658325498614562824) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 113263121064130) (lf 909817289648668692) (lf 113263121064130) (lf 113263121064130)) (node (lf 69826975031351) (lf 135251071254566) (lf 69826975031351) (lf 69826975031351)) (lf 878297595318222876))) (node (node (node (lf 2617434119) (lf 1144016570873266234) (lf 2617434119) (lf 2617434119)) (node (lf 1433647) (lf 8707556834106585333772) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 8707601875600417259542) (lf 1744981) (lf 1744981)) (node (lf 3547567) (lf 945864778902454322) (lf 3547567) (lf 3547567))) (node (node (lf 9961593105864873598982) (lf 8043735278220454035508) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 855785096552431766) (lf 945833992576466958) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1794253) (lf 8707601877799440515098) (lf 1794253) (lf 1794253)) (node (lf 3359035) (lf 9224471030620763357266) (lf 3359035) (lf 3359035))) (node (node (lf 1253401) (lf 747672307484491784) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 9076680867865308987406) (lf 12819325111) (lf 12819325111)) (node (lf 17114734767) (lf 108862657576996) (lf 17114734767) (lf 17114734767)) (lf 3473785)) (node (node (lf 29140078370853) (lf 882780298319118344) (lf 29140078370853) (lf 29140078370853)) (node (lf 50033081294923) (lf 409620) (lf 50033081294923) (lf 50033081294923)) (node (lf 2039929) (lf 9224254833649393369126) (lf 2039929) (lf 2039929)) (lf 837759151492251678))) (node (node (node (lf 110510650499205) (lf 981901280086278228) (lf 110510650499205) (lf 110510650499205)) (node (lf 91882494582086001678942224) (lf 7305658327697637818380) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232641470487) (lf 108861718052886) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293461) (lf 1126029657402867762) (lf 3293461) (lf 3293461))) (node (node (lf 82209907356971112272592904) (lf 10066599958) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16711622839) (lf 7305604285601620901902) (lf 16711622839) (lf 16711622839)) (node (lf 8523604047) (lf 108861986488346) (lf 8523604047) (lf 8523604047)) (lf 3162439)) (node (node (lf 50029859676187) (lf 7231799291609604079624) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548465) (lf 9076861011850404134926) (lf 1548465) (lf 1548465)) (node (lf 16846332147) (lf 7748515306650433257508) (lf 16846332147) (lf 16846332147)) (lf 3383707)) (node (node (lf 3691307015) (lf 8707754990291166740488) (lf 3691307015) (lf 3691307015)) (node (lf 59928820162629) (lf 137447141163028) (lf 59928820162629) (lf 59928820162629)) (node (lf 1702429936633724986) (lf 9076861025044543668262) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 1134999476013858856))) (node (node (node (lf 909811796654784651) (lf 5756068777307456864272) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 1482805) (lf 909804095509250060) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 7453367393773962166294) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326235) (lf 9076743947946906239044) (lf 3326235) (lf 3326235))) (node (node (lf 46732801187861) (lf 14093533217) (lf 46732801187861) (lf 46732801187861)) (node (lf 104466222637210) (lf 9224110705267177717774) (lf 104466222637210) (lf 104466222637210)) (node (lf 16712081577) (lf 7453367395972985421850) (lf 16712081577) (lf 16712081577)) (lf 3227987)) (node (node (lf 8043618172539877081226) (lf 9076491713382424199176) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 954875284611965122) (lf 747682203089190932) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 139104933028053) (lf 9002956954059747770404) (lf 139104933028053) (lf 139104933028053)) (lf 756694357796782104)) (node (node (lf 11342766245) (lf 9224470989938833129480) (lf 11342766245) (lf 11342766245)) (node (lf 44535523139599) (lf 1098989367538040852) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980599029) (lf 134153572876356) (lf 16980599029) (lf 16980599029)) (lf 963877534318641198)))) (node (node (node (node (lf 13221568645) (lf 954870335600754742) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 1098955282677137420) (lf 97318390243469) (lf 97318390243469)) (node (lf 185823505580115) (lf 7748326147769501958166) (lf 185823505580115) (lf 185823505580115)) (node (lf 1056881) (lf 137454792163436) (lf 1056881) (lf 1056881))) (node (node (lf 7527046280383705464964) (lf 9297996769550045495326) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 30239992635415) (lf 9002956940865608237068) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569931) (lf 9076861016248450646038) (lf 14698569931) (lf 14698569931)) (node (lf 3211569) (lf 9224480031222948347974) (lf 3211569) (lf 3211569))) (node (node (lf 118207768879251) (lf 78074452492296) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091037) (lf 882783596854001678) (lf 16980091037) (lf 16980091037)) (node (lf 1639371844329504812) (lf 91270471270436) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3285391)) (node (node (lf 855771350710796430) (lf 9002758780282980319240) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 44535120453701) (lf 1107975676205760532) (lf 44535120453701) (lf 44535120453701)) (node (lf 140204444672215) (lf 909818389160411174) (lf 140204444672215) (lf 140204444672215)) (lf 918823944650850332))) (node (node (node (lf 22541129293831) (lf 954875284275494988) (lf 22541129293831) (lf 22541129293831)) (node (lf 97318524477583) (lf 90169349013516) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327135158293) (lf 91269531746326) (lf 64327135158293) (lf 64327135158293)) (node (lf 3326217) (lf 1126008766681628722) (lf 3326217) (lf 3326217))) (node (node (lf 113810124972175) (lf 7896161328929044070458) (lf 113810124972175) (lf 113810124972175)) (node (lf 1107989974220062870) (lf 5682272792713718054926) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2072789) (lf 91269800181786) (lf 2072789) (lf 2072789)) (node (lf 3408193) (lf 9224480056511715786868) (lf 3408193) (lf 3408193))) (node (node (lf 48929945329673) (lf 891787497707831304) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819292335) (lf 8707754993589701623822) (lf 12819292335) (lf 12819292335)) (node (lf 17114456239) (lf 134151425392676) (lf 17114456239) (lf 17114456239)) (lf 3219847)) (node (node (lf 99517413531813) (lf 1062924286098292744) (lf 99517413531813) (lf 99517413531813)) (node (lf 181425459019851) (lf 14093533204) (lf 181425459019851) (lf 181425459019851)) (node (lf 16712130805) (lf 9002902911963730853926) (lf 16712130805) (lf 16712130805)) (lf 981874339568369694))) (node (node (node (lf 110512261243017) (lf 1144030866671910996) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686383) (lf 9076545758776975998988) (lf 16174686383) (lf 16174686383)) (node (lf 65426780905495) (lf 134150485868566) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227927) (lf 7748524331441874059332) (lf 3227927) (lf 3227927))) (node (node (lf 97316510998665) (lf 1107975676205760545) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416524441) (lf 9002704740385986658318) (lf 12416524441) (lf 12416524441)) (node (lf 778273) (lf 134150754304026) (lf 778273) (lf 778273)) (lf 3457353)) (node (node (lf 1270064574955225115) (lf 8707538817509052563464) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1630403) (lf 738672804676943892) (lf 1630403) (lf 1630403)) (node (lf 16846315731) (lf 9224254832549881741348) (lf 16846315731) (lf 16846315731)) (lf 756694357259911184)) (node (node (lf 100067236438178) (lf 7748542312855034740744) (lf 100067236438178) (lf 100067236438178)) (node (lf 13758980293) (lf 1062957271447273492) (lf 13758980293) (lf 13758980293)) (node (lf 9372081034555501134042) (lf 13153894450) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 918828892922937388))) (node (node (node (lf 42334217805837) (lf 6862963493724590800912) (lf 42334217805837) (lf 42334217805837)) (node (lf 29140480991253) (lf 1107962482066341900) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973385289) (lf 9076680872263355498518) (lf 5973385289) (lf 5973385289)) (node (lf 3473693) (lf 9076897070334237114436) (lf 3473693) (lf 3473693))) (node (node (lf 1243039680132513813) (lf 16778272890) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4094124077) (lf 7305658328797149446158) (lf 4094124077) (lf 4094124077)) (node (lf 16644964520) (lf 9224254827052323602458) (lf 16644964520) (lf 16644964520)) (lf 3391829)) (node (node (lf 33537051025421) (lf 738665109035188232) (lf 33537051025421) (lf 33537051025421)) (node (lf 1630279) (lf 891797393312530452) (lf 1630279) (lf 1630279)) (node (lf 1135043461982863572) (lf 9076861023945032040484) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 837759151089598488)) (node (node (lf 11342766217) (lf 639588116256112652) (lf 11342766217) (lf 11342766217)) (node (lf 13893198023) (lf 1098993765584617492) (lf 13893198023) (lf 13893198023)) (node (lf 16980549869) (lf 115462009143366) (lf 16980549869) (lf 16980549869)) (lf 837768497676632116))))) (node (node (node (node (node (lf 1204357) (lf 963869287243235380) (lf 1204357) (lf 1204357)) (node (lf 11342749833) (lf 9002650696090946486284) (lf 11342749833) (lf 11342749833)) (node (lf 5436465229) (lf 1126029657402867732) (lf 5436465229) (lf 5436465229)) (node (lf 2089087) (lf 115462277578826) (lf 2089087) (lf 2089087))) (node (node (lf 9887797121271134814221) (lf 6862900447727854010392) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 134702591025317) (lf 9076680866765797359628) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901657) (lf 9002902903167637831702) (lf 8120901657) (lf 8120901657)) (node (lf 3195173) (lf 9076707920249398837318) (lf 3195173) (lf 3195173))) (node (node (lf 47830433718279) (lf 6124949611188743929864) (lf 47830433718279) (lf 47830433718279)) (node (lf 8389107757) (lf 9076545759876487626766) (lf 8389107757) (lf 8389107757)) (node (lf 16846266603) (lf 9076689881661633511450) (lf 16846266603) (lf 16846266603)) (lf 3211615)) (node (node (lf 10537361549) (lf 8707601867903835865096) (lf 10537361549) (lf 10537361549)) (node (lf 5839118407) (lf 1107970178647539732) (lf 5839118407) (lf 5839118407)) (node (lf 2023543) (lf 11140481062) (lf 2023543) (lf 2023543)) (lf 963877532842246168))) (node (node (node (lf 1006706695) (lf 918836589504331834) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 7453160222693544607756) (lf 130303739076749) (lf 130303739076749)) (node (lf 133605361377491) (lf 6125057705276382412822) (lf 133605361377491) (lf 133605361377491)) (node (lf 3293443) (lf 909834881834975282) (lf 3293443) (lf 3293443))) (node (node (lf 43432789811215) (lf 9371783753541599313964) (lf 43432789811215) (lf 43432789811215)) (node (lf 93696104730989123407757334) (lf 738668406630416398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16846119067) (lf 6125057707475405668378) (lf 16846119067) (lf 16846119067)) (node (lf 3309875) (lf 9003074068540780544074) (lf 3309875) (lf 3309875))) (node (node (lf 118209782145171) (lf 7748272096877392019464) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228341791) (lf 1098956382189010958) (lf 4228341791) (lf 4228341791)) (node (lf 1135039063399415980) (lf 7748380198661611896868) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3277173)) (node (node (lf 270367) (lf 108860778528776) (lf 270367) (lf 270367)) (node (lf 12101460473106039095304) (lf 891803990382395412) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 135805995245751) (lf 1125991174495420454) (lf 135805995245751) (lf 135805995245751)) (lf 1116982328255512604))) (node (node (node (lf 40134926016521) (lf 1144026466477916236) (lf 40134926016521) (lf 40134926016521)) (node (lf 11745419407) (lf 7748371178268217606156) (lf 11745419407) (lf 11745419407)) (node (lf 16443416787) (lf 7748380190965030502422) (lf 16443416787) (lf 16443416787)) (node (lf 3211535) (lf 1126010965704917042) (lf 3211535) (lf 3211535))) (node (node (lf 927828394321764490) (lf 9395511308) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825639449) (lf 7305586271203111387150) (lf 3825639449) (lf 3825639449)) (node (lf 1135026967093543068) (lf 7748380193164053757978) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 3547567)) (node (node (lf 101165338640520) (lf 1107960283042840584) (lf 101165338640520) (lf 101165338640520)) (node (lf 17114325151) (lf 9002920913168100835342) (lf 17114325151) (lf 17114325151)) (node (lf 139653681889454) (lf 909817289648783396) (lf 139653681889454) (lf 139653681889454)) (lf 3375485)) (node (node (lf 810742502000967812) (lf 7453367386077380771848) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8634058123378647646346) (lf 107756703334420) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69827377979483) (lf 9002920926362240368678) (lf 69827377979483) (lf 69827377979483)) (lf 837761900606865448))) (node (node (node (lf 900812294652559497) (lf 1080983770423492698) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686377) (lf 115458116829196) (lf 16174686377) (lf 16174686377)) (node (lf 118211661586583) (lf 909809593067388950) (lf 118211661586583) (lf 118211661586583)) (node (lf 3424537) (lf 7748542345840383574084) (lf 3424537) (lf 3424537))) (node (node (lf 10403111059) (lf 409633) (lf 10403111059) (lf 10403111059)) (node (lf 67624059232307) (lf 7231862345302922264590) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990851) (lf 909811792090644506) (lf 1990851) (lf 1990851)) (lf 3293515)) (node (node (lf 102815008776331) (lf 84671522357256) (lf 102815008776331) (lf 102815008776331)) (node (lf 1459212463857270853) (lf 909809593067159572) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1675407239156768852) (lf 9224263839749136498724) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 954852740864573456)) (node (node (lf 26940786647049) (lf 8707809033486695284744) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886871693) (lf 945864778902454292) (lf 130305886871693) (lf 130305886871693)) (node (lf 2072701) (lf 16375513138) (lf 2072701) (lf 2072701)) (lf 981879287706239020)))) (node (node (node (node (lf 1335435) (lf 1080962877555081268) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 9395404812) (lf 1417261) (lf 1417261)) (node (lf 5436448841) (lf 6051225692985136201750) (lf 5436448841) (lf 5436448841)) (node (lf 140204578889919) (lf 137452510462026) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 95117487743109) (lf 6641539521041959993372) (lf 95117487743109) (lf 95117487743109)) (node (lf 134153036562613) (lf 8707754992490189996044) (lf 134153036562613) (lf 134153036562613)) (node (lf 52232909905947) (lf 8707773012386257649686) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326245) (lf 9076743949046417866822) (lf 3326245) (lf 3326245))) (node (node (lf 47832447049751) (lf 7748263089678137262088) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107357) (lf 108861181181966) (lf 12685107357) (lf 12685107357)) (node (lf 16846250187) (lf 9002920919765170602010) (lf 16846250187) (lf 16846250187)) (lf 3440993)) (node (node (lf 17044242358287) (lf 91268592222216) (lf 17044242358287) (lf 17044242358287)) (node (lf 12027664488512367419398) (lf 90163309215764) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 66528440148023) (lf 115459861659686) (lf 66528440148023) (lf 66528440148023)) (lf 734173611149213724))) (node (node (node (lf 1543626759) (lf 981886984287633466) (lf 1543626759) (lf 1543626759)) (node (lf 1062946280693858444) (lf 84671790792716) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8929188018558074372242) (lf 7305649325995941199894) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3449251) (lf 1107993268392067122) (lf 3449251) (lf 3449251))) (node (node (lf 9961593097067841052678) (lf 9372026947921477763116) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 105015642742935) (lf 882783596853755918) (lf 105015642742935) (lf 105015642742935)) (node (lf 138003407790235) (lf 7305649328194964455450) (lf 138003407790235) (lf 138003407790235)) (node (lf 3473719) (lf 9224471026222716846154) (lf 3473719) (lf 3473719))) (node (node (lf 963870386017198226) (lf 675614712372822024) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228243487) (lf 7748515294555805351950) (lf 4228243487) (lf 4228243487)) (node (lf 16175161551) (lf 9224119724561060380708) (lf 16175161551) (lf 16175161551)) (lf 3408249)) (node (node (lf 1351843) (lf 134149546344456) (lf 1351843) (lf 1351843)) (node (lf 13490495625) (lf 1098969576328445972) (lf 13490495625) (lf 13490495625)) (node (lf 1117028513516011702) (lf 8707745999584586399782) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 810737553727979550))) (node (node (node (lf 9740205152083120300038) (lf 1135020366734786638) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3288719377) (lf 91268860657676) (lf 3288719377) (lf 3288719377)) (node (lf 1761367) (lf 9224119716864478986262) (lf 1761367) (lf 1761367)) (node (lf 3490065) (lf 1126015363751493682) (lf 3490065) (lf 3490065))) (node (node (lf 1187857) (lf 270356) (lf 1187857) (lf 1187857)) (node (lf 12416639157) (lf 9076473702282449567758) (lf 12416639157) (lf 12416639157)) (node (lf 6376087583) (lf 9224119719063502241818) (lf 6376087583) (lf 6376087583)) (lf 3260741)) (node (node (lf 12349284488) (lf 6124994647185017716744) (lf 12349284488) (lf 12349284488)) (node (lf 1564857) (lf 9002956941965119864846) (lf 1564857) (lf 1564857)) (node (lf 1974509) (lf 1125990074983792676) (lf 1974509) (lf 1974509)) (lf 3506557)) (node (node (lf 3691323431) (lf 9224254817156718952456) (lf 3691323431) (lf 3691323431)) (node (lf 59928551710789) (lf 129749620244500) (lf 59928551710789) (lf 59928551710789)) (node (lf 1702429936701104218) (lf 9002956955159259398182) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 981877088682983464))) (node (node (node (lf 10403045515) (lf 1144034163059310682) (lf 10403045515) (lf 10403045515)) (node (lf 168228903354419) (lf 137448349712396) (lf 168228903354419) (lf 168228903354419)) (node (lf 118211594469526) (lf 1107967979624480790) (lf 118211594469526) (lf 118211594469526)) (node (lf 3244315) (lf 9224281871739832057924) (lf 3244315) (lf 3244315))) (node (node (lf 29139004497941) (lf 13288611910) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751533025091610) (lf 8707601871202370748430) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 974887) (lf 1107970178647736346) (lf 974887) (lf 974887)) (lf 3359055)) (node (node (lf 8043618172539944263826) (lf 7748326140072920563720) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 178126521466949) (lf 1107967979624251412) (lf 178126521466949) (lf 178126521466949)) (node (lf 139104933028083) (lf 9076707901557701165092) (lf 139104933028083) (lf 139104933028083)) (lf 981891930814890000)) (node (node (lf 97318121824421) (lf 9003074032256896827400) (lf 97318121824421) (lf 97318121824421)) (node (lf 15906480269) (lf 1126008766681628692) (lf 15906480269) (lf 15906480269)) (node (lf 14020102025499227553852) (lf 111063828348996) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 1135001675037114412)))) (node (node (node (node (lf 873787397950750852) (lf 900819991971561526) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 59927477723173) (lf 909804095509004300) (lf 59927477723173) (lf 59927477723173)) (node (lf 50033618231379) (lf 7231817313704694988822) (lf 50033618231379) (lf 50033618231379)) (node (lf 1056895) (lf 137453047332946) (lf 1056895) (lf 1056895))) (node (node (lf 112711552835717) (lf 6862963501421172195358) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772796967) (lf 9002920912068589207564) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694811) (lf 8707809041183276679190) (lf 67626072694811) (lf 67626072694811)) (node (lf 3359023) (lf 9224434995226674561094) (lf 3359023) (lf 3359023))) (node (node (lf 10256777044238889312262) (lf 5682236760618164142088) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16980091061) (lf 134149948997646) (lf 16980091061) (lf 16980091061)) (node (lf 68726792233005) (lf 9003074042152501477402) (lf 68726792233005) (lf 68726792233005)) (lf 3244397)) (node (node (lf 87421577519247) (lf 7453232278088559411208) (lf 87421577519247) (lf 87421577519247)) (node (lf 117661167575234) (lf 945846087204503572) (lf 117661167575234) (lf 117661167575234)) (node (lf 7986667575) (lf 137450094542886) (lf 7986667575) (lf 7986667575)) (lf 810737553593761820))) (node (node (node (lf 4764917767) (lf 954873083104755784) (lf 4764917767) (lf 4764917767)) (node (lf 1360121175547961358) (lf 9076491715581447454732) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 48933972369429) (lf 9002749780780306956310) (lf 48933972369429) (lf 48933972369429)) (node (lf 3178761) (lf 1062958370958917682) (lf 3178761) (lf 3178761))) (node (node (lf 96216999387275) (lf 9150539922645040398388) (lf 96216999387275) (lf 96216999387275)) (node (lf 1107989974287311014) (lf 1062927584632930318) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 2072795) (lf 9002749782979330211866) (lf 2072795) (lf 2072795)) (node (lf 3506491) (lf 9224480037820018114642) (lf 3506491) (lf 3506491))) (node (node (lf 13745439023113) (lf 9126969352) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325103) (lf 9224254820455253835790) (lf 12819325103) (lf 12819325103)) (node (lf 16174932143) (lf 111061680865316) (lf 16174932143) (lf 16174932143)) (lf 3506553)) (node (node (lf 160531650773029) (lf 891787497708077064) (lf 160531650773029) (lf 160531650773029)) (node (lf 1486237360290627659) (lf 13153894420) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 113643749955258445950812216) (lf 7453376409769309945894) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 878304192522305566))) (node (node (node (lf 110511187370117) (lf 1080980471888609364) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879702701) (lf 7453232280287582666764) (lf 11879702701) (lf 11879702701)) (node (lf 65426781003847) (lf 111060741341206) (lf 65426781003847) (lf 65426781003847)) (node (lf 3326229) (lf 1108019656671526962) (lf 3326229) (lf 3326229))) (node (node (lf 82209907429036952849072140) (lf 10335035418) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622761) (lf 7453178238191565750286) (lf 12416622761) (lf 12416622761)) (node (lf 6375989279) (lf 111061009776666) (lf 6375989279) (lf 6375989279)) (lf 3211591)) (node (node (lf 50031738724379) (lf 7305586267904576503816) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515697) (lf 9076897040647423164430) (lf 1515697) (lf 1515697)) (node (lf 16443662547) (lf 8707745998485074772004) (lf 16443662547) (lf 16443662547)) (lf 3441023)) (node (node (lf 819750800968704162) (lf 9002902895471056437256) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 59928551661581) (lf 891820483057057812) (lf 59928551661581) (lf 59928551661581)) (node (lf 140204713140467) (lf 9224434977634488516646) (lf 140204713140467) (lf 140204713140467)) (lf 810742501865848876))) (node (node (node (lf 1155085) (lf 5829855753602429288464) (lf 1155085) (lf 1155085)) (node (lf 31339638579221) (lf 945832893065084940) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973401685) (lf 7748515298953851863062) (lf 5973401685) (lf 5973401685)) (node (lf 3375389) (lf 9224317900536851087428) (lf 3375389) (lf 3375389))) (node (node (lf 1243022086335823893) (lf 16375513121) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 137451705696443) (lf 91268994875406) (lf 137451705696443) (lf 137451705696443)) (node (lf 16174882985) (lf 7748515301152875118618) (lf 16174882985) (lf 16174882985)) (lf 3277139)) (node (node (lf 1286173) (lf 9224065665972369047560) (lf 1286173) (lf 1286173)) (node (lf 918844288368394372) (lf 10334978068) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 139104933028021) (lf 9076743930354720194596) (lf 139104933028021) (lf 139104933028021)) (lf 878294296514854936)) (node (node (lf 11879653543) (lf 9224479997138087886856) (lf 11879653543) (lf 11879653543)) (node (lf 43435743043599) (lf 1107996566926999572) (lf 43435743043599) (lf 43435743043599)) (node (lf 139105067245757) (lf 135253084520516) (lf 139105067245757) (lf 139105067245757)) (lf 981891932828155950)))) (node (node (node (node (lf 11074117765) (lf 963877534855512118) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 1107962482066096140) (lf 130304007577765) (lf 130304007577765)) (node (lf 185823505596499) (lf 8707556839604143472662) (lf 185823505596499) (lf 185823505596499)) (node (lf 3162371) (lf 135256305746036) (lf 3162371) (lf 3162371))) (node (node (lf 7527046286980976582794) (lf 7527046293573482151976) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 65424633258023) (lf 9076743917160580661260) (lf 65424633258023) (lf 65424633258023)) (node (lf 16846119123) (lf 9224434968838395494422) (lf 16846119123) (lf 16846119123)) (node (lf 3162419) (lf 8707809069770579001418) (lf 3162419) (lf 3162419))) (node (node (lf 100615985504407) (lf 639585917232857096) (lf 100615985504407) (lf 100615985504407)) (node (lf 9298010295745849426076) (lf 891790796242960398) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1639378441399271468) (lf 747687701452734500) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3457393)) (node (node (lf 87421510402190) (lf 9076545756577952743432) (lf 87421510402190) (lf 87421510402190)) (node (lf 40136939708425) (lf 1125990074983677972) (lf 40136939708425) (lf 40136939708425)) (node (lf 140204444672183) (lf 945847186716246054) (lf 140204444672183) (lf 140204444672183)) (lf 927831143905607708))) (node (node (node (lf 22541666164743) (lf 981896879892283468) (lf 22541666164743) (lf 22541666164743)) (node (lf 11879702695) (lf 738667308058443788) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 747680004871340054) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178765) (lf 945866977925742642) (lf 3178765) (lf 3178765))) (node (node (lf 113811198713999) (lf 8043735281518988918842) (lf 113811198713999) (lf 113811198713999)) (node (lf 1515577) (lf 6124994650483552600078) (lf 1515577) (lf 1515577)) (node (lf 1745053) (lf 747682203894595610) (lf 1745053) (lf 1745053)) (lf 3440961)) (node (node (lf 84628054252200188107210772) (lf 909801896485748744) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819292319) (lf 9002902898769591320590) (lf 12819292319) (lf 12819292319)) (node (lf 139654084772046) (lf 135250937036836) (lf 139654084772046) (lf 139654084772046)) (lf 3244411)) (node (node (lf 99517145063557) (lf 1098953083654127624) (lf 99517145063557) (lf 99517145063557)) (node (lf 120410416455883) (lf 15838576660) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712130745) (lf 9076689888258703278118) (lf 16712130745) (lf 16712130745)) (lf 981891931754414110))) (node (node (node (lf 756688309946753156) (lf 981902377450422358) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879686313) (lf 9395650572) (lf 11879686313) (lf 11879686313)) (node (lf 103366625961301253300994070) (lf 135249997512726) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3277079) (lf 8707755023276515573828) (lf 3277079) (lf 3277079))) (node (node (lf 792713258540826760) (lf 11140382753) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16711622825) (lf 9076491716680959082510) (lf 16711622825) (lf 16711622825)) (node (lf 12987084340326780502048) (lf 135250265948186) (lf 12987084340326780502048) (lf 12987084340326780502048)) (lf 3162443)) (node (node (lf 1270064576834273307) (lf 9002686722688942260232) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1663171) (lf 747680004065902612) (lf 1663171) (lf 1663171)) (node (lf 1126035163149394130) (lf 7748524313849688014884) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 774708755769425936)) (node (node (lf 1384489) (lf 8707773004689676255240) (lf 1384489) (lf 1384489)) (node (lf 130305886871749) (lf 1098986069003108372) (lf 130305886871749) (lf 130305886871749)) (node (lf 9372081034555501134010) (lf 13288128562) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 927836092177694764))) (node (node (node (lf 1206988891270283277) (lf 7527046280379342618640) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 64324987412517) (lf 7305793435686459179020) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901717) (lf 9224254824853300346902) (lf 8120901717) (lf 8120901717)) (node (lf 3490077) (lf 9224480030123436720196) (lf 3490077) (lf 3490077))) (node (node (lf 1237015) (lf 891820487016497220) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 7453232281387094294542) (lf 4094124061) (lf 4094124061)) (node (lf 16107765928) (lf 7453376403172240179226) (lf 16107765928) (lf 16107765928)) (lf 3359063)) (node (node (lf 10478020867438799962132) (lf 7231862342004387381256) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 47834058006599) (lf 909811792090447892) (lf 47834058006599) (lf 47834058006599)) (node (lf 1135043461982863540) (lf 9224434976534976888868) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 878304192119652376)) (node (node (lf 97318121808009) (lf 7231763265011608305676) (lf 97318121808009) (lf 97318121808009)) (node (lf 113813078204559) (lf 1108000964973576212) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664527037) (lf 129755660517446) (lf 139104664527037) (lf 139104664527037)) (lf 900818892459933748))))) (node (node (node (node (node (lf 1335429) (lf 963877534721294388) (lf 1335429) (lf 1335429)) (node (lf 11879653513) (lf 693631310173995020) (lf 11879653513) (lf 11879653513)) (node (lf 5436465225) (lf 1108019656671526932) (lf 5436465225) (lf 5436465225)) (node (lf 14093889002893577273406) (lf 129755928952906) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 95117487743115) (lf 7527046284777389129752) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702859460773) (lf 9224254819355742208012) (lf 134702859460773) (lf 134702859460773)) (node (lf 1794139) (lf 9076689879462610255894) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 9224281872839343685702) (lf 3227941) (lf 3227941))) (node (node (lf 47832447000599) (lf 76974940848136) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107741) (lf 9224119712466432475150) (lf 8389107741) (lf 8389107741)) (node (lf 15906726091) (lf 9224263834251578359834) (lf 15906726091) (lf 15906726091)) (lf 3318163)) (node (node (lf 12684861595) (lf 9002749773083725561864) (lf 12684861595) (lf 12684861595)) (node (lf 47834057990151) (lf 1125984577425457172) (lf 47834057990151) (lf 47834057990151)) (node (lf 69827109511223) (lf 107763280150566) (lf 69827109511223) (lf 69827109511223)) (lf 981874339165716504))) (node (node (node (lf 1543577607) (lf 954865386523361338) (lf 1543577607) (lf 1543577607)) (node (lf 130304812884109) (lf 9002686724887965515788) (lf 130304812884109) (lf 130304812884109)) (node (lf 133605092909203) (lf 90170020102166) (lf 133605092909203) (lf 133605092909203)) (node (lf 3318163) (lf 945863679390810162) (lf 3318163) (lf 3318163))) (node (node (lf 43432789794823) (lf 8043699245025388494892) (lf 43432789794823) (lf 43432789794823)) (node (lf 101717107859607) (lf 747675606019375118) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855819) (lf 90170288537626) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326259) (lf 9076861044835752968266) (lf 3326259) (lf 3326259))) (node (node (lf 118209782210711) (lf 9002650693891923230728) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341883) (lf 1107963581577969678) (lf 8523341883) (lf 8523341883)) (node (lf 1080994218401956012) (lf 8707610890496253411364) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3309941)) (node (node (lf 270365) (lf 111059801817096) (lf 270365) (lf 270365)) (node (lf 13490512069) (lf 909818389160312852) (lf 13490512069) (lf 13490512069)) (node (lf 140204310192311) (lf 7305793449980110340134) (lf 140204310192311) (lf 140204310192311)) (lf 1134996726765027356))) (node (node (node (lf 40134926082057) (lf 954876383787122766) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819226767) (lf 8707601870102859120652) (lf 12819226767) (lf 12819226767)) (node (lf 134704470319301) (lf 8707610882799672016918) (lf 134704470319301) (lf 134704470319301)) (node (lf 3244303) (lf 1062964968028782642) (lf 3244303) (lf 3244303))) (node (node (lf 927837190414786698) (lf 9529729038) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639541) (lf 7453160223793056235534) (lf 8120639541) (lf 8120639541)) (node (lf 6376087639) (lf 8707610884998695272474) (lf 6376087639) (lf 6376087639)) (lf 3178821)) (node (node (lf 10268885128) (lf 1125974681820758024) (lf 10268885128) (lf 10268885128)) (node (lf 499769) (lf 9076707889463073259534) (lf 499769) (lf 499769)) (node (lf 1974385) (lf 945846087204618276) (lf 1974385) (lf 1974385)) (lf 3391869)) (node (node (lf 1368103) (lf 7748515291257270468616) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 108856349179924) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69827377979451) (lf 9076707902657212792870) (lf 69827377979451) (lf 69827377979451)) (lf 918826693899681832))) (node (node (node (lf 9597722763) (lf 1117012565295038554) (lf 9597722763) (lf 9597722763)) (node (lf 16174686353) (lf 129751768203276) (lf 16174686353) (lf 16174686353)) (node (lf 135804116164759) (lf 945838390623223830) (lf 135804116164759) (lf 135804116164759)) (node (lf 3473689) (lf 8707773037675025088580) (lf 3473689) (lf 3473689))) (node (node (lf 14161207443) (lf 13153894433) (lf 14161207443) (lf 14161207443)) (node (lf 34638576115739) (lf 7305649321597894688782) (lf 34638576115739) (lf 34638576115739)) (node (lf 1990819) (lf 945840589646479386) (lf 1990819) (lf 1990819)) (lf 3342667)) (node (node (lf 120409073901723) (lf 693629112761401352) (lf 120409073901723) (lf 120409073901723)) (node (lf 1459212463857270853) (lf 945838390622994452) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1675407239156768820) (lf 7748542328248197529636) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 954870333050617872)) (node (node (lf 31338833158153) (lf 9002956938666584981512) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906480325) (lf 1062958370958917652) (lf 15906480325) (lf 15906480325)) (node (lf 68727732084845) (lf 16509747250) (lf 68727732084845) (lf 68727732084845)) (lf 981891932693938220)))) (node (node (node (node (lf 1597579) (lf 1116991674574110772) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 76969169551372) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416017) (lf 6125012669280108625942) (lf 5436416017) (lf 5436416017)) (node (lf 17114816703) (lf 129756465823826) (lf 17114816703) (lf 17114816703))) (node (node (lf 112709673787525) (lf 6862999529118679597084) (lf 112709673787525) (lf 112709673787525)) (node (lf 134152768102564) (lf 9076689873965052117004) (lf 134152768102564) (lf 134152768102564)) (node (lf 52232909840411) (lf 9002920917566147346454) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424553) (lf 9224317901636362715206) (lf 3424553) (lf 3424553))) (node (node (lf 47832446984199) (lf 9224002615577585745928) (lf 47832446984199) (lf 47832446984199)) (node (lf 16980091067) (lf 111060204470286) (lf 16980091067) (lf 16980091067)) (node (lf 1941613) (lf 9076707896060143026202) (lf 1941613) (lf 1941613)) (lf 3473761)) (node (node (lf 86441664369572614550798358) (lf 747672308289945608) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 118211393167559) (lf 882795691481792532) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523800663) (lf 129753513033766) (lf 8523800663) (lf 8523800663)) (lf 756694358065217564))) (node (node (node (lf 2617368583) (lf 981891933633462330) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877965025420) (lf 7453178237092054122508) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8929206032956583854226) (lf 7453223278585886048278) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 3482023) (lf 1126007667169984562) (lf 3482023) (lf 3482023))) (node (node (lf 9961593105863934074886) (lf 8043618184630142189620) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 135802505322663) (lf 891790796242714638) (lf 135802505322663) (lf 135802505322663)) (node (lf 1126020317460381850) (lf 7453223280784909303834) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3506487) (lf 9224480033421971603530) (lf 3506487) (lf 3506487))) (node (node (lf 963870386419859607) (lf 693629111150739464) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8523341871) (lf 8707745986390446866446) (lf 8523341871) (lf 8523341871)) (node (lf 16175161519) (lf 11006263332) (lf 16175161519) (lf 16175161519)) (lf 3424633)) (node (node (lf 1368227) (lf 135249057988616) (lf 1368227) (lf 1368227)) (node (lf 110514207752328) (lf 1107976775717404692) (lf 110514207752328) (lf 110514207752328)) (node (lf 1144050661371592886) (lf 9002893904764476096550) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 878300893987373086))) (node (node (node (lf 9740205152083657170950) (lf 963886881576763476) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 3288703017) (lf 747674507313201164) (lf 3288703017) (lf 3288703017)) (node (lf 48934106587207) (lf 10066739222) (lf 48934106587207) (lf 48934106587207)) (node (lf 3178773) (lf 1099008059235991602) (lf 3178773) (lf 3178773))) (node (node (lf 9346855575561) (lf 111055640731668) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639145) (lf 6125012664882062114830) (lf 12416639145) (lf 12416639145)) (node (lf 8523604055) (lf 10335174682) (lf 8523604055) (lf 8523604055)) (lf 3293509)) (node (node (lf 1269787) (lf 82472499068936) (lf 1269787) (lf 1269787)) (node (lf 1564849) (lf 9076743918260092289038) (lf 1564849) (lf 1564849)) (node (lf 1974449) (lf 7305793448880598712356) (lf 1974449) (lf 1974449)) (lf 3539325)) (node (node (lf 2751782919) (lf 7453376393276635529224) (lf 2751782919) (lf 2751782919)) (node (lf 42336231399437) (lf 134148203626516) (lf 42336231399437) (lf 42336231399437)) (node (lf 13946306041455445753914) (lf 9076743931454231822374) (lf 13946306041455445753914) (lf 13946306041455445753914)) (lf 981891932425502760))) (node (node (node (lf 13624270987) (lf 1135043456478969976) (lf 13624270987) (lf 13624270987)) (node (lf 168229171789875) (lf 882782497342373900) (lf 168229171789875) (lf 168229171789875)) (node (lf 135254360342678) (lf 1125982378402398230) (lf 135254360342678) (lf 135254360342678)) (node (lf 3277083) (lf 8707809066472044118084) (lf 3277083) (lf 3277083))) (node (node (lf 46731190542357) (lf 13556596769) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001394393243) (lf 9002749776382260445198) (lf 138001394393243) (lf 138001394393243)) (node (lf 581671) (lf 1125984577425653786) (lf 581671) (lf 581671)) (lf 3162451)) (node (node (lf 8043618172539944263818) (lf 8707556831907562078216) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 117111747322053) (lf 1125982378402168852) (lf 117111747322053) (lf 117111747322053)) (node (lf 136905641320629) (lf 9224281854147646013476) (lf 136905641320629) (lf 136905641320629)) (lf 734172511369134104)) (node (node (lf 101716168335525) (lf 9224434961141814099976) (lf 101716168335525) (lf 101716168335525)) (node (lf 1062962225558880396) (lf 945866977925742612) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 14020102025498824900668) (lf 115461874925636) (lf 14020102025498824900668) (lf 14020102025498824900668)) (lf 918829992434565166)))) (node (node (node (node (lf 9463472261) (lf 918834390481076278) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 945832893064839180) (lf 59926403915789) (lf 59926403915789)) (node (lf 1522266157846528083) (lf 7305604289999667413014) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1056893) (lf 134156257230956) (lf 1056893) (lf 1056893))) (node (node (lf 6346382602072256233604) (lf 6862999530218191224862) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638307680295) (lf 9076707888363561631756) (lf 34638307680295) (lf 34638307680295)) (node (lf 67626072629275) (lf 9002956946363166375958) (lf 67626072629275) (lf 67626072629275)) (node (lf 3457327) (lf 9076897071433748742214) (lf 3457327) (lf 3457327))) (node (node (lf 10256777044239291965446) (lf 6051171642093026263048) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12684992669) (lf 135249460641806) (lf 12684992669) (lf 12684992669)) (node (lf 1639378441600868428) (lf 9224434971037418749978) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3309933)) (node (node (lf 105014032031887) (lf 7748380183268449107976) (lf 105014032031887) (lf 105014032031887)) (node (lf 117661570228418) (lf 1062939679260966932) (lf 117661570228418) (lf 117661570228418)) (node (lf 136905775538391) (lf 882796790993535014) (lf 136905775538391) (lf 136905775538391)) (lf 819744752848519196))) (node (node (node (lf 4765048839) (lf 981894680869027912) (lf 4765048839) (lf 4765048839)) (node (lf 11142112670088899641358) (lf 9224065668171392303116) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 64327135158341) (lf 9076536757075279380502) (lf 64327135158341) (lf 64327135158341)) (node (lf 3211529) (lf 1098987168514752562) (lf 3211529) (lf 3211529))) (node (node (lf 113809185431691) (lf 9298113875234985246772) (lf 113809185431691) (lf 113809185431691)) (node (lf 1107989974287310998) (lf 1098956382188765198) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1794205) (lf 9076536759274302636058) (lf 1794205) (lf 1794205)) (node (lf 3350935) (lf 9224471044914414518380) (lf 3350935) (lf 3350935))) (node (node (lf 31337759301653) (lf 74770146295816) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819325087) (lf 7453376396575170412558) (lf 12819325087) (lf 12819325087)) (node (lf 17114685647) (lf 115459727441956) (lf 17114685647) (lf 17114685647)) (lf 3539321)) (node (node (lf 160532187643941) (lf 909801896485994504) (lf 160532187643941) (lf 160532187643941)) (node (lf 181424653697099) (lf 13288128532) (lf 181424653697099) (lf 181424653697099)) (node (lf 13872528070710259286072) (lf 7748524314949199642662) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 918823944785068062))) (node (node (node (lf 92919001391241) (lf 1117009268907638868) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702697) (lf 7748380185467472363532) (lf 11879702697) (lf 11879702697)) (node (lf 47834326425623) (lf 115458787917846) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162391) (lf 1126035154961088562) (lf 3162391) (lf 3162391))) (node (node (lf 82209907429036952849072136) (lf 10335821850) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622745) (lf 7748326143371455447054) (lf 12416622745) (lf 12416622745)) (node (lf 8523603999) (lf 115459056353306) (lf 8523603999) (lf 8523603999)) (lf 3342663)) (node (node (lf 50031738740763) (lf 7453160220494521352200) (lf 50031738740763) (lf 50031738740763)) (node (lf 104466222612656) (lf 9224480000436622770190) (lf 104466222612656) (lf 104466222612656)) (node (lf 16846348531) (lf 9002893903664964468772) (lf 16846348531) (lf 16846348531)) (lf 3539327)) (node (node (lf 95668787273890) (lf 9076689871766028861448) (lf 95668787273890) (lf 95668787273890)) (node (lf 12249124497688531386380) (lf 909834881834975252) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 140204713140411) (lf 9224471006431507546150) (lf 140204713140411) (lf 140204713140411)) (lf 837764099630121004))) (node (node (node (lf 24740957921293) (lf 6346436645261274316816) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538661834789) (lf 1062926485121548300) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973401673) (lf 8707745990788493377558) (lf 5973401673) (lf 5973401673)) (node (lf 3391773) (lf 9003074065242245660740) (lf 3391773) (lf 3391773))) (node (node (lf 1243039678521868309) (lf 16509747233) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 137451571470490) (lf 747675606824828942) (lf 137451571470490) (lf 137451571470490)) (node (lf 16711753897) (lf 8707745992987516633114) (lf 16711753897) (lf 16711753897)) (lf 3293523)) (node (node (lf 15944730714125) (lf 6125057697579801018376) (lf 15944730714125) (lf 15944730714125)) (node (lf 954873085387358340) (lf 84665750994964) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136905641074869) (lf 9224317882944665042980) (lf 136905641074869) (lf 136905641074869)) (lf 774708756306296856)) (node (node (lf 101716168335497) (lf 639588114242846732) (lf 101716168335497) (lf 101716168335497)) (node (lf 52232104534031) (lf 1126010965704917012) (lf 52232104534031) (lf 52232104534031)) (node (lf 16980599021) (lf 137452107808836) (lf 16980599021) (lf 16980599021)) (lf 1080971124630487086)))) (node (node (node (node (lf 13221601413) (lf 981884785264377910) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 1125976880844013580) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410953392339) (lf 9002704744784033169430) (lf 120410953392339) (lf 120410953392339)) (node (lf 3195139) (lf 137455329034356) (lf 3195139) (lf 3195139))) (node (node (lf 7527046286980775231620) (lf 7822230227550390878248) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424633258007) (lf 9224434963340837355532) (lf 65424633258007) (lf 65424633258007)) (node (lf 14698569883) (lf 9076897045045469675542) (lf 14698569883) (lf 14698569883)) (node (lf 3195187) (lf 9002956974950468698186) (lf 3195187) (lf 3195187))) (node (node (lf 118208171548823) (lf 7231763262812585050120) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564735) (lf 909805195020877838) (lf 1564735) (lf 1564735)) (node (lf 13429788193594314162220) (lf 7231871364596804927524) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3482023)) (node (node (lf 104464276209814) (lf 9224119709167897591816) (lf 104464276209814) (lf 104464276209814)) (node (lf 44535120437257) (lf 11140382740) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905775308983) (lf 1062940778772709414) (lf 136905775308983) (lf 136905775308983)) (lf 954852741669879836))) (node (node (node (lf 40133852209159) (lf 1080976071694614604) (lf 40133852209159) (lf 40133852209159)) (node (lf 11879702671) (lf 7231862344203410636812) (lf 11879702671) (lf 11879702671)) (node (lf 64327135043605) (lf 7231871356900223533078) (lf 64327135043605) (lf 64327135043605)) (node (lf 3244301) (lf 1062960569982206002) (lf 3244301) (lf 3244301))) (node (node (lf 113810124955787) (lf 9298140900131284402234) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825655849) (lf 82472901722126) (lf 3825655849) (lf 3825655849)) (node (lf 2072781) (lf 7231871359099246788634) (lf 2072781) (lf 2072781)) (lf 3473729)) (node (node (lf 84628054252200188107210760) (lf 945830694041583624) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325175) (lf 9076689875064563744782) (lf 17114325175) (lf 17114325175)) (node (lf 139654084772014) (lf 137449960325156) (lf 139654084772014) (lf 139654084772014)) (lf 3277179)) (node (node (lf 810742502202319010) (lf 1107960283043086344) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8634058124478226456770) (lf 16375513108) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16712114361) (lf 9224263840848648126502) (lf 16712114361) (lf 16712114361)) (lf 1134996726899245086))) (node (node (node (lf 900803498022609028) (lf 1080981571400237142) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879686289) (lf 107761535320076) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151126) (lf 137449020801046) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326231) (lf 9002902928456405270596) (lf 3326231) (lf 3326231))) (node (node (lf 96766755192972) (lf 11141128230) (lf 96766755192972) (lf 96766755192972)) (node (lf 16711622809) (lf 6125057700878335901710) (lf 16711622809) (lf 16711622809)) (node (lf 1990891) (lf 137449289236506) (lf 1990891) (lf 1990891)) (lf 3195211)) (node (node (lf 1270064576834289691) (lf 9076473698983914684424) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1728707) (lf 10066509844) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 8707755005684329529380) (lf 2007157) (lf 2007157)) (lf 878297594512916496)) (node (node (lf 26940786663461) (lf 9002920909869565952008) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713566560397) (lf 1107993268392067092) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372081034554964132026) (lf 13556596786) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 954857689941966892))) (node (node (node (lf 1207006483456327693) (lf 7379508356586416799760) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 64324987412501) (lf 7453367388276404027404) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973385241) (lf 7453376400973216923670) (lf 5973385241) (lf 5973385241)) (node (lf 3359007) (lf 7748542346939895201862) (lf 3359007) (lf 3359007))) (node (node (lf 30238650343447) (lf 909835985037639750) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074909) (lf 7748380186566983991310) (lf 4094074909) (lf 4094074909)) (node (lf 16644636840) (lf 7748524308352129875994) (lf 16644636840) (lf 16644636840)) (lf 3490135)) (node (node (lf 10478020867438799962124) (lf 7305649318299359805448) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 5302198343) (lf 945840589646282772) (lf 5302198343) (lf 5302198343)) (node (lf 1117027414004367540) (lf 9076897052742051069988) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 918823944382414872)) (node (node (lf 11879653541) (lf 7305550241306580729868) (lf 11879653541) (lf 11879653541)) (node (lf 13893197967) (lf 1126015363751493652) (lf 13893197967) (lf 13893197967)) (node (lf 16980549821) (lf 134153707094086) (lf 16980549821) (lf 16980549821)) (lf 918833290969448500))))))
set_option maxRecDepth 524288 in
private def p36042 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9b432c81148e4b0d6c358472387a20eda38fc6a70dcd1c6e00e86b08e2b124c20e4711834e3dd223fc47f0e6d1c3e0d38f808e1b069c782470780e23e521d1c40d07451bfe0d48f868d8b185c7c445b98c3216e22dbc6190b6d05fe0d3817e82fb069c0be4181834e0602303c6150c0d03460d580d081a706ac06945b58c3216d209ec1a9027904fe0d4813e8bd7185c2f545ef8c2e17ba2f4c6170bd117b630b85ec8d331b1434c46b78e221bfa314c6b70c511a9e35b86a68ce71adc339465f8d6e197a32ac6b70ca9190e35b86428c771adc31d46718e0e19c2329c7070ca5190638386408dd31c7c37446978e3e1a5a36cc7310db11aae39886aa8e071d2438147018ea61c02385c71b0e4919be38d866e8ca31c6c32847098e561c5231fc72b0c7d136639d84d884a71cec12946378e7618da382c7390e45137638784dc8d831c3426e46bf8e16137234dc70909b9136638284d886931b041a4461d8d7e0d22129c69b04a5000630e80008c5318a400046bd86b23b8a0c7c1a5031d06460d2819081af06ac06b437780420dda30dc3011f0903560d580d48a97186c2a541bb85aa06ea1bac35906e90f0e1ae83c286f30d641bc442d86be10b2215c35f085510a61af842886e70d641b9439586b60e521c9c35b072510be1af842e88630d7c21843bf86ba0efa1e3c35d078d075e0d781d687830d741e043c586ba0f120ecc1af03b107560d781d4838306b40e041bf835a06fa0e2c1ad03891a3e1ac8f6a83d707ac1a486bd0e621a3a35cc6b906911b0e1a486c50d853e960ca80c49f4710047804fa180ce036404d4f5581ca06547aa4f9f81b203127c7c06d1f1d1a563a986949f3b0bac2e946238c4600027cdc5e70a2d3e6606780ae9f2f005c358461f8c3e00027cac4a9078d1cfe38d873e9f27125c1dd4f9181ca06540984f8f832a032a453c5cb114d3b560c6802d0c8f02cc0008ed50c8d3e3612f80de8a93186c2a44f8b84be08ba7c4c3070bd93dae00d8f6a8c9713c42798060832713743258192874711ec1b183a29f0f11e4080813c9f0b185c2b185ee9dff09f41418bc682b3000477f81588e6f03bc39b47218e421936388864c81ab094420880d49ecb01a47b24f759eea3dfc2f74f8386b6006c1d483749f030c1c2f7817d1eff1d3433ec7110cf93df62a884e89ef70d6c2744ebd86b6039c2aa8ebc9ee70bac773447d86b60e9c1bb414188fa069c16580ef0282198c0be4f6180da3d82348c71f0d211cde0d48f728d6303940b74665869204fc35e87310cc91a4e34983488c671cdc15286330d611aa63a986a88e6b069c0a984cd0d771aec0bf46698e6a1c443344f7980de00527bbc5030a79052e090814a9eeb0c1c0c0464b8cfe1c22317c62f0c9519fe3a9867e9ee7050433181809ee310647b7cee504d93db67ab836a838706b40e14f6b875a0dd27b4c36d1ecf3d5c0db4677852609b2331c6770e92198a38ec62f0e39021e04380149ecb03a400a47338e661b6e38f86da9ec7007400a4f6181ca00527afc06b00293d7603880148a970944208854a8e8f1d243a34f5b86da3d66368862b03713d5e34586cf8e0e1b3a2efc5090bbd3d5603681729ea7107437ac0010dea1c6c3114f51832a05aa7a7c1351e9b0004027861d0c6b1ce431a4f4b88ca3c027a4c0e900da00527a3c28303713d16248841a9e870d242db862d0d793c6e00a8f1b06b20eba799c4dd1e6611027a0c4dd1e0e1d443844f3f86be11b279ec55309d13cee12a822e82df01a400a416d82de002c0b64f3986b212c425983789e6f155c78543bd877a100a79ac35906ed1cbe14f888a8d3f155c2d446598d3e1962316c62d0e5d1aee26e86770e921c2a349c6bb0e921a4a799c70b0df71d2437d46eb8e221baa3a8c7530ea13cc639d86589e5f082c0edc1af03b53cb66bb84931add3cae20d815f1e531bcc336c72b0cd93c9e1758a5c9e4b0bac6ed46df8dbe1962791c5050a4d3c862ab84e88117022c00a41bb83760c441454f1f8a0a13a2318c67d069218c43604f1d8c1e14fa78dc35b00293c6620e86e18dc2196278bc3c9076d3c561ac80148c8b191436fc73b0dbd3c4e20d8f1187723c3e36386f29e0b0c1c7824f0d8e56191a359c7530d653c2e28484e89e13182c2d8439186b60e42304c61509a61822783c6150c113c1630b834903021aec3a486768a33185c30d85189e071bcc39ec72b0e790e5e00783968dfb1d4c37e46ed8ea61bb2780c35b072d1bde20d86278dee15ac31387268e271ce4389465d8e36197277fced50cd93b8e0338ee28c4b000431386249dfb1cec3224efb88ca04c277cc4931daf3b5c1dd46218c420002370c73b0de11b1e39586e08d1b1b1c39c869c8c5718ac3464ef786ba007c1ef83789deb3b343774ec580023b140dc464f8e72193a779c17702b93bc61378eef9dca106a776c7070ded3bae38d86f49dd30e9c27c4ee7883a09c4772c6f70e0e1a9234fc73b0d3d3b8e00f80149dc305dc07d4edf853a09c276ec69d0d071ce43414edb84fa09ba31ec7390c791a8e38d86a29db30ee476bc0010dc23b5639586209da73b3c1b446e58e0e1b92768c3cd07713b3e36e8ecd8e721b1a765c06701b2031a764c1b71d8f0004762c6830e721872761c21707a23b060bb80829d7f019c00a46d58e761b5275ec4650861) (ReplayFast.packedGroup 6 0x7c48b6516f848a076a8b1d163009945b60e08311038545ae234812ca2d30c240e251678626027a8b2c30d012d458e31d86d0a2c30e741b4515f85b604a28aec135009d456e2489156a2b307ec0eb515787763c3c20e5155875625ea8a9c33d024e068a8a8c43f06d5453e1c785a8a29b195437c514ba28e0db28a4c3c906d9451e77a841aa28b149425f8526a287182c2d4514182660a4c096513f894e0f1289ec3cd076d167e2cf906aa277039c2338559085944e60768479027944de03d8515226b05fc7bf85eca26704740a440c98192031c093833d00da067a2d3c33f0b4e184a898c2df029944be13380e2a25b11a4780512b8a9a13e42ba8524a253153489383430a79449e2a68540a24b12cc25c842ea247027c04c825f01c13f0628183ed05f3153429340b3805a3bf479880b31f82045a17bc1f905520762148c2f706960be2147c29106a20a3a890cfef06d5447e1b6911d8d9e1c9a88dceed0e4d44667da841a9ecf3d9c1b5511787be1a3a88ac3310c0d044681c865d0221444e21b87388c5f036402f40d582fe0354317867aa22305d432780fa9e9f009c7a750f787760fc487b8f00a21f005c7b2510d853609b27d2c06d1f49442e38986dc9f43005c7d051098926106a883c62d0d81441621b836aa2071a8c13651018d0606e27b9c4951ee543fe384851aa1fb01bc06550fb80e212a41e250f9835e13a287ac01921e91aee0d3830300f61aea87bc44d083943d60f881c0a1e70a0c0db50f18df2409a853c1dd214d43be28184e8a1db3b341b550eb835e3c827accf5906d13dbe13e8f6ea1d310dc20b50e7879e3e52091c123033d43960d684e880a7014c07144098812438e3a386be8a97152c39080d4a1c3124420e4eef9dde09b2821c4912085437e0f881d6a1bb141439850db80420dd286cc1f903b1435e1a081a080b7016c16d814ca1ab156c255889d81d210ba443c39909f921f61e8887d110e010c44e50d384b2038a868c029006625527e3c2331f8d433e0f9908303b2070c166833b056d43361cc83948c87190c3735037852640da865c3cd06da0ee42198487085d432614981d8a18f07cc0ec50c5886641d2861c1ad1e15430625580e9209542fe0168faaa17b10fc1b64f6586be3d9285dc50906be1cc27a4c35f1e9142e60cf80caa16f0c4412a8356a16b0f34859c0251f553c7628482431e3942c62a985790bc142be21b856aa15b0a74136504587a20f34528436586ca1b2c36383b707e2411478050ab886e2eb2854c0011d9a41d2853c2730385429631685b8a14700a431450a18d8e0ee284fc44d1e01427621c8ba4a1373fbc7e450998406425e14281c2a12b121c20d509388b241fa848c01d1d7d423e1cc904086cb0d941cc8395208b1134822508d840a0eac27e508b86ca422620c9087873242162268394a10707cc0eb508187920de283fc29f1fd13ea61d38fa8a01f0eb4807507388ca41ca83ec48720f70ee436e90799d9a0db283bc5091ff141d61e6836ca0e712748255071804e3eae31090410d8e3eaa837c68d04dd41b613880a18d46188a04ec0a100060272280c5350a0141ae16985c0a0cb026c8328098a0d30a7c1384fff87e23ffc1c950678ab6001c00882bb86f212cc21742b985760d3415c5065862e08aa831c487085e10cc830cfef06d9417e0168628a0bb111c1bc505b8d9e1b941b48fab9f560eda82cc2090b81415e27584ed1b6d4156826842ea0a700b43125051888e413e216904d800a0de2825c55b086141260fc81d6a08f3b341b4504588321bcc37786c71d9a0edc7d58364a0873c4420e50419fde0da281fc5091e7940f60138620a07707e415381d8a073009c311503784e609b281ac39906e540ce1dd8f0f083540c61a78355047a07d415b81d4a05f14247ba502d847a40ae0fa81d6a05306140b5502788761062812c6a304dd408e78783baa0430a7c7f9501f8dea106280ec4330835406e32186d0a0333c041ca83f10732405e76983b6a02b006c1d48f34a0270e9c1c9501183c606d2807c01b1e694036015894ca0170e9c1ca50099e6a401e25c8374a00b13f427c900385ba1702800c48708393ffe1cc8fcc9ffb162c2b44ffb84fa2eb27fcc35909d13fde1e68fcd1feb3b3c1db4ff384fa09b27f8cfcd1fdf3b340004fed852607740ec4feb804a18a27f4c135004e3f9e08a865d0c453f961e88f889fc700943124fe1853e3f7e31286a504d93f7631486e7076d3f6e0ca80c285e30bbc1784fd98bea0d5a7ebc28503de070a7eac27f04d90bc617883568e5b1cb43a385ea9fa708f40f681d69fa31c1434e4fcf87d20de27e6c3cd06d1020606780809f97115422c8c2c9f930f3421c836c9f8f0a4c0ed4fc58e2a3f0e1dd8fc1889a3efe1f88f009f7b124c1c9839507e211341dd8f0f0e291cee249873a9f770e4c3798fb987e21b1c1dd4fb7804e18927daceed0d153ece12281d69f6310041c94faf84f63e127d6c43b04fe3dc27d5c3991f530fc41c94fa78aa617cc2f04f9588721ce27c4c025019e188431f80809f0f09f47c2c26d1f033b740dc4f1580d2007c78a4f7586b23cf27b5c50906b61cc2782c4370831145e2f285470a2d3b8e01083788e370d6c0d6871a8ea70fc41db47498042071239dcf110e291ce620c87379dea0db22b1c56304dd1cc60d68f3c8e57)) (q (ReplayFast.packedGroup 6 0x18a436b462f8c5e48d40305303850610fc07c918fa31e0db2980c14900b94bfe21f9060a1ff43fc36552fd806a3b1a97dc1dd1f654be610680cd01354bde21b843917d14bd61a0819ea5e70f248a552f188764912977c0970982026a7dccfb91e01140611881fb03ae07642cf8500a5db1b3c7769089a1120daa975c46507294ba62269278a5cf0f347d552e58a620e4a971c4b307854b8600283ab00c54b7e188822aa5bb44748de52db806a189296cc4931e2546fe24891bea5af06e428e87090d0d49be353926ea5ab3b9420c52d3873a3d9a968c4b7013d4b3e2778ae6a59b028413748af873a410244cc035079a49ca44bc24303b522461a185aa911f07ec0ec488d911e22444468155113122460ab8890911f223c4578153112d457e153915f03b14b2e136810701f14b2630585da83ef07dc0ec52c78da20daa962c099062e026a961c147111149ee12c80e0964b49ec55b827b164914061c78500a5830c2c04e52bf8da20db295ec29303a94aee2758b16a5732d5c2758b40a56f13ac59352b5836e440e8818688843f089c10f8356a56718142d552b1828a04d444452af8c561a9c94f52ad89263ef420d92ab87324662864d075079a1b448648f68a55309f494f50c98d4e43227e8cfd10ad54a9e30585aaa54b124c1dc52a385c23b6a950c68b0d4a4a7e86481b6a53b1b347759190a53709f420c86270dde1a0c76681b90a2a0db2864c1dd219209b294cc1fb00c54a5e37c86d108320e041b55295873a0daa949c5b30ad14a4625884b907894a3e31486f90e294a3624983baa51716242b4528989da2cfa943c27d21594a16099804ea0030fc480083c6a50713ac58251d789da2bc289fd1d7227d4a0636890cca4ff1a9c31481d304d949f61cc9220a4f709f4584527987560e5293bc3cd24eb00cc7d5527389263b62866d0cd06d549c60198628a4df0734136510d84fa4432936c4ef160549ae24890a1a0ea0f3485086caa4d3028476d5267852616b2932c44d052616cc2d652638d4a121c3679149078949862269142a4bf09c42e982930c0a16c292ec4571ee5496e13e925985d61254778525787860f1c1e48487229549561fd8230a4a710dc21c8ab6a4a318a437c919ca487121c921524f87f649361e1924b89660f1a924c4372489491e1fd8b98a48b00d422b901ea4870f241e25241841a027a847c3c9211d48fe37a841a8ccb06a4332472d83521cb28f0c333056d44ae281912aa05301a481451078352441a388c3070e2144e60d691e0858b0b1489c5137860a44da317c0170c5d1c3e30b870ea447121491151f58a0e47d291ec4850b69449e2819126a2670b4489951298a0644a289fc50d227d3c262ab8f08a287155c8a1470786be1c1a8fcc33d23f148ee1a28612a4730d140d1523785be052291ac2db029143e61ad90f8a467153427d5231850e06fa917c0051e6948b611e81daa4570ac40ed522984aa0922913c01d044a0702912c13f054a1aa43305223859616da910c4690729199624282cb0cc9487e2ad84e8a43b140c7be521b9dc24866327800091230544448462784fa189c20c521780d60f1290ac54d09f1484e30585e2a42314142a684e9241a1754291520f8c264836281854d0a7d482e2ac8463086148261ff91d0a40f141c03583e50789481610281c0a22b16ec27c4f438b7613ea396c2cb090a3d0a26bc4d7222916e639685b88e3b1c742a451078c320b2c24291070b6d480e0738005240307ec0ec806323ff0b440a44d5789663e9a5ccc3931e020e64226919a971f2e3c5cc84391aad3fd61e68ff51f912e3e21b843b171d47f61d58fbca3f719b40ad51f9824e067a8fbc25f01c547d61ee83c4a3e700dc31451f1856245ba8f7c311051147b618c825504511b4e369838ca3d714142a985f10bc147a631186510d46479e07d91e582aa09ba8f1c6e70775478611687da9ea300140018f50a3bf0dac8eec6cd1dd647527e7c01f1f9d476e26f91d98af60b642c051d78ab644928eac4390835474e2318f00a3a3142c1e3437786b20dda8e7c6510d11473600b8ebea3971244781c41b1e0617428e4c3a709f9471e0f984fca38b085c0da51c385c209ba874c437233243a28e0c439229546fe2f386f6a37b179c21f82830ad53e067c0826ea37709ec13751b98b7615f233cc17f214a19e28dbc1dd09fd064626b8331032146d618385eaa36716ec27f51b19d9a1a0c1b580f1036d43b6076826a8da743b436951af8b5614ac27c51ad8c6e187a8c4c1f7231201928d5c2d5059a076201fc6530d9e189407c803f06d546a600e82250389469e24a841ca34b12dc0b4423187560e4a116c22d06a608c28d1c03107ea3f722a4c251082215223e1c2cd05aa1f0a8d0c35f06b611aa8cfc35b06ba100a360c3cb0d8116d616585b4a33b125420d4221844608741ab421b843608841ab519b8832466677a836aa32f01bc1fe83c28a873c042a085430a12169a8cac50d1e41464e28583ff07850ab615681daa323115c20c518f8caa1b428c6c1f10032420c0e190f52317076419d82cd216d462616881d8a30f0d140d041bd837a075a8c2c1f305a607628c1c4372295460619f8612a2ff00841bc84b1078945f61e78368a2f7179c2b55179892240ca871d0e30bd545de32a80faa2eb071416a81c0a2e719cc37351718032) (q (ReplayFast.packedGroup 6 0x480e1d59202a8c7002ca2c515d804e4572a30ccd701ca315aa2fc96d01ca256256bcad701ca2b222a1c401048a150c8b7545d850e071289ec1c3038245b40ec81d723560954117833b04353ffe7ff913ca8b730c40198d24a87b30c40168aeaa86750cc915943d21ad5166285924ea8af5154213940ca8ab142c2745453879a4062a28c01100263cdaa24c3cd289151362f2944ca89f0bac69f521f8a1a487aa26c2730b01512e2f2857ca893053ca2490189a1f343c0748ea0a89311a423180eaa88f03ac3998c36a88b2d8c0738be4982f305c07280e719fd305e60b80e91901510e13f8d60a883124c850543f88720d92a1ed12d28660304915524788d23e8a8bbc62b285d1a4e01793d08907077461d92e103c6253a1e9c27f087e0f341e9907520f61b440aa9176827f10fc13f826f0d4a1a7432986cf007e1c1477080f906d60db42b48483081a04fa10cc21905ce237c34946678872491a09fc2cb027e0f5c3748666a87736340738c3aa87331540738e04a8670ac42349433244150de20e8ef59dea0da2a1ac2e104e150ce0ec805b025d50c60178628a85f10e49e7542d81423f52a15c29b1fbd50a621f8fd50d1a41d2a13c29b20d91cce231901887a710fc13f906f20e904e6219836a826f09fc21f90610c4618a41e986510d461c2c36880f904da15a41b58137027204d414f85b70e660e92a12c02725cd183e30785dca8470a0c21f918ea82704d4a099038a31f0f3c8c74ecfa27a3b3c83a542181b2061404c541fa78e2c42a0ec4631f45506e31586a72551506621f8bbaa82f10fca0ac13501f1504e32880f8a8230f241b4540f8c4a4cf2a06c3fb1e01502e1b483991f6150262569206a80f0f3485f540587924fcaa01c3991f7950062008af4821f043c13653ffa6a609c29fec8ff2679040e13f8102a047408c8844fc589263f129fdc4930c523f1637c86e71f894fe624993f7a0464752081c0f9020609b29fac17501f54fce25683c4a7e310dc9e853ef9c624fb621c80c8a7d710e49e84083842e020a9eec43927b94fa637c906124864752041c3d502ee020c1b653e7841a3d1a9f2c00b24954f8e1e68364a08f0f3482353e181b20262280c50124f14f7e0169040a7bb417c9e740c988022e6202ccfa3080209148b78fb3019201641c953db82be043413853d98cde057a9ebcfbd004e0eac4cd5047a54a3ef436e8399208d4b2e7ca836d0da2195435392caa7ab0cec1244f2b831a3caa958d2b112fd4f4e20980fd27914f4631493cf8df21b4484448ff88724bb235dcfaf11fe1aea9e6c00b0d9e3bb49e5c36d2486106a9e4c14f01d54f1e0058fa3048a45bc20091f901954f161758e02a787002c92753c1889a3d4a9dfc3d5277b085c7c4524ba32e0ff49254ed189263b42614cd4701ce30a29ddc43b08354ee61e692fe9e230f3478851e387ea4cc48f153b798ca0394672538598c203946704c13a70a03a40738c12a76b10dc9b8511388ae444a9d9d3b301d2039c60653b39962039461853b184fe4b32615cc2b01ca32aa9d7cc2f01ca32ba9d6c0e901ca31d29d5cb5f01ce2eea9d4cb5d01ce2ea29d3c4ef18754e969ac8b5ea6cb4d945ae53a398b6039c70853a198a2039c6f74fed99ea039c60a426b9fda09aa9cfc4570e293e7e0c58f9ea73b359c0738c2ea737359c0748cae9a131a5411b4c199a1203a40738c189a1334240728c8aa733069c0d480f4a72f488c334813e96b72d6c0738b94a72b03a45ca53939c1e039c62c53919f662c4a64acc9501d2039c60e538f9c1e03a466c538d9dda4a825bfc43924892d669c68b7f01ce2d629c6c14f01d22dfa5becb7d01ca2d92788c4931e22442621b9108a31f463c770538b8c821a2a9c4c6d10dce0f341db837f06d14e1e0fd8fb2a03709fc1374d1181ca3312041d01b0105325664a80e51a214e1663380e519cd2dfe5b380e516fd4db69b68bb2a707085c762538184da0a6c6c6537f87aa085c041537d9d8a085c70b4e4f8506393a9bdc43723214de6141921aa6ef31ac0728ceaa6eb0f54830537388724dc694b936f871618a29b6c2171e8d1c0638085eca6d7193c34e438b87160e0c8cd532388724c8a9b4c439086e300284ad0610c520f2437c909507894d9e01890609dbb3b74137536581ca2dca9b1c27b14354d8621d9190a6bf09f4950535d84fa09ec5df535b9b1e085c52647018e8a1c0424c535981ca2dd29abc439252d4d5677e80aca6a7057c9a8c6710d494d3e149916ea69b09f49a5c031269318949505347895a0f1a9a2c27b036d4d0e01b802b132d4d0613d8bbca67f001400583e325a2485a99ec27b25414cee0188624a6730a0c762533788ae4cd601a8f52a667036404b5331806218a2997c5e7215d4cb621b9060a65710e4830532983f64c72993cb5b01ca2dc2992cb6b01ca2e0a991c437177d4c7e98f8ca8a00340041c64b69970203945b45321826603e298fc0e5185122be01588aea5f3001400581e320224be4026529b886e4a6a98ec2b103b14c6e21c827b1ed1473e141843b239d4c6613f80f8a62f1a9c3a151e98c5247a437c841aa62b3ed487951cf81f2473c8795313807a03e2988c39d22a14c3e01a8457251d4c361ce843725394c2e1ce8439253b4a741b55309806a18a2317c0d9000a18ba983c437260b124c91f5235871a) (ReplayFast.packedGroup 6 0x6349ec8622a8ff51fca40c50b177151fea3e84910a122f0aa3ec3cd286e0fc41da86dd0dc63b347758369210e1072a1bc3931e020e642269436a8f710047d9854309ea0e4a676cced01ca31b2a3bc4ad08b20f141e48f9496db2e140728b6ca8eb197408b4cb7996e039461b4137a8c604daa39c5bb0b55517e56780e51579515e7f58962a87f2af47f5894c95ab00148c54137a8ae517c09b492f925a039449743d39876039465d4137826e0f4ca2b9473079a2b54a3a943f26c951d609b83d328ae411ca39d45f1b154f7662a80e519a92b56287800515aa4f7489e83cd01fa40648388932a8e314dc7805435852650d2a35c02d08b23d4aa33c45925aa41a29eec50f000a44f45d38ad595aa4f72349c4390d254f769ee945f8a1e516e002913ca7bb453c20093dd15f9515e09b945728b62e4c8239326a8b704dc21c93e31a69515e5c5813708724f8ca1ed14f08024f745745429994e039461352ab9872039465c51dd9f9212448ee527d8aa23fd21e9d46307a5453e21c8b98969331bc0728cee958f061489143d3826e453c5a48ac716fa0f341e980e509da2e14896840128522a8a1e9d14f169204dc1e98ac716fa0f3480c8c2112592b1e5638ad5879a50fa563c439285e2e6456380e5080250c456a4ac7880250c45634b49a29e0f4c09b904716922ee27fac5bb0afd2d2621c944116923fd421c84ed24fa390c72292212556467293ecc93233a406437c90a312ad3fd65a48439288213b400980111e6e390a5a4c439173251040a78413285e03aca188ff51692467437784ed1d9a50f493e836a969310045a44ff5887251047fa543d88022d1a7fad42f0d4e004c00884ed1fea3f540e98628a84313b45e8514f826e00cc973914ea75309cc07c539d80664faa8a7cbb9229e377c93ac29b24cf50bc3538fd4a29f13b421c8b991c12004c0088e0b0aa213a42968537222a16ec8a74ff58a1213a439885571d553066002800b28412d6e2768e0a87a70f4c5c54ad78aa216ec2d443d3a8c60f4a349c27f25950f4e1e9813708721a4c5cc83f11fea4eba349c1370066426c69a43d3a8c604dc21c9441173210043498ae8826f518c56b8137000a306456b83d3026e00145ad926723164ea25adcad707a604dc5ad8d25284a260c8b8c231075607ec0eb853509f940661028ae387562b8c9704ce5892e0ee2614c2eb20d90f4ea3183d2824b04940ec43d3826e30a456b850f07a600149d9913d203203946224c1999ca359a1e9c137029e03ac0028ad70a1e004c0088c1919ca0f348b8913d07a6373481f8dd105d6125c1dc907b0dc619bc351815d01e609ba60cc14f026e2b5c614939d1a4a514c97393c7024a2bac0ec802503f6260a56bd463185204dc93a8c19079a50a456b840104623084a2f5429805e3eaa93acc29026e13b493a802f1c26053c0759449225a10045a15275a5ce50e28b8d18b1b3930a609b8c2928c645c2847c00b07f6142c1c9908f078545c6002917119ca499e1e6850f000a44f47d5802d004e2bfca328996a2e300cc9738e04a1eb16ec2bf90df897615f280cd18b1989343e2f9857c99cb462c6e04c2981fa04dca318d67079a3eaca1e945b004e01644c1462f875618ba609c3ab24012b8e91b84fe826f254409b41f1a2e2437c0f890f503b2070c12a833b23560d5a09bc13701ce00145718b5b16ca0f348c593a91842304c4964c2180523eaa609c013002249e4a3a947295c704dc074850f000a2b8c89e8bb9002600441e694531f56109c013803309d251d44994c0f89da2fd2571cb93079a3eac0168033154a4f1c5c44137826e2546009801128ad04de00280e90a1e04dc4a88c131952339489e83cd24ea32f24a8c00501ce04dc074850f12a24ecc60c913d079a303c80c846309da30824a8c005026e03a4287801300222544571913d18520f34687829f09da50a4664855509d251d4a334d0f879a03a4002927528d530a60748d0f09da330a571c13701d2329a4a8c00501ce004c008855908c613a41ca8f010a7214dc2d485b10b7a13dc2dd81d705660d2c14681c327361cce1e68732826f039c28780130022001409b8ae31852319489e83cd28a630f47d58427005213a4a3a895095c7499c09b850f002600440028ae3227a51c41e694531f56109c013803309d251d44c754719c8613b46cd4ae381d235146a584ed079a34747d593c7005a2b8a933c1372892377a09bc0e70a1e001409b926728e244f4a3b947989da30eaa3bc0e718b951ce21384e8a8e304dc0738c26a4cf04dca249438826f143c0098011000a04dc933913d28e213b4a3983cd28a63eac213802709d22634a3ac2310a5a4232a39c00509da143c89e8d8aa8e30014287913d1c160f347d5802d004e00cc582899d28cb10041185267826e004c008946d289e499c83486a50d9e1b947ff8d34a4cf35b41e692671f5600cca32413780260044002855908c6512427483951e0249e409b85370b5216f427b85bb28df070c8b6828c826f118c2ac837b002600444c08f37004e513c09b546d8ab63c2aa35d18b199551a61fe8230a317420c0f981c3231607028bdc27f22f5519e8388962a88f057c0848270a16f46ac85b513d83e644f2933c0e701d2511a09bc1370c4635ac35185bb24ce09c2a32cd23289234aaa23c3cd1f56511ca2480271312)))) (q (q (ReplayFast.packedGroup 6 0x2dce1cc8d19086e09f47b381e3075625d25b4cb731992342c666448396d2071c9d2827b087250bc32a862b01f24d1409984829d6f09eca178b7d8c561a9c9a2826d039618a25b4cb7d16d23adc5ae9325086e09f49e692af0d4a1c9c37c826f215e172420d4b7d96d22df475bc27b285e4abc61d4b7d96ba2df49928491086e09f49c6841a96d331349fe8b6e952b04fc5b4912d0a16512454a4c4784f610e492c4b69826e140c62c4a958a0624be09b8b6904f650bc31586a7255e4d1413681cd188e0394663413f826e0d840098011125e039454a8eb709d2155c2a8844b19ae385417588bd07624eac09f93a2917b12bc1758291275638149d18497087e22f2811c5071c1d3ade09b8a950a06383a6e4c50319292a564979221073244b41f88dc90026004499384e90aae15441fd8a949d4b302455c843728624b1a685c43904fe50bc1b586a70d9a09bc775870b23aa17248574a9586c2112c0728137095e342c7528eb705d61254811843923aa4964379827304fe19b43638ef31f262a548d48d6aa0471254175902317e610dc14888bca04746645df4eb79d524fe47064ea997ee46646044ea581ca3a949ac91df19a93a965c38d1904fe49fca174d0ba6d2342c754919d24b21bcc36390231f2609fc7524ea99d52466475b4d0b9a16345c8478b68a64f142c4979451244244b407293272893140c09b83f1177a4fe470353278a060e6409b8d1716d2342c8efc439211f12448ef5023980a3e4c5f8492f925e315a646c0130022155c78f492fa79224ba550c0292609256ea019198925f51446e480130022256c2748551125e199c9f2908f154124be646892f285e309c80c90a3129d24be9938b7d264a40642488437204624ba646cc3920322dbc4b090a3285d256ea288dc90026004426f90ef026e002c6198c9d16d240644ad944928b23232a24c4390922408e20d90a30df13726a28944928c251b4a1d912d026e0fec1f88013002237242748551204537261f884df204651f421c93f91b920bac24a92590b763c0c139944aa8fb004c00890ef175551b6a30912d24420fc4072944928a21ad49b28ccd0756258c9fb8cc307fa2b3c01293eaa7ef12449fb5461a89230ea8ccc43723324422a24d42528730394a195425800a462c613541f87e20fec811540b89263722811d02308724fe46e48dc527bb09fc92c502397622e9c5d6849520454f0e21c914f206712441f89032a207097c96f421583c625d209bd463042a04dc6ef4215842a512488181371b0a4ede2768de6a3b71004a188b1ea20708540a793c7026e440c0738ddf1612501c6275103826e08546ef90471bc13b3e15880ea9a1b0bac4a8d069005a0282213cc3b053e364a09bd46312a2476c767895101ce104c09b8215084e09ec7ff869d0d4e1a0c55193450372362c686821703c6298c31789a69fff09bc13682eb18be0a6c6ca4ecf826e0854213827b255e2a8c4a88413029e4f1c8ed8d0da872383458782eb005a4b324a8d46312a12a8e36886e71ffd25465518951042a053c07580fd1a1a384c276943a9a1b04dc10a842704f6411ca178e0b1b161a9c8564aa3826e0854213814f01d611a4a29827b00260044702843924b23cdc7064951a8c604dc213827b255e1b443738aa31ffe381210ac21512a23b3a10ac21501d2333c881821501d23434901ccdd09da32ea686d103026e109c13d821501d23434368862b0d4e4d1413681cd1975440e881821501d24f1c66a940715a1476e009801128d9440e10a80e701d23042686c0e9026e06c40098011000a002c2318559072a13a41cc836b06d210cc21f83c907aa0f342148d0d145e12dc25a809f0b02476c8f74ecfa8c6085252ac29b053e373a10aca55042a3782688d1032689085652a8e0514aa0854a0383cd084e04dc7678d1104f61a9c9c04ecf879a04dc213827b255e3446368940b1621295610a8427285e453c1f88a55080210e4767905f163d29562138439026e09ec55192cb07920f541e6942f0d6f09ec002800b0caa18ac35380fb037209b40ba820d0536027c52a4215842a518235acd11188908562138439042a4f8c9db4215826e109c13d843906f650bc32a862b0d4e03e40dc826d04de4f7410a8321079a521ca3e82ed1f2a131c35a859508f21adc2304aa3826e4ff4213410b8216057a213cbb30022004c90184e9154615542ac8427278604dc4a88fa328a62ac45fa8bf3005a02848104aa3801651649e18aa3283e381493b8d8ca83f2a8ca0f8e04a4075234a458b9f29024f0ca1292031269522ea45948da78649dca40548b95463634a0f850b1c09507e551947f029e4f0c973802d283d51fe5dd80e916e951d61fe8f00a7872a8c9d5526f805a0634a3a8622954749bc823948127852a8655080e5154549be937813728fe4e9422c929b177d51fe008801328fe13a42a9948b27874f0c5dc548ba90e2f0aa44c0e5170d49bea3f926f17814a06019829b185149be008801309d2154409b9281177e10dc13e929b089a0e541cc836b1ece49bc368508f805e423a940c011002613a42a88557026e5224a439281291610dc13e85e7279a1c9c857548b8022004c2748551177d4a065d38bf3086e4a02a44cc09086e4a045d85487892251f2940c13704fa4a6c957844d2501521613992aea907125417593d9805a) (ReplayFast.packedGroup 6 0x3ca43338f29087218bc02c8137125e30cc68d827b285e195431586a71dc24e6407d80f9268a06e4137826d02f20b041278218986724bc0a7843927fa4f1c69a8ae1260a00948fe8978925f30cc754903d04f610e4a17862b06ca0f2449785030a9a37240dc503d984a03946524c33a7fa4ebc09b93fd1866140c21c902d06ca0f242a685230a4e0c64819824306ae40ec6135033802600440ed920d24224602619cc3301ca32ca794cf290016142c1fd91d10786121c1e494369f87141479e4f29973e4e940a793c717722aa42498fbd12ba0eac012893496df52245b74ea7886e506c9e74e9d8792372610685268d1b1a347ea4c0f8872002c017943127d12eae7948ef28e6f10e41e183c70792121c39b49738be21602317d4630c5d1cde39b91d48c5f18bc5d5939d175601644b98c0e943b13b47534973975618bc02c8dc909da3064281854d12e610dc1b283c9079e149c1128a1c9b9313b409b8c0297572b545d58d8a822b009c09a811497572eac21c8ad500b218bc07e8e9d20660a7c22c898508320fc437c86a704da09cc8d48fc31b920f3c60c8904a067372460c899c975718bc56a8baaa0330f3c52c4bab80b204dc0098baf1756116460c8933004e289c3148bb10df2141439890ab08313f0e21c83b70dba1b8c7668eeb211526162378f008c5f261456a8059229e50bc3178e0b1d6313b46c54ea999860394621462f87e24fe475484ed183210043174ea998321004a1f945f01ca515a685cccb01ca312a60cd01924f2081408dc11b25c12b8e014895c930b016456a898517ea13b45d3498595aa01644c28fbd00b22b545718c1909da0eac4994c1987562512571c49315aa25740148b9e930b2db4276936492e7301c4a28f6b004e289c60546b7800a433a317c62f01ca1adc9fc8e0a8d6f25cc7f58adc8c5f257c7f58acc827f09ec9574059a8c604fc07e862f01d6053c02c898518324e6c13d86b71b820a6c136869d0d064d140ee81e315c6276a60cc98500b204fc07e862f01d61adc69b827b1a16189482d8fb7006600b41e483cf132e295c60c8afe9a171a949c04c938aa243d235bc0590d6e261409f862f1a6e4cf4312802d0026004487788b316212656019942a8d6f04dc02c86b6930b016456a89851b1a04fc14d862f01fa004c008921d1c223f5480c86a51f6e26a24c2c1370d6f04fc07e80eb029e4e3a32cc65904d90166317813f132a01644c2943d087209eca1792cb0caa18ac1e480fb037201ec35b4c8f84f609b4353942e930b01644ca862f027e4ff4a1e4059932a5144317813f130a01624eec0fd007204d49614985930a004c00890ef0a0610e49f58033005a323c5cc8b06930b004c00890ef27fa22cc21c93eb005a2e6457948b38a06323a02cc059116604dc4ee8c93046122ce02c8027087204dc5138d0b1baa078c6be4059826e4ff46be849112ba22cc016898500b22bb24cad451027e18bc7548ad51f863ac407e80130022487480c899524ea277a758c0130022487407e90191d61408e8a684189f8704fc6e4862e9f73420c0f9852f1e853ac621c942f173219543538629020627ca754c62f027e516c74e4ea5a6d609b274ec137229e324ea1786290802324a4eec137133227bc4ee8033144d372621c8005026a342c81c81dd0ca24ea40e14d0b804e40e40008eeb0c6a1064843915c8c5f04fc07e93c90c5d33261e78faa8c5f18bca3f4ca18d4e4f3a649c033005a2c02610c033284d2eb6175849512792da61758e1a927b009c81e86231ea619b435193da917b124c459462f917a04fc07e80eb16d2518c3178011002613a42a880fd000a3084019893d173210dc4a18c1317592e668198b98991f10047d1854d0b4214f25b4c13f01fa03ac0088013117a13a42a88027191e04dc0058629279e2da49b44c8f827e009c45e80fd01d618bc008801309d21544610ca270c522fcc5fbc437279d18be008801309d215442ab80fd026e002c6028c09086e2da45fb93cf06ca18a41e7802d004e287c55c862f128d2da61f084a307892d661e78364944f12444aec62912b924f649e8ba7075649e40fd84ff03b216ec2cf495d9ea61b9c7e148bd8a0604dc5de48b3804e3d4c81e844d1f711ad621b9088890708948a2413f8d6a22cc910912d28720394241813f002600444ae84e90aae154451383fb06c2112c45e4a95887e3a7a513c3991ba22ffc759827b087e3d9c0f183ab13d5257635a88b3225a0fc4241813f026e51444ae902305d64eac13d826f0d4a1b947c985031d3925762818eb08d6b22cc910839928720394241813f026e004c0088b590d6a09ec6e48f7d1a2610fc7b381e3075625b2459cc57090704fc0098011152a13a42ab8551090625748969221287222cc5b98c47177d22ce1cc941f11664f94752942f28622c62459c1b1051e0d84225814f095e3aa413d8439285e22cc32a86a723cd2576241801100262a542748551027e002c5b48c9328b22dcc6478fbd07320eac4ae8029184200041e483cf0c6a1a0c97c8a26992700440098a9509d2155c62f4b69890600440098a9509d215442ab813f16d22dcc62d44618dfa11825b9c43724b52da60058c4d194210dc13e92af0df21b44884841b06da490c64944838022004c54a84e90aa2155c09f848301ca4884a1c839916d22dcc9d28d0b19b5)) (q (ReplayFast.packedGroup 6 0x3e42e485c7220e03fc1bf84d8910f0f24002800b04f64d140dc80f901f60774106807b026605d404f8063120d1d5627781078d5203f408d81070eaa226444386b71a65226608d827b11321a9c136829f1c01226621c811b0df2094c8ea8419092211647424755820e046c35dc4ed1c01041e35481e90eaa041c3aa801300223df42c284130872046c00283610896114413f8453052636240ec81f301fa0a3c17b81fb256111466dd918b1ac1041e21c811b04f64b2c44392af267a1be436882530ca6475420c836b01f603e4248848b08a2103408386ba910f046c6c447558536161408d80130022114c7be8dfe88a710e413f8fad0d263f5422986a50d3a194c367870501f20dac2b4840d220d1d0e019829b110d1bae5d786b717351aa60f493a51766477c35691df08ae1aa426f800509de2e7c281850b177a2ee489e84911716136c20e843326461be4a428ff48d532ecc375800517161aa48c58b9e8e6f13ac5e846eb83d24e948ef86ad23be004c00884e90aa21aa45cf86ab177d1abe2758b6c8d5b13ac5e046aba6f6506c37c46a989de477a34bc0fd0d232fac27686b7174919365bd80e516c5136e8a39074871710e413d838b23d108e62758e5683d3136c26f81e90472004c008864d1c1a124c27791e309d6365458c8e2121de47c470d889918bd193628584db83d208e45e1843909b609d470644db83d22f0c21c823900161cdc1ff8b190062433a152c43904f647a213cc4eb1c4109d61c5930484a71b4437c800b279508e60f4811b1c0507a611c81e9117612548f38bb3189e475437c84eb2662379c8f88b08847307a445d849504ea13bc5d041e9a7a609e411c81c705d622ec24a81e904a609e411c88bb002600442758b8b17823ee47be4253a7a609e411c81c705d622ec24a81e911762efc21b8253233909e645d823916e6311c5df8279092a0bac2758c471782154400880131efa1d0ca4042799176311c5b98bbf09d6004c0088bc1243a2ef213ac43923aa094e9b786f8847349d492d88bb27a60bac24a8b9f03d310e48ea92590de21bcc37786f904ea09e4336873d1d9a1a9c9988ef30ba609c419582eb092a3c0c30b84eb06d60db4152838b073a0e6c35786ad0d521aac982864d0dd61a4434b875501a60f5c0f482391e0e145428884db04a61ae293ad25b188e2e7a92dc4ef1175490e2838f7ca3cf125499b48bb9176477e08d8bb6a3b7142c6fc51cb8aa216ec2bd515589da38e28a7c6a30e7e453c13747438e8610cca2047438b763fd42bd82730bca4abc3a185d0a29f51342e84fcb9ac63f2c14f8f729177046c8aa88bb181f10e46fc94411bf922ee21c849523aa1bbc766836d079245540a7829102360014005850b0e6e0f141ff84b11176462c5868c0f1b1122ee2858439092a475408d91db0de61cf400980110826453c7be85d31c0211ac2c788baa2ab12548ea811b0dde3b3421c836d22aa472a8edc2eb1bb9472e1e485030a9a37746fc852305d617948e55155887212548ea86ef1d9a0db41e4800b0a0e45541e2514f887212548ea86ef1d9a0db408d91df07aa453c99f820d23b6350c9ee8d60a3b712548ea86ef0d06476c0dc40b3816609c28efce35188e357a8edcc471dfe38da8ccd0ef0a9a13f427c85270a4607742d9820d0bca15b40da85651ac1455625a854d0a45453e5388c47148145362858f7ca293081491350f589263832867d33127d142be24a84931d0d423e24a8e86a11711548d3503d89da13bc5f5503389d62eba08dc41302353ebe2f885229827481c1f2822525a127a637084188237046c02c8bb3229e50bc200905f1611279624891d48c5f00a448e411b93ca01644f48c13229e50bc1fd84010c5e40cc58f8d9b0c52009408d89b68c5f453c1f893f9285e18ac8a783f10872140c2a683650c5e0f2410c852727ce4dda609c9e900b2304c7d79033a29e50bc1fd91da9f5f304c4f4843900b23ebc98f9305005245547de4faf80b227a48a7942f080250c460c90a31239304e02c8d2f15aa36124f4c0591765279602c813713ca002ca2c8e3e93cb04dc5e683b1229e0fc471f8bcd18d203949fc8ce88c5f4fe49fb8b488b23153427e4179a62e174a059c5910ba501660bc80590c5e02ca443c27b1fbd02ce0bc8d8d2066304c059811b267a02cc367827b02f2016409b89e50a0615344f4829f1f5e09b4106869d0a4e1a0c1e4934506d2077444349e99f6e27a24f2cfb713c9304e059811b026e05e4819933d272626a42a18fe31621046e002811b182540ce81981791b1940ce0bc8ad51a6d02ce0bc8059016618be2768e12816718bc02c8179207a384c14f8d8d026e383c00594590a863814588802d031a187c7d580b3079208cc819503d82f251fa317d3ab02f340f40bc862f00b23adc844c4ed1a7940f60bc84ed00b22f027b8d1490a513ca622c843725aa4082754d2910b01055e22c829f0c463d4c32e86a3022e055c834492f853e11647b946678bf6148a0bcc62f00b205e4333892e9b930a7c22c8f708ccf03f43338d1b084e323a333c13700164ff469c8d3d053e11647d68d3b043234fc2a1945915c2199c69a4c338026004481f492f973e05e43178b8b1d4e04dc5df8bbd0a860864a318bc317722aa4333c02d144d150e2a685428433004c0088fc2823707ec08d927882f3) (q (ReplayFast.packedGroup 6 0x1a9c138829b1b8a2bf42008fa3072611341cc90e8996f3a0c21b925904fe2f8a2d2c2eb092a053c2d2835d0a163df4148882d09621aba2d2c50b196e0fec67690f907263c042d285a103b213d429e4ced87f608c4285811b19da10dc682829b1b2134161fd909f1ee533b6175919d16da1be477586a704e20a6c81c8918996f4bdc623c2eb092a467437986f90cda2dfe3538b7da88e18a25b6c2eb092a3caa45dc0fd0c461a8c7ff46af8aa23fd48e582730bca1a4e13793170ba119360d7837f86ba3de213acb0707fa36fa129cd65231a27620f4cdbf1aca443474c411b80de492a083c2eb288d04162a891b8807b00f408281e90236496c08394510d5d07a634981e9007a041400284ef09d62db46858439252e04fc8c58cb683d3046c082803d03d244f456a8c470236041401e8693043313b413a41e9823600f4082864d04f610e40f48fb9020e1a4c13a84ed188e04fc86486f90e5222ec20c82190b1215a41bf41e98236041401e825324b6041c28681e90d5f13ac676437f990a03946814253820a00f4129837f038e06c48a3437f86fe041c01e81050d5e004c00884eb232a342a357c4ef06ff00f408290ce84eb321c0728d0484a7041c286803d020a004c0088f2104a609d42758cb684eb1abc1bf425386fe09d421c81070a1a00f4082811b04a644f2357c1070a1a09d421c8253827e094a1bfc37f04ea10e4083850d007a041408d8b7f188d0dfe27782750872041c286803d020a046c89e827b16fa094a13ac11b007a041432680110026041c2868f210d5d00f613a837f26e600f2609c4eb1bcd1bae22a919a807b00f4375837e981f4dcc5e44beb800a002c60946eb8022004c083850d0dd52dfe9b7825284eb00f45d984390236377413a8dde8e6f13ac6d146eb9e421cda359c4ef1b090dfe01e837e854b13ac705403d800a00f48c58b7f0d660a943754b7fa6e61baa5a4c4eb1c311ace37593730d662b5401e46b38d66046c2768d888d67041c08d801300221434359403d8dd64dcc01e488789d634f21c5c4ef1a3500f601e811b1a6500f61c588870dd609ec01e811b169237e21c5c38b0dd52d262498973a71a4752443c6eb07161bac01e82a5820e046c00980111b1213b43598505181d00f6375827b0872041c28693cd054a094c34586a50caa4d1413780fb01f2055401e91d50dde3b341b6836b0732221a097c133025d1bae08385090dd517661e385d90a791bae8ef84eb0dd6041a45cc1b90d2f179434b46eb802600447908bc08d6f083488046ab8df21b4421b93ca8d2f083429444ad8aa625ca082c10516fe12b408286930e6d12b60828b7f09591a4628693f2895b041427784eb0d2603f4083801300221bac5d7903f0d56301a228c50d268d0416083811b020a2f1c2568e3108721a4c71c845908321bbc7668fc91c6a14142288d990e0a1a0c07e801300223e541b583c907321adc8cc4451823604143499154820b041434986910872041c08d800506c21a5c45c8c331692116414f8fad08a12d260028b489173104c07e84731b7a0ae46198459053e112c45c46978d261a44083811b053613b461984531d2d04163498691023609ec08286a504da4cf414f829b1b79041621c827b02091a4608d86930d2e1a445c8469797d6041a349c01300223cdc08344ad895a1a4c083801300224652349c11b27a62f1c083850d0016338ca3b8e388d23046c34b44ada5561a44083850d001603f420980eb095a0f141e4811b0026004427491950d263e542a984591d2d1a4608380fd02362e440098011232a1a42955d2ab020e004c008919517d730cc5f552ab820e143407e800b082610e413d80eb280a4b2a5f5c11b17d63ca45f4527f89d6395293ac03502ad441e69981f113492dbe01381569693462c6b146b39e423802354c4ed1d0907a600980111e41041e0f481070d52046c6448b4925560014277918b220d0bb635982ec9693046c0f481070d5232245b78439169213bc94b813f220f31340728ccc9913341c0728c888d531aa4083811b1c762dfc5e946a98d522dfc0838bc28d53046c0838bed0872004c00886a91aca2b546df8033220e13a4877850b1d2a42a47435107820e046c5f684ed05363a6c22985511d311aa608d810717da10e413d87431b7e4cf4082c6531dda03e420c81050c49041e08391070d52046c0f4937324b7338c0728c62a403069c0d480f6a28f50a4002914701ca48028edc4eb189544f665680e51859441e883810703d200148ed9107020e1aa40f4913d26ad476ea1491db01ca13bc900d18b1975476e2779147a84a30ea89ec4ef027e0f4a883c10703d2433e08d88989f7331fc0728cfc9e072b140728ad2988f31040728cc09177320c0728d009133334c0728c52820f1aa421c9245020d1d560e181c503de086a120c2af0482076a26ccdfd0737141c6fc4107820e1aa421c811b073649ac8ed439b8a0637f2083c6a908724914083837f82363772083c6a9020e115c21c919109d61bbc766836b07321a0c3278f95261603f40028755110e0dfc6c986b7240226221bfc4392616115c7ca91910dde193c3418ecd06d60e6444380fd00260044002858506fe0e6c7be918b2402261a1cdc01300223df46c8437f887246443778ecd06d60e6c37c86a70e0a193c378845704fe114c2b5856904de) (ReplayFast.packedGroup 6 0x40e083810301fa104c0ab82750a020b8c5b7835b035e116414f8f73207e26c2280c275020e055c2808b6f053e11644d68fad126909d60ab810301fa104c13a82e3135e009c9fd8e0a85c711bc93c427584ea040c07e810702ae104c08792550c1a173c171427582ae040c13a8157020e040c07e86730d5e009c4d7918d0d3e2bc47538b548d5f38749838e0a8d3f08c41d581fb03ae223c05e833b23120ada339c10301fa055c20992550c1a2d5492789288c1b11bca3a45cfa0be520ca178c0a85c72d5c5d6892884eb417c9e7942f03d310dc6034157820e040c0f48459053e49bc7b98157004e09d47018553134a116407e81fb03ae223c19d82b7235616fc27f83990afe10cc8cd427584ea2692087c35d035e043a13ac107231a07ec13a8f291a6509d67d98b3c83d3040c700410f8a1a3cf2083c1070206043c1718459053e49bc0f482751b164a3ca0080270462263213ac35b04ea143484f8f3c84eb07a422c829f24de3dcc13a823102ae009c4cf42e381fa0ae46c980330b9e382c17186290866265461086e704e60bac7688e21095a38622e7c29b06b6053c07e85cf1c42143479e8fb9033a2c5c0c687b08b9f0a6c24a82eb1ee64f642269475162d169621c8c0a84a73b1c808410b80d65162083c10f021610dc0838103255a094c75882e31b8d094e21b850d04a6116414f873924de0f248cb81e915e90b8e01993051c15094e6c9829b08a62f02087c1031c0207a46c4410b8206043c08541e98066055a087ce1d03d2043c0ab41e988b20a7c9378b6f135a51a458a410f80660b8c6e2410b82063a5c2768dba820f041c1ad841302061574087810b086e256c0f481ad09d2142c6768e0c83d3513ca338d3c821f040c0858b731e523882085c1031c3a116414f8f731c3d041e0838103021e10dc857810b083607a437783cf20f1041e08184130aba041c12982c9835a0d74a2a425381fa3f2c6b2410f9d2e24bc74c410b996e3a1a083ce0316e637fa081c10b020606bc08385570b4a124c07e810f0592094c26dc35b207d0b262dd80271f6e4a3c98286a5089a10cc2d690371fe9094e164825313a5043e24983cd1da2136c93986e308661a8c7758ff50e2a09cc087425383f6075c0ec8f4305ee0a4c157825b1fb2094a164c1af0aae104c78f85f10012472c129843305263dc40ec81fb231625fa085c103020e169408588bd035e155c1ad8f1f0a020b2478889aa8593411c4f6410b8206041c2d2810b0592173c3068f111ac246344ea460d9abe46344e945cf821606bc2ab8f1f0012441a085c02702150b2608185a5134a07ec0ec82931bfe3dbc8844253a396041421982731ddd040e08385a50206094c95684330be6472a129c0fd0b4a041c08182c9004e00b401982531a422bec4c982050032070c84b8273174a052421c918f00ba036452942c98b76155c9479305089a10cc34f85ad1fea183416682b284a7040c08385a501fa00cc84e841328823dc46dc4103820e1694129810312b60d6c2ab82e30c521b9c7688d3b1c2e04260d68f1e8207124c2e78437221209f498286f30dde1be477886f70cda193c3418ecd0e0a1a9c17381b703720db42b4810304da0b2412783cf02121c340ad45cfa7f60b8e01993d684a716941298dff086e3c4488493050dde00cc0138ecd1a4236e44c9836d040a0f3c9138a5284a7124c1298437221209f498286ef1de2265401386830e0a0b9c17188e111c606dc0dc85690592093c0f542539b7600cc085d2f72609041e2d2810702163ef47e283ab0c52009c4d8410b89260bac7e2867316fd041e2d2893d1e56124c083810b04a610cc21c86af17d9094e2e79305004e094a083c493086e442498286f30df2009c33686a7020e094a0f4c4371e22442437c86a7188e09c413682eb04e607a474a91a91521311e14d8c471b7d3cae249913d1e5610dc88493050de61be4019866d0d4e041c6df493d8b4a124c8cc893d0216498c21986af1c05498e2e78e02927b2dcc701410b9d320bac49e89d503f607641498f7304e21a94338810b0c4946668cc8f2b227b1544249913d08663fd413989951b7e1abe17586aea27b173c89e5199886e2dcc89ed305006636fa795ce99250236ea2d2c5a51e56466489e524f886e009c9e8519986b6477c8cc942f1771492e10280190385477e0d78f36a3734abc9e75199a4e2362a8a3c009231544f62d28f2b1bf13dc62828f70a20310dc13e85690832499413650cf8b76450a795cf2b0a1a0d74790909f801a51627dcc00d24953cae07e84131e5616ec23691429ee316ec2ab85f1020a09cc7b882931ef311b42d64f7184da3e14352820d0d9e3dc2795c60b0a1a0d742ab8f21035a00346ff84371bfe34cc286827d1e560b842f185dd090e179437b4f2b84fa3bc49318eda96db1be436893ca8b4b1694706835d0a162db47be800d249e380a5b6ce0316da10dc70f4b6d8a16046c1cb86f920be2c621cbc3fb08361064243844d072e47422d2c2eb092a16945b68f2b0b9f16ec2a882eb092a467492c86f30df209cc39e86a7020a09c42f282932566173a795c4330d5d342e0c687bc96db32dc6768b6d1a0b10e421b8bf296db0bac8ce8b6d0df21a9c138829322de2c3a676c2eb19da10dc6e2829b1ee609c422686a524f23edc4ef4ced85d612548ce8b6d0df2))))) (q (q (q (ReplayFast.packedGroup 6 0x340b8873b1975109e21981ba874314046c4436f835e364441a8d8d06de10ec5cf439f85c2139c0d784e30bca0e7a1b7c1af084e001c40c8d8706de0de42598d85106a36342268d91035a346c27384e30832189c42886f90bca1a9c76d82e1073f17242f08d9486df06bc41a8d8d1032361c213844d073e10cc1b7841907421bba41ac1af1032361c2738011000e110c15d4819835e364440c81af035a346c6c28d91073e0e64213844d100a363413e836b0da21b3431586a70e1606e42b588351db6109c20f85e5035e36140d68d1b1b2209f427384e305c217846ca85c9051e202241ac5e5041a06bc273801109c610bc25988390a5214546c74805886e466a213c1ad051e06bc0d68d1b084e361c1cf83991b22361413e84e70022201441a843306d61b4436686a71dd61c2c2b48fb9035e06b468d8d8504fa139c880826d0b1a364a41ac1af1b0a06b468d827d09ce00442168801086e3632213c1af1b0a06b468d8d9104fa139c0088427085a36341478b9f087620023d6c2eb1b291cd60d7801109ce10b46c6800706f206b468d8f391f9e0f9c35bca4d045a363c10b87e50fbe10543f14427873e06bc6c281ad1a36364413e8011000e0034271836f1e7212f42219291051e36346c5880909260e8465d869d254605c21d0c433035e06b468d8d911b0a09f427186830e0a06e42b5820d0bca14a46c78515051e1ffa1cfc381035e36140d68d1b1b2209f400390091b0e0e7c40c8800873f06bc35b898d1b0a06b468d8d9104fa0e043fe8007084e36241c990091b0e0e841cf88df001a138c25e84bb09724a44258879510221ffc6c58809060e0f3c52687352246026405d87ac884f06bc0d68d1b0d6e26346c28d9104fa0e043fe8007073a109c6c346b7835e001c35b90091b0d1ade1c081af035a346c6c88d8504fa139c008883510021adc7b88fb99b1a3e6625884309ee306bc1c08d85035a346c6c8827d106a20041b0841308953dbe0ee92b48d6f06bc6c281ad1a36364413e8381106a2004271844d1ede363494d8419097612e46c786ef0d6e14a27b7c1af1b0a06b468d8d9104fa0e0441a8801000e0034271841f1ede018c0ee81b71ed21a241e4870b078a15a46c585b3079a13e42a68d8e9edf06bc6c281ad1a36364413e880109ce0044003800d09c604cc5cf80f9097a449494893030ca2362c34483cf117306e49208a4c906b06bc40c8d90884f0dd41e48426903310fc5cf4815a5fa06da342c1af1b0a06b42b38d1a884f06bc6c281ad1a36109c2b3c27b173d109e0d784eb1b26109c2dd84ff03ba159c0dd81ad1a363da433bc4491b0d109e2b381bb035e36140d68d1b000e364413e8685200e361a1c0c1ad051d06ee0d78d85035a346c0038f351b0e109c33b85671b2220d413e8381100206ec342c36d1ed21b340ee870b252613fa0ddc1af1b22001c79a8d871b0a06b468d84e700220f240dd8d8f25360f346c68d8b093610ba0ddc4e30a9a13f40dd8526884f06bc0038f351b0e00342718d89072a11342138d8d0d0a364440a83c928b2362c1e68d8f0ccf15343334815835e001c79a8d87084e36341ca844d1f2a2e7a213c393072a06bc0038f351b0e3614006846508c60ae461d842728b2206440a94011b160d8c85f4685835e36140d68d1b04fa138c21b929b279e1ce43138d8f0c560f2445c45679ec611340d781ad1a36001c2198f351b0e3614273801109c613ac6c986771b2209f421b8d8d085e119c2438c3b006a3dbc27c84fd0b66166c0ee853d036e0fc4342868b0d121b5437286a30e160e34137856706c60b842f283b50bba362c7ff84a919753dbe0d78d9109ce00442a68d8f093a365425a849b224a179c6c583cd108519de0d784eb1b2606b468d8d8509ce472c88a927d0b760c542a7827309fe077416a81b706ae1a2430886a30cee16aa7b1c1af000e10cc79a8d8709ce00442168d8d1e5710e45cf4f29835e0052777c43728313afe10b81b89d773c347cc4e87846225e2514c06b00e228a26ddc3ff24ad357e0388ca68eab00743aa4ced835e3df265bc35d243d311e1ae9194975b4eb47f647118c2e1c425bfc1af221d2dbe2aa90508d2301c4348445180e211425abc4ed1ac527c62768a8e93db121c0b9493d84e62652497c27b176d238e21c8b7a91c30d6c75f48bd8aa6141487c48bb86160bca357c5f10bb51a7e1cc94108c1b06b47b145a580de51620f4c3ab09fd055e2758d6c820f13ac4d74103820649d49878157020e491421c8bf4820f055c081810703d2043c2d29275006a115c3148f530dae121c24a89f5073a41041c683c90ce5169608381e9021e055c081927508ae223c1498f730b4a49120f4c157020607a493a803508ae18a49228f530dae10dc243849513e23aec1ce850d0d3e41020f4c157020649d408380fd03f6075c447833b056e0b4c27f8399253a10e40f441578c1a040c35785bb0aa24b6c92286a508663fd413981568c1b040c306870da61e00d422b8f53092a3832357c60d02064c3c68292448d3f0f241c683f1077d18361ae8107035e040c8ca914d24921832339c3f10a160efa306d1e71c3d173e275899c8a0313ac6c9427589d634aa083c107020613bc93a8d92820f040c08385bb0aa200d496d92450d4a10cc7fa82731176055e1368293254d041e08193232489) (ReplayFast.packedGroup 6 0x125c76c51fb892e4f628c9c06f2325479e31486aaa3cb0fc476b51b1890e3b5a8ccc29320d93aee75d8620a06b10cc81a51978a0a3fe28cac6f9005618a28c4d1ad009101368d6804ca29f188c3378ef2a27b0f24820512384f63b82888c00d1e15344613d8d1086e30dc4217510f83c63b22883c43725a544061d38376a1ef0e9c91050bf879e4bfa858c557021142be1d98f52a15748cc11750a58ab6042284fc50321c90256003800909d1022e04a808a84a700a4129436f8aae0dba84eceed0dca43da319c6330b6d423e91681db06820d5a83dc3cf20f541e632794148c07180c25a8fd8a0df0d2c1444f8d867a04b40ce48a186060bf445043ef87de12fc2924cfd9f1a33f48478e7e9f1b3d74747849719fd3d7624984911a0d1df61ae8f5c8e070ecc24cc6bf0e0612623bdc77b0efa00523dac7b30f6a0052048c0911f194146852874aa08f0c4c144503789da2372812c02f0c49401e8fd86f29fff10cc79a4ff591ca3ffc7fa88cd04f6492c46c4ff585263fd44724fff91ca0a4c1398ff5919a3a949cc4fed998a23627ecc4450e69052e168814a9f9712c48f54fb988764f72156c24305593dc60f9931c9e5b479420d4cf399e633ee67d8493092a39b267dce75092e3992679ccfb19ea12446794f199b9a32e46588491195d37367968497092a359a662c0210385330e6618dd1198a125c6e04cc39b9a12542488cc29b9b502c6664daf81e61c4246fcf19022d22e641b8dab1b5e10ec5d14837906e42ac5d44837887e10e46e6483585ae04a23abc19f01851a6634c87568ed7099c06f473b8c6a078c8d8804e8e6b155421746b78a5e420a342c17502d119de0a681288acf153425d8522884f1554223842c86df14249644045808a12c40228487035e109c226836f1b1a10743778683096a159a2bccfcd1b1d0dbe0d7804506de127c65d436f835e139c022848706de36142bc8d9505d612d48a786890acd15e624e80448ae70bac8a745678d0a01140d781ad1a3612dc2598572884f1a14022848706de06bc6c281ad1a36139c008842d1b1a12dc25984b50ace15ec7c281b90d163bb420e836f035e16ec2ca8d92873f12d48e541bb879e0ee2022c1af173e06bc2138d95035a346c6c2827b0376003427186b7078a362c1b7804505c242c48f587ff1b1e0f3433b4045808a194c35281af035a346c8dd8d84808b06bc0d68d1b1b0a09ec0dd843301f60e7c76e836f037606bc0d68d1b1b0a09ec0ba86b7008a15e42b9c1b90acf06bc0d68d1b000e0034271820d013e14a49ad4045835e109c6ca81ad1a36361413d8045001a138c35b83c51b160dbc27380070afa1ffc2f88d8f07a222e21cfc175073e00440d7800d05c2055441a4427835e06b468d8d8504f606ec21985670ca21a8c07d842704dd159e0d781ad1a3606ec1b7800d09c61adc1e28d8b073e12446c684471b0e361421980450d121b349a2836b03ba0e6427f439f837610cc1b781af1b0a06b468d8b9f04f60e7c6ca85671b0e111c6c6841b1de21bbc88888de8acf06bc1cf8d9506de06ec0d68d1b1b0a2e7c13d88090af21adc41e8433001a138c1e28d8b079a363c294820d062247bc0dc834d0d160bd4329882d01f6109e0ba88de873f0dbc0dd81af035a346c6c28b9f04f6202421984e321620b8477884451b1906ee02281af001a138c35b83c51b160dbc2738011000e0de4217857b1b0e36340dd83cd1b1e17c46ca84911ee106ee0d780070d6e0de46c384e7002210bc2b98d8c808b1adc1b781af1b0a001c022839903760de46c3856704e615d4213883d10860da41cf906e884f159c1b78575035e001c35b81bb06f2361c022800d09c60f142138d8a8acf06bc2738011037610bc6c680070d6e0de46c3800d09c60f146c5836f1b0a06b468d85810e6a0f346c785f11b2a12442b388088e6b06bc2738011037610bc6c680070d6e0de46c385739e5620e20ddc1af0d6e0dbc6c281ad1a3615dc0dd85670ffd06ee1b785770ae606bc0dd8b9e884f0f346c784f10a4506ee21981af001a138c35b83c51b160dbc6c281ad1a3609ec4048811073e11146c68491092609bc352869d0ca61a0c07d9137037101160d7836f09ce00440228d8d088a10ba022c735089a01142138418808b1bbc76681bb035e003427186b7078a362c02284911b2a1cec2098735000e0dd46c3836f09ce10cc2b990750bb6363c23592e50a4501160d78d850e6a11340d68d1b000e1adc1ba8d87001a138c1e28d8b06de157c20e883d106e1bbc1b183cf079a1a0c4288a4d1b1e15cc2bb852910d62024106827b036a1c440ee87a3012201843b5804513191cee2dd836e8e6b06bc1b783951b1213ac2dd8d928b9b12442e646b7835e139c008873b0862363425c87351b0e1adc7b8cf2b10a13d8e14882f5066e05aa46fc1af1b0a004400682e105d620d60b88cba8d6f06bc35b8d8b0e7612e439a8d8709ce0dbc25f858104e6361400884311b1a0f2427184911b2a3e9c170826f0d4a1b3c1b4836d07323d8a35bc4b9035e139c008873b086236340d68d1b07c20f8c35b473b87920dbc0d78d85035a346c2738011098212e489284bf0b0209cc39d8d8b07c20f8c6c78a4d045a085c0dc87e50fda1a241cf90248e77139c1b7857b0b020b640d78d8d089a06b439d881986120a2239dc1af0022)) (q (ReplayFast.packedGroup 6 0x19e4251858705d6378a26bc30509ce138c2ee84d703161d6428a85ef0e9a19f470d875b0e5a1ea23adc515060a171c3cc807b02fe29dc9a9826e8eb306b441288450b8e386c53682171a7d135e008800d02d2135c3cd8825108a1edc2e3815119bd135e18285150bde1d143a8872d0f521e343cc85c709ad1cb603d8a6685fb0c240218251035a139c17e83808e07139c0218251070215ec16c81ad208d199652f8a5d079a0bac53184a3145918761748a5c8bd31f6c03c83d507a21d7406f91931bd9161e0d68141196515d6374861c88ff13bc67e42bd82aa336a021c1ad051e12d425f825109860c5424081ad0aea17ec2f9804305110506516821719b1010e003800d013e138c1e2837909ce0044217834d06aa0af416a82d7059a0bd40b880430fca1e1c428883d0f4603bc03d8a1514320f345084043800e003404f81af035a3c6466180430f221e943c7876f0f2e1e6430c824f03c60c8417d872d05461992021c00706f233cc02180e3007211fc2c385e910821dfc450882502aa05022f4c07b079e0f543bb80ef17e1161e3ef807b107111fe2c3847f104e05545198a2f146249ac51b447f8022001c00680ef08721dec0aa8a30808706bc66181ad1e32001c02e80430eba1d8c3b287590eb60c0c03d81e308fd010e003837919e606bc66181ad1e3216d42c385e9104e1e043e481550086240a2f4c0ef08721dcc0f1890c8b7320e4077877e8b6b01dc03c87da8b0f285450f8497140d12060d68381090212fc26185fb0b711206188825109ce06b417ec57b05b20a2214cc4e3035a0bf4116425189c606b425c84bb0902094403a8299045a0c4417ec52304c208a2128c251096216d425e84bb0972138c006929104e606b43f583810a52148c2af8577041a47bc188834d057a0b5416b82cd05fa1e8c3d3876f0f4a35a424290510bd10bf62af84e709c6069c3c58587108621ac4378619090a0bf417982f5029e170c38185da85fb208c3e9886b034e00440d7800d09c606b47d3817110621f1478c8cc305fa0c840bf81df0c61161e2af84e3060e17bc3a5874d0c5a19f40bf814f05e63e9c3e2881f10ce48f42c285870c2621b23e2c14f035e06b40aa8dcd1986204c3e281cb1d891e2e0088007001a1e1c3c583070bde1d3433e817f029e0554179877a84a312f425c81ad0a1e09442dcc5b904591c0e381853110991c0e26484050e0535a62e185c905ea1e623f5c4bd0972299c2dcc007001a06b404c9103013d16d600881ad1fb20a3a240c1ad08920a3a14cc29909721f6c12884e3097614a42dc81ad09c6003494884bb097214a412882990fb60a8421982731cce06e434586890ca61b3c351836b051e138c25d84b90a52003494882511c7e06bc6e184bd05321e443f68307086609cc2af85770bde2fc43f5874b01f21204856862d0b69094625e8299097612e43ed84e3000e003404f84b1252206b4147857704a211146b4930f87aa0f446f64d6994c61fb428887e90fca139c27183cd07662a043ee8491150e14c42ed4299835a0a641474d5589de0d9469946799c0e16e61e78df0854335541e78d688533138c25d84b90a52001c00684bd013e12c4008867905320c247d381710b720a84421886b106201ec0aa8a328543299c03d883d054220922dcc7a30f4e1e64150c5c91c350a6633c85770abe138c25d84b90a5212f40d781ad05120af416a82d7059a16e43d387a50f1e1dbc3cb8617060a17bc12781a90e961d3c361862d247a0a8414c8d9e8b7306b414482cd05aa19e42bb855f09c612ec25c8529000e003425e809f09620c0c9878a6700f620f42dc8840a61f06bc42187d3104601ec0e68a588cf315dc128855f097612e4003800d097a027c0d6930706064c3c421886f00f64c5c1848289069a0af416b82f30f16053c2428678a62f12c425d886b0972210c22284bd09c6003494880111f4e05c44188cf302aa0f34517530f897212ec25e9307060611142bb855f09c6001c006809f09624a4400881ad0a2a20f442085b906123e9c0b888251e3217240aa8217146d16e60d68289069a0af416b877f090a16e42e185c905ea2092983c7a70a2a1e6a128c4e7000e11241bc84bf0af5035e12880d6a6070d4c1aa828c9ffb3ff47ea5111801e444297cc12b258e04c2972c19502554b8600884e8930f05ac18682f492f711947cc45af856211a4780839503b6076427b853b0b5d24c64a1897b130e09fc4984943928626f41418936928709f413d8942a427155c28492129f333e6421652d58bf61602969c555088e0aea927c35f249d021e1ad8017035a48141028c19010e4b461d58060a59735d42768d24a593221c699529987ea456a789c4371e25482668d91ff89de34ca08cc88f253204648ff51f780de482286dc09323ed148601081c121b6148427e416f802e05ba7c8c1951f2204ac963c2d102990ea61d492ea968324ac1188b40a5874e2c04052b386b233b2958c50521d541de2ad9076a55b113480552ab8d4a41a2951c3f5076d4a761fd9012a5370d6479b529387ba141c29146df89220ee21b8c00506e1108e002842306f1045e36f8116a4eb118c80552658a9a149276aced51f8e49ba931d0850225495609a90390ca203d2902c0192409493e2ad8f1ea49309f476250a586be4292920c4870375489e1e79060a43f) (q (ReplayFast.packedGroup 6 0x20442738011001a138c3fd85e104cd0af627380111c2e0c147089125063e10bc25e82bc863f3794021849d093e0a4470f8cdb05d61fea15ec0430f2a004400684e3097612c4294880900ee1fec0b882bc860b385c02184e7001a138c1829291097212ec25e84b11c1214a43ca8809092201dc2f08e1e860b010c400810d06074c8c6f942fd970609ec67542e797e609ec720407789ce138c18581810bb60ce403b4295852a09ec7274295979a09f4600425197a609f4604407785e6053c03b4181802200347b1410d800e0f9c1bc40b98756488203cc30b02e101de02187ff10220c1c2e182ef226e1b143ea874d053219f403a817e808709440d684e700860e042bd82d900f2138c1d1807909661c0c05c810d052a01dc2e487a303020bac0bb8bb2830301e42598251021a0a5403b85c910a21c0c3d180b9001a00441a4817105fa139c89283810abe335c0c0850f07ce1c3c21c8cd0830301d40d6814080ef0a54381807909660bf41a480b9021a060418f8075001a00440b884e7224a06b4416879900ee1d8417384a307c205060a08ca685cf20b40088007001a138c24b849502ee054c3da918701760f1c5f742958e0601e4259834901720034008817119be0c0c17e810d060a0e042af85eb0e9e0034008870300f212cc1a481710172337c30b8273035a011447c8de91a7e0b9c1078294863f003400881710f5221b441981550b92337a0c0c10d0e0601e425983490302171c2e2882c83030bf408683050c2e02e400680110e0601e4259834902e2010c12883810abe12042f587450e9e1d4466f818106071e640bb8bc28303139c2bd84e3035a0c9c02288f91a7e083c10b81810d86386c0f0852509e61f320c0c3270996181a086c00d00221c0c03c84b3069205c402187a7106221ac0aa810d10e2172c66f410d8086094442c8079096621ac00680110e060d240b884e7224a20c43d3815519ae105443083810af60b640d6859b20de184a05cc00d00221c0c03c84b3069205c417e84e7224a010c12883810af604343d38859106221ac181815502fe335c05c8675091610542e5867f10c221c42cd846f0c2648ec07e831f031e1efa086c70300f212cc1a4825103020434413885102aa172405c418180221c0c03c84b30692139c89287990f46172405c8a6d07c643d470a40b9801a0044381807909660d2405c410d85fa0c1403c84b309ce010c12883810af60b640d6818108ba0a241a5845f0b92171c3dd886d064a0544309817f0b36167433a885d103e19fc268810d031d117e0d684e7008609441c0857b05b2060422e828906960bf4182870300f212cc1a4882d0f6617142668153106605fc30986750b0a166c2ce86fd1052204c20a810d08ea117a251ccd50922335a22ec18100f212cc02182510702128c2e485c708ba21b2251c70300f212cc1a4804304a20e0441685c5106611768e5923a83030bf4182800d00221c0c03c84b3069205c42739125008609441c0857b05b2157c24081ad236a1d143a686fd0cfa05fc0c080ef05120d2c22e882d0f0e05440a687bb034229b4003800d266511760088007035e00340aa81530ef61ed491b811f01fa20a4263841508ea11742778dd085fb01e42598703008612043f684a305f913167bf91b48693004400683488947010c03c84e704a20e042bd82d909c606b41d1c8191aad0bf6008800d05fa1f5c1a4c3091ec50bf63f2879100220034170826782aa172405cc17119bd01e6381804309020944003800d09c60de4262809f0a520bf405c87db0fda1e443eb834900f21d741d185110fd2099c2f443a3874637c41e78de31c36381c17584a319b10e8e250930f0cf10df671483cf1c7d0d26240804301721fb43818791060e0bf43eb82510fbe1f6c2718529000e003404f84c506f2139c1c0857b05b2157c1a485c30bba46d43a5874d0db219f40bf818102a2299c07787ab0a221ddc3f49237029a047c278853100721f8c3ec87dd06fa0e8a1a4c34914cd02e617e84e30902010c2948007001a1c0c04f8251098a0de405c87a7108620c403d8a67046a12841a4c66514d908d652f83cd14c505e651f83cd148502e617e84e30902010c2948007001a1c0c04f83810abe09cc18281790f36209405c82350bde299c70d874f034e0c1430b81ad008a34e46f1820f05d20a5636181e1052a4ad211ac0b905fa05e441287030f3609cc12880430702157c003800d0902027c2718529098a121c26b83050c2e139c2bd8011035a144c41f82350b6a085c3b18d2f1a7e1dac1758ca70b7605a40cb8612846b2094536861d0f36069c008800d035a011451d8a5d04220bac0a0817f02d219f491d83490b3a0a5440b40b985fa05e441287030f3609cc12880430702157c003800d0902027c2718529098a121c26b830509ce15ec2e184a5236a1d143a686950cfa02e4289883f049605fc0c081510b721edc8999187102e028c279853306421f1c3f7824f0469092e0d685b5042e1d8c022912f09de00e469985311d0d02e62c381510f6e461c0518a670b6a1d8c05c87ef04960c8c11a417989c612040218529000e0034381809f04a213141bc851502f2128433c8a6682f30e042af851504e609440218703000e0034240809f09c614a4262848705fa135c30283791c361d643cc807b14ee05e4137475994ce) (ReplayFast.packedGroup 6 0x13bc746407789de321a021cf6d037100467c681a0800f001c00684e3035a055402184b9097612f494880110302027c2948077046a210c3f6807b148e089c0bc407789c6010c25d84b9002206042948007001a12f404f929100ee05540d6879b0f224c1c6a48a4705421124133423589c6010c25d84b9002206042948007001a12f404f92910962055427381ad046a097c69a8d391a760f442f391391a7e144c2ed824b107d099e6bc827f172d097e02181ad046a112422284e3097612e400881810a520034948843302aa011469a8d371a7234c41e88d54846b05540d68007001a010c25c84bd0022060404f8a3a844f001c0068043097212f40088181013e05540d684490745004602184bb0962055427384e3035a1784113823504be004424b8d2f289e20b2008c011008612c47ec84e3001a4a44133425f8022010c25882271fb2139c27184bb0bc201dc0aa81ad1a9a2e7413f8d80846b004402184b1044e3f6400684bd02e201dc0aa81ad195232d413f8b708303138c02184bd097612e4258807709ce09dc18581810a1e148c14c85c30bb601d419c82f3029e08d4298825f0f3a1e9c3cd83b309920c04380425f846a010c25d84b900ee0bfc0bf867b0cfa1ba43a686c5108621341d9840507ad08d602184bd097612c403b886b0f460c0489a422789c600340219291097a12ec258815509ce00440d681710bc2089c41682bd1a5e0bac653404382aa139c0088007001a138c0d68043097e12d42618379078a10bc11a831f10a20c143ef8319070217dc12f822c8703004400681ad07010c1602184bf035a055400383790022130c27384b5085e08d418f88390f3e0034106807b013e0e8a11ac4e70022010c25a842f09c6003425f83c5000e0de42618155035a17cc18285ff04be060411681711e321e8c41e87e5105a01ec11a85871e4e386a1d1ca4900ee05540d68a0904fe28f2133c07702aa06b46a28d6b04fe2e4a021c4e70086160403b8155035a34bc69d810d84fe2e2a03bc1550086001c00684e3035a043403b84c1096e12f43ff8379078a34c41e68d3480ef0e8c08680431022055427381ad00ee16044008d3b1716179c21d83c71a7e34dc8338d3080ef0e8c02184b100ee099a1e3c3a302aa010c27381ad086610fc2c08d3a8747055402184e70022001c00684e3035a12fc25a84bb09860de41e28809085e200418f85f30bfe0e0678c818102e10c7e5c78d531ae610fc5ca42bd835a3534a278cb880ef010c25e8795097212c440884e3057a143c03b8528857b010c25e879509721ffc0aa8007001a06b413b87d5013e145403d8a4684ef001c00681ad045a0c2c15e422789ce004400684e3035a05c42f08f1882ab055413b82270a1e010c003800d09c606b425f84b50976097c3ff83c506f208b43ea821704690556022827702aa089c287804309ce004400381ad10220c7c3ff84b3224a130425c82670b02200417083810ac20c9440783e91e6a13dc11687c10faa078c10b900f120d0e06708932304de37cc34e83e90d063afc534431f808609dc40882270a1e139c00381ad0a22145440687d504c208ac18b830b04ce12c479c858110020e0499183630ffa13c44078561063e38421c0cdf30bce0c9424e8df684ef11741e383a302aa09ec13b827d044e010c273935d0b0211242228433097a2ed45dd83cd24d6510442183810f3511761d1815504f6089c28784bf04be117450643a382aa09ec00684e3074612fc25a83c517710e8e0aa827b0086139c00684e317724a441d143c782aa010c27384b9074716049ae4381898a05f20aac00d09c60e8c0aa8381097e0f1a0aac4a3074600342718155078f12d41e28dde82ab010c3ff82270a1e139c00381ad1022144428a880d0faa09841158317061605542588f390b0220046ed8de5087e2eca1d1c2270a1e010c1d184a30ffe0f1c1e887d514ba145412f88108947010c2738011224a12fc25c8de10b0220046f2848b88762eca240c2610a810f1e0d6850f045a010c27380070ffe097c1e688110a222034130822b062e0c2c0aa84b11e7216044008bc51c5610ec2f38e27093a38ba0aac7fb0f2a20442738011001a138c40481710bc205542e48cee8747089c1e383a308ba297222fc283141d1176287821707a244e21d1c3c7044e143c02183a304bf001c00681ad0986027c04c831904bd0f1e02184e7097e12e45d98581050637921c0cbb30506010c273800d09c637947548dde857b026412fc25f0455089e1c084b1097a12ec25c84e3001a4a44219810d0086139c00882bd0a4614a413083c704f609f49ae8bb90afa11242228bb51776089c14c807508ba124c2488b75178605c42df82f088bb1e8c388886a844f0044006830b044e05c45068b75079e4b621e3c3810976043402183a397660a0c6f2804509da04146f34381821a0af4182935d1bca0a0c5d943058086139c96a42bda682378a086c043060a20042738011000e043415e85810bf617cc25f85ff177a180c1bc8e0f087237c2086c043060a20042738011000e043421782bb093a127c14887fb069210fc5ba8bc305d62eca1a4cddb1bee0bac668410d80860c144008325021a383c21d8bbc864b3bbc6f7843b17690c160218007001a138c25c84bb097a12c43ff879504ce01dc3ea8529013e1cb2133c8090f2a)))) (q (q (ReplayFast.packedGroup 6 0x48405f88d8824b09cc6624121824207640d481a70526239413d8ea501e904860ee81a900fa23ac38088e703560224460802b009218e4328939904f6239205fc021231502c60358266815b04b489885ac80fb1c0447383a700fa234c0d481ab034a02fc4608027015a0e541c9844d07e2044c32d86571e1a18d402481dd03b2075c0a58233017a02c443a80c1118d02b646e807d11a602fc46080270e02239c0d481ab034a02b41bb88d903c6012431c865d24c502b605f88c100fa234c8428433004e06a40d280ac817f1c0430e88e6815b27a4089407d8e02239c30e88e5119a1c0447381a9034e06ac460807d0c7219449cc920104e609ec21988d9198a0ddc771874900b6130436c407d80fa233438088e7035206ac1d380bf0092077409080ad0ca223749cc81e304e63fb205fc07d01ca235401288c7072a0e4c22683fd017e23ba090c07d03ba02b446e80290c4502b6092839480fb1c04473900b0e02239c30e844d0242049c03e88d5017e23bc00380ad02b7000ca2c407d8242049c46688c1032a231c03e8677118200940d481ab02b6187c46286370e3601240f188d88243233422681210e02239c1ac81a9034e0694440877102520a4c33587211e2a23140ad88c71ec2008446c88e504f6411c441472d80e25162390c1a503521dc446688d511ca1c044738fad1ee623d481788f88cd706a40d282cd059e220c4728cc504f62362056c8c10e02239c1ac8015015a113405f88ef06fe231c0ad806b1189056e460870111ce06947d48666817f069c0d28493200e1c52056c70111ce0d6400a8131015a23140ad88c7017e3c020adc1a90356069401286670c3e0fc431b83910732012a056c1a703560694033806b118e23bc012849302b619ac77e8fbf015919de38088e706b206a40d5804511ba3d840ec88c703ba00948c4412191ca1c044738359034a1c84396874508d2048447b867700363ca400a88dd053a1ec233bc74508d223dc090867705b6076481b47458e8a04c2396c72100061cb43a2cff5258d1cb6466870111ce04c4226872d086611f2396c1a9034e408c07b47218e021c84473407d8e02239c00d8021003e230446c88c5004a01f2390c11f201501f638088e70352069c0d5861f0c42000431b863f0c9e01f49cc9201036610cc024901511811c760d481ab00560e74388d1ad00951c3e27788dc8e03233438788eb0e0219549ab470f8e1e233421c87010ca21b34866470f889a233421c90230e011c0e30f8f3102251c0621c92008dfb18d432b46e9a2da08ba36cd0db10e51b16234940c8d87063444d433386660cf40b4469d835a3cda34cc35d1ebd1a560ff81c08d03156c1af8f0a8cff07fc1ab467d856e0d2c146467b89d6384a33ccdfd1bf237ec6698dff1e2237aa044c1fb011119d686b84af00de03049714667804a033c9aa861e8ccb062c2268130882b0e3420a83ba8cc70014330c4631f310bfe258842c858b09ec72484391c5505f607682ff058a198c0be461da01e12e47c14607886e201413e836b279e1b34353870b04da16362c685688bef06b48a384e88be713bc6fe411984f64a7a06fc3df232502d6136936b282902260eb8359075a006c347811900c23ca405a808901bd17be1e790168bd30d2c1a982488b9f04dc47045cb9f6e4aaa2e4c4c102d5171e1ea9160817b02f493d45c584ae082c1a682488b730f3c1db45b58292018a2cec50d0aa643e22cdc68b036d161e1ea821725ad0e060b5838102e115861ea82171eb115266ae827d1d1514a61ed86908a4f149c64884651d09149e231846718fd147e948842e894f129c2174515868a067a0c7c6610cfe063a289c265059e0d5a288c60b0a1214fa11bcf070d3208da06fc25901bd13e62aa905489af0d0c30944d584f609fc65a419188860dcc1cc84d51dc6001c1ac83f1071e3f3c1bc90550006006c26f855b0aaa15641e284710806028c26b84f90a2214d429d80bd0182091c1d18191062e3d540c382f483230a4466a81911a0e13bc66643a38a4647b42934191845a050428981910a2a331c2778d008323229443d88950746064228aca2d07a2229c45445139156228c2e588ac8a230e3c238840309f2144489780e30a7e0d3c3094511871e0fc4061811f032a48ec906853f0a8e13d466a8cd3028208b4289851119b5144e4ba8d1710fa28da288c141145a14442778cc68a230f4439185e72216147a27cd02d22de091407181270185135e226814f09ae40b48b7824501c647e406144d789ae13bc91a802b0b9d138e175926889af135c8aa86a909c61b9c7c98e991aca276474d827d0052139e14e8fde89c71a9c85189d7126242b226bcdb5174a36645298dbf02ee0bac24b8f9322e6057226ad04d085513361e084cb80060de2262cee920064722251c5030ccd1176888945881af152439080d6882313f427c825707af0b741ab40ef81da03bc40143c788f60d8c7994375800a0dd21d1c71d0d01064e26a819287030cdc0d143179ea23d82186c01700ce3e8418b8098860b0c3496040d78822035a15ecd331bfa085c53042a18042075c0ec8cc503820cec85b42998a9a3dda13bcf3923e9099e285825f87be45fa125c98f133609f44bb423598c61154633422798da30dc13e8c9e83030a7c14d899c82f313bc4bf41559882312c22a8c4480f7) (ReplayFast.packedGroup 6 0x11742ea83e10a45219e1fd829906ba5164a06800d0b4243ba240cf3b090208ba430c5bd041248ca0f6c1ed03de0d5a3aac1ed03de1d5442ec28706ad17ae1d38fb0861b0364186451d879a1472204c4090bd50f5e12e83d690b300640e0441789263eec20b4851a32612cc8fb484d9a8a32bc6b38103185d1bae37584ef13e11bae52d84eb14a51b0608e80c28c6728a4521462d886e1baa30cc02f006e27fa2f6c43b203d16de03880e9227d0d1e0038f36864315a4180c321058618ca163c61707961b0435f862d0e8e0c042db8347058e17b42b543018ad2159418085ec8c2f185c30c856486c710541b19296908b45dc9a24843802e1a62420c4390926452a41fc6210c521b1c0cfc6d12195047e08f819e907b0d6c79f483989be40ec2de8f7890670aa486342f98a060be2418c169096e05ca1c8c39907e20e420a5c18d026a052c81c469385d6179c24b8692905b00948f448239046207e019881e9047208c55e80291225208e017802d104520a68798fb5204d209e4138e4d092e38f2413c493092a3912412c0252691208e012894c903f00b4013891890330094a074817853e49ba409c44d204d204667b80e518ed1c163828568901f1dfc0ec480d84f63b749a24809a2de3ecc14981dd1a21200698a93ba8fff0f4493947fd89264eea3fdc4911dad1fbe79680fa8fdb13b46ac47eb85263f7a3f4c43b01691f960168fde8fc70f2496c47df807a32523eec3cd20ea0da421983990a2d19fe003835b1f8516fe2a784fa840716fc101867e82470cf409147db84aa096497747d9856204c23ebc5bb065f0ebc27f4237865e08da2dac01b0b691f567e5822885830b049124711804e1c423cec55f0f3919f6166867c8fa703947c8473b80521cea3e6c5030acd024e21d80928f930d748a641ad86ba06b227cc44709f107c600d81f0894f156c25347c781ca4b923e2c01325c11f0607390728cc71564331407d80fa23ca042c08511d51efe2a98d0e8bb3142c2ec47bb8b7615442bd831524f916fe14385fd020907e60fc85bf09f515b6274856d0a451c4609a87108f6f00143ac47b588da16c2065c00b048a032a3d9c4eb1b611ec610b90108f570f443d4c4911db11e9e1a0833b02511e962778dea8d7713bc35d47a3842e2c4a3cfc39d01ad0b1614182c48f3b1d2421d843f1c4d1e6e13e91068f330a6c14e93968eef1e2c71b8eff1a851c862fa861488bf0ffc22842cb8eee1c8422f8a3c827b0b2c09e47979c72115c725415582aa1e5c6de84571b9d1e5e22c845b1b6d08d614e82a304691e5603b8c4a8d73326414e8c6685db0bb435c478b8f1609ec13e8be88f17510c5c8469b84f62f02334c4571c01183e13d8bba88c3118434d44ad86860cd42ee42618f162bfa114c5f10aa615ec11484ad0f220c4416c8668845315342a985f1095a15ec16c87910a0a148c11482210966355c19c86ae845309843c884ad0be2141429183ed0be21414291831104520d3c45d8d5684c312b43c883110aa617c42bd82d90a0a0984291860f23de004c007822109820ce41a281688c1f12cc35742618a0a17c42a9826105e2183c1ab47918a0a17c4932478f99821e362758cca8f172b3c57b8abd02062be2334d0dd051104f691184850cd204f228bd1cb0a2e44523c3c46307211e067e8826e882b18a436b86e7082a4a5a3bfc2af05520d5a3bdc01711c11dde390827f04fa2822218c55908611dce24a8bab233919ae3358697012744647a340658d1e0eb4902924b040a024c032814985ae05220d6c06b003a06b45f580148ee30f34789476f80ce03643ab4765835e0d6c02c80148ec74c447ab90f28ec309847a14521840a0eb4290475d805618923adc3db06f11d661d390088e9f17c4292474d818a4bd4063474b86be15648774081842e0f4404044cf899e2dac63c8439192d133e2678b67087e31d2267c43b086e2d821e3c4cf078d185617785dc81770d6c1ae80bb08050f1e30a8f40864b10341e34303864a0c0c708474997962f3c21b8bc48e8b2e545fd827d17951c86524936314f11c7625f91ca8e1f06b434047038caa1ca2022c4ef008a13a2380c02f123509962dd911509fe099410540bd81c202f413181d68d5f154c28286ae8db312c41df46c3888e1cd233bc94f005a246a335c43b05061bda32dc3cd1da60ee232bc5e70d8518e61dd85638dc61b9c33786a316f90dde25b809886e3179477586a30a12155c305836f0bba121c17085630835099e1d383ab1345069e073897a81ef03dc042900b11d50486223855506e60dc479a40f781ee2304090808511d63fd403e88f308ca234c019802d11ba45bc4634121810a23ac03e88f308ca069c46940f7810a23ac03e88f308ca234c22680270241021604288c11fea03da042c0850e3a239a0d4c39d00560e341dd844d090e0dac219842a834f1134090414b8cba044a090c1a9034a1c0a07bc88f0e1d0216042900f00fa110c4794085918200ac0d481a7010a10cc466921901ed021603e88f3010a234c89d814a810b00ac0428399035206ac3884085805601f447981a9034a0ddc79a837311b2001400f83c9119a23140428113089a116c216855911ed02160d481a70356196c32b863f0c6a193c042804903664e6203ec07d11d61c3c09088cc829713ac47b412784fa3f7a090c70111ce)) (q (ReplayFast.packedGroup 6 0x135626a8fde95f3001c8174ad9800e41da567c59120b24852529c007232d29268c0920c948f1b3c521c1dd041a1a7e2c8869f05f128fe1e692a2833f001c1af819e947b01646734a3789de33fa51ac46511d528ce66b81a7182128c6003903e89b7001c26d45a38b464832517c433045128a686b8128944304b40ee928493e307cc4f84a09a0f21bba503c5bb0aa2282417b81f5140e11243dd4a11800e3f0a504d01303ae14d48e44a078efe0d5c44881da93e3075c2a88f430a5e240a4f4c27324f9261e003855106b643ba4bdc54d1e8525be0fd83ab0b2125360da8931841a0be22cdc43704fa4bb42cd4919a0d648ca3b5c1990185099613e88dc816f001c1ac85510b763df413284ff059e46ba043c019040a08c4043908d25a202dc3b5462d873a18b2481c0071ef51a36346915091ab16ec46a8ad691f3039c89d84b1086123de80784b90d1d13de27b85a891eb0f8c2598b6e8faf46340f980bf0fad23ce14990c691df1eec144927c91d7155407382ff1d79239e010875891b309fc46c48e58a6a13ea46ec1e305364ad246cc43f016923562d6833f21320aca469c5590cc114e6003823124f2456421285391ef5233621988c7890e10aa462c00706ba490a24ec49d1fb1210e003884288571194073842a91830a7414d8c90917f454c456d2390b5122ae13d92cc91532c043338a58914f261c0b948a586120bd2451c4ef0eed2286144857e913713bc669489584f62f0a449c27b16e9220e56883f519a9220627785a490fb13bc6a1487b89de2f1a008c0110255147e2ac851e835f06bc0cf48779bc62da466c4875807a04dc02c8e4690e30fd491a486f879210cc1dc8f0f1e891a4e13e869290d7402c809874d889a0fc48ad472d844a0be2071c46501c51bf60a6814705a21a622f2c5e50a451b66175826e8d8b4a4c25a91f48d33039c77d44cd893606442664681800e1a021c7c38f10e2126c0c8438f871e137c221904e8cb303a40474263a7ea05c2071c0e725f1023e25984b908550146131808f00a2038a319cbed16f60bac5e345ff97ce2fb42f38be88b4b37749e28cd28b074c0c188822e87c7111c2aa842887830a6c05a438f87820f6c1c7844306e50f061ed8443093613321dfc06f09360f041f1912501d20efa240c01d0d311176260838088a3110c7e7441f822a1bf48ae4121874e04821fdc11504f619621dfc74d01c6434c1a790b8872f001c79e4259800e493a0cfc55521dd014e7b0806d1f1e031412c805282b744ec233843320fa10c20a9c6e7033d050621d827f0ded042e91c87b4801b169428583fb02b60e5c0a983bf072651643628f0102160e640388451089a117427a823109024a74396800d028212548d38f530dde3b342b0841f120e00944fc4561962600944d5441f87aa0da20a0c9b11a7e29b458c93bf1c35003628583fb02b60efc085845d07261b1422884f5072e1204a2c8071028208c41ae85a528c6054c3b586d909e20034274929d0e5a08b42a38399076215842c18cb3083e18ca2c1c583146a13b45154583883e2b644b78cc7019e078c43b456188260ab40eb81a110de15742ff858304e628b4653856119b11cb66688f01089a0e4c6fb849516163d4c0128266877f042c396886b02a60e5c1fd850b0b4a50342268393073221d443d83bf079221f40168b1915a23bd48d3487d87f6054c435940d0a160e4c1cc88750b4a21ec89e83be90f711342438f53005a2b440818b0890eb0fec1cb850b02a6104c435940d249a0e4c1cc800d089a0d746088a2118be12548d390e90dde316c766836907aa316490e846e90d74a7462885a5161600b40a983971bee1cb4668849527825032383c4ed18f51b8620e86e10229168e2d191808b4313b4599415388ba054ca2c83fb072601ac0ad850b0b4213d4240c1c122da12022d0d459281a0fec006850b06ba14f422885a109d1107e1ea870682a751640a9841f07f601ac2d2845d046221ac70783d514c921ce2768b4e8e0f43fc1b444a789da392a228c39707f6142c2a084d70a79107e24d841f07f6142c38385a5077e0f241c9839908a24f7c56844518b4a0e5c28583fb083e518c1df83c907260e64228920b06d24f7c82086d1004e1a9c25382eb20d22c5a253c37b168111469ef8b08883f107c1fd8f4b0a161c1c1cb946307260e6424d83bf0e6a0f2460883690da21a9c6278c5f05d609bc62d827f16bd054e2538451083e4a7424d83fb1e96142c3838c15072e31f4a3185a5077e1cd40ce829106920f8463c8c770bce130425f889b1126054c45f44a788ba129a20fc3fb0a16503420f84b9077d129e228929d07f6142c253887189360efa253d40d08c603f42d2850b07f61c1c0ce839728c612cc25c8735097e0d2425346579e4a3342253cdf7094e2cbc73c89511c51129e58582911be6195c66844a189da39ca228d29d1bdd0e5e003835d207e16941fd946308a24a7436c84a704620c0c1cb8df31bde2ed46688b0b1346376c13f882c872f4a74a3186d9094e0c0c2d2850b07f650341c984a1077e0f24118844d07320d9c39c86d10d9a2c44775839690df08f48af83568d2b1a541ab486d804a3d32435c9a91c1e2c4453293bd1a6d219e0f181b68f4727e43d18ae0872f0e5c7f589a88db30fec28584b90db111761fd850b224e0a642a6886709ae) (q (ReplayFast.packedGroup 6 0x124499a40f795ba13ac569408b99aa245465388830a86022c44d8c1119be25246698ccf01ee115c87092990df22b44353916f0526224a07bccd719a600d466f88d701ee0224240896516ea4d7466d874b19b249a499c92551d920b941748217042205fc0f386309293337c4a484910bd62ddc5684949a4ea335a17ec27d05f924560458d150a85220e44d854311f2022c66a8cd71a2a337c2488883122a02244b24915a866334c0158ed6910750cc66991f11105150e2a18cdc9127224c13645438a86022c44d8ccf182225c414f8089201625942268fe916e9150e66e8971122a150c66a808b10d6337a48ac08b19ae119480548978a9a13122a1c96f19ba150c0458ccf15f2336c44b8c1108b20a7c7d68b74912f329c2a1889b01162be466d8b75201640ec1d3844d0b8246dc414454399ae2b6404541af8a1231e2045ccd10a8606bc045889b122a47c4122889722b200d44a44915922a2aec44bc2f7205a2e043bf889706ad245698e922b20760ab412b81fb06ae2e04015803112292e063149297086610dc3dd8cda930f00c43fd4543835e33545c38987170234042a18d06970333544c3889b035e2e040454987913606bc0458b87130e329a5bbc02d12b9261e20984af19aa261c7ae829119c616944178cab199a340a4c3c98716ed2e5637381ba970f06bc045889b19aa2e1c5ca4c0d8da21c643ee4b9599a62e062d78c1128f62b4401686291f5650bc1e68b80970f022c6698a2d8aae0d6c64c49758aae3262045c8e301150e1e1c390e091c713ac66e423b847640aa2fec031082917be1ce84148117329c0458cd28a87238c935408b81163342292c02512b90b8e13e8824811706bc5ca808b19be3354a438cd88117337466a8b95035e104c44d854301160b8c292849115a251ac6084525984633bc4ba8459053e3fa45c3408b99aa104c01e835b20761534816850319660ab42ae83570bfa148c29283c9041a022c82d868b036a184c0ee82990b220fc41cc85ef14592eae10b8f5a972b06bc44d835b199e3a9c5188cda96ef333c7538cda835f335c6688b77113606bc66a8b950ab20d7c6538bab199d252601589489757337ca3f827b255e1b4438c8729196633643ee91bd19b52e560d78cd511f22e542ac835f182200d441f8cb319b12e564698cd296ef2da40d74b7184fa4d2255dc03500622aea5b4c35f068d28ce2199412835f06bc4b7c97119b909ae34586a504d606da0d7ccd7035e33720f4c1fb03d106be0d78cd08a73009493441af91362da465381af19aa14e46678cdf19b2336c2f3827d12ce10fc5ba453999aa155466c8a33079a04dc7ec853920e225923f2c29f0fc906be653889b035e25ba56dc3c905f123361b588cd077525be66d8ccf04fa25bc2a1896515a200943008fe1182106be1ad81ae92e313ac6694601a05a140c2a6903b055a039c2328357011e1804291496d86be06ba4b3d075223a15aa4a1c559107d226e05b8cba89ab0d645f54215842e094a05bc215240602dc2778d1509aa226c669493d8052443a44dccd521ee18743a6889b12da124430e893d1286259c4ca894892db18746758971183e0bf446e493d8052078c887880104fa2dda44dccef184625d41328d1889ab32a465690f70e9a3034019829b09aa2dc2437d00f10de1a3a05bc215240613bc44d8cb119fe43dc30e83a7183625b405b8d1304ca339a44dd27519a51d3630e83a7016d12062ac8447239612fc25a9054842b085466842ff84621d3493c421585fe12049018ca719aa24f45d5889b042a124456d8b950ee230725d5cc15175612442778ce30b4a340c655c27d086e3bc260ac35b042a124456d8cb31166336c21b91791e8a0fc437c8231104618a256dd12d24420fc41cc924707761b743738ecd220a50c456d421599de346413e8995184611a493c82150b3524f620984af19aa305444d8cd519be14dc60e926b086649f4667893d1821307643b8ce91842307229bc551120644b4234853715ad30562a88291182a12444c384ef0b4a20bc6594c1589de341c5b3c35b196525a637a8f4485ff480c17f8cf5195633844b48b6696f309ec13649698ab2069c2318c1524f20a6c4b481e31a222de251bc13711a50bfe66b8a372406226c2ac82ff19b12eae2778d06946f480c5d58d170e9628da68bc98719ae333c66d855908c609f4519927911ba25925d5c74b196112065d5889a800f001c2404053800e014a2b6c0070ad91dee003877a8e97001c3a545cf800e173a18bc007062d1f2600387c88117001c045416f800e05ba68ac00725351df6003877c9a1f001c84848e1800e23821bfc00706fd33f60038f20996f001c65b4c47800e311a67bc00724213336003921c9973001c8e64cb3800e43ba657c0071f2d32660038f1e992b001c7b24c91800e3d2263cc0071ff131de0038f149803001c7b04bfb800e3dd2392c0070e492fae0038f7c8d63001c3584bcf800e3c6a35ec0070d790056003801489d3001c2744bab96de480a5cacd1524ee307a5c7cb7d1707073c0e992b496fb3b240e68fde96f73a747ee4b6f800e0d6c79b4b6b8052426a5b4c68119ad0bfe231813705fe482a47cc46711f12d9e2778cf090e300c44384b6180061d625a7c27b221d1e66242879896830f243474121874e111c09084b306e52c06003835921dd) (ReplayFast.packedGroup 6 0x1a2c6fc85051bd604e4884854d03ba37fc0da820d0e9d04e66f591090b2237fc1cc81388107020c2078281087a2ce45a582150c3a249210ac215140510f6140840f01060ed423d843c89033b1c8e2447b86b21874707847b14ea243449e827d14622a6a23dc21708f60f4465589a888f7094c4ed443d95163a2410b802f1c663b1413d8be48503103c04183b5050211ec1da861d074e10f40148fbd124510f63118eeb087a123c500443d8c463bac31286a50d1610f223dcb3713fe2cec1e892a50dba18f47618aae8503103c04183b508f600bc3118eeb0c4a1a943458359087a123c1a38280887b18741ac8a31091e0d1c21e87b1143911ee2078083076a00bc31286a506b2071c57c847b09020d1c37544818ffe0d1c71a8e93250e3a4223dca891d0238c42408e82881f020c207847b091a21ca23dc40f010611ec0178a8b1c66000432784dd0a9224f447b89d089bb08a4219912317c9103e04183b5081e13740e58519874e3ef20e5c48d03951376207808306b20d1c94444c988661f8a207c083076a11ec207448fa55a1c52246c55714a511ee2828359072e33f444b443d936e277c94389e0881f0d64207802f0c463bac81286a50a0a0d6467e93050866403c11486310ffa2f1c943827d127a275a207d02501e90b161a386a881eb1a942828cfd1d0a38c49438edf1d060b843ea4083876a020c07a82c5150239945968e6f005e000431e8ec317b10b161628a7f14fa27f4204c02f27f50b161628b2b165e0f4495286dd0c7a3b0c55642c5805e188c3148eeb0dce0b146f684930ffe38a426d840904fa39da204c41d089a49e449e89c8858b396472e849307a20ee207ac0830a0a03d472d8b2d06b600bc33f8e711c4e09f47ef829d19fa39ca07ac083076a03d453f8a7d13fa40941ad802f0d4a284c1a38a8314de4a1c54240f5810603d4594835b0a0a33f42d040f581060ed401782c527f603d2203c4ed1cf503d681286a5005e38945eb80010c9e05dc13d80f5132a3f7c856813318e60a4c8b58e6a858b00bc3118eeb1cb24c1421982291cbe1ff45ea428189da2a5a0e5c4ed168d05ee1ad8396810718641ad83b502f600bc0e58ab314062d0ca118b4d0502020c5088b4a8503508c5a68433050208a45a58ec30c8606ea140c48f28462d341e788c91196170c219843d04522d2c76182170c7e190431e86870e2e1b740dc851b0a3a1c8c1408408839700bc1da82c513f628044fb827b0926475437786f90d061a9c0e542c5805e0b1424983cf2382124c8c18ab7229610cc1148ab52806196a162c02f163e2ac413d84391dc2194432986890d4a072e0db81ab839609b20bdc619076a189400086290d163b34246817b142e29d4549827b268a3b140ee820d15461a7c54c417b876a18a437380010c7a189438b85c31c0a0f3c830904108f606ac28787231d86085c9bf896f0772146420384c911a214740bd855f21c506ae1da8e050c521b9c0dd83b51c0a0f3c83084332082000431e848f0c2e05dca11807f0356103c16283a58452383a162c47b12020b1426e86db0749185e5fc8bcb04521d145be448d876a18a437386231dd61864246861722123b443f791d51107286c33f8a188c2f188c77586170c463bac000864f0c7a28544678883042e0f547608bb8942b341420d488397e2220c71f48cfa03a08a23f7c6291729185e8ea8a14891b0ed43118eeb0002193c31286a50926123450a8a73087209ec3f7448d891a124c3118eeb00023b3432786250e4e1a941ad8a2f06da0dac9ba840d17c6185c33f8cde8c2f4de47828617119e2f2423b8103250e118266fcbf305ce3b825f1cbf122460df2517c439086e28c45f943a5a21e0e92509c229108310cc9824619876a284c0178619166e2ce455783cf1081284e1da80010c7a193c5098be319be2a2c73f8ec328460f3c7448a2f1d15337e249843915123b8413d8e3097c72f8c2498be4942718a437386231dd6337c5098be784f62df2509cbe317ca284c8848ed1079e2fa45f38a2f945e418266fccdf005e186459b8b39155e0f3c8e04cdf9c6229c47198bc7079e4caa66cc29b24dd32c62778d5c995b13bc6fd4cab842e4b0c3d84ca989de38ca093c29d024d30ae00f8f389847143446b4c1f807a30aa60ec1950b91306e286835d072d30569748f94972f003466943b589de0ed45c04b87972e10cc114831e970300346994b77805e245a573c00d15cd2526518894896eb0d340d04add89d638b2569c4ed162d2aee6f193bd134125c6219900e876b13bc1da496f942e1d149c18bf89293378470992871c212456014802f123d226e2768df4876b00341da470180521c022ecc27d1279150e0148920876b17641ae850d072e0ed46ff850d0a86226c48a8deb04fa445c49e89a4922b037c711489b8a1a150c035889a8a87150c6f588d7803e0f7c79c92168a8701ac01e86ab0c5200a42a145d9988e0d7428683970bb20af46ff8ddd1f0e0a74700489b886e36ea2ecc35d1932226c037854d07fe176244dc35d0a1a0e5c1da88d707920f746f591551bfe10dc44d92be91af15341d18cf691371a9ca189287167d224e01489c2910710e4891463189da3a5a2a1c02f10862482240c27d27050ed665b8375801a37ea176c399076a0f241ba42e585f60bb209cc1390451084600d801482ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc5a03ec68100f9074e1a38c8680fb13bc03e81e106b217ac0e9449d874e0d640368195094a10f62e48317097a0dca0e9c4ed03a50dde27589be83bf00a46644053832a014a0d5c60b241901f60d5807d06ee13bc21e81df17ca0d6c0f180291d9228c43a2443d850224fa1bbcde100fb06ac03e837709de268c0ef8bd506b613b41a38bde86ef06ac03e84ef136600a40f18bc51c460d6c312868b21e628c4715407d89de06ac03e837705020d6c49a81e30b3628c45df4377934a2edc0efc02917cd01f603e81ab1bba0d6c4d08bb303c610e40ef8de3079a3da41418a311bc9077e2828cfd276d06ae27781e1035651946fd41ab80fa07840d581e106ee077c140c1cf17cd077e6ee877b14b906ae0d58ddb1bd610f413d83ab132a3144910889a83570f3c0ef843920c20db436586d10d8e1a9c140827b03564c6a140cddd0ea608c20efd465176d01f614083b50b86053c03e8ded1bbe381447881df17710dde5db877b14190a0634084ef03c20a041bb85eb1bf50dde277837688f718a43688ec514863b221bbc6790e7612742ad8f9908c609643e086f706ee226c23d8029127a20fc14a447b929e00cc23d473b8cf21bdc1408def03c20d6c1408a31135200a47d88399000224f439d87448e9f20fc6fe46f783c2519433cc2810bcb1a046fd45a18c521b9c1e7906303750dde1da82811bf238142ad8376881f3e8c2938c8b248e3a821bbcf9908c62d6a140c281076a022c1bb840f0b4213bc2f246319c3a17644d745e58bca105e01484168bcb0d649478625089a1a9480581d30b0a4a1c31845a195f20dda20bc3970a322692207c37709de07841da85eb1bf10dde277837705020ed404581e10273142409c84171bd637cca32840e882f124c2d08fa328ca3ec42268399251e201420b45a1882637fc33c827d086e460c2a686f70792179209cc5090926154c4818deb0272153411485f10b4104e66f581391bfa1b74766871309da1f747004417805226b21bbc4ef076a07846f68df906b63e8c7d88a31089a0e64682919a850313bc1da808b03c20a041ac8377068e14648aa43778bd638c2140c74f09260ddc7118bc506b6100451882311c560a044d943778a12124c3b09441229613b41e78377154226d44dd8a2d137d0dde2498377082d1d8620984390e9205ec5e343778ef62f1c21c914b07920dda20bca0f14e210e420b474f97924fbc71246db847e0d5a354c0290d51105e1d59279089a105a354c03312ad0dde033801701b232e41bb8099097a214a103c2070ec11a1e01493fa8b4310cc97985228503078c40041e183c20ed4041808b0502039407485a116422acc3a18ac88b4307841da808301160a040728005007a1684343875909de3c0c3a18aae8d0f2ab43a18ac28b4300f40028b1b0eb2168230cc4ef22a9185e5da874318a1181e1a389d6852f0d1c742428189de0a5c0f08359050213b4303861d06b20d1c4948a310bb22d52303c347167d10360e68ec883a70d1c70041cf83a6073c6884297852e0784585840d09de181c0198b0d16221f0455f4607962209642ad883f1625103614084ef161a3adc554429783c20ed458741e1850200bc5f3802f16fa13bc5db84db26b9077e13d8439081a1a2c3529345037207840ef8296881b1b3c776836d06d61064206841a85cb13bc6fc429784da09bc14b82e48933062c4f6440d898e11dc20684988b4313bc58e44a789de3772140c4ef16120ed4041808b050237746f090c108c64eda140c4a7050237746f1835b146200bc2848de509da379c2ab8c791bb60f3499644a789de1682247c48f094d168628293b70aae240c6ee451b8a0a17c435784b30a45137625c852284230d64108448f8a0a155c48182591c650b161cc841085030ed46ef40838d0213bc04141cb886648ba041c083076a0a0424782c5039600a431484dd0f6e3f1459644dd800a2ce410a8b2883970b1426e87b703962cb226ecb3912420e5c59444c9a3ca08c2247c083076a0a041628013005e13243db84dd09da123c78083f10a3615261a38e728a3700bc77c44dd8c521be40098e27146238ac3fe8bc4899300bc16280051bd608546fd448f805e113466c928f18ea11a425042c5807a37ec02c8875191a129a140c48f00260014140875905890a0600983470501123e01e8e7f00b238f223dc9a3107e26aa041c6810105109e2268426887b2edc30e8bb48813142463c855718d90e5e34784c9201d0a062768e6a810713bc04141b589d6390a07ac49323c5020e07a8083162103d60418dfb06b600bc31286a5068e2522041c0f501060ed45878b0d0a32136c0da8b0a839747f448f41b596263c4458a40f581060ed428280f5161a0d6c1cb8cfd0a3206d40148fbd07320eac48f891d1252181c49341b58926071c31486e707720eec1e483f105f233dc894922881eb141459b835b072e33f458f81cb168a2d1c595843719424a1a041c08301ea0ed40da84090501103e13e893d13450a06140801f0eb10a061da802f0c463bac0008ecd1bda136c35a8e08836b00bc0da801f1bf20856982843306f20f2493941b59bf200bc31486e7027337f47688dea81eb020c1da80f50a0a0d6c67e8397081200bc31286a51bbe382c9438e0881eb00bc312813906b2007c1f580f510820de209cc02f0c463bac0008ecd0c4a) (ReplayFast.packedGroup 6 0x5bc6f38fdf0c520b2c3738723052a35ea318c02309da379c3188d3c88fb110c23e451d8bce1472132cb2716aa24a41328af08ef713b401140a782be029c7c9476184e6504a3a9c2ad0341127e04e8e2c82b30a4463e834917c200b4829818d02b21a9487688848907125c7c982eb0dc61a8c39f925e81c711941ca8f4b07320fc44664023804618fc07143918dce1b441db839106d1038e340802301c6127c4738d9681c7127c011808701c60f3457b90b3131d038e2418023093e021c57b898f1b4a30f40128f4b01c618a41f88cbd0dce3e4a241c023010e207c973849f1b3e127c01185030a9a1d4c2418a4e8ea7008c043881f1991127e011849f0c7f07cc0eb918b0cc618fc81d8f4b146a1704472463fa316007486381f303ae0cec15b8351059a0b4c0df85b9a4663cea24fc681004618fc24f85b925d60e9c6c345478a8e3e6a2dcc8e7187d127e01185b9093e009457a449f810e2632071cf4b07e2039c23280870e36127c047842b01c61f340c588a9133116e631486e70c7e008c2dc8d95187632ec7a5874d87e23e4a2dccc3b1e961c6c1f885b9149918fe31f8023010e207c3a692751b0d1d366c38d9322020a7c2238fdf173e09fc6c846ff803a325231fc63f079a008c043881f1f55021e60c80868c7f363c31f8d9515ea1dec65d466b879e339231fc02301d2021c1f3863e810f0d6c00c8087002918fe07480fd104618a431186210dce1a8c31f8af5131a364c14f90691fbe0b8413991a9149a033c1e781bb1f1201fc243820d02ea0714001817080471a04011448f804e123a2cdc3610b35198601e8a3c8cb327c43eb4601855220e22bccc1f27651346503874c829700940a544cd8fbe2042222c3db099901f60d8807c831f1344080818f0dfd069621d866a832706940c942c385861e62039cd9500460ec4039808b05d61004a3291d3131a30ec2e58d9280e732443318fb107320c7461d8d931b0e364468d829f204209f495a8f850d4a077410686cf0d3e15e2011c02300e618741d392eb104649d4805844d088a3694626899f1bb241fc5d8445da4ea04842624445874e4bac3db83b1088640241b984b30982000c1c0901301160fc40b2c4971dad01ce0118af502ca119478083f124f2008c2228d97131e009476b8073118d11160b284651e020fc493c88eb00460ec4222808b08ba36cc6968dd7133e514c13e802508f6375222ec49705d63e4c76b86e3004a1a8c4bb8edb1335111623280e7011e23ac24f842b08661f346ca8d1b1b0e363c6c8935d0bce259a0b2c02315ea008c6ca802307620594231927910460f9c045849708c63efc76b43e78ab203a43304191a3ca1e1a0b2c023076205940c8808b05d647ec61d419181d20d7c61d8d931a36361c016829f1fbe09f46c88555196620fc6c7416580463612039c0011d9a10cc830907507921d4a011c3b10046187480583a720261d64232801f088606440ce83730116048414880730792130425983e7051e2234592935d15760b2a011c3b10cb2008c04540e1804e027609b883e804719640b2865900e6008c2ac855508ba027458b8b09157e2c5414f827d1fbe009c8b8891a813b45c43ea8601242a48cc1cc81dd0ec200b49ef862507921a2c4a640739a5e513c69f8ae123f6309a011c65900460d7c0398b0b026e32cc589407386be104c65980731bee04dc70d407380e604dc3d88c5880e74e841a491fa8047234c0118b19162e2c2455f82eb20d21a948b88fb71235008e46990310cb20ec41af91711966038489287d51fb2111425b84b50b024b7c04e807300451f5630087d5136237a43f1c2e31c3d1f563b087b1a0be47ec55188768ef70bac8fd4659817a45c418e86f70cb21dec6988c271a7628ec5c5802d217d1dee3008761005a1dec3ced35d26911dee5d98de5217e29723b0cc4f129e0b8c62d465996162afc48d8b1513f22aa401390be8c03376c4d182e31be50c162328659060902f623280bc88bb170483590d8863b03a418e425184f609420c8c49f01d21d640c8800308b9008e0118014863b127c7ec416588ca49e407382ad0022068437e40bda4f211944758f4b017a0592182c49f0321059681d84652016039c1af902d055a127c300808f06ae10ac14780e3030e12ec1828023045a00540b2831c860b01a418281708ea71f346cf474981d20e9c3ac844300060dcc24f845c8def01a40748185093e0e022a4c43326410e961d28e10891f04d402444178b42376a203c35f142108462768c6c83c301b410841d382721edc5f2413997ca01645ec407d89de01f40f087b7076a04e404580e5091e004c518878b132a13b40e941e180fa0ed409c808b01ca03a4247801303c2101c02c93ad17b200cc13d84e70a91101e640874317c9078603e83b50272022c072848f0026078401e8a31068e105ca3289a30bb2101a20bcc710f16265209cc68102710a5e2768c9a82730ed40f0807d052e123c09c84170f6e37ea20bc1391bf601646f741398272001420b82148273053c09c448f89de01f437b8ddb00fa1d243408e33091e21d23a4c4ef00fa1bdc03e873b807a376a37bc7b71bb9072e1cc81ca852f01f400983b5052e13b434083471d410a5e03e8013076a00f42768297068e39aa14bc7b709de004c14b46798aae240a2cdc7490f3a10e47244317897a)) (q (ReplayFast.packedGroup 6 0x38403980111f620e642f58401023600cc34081371c1637d47f88e1881c313b4039c0111f620e64a3285eb0802046c0ac80731896371c6d8899d004e038431481370da23f346e9407382b201cc61d4137a24e135c14c407382b20044a3285eb0236362c6c3898d004e1a046ca8073026e32ec18e86ff1b22293485f8b9e826f0bac2e540e19b8e00442ad825915b2374c6d8946501c22672071c0e304f604da0c8c1fd10b10566a3d8010823700441fe811b0462137c1df414b856e065c0b941218ac606ea05ec3cf1da606ea008c00d002102865dc827f1c11008e17580a0802302f40118b5b0022118c2ac86630322056410885a9038645b42de828c817b004431f80231b1500460068023161e02f40908011034e02f401192751ad9004605e81a7024202f40118d45002230bc8058749089a205c0454121817a069c09080bd00460dec93a861d074e402c4f092eb089a149c5fa87490296022a090c0bd0242069e1ed838e824302f43db8585017a069c1d3812125d611f4113900b00061094210838109820dca0d3c585017a008c04581a70b860a4430e83a702421314975828f08fa089c805854d003e06742218425134e0dcc1e484c1111a0a549de82ca834f008c3408e0c817b008c05e8127801a377a05ec023001a2c3c0068023081a049c61780e711a635b413580bd034d09ae011800d01ce234c6b681a7001a008c3e08d6f01160bac2328a351ad60e541cc8d510ea61a6414982710d4a1b3c8a88b92824f049c07488d300460034705802304d60034758426b824e008c20680bd001a3152093c40d001a008c045845d05d609ac241846501ce0e5451a88d30732049c6e38eab005e49a2093c1270142371476d86a50d9e45445d340a1805e028476f41279cd236a401781268907310c01786250d4a09bc13d8b6484d70034045845d05d6103400680231bda31542328395146a0e64704827d04d61b3c8a88bb888bb1034011800d18aa1f04706440d80461034215c00d1a691036016800d004610ac14d840d1fbd10ae011800d1b1600b400684298c4a1a2c352929f081b09ec5dc43e784fa179c2c343a984f61b621c8c55909d10c162e084fa854709ec17592cc852f09ec5d3426595fa01f457441a789da348a0a3c4ed1ad904de13f8d2881c73fec5c440b789da27d204ec18d011f0bac24b93fe8047008c04780b7028e156407181a7158249d409b8ac280470994011814700660d6c05b8559213e49d404e4265804602dc0a38663132a09cc0e182118ab2118c0ac84f7072902760478b1b013a2c8a0a3c023011e2b4a071c55b06b6430a047c0b70e1e038c05b835b011e156484f81a70422051c93a8c608423023c071813724ea15640d38c50826f15640d3835b016e427c23188d306c204dc2668f01193a0fc4241408f81c6008c1ad808f0aaa32cc0908a3504221c1a047c0e3004602dc14b82a30a06023c13242a38046038c14b8023005e18a437380b709da09947a583f100223b5c1db8e7d1cf2125c1e88cf90e362a12132c4ed04ca31ea14bc2970a06023c2768c5c852f00bc31486250e2e13b414b83cd20820e441cc84651946327c2a3900481c70a8c93a80e31bb60a8c93a82a30046038c61083e706910a8e01180b701c613b46fa8265804211f2071c35b04ca156401180b7213e038c017809d1bc5038e1ad80b704ca156484f8023005e027431486d108c6308443b80e9241610b4243843301c5099601193b7004600bc05b835b04ca427c04e829789da3862132c023053613b4011802f0c4a1a942aa8e1d1faa2f0205bc681016d089e2628c79074e14b41c94211805e027414b41478e6631a205bc147016e0646231815915ad051e01193b7028e42240114147816e008c2768a3518ba1a6c4ca40e386d60e640c840b781c61d2c05b40e3816e038c0d384df011f039c232854d011e1f3429184b50855038e0718023028e13b45664147816e038c011802f09da153422e8c37044e11ec63d40e381c6008c01980b70a9a11742768e2d1a96395423d828317a1038e01180b701c60a6c276826516aa2bc41d5827d1ede1642071c02320a61a9414d84ed01c635fc7ea8b9a81c7008c276899504fa09ec60340119e96039c23283a9060a004437e8b75029902de05b80e3028e156493a81a718c228dc634414781c602dc011821108ca4bac7a5900b07320fc42768e511fee38b2071c0b70046071c1d880e308c6156493a9279034e208c4698f0101d20fc404584830c5232745518c7c81c702dc01180e3053a051c1518af0828f008c071829d016e051c01180e3052610347a5869907e2062c01781d10c8d1036011802f01c60a7405b82270819038e05b80e30046475c01184ed05472b345aa8b5308ca4bac13e927920160e644948b331f9a3d5c43340e3804602dc07184ed028f30dc6bd846525d63d2c805839907e23fdc6ac40e3804613b4011802f016e038c23282271fbd038e017900b1fbe18a4113827d0dce1b440718e7a816f02dc2ac8463028e0a4c2d881598ab2118c1ad947109d1051e05b927508c649e42ac8023006603f41d888d31e020e5407483f10732051c045819d24e23b5c3688487092e10a4219836b1c5e056459a40b7804602dc14d82a31bcd02de31880230ef62c5c93c844d04620fc401981c707620d6c93780b701d2) (q (ReplayFast.packedGroup 6 0xfc42008aa709070094020447d8496094c2f58af915520b8c5df440f8f6e0e9c8498041004a312424e8b02808318a480f86e7081d00ee020803b10fd10860128fe31fbe407c393858c87df3f1c7ef424b84960fbc129424b84a608c41d880b30842402c57c8933089a266c125843b204e3eb4377858b0e0910861298231084209ec232d2af08bb1be437383a72016404c22683f10832103e1db843307920dca1fec43b2516409a1f7c231076202cc43589b084a70fbc11884ed07fa0a042078029144e13b4014807d04a63eac10683c9079a0be475c440f876202cc4a243fd87de13b403e8231076202cc4e58e7d0052289a1f7c40f07fa0fbc11883b10166263422e93ed173d117657a80250a4a18a4248942f1761109621b8b5887df0ff42078425046211741f78bae88c71954989445d80220ec4059823106b628c422588b901c60a3c976868b0d4a06dc136858b0b2a22d48cd9131008e2222212c3b101662632207c3fd1b0d020e200808287fb103c1fe842528f608c49fe8bc309221494554442584624ff4210c3b1016624d2207c3fd06b628c40d3823087fb0ff41d880b30462268ca3d8df716161036248852487fb0ff411883b101660044206855f04fa4abc37c87291f8a022c225828f176a10ec8138569089a16244ee82e318f61f4c599440d89b637ca1fec3b10166268a0a5c06d1eaa052a1f7c27b08722114a178655262618a21dfc54d228908c600882311a6d0eae008835b1536333454e4395999a2ff21c7cccd1c2508c600882311b1a00441d880b31352183c49e4231838e08c21c0c6a523850d96012866709323b5a165c2e31c2108c61d88230815f19140574231802207f46c682cb04610bfe3ee8e128597004469b89a900223f8c34586a50c1e4a7a118d47b162107f616580231bbd021e01786228047187404382ff0596008c11881fd007a35049c2807d006638bc24893c124f107f6165823105fe0044713887524f20eac2768e4b03fa2d9a118c2cb05fe008c0458365070249e4118844d07e20e3c1ca90e717190e5603e90e722b62f4a1c7cd4100fa456c717438186b605bc52e43658022378217fc2cb22e23612165c08704d718740598d35016609ac16582ff09da0e041b29279053611a462a43819d6e2fd21b2cc8f17710bfe059826b05960bfc7358bd724f20eac226846918e60a6c6888fad03ba46cc73442ff89da09aa165c0111ace2fbc2768ea124f211a43a18c8a84d709ac0598ded1b1634d40598295a7fa2ee2135c0b3002245c46e040b38c3a02ca130c35b2161084621c8b58822f0fbc79140b3810e02cc14a826b059609841ad801100b205bc08b8281042228ea08bcbc3022e2832059c011052a0d6c02c826b02de098453283ab04620f3c1f883b709da1b1c7099465244202cc31042cb810e098414a82cb00fa519457042cb805e0bfc008807d0c523eac9e783cd05950bfe043801100fa34da165c439170d0a56043829504c20b2c1b282ff24f208c4226846907e2456c5f0874318f90d960088d5317b249e413d8469132a31d2165c29504c20b2c1b282ff85fe356a1b2c2cb09da39f45ef82310922073c8f242cb8022128214ac261010e01f469842618022098402c917106b609ac0b78295149a2e7c1e78c14852b00446c6426b8046021c0454261a2e2361a108c3cf022e0d9421c8b9c834f4c8c0d3411789220f3c05e9087208502e6957872881672c440168c56810700447d289848047187404180231bbd027621c82eb0ee5020e0118083013a02cc2768117010e008c0a780110172213208bc0871ad902ce041802301650276041802322e20272041c0230106045c03e82111c1a2dcc0818c551c1213b429b8e0a8423008c6f64117804645c46c540b3810e354204ec0871a45020e00880231c7a45c46e08083010e359a041c01100fa3a8c2768ea1250202e464540238c3a008a039c067096612dc9f04023a8ca021c00880730046209c8b891fd002236741308b208047045c039917123fa053c00880b31e3234945758d77010600bc6188023013a35d2059c0b30422125c175826b225a488423483f10732514c1dd80bd0dba1b8c766866f0d461cfc1b5815d0db23b6c6d785d084d70bac008826b15fe3084564426b892e00448fd8c4504c300bc264421180223852059c011042202cc4398afe81670bac24b801104620fc41dd8ed70dc600bc351873f0166373a113ca550d723112108c0111ba213b475a4117802201cc67d9171022d07f62cb9214822f47f40088e75165a389c6d5802f09da39cc0418c75013b4794896408385360272039d1fd03fa155c008835b24f208c464c844d08d20fc48b880730106351c5758d71186234941e6818d005a0a6c08b83b681070044039814f0106372c622940704c107f68fe801103fa45c496541fd8022020c8b88d8c834f4d748dc40739b5601f46a9401180e611947d18010830f411480c4073802250740394177807e1a920acc17724a904de6268fe91761046e0c3817081c300346f640738022056408d807301c231b46d18e430066069c20085eb1c5a04dc9738e50834f01cc070811b1c8631b40ac8da30066156c12c8ad9093e3942070c15900e613b46c2407382360044209837b08023ec42f59465073201cc07081a7081e31ec4af80290d0204dc7f88c9a834f) (ReplayFast.packedGroup 6 0xa0c7a386970ad5031ea3d80c6835739941188e2682371294178811a818f031c0d580130a260e1c71983470cc5144e0d58013018e3ecc0918c33068e07741c385131a8638c471b8e390bea124c4008bc68beb496c5e384591051144e009823b868e304a0d5c1ab070e37820d5c0c7070e08ec0d58c131bb908ee1c38051018e37746ef8de3047637942898ddb079a444c2758c4f23e2379a289cd15182508ee60985530a123ecc8b78245048214443058513047617d42ed461583ba4c721c3c3871f6607748b7829305da34ca0d5c24503550bbe2758e1c83ef0bbc178877f03ed17e62fc86148b2b13ac7554387870e031c1228fb30b2a47c428891df09e620f48a146ada6ba4ad22cacfb303ba0ffe8b782931a221ab21c3c0c71f6609142758d3d0aae47c4288860b09e611b42d442f7a55e2db20a5c27d255e1aaa065c2f706ad031ea3d80c7029645bc7d9829303ba34dc6fd8e151bc234449d5947f006a30a2047c2eb04e2023c352818b0dca1d3406540c7a8f60ffc0a5803d018e16546f5814b007a37b46ed8df70e0a0d241c38bb48e0b00f40728bb518a2115c87086f922de1a9c1498b78818f16548b78fb30526077406386f19bba0bb66888bb6818f16541ff814b000a031c1768ddf0112268431fc02b04290bb60a580c722de0a4c00282ed092a3dcc175845508ae09c435286e51dda106c21983790792339462a91f11c150bb68b7814b029e3b3c13c40c79f6607748b782930116031c3828de8818f45bc1498fb303ba1634248863f08ae00d406390e103161bc437980cb0daa1b1c1f882ed071918fe0728fb303ba45bc149863e8e0b34445e141e183c237fa1b2c00504de3bc435284330dca0d9237fcee516f10e1e248827b04de1a943728eed0c4a0e1c1dd45959a6616541ffc1230295058e01a8fe0824709148b791f707fe43f40b181228dfb37841188e048dc33a8c1188e4c8d7302244d2469989d629ea332c4eb1be9146628c8d468cc713ac7254647934237949868c4e8c8b40b43bf4597896602621fdc4911bed08ee25881e1848208ec17b87bb06ad052ea3d814a8223009c09a811082970fec6fd83fb00a234cc7018bb71bf2377424885971bd61af4530814b011616941d493511de5052e02883fb1bf2052c6998bb71bba380c24885971bd609ec8f88c5303c22694a09843308760bdc4778dfe8b2f09ec4b9414b87f637ec1fd8e0300a237e42488bb71a66377413d814b011616941d492590d4a10e43388deb1de61af4530414ba70e052a1fdc05107f6165c04586451a6e2eec70a8de107521a9496d91f118ad19161fd80510b2e022c322916f1f6647c414981dd0e1a18fa322cd3f1a5e45bc8f8829324ba309a2cbc67b270e165c8b7829309d626bc5e0802b0c4a1a945bc8de68b2f0fec6538d3d1a7e45bc22a82931ee634ba2c6cbb91a22377a1fdd3870b2e01448b78fb3052607740a591f107f62eec6888de087f701b431f845707f616345d98bc30922031c773818b05c220c22c6c4570c8a1244870858d0df226843538b788c8b34446f443fb9772269c1fd8dde8c7f313c318cd1116bd172e2758c5c8b0f13ac750414b848a41248b7806d029606542c345c981b2005c980459f81b2005c02e45979a6e01442cacd3f1a6a12445c5916f052609148ac89790b1a309c8f888868b1b115c370414b856e478419e814a80a30144326406f84f64abc9ab405180de0ffc12280512325162e13d94148b130a1c2c040c7806a115c46f4051818e01440eb458788d64be2292c52516ed015602a814c8ac7039c21840ad81ce02b20f4c1e924f2043c2cf888e8a8f00a4019894a8a5b10ec98c4527892e149a00dc01b25a5149e0dd91731de51496012802915bd14661188d6689ef009475d44df971210e468f414ba34a052a0aec46d15ad03ce079815c89af03a4254851e899b0e7443644c99ade35f43918a4a898b1c2c23244a185ee23ba24fcd31007a34da24ec62903531b5c37386d10351126e233922b21ae1f6224cc2332579120e1588a21263910c62338430815b15641588467015911f61498664881f0bac2074465887645ea22ec4eb1ae910f60158035129509de002800b04ed103e24a914e87d3142c035849b0a3d094e9ae8af91785092e00f806907d22b1a059c24b0076094c11880b300520ff6314845c816701f41d880b310d627d21c0c49108660d9684083b8849713b401dc03b076202cc125899d04a62d843db823120261d6428c8baf07e2007c045827b14b60d942f58b0486cb3f8c1c08364849708c4129803b04960ff42f58b1687fb0b8c40c886b180e136c605424b80760ec405989ae8077092c12982310076402c809844d07e20ff48ad843c87fb0ec411882530a32022c125803b081e08c4129901307e20e9c805844d090611f413d92af0df21ca41fe846488fb17ac55c443d8462402c226901307e211f48498c4d16c21edc1d383b106b61464241915701162c1c2438195087911f68ad8bb088cb094c805901307e211341188b1916c21edc1d3909322ae121c70f8c5f089206542e48372881f21ac118403b8496094c11883b101660d6c23e827b08ca0e9c80590130eb2146422683f1003e022c51884c5051e0104207912f007620a2232c47d04f6094c232823088fb092c129823108fa0e9c8059013089a)))) (q (q (ReplayFast.packedGroup 6 0x1ae170848704c5011e023829500d50276747803d1cc501ae04e803b034e0bdc5db8dfb1bd604fc21c806b0a162db217bcbb7003e0f7c1bc8e031bf610cc13d925919a60f143be41a5827200f45ea4047834e00ec04e82f7034a011c28383e521f6334a023ce03008e2dfc669404788a201ac6ff8cd31bd612a4074827d008e0b840b88dfd176e05d421f91bd0e0603ea023c047087e2eda0d2c2f7007602741f785390076027417b83ef082e141c1f29207090e128c6fd81a5176d128e0358e8b1cbe275497b80252129105e0d3803b013a0bdc1f78e031bfe334c6f584a300d600ec0d3827d1bd637ec147844b086e011c1708dfd176e179c0a088b7090e130c0b8404784fa3b6c3c086a50bfe179c32986cf101a454407c804713a50fbe88b824b19a50bde0d3803b013a380c9e283ef05ee210c073878b0db21a94312802d18a50fbe01d81a7013a0fbc20b8539908637ac251c03d1bf5105e0d3803b278a0bda1f7d3c5222e0bda1e2c50b07890bde4d285391bfd090620b8e8a813b00ec53082f7007609ac1f7809d052a37ea04ec0891bd6142c120807119a602745db43ef80760bdc044888f052607ec6ff8deb04fa3e1c957820d057a1b4434f42f78076298401d89a5004a0bdc6f593bf1bfa24bc23d42f785c637fc17b83dd09450bde7f1868b057a24bc0dc42958a1617d2135c03b034e380a120cbb704f610e417b403b80762c2401d8011048200340fe89a11bbe10346f042418076069c6f44041a016404c22683f1008100ee0d3803b001a090413593fd155109ae1208b19161621ac587403b834e071c00683ef04d6009414a823100760b8c7f186290d161a949e7929f086609cc93e840d1c3d0a5600882950df911f61758495234e11f4138426b84d6071c31889a7046200ec24885af0cee2572318c01104d61b849fe894687df003413583ef0022069c0d589a31bee10346f6404d804a013223ec47d02bd17e61398c9287df00440d381c7001a09ac80590130eb211341f8801f0dfa0fbc01d915b140e1f8c4d843ef934e2ee4531802504f60fbc75d45e58aa61c82065c23d019516ce0fd8919111d167678e88ba893f14142fc4499879e3972026c0cf009912060ee8498887b0f743484241802208c45a141a7834e37740d382411bb62c240068ddf03fa2684012843d117a4b9c6f1443d83fa26840128ddb002237849f88de4848300440d3841f1bc22c244d0802515f237948058bb3089a17b20f4c3c90745069e0d381e91a66004424f80110c3a120428c8ae112f234d401280130c521be461983471a7634f4120942921262e2a120c7fd171507a60d381e9048237ac01e85e48483090458643c580160f7c61583c4848330cc1208dfe83d3001400580110eca1edc6f78b0b03d209ac21e8bb483d3002c00880050eca16746f982e303d2268a240c00500161434948875a882f00f472f41a7834e34cc57080111a6e105c6988b811a6a09ac4bc80250c521be436886b51a7622f49738d38882f069c69980111a6e2b8420f8979004a2e2c314862500022be437c86a50c9e34ec8138fd504fe10ec226829301f2504c099812d184d069e20b81a7161a2edc6fc84811bd609ec27f858d1bf6156c12c8dfd255e054a2c6c88f052607ec13d8439255e3e1486486d1041a1a7c6fe44ff84f620944d2448190321ae20d3c0110dfa09ac240843d15522ed45dc8935034e42d445e8bbc887b4ff421e88191615120613580110dfa12045548bb9126a123e01283fc89030d6c0e38481161e0d1c01d4481a016113413d80110dfa09ac0e392af10321be44d38419204e00ec21984a11359105e0068b0d082e37ac5db827b021e37fc21f92af0da21ca41b58569073216cc17189a503f613fa20bc00d161a02240878417134910f600889a327fa26a2213c43b105909060448240883f00340fe441785c637fa1ffc02d004e2482120c2e31349023e04782ed0482031c20b800b01d2039c1ff82451f661d5c6278bb314ba077406680350ede187c21e89a087ff109c063841701ce023c1768fb30e96313c0ee83ff1bc5105e04780c705da15641af88f9084e45bc7d98051189e0a4c0ee8ddf082e297465c86bd13422ecc6ed839d0ec6107c8ae8de5089a18dc666842d0d9243146f14417818e0bb447c808f189e00d40288ddf084e156420b8fb303ba156458084811bc5109e0478d2e87ff4bf48e2408f85da031c047835f23bd023e06383ff084e03a4073916f1f66014414981dd0116123c047858c891f2f0c62f827b1029109e7d981dd22de0a4c06382ed11f20ffc2138631006a123c34b896d0d591a5e06385591a22144e5da883f1779123e1ff8fb303ba45bc14980510b19109e17683ff1f6607748b78293018e23e42ac86bd160218c401a84271a222832213c6251fbe1a2c13d91c517790ffe063805107fe109c074808b1a7e023e8b78293011d10f631b848e884f09148ac82ed018e15641af84271a6210f46598d38887b47c421e83ff1286031a213c2ed23e210f48b78293018e309c5c586230cba4b6c3528fd512f234ec213811487ff014469a42ed85da031c0088ddd18260bb6063801107fe3ecc0ee916f05260bb428943ff9f6607741ff85128beb0d7c2aa84e88a27031c00892c882470a946fc4051824601421c3c4bf20b90bc6724859b1796) (ReplayFast.packedGroup 6 0x21600d8043010a13ac68a8e1c810b00c47088e091c3e0fd43fd404384a6006c1fb8043010a01c42758b170a16135a042c0b902960214049818f0a160e74254920700e243ec26b83c906d21b3438584eb1c3246f45e0418f8b6e01c428584d704f1024e285807109ae041a042c5b7010a142c04990fa810b09f4018837b038e26c4042890711863b147648fdf2676083c10982bf0d4a3b6c17481ea829702e425480e900e2052c2758df508621bda0a5c27d1346105c1f891d0817301c428584d705dd024e1e488ae80870fdc00d8043038e2c4448d8b1506422c2a026d22b07c20e8a021c04d02960fdc00d818f0126071c05c89a9073a09f40db8e0f07ca0c0c4988042836f38540db86cd0e1646f45dd41b793524c445dd40b986f610dc19080851362230c94b827d0c561a9c0dc81b71db63fcc12782fb05d20afc0f5409387ee37bc00d83f7029601340c789a300ea09f41d8837b010a37dc47480b91be20f949038487051e0c0c2258bb51de222c4049880105f60ba41ec81e703ca15d205cc3f701722ed20c7c18f05c6071c190827d006229949df847b1c1d0c861ce827d059610dc986862d100a1b44366844f0d4e1c2c76d83211fe50b8e9da89a8831f063c196850705c50cb6018827d05c63b1410683be831f09f4018938314bd013670889ad0036094c1fb8df3007a0e7401880710a1613ac70e804d26464a52026c6c90d9a1b5431b8eeb2002113422b848318b5012e1ce8031019e01340008629115e079c31a86d726ae0f2402583c307e2199c27b838d065a063a0a5c3f704a6006c0a58480882f00c420b8a5e82971434245867b00e2052c332448b8a1a0d74875448184a60fdc00d8691079226b44578df285c70b8c4d5447582ea495222ad35d26fa29a2220c4eb16a90fde00d825307ee01c41d98441162a09f4015824b0f463b12220c01b07ee0b8c00d825300e20ecc70b83f70882092c53444418056085c9ae8ec4882f13dc7ef84811d910fde48d80310002188c34186a3255226b21f9c3f5073a3fda1f7c59d24250f7e71f80ab1ca50c9e1ce83c484a7094c6678253064e2c221e3ca311c5d0c9e129832700360f1c6f08ddf26621b9c05586811bd10f1e07a8dde864f006c129832706ba13ac2858ced1bcd0c9e12989a100360c9c6ed8de5073a4cc4368915117650f167f79104864f094c1938de10a16006c27582631bcd0ece2a686c4864f006c0188de506ba13ac6f383471bd2122c92842fd8b364a52129c25315a2094c00d82fd161e246c015862300021a8c775873f1d9a069c58a832716220ecc5858af915520ea458c43b3873a3f344b68b12864f2c3c947939f0926113422a8abf162e15441588f090b622c643028f9c85fb0bf4129801b064b13ac3e48b1685fb006c12982fd12362c54015868106490bf6588891b162a09f417e8b0b020618b48838abf0c2a2c5a17ec02b05fa0c962718b1885fb09f4015850d05fa2c4c9c188d713f10bf61ae84eb25622c5a129c01b04a6022c17e80310c521b9c34083b3015626c440c8bc285fb0bf400d82530062022c311866f26761a9431486e70df20c9c1e283251c0a3834081803d08fa31521e2c08b064e157c01886290da20f1407a89a9073a4a547e683a588660e921e2c5530116381427581031c16315430582b128e50c9e01886290dce0c9c1d9832581560c921d9ce0d05462ee2193c0310c521b9c19383f515f24a346f7432795f237b217ec01b04a6022c17e80310c524d343738e0901561a0470f416d80623824708816d13590bf600d825305fa022a192c0f51c290bf699d86a50d164aa470480f51c21094e129801b05ef0a5417b426b86ba142c274425384d6335c00d825304d633444b2835d05fa304428584eb19ba4c745f581dd0f36336a17ec39d0062115c4579337246a0f242438672859710dc94a426b8036094c17e8325006209ac16543258062188c337933b0c521be4192934b04f61a945da803d09d611f45e08c4717850c969a5827b176a040c5af42fd9352006c99d86a50d1600c431486f904a6188c33789a3020600f44a7847d13624aa408789ac84a7006c12982fd06ba006c9a5827b0a162fac2758b8485fb094c17e934a84a70bdc018826b006218a437c835d064a09ec2858beb04a6422c5e04325a6761a941ae86d909d6043c710850b17d50bde018879c84d72eec151810f1c29098e2ac8c78834f1d749af416d87ea17ba09fc02b122502ae1fa8f92814f125c779407f8b46076a00dc01b1a66107c008801b00fe003428c897915c2103469a407f8036069c69f4047890e0094000863d0c3e3bf406784f701560ecc0c5807f02ea05b201dc50b11ad006e01d8ddd00762c3401d8047034e04fc1318df904d6029c5bf80e9176e09ec53092af00361b4417b83cf2179006e6ff801b0aaa25b40a98dfc803737fc00d8dea814f16940458497176e46ec15186a50ce21b940534263807613fc5db40818e46190c040413f807637ec131813e85ef02246f542638076011c5db8df9011216346f5413f807637ec09f803b008e13fc6fc89a5004a18a437c8f4509221b9c1dc8f5308ea3b5c1fb83f31fc61d0404288ed0d7e1d1c37d82631fc61a9434582e3253e0c94220865b0c35098e24885cd0ba20c9c2c783c6827f069c01d84ff17d902e613d80b908c9)) (q (ReplayFast.packedGroup 6 0xc431486e703ce07ac71f41e78c524e246ef414b9bc2376c01e88431bc600c452e937508722eca042c01b015e052c0428e05006218a437392a31bde0f34707408580624cec31486e7010a4a5c21981e703d70fd41b192a283cf13ac34586a5253e09cc9548e0924fa382a042c03126761a9434592a91bda0fd476b84911be602146fb414b8036052c275933b0d161a9494f827b0e8a1f245fe41b597ba1f245ef414b803602bc99d868b0d4a4aa427580310c52503c5da929708662efc2508bc0815f0224021404fa0ba0f24951404d9c163334704404b97ea33345f9404380862c2402182530036012c027804d07ea02bc074896d0296085c1ce81a90c56405c1e4874b09d6395417c820d1e8e2f420a5c74b15b902be0218de10036010c0a5804d015e0fd41ce85fc8297006c02683f5009e012c018804304a6389c0a587fb1c5d052e00d850309d638b43058557191a127c2a68cb3241a025478e8411001e2f3a026c04f0036010c129804d0e9606d4281807109ae304a026c04f0096006c021804d0296079c6078e3c83cf013c021801b118a198c02788c50036010c109414b9c4a231456e404d8036010c025804f0296376c0268e3d1c8218b49868e4318ca4c740ee87631791013600d8043009e140c026920707ca121c2cd82fd0da21b343158eeb0e16106c178404d8036010c02781e71bc2140c0f58a790a9a4c340268a2283d700c4067839d0c8e379498e82cb03ba458a0f3c1eb06ba1574659414b936626dc1ae814b199a0dda0a5c9b9276a26f2027c04b003600c40218253009e0fd40a580e9045a079c24e8e2883cf012c021801b009e079c116c031136626ec1e692a30dba3b3438984eb137e1f744de92ff126d052e1fa80310296079c71485ef1c8d079e1f98dda829726cc4dd89b9079a13ac95189bf0dba3b3438990750fba10dc4de404f8086013c0a5855504d6377a0a5c0431bbe013c02580430036052c285835d03ce142c1ae8beb042713ac9b98bd083cf2fac331414b8a160d745f58adc809f012c02182530036079c0278ddf01d201c428585b70952147c56e84eb1caa395c728814b17a1013e00d82530086012c0f38213009e39047128e3f1c8a052c5e4404f8a16376c0278e491c8e39340a58bca809f013c9b98bcc809f13ac1ce80311bd208b411c8de5086e44140a585e70d921b3431b870b0aca04f402781dd263a379a11cc0710062479c635422da61a3792109cddf003607ae1ae823a83cf26dc038850b03ce135c1bb41e7936602be4dc9373126d020622686d28097006c021804b015e02044b68359199a198c1ac8ccd15f208e406ec3f5130d020600d804b0086094c04080e9088e43540f28c128103006c057804b0086094c57c89a11bc20fd401880810ff6394a040c1eb07ea00c404080dd01ca31dc52e40dd812631ba057c04b0086079c3e48dde80970374021801b015e012c3a583f5006249fc28184eb042615345bd42178e960dda109d33917a107d66f28de326da2972057c043015e37820c7c23d0b4648b2057c18f003603741fa80310086094c0fa8b010aba26840f58c4f01ca48ac63b82331bd2297424880cf015e0eea0fac3f5134207ac62780e518ee378c0408a5c83d700c431191a31dd60f240db418f86b2063c95881e78036010c609418f80863784021801b01ba0fd41ac8253134234542758e511caa020453d801f0d6210249788bd081bb010c129804b1bbe01c41d9404b8086378c025804304a637940c7824b019e085c116902d051e2ecc06e828310f1063e1258a5c80972684021c1e70096010c129801b03d607d40c7891b16160e74275896d01d22c5c58980ad03ca3f3455f84330da22aa432a858a83eb246c58581f51621083e2a6851a83eb00ac1ce8415115e0e14857418f8aa613ac284818f162d07ae025804303d6111c00d84eb09422c5a0f5c2530086012c0f38af912362c4400d84eb00560d641bd8b19162e4acc3008ccd11de2aa4589843304f61eac7a289f90dde007c32786b1282a2afa0f3c04b0086006c1928b0e8097010c129801b0096079c0f5855501d200c4312868b0d4a25b408c851283d70fd4074803123621b0a0f3c0430096006c0188295085107962dd85550af61eec30141b788ae464481a88708097006c0188043009606dc0f2860f2691079601883f51dae124444a9348836f00c40008ecd0abe02144d48af91bde0fcc1d29294810b154c01886210d8e1894352862907ea13ac76b83b7090e0d8c57c8df50c16484c2dd94350b55012e00d8031010a10a400d82530086142c1ae804b09d6069e5f58e128097142c038835d029e13ac0d3804b17d629ac46b8df526e62f02025c50b06ba00c403a804b17d609ac6fa81b70a9a0f740fc856d09f60e8c0fa85a31e5d06de70c869b2705069e5f589ae810b006c0218253010a154c1bd81230a12063e2dd860b02db179432285aa810b043c021c043010a006c58a868109d609f41af891b00562c6458b855919662c4c9c189f902da1144585416d82962aa2021c01b269a006c0218253010a0fd4018862901d226b40d48df3006213ac70e874b08a21152021c01b269a010a0a5d2dd2621010e0218e088127188c775849121c20e1476b40858036021458a81a712350216042801b008600c45b8816d1be50216042934d0035) (q (ReplayFast.packedGroup 6 0xd6c6948d1d03fa09fc4bb842119fa34aa087cd21001a2e242848bfb1a5210ec68e81fd04fe25dc08780250df23f7c20c8293089a10847848d2a8233006c06780ab1a4200346918d2d09222e2408c8d1f23aa1be40fe810e823334b40068d230c3a10344bb410f9fd625da067c0ab1a660d6c0678a3108560d6c067802f021e289c017811909da33346c141199ab635f484d8b9c819f02ac69980cf076a04bc6b581191aa200bc9f8412f8232033c2e1802f015e0c7c812872716de1fb409786290da241d437c841b09121064882836d08ee13b446d82c6825f13b46bf4119819e1424087835b076a33f40a3410f805e0ff2067c0ab019e34ca086d0a30df24eea07ac49110dd033e067802f015e03d418f89691a7d03d6067802f144e18a48058d81173a1be440940cf81562e0469a4087898a021a024c293000218d406784f70cce07240c5812f0091032e1ee854d0f9a132c36240af802234cc055c01b071502262ac8cb2810b1d2c008808116ae3482040c4ef04e901fe61880111859013e008812280870374651401b8036010c697401b80862b84021807f010a0204027801b0112022c69880e9006234d431483f506be1b9c0d48a3f12f2079c69c4089806218a469a86e7015634fa042c01b0086142c040808500e2135c4434085810207e4021804f1a62329c021807f0102006c99d944f0d4a09c414981db03b2223c0ee808501ce28a409984cd12f10216a278085187225446c140859a7a34346134081815e010c00d80811a6e07d469a40818036010c057807f009e34dc285835d006202144438beb011201c4285835d17d600f4613831f26522db492b89790c760fc41ce80810905022601e80310c524cec31186f90d4a19bc9da8cb5186a11f46c040858a160d744438beb063e491203fc6810036010c027807f0112359c1fa8d530062032c2758d75010a35c41e68fdc8197006c021804f00fe359c1fa8d53006218a43738a3f1ae2153427591a31dae35d41e4848707de3c8a044c0af007a006c021804f00fe142407a808b0112223c8ac902d0486032c2ab860b26521dfc0fb85dd0636068c0b4800f19f9022601881f51302055c1ce862901121b448828d6a81eb02bc00d8043009e01fc01881030c521be406585570c16043407a932903ea30ba086c5bb15ae16ac22682b10e2a30ba07ac03103ea26041938d6a819707d40ab40af8086013c69840898c16155c28485bb02d9021630585570a9a483424f8f1d019501fe6988d37021e0d74042814b188e00c403f4085821e00f40188c4700fe210c51d831f26ea34e203fc4eb13120c9c6bf404f8112043400f807f192a010c04280f5021a007c03f801b26764cc43738d35009e02ba086c07f0036010c086874b110d043607a801b008600c469a8d390c421b1c0f58a3a81eb01fc07a850b07b643ea07ac07f010a006c0218295267602be3528d3f1a76329c08686d8810b2b6403fc07f008634da03fc07f010a00ec00f83590036010c07a86b1015e34d207ac01f006234d41fa87fb1872115c438924507323ffa042c04300360214284835919fa1172042c07f1846006c021801f09d60d640188d151ada0fd407a86291fba022c37c83c90d6206dc61b407f8086021408c81b51306291400d83f50062010c31084f70d8e08cc0f58d7100fe2c020dac01b07ea00c402181b50ff6292c4c584f7160208cc03f41b58c421b1c1d887fb0991046600d804309d60d641a38d3c815f03d404540858086021469a80431a6e006c99d87270062006c021850b171628ec69f840f1abe13ac69e92b3076634ec2328d38810b006c021808509d634546b64085808634dc0218b8b15f202142948ca6810b25e469d806f84fe109a021c1e900de02140578043003607ec5858119042603a45bf8559161e06d44fc80350b41084e045855906be32cc5878b19036a2c4c98483cd0dce33920fdc06f023207e62ac826a83d31a040374119810a4aec00d406f810a2c2408c808500362c440378aa8836b13ac55f9329162d046604280af161502160218119010a006c01880af1bb618a4368850303f6223c8ac854d0b2248cc34f833b07320b4c820821f03d10466042804302320d7c0f341198232021405780430036084c018933b0c521a2c35286d1255206d40fc81fb111e45642c892330d3e0b4c19d8399043e45f453241f99d3e085c2c341b5836a07d61fa81f4836b4cec34586a525524a8413d81b5042e2fca0dad33b254209cc34586a5255200c431486d10a0616540fd888f22b2153481681b50d3e0cec0fc835709ca0c6426e8580842f07ec4bd41f5806218a41b191a283cf25b40a5c14b1965046608c8043010a006c283835d006209ac0a581b583f615342c89233073244f42b6414b83f6223c2d985992465046600d80af26761a2c35292a9023213ac0da40858296021400d8031015e010c0f386290dce07d471f83f51fba3b5c1be848714ee2dfc04583df0ab614243e2904b089a13ac76a8e51093631a20fac0310c521b9c6ed8a3f1bbd079e28581e710861f142ac8c1283cf142c99d85f50d1607d20a5c01b015e052c0f3821300624cec314868b0d4a1b9c94f827b147e2ee2109d33b0d161a9494f827b176907ae1fa872283cf4cec34586a526824a7a0a5c01b05ee021604280af0086006c6f0814b1bb6) (ReplayFast.packedGroup 6 0xc0c1ef83fb06e2008c08687010392385c84d8e1083930f64196830309da13bc1ef83fb06e2008c023801d021a1c041ad84090392426c70c83471c3510269dc8e0e86e313bc35d8dff1bfa37ec13f8fc924d6259c36683711c050fee6f38ddd1bc637841ad926b068e37a21efcdf11bb637cc6f78df51bd609fc1ad91bf068e37da1ecc4ef065a00446ee8deb1bfe37f4340843f04fe259c2f38e02865b011c00e84ef065a1d646fc432d89de011c00e832d0eb22eda196c32d008e085c00e84ef07b20d643ac84ef0d7637f46ff8dfb068e09fc21d91bf1c050f663ac8ddc865b114402342b18d3a2f7a132c01d0eb1097e0738d0e821b0164470404980ce4cca023c04709da13bc15883a30786043470289a7014238245318bb91bf2382c21d802924362d9c4598b0f132a01247ef410d8786011c1d184ed09de0ac4086850504be09844d78e1300520cb44738df484bf13bc35d8a61176e33f41ac825e821b011c1d184ef07b20434473830304ca2d641fd8408821b29b45328a0d14d2043448343d9976e37fc6fd8e03021a26921d1c0110e961aea158cde71bba09843a588e7056107a601486a903d2491c4f0425f889613bc276825f079e0f6413f843f25fe26548c7802907ba0e8c30343d99d162754014932a8747003c1e7827f087e4bfc8c7907b107600a420a81db12d6121c60e425f89de10ac72f89c30822396c13f90a30c4610ec39483de808f011c27684ef04be37e45b78e0a84bf13b402383d906b60044011825f11ce0c0c132845516b2268c01483a288ab1a7453543d989de011c35d8a61176e37f46ff850907b2155c1e88c79006e4bfc3d2444f8d3a2f420e3c4ef038e2a3454586eb0aae0f640d7890916d629f2222c3d10931011e02381fd05f30f6435d4047808e0be418182b1077202847068e091c0a298c7038ded265e0f5488f43b984ca0ee4204849113622f0c70d8b6b1bed102691f907b0052268a1dcca6d14ce49ac52f42659bde299413289a885630ac46ed437d943e243c54f8b6b150d0be62778047002200dc6f58df914c22edc03680e905f107465488a8908122422023c06111ce13bc01083591c0637f401b89a51bfe37746fc8a61176e0f4413f81f7132a18a49668fdf19a60df437382e103a2011c1dc444394ca0f3c7024037806e110a11dc01d04750c7e10285c9063d057e249815e888700a44d2443184e611d2215c4ed09de3982214c02f00522442213c35d0a0e439220bc037005224ea0fdc03703f5105601b90d0858f4dd470341c99732072493591490be507267a286f9003a00f41638f450dde3b349358415044a07242488adb1e2510564d592951bf9104601b8892881b00bc84d89ee881300a41c043ff805200cc4b04381a14625a4373838087ef10ec504936087df10ec4b4410d892204321f5c0110d750f9619a819186ae086c0c843e180320814374920480c31484030431f803208149258149063d01b666985a50a4e380a00ac06d0029018600c8205240a0eb48b68f8b00c10f7e1b8856a87bb00f460b43d987660f0e00c8205240a492c8b68583051a0b6491943b38032081490285bb22da16fc85543a592aa25ac6008920874700446f68bb51be60c0c6f7827f00024c144ca8fdf09ce193c6688c51052637d498c80e5026645aa116c27f045a37ec14d87e8872344c490a805b24650e360088fa300a611ba1c5c2470db50df61168b0c86ef380c6fd87ab1bf102562a9850501290d8e01092d2865b18a4008836102f60c0c9e7405386b63ec42008052864f0a6c7f443259bf62edc70189e51bf10c860068bb6863f07048b68f8b00b90c6e1af839085f313bc00882f91bf10bf61af855921c90bee0088c870e96320a17cc4ef00221aec53085590b410bde017802912550bc601b803318c50bb63e486ba85d3049c6ee42e3806e00a44e742cb892213bc1658e171bfe0f342e781fd0e023b62165c03d086e1dc420d8dfd0df207f4163c8e10e0218a215fc22504f10ac66f48ddf0b36378452e849120f509e628183be84eb0f3c3d442658052489a12fc69d1bcd094e0fe89b6849f1704919424b801a399211ec84303f908ee10d81c0847313b40068e6a8467091c3b5422d99a63004629421f8a1a097a10bc3eb0e59084e110869483f700a44ec41f799ca1c7c36c41e9805e00a449141db805e076a0f3c205075a16d20edc0370a8502060e384ed0102358a024c02f134e315466a912d08d21c6c1f8804914c507262778dfe836f13b474d411b86a2046a0dac0110df906ae00881aa830f0d840c341a9802214620d1c5051f5d05b6008866082b7006c2e24157806a0ffa059c1b10165052e03884d680e7005c0394147802221d2097c0c71a49023e047801a82330bb400d40238762008a087c443088901660088058819f06c400d40c7818e006a057c0e702b502ae055801b15be02bc5758011259d02be00d80ab15be4b3c06780af09b602ac572801b15be0ed4132835b15de10dc0fe852521522bb4276850519fa2bc2067c0ab00362b7c05783b504ca07f429283fc815f0dec055801b15be2bcc0578ae5154a2b9c21c8ae91e8a1be485181fd122d02be0558af306f6006c56f8ae715d218742928a26815702bc05580cf1aba003428c40cf8156006c0678d2106b62e2408c810f09be28c42848d21001a))))) (q (q (q (ReplayFast.packedGroup 6 0x7fe01a803115fe300462241fb805e353c03e8e6283bf00bc699807d1c05076e1d48d94839332ec61d81031b0d071e00882311b8106be2ac889c835b02f41c187ee82bb17ac0554127815600442f58d52821b03d44da40fb81ae2192079c02f185e30e41c0894a80db15640d7406b888e07942fd91ca809b00bc43e4047850624f2017c02f001a011c176802e809700740e8821b28ba064201bc6af067247aa017c06b06b6013401b802f008e157c276804a809b00dc023804d235208940368b670a0615c4932406d809a00dc1129205008e46a410b83af22550136026835b008e00dc0fe8011005e13b4086839507fa07ec6648a0c809b00dc017903d0a060bf40ae4037805e2ee40178bbd01f601b400e804d005e01ac0fe8bb50b9e10a42768bc1008e00dc079804681f7071c036c02f008e01ac00881fd00da03ec50c8bdb17f225041e790a30dce1b7c7b58c0481f701ac03681fd005e13b450680fb021b13b40148033085224b4923894481f70f44008835b1f562f6415881ac80db239c035c02f010d01360178047179a01345e283cd00da007403581fd0b9e24dc55584291fc64184820871708660e6428b942080db00bc5e684ef178e07f42768937005200445e5835b141e113c3d58bd280d700bc43d404d805e13bc4738bc6805f13b40368e0b008e00bc036804d03b601ac0fe81e9006e03ce2a885bb1926184413987eb0b5501ae00882531c7a390c71284390a6e324c3b08c64809b00bc036835b008e13b4035855f009901ae0ed802f03fa01b427681e9002238146f68439058e00bc008806d09da03cc70281db1bda10e41bd804700d62a5c29b8a250bf20f02079c02f024e01b6017835b008e01b450881fd06f6072400e8217235209cc27680f303f6043407d84390e0226545cc88fb087248fc0008623265612243278eeb07964e6407c841908f2118207dc01106b60e3a079c4ed00da072410b801d005e0d6c0238a1103fa03ec0ef803d0872238407980fb06b625a46668e56839300bc1ad804700da07f427681db039207ec21c8b59199a29aa0fdcccd1be9077e6668e2c839313b402380110abe0eac4d481df1bdd03ee008835b199a392a036c047005e3dac01781fd09da011c07d8037039201b40fd801d03fe00a410184391732426c70d4203808e00dc6fb8df50a6e324c3088c5104e62b5c14d844d04da3b9487041ff9346043421c81ff24d626aa0ffc40d125507ee1ad80471ed6011c0fd802903fe10e485489691ca507fe71683c70c2212449e08ad683f726ec4d991dd138101b6276801100d9076e473802e839300bc13280fb805e011c7b5802f03fa239c00880fb0392268c0148a5f1bee1eac6f841c988722d645cc837c81f713b4036c0471bde26a485186d10e320bfc707406786762242017c4ef005e37e201bc01d2132086c11d81c503fe2172017c047005e154c01b8681035e019c2778deb1bfa37ec1e684390e72113486786ba80cf14242f8822524c900be0e4806709de129c01b804700da4814925822504e6380c5868deb1bfa00bc84d83cd132a37ec0fb855507ba20fa036c4a7006e019c0ed84ef039201b427691a904e6011c6f58e010c4626547ef85510b763bac62982930b5a119c192406d83b6011c0fd82030aaa039c3a78dea80cf00dc00e8047213201b42778e03006e00740239099094e13bc0e4822d03f646a4143821304e6019c6fd8deb092210e401e83251de21bbc17085a50c9e065c34280fa83f7097c7318e951d1e07ec84d425f9bfa37ec8ee8dea845b011c1af855504be32cc101ce03008e37f46f589a518a60f3414d86bb192609cc05a81f70866334c07481e4839300dc0e3c04708923f3a0d1d1dd1c69067e00e81d1040a097c2e4406da40a086c1128067063e0364119403789de37e4023806d034607240cf806d09de011c0e384451bd60be42768203006e4caa101c2cb1d11068e11484b90a9a068a0cfc06d2176011a036c06d033e057602386bb0a9a140c1d98beb1e860e4400982030c2205743d3920c833f01b40cf804680db0724277806d04590b2e4e88e8d21463032036c0470d760ecc03683b9087237ea036c037008e155453085a101d201b2116c7a5039307241ac804709de37f466686ba83a3080484b41c980c213bc27681c9045a0d6402381d109de00dc518837683a300841ac8a8f068e0742116ccad0393008402392d320ba111c07384b307c612fc8e58470835b1eac5f04141980a0d1c60140f3805e18ba050c2eb092a494431192cd0cde03ca035ca8903fa242a023c06b001a011a035c06b010f13bc5db406b808e0d7427786bb1bba37fc2858cfd04fe07e470183751f7210ec5cb8071010e06b40588dfd1bd6179c01e86ab0f02050432a806a810f011c2778ddd1bfe1aec0fc83750a160d7467e8e031f722e5c03883c3134a021c6f590a30d55021e27783c3134a37746ff80470d7607e41ba850b06ba33f47018fb90042032c1168dfd010e2c32037c0292599011e02382bf039238245dc832d1bda10fc6ef80a1008e007470384ed09de382c6fc835b002207f408683471c0a269c5878e0d00de119466a87270e4a194ca0a8c5484bf0d7c12f41c9865a011c00e84ed09de07245da8bc1176e0d6c008834717762f0c15f82ca8393011c15f84ef09da0cb4023801d07b2) (ReplayFast.packedGroup 6 0x686649835f06b20d6c22583031146200a03bc077001e005c0d0835706220c4c04f828f034712e43dd41a1871e010c009800f002e050c2de82f905aa13ec0d0854d030a068c04f88a5096605c20d1c20d0345081e7788e2283470e3c1af835906b60d7401c820709de0bb47198bc71c62068c711420784e602ac10381cd1f09081e16a87c30fa20b0c3ba417d89ca15fc18a857a80ef01dc10380db002e05f203bc353071e005c06d82f506aa0a2c009835b001e0d7403b8099096605c404581a11146223203bc38f05ea061425b83d900ee20ba0bec00f25dd040600780170202036c12a92ee82030d7c0e0824880ef0e3c1f1404380860d341a8807702060e3c2de8101043a0b341688235107a0a741af835906ba12bc258814f030a324c26787a11006213c0be8782853b0e3c009800f114e0bd41fd410189de040211ac4e5117d040602180770b7a040c272883d115a087416882cd06b620f46498777100e1ebc0808778843b16f41af84e506b63de2081c35f09ca0d6c03d82d71ef101ee16e82df0b3d01de276835b00ee0d7c0e082b906b611cc2778e39053608d440e404386be07041ad83330572040c02184ed043a01ec1ad835d09de38e474d8e8505361244039882080870d7c199810303820ae41ad847300862074276823586b60d7c10e807b06b619a210ec35b00ed010e1af835b06ba010c10e829d11820a6c1138c87159a4a64651421d86b61862021c35f06b60d7411a821d11820a6c1138c8700862b3210ec35f06b61e5c636410382060e3c06c800f043a065c12380c2843b0874009800f06a6046a10ec38f07be08741ab43df802e3e84260804886670d7c0e084e506b6003c1ef83fd066602ac06c80c3032e0acc03cc7b50c160364009800f002e01e2199c3fd07be004c007801700fa0ccc06c80c3032e01e62088079002e03642088013001e0bd419cc18502e10cce1fe835f0382004c007833905660614199433980fa0ff41af801309ca0d6c007801702160ce4206835701b6229c208c00f030a165a206c013001e060c0b4816b06161026259809e86730d7c272835b02160ff4009800f10620ce43da43fd87be0ffc1c783fc87ff0d7c272835b001e03643b780c3048614543da43fd86ba0d7c257829107f70f641f1882e87b30d6c440425787b2095a1f1c35f06b60d7423f43df87be095e1af81c1002e0f8c12480db04ae4c021f1c35f09ca0d6c19d86110f690f7e08183d98026003c00b823f048e01cc1ab8079830601e4024410386ba022c1af835906b602dc0818cad07a30a441ae835f095e0d6c2498881105d0f2e40587cf03661f9a1e3c3cd1b950efe06c800f0d821dba16bc2d1059e167a157c2d705aa167a12ec3130091090e007833b067a030a10ec25d0b91075682b8dce838346340634009803607cc004418f88b20f0a004c503003607540c7821d19da00240e081c3216e075a10ec2430036063c157821d101d0abe0df91ab0519090e00d850304460efa0c7c1d5078e140c00d85f7031e48cc8c285c1044248c41ab41d5878e090c0ea82af14910f1e00d83958a06097a07bc82307f902b60568395005e2bd40088b090cb24ae40178af50cb20f1c00880f6878f00440178af5231a04fc1759199218d02b61e38011163a00bc57a80ad256d0f1e0178af5015a004407b8395005e2bd4008918d218e0a4c58c82eb04e21a941d7862487870a7c39543b987860ee450243c380360f0600e918a87732cc41d98b3d00222d349298b59001a2d121d9cb3107662d3422084ef1606006c1dc8f7115950ee61dc892726162ada1dcd18d00350ece1d983b915962cc40178b03006a0d7c8c6892709d62d542ac839d00023b34135909f168a3f345a843b9876600bc5818441015b463405643b3803649b21d7cb0d0056246a09fc157027e2b121cac3950036156c1d5c5090bed0e565b48011071e4a0c57d438f805e01f405541ef83de46ac0df438384fe1082028c05100350e06034860c86fb0bac706410398aa377c6f681031c090dde0088d9c86eb10cc11488b886e310e454a42a783be36220f6cfd3055a0d5c15382ad03da0762196cd8d064b00f46c342ff803647c408c42db85ae0b6c0e142f9859a20d217bc01d1fae1d5411d42ed83fa38ea165c55b097610ba163c44b056311cc45c8155109d03b614780c7002e167c02e80ab012201f445c88030f061e8407180ed17410a1e42a80d70ecd02de03e802f076a02dc69a426583e6094a12fc5f70aae17dc0f9855304a748cc8c2824e841f182c1074195832a08b60399028842f0eb456741b583e633141ac909f246646142b785c082bb031c68d40b789de00bc03e80ab0b860ec40ef81fd12f200a405b85eb1a724b9c69840b780fa00bc1d881fd12f200a40da867f016e34ec9f88d30816f00bc03e815c808f00bc0068029008e07f44c54047808e00340fe82f6808f00a400681fd13c60ffc4e0924701650106276802f00821344023800d1d5d011e1d38217005e010426880b31cad01061d382170082302430e89470bb22f4a020c0b70052011c0068ead074e00440208eb2808f011c05bc3a7042e18744f98283045a488405b422d8c3a25844ca89c0808f0e9c10b81e3008e4ab44144047802218741d3821717fe3acc02389ea842f00bc109cfb10155080e624843b16b9)) (q (ReplayFast.packedGroup 6 0xd6c0a185bd05a23de203cc0490c16184402e80a300860d7c0e08013001e01e41a882f501220aac91c883106be0d7404584af03290246024860b0c2201e41a882f5002e16f403980db09c201dc02f854100ba028c1af801309ca0d6c00785ad08da04a42a6918704560614204817080f30124308807301b60d5c00b800f00f20a3c0d1807a80f30124308807301b60d5c00b807900c6138403b805f0a82182c02e80a30156010c1af81c106b20d6c007835d0122031404f831909e2041410e8096818b028c055835f06b213941ad835d097e02ee25c809b8b02025e45c8803108e1ddc1fa82968123060c04882b080f747bc8b340798092184403980db04120d5c270807700be1504279858500860d7c0e08017031201ec03c82b280f70124308807301b608241ab818909c201dc02f854109e61614021835f0382139400b85ad107a01e607e835f06b2087411a88b9051e1e8442b878301de04f2039c4e100ee017c2a080490c16010c1af81c1001e005c325854d0a9e41941af801309ca003c1ae84bf096612e4260857b012e08ac18581710585017e024861100ba028c080405d809201dc021835f0382003c270835d00722bd406c8ecb018a017c7d2805d0c1601cc33a8cc30ed9017602f8077001e036406284e1002e14f403c811d00b901e627080770a7a036402484e5002e192c2d5407386ba0d7c270860b0a6619d466180fa80bf01dc7658247001e0364062804906be0704272835b02060acc3da82570a29012603b804306be07041ad80750072017c05180d91d96012423982b902aa212440e87690816034c32487510dda01cc431853301ae217a039c4d30656182427583f8809301dc02f8ecb048e08fc06c804306be07041ac84e509c20d7400b8fa504aa050c1ab830d009214f432584bf043a05f445c807310a6176c661404980be01dc7658247047e09540a18357061a003c06c80c51f4a028c021835f0382138400b80390a6648ec06a85c10312355c45d804880bf01dc00784e1002e017c2a787db0a81017e03d807906be004c1ad805f028611ac04d8345067e04c204dc35f06b611ac0e08013001e0ad41ab8131230e046c91d405f80f60d7c009835b013604b403c923b002601ec02f80ab06be070415a82d3059a454c0d080ec8137004c03c807b00be02ac1af81c1025204ac15a82d3059a169c10480ec80bf0d1419f812880bb017c27a805c80f701e4021835f03822bd403b835b08e6055491c88490f7202a405287f30ed20d0c06d824880f3010c1af81c100ee13842a2853d0bd2096c9ea8249066a0d341af81c115ea02ac1ad835d051201e4239815510922074415880704d20a5c1fa8d9880f30d041454077a33e02ec03c80d100ee026c021835f0382003c27080170072028c06c80c3033201cc03d85310c2603542e08fa71176459417940d586be0d6410e823511720a1a03dc0bb00f2034403d807306b60d7c235809b001e03640618199077e028c03b804303820d6427080170a7e192c10e82351172066c3f8884f0ece216c40d84c7049a164c11b40d1817601e404d804306be0704272800f09c201d48cf80a301b2030c0cc80d50a7e034408f91f90b3e13cc2d540d586ba022c1af835906b614c430584af0522330c417876d10ca0d243d685a50a961e7c32d8d9a81a3036427284e1002e14fc32585a8817701e404d80bb07fe467a05dc35d00f2022c04d804306be07041ad8075007211cc15c81550fe602ec05180d9018102ee1ad835f02aa11cc61d8af5031a06743dc407780f2026c1a680770ede467a03bc34d00f20d44179809b00860d7c0e0835d007203f40a1807b0b0a0aac2de8077095e330c43487f5105e20843c4848506460b0203dc255233d01e61ad835d045a02ec04d804306be0704272835b001e01d401c919f0146030c7ed819700f60acc03c80c186be0d6c23981550ed2207412680d106523424324407b86be070427282af00f6040c06a90df053902ee00980bb001e030419c40d586be0704157807b020606ca060c073233d02ee1ad835d045a026c00b80bb030a004c00780c102d502ee0a7835b001e13841ae807501760cdc0b381610ebe025c04c879306160bd420180a3058e14fc3fb85d701aa0c1c3fc42c789ca138429884bf0bb503061ad800f0132030c1de409b81360d6c1ae80c10805026e1ad835d013608b606c840281370d6c1ae84030136004c116409b8a6a14ec1ad800f09c20d7400b87db08060b1c04c809b258a130c291822a858f01cc021835f03821394270835d002e13041f684b9097e012496f85810bb60b0e661819a85630d7c1ae84af19860f2a0caccc303290a5e14b8d9a853b0d7c1ac835b058d06ce1af835909ca0d6c2bf82b083370d7c1ac88b90896214a0cacaf51876066c68540ed86be0d6407687bf089503b6021835f03820d64272857f117203b440187cb03661f82096c46b025901de27282ab0b7a4a9a021c04306b6129a021c0b700ee010c1af801306b60d74039819501160a4414e83d106fa11fc417429d86be0d6c656428b86be004c1ad846b0261095606c835f0382004c2cf91a1025a068412182b480ef01dc1ad86ba846b13940be88a0843b0d7c1ac84e5001e112c25e84b90976027c8f7857c8343004c0a182cf025901de03b834b069a0a240d0407780ee) (q (ReplayFast.packedGroup 6 0x178201bc08300a6012c8528d8d276a36442a985f10f2200dc1118221050a15f41eb80950385020e05d80831b16121c255837520f602ec2558375090e012c6d5923f08361bcc36383890775020e0298083214a295a041c04b017629449b98a0a80a7012c05d850500a629440418a57276a3644275820f14b5020e1af855b09d1014e6c580bb0096014c6c88d871b1614149da84eb035a09646e784870c160dbc2a6920d23da045a029c053041e02ec3d9804a80a708a421985f1009641ec24384eb06de364a025c0d706b625d404180d701b200441ad80bb142236441ba808d03fa036c6d58ba3132209fca098c3f01ca014c57a80250bda113402540db810602ec04680d703fa03641c6835b142236446c580b300220dd42828af5015604242a680db079e0db436586c7076e0fc489482990a821754914926481b7295c52d8a0b07062412046c00d01ad020e06b80d92812362c07680b30022036c05d837506b6284407781c7011a020c61d40ef86b60e02046cd2b01c63722041c71b0e4a02ac041808d1f8103b651680d681b7035ca0481fd01b2004405d805901ca36ac5d18991187e424c6468db081b300441ca80c681af3624069c3950187031c1af80c280d303a4034801d044a46a420391752606046c14640bb81ae034c24683590176030c57c80d9112e366206cc0d901ae0d6405d80c30d022be46c8843d1b16034c246827d016636f46db846b042e264c5d28391087637242108c410f8e2bd206cc0d701a612341ac80bb0186348457c889681af123457c807d0176034c27688971ac503560938d5c81a713bc1ac80bb0186123428040c3a562046205dd0a50a0a2fec06983c9018602ec017843d1b1600841ac8d9101a223dc4ba80d501ae30040aa80a909d618a48788bae81af468c57a40d59b3a07fc5d4827f1fbe089c7ee8c0107ea2bd2069c0210a0a159c1bc40d1805e3622061c2611ed6225a05dc359256206d2052c34b067a423a035cc7905aa0b6416684fb0a5616aa02ac01100d60a5402a83c901860294017836301ce03a405f8d8b1b3230f40698cbc814b030c14a8ddf014a030c02a83c9052a01ac2aa84470022034404584b3085e039c05d8c3d1b32034e01a921e81a3015407484b30d85030e223900f00aa0f2414a806b0aaa111c00880c3005e0d8c07480bf1b161c743c780c1892e0302061c06b00aa0f2414a88f5089a155422380a50186004406a80d11db2034a06ac41501523622069cd8b18aa2ee419389a681a3121c21780e90116125c1758d8b18423152061c0550aaa039c89240a9882a02a2052c447014901562238ee3014a23d4223837309f2121c82e84231dc60a5403585550022030c23884b5063a47642c0808b00aa09cc144834b056a04a40c580c50c323612062c6d905d64d4a061c447073e13e2060cce50ae61b8a05dc011005e0bc490f808a815300d480640a589420462035c06b15f2004405f808f1c0501b605f811880d701ac57c8d9480d70044017806b00fa01b4040406b802213bc0db8447239601ac0028386813f081c72d409b80220b9204bc011074101de0068d8b173e01dc1088d8680ef187403b898c81234ed46c8407b868e36f203cc2e102e205cc0ba818b24aa09a408840778bd6123c57a407399222bd2033c29f08ae00d49228fdf01e23f9a007c00f195d017e21f827d26221b4436686550d4e1c2ca0a80f900bb09bc136856902760c0202bc4392241012e31186511fbe450407c4049801e32e2021c4730e5d005e1e38dc0801f005c1ae835b06b20d7c0e08043005e003c10082db0b3e017457a400f86b60d74033804b0092003c91c834100f5003e021802f06be07040248af506b6019c007815508e6012c61d80170f72017c42480a9014a1fcc3b4833b103a03fc3c280570292070a02fd19f0093012c12380d90096090c051835b00ce0d7c0e08043005e003c0aa847300ea00e406087f2801f012c033800f0092036402f80c3032e0ffa02fc049048e012a02ecd8d1b12362c0fa8d868097019c021802f06be0704009835909ca0d6c00780170096086c0c8805f00ba0714189829d0566042c0b48d8503923632033c04300ce01cc270807700f20d041a2919f0a8901e6039807700260d6c1ae807902620cec19f807b880613842a2407980e6468203bc0d90332090c1454073801e012406c823300bb010c00b821b032209740e240498086012402e8067840a08ea02ec35b09c20d74308805c80bf010c00b821b22d20642024c049008600bc1af81c100261394007835d0bd201cc0c8834100ce017c0b98cc30b76066a02fc35f0026003c1ae84af030a05a2024c4e509c2182c02f80730092178a039c04306be07042f483e480bf0d6c270835d0c160176201854480931384272860b096a1772021c35f03821394270804300ee012402e80a300be151429e85e904b609241a68341066a0a2403985e3096a12b2039c35f0026003c1ae8073234a12ba039c35d06be004c00781731986324c0cd405f8092184403980db002e01e4048835700be182c02e80a300ee010c1af81c10026003c1ae818900f6025c0b891871986212c3fa80a90f79025e0c480a301560d7c1ac84e506b6003c1ae830b06120c3c05d809e80f7028c055835f06b213941ad800f06ba12cc25884b500f6026a048c35f09ca) (ReplayFast.packedGroup 6 0x351c02c8cb0813b027401b80e700de378204ec27b00b2035c061807d013a01bc01b80e701a6034474740d7818600dc07280d6813b030c05b806f006e0394073809d19ea035e0b684ef07b90276061802f016e01bc01b80e7013a02c60698e5b001a06aa04ec0c300de051c0588147018601bc01b80e71952051c061802f016e01bc01b80e701a6357403e827b17060a8c04e40d389de030a068c3a905d61a947c08a47101902de05b806f287613bc01b80e70f6e01bc6fd40c380de02dca1d40b189de511204fce3d04f62fba037c09f000a1d6404f803d006e02c46ed80c3005e07f4072803d011601bc6a8868712f901be072803d005e022c073807d19e601ba061c00d013d01be0fe807d007a01bc84e895d0d4a00a449c83a9139901be03e8bd7138a39b413d82eb00dd02c605b8324813f02c406880c3013e00f405b8d871b0a2e7c13d80d31b1609dc01d8a4d26b606e4762868b005619044c68b411d81034e01e8d87000a034a058c0d10186027c01e80b7000a02c46c58d8701a70e5c31f898c8163034c068803701ce057406880c3013e02dc0098b9f0162263401580d7149a103c2758d9501b2364a06bc09f016e03440618b9f007a361c005821f1dee36543d6843309d612547dc8ef11b2617e46c840b1807a361c058803d00c2361a069c0d1016e3612068c4ef013d030e04f84ef016e0f4a04fc899007a02dc01b80e70186388c47e81a51b4e00bc0fd8d4f092a0bac1d48fb904f6027c35286a1048210d433886e50e7a174c0688e59204a07dc0af928d066210140c940d1807a13b43e48e60818702dc0688d331bba02dc153849501862edc175827b0752496435284330ce23bdc7798a60818737e4061803701a634cc002807d042a00a406b810d1c75035e0718005042a124c07280d704f60d92071c005042a01f45f680f5082d035e03e81cf0c65034e05b8d88818702dc06840bb80620eba05bc03701ce020201bc0bb189e00dc069807f016e31cc02c8c7e816f01fc01b80d3016e030c6388011035607f4063849312a62b8c61d40c380fe030a05bc07f189e02dc02c83dc816f00dc2bc807f01a631c45d6801103fa031c4a98c3b005201f45138c7c80ff023c9d34037806e01fc0028c3b2316035a01bc07f002200dc05b84ef190502de03f80d301d200bc0458c4f00aa104c62a93a3016e309c3498c5e80ff001403f84ef0eb2314a03fc081187500de03f8037071e004c1a3800501c630ea01bc0370f6e314a01bc0bb01da034c01b80ef89de362a01bc0bb00fe03b407780370e9613bc6268abd188a0fd41019178806f02ec07680ef00fe00dc10b824f0416056c1a7920e81df01549e4850309aa02ec0768c4f00fe02ac069800501de30ec078875918fd03c6059821881df02ec076850309aa13bc8ed40bb800a02ea03fc00500fe02ee8c580a9805e30ea03fc50f015203b461d80ef01d602ec07880d3000a30b403f81fd0a8e03ca078c50f015203b461d80ef014600143ac80eb0176053c0698013000a31fc6408b631912124407a83a503c613b44008c87199a3212077c4ed05f503b608c874b018d02a604784ef06f603b4054808f23b6034c62180130e960d1c62280f5189903b60698c43000a476c3a580ed188a08549b240ed81a6310c009874b199a0d1c6228d9107de3132069c0ed28f20034069879481db034c00280e3a316046206dc0bf018d034e0fc80d281b3143467e404b809604fa069c0d301b2036c56a8c3a81b7031c61240d981a606c40288c3a81af0044209943b011e314a069c4ef001a314a061c03d0186016462940c398ce00446314095800a02468c5808e811b104c04040838f6e36aa040c0052316031a034cd871e564f8a029c01104623672025c0a30062055c0128954806f0d341aa8249241d003e28280bb00d2020401b804b01a6003c1ae8cfd00a636449da87b280a701a402580d31836003a025c505010602ec04080691b2e00dc9da8da109d6083c6d140378102104c03480bb0a0a012c0698d971b1200dc0bd8d91086e0244029808d149e08f45d0898f050600fc34593f117ee118c879408d80d2012c05d80d31b2e14146c4817b1b220234040409180d2012c05d80d31b2e14146c4817b1b220204209803701de293c046c00d084a362a041c25f018502062828083011a097c040408d84b2023404180690a0a097c6ce408d8106141412f837b00d21414046408380d21414061808106f6020c046c00f06ba16dc67e81d48107030c03486811b3902060348d8900960dda029c0c300a601a6017807d076a01a40d48681196101a603e802f076a141403484ed01020d6c0fe8cfd13110206034807d005e05e41c7807d005e02042a685570c161444430849f071501a603480bb0a0a01f401784ef09da353c33c8d5880d300a431486f900023b341c7807d005e141427780690102083c2ab854d0c163584288849f078a091c162406989da01f4017835b02f61ad467e8d7e80a702ac68e845f001d00de6ce803d1b2d003e01b80830096003c114843326e2003c2038d8c801f02ec02584a501223644282800f21aa01a402980e305c212f496680e906be0dec0188c9502de2bd47a880a8801f2ea404680352686003c622408da76213ac17092131b9d020e05d8d86806f02ec01b8d8680a7112c2ad80e90596)))) (q (q (ReplayFast.packedGroup 6 0x18c8078433007200143ac803d00b201bc0058037002634840308d9104fa372403d4061986600e2021c063006e03f40304039800a018c3ac803d00b2010c01c88f7132500e602c803d00c601ac6c5803907b61a3a01cc00b00c600f402c806b1b1609dc02180391b22019c0378037126626649b0911b08c901ae0338063001603d4021803d00b22632021c067011a016401e800500c61d645d28059007a00e46c88067000a018c3ac806f001600dc09a843b0a5a194c32787270dde11947a28db904ee362a01cc00500c61d6401e805900de002c209803701fa01ac01c8087213205340488ba5026a025415c8155008636f204ac0370016104c07e8063000a1d6402c846d01a50246035808d00cd021e0338087000a018c3ac803d00b23484046d195012901ae0338087000a018c3ac803d00b200dc0358d21006a1bd404a406b806e00f402c800500c603f484c81e71319019e031803d00b2019c47b899e80cf016401e808d006e002c00280630eb236fc22b9195204e3644037841301fa019c09b806b1bb1023602c803d1761021e01e80591b2a00dc005808708ae018c01e805900de02340488d911b1e02542f391950c4e25c44c64095806e002c22b8063007a0164002919121c210cc3ad8d8a812300dc005808708ae018c01e805900de104c2758d930f9202c46c58b9f05261bfc870408d806e002c0438457007a0164031827702fe362a043c00500c61d6401e80591b11018e0058059064a00f60318087001600f45da408789de00bc03780370536018c043808d00162de4352807d007a37ac031800d1dda002c01e81fd139a27148709025089a3e8c48f408d80de09ec46e8036810f002c01e80370156353c20f8fa312fa11347f44063805e00143ac84ef1a6601bc01b808709de00143ac829b16f209ec68886a511ba077432980631349021e0028759010d0206037801304f61ddc5188d6480df001403780810eb2129a040c0591b0901be39d800a80d70a4c0584059811a002e005806b00b20044253406b80d6002c0178059002247fa035c00b09de0164074801119a601ac00580590022077a035c06b001600dc01982a280d7002c03e8037053600cc02c80e9002218cc8364065935a01544d1400b8016001402c806f01220312005cb9f012a0164037800b1a360314032806b006e00d431286a50c4219b44c686811b161eb46ca80a7203647ec5268d91033e2bd2032c08101890186032806081070bf4280406b81d2258c0418d8b00d603a447b8cbf006e00d48a48cc7079a42a4820878d25fe188421983991b221c2428b406b81d223dc65f8037006a03f400980051456020c6c590bf079e18846c886c70aaa07449518af519660c7a005c095006e016403780c501d2002c02a8d9104fe026468d80cd0f1a504c0e5806a819b01546c8827f006e04d401a80052072188496692552826197436381510866044c77b8379070a3c5c6c5409980aa364413f80c501d200dc04c8ca502b228e204cc0551b2209fc01b809902b2293204cc0551b2209fc01b8099073228cc917409981d213ac665806b8ab2015401b80051e9e07740e1916d00d60a32005c05900de03140748d870016346c65d839d149a00dc0028159214e3d3a005c0c50016346a041c0e90105002e1ce8037006a001400580cd1e9e41040ee83c9038610c404c40cd806e0e740668710812b016403780c5012a3612062c011000a362404ed18b1a6501be02c8011036201bc047809d0d02380a05bca33134902760d8806f011e016407480110b86169404e801b006e002c06883b10116125c05b81210c720fc406b827b1156031401389a51f3e298206bc1b1011e00445db40b78362023c02c8011016e2eda068c06f013a004c02c81b102321564274808f00220e6c0d8808f00222edc0d8808f01d200442e185a50232006c01b80fd04f622ac4068f81004e077415e81d9134a0aa42e4409d80b206c404780c280df36140d8805901d20044037808b1982020e0fc878c80df01bc02c408189d607e46c9406f973e00446c4803700de4b6c6c986a528a2076a037cd89173e09ec0b14059810201640378d9d005e351a037c08101a2020c02ccde101a2027403780591bf5027606881d28107035c04180591aba00bc6db4083810202740418db6813b00bc04e40d7806e03f40758081175200bc9ca40d189de034204ec09d1aa50346068812f01022ea403783610659034601780d081a7154401b80fd000a2352068c0052316363204ec09d016e00bc27780d4813b00bc0088055013a13bc3c540b7806e01bc05b827b01a2034c14d84ef04da1a9432988dd1a22077403180111349034e0d880d301ae038e04780d989d61d2c6c940d7802206c40768d8881a7034c0088d890362202400d40d381d206c404784eb01a6022c0fc8cca81a701540d8808f1b2213ac0098d8f1b2607e41a38d8b0d263652068c011036203446f5808f1b0d034603e803701d200442778cf12502398a05bc06f016e030e0088ddc816f06c404786b280df01bc71381b1018e367400284ef0eb238ca037c06f0362031c6c640b18f6e00dc07e85510b763de2031c005075a403c2a48062813b265401b406f8e8600de01b80e700de02dc061802f0162030c05b806f006e039c04e8bcb09de04e204ec0c3005e01bc01b80e7013a) (ReplayFast.packedGroup 6 0x4e45789ae800f00cc002808f017e0d7c52f918d03e6241c2758a6b0ab20c6c7d9850b213e27e453183f314cd0016008800514c200b40038012805b00440198013005a02fc6f5402d805a00cc8c68012805b01ec01e80111bfe269401380010c9e026c5db4013800a004c019803d0022006c520804912fe2e44013916f00a20a4c03d942d1ac100163408013006600f40088d33007600b40028b0d008a017c02a8dff176e09fc3f28e010ab202940f880b680bf00446fc8deb079e01ec6ff92ff176d0116008802d007637e470180131a6600cc01e8003003200843128629134a37ac5db86a50dce017a002c02d002200ec6fc8e03002634cc019803d000a269431286290d4a1b9c0228003004237ac5db805f8cd606ec8638cd3090e0a4c03c8270808b00440198013013900160168011007637e470180131a6600cc1af8019000a334c24b87ef008900b6008803b1bf2380c0098d33006600f41af802d004e2c344d28019000a334c2d28497024201160f88dea8077004c0088d33006600f4022802d004e2c3401d89a4808b00440878deb002634cc019803d0c4a1a940228071095246344d2805f1c0241a403c8bb680bf12a41d88011029606bc26c843326e90116008810f0c4a1a946f580131a6600f466985a520d238042ac84271bfa4dd4219806f090e453c5db403b80320202009c033019e00440098deb00aa37fc13e803b03ba4d3c95a403b808a00ca009c011007637e40098a61006606c408c8559019e2edc97d827b079e4d147b4868b08661b94920806e808b3ecc0674013802200cc0d88119019e00f400980491bd626945db827b008a5054328868925f64d12022c011086610fc0f0403b806606c40284033806600ec00881f90d7500ee01980450076017c68d8a4d01da142c06c8d8f0bea364427583e71b26098c6c3405f808a00cc027c50b010500ee01d8067006500ee0198007131a00cc022804f015600ec00a84eb1b0e017c5cf404f931a00cc022804f01be00ca027d193079222bc6c3404580223622019c045007a00446c48df9005e0a6c0198d33009e13b47008fdf0ab209ec13e80e901ae37aa027c011005e34cc01e807b1bfe443413e86a511ba269402490531619011602784ef1b16263403580e7008a012457a80731b2a23dc902914900f6361c1068d8f1b2214748858a3e80e701ac38780e6808b013c277898d00d6039c00c8d8b007a00d452680451b2a18a437388f71b0e0f3c33592a300e632ea022c55b06be1424022406b807a13bc035803506be13ac6c9855900f632cc6c8935b249101ae277804f131a00f4024806b1b2a362c57a83f5006a059437b8cba80d713ac5b48d92809f01ec01e80ef009e00bc6c8806b1b0e00845cf827f026a02a40538d92815300d422d83c2814f156451980a480d700f4077804f005e00d42758d930ab201ac52682bf01d5026e13f9416809f039c2778d91006a13ac13e86291d8a0d7c6c985591966363c9ad80a708a2361a01ec04f18aa00f42778c3b007a023c28584eb05fa317203fcd8b196e3652027c04f0136463401e85cb013601fc027803d129e1d2c62c83f303e63ecc55f409b8152013a03fc04f005e30ec05f8c50809f01fc01ec01118a500e60578500806301ec2aa835f196617d4018803d0cb2026c0f9918d21063ecc918852f0632471c2c48399086600e4008804f015a0ebc0128065134902b600080b11d9a299c1e7836680cb004405d403980aa37b41af807b006200f40f99231041a026c7d9918d0aaa32cc02a8df100aa157c52f80651fca2c2a018c02f00aa361c1af8a31005e36542aa8cb3063a00e4017855506be00c40568091173e361401785551976061c24b82eb0a4e030452c8433214100c601780111b120fd40188ed70162125c663409b855a0bda03dc07b013503a60088d8918a62984019806a80f701ec008801b22de3ecc047829303ba1bc4699407b805e03a403d8c3a81db00441af8d891b2a0d1c28040e981d200bc008807b1b1103a601780e90aaa01541af803500f6361c65980b11b1d01ee2aa80110cb203b4238807a81db40c40f9918d12da0154008832f230a15dc86381c3037e0adc00e834b045d03a600880e90072196409140e9802237e404780ee81cb0914841409b81ca03a41af8ccd0aaa0044075809b0be60044053927123e6314a075c0111b16362461d8d8f006a02c2074c01107d60e82073c0112411039602a80110f4a361a06bc01100aa2fa200ac2951b210016002801480f3001403c40d3800a20c2068c00503c9033600288a6818b00141f440b1800a20fa053c00502a5029600282ba813300148b54095800a1cd2048c0051a1d023600288e0810f00141bf4081800a1932024c005009101ee002842c80df0014217406b800a1682003c005000d019e002884280c707a417140618022092a02cc2390855010e1a680a4807b07b417f4039805e362a01bc2050b2213f42a783e08027001435e400b91ce1342002c013000a018c3ac803d00b201bc0058413006e03f40308d9100720554021806704fe3eb41fb818080cf00e40218059007a40ca01cd4510071010e01b803d00b2004c00280630eb2264c5d28135004e00e42e1800b00de104c07e82b902aa36f4239829f031e222c04082db0289004e005803700c6403c21992450086)) (q (ReplayFast.packedGroup 6 0x491c1f889151dad003e01780ab0802404c69840058052361c00180051b2a00ac5cf8d8d087200c45cc8d8a8013000c6c68077149900165cf802b0062362c002801700662d640fe8009131a293400e808d15ea0094982909b1976003c6c74009805600cc00280310012362c00b835b27c6349c1a380b2806700a46c3401780060014014802b0062362c1ba8f2b00d236b2002c003005200ac0188d8b00a636ac0028f6b106d0016001802b0062362c02981fd132e00a46d580331b9e098400b800520c100ce0018ba9005600c46c5805303fa265c0148dab1ed6364413f803f0d4a1c9c7fe4031801a00ae0038d888053001c6c488e7001a362c0fe81c70bd602ac059801ba1ee03da003c00306f613bc003802b1b1636341d080291b0e0d641a3801a8053000c01484ef000e2e7c1bd83a11b1a00ac6c5839d087200c41b58d910d9a16ec7758f45083249846ca402b800e13bc1bd83a10006142c1ae802b000e13bc5f58d911b1a2e7c0188d8719fa21446ca80cb15ea363c99d872708c900c6014802b04fe0fdc21d84eb09de4d5c98886550d4e1b34296870b00b900ae00386b280373654014802b0125004e00183c1018d001e27580071bce000c00380c703e600a498e802d176637846278de526160fdc0928dda800f000c06381f3228e00a401584eb06f6001c00d802d17823ecc0098b171c420374050812319ba142c038803126e637d2018c3db22fd00b60018659018d006e00180c703e6451c70981a70d6e3d0a003c003018e00a4015801b1776384413f80068037000c063801b177e4ed405f8bb48037000c06381f309d64dcc00d83031bea491498e8c508053000c27780291b1a2e7c4c6937311ee361a014c003018e46340f9914709d600a44d789351f660d1c98e891b1362253c06e89a70f924bc44d640298006031c8c689a88037000c06d40158006110a009c5090e610046017837b05d234bc4d0807d005209d46f440099b160d6c0078a110116256c6c84005804a009c57a92471875000e00284ef0186000c47c80110d7600160028009000623e404b40099b0a00161af8009000a004c048808f0069004e00488f9000a00b400d801d03e620cca374005800a3ecc00981f3011d00160098015001223e400180050061005605f801a802700d4004c119006607cc8c68fb30012030c8638293002237fc01b942d176d002608c81f3001200740094009801201b43324009802a1a641b084eb007100160028a5d0012378a00ac4eb002900e60028e51001238b2009c013038500de0328038802700dc08c80bf0232462c08c8033231a19f407e829304e6004400e81bd048a004c6ee8fdf007300444d280251619004e00984eb1bea005600a8a6a8027376c00980090d31004e2758012806f431c08c4035802223e40018ddc806323e40018dda802b000c47c80090029004e0028e5111f231a2004c013090e002427581ad006207e401d40318022377c09188f90005004e0098009199e000c2b188e2802700d403790d5035e0f5401884eb1bce38841f384ef002634f48c68d92806b0f5421984eb06be00d418b856326ce2c5a01ac433007a00d49ba4031801200c466d80370172382201bc3d5006e10cc1b686cb0d8e00c40048cdb00720d841af92a307660c5c0228c5a8063002402183b100620c740454045806a489a021c03707aa10cc14a8bb90062377c69a827b175500ee66e84a91c1500de1ea803706d21b2c363803b012a121c05e80090aaa010c1358cd48087025400290d509520344152403b8012336c01c81af05dd00e624384a90376382201bc03709d6387489d80031bc900de03a800907320e742aa831d12ca00dc135808a801313bc01c8d850012156c1d5808e801300e40048de8807313bc0048005000600e401d80431c3636541ea88af231a26c2021c00309de00e4387803a8073000c2778009000a06c40478d8f07aa00e403f40098012125c0d6403b85fe346a00ac005169100260048015000a23e45a4401580120f5401d88af09de005402188f9231a041a021c04f1b1500560478d1b1b160f9c00a403b801223e4609400980ea001400180091bc6313c1ea8035208222bc1cc89a109de361401b80508013000c6ef4005800a002400883a31b1100261af800901120462004c0e50011001601d8005011e000c47c896d04c900160028085005e036201dc0050022013401d874b0e6d00ce2aa826b0061001627781b101c5000e0198005011e0f04001402d818a01ea001c0030066001405f808e800f23cc7ef40038066001c12c8005011e00b401e803525b61a942758df5106623cc0f982711fbe0b841a48273037e070c11080030086034a003c02d007a001401a86210d8e001c019808f03e602fc6f8804503d63ecc5854045800a00b4340803d25b61a946f68033000a023c8c689a31bee00f48c59083218e000c19d8293176a09c40888657031612a4066402d800a001c019808f005a01148c681f3007a001401a80011d9a00cc2758049134e171c70340498c421b1c1e792a3002602c49c840138ab2004a022c033000a00ee04781f30e9625b4129402d800e00b42ac8033000a0b24047402d807a00cc002803509d60004766808f005a463421389af0b8e3862016c005007a00d40008ecd0066023c2aa918d09d638744d793111781) (q (ReplayFast.packedGroup 5 0x560018001018e07cc7d9800b0036003486382a103ae0a4c19d8023004e005c1cc801516161a341dc8f6b16262c4458791dd1631005600180010036031c0f982a103ae431c19d8023004e005c8c5801d0052083400a826701c2297c7f28df0802b000c000801b018e005c1cc800d231600748c6800b0056009431486d1002900ae001800b120e269c10889a88053000c000801b018e07cc15081d7218e0cec011801707323f4c1ab8293231a002c0df923104e60c5418483051fbe09b429a85330a5e00943528f0112061b3c776844d0aba177c243841d138e45444f34027844209e2011c003018e462c00e81f303ae0d440f791850b71006e0018001018e07cc7d9918d0016001c58689a51bf600948c580bf003a37ac530805708724dd41cc85911bf9005e00180c703e6075c1c98535238d00561b4836b08720052009c0030002031c863829303e60a848c6800b005a004c00b8def1352236470840178006004c000802d0b0a031c863829303e60a848c6800b0606005c4d68df3004e4faa00bc27f08a602d44d140138006000401680c703e60a842d790c70526463400584cf002631449338c5a8027000c4ac8c75192e09fc0bb8fd48017000c000800b002e107c5dd8bb9126a008c5da947b15520094009801a8047000c47380c6803733245138fab27e2287c1e68882802f001c5db400b800e0c82000c00700022edc005827b00162e3c002400b800e0004002802f1a650006002802f0002005c5c5802f0156002c9f68230802f001414080050002002c01782310046006c00b80b308664c8c5af893513d2237200dc0050002005c017800b0462008c064882316fa00140008017001602cc03e8023005e08c41ad84ed10462e648308251079a33340a04017971e09f400b800b016644b41f8807d004600bc1189247085214dc3fd8c08802f002c0599221073200bc118827b087223fc7b386a5002d002e00584ed001a07f40318be71771002e005800d03fa13b4017898101562e4c6b68fa3248e50bc2268c2f0cbe0a6c08a4017839a2de2005c00d00060d84276802f1ace3a840fe8bef013e276c0f188dd256a322c149853724420264225828f06e2016c44f400180060014276802f000e000411880d500c2003475081fd013e43dc4ed88dd1915000600280170002003402c802f17ae07f44e28d5104f6078c46e92b518e60a4c29b80991cd204cc8e74001800a00bc1d38213001a00140fe89a703fa13b403180010d06078c49e85d9268a0b9c0058bf4802f0014011800f0166005c2f5801a802f00140078017004601f44e68be1008e2d3a00bc023001e02cc2488617225a) (ReplayFast.packedGroup 4 0x2a001c001800f000200140558b8b010e023421c8d3516b228ea002c02f000a462c003c00700260044017801d0012431c841833b0016008c013400b80162ecc001800f0872004401780070026007400480170732420c00c800b048a00345848057004a15849f189a68023002c0008d2e8007000c0058de0801f003c00880030002057401080328023002c6ed400f800e004c0078001800606c4063800500fa00b40188029003600046fb89a31bda12440038ae300250006001801f0362031c008800114b90046001802d005206c40638005000e00040088012805300d40158028806b000c0d880c7000a07f42778012806300d40518030806b000c00d81b1018e0014016802b002607f43808035144e269c6ef84ed0bb2382c2688e08806b000c0d880c7000a00ac009807d008100c60018007002618740d880c7000a01f4020802d001a17ac5878701144d007e018801f0067001c3ac80128063000c0d880c7005a00c400380010006004c0d880c7000a01f46ed8de927860ba2018c0030362031c0008bb2805b000c0d880c700023782015c0030362031c2778005800a3612014c00d0025006e0068015800e004e6ee800b8006000406381f31f660054009918d263a012c016800b000e188c32889a51bf6314c6ff81350a59)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36042 : (runProg 6 (evenMask 217) (s36042,get4 s36042 0) p36042).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h21 h50 h51 h57 h67 h74 h85 h89 h110 h114 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s36042 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z4442,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1029,Z6893,Z1029,Z1029⟩,⟨(R u119 Z2022 119),(R Z7284 u74 74),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u110 Z3204 110),(R (R Z7658 u21 21) u85 85),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z4904,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1324,Z6994,Z1324,Z1324⟩,⟨(R u48 Z2259 48),Z7363,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3464,Z7771,Z3464,Z3464⟩⟩,⟨⟨Z519,Z6643,Z519,Z519⟩,⟨(R u32 Z1532 32),Z7102,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7456,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3733⟩,⟨⟨(R Z697 u46 46),Z6798,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u51 Z1773 51),(R Z7197 u74 74),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R Z2997 u114 114),Z7565,(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4094⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4496,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1138,(R (R Z6920 u21 21) u85 85),Z1138,Z1138⟩,⟨Z2112,Z7305,Z2112,Z2112⟩,⟨Z3321,(R (R Z7687 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨Z299,Z5455,Z299,Z299⟩,⟨Z1378,(R Z7037 u74 74),Z1378,Z1378⟩,⟨(R u110 Z2329 110),Z7396,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3557,Z7801,Z3557,Z3557⟩⟩,⟨⟨Z548,Z6739,Z548,Z548⟩,⟨(R u32 Z1573 32),(R Z7121 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2776,Z7492,Z2776,Z2776⟩,Z3831⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R (R Z6818 u21 21) u85 85) u89 89),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1833,(R (R Z7216 u74 74) u89 89),Z1833,Z1833⟩,⟨Z3037,(R Z7585 u89 89),Z3037,Z3037⟩,Z4164⟩⟩,⟨⟨⟨Z151,Z4610,Z151,Z151⟩,⟨Z1191,Z6950,Z1191,Z1191⟩,⟨(R Z2162 u46 46),Z7323,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3378,(R Z7709 u89 89),Z3378,Z3378⟩⟩,⟨⟨Z346,(R (R Z5981 u21 21) u85 85),Z346,Z346⟩,⟨(R u32 Z1419 32),(R Z7057 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 (R u110 Z2389 110) 112),Z7414,(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,Z3618⟩,⟨⟨Z591,(R Z6759 u74 74),Z591,Z591⟩,⟨(R u96 Z1606 96),Z7144,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z7512 u89 89),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3871⟩,⟨⟨(R Z932 u114 114),(R Z6838 u89 89),(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1919,(R (R (R Z7236 u21 21) u74 74) u85 85),Z1919,Z1919⟩,⟨(R (R Z3101 u108 108) u128 128),Z7605,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4262⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4686,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1242 96),(R (R Z6973 u21 21) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2214,(R Z7343 u89 89),Z2214,Z2214⟩,⟨Z3432,Z7739,Z3432,Z3432⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z6413,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1466,(R (R Z7083 u21 21) u85 85),Z1466,Z1466⟩,⟨(R u113 Z2516 113),(R Z7434 u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3665⟩,⟨⟨Z647,Z6778,Z647,Z647⟩,⟨Z1712,(R Z7178 u74 74),Z1712,Z1712⟩,⟨Z2958,Z7536,Z2958,Z2958⟩,Z4006⟩,⟨⟨Z991,Z6861,Z991,Z991⟩,⟨(R u110 Z1958 110),(R Z7256 u74 74),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨Z3156,(R (R (R Z7636 u21 21) u85 85) u89 89),Z3156,Z3156⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4450,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1035 116),(R Z6903 u74 74),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u48 Z2038 48),(R Z7291 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3236 u55 55),(R (R Z7664 u21 21) u85 85),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z277,Z4984,Z277,Z277⟩,⟨(R (R Z1354 u74 74) u89 89),Z7001,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2306,Z7369,Z2306,Z2306⟩,⟨Z3493,Z7777,Z3493,Z3493⟩⟩,⟨⟨Z529,Z6722,Z529,Z529⟩,⟨(R u96 Z1546 96),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7461,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3758⟩,⟨⟨(R u110 Z717 110),Z6804,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u51 Z1784 51),(R Z7202 u74 74),(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u51 Z3007 51),(R (R Z7569 u21 21) u85 85),(R u51 Z3007 51),(R u51 Z3007 51)⟩,Z4104⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4530,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1142 u85 85),Z6932,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2130,(R Z7309 u89 89),Z2130,Z2130⟩,⟨Z3327,(R Z7692 u89 89),Z3327,Z3327⟩⟩,⟨⟨Z320,Z5480,Z320,Z320⟩,⟨Z1395,(R (R (R Z7041 u21 21) u74 74) u85 85),Z1395,Z1395⟩,⟨Z2339,(R Z7400 u89 89),Z2339,Z2339⟩,⟨Z3572,Z7811,Z3572,Z3572⟩⟩,⟨⟨(R Z559 u67 67),Z6746,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1577 32),Z7128,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2785 u114 114),Z7498,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3849⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6822 u21 21) u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1848,(R Z7220 u74 74),Z1848,Z1848⟩,⟨(R Z3046 u115 115),Z7589,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4186⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4628,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R Z1195 u85 85),Z6956,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u110 Z2179 110),Z7329,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨Z3392,(R Z7715 u89 89),Z3392,Z3392⟩⟩,⟨⟨(R Z351 u67 67),Z6141,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1431 32),Z7061,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2403 48),Z7420,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3633⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z6764,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u32 Z1642 32),Z7151,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z7517 u89 89),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,Z3875⟩,⟨⟨Z941,Z6843,Z941,Z941⟩,⟨Z1924,(R (R Z7240 u74 74) u89 89),Z1924,Z1924⟩,⟨Z3115,Z7611,Z3115,Z3115⟩,Z4286⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4700,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1255,(R (R Z6979 u21 21) u85 85),Z1255,Z1255⟩,⟨Z2235,(R Z7348 u89 89),Z2235,Z2235⟩,⟨Z3437,Z7745,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z6455 u21 21) u85 85),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1479,Z7087,Z1479,Z1479⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z7439 u89 89),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3675⟩,⟨⟨Z665,Z6783,Z665,Z665⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7183 u74 74),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7541,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4028⟩,⟨⟨(R Z1013 u52 52),Z6867,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u110 Z1968 110),(R Z7262 u74 74),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R Z3179 u46 46),(R (R (R Z7642 u21 21) u85 85) u89 89),(R Z3179 u46 46),(R Z3179 u46 46)⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4462,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,(R Z6907 u74 74),Z1108,Z1108⟩,⟨(R u48 Z2050 48),(R (R Z7295 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z3255 119),(R (R Z7670 u21 21) u85 85),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z287,Z5122,Z287,Z287⟩,⟨(R (R Z1358 u74 74) u89 89),Z7008,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2312,Z7375,Z2312,Z2312⟩,⟨Z3512,Z7788,Z3512,Z3512⟩⟩,⟨⟨(R Z533 u9 9),(R Z6731 u74 74),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1556 96),(R (R Z7111 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2748,Z7469,Z2748,Z2748⟩,Z3763⟩,⟨⟨Z748,Z6808,Z748,Z748⟩,⟨(R Z1812 u115 115),(R Z7206 u74 74),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u51 Z3017 51),(R (R Z7575 u21 21) u85 85),(R u51 Z3017 51),(R u51 Z3017 51)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4546,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1146 u85 85),Z6939,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2135,Z7313,Z2135,Z2135⟩,⟨Z3337,(R Z7697 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z325,Z5618,Z325,Z325⟩,⟨Z1406,(R Z7045 u74 74),Z1406,Z1406⟩,⟨(R u112 (R u110 Z2375 110) 112),Z7404,(R u112 (R u110 Z2375 110) 112),(R u112 (R u110 Z2375 110) 112)⟩,⟨Z3579,Z7826,Z3579,Z3579⟩⟩,⟨⟨(R Z564 u67 67),(R Z6750 u74 74),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1582 32),Z7134,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u119 Z2821 119),(R (R Z7502 u21 21) u85 85),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3861⟩,⟨⟨Z883,(R (R Z6828 u21 21) u85 85),Z883,Z883⟩,⟨Z1871,(R Z7226 u74 74),Z1871,Z1871⟩,⟨(R Z3051 u115 115),Z7595,(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4206⟩⟩,⟨⟨⟨Z179,Z4654,Z179,Z179⟩,⟨(R u32 Z1221 32),Z6961,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2193,(R (R Z7333 u21 21) u85 85),Z2193,Z2193⟩,⟨Z3417,(R Z7725 u89 89),Z3417,Z3417⟩⟩,⟨⟨Z374,(R Z6205 u74 74),Z374,Z374⟩,⟨(R u96 Z1445 96),(R (R Z7070 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2408 48),(R (R Z7424 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3641⟩,⟨⟨Z621,(R Z6768 u89 89),Z621,Z621⟩,⟨(R u96 Z1648 96),Z7164,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2921 113),Z7523,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3880⟩,⟨⟨(R u51 Z954 51),Z6849,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1934,(R (R Z7246 u74 74) u89 89),Z1934,Z1934⟩,⟨(R (R Z3130 u53 53) u57 57),Z7617,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4304⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4730,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6983 u89 89),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2240 u108 108) u111 111),Z7353,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3447,Z7751,Z3447,Z3447⟩⟩,⟨⟨Z475,(R (R Z6463 u21 21) u85 85),Z475,Z475⟩,⟨Z1508,Z7093,Z1508,Z1508⟩,⟨(R u116 Z2671 116),Z7444,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3699⟩,⟨⟨Z669,Z6790,Z669,Z669⟩,⟨Z1756,(R Z7188 u74 74),Z1756,Z1756⟩,⟨Z2979,Z7547,Z2979,Z2979⟩,Z4054⟩,⟨⟨Z1018,Z6881,Z1018,Z1018⟩,⟨Z1977,(R Z7267 u74 74),Z1977,Z1977⟩,⟨Z3189,(R (R Z7647 u21 21) u85 85),Z3189,Z3189⟩,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4486,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1119 u21 21),(R Z6912 u74 74),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7299,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7680 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z295,Z5242,Z295,Z295⟩,⟨Z1373,Z7017,Z1373,Z1373⟩,⟨(R Z2319 u46 46),Z7381,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3543,Z7795,Z3543,Z3543⟩⟩,⟨⟨Z541,Z6735,Z541,Z541⟩,⟨(R u96 Z1560 96),(R (R Z7117 u21 21) u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7487,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3817⟩,⟨⟨Z767,Z6813,Z767,Z767⟩,⟨Z1818,(R Z7212 u74 74),Z1818,Z1818⟩,⟨Z3029,(R Z7579 u89 89),Z3029,Z3029⟩,Z4146⟩⟩,⟨⟨⟨Z141,Z4594,Z141,Z141⟩,⟨(R (R Z1174 u21 21) u55 55),Z6946,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨Z2145,Z7319,Z2145,Z2145⟩,⟨Z3355,(R Z7703 u89 89),Z3355,Z3355⟩⟩,⟨⟨Z334,Z5687,Z334,Z334⟩,⟨(R Z1410 u89 89),(R Z7052 u74 74),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u112 (R u110 Z2385 110) 112),Z7410,(R u112 (R u110 Z2385 110) 112),(R u112 (R u110 Z2385 110) 112)⟩,⟨Z3614,Z7848,Z3614,Z3614⟩⟩,⟨⟨Z569,(R Z6754 u74 74),Z569,Z569⟩,⟨(R u96 Z1602 96),Z7138,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u119 Z2829 119),(R (R Z7507 u21 21) u85 85),(R u119 Z2829 119),(R u119 Z2829 119)⟩,Z3866⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6832 u89 89),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z7230 u21 21) u74 74) u85 85),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R Z3078 u52 52),Z7600,(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4232⟩⟩,⟨⟨⟨Z186,Z4666,Z186,Z186⟩,⟨(R u96 Z1235 96),Z6966,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2205,(R (R Z7338 u21 21) u85 85),Z2205,Z2205⟩,⟨Z3424,Z7733,Z3424,Z3424⟩⟩,⟨⟨Z380,(R (R Z6353 u21 21) u85 85),Z380,Z380⟩,⟨(R u96 Z1452 96),Z7077,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2427,(R (R Z7429 u21 21) u85 85),Z2427,Z2427⟩,Z3654⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z6772,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7173 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2933 113),Z7529,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3974⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z6855,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R Z1949 u46 46),(R Z7250 u74 74),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z3143,Z7632,Z3143,Z3143⟩,Z4330⟩⟩,⟨⟨⟨Z262,Z4800,Z262,Z262⟩,⟨Z1313,(R Z6989 u89 89),Z1313,Z1313⟩,⟨(R u48 Z2249 48),Z7359,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3454,Z7761,Z3454,Z3454⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z6489 u21 21) u85 85),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R Z1518 u85 85) u89 89),Z7097,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z7451,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3706⟩,⟨⟨Z677,(R (R Z6794 u21 21) u85 85),Z677,Z677⟩,⟨(R Z1763 u114 114),(R Z7192 u74 74),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2991,Z7558,Z2991,Z2991⟩,Z4072⟩,⟨⟨(R u116 Z1024 116),(R (R Z6889 u21 21) u85 85),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z2002 u55 55),(R Z7273 u74 74),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3193,(R (R Z7652 u21 21) u85 85),Z3193,Z3193⟩,Z4416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4444,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 Z1030 116),Z6894,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z7285 u74 74),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z3206 u128 128),(R (R Z7659 u21 21) u85 85),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z4924,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1327,Z6998,Z1327,Z1327⟩,⟨(R u48 Z2260 48),Z7365,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3488,Z7773,Z3488,Z3488⟩⟩,⟨⟨Z520,Z6716,Z520,Z520⟩,⟨(R u32 Z1533 32),Z7104,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7458,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3735⟩,⟨⟨Z705,Z6799,Z705,Z705⟩,⟨(R u51 Z1775 51),(R Z7199 u74 74),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R Z2998 u114 114),Z7566,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4096⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4506,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1139,(R Z6921 u89 89),Z1139,Z1139⟩,⟨Z2116,Z7306,Z2116,Z2116⟩,⟨Z3323,(R Z7688 u89 89),Z3323,Z3323⟩⟩,⟨⟨Z300,Z5460,Z300,Z300⟩,⟨Z1380,(R Z7038 u74 74),Z1380,Z1380⟩,⟨(R u110 Z2330 110),Z7397,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3559,Z7802,Z3559,Z3559⟩⟩,⟨⟨Z550,Z6740,Z550,Z550⟩,⟨(R u32 Z1574 32),(R Z7123 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2781 u114 114),Z7493,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3842⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z6819 u21 21) u85 85),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1840,(R Z7217 u74 74),Z1840,Z1840⟩,⟨Z3038,(R Z7586 u89 89),Z3038,Z3038⟩,Z4170⟩⟩,⟨⟨⟨Z158,Z4614,Z158,Z158⟩,⟨(R u119 Z1192 119),Z6951,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u110 Z2167 110),Z7324,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3380,(R Z7710 u89 89),Z3380,Z3380⟩⟩,⟨⟨(R Z347 u67 67),(R (R Z5983 u21 21) u85 85),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1420 32),Z7058,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 (R u110 Z2390 110) 112),Z7415,(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,Z3619⟩,⟨⟨Z599,(R Z6761 u74 74),Z599,Z599⟩,⟨(R u96 Z1607 96),Z7145,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7513 u89 89),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z3872⟩,⟨⟨(R Z933 u114 114),Z6839,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1920,(R (R (R Z7237 u21 21) u74 74) u85 85),Z1920,Z1920⟩,⟨Z3105,Z7607,Z3105,Z3105⟩,Z4268⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4692,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1244 96),(R (R Z6974 u21 21) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2229,(R Z7344 u89 89),Z2229,Z2229⟩,⟨Z3433,Z7740,Z3433,Z3433⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z6415,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1472,(R Z7084 u89 89),Z1472,Z1472⟩,⟨(R u113 Z2517 113),(R Z7435 u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3666⟩,⟨⟨Z657,Z6780,Z657,Z657⟩,⟨Z1723,(R Z7179 u74 74),Z1723,Z1723⟩,⟨Z2965,Z7537,Z2965,Z2965⟩,Z4014⟩,⟨⟨Z992,Z6862,Z992,Z992⟩,⟨(R u110 Z1959 110),(R Z7257 u74 74),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z3157,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3157,Z3157⟩,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4452,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1036,(R Z6904 u74 74),Z1036,Z1036⟩,⟨(R u48 Z2039 48),(R Z7292 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z3248 119),(R (R Z7665 u21 21) u85 85),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z283,Z4996,Z283,Z283⟩,⟨(R Z1355 u89 89),Z7002,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2307,Z7370,Z2307,Z2307⟩,⟨Z3495,Z7779,Z3495,Z3495⟩⟩,⟨⟨Z530,Z6723,Z530,Z530⟩,⟨(R u96 Z1547 96),(R (R Z7108 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7463,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3759⟩,⟨⟨Z724,Z6805,Z724,Z724⟩,⟨(R u51 Z1785 51),(R (R (R Z7203 u21 21) u74 74) u85 85),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u51 Z3008 51),(R (R Z7570 u21 21) u85 85),(R u51 Z3008 51),(R u51 Z3008 51)⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4532,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1143 u85 85),Z6933,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2131,Z7310,Z2131,Z2131⟩,⟨Z3328,(R Z7694 u89 89),Z3328,Z3328⟩⟩,⟨⟨(R Z321 u5 5),Z5499,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨Z1396,(R (R Z7042 u74 74) u89 89),Z1396,Z1396⟩,⟨Z2340,Z7401,Z2340,Z2340⟩,⟨Z3575,Z7815,Z3575,Z3575⟩⟩,⟨⟨(R Z560 u67 67),Z6747,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1579 32),Z7129,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u119 Z2815 119),Z7499,(R u119 Z2815 119),(R u119 Z2815 119)⟩,Z3854⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6824 u21 21) u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u116 Z1854 116),(R Z7222 u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z3047 u115 115),Z7590,(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4194⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4632,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R u32 Z1203 32),Z6958,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2186 u74 74) u108 108),Z7330,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3395,(R Z7716 u89 89),Z3395,Z3395⟩⟩,⟨⟨(R Z352 u67 67),Z6143,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1432 32),Z7065,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2404 48),Z7421,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3635⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6765,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u96 Z1643 96),Z7153,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2866 u52 52),(R Z7520 u89 89),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3876⟩,⟨⟨Z944,Z6846,Z944,Z944⟩,⟨Z1925,(R (R Z7241 u74 74) u89 89),Z1925,Z1925⟩,⟨Z3121,Z7613,Z3121,Z3121⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4702,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R Z6980 u21 21) u85 85),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7350 u89 89),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3443,Z7746,Z3443,Z3443⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z6457 u21 21) u85 85),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1485,Z7088,Z1485,Z1485⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7441 u89 89),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3677⟩,⟨⟨Z666,Z6784,Z666,Z666⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7185 u74 74),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7543,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4030⟩,⟨⟨(R Z1014 u52 52),Z6868,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1969,(R Z7263 u74 74),Z1969,Z1969⟩,⟨(R Z3181 u46 46),(R (R Z7643 u21 21) u85 85),(R Z3181 u46 46),(R Z3181 u46 46)⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4470,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1112,(R Z6908 u74 74),Z1112,Z1112⟩,⟨Z2083,(R Z7296 u89 89),Z2083,Z2083⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7671 u21 21) u85 85),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z289,Z5146,Z289,Z289⟩,⟨Z1360,Z7009,Z1360,Z1360⟩,⟨Z2313,Z7376,Z2313,Z2313⟩,⟨Z3528,Z7789,Z3528,Z3528⟩⟩,⟨⟨(R Z534 u9 9),Z6732,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1557 96),(R (R Z7113 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2749,Z7471,Z2749,Z2749⟩,Z3810⟩,⟨⟨Z749,Z6809,Z749,Z749⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7207 u74 74),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z3018,(R (R Z7576 u21 21) u85 85),Z3018,Z3018⟩,Z4136⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4550,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1148,Z6941,Z1148,Z1148⟩,⟨Z2136,Z7315,Z2136,Z2136⟩,⟨Z3339,(R Z7698 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R Z326 u5 5),Z5633,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1407 u89 89),(R Z7046 u74 74),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 (R u110 Z2376 110) 112),Z7406,(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,⟨Z3589,Z7831,Z3589,Z3589⟩⟩,⟨⟨Z565,(R Z6751 u74 74),Z565,Z565⟩,⟨(R u96 Z1599 96),Z7135,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u119 Z2822 119),(R (R Z7503 u21 21) u85 85),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3862⟩,⟨⟨Z894,(R Z6829 u89 89),Z894,Z894⟩,⟨Z1873,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z1873,Z1873⟩,⟨Z3052,Z7596,Z3052,Z3052⟩,Z4210⟩⟩,⟨⟨⟨Z180,Z4656,Z180,Z180⟩,⟨Z1224,Z6962,Z1224,Z1224⟩,⟨Z2202,(R (R Z7334 u21 21) u85 85),Z2202,Z2202⟩,⟨Z3418,(R Z7726 u89 89),Z3418,Z3418⟩⟩,⟨⟨Z375,(R (R Z6245 u21 21) u85 85),Z375,Z375⟩,⟨(R u96 Z1446 96),Z7073,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2409 48),(R (R Z7425 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3642⟩,⟨⟨Z622,Z6769,Z622,Z622⟩,⟨(R u96 Z1649 96),Z7165,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2924 113),Z7524,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3881⟩,⟨⟨(R u51 Z956 51),Z6851,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1936,(R (R Z7247 u74 74) u89 89),Z1936,Z1936⟩,⟨(R (R Z3131 u53 53) u57 57),Z7625,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4306⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4733,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1307,(R Z6984 u89 89),Z1307,Z1307⟩,⟨(R Z2241 u111 111),Z7354,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3449,Z7752,Z3449,Z3449⟩⟩,⟨⟨Z478,(R (R Z6465 u21 21) u85 85),Z478,Z478⟩,⟨(R (R Z1513 u85 85) u89 89),Z7094,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u116 Z2672 116),Z7445,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3701⟩,⟨⟨Z670,Z6791,Z670,Z670⟩,⟨(R Z1759 u114 114),(R Z7189 u74 74),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2984,Z7549,Z2984,Z2984⟩,Z4058⟩,⟨⟨(R u116 Z1019 116),Z6882,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1981,(R Z7269 u74 74),Z1981,Z1981⟩,⟨(R u110 Z3190 110),(R (R Z7649 u21 21) u85 85),(R u110 Z3190 110),(R u110 Z3190 110)⟩,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4488,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1133,(R Z6914 u74 74),Z1133,Z1133⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7300,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7681 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z296,Z5266,Z296,Z296⟩,⟨Z1374,Z7019,Z1374,Z1374⟩,⟨(R u110 Z2326 110),Z7390,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3546,Z7796,Z3546,Z3546⟩⟩,⟨⟨Z542,(R (R Z6736 u21 21) u85 85),Z542,Z542⟩,⟨(R u96 Z1561 96),(R Z7118 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7489 u21 21) u85 85),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3823⟩,⟨⟨(R Z771 u80 80),Z6815,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1819,(R Z7213 u74 74),Z1819,Z1819⟩,⟨Z3031,(R Z7580 u89 89),Z3031,Z3031⟩,Z4154⟩⟩,⟨⟨⟨Z147,Z4596,Z147,Z147⟩,⟨Z1180,(R (R Z6947 u21 21) u85 85),Z1180,Z1180⟩,⟨Z2146,(R (R Z7320 u21 21) u85 85),Z2146,Z2146⟩,⟨Z3359,(R Z7704 u89 89),Z3359,Z3359⟩⟩,⟨⟨Z335,Z5732,Z335,Z335⟩,⟨(R Z1412 u89 89),Z7053,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u112 (R u110 Z2386 110) 112),(R (R Z7411 u21 21) u85 85),(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,⟨Z3615,Z7852,Z3615,Z3615⟩⟩,⟨⟨Z580,(R Z6755 u74 74),Z580,Z580⟩,⟨(R u96 Z1603 96),Z7140,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u119 Z2833 119),(R (R Z7509 u21 21) u85 85),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3868⟩,⟨⟨Z920,(R Z6834 u89 89),Z920,Z920⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z7231 u21 21) u74 74) u85 85),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z3080 116),Z7602,(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4234⟩⟩,⟨⟨⟨Z187,Z4672,Z187,Z187⟩,⟨(R u96 Z1236 96),Z6969,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2209,(R (R Z7340 u21 21) u85 85),Z2209,Z2209⟩,⟨Z3425,Z7734,Z3425,Z3425⟩⟩,⟨⟨Z391,Z6393,Z391,Z391⟩,⟨(R u96 Z1456 96),Z7079,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2460 48),(R (R Z7431 u21 21) u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3656⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z6774,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7174 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2936 113),Z7530,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3986⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z6856,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u110 Z1955 110),(R Z7252 u74 74),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z3152,(R (R (R Z7633 u21 21) u85 85) u89 89),Z3152,Z3152⟩,Z4334⟩⟩,⟨⟨⟨Z267,Z4802,Z267,Z267⟩,⟨Z1315,(R Z6990 u89 89),Z1315,Z1315⟩,⟨(R u48 Z2253 48),Z7360,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3455,Z7766,Z3455,Z3455⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z6491 u21 21) u85 85),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1521 32),Z7098,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z7452,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3708⟩,⟨⟨Z679,(R Z6795 u89 89),Z679,Z679⟩,⟨Z1765,(R Z7193 u74 74),Z1765,Z1765⟩,⟨(R Z2993 u114 114),Z7559,(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4078⟩,⟨⟨(R u116 Z1025 116),(R Z6890 u89 89),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u119 Z2015 119),(R Z7275 u74 74),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u110 Z3201 110),(R (R Z7653 u21 21) u85 85),(R u110 Z3201 110),(R u110 Z3201 110)⟩,Z4426⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1031 116),Z6898,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u48 Z2032 48),(R Z7286 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3211,(R (R Z7660 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨(R Z273 u2 2),Z4926,(R Z273 u2 2),(R Z273 u2 2)⟩,⟨Z1348,Z6999,Z1348,Z1348⟩,⟨(R u48 Z2261 48),Z7367,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3489,Z7774,Z3489,Z3489⟩⟩,⟨⟨Z521,Z6718,Z521,Z521⟩,⟨(R u32 Z1534 32),Z7105,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u113 Z2712 113),Z7459,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3752⟩,⟨⟨(R u110 Z706 110),Z6801,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u51 Z1782 51),(R Z7200 u74 74),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨Z2999,(R (R (R Z7567 u21 21) u85 85) u89 89),Z2999,Z2999⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4518,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,Z6924,Z1140,Z1140⟩,⟨Z2121,Z7307,Z2121,Z2121⟩,⟨Z3325,(R Z7689 u89 89),Z3325,Z3325⟩⟩,⟨⟨Z309,Z5463,Z309,Z309⟩,⟨Z1385,(R Z7039 u74 74),Z1385,Z1385⟩,⟨(R u110 Z2331 110),Z7398,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3560,Z7809,Z3560,Z3560⟩⟩,⟨⟨Z554,Z6741,Z554,Z554⟩,⟨(R u32 Z1575 32),(R Z7125 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2782 u114 114),Z7494,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3847⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6820 u21 21) u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1843 u52 52),(R Z7218 u74 74),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z3041,(R Z7587 u89 89),Z3041,Z3041⟩,Z4178⟩⟩,⟨⟨⟨Z160,Z4618,Z160,Z160⟩,⟨(R u119 Z1193 119),Z6952,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u110 Z2168 110),Z7325,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨Z3384,(R Z7711 u89 89),Z3384,Z3384⟩⟩,⟨⟨(R Z348 u67 67),(R (R Z6053 u21 21) u85 85),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1425 32),Z7059,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u110 Z2399 110),Z7416,(R u110 Z2399 110),(R u110 Z2399 110)⟩,Z3620⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R Z6762 u74 74),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u96 Z1608 96),Z7149,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z7514 u89 89),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z3873⟩,⟨⟨(R Z934 u114 114),Z6840,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1922,(R (R Z7238 u74 74) u89 89),Z1922,Z1922⟩,⟨Z3108,Z7609,Z3108,Z3108⟩,Z4270⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4696,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1245 96),(R (R Z6975 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2230,(R Z7345 u89 89),Z2230,Z2230⟩,⟨Z3434,Z7741,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1473,Z7085,Z1473,Z1473⟩,⟨(R u113 Z2518 113),(R Z7436 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3668⟩,⟨⟨Z658,(R (R Z6781 u21 21) u85 85),Z658,Z658⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7180 u74 74),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7538,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4022⟩,⟨⟨Z1001,Z6864,Z1001,Z1001⟩,⟨Z1960,(R Z7258 u74 74),Z1960,Z1960⟩,⟨Z3158,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3158,Z3158⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4454,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,(R (R (R Z6905 u21 21) u74 74) u85 85),Z1095,Z1095⟩,⟨(R u48 Z2041 48),Z7293,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3250,(R (R Z7666 u21 21) u85 85),Z3250,Z3250⟩⟩,⟨⟨Z285,Z5060,Z285,Z285⟩,⟨(R (R Z1356 u74 74) u89 89),Z7004,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2308,Z7372,Z2308,Z2308⟩,⟨Z3496,Z7780,Z3496,Z3496⟩⟩,⟨⟨Z531,Z6724,Z531,Z531⟩,⟨(R u96 Z1548 96),(R (R Z7109 u21 21) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u113 Z2724 113),Z7465,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3760⟩,⟨⟨Z735,(R (R Z6806 u21 21) u85 85),Z735,Z735⟩,⟨(R Z1787 u33 33),(R (R Z7204 u74 74) u89 89),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z3009,(R (R Z7571 u21 21) u85 85),Z3009,Z3009⟩,Z4122⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4534,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1144 u85 85),(R (R Z6934 u21 21) u85 85),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2133,Z7311,Z2133,Z2133⟩,⟨Z3333,(R Z7695 u89 89),Z3333,Z3333⟩⟩,⟨⟨(R Z322 u5 5),Z5505,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z1403,(R Z7043 u74 74),Z1403,Z1403⟩,⟨Z2341,Z7402,Z2341,Z2341⟩,⟨Z3577,Z7816,Z3577,Z3577⟩⟩,⟨⟨(R Z562 u67 67),(R Z6748 u74 74),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1580 32),Z7130,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u119 Z2816 119),Z7500,(R u119 Z2816 119),(R u119 Z2816 119)⟩,Z3859⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6826 u21 21) u85 85),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u116 Z1860 116),(R Z7224 u74 74),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z3049 u115 115),Z7592,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4202⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4642,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R u32 Z1209 32),(R (R Z6959 u21 21) u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2189,Z7331,Z2189,Z2189⟩,⟨Z3397,(R Z7717 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z353,(R (R (R Z6185 u21 21) u74 74) u85 85),Z353,Z353⟩,⟨(R u96 Z1440 96),Z7066,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2405 48),Z7422,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3637⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z6766,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1644 96),Z7155,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u119 (R u116 Z2867 116) 119),(R Z7521 u89 89),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩,Z3878⟩,⟨⟨(R u51 Z945 51),Z6847,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1930,(R (R Z7243 u74 74) u89 89),Z1930,Z1930⟩,⟨(R (R Z3126 u53 53) u57 57),Z7615,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z4294⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4706,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6981 u21 21) u85 85),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z7351 u89 89),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3445,Z7747,Z3445,Z3445⟩⟩,⟨⟨Z471,(R (R Z6459 u21 21) u85 85),Z471,Z471⟩,⟨(R Z1490 u21 21),Z7090,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7442 u89 89),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3680⟩,⟨⟨Z667,Z6786,Z667,Z667⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7186 u74 74),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2973,Z7544,Z2973,Z2973⟩,Z4032⟩,⟨⟨Z1016,Z6875,Z1016,Z1016⟩,⟨(R u110 Z1970 110),(R Z7264 u74 74),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R Z3182 u46 46),(R (R Z7644 u21 21) u85 85),(R Z3182 u46 46),(R Z3182 u46 46)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4474,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1113,(R Z6909 u74 74),Z1113,Z1113⟩,⟨Z2084,Z7297,Z2084,Z2084⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7672 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z292,Z5211,Z292,Z292⟩,⟨Z1362,Z7013,Z1362,Z1362⟩,⟨Z2314,Z7378,Z2314,Z2314⟩,⟨Z3536,Z7790,Z3536,Z3536⟩⟩,⟨⟨(R Z536 u9 9),Z6733,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1558 96),(R (R Z7115 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2754,Z7480,Z2754,Z2754⟩,Z3813⟩,⟨⟨Z761,Z6810,Z761,Z761⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7208 u74 74),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u51 Z3019 51),(R (R Z7577 u21 21) u85 85),(R u51 Z3019 51),(R u51 Z3019 51)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4562,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1172 u21 21) u55 55),Z6944,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z2140,Z7317,Z2140,Z2140⟩,⟨Z3351,(R Z7700 u89 89),Z3351,Z3351⟩⟩,⟨⟨Z329,Z5635,Z329,Z329⟩,⟨(R Z1408 u89 89),(R Z7048 u74 74),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 (R u110 Z2377 110) 112),Z7408,(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,⟨Z3595,Z7832,Z3595,Z3595⟩⟩,⟨⟨Z567,(R (R (R Z6752 u21 21) u74 74) u85 85),Z567,Z567⟩,⟨(R u96 Z1600 96),Z7136,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u119 Z2823 119),(R (R Z7504 u21 21) u85 85),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3863⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6830 u89 89),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R (R Z7228 u21 21) u74 74) u85 85),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z3075,Z7597,Z3075,Z3075⟩,Z4212⟩⟩,⟨⟨⟨Z182,Z4660,Z182,Z182⟩,⟨(R u96 Z1229 96),Z6963,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2203,(R (R Z7335 u21 21) u85 85),Z2203,Z2203⟩,⟨Z3420,(R Z7730 u89 89),Z3420,Z3420⟩⟩,⟨⟨Z377,(R (R Z6301 u21 21) u85 85),Z377,Z377⟩,⟨(R u96 Z1450 96),Z7074,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2410 48),(R (R Z7426 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3644⟩,⟨⟨Z628,Z6770,Z628,Z628⟩,⟨(R u96 Z1652 96),Z7170,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2927 113),Z7526,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3883⟩,⟨⟨(R Z984 u115 115),Z6853,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1943,(R Z7248 u74 74),Z1943,Z1943⟩,⟨Z3132,Z7626,Z3132,Z3132⟩,Z4318⟩⟩,⟨⟨⟨Z247,Z4734,Z247,Z247⟩,⟨Z1310,(R Z6985 u89 89),Z1310,Z1310⟩,⟨(R u48 Z2243 48),Z7355,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3451,Z7753,Z3451,Z3451⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R (R Z6481 u21 21) u85 85),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z7095 u21 21) u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u116 Z2673 116),Z7446,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3703⟩,⟨⟨Z671,Z6792,Z671,Z671⟩,⟨(R Z1761 u114 114),(R (R (R Z7190 u21 21) u74 74) u85 85),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2985,Z7550,Z2985,Z2985⟩,Z4060⟩,⟨⟨(R u116 Z1022 116),Z6883,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1990,(R Z7270 u74 74),Z1990,Z1990⟩,⟨Z3191,(R (R Z7650 u21 21) u85 85),Z3191,Z3191⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4492,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1134,(R Z6915 u74 74),Z1134,Z1134⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7302,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3317,(R (R Z7685 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨Z297,Z5318,Z297,Z297⟩,⟨Z1375,Z7020,Z1375,Z1375⟩,⟨(R u110 Z2327 110),Z7391,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3553,Z7798,Z3553,Z3553⟩⟩,⟨⟨Z544,(R Z6737 u89 89),Z544,Z544⟩,⟨Z1570,(R Z7119 u89 89),Z1570,Z1570⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7490 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3829⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z6816,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1822,(R Z7214 u74 74),Z1822,Z1822⟩,⟨Z3032,(R Z7581 u89 89),Z3032,Z3032⟩,Z4158⟩⟩,⟨⟨⟨Z149,Z4602,Z149,Z149⟩,⟨(R u119 Z1181 119),(R Z6948 u89 89),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2151,(R Z7321 u89 89),Z2151,Z2151⟩,⟨Z3372,(R Z7705 u89 89),Z3372,Z3372⟩⟩,⟨⟨Z336,Z5733,Z336,Z336⟩,⟨Z1413,Z7055,Z1413,Z1413⟩,⟨(R u112 (R u110 Z2387 110) 112),(R Z7412 u89 89),(R u112 (R u110 Z2387 110) 112),(R u112 (R u110 Z2387 110) 112)⟩,Z3616⟩,⟨⟨Z588,(R Z6756 u74 74),Z588,Z588⟩,⟨(R u96 Z1604 96),Z7142,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R Z7510 u21 21) u85 85),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z3869⟩,⟨⟨Z923,(R Z6836 u89 89),Z923,Z923⟩,⟨Z1899,(R (R (R Z7233 u21 21) u74 74) u85 85),Z1899,Z1899⟩,⟨(R u116 Z3087 116),Z7603,(R u116 Z3087 116),(R u116 Z3087 116)⟩,Z4236⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4674,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1238 96),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2211,(R (R Z7341 u21 21) u85 85),Z2211,Z2211⟩,⟨Z3427,Z7736,Z3427,Z3427⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z6401 u21 21) u85 85),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u96 Z1457 96),Z7080,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 (R Z2471 u46 46) 48),(R (R Z7432 u21 21) u85 85),(R u48 (R Z2471 u46 46) 48),(R u48 (R Z2471 u46 46) 48)⟩,Z3661⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6776,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7175 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2942 u89 89),Z7532,(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3990⟩,⟨⟨Z989,Z6858,Z989,Z989⟩,⟨Z1956,(R Z7254 u74 74),Z1956,Z1956⟩,⟨Z3153,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3153,Z3153⟩,Z4338⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4804,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1316,Z6992,Z1316,Z1316⟩,⟨(R u48 Z2254 48),Z7361,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3456,Z7768,Z3456,Z3456⟩⟩,⟨⟨Z512,Z6535,Z512,Z512⟩,⟨(R u32 Z1522 32),Z7099,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z7453,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3716⟩,⟨⟨(R Z694 u46 46),Z6796,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1770,(R Z7194 u74 74),Z1770,Z1770⟩,⟨(R Z2994 u114 114),Z7560,(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4080⟩,⟨⟨Z1027,Z6891,Z1027,Z1027⟩,⟨Z2016,(R Z7276 u74 74),Z2016,Z2016⟩,⟨Z3202,(R (R Z7655 u21 21) u85 85),Z3202,Z3202⟩,Z4430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4448,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1034 116),(R Z6902 u74 74),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u48 Z2035 48),(R Z7290 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3235 u55 55),(R (R Z7662 u21 21) u85 85),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z276,Z4957,Z276,Z276⟩,⟨Z1351,Z7000,Z1351,Z1351⟩,⟨Z2295,Z7368,Z2295,Z2295⟩,⟨Z3491,Z7775,Z3491,Z3491⟩⟩,⟨⟨Z522,(R (R Z6719 u21 21) u85 85),Z522,Z522⟩,⟨(R u32 Z1535 32),Z7106,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u113 Z2713 113),Z7460,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3756⟩,⟨⟨(R u110 Z707 110),Z6803,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1783,(R Z7201 u74 74),Z1783,Z1783⟩,⟨Z3006,(R (R Z7568 u21 21) u85 85),Z3006,Z3006⟩,Z4102⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4526,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1141,Z6929,Z1141,Z1141⟩,⟨Z2125,(R (R Z7308 u21 21) u85 85),Z2125,Z2125⟩,⟨Z3326,(R Z7690 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z318,Z5476,Z318,Z318⟩,⟨Z1394,(R Z7040 u74 74),Z1394,Z1394⟩,⟨Z2338,(R (R Z7399 u21 21) u85 85),Z2338,Z2338⟩,⟨Z3561,Z7810,Z3561,Z3561⟩⟩,⟨⟨Z557,Z6745,Z557,Z557⟩,⟨(R u32 Z1576 32),(R Z7126 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2783 u114 114),Z7496,(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3848⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6821 u21 21) u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u116 Z1847 116),(R Z7219 u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z3044,Z7588,Z3044,Z3044⟩,Z4182⟩⟩,⟨⟨⟨Z161,Z4624,Z161,Z161⟩,⟨(R u119 Z1194 119),Z6954,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2170,Z7327,Z2170,Z2170⟩,⟨Z3385,(R Z7713 u89 89),Z3385,Z3385⟩⟩,⟨⟨(R Z349 u67 67),(R (R Z6121 u21 21) u85 85),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1426 32),Z7060,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2402 48),Z7418,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3632⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R Z6763 u74 74),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u32 Z1632 32),Z7150,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2840,(R Z7515 u89 89),Z2840,Z2840⟩,Z3874⟩,⟨⟨Z936,Z6841,Z936,Z936⟩,⟨Z1923,(R (R Z7239 u74 74) u89 89),Z1923,Z1923⟩,⟨Z3109,Z7610,Z3109,Z3109⟩,Z4278⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4698,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1247 96),(R (R Z6977 u21 21) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2231,(R Z7346 u89 89),Z2231,Z2231⟩,⟨Z3436,Z7743,Z3436,Z3436⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z6453 u21 21) u85 85),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1478,Z7086,Z1478,Z1478⟩,⟨(R u113 Z2519 113),(R Z7437 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3670⟩,⟨⟨Z660,(R Z6782 u89 89),Z660,Z660⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z7181 u74 74),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7539,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4024⟩,⟨⟨Z1003,Z6866,Z1003,Z1003⟩,⟨(R u110 Z1967 110),(R Z7260 u74 74),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨Z3163,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3163,Z3163⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4458,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1107,(R (R Z6906 u74 74) u89 89),Z1107,Z1107⟩,⟨(R u48 Z2048 48),Z7294,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z3252 119),(R (R Z7668 u21 21) u85 85),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z286,Z5116,Z286,Z286⟩,⟨(R (R Z1357 u74 74) u89 89),Z7007,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2310,Z7374,Z2310,Z2310⟩,⟨Z3510,Z7781,Z3510,Z3510⟩⟩,⟨⟨Z532,Z6730,Z532,Z532⟩,⟨(R u96 Z1549 96),(R (R Z7110 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2734,Z7466,Z2734,Z2734⟩,Z3761⟩,⟨⟨Z747,(R Z6807 u89 89),Z747,Z747⟩,⟨Z1796,(R Z7205 u74 74),Z1796,Z1796⟩,⟨(R u51 Z3016 51),(R (R Z7573 u21 21) u85 85),(R u51 Z3016 51),(R u51 Z3016 51)⟩,Z4126⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4536,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1145 u85 85),Z6938,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2134,Z7312,Z2134,Z2134⟩,⟨Z3335,(R Z7696 u89 89),Z3335,Z3335⟩⟩,⟨⟨(R Z323 u5 5),Z5603,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1404,(R Z7044 u74 74),Z1404,Z1404⟩,⟨(R Z2347 u111 111),Z7403,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3578,Z7817,Z3578,Z3578⟩⟩,⟨⟨(R Z563 u67 67),(R Z6749 u74 74),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1581 32),Z7132,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u119 Z2817 119),(R (R (R Z7501 u21 21) u85 85) u89 89),(R u119 Z2817 119),(R u119 Z2817 119)⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6827 u21 21) u85 85),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7225 u74 74),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z3050 u115 115),Z7594,(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4204⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4652,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R u32 Z1212 32),(R Z6960 u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2191,(R (R (R Z7332 u21 21) u85 85) u89 89),Z2191,Z2191⟩,⟨Z3412,(R Z7724 u89 89),Z3412,Z3412⟩⟩,⟨⟨Z354,(R Z6201 u74 74),Z354,Z354⟩,⟨(R u96 Z1444 96),Z7069,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2407 48),(R (R (R Z7423 u21 21) u85 85) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3639⟩,⟨⟨Z618,(R (R Z6767 u21 21) u85 85),Z618,Z618⟩,⟨(R u96 Z1645 96),Z7156,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u119 (R u116 Z2873 116) 119),Z7522,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩,Z3879⟩,⟨⟨(R u51 Z946 51),Z6848,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1931,(R (R Z7245 u74 74) u89 89),Z1931,Z1931⟩,⟨(R Z3128 u57 57),Z7616,(R Z3128 u57 57),(R Z3128 u57 57)⟩,Z4296⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4722,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6982 u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z7352 u89 89),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3446,Z7749,Z3446,Z3446⟩⟩,⟨⟨Z472,(R (R Z6461 u21 21) u85 85),Z472,Z472⟩,⟨Z1502,Z7092,Z1502,Z1502⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7443 u89 89),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3697⟩,⟨⟨Z668,Z6788,Z668,Z668⟩,⟨Z1749,(R Z7187 u74 74),Z1749,Z1749⟩,⟨Z2976,Z7545,Z2976,Z2976⟩,Z4050⟩,⟨⟨Z1017,Z6877,Z1017,Z1017⟩,⟨(R Z1973 u104 104),(R Z7265 u74 74),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z3184 u46 46),(R (R Z7645 u21 21) u85 85),(R Z3184 u46 46),(R Z3184 u46 46)⟩,Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4478,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R Z6910 u74 74),Z1114,Z1114⟩,⟨(R (R Z2105 u9 9) u33 33),Z7298,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7679 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z294,Z5236,Z294,Z294⟩,⟨Z1371,Z7014,Z1371,Z1371⟩,⟨Z2315,Z7380,Z2315,Z2315⟩,⟨Z3540,Z7794,Z3540,Z3540⟩⟩,⟨⟨(R Z538 u9 9),Z6734,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1559 96),(R (R Z7116 u21 21) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7482,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3816⟩,⟨⟨Z764,Z6811,Z764,Z764⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7210 u74 74),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z3028,(R Z7578 u89 89),Z3028,Z3028⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4570,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1173 u55 55),Z6945,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2144,Z7318,Z2144,Z2144⟩,⟨Z3352,(R Z7702 u89 89),Z3352,Z3352⟩⟩,⟨⟨Z330,Z5636,Z330,Z330⟩,⟨(R Z1409 u89 89),(R Z7050 u74 74),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 (R u110 Z2378 110) 112),Z7409,(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,⟨Z3613,Z7847,Z3613,Z3613⟩⟩,⟨⟨Z568,(R (R Z6753 u74 74) u89 89),Z568,Z568⟩,⟨(R u96 Z1601 96),Z7137,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u119 Z2827 119),(R (R Z7505 u21 21) u85 85),(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3864⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6831 u89 89),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z7229 u21 21) u74 74) u85 85),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R Z3077 u52 52),Z7598,(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4218⟩⟩,⟨⟨⟨Z184,Z4664,Z184,Z184⟩,⟨(R u96 Z1232 96),Z6964,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2204,(R (R Z7336 u21 21) u85 85),Z2204,Z2204⟩,⟨Z3422,(R Z7732 u89 89),Z3422,Z3422⟩⟩,⟨⟨Z378,(R (R Z6303 u21 21) u85 85),Z378,Z378⟩,⟨(R u96 Z1451 96),Z7075,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2411 48),(R (R Z7427 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3651⟩,⟨⟨Z634,Z6771,Z634,Z634⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7172,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u113 Z2930 113),Z7528,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3886⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z6854,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1948 u46 46),(R Z7249 u74 74),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z3135,Z7631,Z3135,Z3135⟩,Z4326⟩⟩,⟨⟨⟨Z261,Z4784,Z261,Z261⟩,⟨Z1312,(R Z6987 u89 89),Z1312,Z1312⟩,⟨(R u48 Z2247 48),Z7357,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3452,Z7760,Z3452,Z3452⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R (R Z6485 u21 21) u85 85),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7096 u89 89),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u116 Z2674 116),Z7448,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3704⟩,⟨⟨Z676,Z6793,Z676,Z676⟩,⟨(R Z1762 u114 114),(R (R Z7191 u74 74) u89 89),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2988,Z7551,Z2988,Z2988⟩,Z4062⟩,⟨⟨Z1023,(R Z6884 u74 74),Z1023,Z1023⟩,⟨Z1992,(R Z7271 u74 74),Z1992,Z1992⟩,⟨(R u110 Z3192 110),(R (R Z7651 u21 21) u85 85),(R u110 Z3192 110),(R u110 Z3192 110)⟩,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4494,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1137,(R Z6916 u74 74),Z1137,Z1137⟩,⟨Z2110,Z7304,Z2110,Z2110⟩,⟨Z3319,(R (R Z7686 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨Z298,Z5345,Z298,Z298⟩,⟨Z1376,Z7030,Z1376,Z1376⟩,⟨(R u110 Z2328 110),Z7395,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3555,Z7800,Z3555,Z3555⟩⟩,⟨⟨Z545,Z6738,Z545,Z545⟩,⟨Z1572,(R Z7120 u89 89),Z1572,Z1572⟩,⟨(R Z2760 u50 50),Z7491,(R Z2760 u50 50),(R Z2760 u50 50)⟩,Z3830⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z6817,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1831,(R (R (R Z7215 u21 21) u74 74) u85 85),Z1831,Z1831⟩,⟨Z3035,(R Z7583 u89 89),Z3035,Z3035⟩,Z4162⟩⟩,⟨⟨⟨Z150,Z4606,Z150,Z150⟩,⟨(R u119 Z1184 119),Z6949,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2156,Z7322,Z2156,Z2156⟩,⟨Z3375,(R Z7707 u89 89),Z3375,Z3375⟩⟩,⟨⟨Z341,Z5745,Z341,Z341⟩,⟨(R u32 Z1418 32),(R (R Z7056 u21 21) u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 (R u110 Z2388 110) 112),Z7413,(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,Z3617⟩,⟨⟨Z590,(R Z6757 u74 74),Z590,Z590⟩,⟨(R u96 Z1605 96),Z7143,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R Z7511 u21 21) u85 85),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z3870⟩,⟨⟨(R Z931 u114 114),(R Z6837 u89 89),(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1918,(R (R (R Z7235 u21 21) u74 74) u85 85),Z1918,Z1918⟩,⟨(R u116 Z3093 116),Z7604,(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z4246⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4680,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1241 96),(R (R Z6972 u21 21) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2212,(R (R Z7342 u21 21) u85 85),Z2212,Z2212⟩,⟨Z3430,Z7738,Z3430,Z3430⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z6403 u21 21) u85 85),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1458 96),Z7082,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u113 Z2515 113),(R (R Z7433 u21 21) u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3663⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z6777,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2946,Z7534,Z2946,Z2946⟩,Z3996⟩,⟨⟨Z990,Z6860,Z990,Z990⟩,⟨Z1957,(R Z7255 u74 74),Z1957,Z1957⟩,⟨Z3155,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3155,Z3155⟩,Z4342⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4828,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1317,Z6993,Z1317,Z1317⟩,⟨(R u48 Z2255 48),Z7362,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3460,Z7769,Z3460,Z3460⟩⟩,⟨⟨Z518,Z6571,Z518,Z518⟩,⟨(R u32 Z1531 32),Z7100,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z7454,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3722⟩,⟨⟨(R Z695 u46 46),Z6797,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u51 Z1771 51),(R Z7195 u74 74),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R Z2996 u114 114),Z7564,(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4086⟩,⟨⟨(R u116 Z1028 116),Z6892,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u119 Z2019 119),(R Z7277 u74 74),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u110 Z3203 110),(R (R Z7657 u21 21) u85 85),(R u110 Z3203 110),(R u110 Z3203 110)⟩,Z4434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36042 ok36042)
