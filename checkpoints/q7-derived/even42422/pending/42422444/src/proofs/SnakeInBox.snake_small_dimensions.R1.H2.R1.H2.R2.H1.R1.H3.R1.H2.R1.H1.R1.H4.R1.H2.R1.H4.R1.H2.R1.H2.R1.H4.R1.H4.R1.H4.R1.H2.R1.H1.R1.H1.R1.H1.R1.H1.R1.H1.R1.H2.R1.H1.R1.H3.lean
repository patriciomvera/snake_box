import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s35646 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3457357) (lf 1126027458379579412) (lf 286731)) (node (lf 134153036562613) (lf 6420241635954756255760) (lf 9003056051943247773766) (lf 134153036562613)) (node (lf 12544200349672429731860) (lf 8043744288718243676218) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16846332147) (lf 1125991174495322120) (lf 16846332147) (lf 16846332147))) (node (node (lf 1243022086335823893) (lf 3408249) (lf 1044919782924910618) (lf 1243022086335823893)) (node (lf 4094074925) (lf 6862963500321660567580) (lf 4094074925) (lf 4094074925)) (node (lf 16711884953) (lf 141302814277640) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302812360920) (lf 84665750994956) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85835946946058649289785356) (lf 918820090991370268) (lf 909835981346619428) (lf 85835946946058649289785356)) (node (lf 1745097) (lf 7896044219945569435678) (lf 1745097) (lf 1745097)) (node (lf 6376087583) (lf 17247387684) (lf 6376087583) (lf 6376087583)) (node (lf 1153061709118423230) (lf 9224047654872394416142) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 89464347826477860678565896) (lf 1144014369366499382) (lf 129755660517446) (lf 89464347826477860678565896)) (node (lf 130306960629963) (lf 8043618180232095678508) (lf 130306960629963) (lf 130306960629963)) (node (lf 7449976939) (lf 1126027460996972648) (lf 7449976939) (lf 7449976939)) (node (lf 3473693) (lf 82466727706644) (lf 3473693) (lf 3473693)))) (node (node (node (lf 42332338626571) (lf 3359063) (lf 1125982378402283542) (lf 42332338626571)) (node (lf 101717107859607) (lf 6346382606463792283672) (lf 9003056054142271029322) (lf 101717107859607)) (node (lf 65426780905495) (lf 9298239987019668127816) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 135247849472008) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782210711) (lf 3506557) (lf 135250265948186) (lf 118209782210711)) (node (lf 4228341815) (lf 8043600157037493141532) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825608357357895706) (lf 141302814277644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204713140467) (lf 15570108428) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 86441664369572614550798350) (lf 1116979577060089886) (lf 1126029657402867748) (lf 86441664369572614550798350)) (node (lf 44535120453641) (lf 6641602578033813061672) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114587295) (lf 13556596769) (lf 17114587295) (lf 17114587295)) (node (lf 3260675) (lf 7748380186566983991310) (lf 3260675) (lf 3260675))) (node (node (lf 15839232173) (lf 1135019264605519939) (lf 135254024044626) (lf 15839232173)) (node (lf 114912858267791) (lf 9371765740242601426990) (lf 114912858267791) (lf 114912858267791)) (node (lf 68726792233005) (lf 9529573384) (lf 68726792233005) (lf 68726792233005)) (node (lf 3211559) (lf 1125984577425457172) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9961448981879765196810) (lf 3195235) (lf 909809593067388950) (lf 9961448981879765196810)) (node (lf 3825639449) (lf 6641602569237720039448) (lf 9224416987425234813010) (lf 3825639449)) (node (lf 118211661586583) (lf 9150666037728258162766) (lf 118211661586583) (lf 118211661586583)) (node (lf 1684415537923154006) (lf 1044950569250865160) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 101165808427158) (lf 900799095143686160) (lf 7748542322750639390746) (lf 101165808427158)) (node (lf 12819226783) (lf 8043744272225569259548) (lf 12819226783) (lf 12819226783)) (node (lf 138003407790235) (lf 1107974028549603342) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366109) (lf 1044946171204288524) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319071) (lf 810742495423397932) (lf 7453376409769309945894) (lf 1319071)) (node (lf 50033081294923) (lf 9371783751342576058408) (lf 50033081294923) (lf 50033081294923)) (node (lf 1810649) (lf 17248993398) (lf 1810649) (lf 1810649)) (node (lf 3244301) (lf 945833992576712718) (lf 3244301) (lf 3244301))) (node (node (lf 3288719377) (lf 1117012562409111619) (lf 137455463252086) (lf 3288719377)) (node (lf 5436448841) (lf 9371765743541136310324) (lf 5436448841) (lf 5436448841)) (node (lf 1135039063399415980) (lf 7382138888) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3326259) (lf 14093533204) (lf 3326259) (lf 3326259)))) (node (node (node (lf 44531361882121) (lf 3408241) (lf 909809595483504662) (lf 44531361882121)) (node (lf 67624193450011) (lf 6715326497336932417564) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973401625) (lf 10805583892) (lf 5973401625) (lf 5973401625)) (node (lf 1144050661371592886) (lf 945833992576417804) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 10404224882845128286218) (lf 900803493190197272) (lf 91266847391780) (lf 10404224882845128286218)) (node (lf 1548473) (lf 7600833264370896437278) (lf 1548473) (lf 1548473)) (node (lf 6241755165) (lf 1157552657650221078) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345000124) (lf 747675606019375118) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1324087979945549858) (lf 927837185984978990) (lf 1125991174495911974) (lf 1324087979945549858)) (node (lf 1053962173398221003) (lf 9297942734051098345516) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 66528037642281) (lf 1062958374515998790) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162391) (lf 8560235084195285319694) (lf 3162391) (lf 3162391))) (node (node (lf 16174686353) (lf 6420151563962208682000) (lf 129749754937394) (lf 16174686353)) (node (lf 1728595) (lf 7896134305132256542774) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 84669777526792) (lf 62129856946281) (lf 62129856946281)) (node (lf 3211591) (lf 108859033698324) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 40133852274697) (lf 3440975) (lf 1108019656671526932) (lf 40133852274697)) (node (lf 134153036562613) (lf 9297933711458680799248) (lf 9224434995226674561094) (lf 134153036562613)) (node (lf 14832804051) (lf 9298140900131284402234) (lf 14832804051) (lf 14832804051)) (node (lf 16846315731) (lf 14093533192) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237015) (lf 3506553) (lf 1107970178647621658) (lf 1237015)) (node (lf 8389107757) (lf 9297933718055750565916) (lf 8389107757) (lf 8389107757)) (node (lf 67626206978075) (lf 137449758998536) (lf 67626206978075) (lf 67626206978075)) (node (lf 2056315) (lf 115454224138252) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730843) (lf 1080949679992627228) (lf 1098987168514752548) (lf 121508719730843)) (node (lf 47834058006599) (lf 9297996769550045495326) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604047) (lf 141303619682340) (lf 8523604047) (lf 8523604047)) (node (lf 1056893) (lf 7305604285601620901902) (lf 1056893) (lf 1056893))) (node (node (lf 1044936280432255142) (lf 1080966172667043898) (lf 137452242026566) (lf 1044936280432255142)) (node (lf 1695823) (lf 8855355984270085161004) (lf 1695823) (lf 1695823)) (node (lf 7449960523) (lf 1157560360539963508) (lf 7449960523) (lf 7449960523)) (node (lf 3408159) (lf 82470754238484) (lf 3408159) (lf 3408159)))) (node (node (node (lf 42334217707533) (lf 3391835) (lf 747680008897871894) (lf 42334217707533)) (node (lf 135801968320663) (lf 7526974227183351070744) (lf 9003074068540780544074) (lf 135801968320663)) (node (lf 103367511432038939215052822) (lf 8855419052257054507084) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641074869) (lf 1062958370958917640) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 963870386419859607) (lf 3408255) (lf 1044919782925025306) (lf 963870386419859607)) (node (lf 4228309023) (lf 7600896313666168111132) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139083) (lf 141303619682316) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067163867) (lf 16509747212) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 122606218076303) (lf 783718698635870248) (lf 111061815083046) (lf 122606218076303)) (node (lf 12101460473106039095304) (lf 8855211866882985787432) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 761945) (lf 14094180434) (lf 761945) (lf 761945)) (node (lf 3326211) (lf 9224119712466432475150) (lf 3326211) (lf 3326211))) (node (node (lf 34637770711055) (lf 1117005965339246659) (lf 134155988795496) (lf 34637770711055)) (node (lf 122609439662223) (lf 7600959373956556062766) (lf 122609439662223) (lf 122609439662223)) (node (lf 13429788191944845393964) (lf 945833992576417800) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3326247) (lf 108856349065236) (lf 3326247) (lf 3326247)))) (node (node (node (lf 96217938927759) (lf 3342691) (lf 1098960780235522070) (lf 96217938927759)) (node (lf 8120639513) (lf 7379481339386699038744) (lf 9224435001823744327762) (lf 8120639513)) (node (lf 135804653068439) (lf 9372026969911710318676) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204444672243) (lf 1108000964973576200) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118759605141657) (lf 981863889644314640) (lf 945840591525789722) (lf 118759605141657)) (node (lf 516145) (lf 9150566931048665137180) (lf 516145) (lf 516145)) (node (lf 9224371956933029609626) (lf 2105364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658288700) (lf 1044950569250865164) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 303139) (lf 918828887084392492) (lf 8560199068592405823526) (lf 303139)) (node (lf 50033081278475) (lf 8855364989270316662824) (lf 50033081278475) (lf 50033081278475)) (node (lf 1777873) (lf 111061479538738) (lf 1777873) (lf 1777873)) (node (lf 3244303) (lf 7453376396575170412558) (lf 3244303) (lf 3244303))) (node (node (lf 3288670225) (lf 1117024657037197347) (lf 1098987168514752562) (lf 3288670225)) (node (lf 5436416017) (lf 9371864822732938641460) (lf 5436416017) (lf 5436416017)) (node (lf 69826572574827) (lf 693636807732150280) (lf 69826572574827) (lf 69826572574827)) (node (lf 3391803) (lf 16375513108) (lf 3391803) (lf 3391803)))) (node (node (node (lf 82209907429036952849072140) (lf 3506545) (lf 8560235088593331830806) (lf 82209907429036952849072140)) (node (lf 138001528610971) (lf 7600770212876601507868) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901705) (lf 8657141768) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393817) (lf 163852) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 120407194837147) (lf 981868287690825752) (lf 13288128548) (lf 120407194837147)) (node (lf 1515697) (lf 8043564129339985739806) (lf 1515697) (lf 1515697)) (node (lf 16980353243) (lf 1125988427595989014) (lf 16980353243) (lf 16980353243)) (node (lf 69827243729007) (lf 909805195020632078) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 11678318759) (lf 1144009971319988270) (lf 13288128562) (lf 11678318759)) (node (lf 128657491869899) (lf 7527082324569524437036) (lf 128657491869899) (lf 128657491869899)) (node (lf 1621361844068098088) (lf 945866983227408458) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3326231) (lf 9076743918260092289038) (lf 3326231) (lf 3326231))) (node (node (lf 1378133375436873762) (lf 6420169578360718196752) (lf 8560199086184591867974) (lf 1378133375436873762)) (node (lf 120410953392339) (lf 9372026953419035902006) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991730552880) (lf 91262015537160) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3342663) (lf 1044946171204288532) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1188989886728896521) (lf 3195219) (lf 84672461881366) (lf 1188989886728896521)) (node (lf 34638307680295) (lf 7527055287578597376016) (lf 8560235117180634153034) (lf 34638307680295)) (node (lf 16443482325) (lf 9298276008120105762874) (lf 16443482325) (lf 16443482325)) (node (lf 68727597867061) (lf 16375513096) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 47832447049751) (lf 3244411) (lf 10335174682) (lf 47832447049751)) (node (lf 12685107357) (lf 7600842270470639566876) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195803) (lf 88521021014028) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727732002875) (lf 909818389160312844) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1302559) (lf 774706001822973982) (lf 1062960569982205988) (lf 1302559)) (node (lf 1468220762355195970) (lf 8043699237328807100446) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 14967070927) (lf 11141390374) (lf 14967070927) (lf 14967070927)) (node (lf 2105597) (lf 9529753614) (lf 2105597) (lf 2105597))) (node (node (lf 127555698294953) (lf 1080973869248479299) (lf 13556891722) (lf 127555698294953)) (node (lf 52232104534031) (lf 9298113870836938735660) (lf 52232104534031) (lf 52232104534031)) (node (lf 16846250187) (lf 115454223941640) (lf 16846250187) (lf 16846250187)) (node (lf 3522847) (lf 84664811470868) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9887797121270329483274) (lf 3375457) (lf 111060741341206) (lf 9887797121270329483274)) (node (lf 1107986675685179542) (lf 6641539518842936737816) (lf 1107996566927294538) (lf 1107986675685179542)) (node (lf 119311441748119) (lf 9298276018015710412876) (lf 119311441748119) (lf 119311441748119)) (node (lf 1117027414004367540) (lf 1126008766681628680) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 31337759301653) (lf 3539327) (lf 1107970178647736346) (lf 31337759301653)) (node (lf 8523341855) (lf 8855274910680699322396) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356819) (lf 725162012908371982) (lf 138003676356819) (lf 138003676356819)) (node (lf 9372081034555501134042) (lf 135247849472012) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 8191210140627843104918) (lf 918826688061136936) (lf 11140972582) (lf 8191210140627843104918)) (node (lf 14564270279) (lf 7822230227550390878248) (lf 14564270279) (lf 14564270279)) (node (lf 729121) (lf 17248878696) (lf 729121) (lf 729121)) (node (lf 3482023) (lf 115458251046926) (lf 3482023) (lf 3482023))) (node (node (lf 105015105872015) (lf 1117009263874179139) (lf 134156257230956) (lf 105015105872015)) (node (lf 999913480378728590) (lf 9298077843139431333934) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104127639757) (lf 84664140333064) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391789) (lf 891803990382395412) (lf 3391789) (lf 3391789)))) (node (node (node (lf 95668115996815) (lf 3342697) (lf 7748524306153106620438) (lf 95668115996815)) (node (lf 16711622839) (lf 9371765728147973521432) (lf 1062977062791118952) (lf 16711622839)) (node (lf 9076798002144061571222) (lf 9298239996915272777818) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204444672183) (lf 1126029657402867720) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 50029859676187) (lf 1143993478645571600) (lf 9224416956638909235226) (lf 50029859676187)) (node (lf 1056825) (lf 9372080982320913285148) (lf 1056825) (lf 1056825)) (node (lf 6241869909) (lf 129753177489428) (lf 6241869909) (lf 6241869909)) (node (lf 139105067245757) (lf 1126015363751493644) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10773132750418941878306) (lf 981879282807103532) (lf 8560235097389424853030) (lf 10773132750418941878306)) (node (lf 99739700883462732043010058) (lf 9371927866530652176424) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1712289) (lf 135250735710258) (lf 1712289) (lf 1712289)) (node (lf 3457297) (lf 9002902898769591320590) (lf 3457297) (lf 3457297))) (node (node (lf 11879702697) (lf 1144046255204073539) (lf 111058056986674) (lf 11879702697)) (node (lf 16174948559) (lf 9371927873127721943092) (lf 16174948559) (lf 16174948559)) (node (lf 62129856700463) (lf 1125982378402168840) (lf 62129856700463) (lf 62129856700463)) (node (lf 3375425) (lf 111055640870932) (lf 3375425) (lf 3375425)))) (node (node (node (lf 114359947894926) (lf 3309941) (lf 9076743922658138800150) (lf 114359947894926)) (node (lf 1126004373065261210) (lf 8855148809891132719132) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384969) (lf 17247141896) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955258445950812216) (lf 134148203380748) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 119859250954395) (lf 1143997876692082712) (lf 15838576676) (lf 119859250954395)) (node (lf 2105521) (lf 7896017198347805163550) (lf 2105521) (lf 2105521)) (node (lf 14832803997) (lf 891801247240732698) (lf 14832803997) (lf 14832803997)) (node (lf 69826975227999) (lf 6124994650483552600078) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 26940786663461) (lf 954862082686738484) (lf 15838576690) (lf 26940786663461)) (node (lf 12249124504285802504266) (lf 8043591158634331406380) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 136905372803241) (lf 1157560357721391178) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490073) (lf 9224416950041839468558) (lf 3490073) (lf 3490073))) (node (node (lf 29140480991253) (lf 8043483056850111528976) (lf 9076707920249398837318) (lf 29140480991253)) (node (lf 1089990970954121427) (lf 8855337977568157040698) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 132507057660081) (lf 115454224138248) (lf 132507057660081) (lf 132507057660081)) (node (lf 3539273) (lf 1107996566926999572) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 5033271307) (lf 3342675) (lf 10066624534) (lf 5033271307)) (node (lf 65424633258007) (lf 7600977371862391160848) (lf 9076743951245441122378) (lf 65424633258007)) (node (lf 65427317907539) (lf 8855365006862502707272) (lf 65427317907539) (lf 65427317907539)) (node (lf 1675405039931916340) (lf 115454224252936) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1252047979033116695) (lf 3391869) (lf 127553684439066) (lf 1252047979033116695)) (node (lf 16980091061) (lf 7822230220953321111580) (lf 16980091061) (lf 16980091061)) (node (lf 67626072629275) (lf 108862456250380) (lf 67626072629275) (lf 67626072629275)) (node (lf 13946306041455445885018) (lf 409612) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 34636696870927) (lf 918821190502998046) (lf 1126010965704917028) (lf 34636696870927)) (node (lf 13826064583) (lf 8855419026968287068190) (lf 13826064583) (lf 13826064583)) (node (lf 17114587351) (lf 1318962) (lf 17114587351) (lf 17114587351)) (node (lf 3195139) (lf 1125977980355772430) (lf 3195139) (lf 3195139))) (node (node (lf 12617908397) (lf 981896874993221667) (lf 127557442535506) (lf 12617908397)) (node (lf 100949364644900102929465414) (lf 9150666019036560490540) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722712141) (lf 137447140851720) (lf 62129722712141) (lf 62129722712141)) (node (lf 3260709) (lf 945840589646282772) (lf 3260709) (lf 3260709)))) (node (node (node (lf 25840603766799) (lf 3490145) (lf 10067230742) (lf 25840603766799)) (node (lf 3825655849) (lf 6420223625954293252120) (lf 8707908153360427843666) (lf 3825655849)) (node (lf 122609976631495) (lf 9150548944137946316878) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827109511255) (lf 111058056986632) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 84628054144109948558278664) (lf 774698305241579536) (lf 8560181047596826542106) (lf 84628054144109948558278664)) (node (lf 17114325179) (lf 8043681221830785957916) (lf 17114325179) (lf 17114325179)) (node (lf 138003676356763) (lf 9530515470) (lf 138003676356763) (lf 138003676356763)) (node (lf 9298289549712696230074) (lf 108859033698316) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270367) (lf 1116985074618228776) (lf 891803990382493734) (lf 270367)) (node (lf 15638077641) (lf 8043618178033072422952) (lf 15638077641) (lf 15638077641)) (node (lf 1827033) (lf 2105454) (lf 1827033) (lf 1827033)) (node (lf 3211529) (lf 134149948997646) (lf 3211529) (lf 3211529))) (node (node (lf 104465417232526) (lf 1117010363385823299) (lf 16509747310) (lf 104465417232526)) (node (lf 5436465229) (lf 9298140893534214635566) (lf 5436465229) (lf 5436465229)) (node (lf 139104396091565) (lf 3355607048) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162419) (lf 1125991174495322132) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1187857) (lf 3244399) (lf 9224263832052555104278) (lf 1187857)) (node (lf 12416524441) (lf 6198817663272125448220) (lf 9224471044914414518380) (lf 12416524441)) (node (lf 1777753) (lf 9372063014101892137072) (lf 1777753) (lf 1777753)) (node (lf 140204310192311) (lf 747675606019325964) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 32437673615371) (lf 774702703288090648) (lf 11140382756) (lf 32437673615371)) (node (lf 1564857) (lf 8043537107742221467678) (lf 1564857) (lf 1564857)) (node (lf 6241820749) (lf 10805755926) (lf 6241820749) (lf 6241820749)) (node (lf 139104664527037) (lf 137447141654540) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1368103) (lf 1144008871808360492) (lf 9003056034351061729318) (lf 1368103)) (node (lf 120410416455883) (lf 6641611587432091074604) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990891) (lf 1157536168196784198) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 8707773007988211138574) (lf 3195157) (lf 3195157))) (node (node (lf 11879686289) (lf 1144050653250650179) (lf 115456103563314) (lf 11879686289)) (node (lf 14027432081) (lf 8043618185729653817398) (lf 14027432081) (lf 14027432081)) (node (lf 13503584177088541573166) (lf 891797393312530440) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3506497) (lf 909835981346619412) (lf 3506497) (lf 3506497)))) (node (node (node (lf 29139004497941) (lf 3277175) (lf 10335059994) (lf 29139004497941)) (node (lf 4094124085) (lf 6641584557038233780252) (lf 4094124085) (lf 4094124085)) (node (lf 16711885013) (lf 1056776) (lf 16711885013) (lf 16711885013)) (node (lf 136905775554777) (lf 909809593067159564) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 33537051025429) (lf 810733699330375708) (lf 16778215460) (lf 33537051025429)) (node (lf 614467) (lf 7379535385880762466334) (lf 614467) (lf 614467)) (node (lf 1826911) (lf 294945) (lf 1826911) (lf 1826911)) (node (lf 115457138711701987074490430) (lf 8559964868217642598414) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 57727112241161) (lf 1135006070465912884) (lf 16778215474) (lf 57727112241161)) (node (lf 14027432139) (lf 9371756731943835041836) (lf 14027432139) (lf 14027432139)) (node (lf 136355549880488) (lf 1157559258746617938) (lf 136355549880488) (lf 136355549880488)) (node (lf 3293467) (lf 9224470993237368012814) (lf 3293467) (lf 3293467))) (node (node (lf 33538661720085) (lf 7526983229984559317008) (lf 945864780781600838) (lf 33538661720085)) (node (lf 133055538446547) (lf 9150512904345811009594) (lf 133055538446547) (lf 133055538446547)) (node (lf 1153054011597390000) (lf 91262820859912) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3342667) (lf 115456103563284) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 548875) (lf 3490125) (lf 129749754937364) (lf 548875)) (node (lf 134153036562613) (lf 6641602564839673528336) (lf 9224416980828165046342) (lf 134153036562613)) (node (lf 102762974726248130400632852) (lf 9298122885732774887482) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662547) (lf 409608) (lf 16443662547) (lf 16443662547))) (node (node (lf 1243039678521868309) (lf 3424633) (lf 1062934181702828058) (lf 1243039678521868309)) (node (lf 4094074909) (lf 7822194192156302082076) (lf 4094074909) (lf 4094074909)) (node (lf 9150562459341049888920) (lf 10805428232) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445854497302812229816) (lf 1098962979258581004) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127663781805736280084) (lf 954848888547205148) (lf 945864778902454308) (lf 85837127663781805736280084)) (node (lf 1745101) (lf 8043618172535514284062) (lf 1745101) (lf 1745101)) (node (lf 6376054863) (lf 111061479538724) (lf 6376054863) (lf 6376054863)) (node (lf 1153061708849987774) (lf 693632410356760590) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 128104984289447) (lf 918836583665786938) (lf 13288456262) (lf 128104984289447)) (node (lf 15906513101) (lf 9371783753541599313964) (lf 15906513101) (lf 15906513101)) (node (lf 8255283307) (lf 141303082762348) (lf 8255283307) (lf 8255283307)) (node (lf 3490077) (lf 891795194289242132) (lf 3490077) (lf 3490077)))) (node (node (node (lf 42333143932939) (lf 3424599) (lf 91269531746326) (lf 42333143932939)) (node (lf 135802102669479) (lf 6641530511643681980440) (lf 9076843030437243453514) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 9372026963314640552008) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134706483601589) (lf 137447141163016) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 100066162573463) (lf 3539325) (lf 137449289236506) (lf 100066162573463)) (node (lf 4228341807) (lf 9371765730346996776988) (lf 4228341807) (lf 4228341807)) (node (lf 121510733439179) (lf 129753177489420) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204713140459) (lf 15838576652) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 86441664369572614550765582) (lf 1134993975838007326) (lf 1126035154961088548) (lf 86441664369572614550765582)) (node (lf 48933166964745) (lf 7379472340983537303592) (lf 48933166964745) (lf 48933166964745)) (node (lf 778333) (lf 13557309514) (lf 778333) (lf 778333)) (node (lf 3285391) (lf 8560036925811680657422) (lf 3285391) (lf 3285391))) (node (node (lf 129754989985965) (lf 1144026463994478659) (lf 137453047332946) (lf 129754989985965)) (node (lf 122609439695047) (lf 8043618181331607306286) (lf 122609439695047) (lf 122609439695047)) (node (lf 13429788193594314408012) (lf 78068681129992) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3227943) (lf 91262015537172) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9961593097067841052682) (lf 3228003) (lf 1044917583901769750) (lf 9961593097067841052682)) (node (lf 8120639541) (lf 7527046284777389129752) (lf 1062964968163213394) (lf 8120639541)) (node (lf 135804116164759) (lf 9298239990318203011150) (lf 135804116164759) (lf 135804116164759)) (node (lf 1684415537923153974) (lf 1062964968028782600) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 118757994471574) (lf 918813493921603600) (lf 8560199061995336056858) (lf 118757994471574)) (node (lf 17114325167) (lf 9298122869240100470812) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675210) (lf 88521021014036) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366077) (lf 111058056986636) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319069) (lf 837764093187670060) (lf 7748524314949199642662) (lf 1319069)) (node (lf 58829979623499) (lf 7600959370658021179432) (lf 58829979623499) (lf 58829979623499)) (node (lf 1810641) (lf 16778535034) (lf 1810641) (lf 1810641)) (node (lf 3293453) (lf 1044913185855258638) (lf 3293453) (lf 3293453))) (node (node (lf 7583703087) (lf 1135026961187029027) (lf 909835981346619442) (lf 7583703087)) (node (lf 7583965261) (lf 7822257255745224917044) (lf 7583965261) (lf 7583965261)) (node (lf 1080994218401956012) (lf 134148203380744) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3359031) (lf 15570108436) (lf 3359031) (lf 3359031)))) (node (node (node (lf 44533509398537) (lf 3441009) (lf 9002920917566147346454) (lf 44533509398537)) (node (lf 67623924949019) (lf 6862900449926877265948) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385289) (lf 134151224172660) (lf 5973385289) (lf 5973385289)) (node (lf 1144050111280234678) (lf 84664140333068) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10404368998033204142090) (lf 918817891968114712) (lf 1098969576328445988) (lf 10404368998033204142090)) (node (lf 1548465) (lf 7895981169550786134046) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 1062938032812687382) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513899808129212) (lf 9529622542) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1324087980348203042) (lf 954858784151855150) (lf 9076897053841562697766) (lf 1324087980348203042)) (node (lf 119860593524939) (lf 6715425585324827770924) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129453998121) (lf 1098987171535028294) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211543) (lf 8707809036785230168078) (lf 3211543) (lf 3211543))) (node (node (lf 32439284441139) (lf 7526956208386795044880) (lf 137447141654578) (lf 32439284441139)) (node (lf 1522263958689046594) (lf 9150512902146787754038) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 62129856913489) (lf 1098962979258581000) (lf 62129856913489) (lf 62129856913489)) (node (lf 3227975) (lf 1098987168514752532) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 40134926016521) (lf 3457359) (lf 1126034055449444372) (lf 40134926016521)) (node (lf 1499191) (lf 9371720687753653223440) (lf 1098987168515080262) (lf 1499191)) (node (lf 134705007206611) (lf 9371927876426256826426) (lf 134705007206611) (lf 134705007206611)) (node (lf 1126035163149394130) (lf 15570108424) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 30238650343447) (lf 3539321) (lf 91269800181786) (lf 30238650343447)) (node (lf 8389107741) (lf 9371720694350722990108) (lf 8389107741) (lf 8389107741)) (node (lf 52232909905995) (lf 88520215609356) (lf 52232909905995) (lf 52232909905995)) (node (lf 69827377979499) (lf 134148203511820) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 120957017759898) (lf 1116978477548462108) (lf 1126008766681628708) (lf 120957017759898)) (node (lf 12027664488512367419458) (lf 9371783745845017919518) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 6375989279) (lf 137449758998564) (lf 6375989279) (lf 6375989279)) (node (lf 1056889) (lf 7453178238191565750286) (lf 1056889) (lf 1056889))) (node (node (lf 127555161366694) (lf 1135009369000796218) (lf 115462277578826) (lf 127555161366694)) (node (lf 52232104534087) (lf 9150503889449974857772) (lf 52232104534087) (lf 52232104534087)) (node (lf 8255266891) (lf 1126035157578367094) (lf 8255266891) (lf 8255266891)) (node (lf 3440927) (lf 1098960780235292692) (lf 3440927) (lf 3440927)))) (node (node (node (lf 42334217805837) (lf 3473755) (lf 9224119716864478986262) (lf 42334217805837)) (node (lf 855785096552431766) (lf 7895909108658213191704) (lf 9076861044835752968266) (lf 855785096552431766)) (node (lf 103367511432038389123694614) (lf 9298140910026889052236) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664330421) (lf 108859033698312) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117659959279767) (lf 3441023) (lf 1062934181702942746) (lf 117659959279767)) (node (lf 8523341879) (lf 7822257242551085383708) (lf 8523341879) (lf 8523341879)) (node (lf 121510733373595) (lf 135250735710220) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204578791643) (lf 16778215436) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 122606218043535) (lf 810740296400142376) (lf 115459861659686) (lf 122606218043535)) (node (lf 99135754527527676485877768) (lf 7379481348182792060968) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 761937) (lf 14093918290) (lf 761937) (lf 761937)) (node (lf 3350935) (lf 9529868302) (lf 3350935) (lf 3350935))) (node (node (lf 61026049777679) (lf 1135020364117164099) (lf 135255500439656) (lf 61026049777679)) (node (lf 999913480378728646) (lf 8855337970971087274030) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 139104396091627) (lf 1044913185854963720) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424553) (lf 111055640756244) (lf 3424553) (lf 3424553)))) (node (node (node (lf 113810124972175) (lf 3178857) (lf 1107967979624480790) (lf 113810124972175)) (node (lf 12416639157) (lf 6715425574329711493144) (lf 1098993765584846930) (lf 12416639157)) (node (lf 135804116066455) (lf 9372081013107238862932) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775538391) (lf 1126015363751493640) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1269787) (lf 1080943082922860560) (lf 9002956948562189631514) (lf 1269787)) (node (lf 499769) (lf 9298140883638609985564) (lf 499769) (lf 499769)) (node (lf 9224362949183415074970) (lf 10804936724) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 114852675792889672121417788) (lf 1062964968028782604) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 319523) (lf 927836086473351212) (lf 909818391576526886) (lf 319523)) (node (lf 58829174300683) (lf 9150512894450206359592) (lf 58829174300683) (lf 58829174300683)) (node (lf 2105561) (lf 141302814277682) (lf 2105561) (lf 2105561)) (node (lf 3375377) (lf 7748524301755060109326) (lf 3375377) (lf 3375377))) (node (node (lf 7583703081) (lf 1117024657037197379) (lf 1126008766681628722) (lf 7583703081)) (node (lf 7583965201) (lf 8855364995867386429492) (lf 7583965201) (lf 7583965201)) (node (lf 62129856929839) (lf 10066509832) (lf 62129856929839) (lf 62129856929839)) (node (lf 3473723) (lf 16509747220) (lf 3473723) (lf 3473723)))) (node (node (node (lf 82209907429036952849072136) (lf 3539313) (lf 8707809041183276679190) (lf 82209907429036952849072136)) (node (lf 104466222637210) (lf 7822131141761518780444) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973286937) (lf 17247076360) (lf 5973286937) (lf 5973286937)) (node (lf 66528440295513) (lf 3355607052) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 102265185861787) (lf 1080947480969371672) (lf 13556596772) (lf 102265185861787)) (node (lf 1515681) (lf 6715425577628246376478) (lf 1515681) (lf 1515681)) (node (lf 14832853149) (lf 88521021095962) (lf 14832853149) (lf 14832853149)) (node (lf 69827243728991) (lf 1044913185855012878) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 12215189671) (lf 819754092724666420) (lf 13556596786) (lf 12215189671)) (node (lf 1679437) (lf 7600869300864496861228) (lf 1679437) (lf 1679437)) (node (lf 1621357445551554600) (lf 945866981079924810) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3408153) (lf 9224317870850037137422) (lf 3408153) (lf 3408153))) (node (node (lf 1482805) (lf 6641530507245635469328) (lf 8707773038774536716358) (lf 1482805)) (node (lf 133605092925651) (lf 9372062982216054931510) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279994892218925104) (lf 294920) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3424585) (lf 1062960569982205972) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1188989886728962057) (lf 3227987) (lf 7305604289999667413014) (lf 1188989886728962057)) (node (lf 65425170161715) (lf 9371765723749927010320) (lf 8707809069770579001418) (lf 65425170161715)) (node (lf 1098999269854716114) (lf 9372062984415078187066) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 66528305913909) (lf 16509747208) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1252030385236410391) (lf 3277179) (lf 108861986488346) (lf 1252030385236410391)) (node (lf 16980091067) (lf 8043564128240474112028) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694859) (lf 17247272972) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727731871803) (lf 945847186716147724) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 17044242358287) (lf 783713201077731358) (lf 111058056986660) (lf 17044242358287)) (node (lf 1468220762757849154) (lf 8043708244528061857822) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 17114587355) (lf 17248337958) (lf 17114587355) (lf 17114587355)) (node (lf 2105593) (lf 78068681310222) (lf 2105593) (lf 2105593))) (node (node (lf 1417261) (lf 1117002666804314179) (lf 134153975529546) (lf 1417261)) (node (lf 61028197556239) (lf 9298122878036193493036) (lf 61028197556239) (lf 61028197556239)) (node (lf 137454793089226) (lf 129749619933192) (lf 137454793089226) (lf 137454793089226)) (node (lf 3178789) (lf 10334978068) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9887797121271134789642) (lf 3408225) (lf 115458787917846) (lf 9887797121271134789642)) (node (lf 9076653869361651826838) (lf 6862900447727854010392) (lf 9076897073632771997770) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 9372062994310682837068) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041812513849524) (lf 945866977925742600) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 48929945329673) (lf 684626312694005776) (lf 1125984577425653786) (lf 48929945329673)) (node (lf 12819325111) (lf 9150422815860589019164) (lf 12819325111) (lf 12819325111)) (node (lf 122610245066907) (lf 725164211931660302) (lf 122610245066907) (lf 122610245066907)) (node (lf 9372081034555501134010) (lf 909835981346619404) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 8191210140627843104910) (lf 954855485616971816) (lf 134151559610406) (lf 8191210140627843104910)) (node (lf 15638012103) (lf 7896026211044618059816) (lf 15638012103) (lf 15638012103)) (node (lf 1056849) (lf 15839010924) (lf 1056849) (lf 1056849)) (node (lf 3514795) (lf 127552879132686) (lf 3514795) (lf 3514795))) (node (node (lf 855780697969049742) (lf 1135023662652096579) (lf 135255768875116) (lf 855780697969049742)) (node (lf 999913480378695822) (lf 8855364992568851546158) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104127639725) (lf 2416082952) (lf 139104127639725) (lf 139104127639725)) (node (lf 3506477) (lf 909818389160312852) (lf 3506477) (lf 3506477)))) (node (node (node (lf 113260302041231) (lf 3244397) (lf 8560181045397803286550) (lf 113260302041231)) (node (lf 12416622761) (lf 8043618169236979400728) (lf 1126027458379628648) (lf 12416622761)) (node (lf 9076770979996205891734) (lf 9298276025712291807322) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775308983) (lf 137447141654536) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 32437539397643) (lf 702645109250031640) (lf 9003074042152501477402) (lf 32437539397643)) (node (lf 1056817) (lf 6715371534432717832222) (lf 1056817) (lf 1056817)) (node (lf 6241869901) (lf 141303619682324) (lf 6241869901) (lf 6241869901)) (node (lf 139105067180221) (lf 1108013059601661964) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1315075283132653602) (lf 1080958476085649452) (lf 8707809049979369701414) (lf 1315075283132653602)) (node (lf 99740291179273090748661770) (lf 9298239969427482083368) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9445732885817342951584) (lf 141304022384690) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490065) (lf 9224263827654508593166) (lf 3490065) (lf 3490065))) (node (node (lf 11879702673) (lf 1135043453861691427) (lf 1098989367538040882) (lf 11879702673)) (node (lf 14027448465) (lf 9298239976024551850036) (lf 14027448465) (lf 14027448465)) (node (lf 69826438324303) (lf 84664811470856) (lf 69826438324303) (lf 69826438324303)) (node (lf 3408193) (lf 127550328553492) (lf 3408193) (lf 3408193)))) (node (node (node (lf 936845490254913678) (lf 3342709) (lf 9076843001849941131286) (lf 936845490254913678)) (node (lf 137451571470490) (lf 9150296715071022415900) (lf 137451571470490) (lf 137451571470490)) (node (lf 16711885015) (lf 88520752545800) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445145505848) (lf 135247849226252) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 119859250970779) (lf 711654507528044572) (lf 901156) (lf 119859250970779)) (node (lf 2105505) (lf 8043591150937750011934) (lf 2105505) (lf 2105505)) (node (lf 16980353229) (lf 891797397272313882) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711704186634747966) (lf 82472901722126) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 31338833174565) (lf 981883680853614644) (lf 901170) (lf 31338833174565)) (node (lf 12249052440094493458444) (lf 8855247897879028072492) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132506789159081) (lf 1157562556744679498) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522841) (lf 9224434964440348983310) (lf 3522841) (lf 3522841))) (node (node (lf 64324987412517) (lf 9371648630159615164432) (lf 9224281872839343685702) (lf 64324987412517)) (node (lf 119861130461395) (lf 8043699252721969889338) (lf 119861130461395) (lf 119861130461395)) (node (lf 132506789224625) (lf 134148203511816) (lf 132506789224625) (lf 132506789224625)) (node (lf 3195211) (lf 1126010965704917012) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1812062219) (lf 3391829) (lf 82466727821334) (lf 1812062219)) (node (lf 65424633159703) (lf 9372026932528314974224) (lf 9224317903835385970762) (lf 65424633159703)) (node (lf 65426781003847) (lf 9150512912042392404040) (lf 65426781003847) (lf 65426781003847)) (node (lf 1675407238955171892) (lf 129749620244488) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 100615985504407) (lf 3416479) (lf 129752707727386) (lf 100615985504407)) (node (lf 12684992669) (lf 8043591149838238384156) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357961290) (lf 111061479538700) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13946306041455445884986) (lf 13288128524) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 52228882915343) (lf 927828389891956766) (lf 1044950569250865188) (lf 52228882915343)) (node (lf 14362935495) (lf 9150566932148176764958) (lf 14362935495) (lf 14362935495)) (node (lf 14967038111) (lf 2105394) (lf 14967038111) (lf 14967038111)) (node (lf 3219847) (lf 91268994875406) (lf 3219847) (lf 3219847))) (node (node (lf 129754989985965) (lf 981896874993221699) (lf 129756465823826) (lf 129754989985965)) (node (lf 100948774286038799349235726) (lf 9372026947921477763116) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930637) (lf 78066667864072) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309861) (lf 1044919782924828692) (lf 3309861) (lf 3309861)))) (node (node (node (lf 43432789811215) (lf 3514795) (lf 134150485868566) (lf 43432789811215)) (node (lf 3825655833) (lf 6641584554839210524696) (lf 1044950569653698642) (lf 3825655833)) (node (lf 135804653068499) (lf 9371909873022863589454) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827109511223) (lf 1098989367538040840) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 84628054252200188107210772) (lf 783705504496336912) (lf 891797395997245466) (lf 84628054252200188107210772)) (node (lf 12819292335) (lf 8043699236229295472668) (lf 12819292335) (lf 12819292335)) (node (lf 138003407855819) (lf 88520215904270) (lf 138003407855819) (lf 138003407855819)) (node (lf 9372076526007534436538) (lf 1098987168514752524) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 270365) (lf 1134999473396146216) (lf 1044926379994791974) (lf 270365)) (node (lf 15638143177) (lf 8855274917277769089064) (lf 15638143177) (lf 15638143177)) (node (lf 1827025) (lf 16375881844) (lf 1827025) (lf 1827025)) (node (lf 3260681) (lf 135249460641806) (lf 3260681) (lf 3260681))) (node (node (lf 855780697969049742) (lf 1144031961552699459) (lf 16778215534) (lf 855780697969049742)) (node (lf 5436465225) (lf 9150666020136072118318) (lf 5436465225) (lf 5436465225)) (node (lf 132507057627309) (lf 108856348934152) (lf 132507057627309) (lf 132507057627309)) (node (lf 3195187) (lf 409620) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9346855575561) (lf 3285391) (lf 7748542320551616135190) (lf 9346855575561)) (node (lf 16711622825) (lf 6346391615862070296604) (lf 9224480052113669275756) (lf 16711622825)) (node (lf 5973401685) (lf 9372081028500401651824) (lf 5973401685) (lf 5973401685)) (node (lf 1144050661371822294) (lf 9529573388) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 50029859659787) (lf 783709902542848024) (lf 891803990382395428) (lf 50029859659787)) (node (lf 1564849) (lf 6420241643651337650206) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 17248206870) (lf 8389369941) (lf 8389369941)) (node (lf 139104127525053) (lf 1126035154961088524) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 30239724216359) (lf 810743594935025710) (lf 9076843010646034153510) (lf 30239724216359)) (node (lf 129206509478091) (lf 7527055302971760164908) (lf 129206509478091) (lf 129206509478091)) (node (lf 1982698) (lf 945864778902454305) (lf 1982698) (lf 1982698)) (node (lf 3277077) (lf 9002920913168100835342) (lf 3277077) (lf 3277077))) (node (node (lf 16174686381) (lf 1144052852273938499) (lf 1098993765584617522) (lf 16174686381)) (node (lf 16174948553) (lf 9297996782744185028662) (lf 16174948553) (lf 16174948553)) (node (lf 13503521126143666798638) (lf 945840589646282760) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3522881) (lf 945864778902454292) (lf 3522881) (lf 3522881)))) (node (node (node (lf 46731190542357) (lf 3309943) (lf 84665751076890) (lf 46731190542357)) (node (lf 4094124077) (lf 6862945485923151052828) (lf 4094124077) (lf 4094124077)) (node (lf 14564368537) (lf 2105352) (lf 14564368537) (lf 14564368537)) (node (lf 136905775456473) (lf 84664811470860) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 51129237069845) (lf 819740898585133084) (lf 108856349179940) (lf 51129237069845)) (node (lf 680003) (lf 7527109338470707314718) (lf 680003) (lf 680003)) (node (lf 6376087639) (lf 1318948) (lf 6376087639) (lf 6376087639)) (node (lf 1153061709118619870) (lf 8707538820807587446798) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 26940786647049) (lf 1144013269854871604) (lf 111063962566726) (lf 26940786647049)) (node (lf 130306155323595) (lf 7896026213243641315372) (lf 130306155323595) (lf 130306155323595)) (node (lf 131957033337000) (lf 1108000967859552338) (lf 131957033337000) (lf 131957033337000)) (node (lf 3375389) (lf 9224480000436622770190) (lf 3375389) (lf 3375389))) (node (node (lf 64325524299813) (lf 7895918111459421437968) (lf 9002956972751445442630) (lf 64325524299813)) (node (lf 1744981) (lf 9298086856935755857978) (lf 1744981) (lf 1744981)) (node (lf 1153054011328954544) (lf 945847186716147720) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3375437) (lf 1098993765584617492) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 141841429446666) (lf 3539277) (lf 134148204118036) (lf 141841429446666)) (node (lf 16376070325) (lf 7527046280379342618640) (lf 1062958371093446726) (lf 16376070325)) (node (lf 12544308438262711230484) (lf 8855419042361449857082) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16846348531) (lf 13288128520) (lf 16846348531) (lf 16846348531))) (node (node (lf 1243039680132481045) (lf 3449251) (lf 84669777608730) (lf 1243039680132481045)) (node (lf 8389107765) (lf 7895981168451274506268) (lf 8389107765) (lf 8389107765)) (node (lf 1794139) (lf 134151224066056) (lf 1794139) (lf 1794139)) (node (lf 9445854497302006923448) (lf 294924) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 85837127663781805736280076) (lf 963856087936163868) (lf 1044943972181000228) (lf 85837127663781805736280076)) (node (lf 14228750536) (lf 8855274911780210950174) (lf 14228750536) (lf 14228750536)) (node (lf 8523604055) (lf 127554154201124) (lf 8523604055) (lf 8523604055)) (node (lf 2105473) (lf 6125012664882062114830) (lf 2105473) (lf 2105473))) (node (node (lf 128105521160359) (lf 954865381221621818) (lf 134153707094086) (lf 128105521160359)) (node (lf 15906611405) (lf 7527172396562072010796) (lf 15906611405) (lf 15906611405)) (node (lf 7315742795) (lf 1126029660020228204) (lf 7315742795) (lf 7315742795)) (node (lf 3522845) (lf 909809593067159572) (lf 3522845) (lf 3522845)))) (node (node (node (lf 24740957921293) (lf 3473751) (lf 7453232285785140805654) (lf 24740957921293)) (node (lf 105015642742935) (lf 6715317487938654404632) (lf 9224416983027188301898) (lf 105015642742935)) (node (lf 103366625961301253300994070) (lf 9372062992111659581512) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104933028053) (lf 909835981346619400) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117658348617879) (lf 3359103) (lf 891797393312727066) (lf 117658348617879)) (node (lf 4228341791) (lf 7379535384781250838556) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139091) (lf 141303082745868) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204713140443) (lf 901132) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 87421577519247) (lf 1144001175226966046) (lf 11140481062) (lf 87421577519247)) (node (lf 57729259986953) (lf 7527046293573482151976) (lf 57729259986953) (lf 57729259986953)) (node (lf 778329) (lf 13557047370) (lf 778329) (lf 778329)) (node (lf 3293443) (lf 9002758783581515202574) (lf 3293443) (lf 3293443))) (node (node (lf 1433647) (lf 981897974504865859) (lf 129757942218856) (lf 1433647)) (node (lf 113813078204559) (lf 9297996778346138517550) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314407980) (lf 891790796242665480) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3260711) (lf 294932) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9961593105863934074890) (lf 3260771) (lf 1062931982679687190) (lf 9961593105863934074890)) (node (lf 3825541145) (lf 7822194189957278826520) (lf 9003074072938827055186) (lf 3825541145)) (node (lf 135804653068487) (lf 9372062995410194464846) (lf 135804653068487) (lf 135804653068487)) (node (lf 1684412239320891446) (lf 115456103563272) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 972878685320454294) (lf 954842291477438480) (lf 9224281848650087874586) (lf 972878685320454294)) (node (lf 17114325151) (lf 9371909845535072895004) (lf 17114325151) (lf 17114325151)) (node (lf 8191345281055680184474) (lf 270356) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419804) (lf 1098989367538040844) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319065) (lf 900814488306475052) (lf 8707755006783841157158) (lf 1319065)) (node (lf 58829040082955) (lf 9371846801737359360040) (lf 58829040082955) (lf 58829040082955)) (node (lf 2105565) (lf 16778272890) (lf 2105565) (lf 2105565)) (node (lf 3326221) (lf 1098956382189010958) (lf 3326221) (lf 3326221))) (node (node (lf 3288703017) (lf 1135026961187029059) (lf 945864778902454322) (lf 3288703017)) (node (lf 5436448785) (lf 8043618184630142189620) (lf 5436448785) (lf 5436448785)) (node (lf 1135037413930401964) (lf 135247849226248) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3506487) (lf 15838576660) (lf 3506487) (lf 3506487)))) (node (node (node (lf 82208726765350394861289480) (lf 3457393) (lf 9076707893861119770646) (lf 82208726765350394861289480)) (node (lf 11585104751533025091610) (lf 7379409283991684235292) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8120901717) (lf 137449759055994) (lf 8120901717) (lf 8120901717)) (node (lf 2039929) (lf 2416082956) (lf 2039929) (lf 2039929))) (node (node (lf 10404369013426366930954) (lf 927825091357073432) (lf 1125991174495322148) (lf 10404369013426366930954)) (node (lf 1548449) (lf 8043555122140730982430) (lf 1548449) (lf 1548449)) (node (lf 14832853205) (lf 88520753266710) (lf 14832853205) (lf 14832853205)) (node (lf 9445872510601273245884) (lf 78068681179150) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 100617059377319) (lf 963865983540813870) (lf 9224471006431507546150) (lf 100617059377319)) (node (lf 128656686547147) (lf 6862999537914772619308) (lf 128656686547147) (lf 128656686547147)) (node (lf 66527500509225) (lf 1107994370789785670) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277079) (lf 945833994456023054) (lf 3277079) (lf 3277079))) (node (node (lf 1378131176279400482) (lf 8043465042451602014224) (lf 1126034055449444402) (lf 1378131176279400482)) (node (lf 1522266157712302146) (lf 9371900852629469298742) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 111225898279995991999184976) (lf 1107970178647539720) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3260743) (lf 1126008766681628692) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 40134926082057) (lf 3539279) (lf 1126035154961088532) (lf 40134926082057)) (node (lf 31339772796967) (lf 6715398548333900709904) (lf 1126008766681956422) (lf 31339772796967)) (node (lf 16443416787) (lf 9150666026733141884986) (lf 16443416787) (lf 16443416787)) (node (lf 2007157) (lf 15838576648) (lf 2007157) (lf 2007157))) (node (node (lf 47830836387863) (lf 3187075) (lf 7305658335394219212826) (lf 47830836387863)) (node (lf 12685107381) (lf 6862972507520915324956) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905947) (lf 10804690956) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827377979483) (lf 11140382732) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 990895282853224602) (lf 1134992876326379548) (lf 945866977925742628) (lf 990895282853224602)) (node (lf 12027664488512367419458) (lf 8043681222930297585694) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 8523603999) (lf 141304022384676) (lf 8523603999) (lf 8523603999)) (node (lf 1056881) (lf 693632415322816526) (lf 1056881) (lf 1056881))) (node (node (lf 127555698237606) (lf 1144016568389754938) (lf 127556905664586) (lf 127555698237606)) (node (lf 61028197556295) (lf 9371864818334892130348) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846266603) (lf 98312) (lf 16846266603) (lf 16846266603)) (node (lf 3473695) (lf 1107967979624251412) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9887652997286160605194) (lf 3490139) (lf 10066739222) (lf 9887652997286160605194)) (node (lf 1107989974287311014) (lf 8043483061248158040088) (lf 9224434997425697816650) (lf 1107989974287311014)) (node (lf 119311441748167) (lf 9150666036628746534988) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135043461982863572) (lf 1098987168514752520) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1253401) (lf 3473791) (lf 84669777723418) (lf 1253401)) (node (lf 4228243487) (lf 7896044218846057807900) (lf 4228243487) (lf 4228243487)) (node (lf 138003542139035) (lf 137449758998540) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204578791611) (lf 111055640870924) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 7010483411371519295630) (lf 837761894164414504) (lf 127554489745446) (lf 7010483411371519295630)) (node (lf 12101532535098593320968) (lf 8855220874082240544808) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1056861) (lf 17248698450) (lf 1056861) (lf 1056861)) (node (lf 3416479) (lf 108861181181966) (lf 3416479) (lf 3416479))) (node (node (lf 11142328850567662002190) (lf 1144027563506122819) (lf 137454523727976) (lf 11142328850567662002190)) (node (lf 8191291231262545068174) (lf 9150485876150976970798) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873101) (lf 1098956382188716040) (lf 132507057873101) (lf 132507057873101)) (node (lf 3506473) (lf 137447141048340) (lf 3506473) (lf 3506473)))) (node (node (node (lf 113811198713999) (lf 3211625) (lf 1125982378402398230) (lf 113811198713999)) (node (lf 12416639145) (lf 7600869289869380583448) (lf 1108000964973805650) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 9298276023513268551766) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775538359) (lf 1099005860212703240) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 17044376608779) (lf 1116971880478695440) (lf 9224317877447106904090) (lf 17044376608779)) (node (lf 499761) (lf 9371927859933582409756) (lf 499761) (lf 499761)) (node (lf 9224371956382669815962) (lf 108862456250388) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792886373586534460) (lf 115456103563276) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 417827) (lf 954857684640227372) (lf 9002920926362240368678) (lf 417827)) (node (lf 58829979607051) (lf 9298086847040151207976) (lf 58829979607051) (lf 58829979607051)) (node (lf 1777825) (lf 134151224066098) (lf 1777825) (lf 1777825)) (node (lf 3408145) (lf 8707754993589701623822) (lf 3408145) (lf 3408145))) (node (node (lf 7583703057) (lf 1135039055815114787) (lf 945866977925742642) (lf 7583703057)) (node (lf 14027448525) (lf 9150566944242804670516) (lf 14027448525) (lf 14027448525)) (node (lf 69826572574799) (lf 82466727706632) (lf 69826572574799) (lf 69826572574799)) (node (lf 3522875) (lf 16778215444) (lf 3522875) (lf 3522875)))) (node (node (node (lf 82209907429036952849055752) (lf 3178869) (lf 945838392502534166) (lf 82209907429036952849055752)) (node (lf 137451705696443) (lf 7895918118056491204636) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901657) (lf 88520215609352) (lf 8120901657) (lf 8120901657)) (node (lf 66528306077753) (lf 108856348934156) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 119857371906203) (lf 1116976278525206552) (lf 14093533220) (lf 119857371906203)) (node (lf 2105529) (lf 6862999530218191224862) (lf 2105529) (lf 2105529)) (node (lf 14832804045) (lf 10805788698) (lf 14832804045) (lf 14832804045)) (node (lf 69827243663455) (lf 1098956382188765198) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 12215238823) (lf 837768491234181172) (lf 14093533234) (lf 12215238823)) (node (lf 59928551710733) (lf 7822230229749414133804) (lf 59928551710733) (lf 59928551710733)) (node (lf 1621361843598065704) (lf 1157554860163170378) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3424537) (lf 9003056021156922195982) (lf 3424537) (lf 3424537))) (node (node (lf 31339638579237) (lf 6862891436130552741904) (lf 909835983762571334) (lf 31339638579237)) (node (lf 133605361361107) (lf 9372080996614564446262) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507057856721) (lf 3355738120) (lf 132507057856721) (lf 132507057856721)) (node (lf 3457353) (lf 111058056986644) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1006739467) (lf 3277139) (lf 8559982887014198624278) (lf 1006739467)) (node (lf 30239992635415) (lf 8043618164838932889616) (lf 945866979804856394) (lf 30239992635415)) (node (lf 1761367) (lf 8855355999663247949896) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 16778215432) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1252047977422454807) (lf 3342715) (lf 111061009776666) (lf 1252047977422454807)) (node (lf 12685058221) (lf 6862999529118679597084) (lf 12685058221) (lf 12685058221)) (node (lf 50033349713947) (lf 1318924) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243630651) (lf 1098969576328445964) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 34636696870935) (lf 810734798842003486) (lf 1098989367538040868) (lf 34636696870935)) (node (lf 118211393167559) (lf 8043735266125826129950) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070879) (lf 1044926383820439590) (lf 14967070879) (lf 14967070879)) (node (lf 2105585) (lf 945833992576598030) (lf 2105585) (lf 2105585))) (node (node (lf 59926403915789) (lf 1135017065582231619) (lf 135253487173706) (lf 59926403915789)) (node (lf 61028197523471) (lf 9298140892434703007788) (lf 61028197523471) (lf 61028197523471)) (node (lf 1941613) (lf 7382073352) (lf 1941613) (lf 1941613)) (node (lf 3195173) (lf 84665750994964) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1171471) (lf 3440993) (lf 127553416003606) (lf 1171471)) (node (lf 1107989974220062870) (lf 7895918115857467949080) (lf 9224471026222716846154) (lf 1107989974220062870)) (node (lf 119311441649815) (lf 9372081008709192351820) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135043461982617780) (lf 1044946171204288520) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 48932092846101) (lf 702640711203520528) (lf 7453376403172240179226) (lf 48932092846101)) (node (lf 12819325103) (lf 9297996768450533867548) (lf 12819325103) (lf 12819325103)) (node (lf 138003676356811) (lf 88520215789582) (lf 138003676356811) (lf 138003676356811)) (node (lf 9372081034555501002938) (lf 945864778902454284) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 8191210140627843072142) (lf 1080956277062393896) (lf 135251071254566) (lf 8191210140627843072142)) (node (lf 128107132035271) (lf 7379535391378320605224) (lf 128107132035271) (lf 128107132035271)) (node (lf 106390194915959185433296928) (lf 17248911468) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3547567) (lf 129751902421006) (lf 3547567) (lf 3547567))) (node (node (lf 104465417232550) (lf 1144030862041055299) (lf 137454792163436) (lf 104465417232550)) (node (lf 999912930287337614) (lf 9150512897748741242926) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 130307900154029) (lf 91262015406088) (lf 130307900154029) (lf 130307900154029)) (node (lf 3359023) (lf 1044926379994693652) (lf 3359023) (lf 3359023)))) (node (node (node (lf 113261375783055) (lf 3309933) (lf 8707754997987748134934) (lf 113261375783055)) (node (lf 12416622745) (lf 9372026936926361485336) (lf 9076897090125446414440) (lf 12416622745)) (node (lf 9076798002144061472918) (lf 9372063002007264231514) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310421719) (lf 1126035154961088520) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 50029725442059) (lf 711652308504789016) (lf 1125984577426145306) (lf 50029725442059)) (node (lf 96718788214909369626001440) (lf 6862945487022662680606) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 135250735710228) (lf 8389369947) (lf 8389369947)) (node (lf 139105067049149) (lf 1126027458379579404) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1315079681179164706) (lf 1116987273641484332) (lf 945847188595556390) (lf 1315079681179164706)) (node (lf 99740291233316286277107722) (lf 9372026945722454507560) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 876611) (lf 909835981346619425) (lf 876611) (lf 876611)) (node (lf 3522833) (lf 7748542316153569624078) (lf 3522833) (lf 3522833))) (node (node (lf 16174686383) (lf 1135043453861691459) (lf 1107996566926999602) (lf 16174686383)) (node (lf 14027432137) (lf 9372026952319524274228) (lf 14027432137) (lf 14027432137)) (node (lf 69826438094895) (lf 10334978056) (lf 69826438094895) (lf 69826438094895)) (node (lf 3440961) (lf 135247849472020) (lf 3440961) (lf 3440961)))) (node (node (node (lf 936845490254913678) (lf 3211639) (lf 1098960780236013590) (lf 936845490254913678)) (node (lf 137451705688218) (lf 9297870667660967264284) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564384921) (lf 270344) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955257345633878072) (lf 137447140917260) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1286173) (lf 774704902311346204) (lf 16375513124) (lf 1286173)) (node (lf 9445588753034933305504) (lf 6863008537417445982238) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832738461) (lf 909811795781828634) (lf 14832738461) (lf 14832738461)) (node (lf 115457138711704186634616894) (lf 675618012786769934) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 22542605918217) (lf 1080962874132160564) (lf 16375513138) (lf 22542605918217)) (node (lf 100344827939109294114947084) (lf 9150395803058917769260) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835670185) (lf 1157552661676752978) (lf 136904835670185) (lf 136904835670185)) (node (lf 3244315) (lf 1125977980356378638) (lf 3244315) (lf 3244315))) (node (node (lf 64324987412501) (lf 6346391609265000529936) (lf 8560235114981610897478) (lf 64324987412501)) (node (lf 133055269994707) (lf 8043708259921224646714) (lf 133055269994707) (lf 133055269994707)) (node (lf 1153054011597586640) (lf 137447141048328) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3244363) (lf 1044950569250865172) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 5033287691) (lf 3424597) (lf 909809593067274262) (lf 5033287691)) (node (lf 93694038668630720082395158) (lf 9372080975723843518480) (lf 8707908148962381332554) (lf 93694038668630720082395158)) (node (lf 47834326425623) (lf 9298086864632337252424) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028083) (lf 7382384648) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118208171548823) (lf 3441021) (lf 10335666202) (lf 118208171548823)) (node (lf 16980091053) (lf 6863008536317934354460) (lf 16980091053) (lf 16980091053)) (node (lf 104575551798932480008470554) (lf 115459526115340) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 13946297033705294348346) (lf 13556596748) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 52231030431771) (lf 981871586225709086) (lf 115456103563300) (lf 52231030431771)) (node (lf 14362984647) (lf 9298140884738121613342) (lf 14362984647) (lf 14362984647)) (node (lf 17114587343) (lf 13288874054) (lf 17114587343) (lf 17114587343)) (node (lf 3227907) (lf 747675606824828942) (lf 3227907) (lf 3227907))) (node (node (lf 15839133869) (lf 1080976068271767619) (lf 14093762642) (lf 15839133869)) (node (lf 114912858300615) (lf 9298276000423524368428) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930605) (lf 675618010907656200) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326245) (lf 1098962979258581012) (lf 3326245) (lf 3326245)))) (node (node (node (lf 43433863553039) (lf 3539297) (lf 135249997512726) (lf 43433863553039)) (node (lf 8120639543) (lf 6715371531134182948888) (lf 9003056058540317540434) (lf 8120639543)) (node (lf 122609976631447) (lf 9298140911126400680014) (lf 122609976631447) (lf 122609976631447)) (node (lf 66528440148023) (lf 1107996566926999560) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 84628054252200188107210760) (lf 810727102260609040) (lf 9002902905366661087258) (lf 84628054252200188107210760)) (node (lf 12819292319) (lf 8043708243428550230044) (lf 12819292319) (lf 12819292319)) (node (lf 120410684874907) (lf 891801246435426318) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 1126008766681628684) (lf 2072701) (lf 2072701))) (node (node (lf 270361) (lf 1144006672785104936) (lf 1062940778772709414) (lf 270361)) (node (lf 1044953874766045382) (lf 9150422822457658785832) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 2105567) (lf 17248977012) (lf 2105567) (lf 2105567)) (node (lf 3293449) (lf 137448483930126) (lf 3293449) (lf 3293449))) (node (node (lf 104465350049934) (lf 1080983764853276707) (lf 135256305746036) (lf 104465350049934)) (node (lf 7583965263) (lf 9298239972726016966702) (lf 7583965263) (lf 7583965263)) (node (lf 139104127393965) (lf 111055640625160) (lf 139104127393965) (lf 139104127393965)) (node (lf 3277107) (lf 13288128532) (lf 3277107) (lf 3277107)))) (node (node (node (lf 26939175854093) (lf 3342703) (lf 8560199059796312801302) (lf 26939175854093)) (node (lf 16711622809) (lf 6420178592157042720796) (lf 1126034055449444462) (lf 16711622809)) (node (lf 5973401673) (lf 9372081032898448162936) (lf 5973401673) (lf 5973401673)) (node (lf 1144050661371822262) (lf 891790796242665484) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 50031738740763) (lf 810731500307120152) (lf 1044926379994693668) (lf 50031738740763)) (node (lf 1564833) (lf 6641602572536254922782) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 88520752775190) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513900345131228) (lf 675618010907705358) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10846928735012546469922) (lf 900815587818102830) (lf 9224416963235979001894) (lf 10846928735012546469922)) (node (lf 129207314784459) (lf 7600842279266732589100) (lf 129207314784459) (lf 129207314784459)) (node (lf 1908841) (lf 945864782056669254) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 9076707889463073259534) (lf 3293461) (lf 3293461))) (node (node (lf 11879653521) (lf 5756068777307456864272) (lf 1099005860212703282) (lf 11879653521)) (node (lf 14027399313) (lf 9371846809433940754486) (lf 14027399313) (lf 14027399313)) (node (lf 13503584176538449985582) (lf 1044919782924828680) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3547567) (lf 1044943972181000212) (lf 3547567) (lf 3547567)))) (node (node (node (lf 46732801155093) (lf 3342711) (lf 891797393312612378) (lf 46732801155093)) (node (lf 4094124061) (lf 8043537106642709839900) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 111061479538696) (lf 16711885001) (lf 16711885001)) (node (lf 136905775456441) (lf 747682203089190924) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 33537051025421) (lf 837755297094647836) (lf 111055640870948) (lf 33537051025421)) (node (lf 14295867593) (lf 7600896314765679738910) (lf 14295867593) (lf 14295867593)) (node (lf 6376087631) (lf 2105380) (lf 6376087631) (lf 6376087631)) (node (lf 1153061709118619838) (lf 9002686725987477143566) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 57727112224777) (lf 927841584031490102) (lf 115462009143366) (lf 57727112224777)) (node (lf 14832738507) (lf 9371765739143089799212) (lf 14832738507) (lf 14832738507)) (node (lf 136355079848104) (lf 1157562557281550418) (lf 136355079848104) (lf 136355079848104)) (node (lf 3391773) (lf 693636807732150292) (lf 3391773) (lf 3391773))) (node (node (lf 64324987297813) (lf 8043492064049366286352) (lf 9224317901636362715206) (lf 64324987297813)) (node (lf 64327135158293) (lf 9371873833230728282170) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445818463007429755056) (lf 1098969576328445960) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3391821) (lf 127550731649044) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 22541666230281) (lf 3359055) (lf 135247849963540) (lf 22541666230281)) (node (lf 16376103093) (lf 7600833256674315042832) (lf 9076861042636729712710) (lf 16376103093)) (node (lf 14564368595) (lf 9150566947541339553850) (lf 14564368595) (lf 14564368595)) (node (lf 16577880275) (lf 13556596744) (lf 16577880275) (lf 16577880275))) (node (node (lf 1243039680132513813) (lf 3473785) (lf 1098962979258662938) (lf 1243039680132513813)) (node (lf 4094009373) (lf 8043555121041219354652) (lf 4094009373) (lf 4094009373)) (node (lf 51133398212635) (lf 135250735710216) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445854496202495295672) (lf 3355738124) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85837127663781805736230924) (lf 981870486714081308) (lf 108859033698340) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 9150422816960100646942) (lf 1630279) (lf 1630279)) (node (lf 6376054815) (lf 134151224066084) (lf 6376054815) (lf 6376054815)) (node (lf 1056895) (lf 84671925010446) (lf 1056895) (lf 1056895))) (node (node (lf 101166882300070) (lf 981886979388497978) (lf 135253218738246) (lf 101166882300070)) (node (lf 1062970472298815690) (lf 8043699245025388494892) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 8255299691) (lf 137449758998638) (lf 8255299691) (lf 8255299691)) (node (lf 3359007) (lf 945838390622994452) (lf 3359007) (lf 3359007)))) (node (node (node (lf 42333143965709) (lf 3359067) (lf 8560036930209727168534) (lf 42333143965709)) (node (lf 135802505322663) (lf 6862891440528599253016) (lf 1062960570116702282) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 9372081006510169096264) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104933028021) (lf 945864778902454280) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117659959230615) (lf 3383707) (lf 945840589646479386) (lf 117659959230615)) (node (lf 8523341883) (lf 7527109337371195686940) (lf 8523341883) (lf 8523341883)) (node (lf 121510733439131) (lf 134151224066060) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067229403) (lf 16375513100) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 105014032031887) (lf 774711499381112872) (lf 108862791794726) (lf 105014032031887)) (node (lf 12101532535098593321030) (lf 7822194198753371848744) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1056863) (lf 17248632906) (lf 1056863) (lf 1056863)) (node (lf 3318163) (lf 9076545759876487626766) (lf 3318163) (lf 3318163))) (node (node (lf 26941189316623) (lf 1080977167783411779) (lf 15570157672) (lf 26941189316623)) (node (lf 122609439694991) (lf 9371783754641110941742) (lf 122609439694991) (lf 122609439694991)) (node (lf 13429734148749316948012) (lf 909805195020582920) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3309863) (lf 3355738132) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9961593105864873598986) (lf 3309923) (lf 82470754467862) (lf 9961593105864873598986)) (node (lf 8120639529) (lf 8043555118842196099096) (lf 9076861049233799479378) (lf 8120639529)) (node (lf 122609976533143) (lf 9372081009808703979598) (lf 122609976533143) (lf 122609976533143)) (node (lf 1684415537855774774) (lf 1098993765584617480) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 972878685320454294) (lf 963849490866397200) (lf 8560235090792355086362) (lf 972878685320454294)) (node (lf 516153) (lf 8855419025868775440412) (lf 516153) (lf 516153)) (node (lf 9224371956933029675162) (lf 1318932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419772) (lf 1107996566926999564) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319057) (lf 918828887084204067) (lf 7748542329347709157414) (lf 1319057)) (node (lf 58829979639883) (lf 9371864816135868874792) (lf 58829979639883) (lf 58829979639883)) (node (lf 1810593) (lf 17249026170) (lf 1810593) (lf 1810593)) (node (lf 3211535) (lf 1107963581577969678) (lf 3211535) (lf 3211535))) (node (node (lf 3288702993) (lf 1144034160575987779) (lf 1062958370958917682) (lf 3288702993)) (node (lf 7583965257) (lf 9298077846437966217268) (lf 7583965257) (lf 7583965257)) (node (lf 1135039063399170220) (lf 137447140917256) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3359035) (lf 901140) (lf 3359035) (lf 3359035)))) (node (node (node (lf 82209907356971112272592904) (lf 3482023) (lf 9224281846451064619030) (lf 82209907356971112272592904)) (node (lf 138001394393243) (lf 7526983236581629083676) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973385241) (lf 10804625416) (lf 5973385241) (lf 5973385241)) (node (lf 66528440393833) (lf 91262015406092) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10404369013426501148682) (lf 954846689523949592) (lf 409636) (lf 10404369013426501148682)) (node (lf 2105533) (lf 6862972508620426952734) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 1098966829831716886) (lf 14832853197) (lf 14832853197)) (node (lf 2089087) (lf 891790796242714638) (lf 2089087) (lf 2089087))) (node (node (lf 100067236446375) (lf 1116988373153112110) (lf 9224480013630762303526) (lf 100067236446375)) (node (lf 128657491853515) (lf 7379508371979579588652) (lf 128657491853515) (lf 128657491853515)) (node (lf 1621361844068098120) (lf 945866977925742625) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3293463) (lf 9002956941965119864846) (lf 3293463) (lf 3293463))) (node (node (lf 1378133375302656034) (lf 5829873768000938803216) (lf 7748542346939895201862) (lf 1378133375302656034)) (node (lf 1522266157846519874) (lf 9298140897932261146678) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 111225898279995991998988336) (lf 1125984577425457160) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3293511) (lf 945866977925742612) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1188972293469110281) (lf 3162451) (lf 693636808403271702) (lf 1188972293469110281)) (node (lf 65424767508503) (lf 7379481334988652527632) (lf 9076897071433748742214) (lf 65424767508503)) (node (lf 16443449557) (lf 9298239979323086733370) (lf 16443449557) (lf 16443449557)) (node (lf 68727597867093) (lf 901128) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 47832447000599) (lf 3219847) (lf 7453232287984164061210) (lf 47832447000599)) (node (lf 12685107373) (lf 7527055294175667142684) (lf 12685107373) (lf 12685107373)) (node (lf 52232909840411) (lf 17247141900) (lf 52232909840411) (lf 52232909840411)) (node (lf 69827377979451) (lf 891803990382395404) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120958896832669) (lf 1144000075715338268) (lf 1044946171204288548) (lf 120958896832669)) (node (lf 1468216364308684866) (lf 7600977379558972555294) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 14967070935) (lf 11140382753) (lf 14967070935) (lf 14967070935)) (node (lf 2105599) (lf 747675606019506190) (lf 2105599) (lf 2105599))) (node (node (lf 1044936280432255142) (lf 918844280247222339) (lf 129755928952906) (lf 1044936280432255142)) (node (lf 43435743043599) (lf 9150539918246993887276) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726091) (lf 111055640559624) (lf 15906726091) (lf 15906726091)) (node (lf 3490079) (lf 1125982378402168852) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9887797112474236461066) (lf 3318163) (lf 108861718052886) (lf 9887797112474236461066)) (node (lf 1107989974287310998) (lf 6198817661073102192664) (lf 1098989367538335818) (lf 1107989974287310998)) (node (lf 135804250415315) (lf 9372026965513663807564) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135043461982863540) (lf 1107994367903711240) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 13745439023113) (lf 3506559) (lf 1098962979258777626) (lf 13745439023113)) (node (lf 8523341871) (lf 8043618171436002656284) (lf 8523341871) (lf 8523341871)) (node (lf 122610245066955) (lf 88520215658510) (lf 122610245066955) (lf 122610245066955)) (node (lf 138004481663163) (lf 134148203626508) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 8191075032088930599054) (lf 900812289283219496) (lf 129753513033766) (lf 8191075032088930599054)) (node (lf 14027399367) (lf 9150368779262130241576) (lf 14027399367) (lf 14027399367)) (node (lf 1056857) (lf 15570575464) (lf 1056857) (lf 1056857)) (node (lf 3449251) (lf 111060204470286) (lf 3449251) (lf 3449251))) (node (node (lf 97318524477583) (lf 1080980466318344259) (lf 15838593132) (lf 97318524477583)) (node (lf 936862535504150670) (lf 9371846805035894243374) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507057873069) (lf 1107963581577674760) (lf 132507057873069) (lf 132507057873069)) (node (lf 3522857) (lf 11140382740) (lf 3522857) (lf 3522857)))) (node (node (node (lf 113811198828687) (lf 3309929) (lf 7453376400973216923670) (lf 113811198828687)) (node (lf 12416639129) (lf 7896017195049270280216) (lf 1126015363751723090) (lf 12416639129)) (node (lf 8191327264458147414166) (lf 9372081014206750490710) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204444672215) (lf 1108013059601661960) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 32437673631771) (lf 1134986279256612880) (lf 9003056027753991962650) (lf 32437673631771)) (node (lf 466993) (lf 9372026939125384740892) (lf 466993) (lf 466993)) (node (lf 1810525) (lf 111061479538708) (lf 1810525) (lf 1810525)) (node (lf 139105067245805) (lf 1108000964973576204) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 29140078370853) (lf 963864884029186092) (lf 9224281855247157641254) (lf 29140078370853)) (node (lf 99740291233317385855918146) (lf 9298140890235679752232) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2105553) (lf 141303619682354) (lf 2105553) (lf 2105553)) (node (lf 3440913) (lf 891790798927478798) (lf 3440913) (lf 3440913))) (node (node (lf 11879702701) (lf 1135039055815114819) (lf 1044946171204288562) (lf 11879702701)) (node (lf 14027448521) (lf 9298140896832749518900) (lf 14027448521) (lf 14027448521)) (node (lf 69826572574767) (lf 909809593067159560) (lf 69826572574767) (lf 69826572574767)) (node (lf 3350935) (lf 108856349179924) (lf 3350935) (lf 3350935)))) (node (node (node (lf 96767761850510) (lf 3277173) (lf 9002956946363166375958) (lf 96767761850510)) (node (lf 1126004373065261210) (lf 8043492070646436053020) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384981) (lf 8657207304) (lf 14564384981) (lf 14564384981)) (node (lf 113643749955258445950943320) (lf 111055640625164) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 981886983952629915) (lf 1134990677303123992) (lf 15570108452) (lf 981886983952629915)) (node (lf 1450145) (lf 7822230222052832739358) (lf 1450145) (lf 1450145)) (node (lf 16980353237) (lf 17248239642) (lf 16980353237) (lf 16980353237)) (node (lf 69827243663423) (lf 675618011847245838) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1384489) (lf 918833285130903604) (lf 15570108466) (lf 1384489)) (node (lf 59929625468941) (lf 7896017206044386557996) (lf 59929625468941) (lf 59929625468941)) (node (lf 136905372803273) (lf 141300801060938) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473689) (lf 9076842997451894620174) (lf 3473689) (lf 3473689))) (node (node (lf 33538661834789) (lf 7600761199080276983824) (lf 9002920943954426413126) (lf 33538661834789)) (node (lf 133605361377491) (lf 8043681238323460374586) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507057856689) (lf 111055640756232) (lf 132507057856689) (lf 132507057856689)) (node (lf 3490121) (lf 1098989367538040852) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1812045835) (lf 3293523) (lf 9002704744784033169430) (lf 1812045835)) (node (lf 65424633258023) (lf 8043681215233716191248) (lf 9002956974950468698186) (lf 65424633258023)) (node (lf 65426915254355) (lf 9298077857433082495048) (lf 65426915254355) (lf 65426915254355)) (node (lf 1675407239156768820) (lf 111055640870920) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1252047979033067543) (lf 3375485) (lf 115459056353306) (lf 1252047979033067543)) (node (lf 12685058205) (lf 7379508363183486566428) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694811) (lf 2105356) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243499579) (lf 1125991174495322124) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 52228882915351) (lf 837756396606275614) (lf 1107996566926999588) (lf 52228882915351)) (node (lf 117661570236615) (lf 8043744273325080887326) (lf 117661570236615) (lf 117661570236615)) (node (lf 14967038159) (lf 409633) (lf 14967038159) (lf 14967038159)) (node (lf 3162371) (lf 1098956382188896270) (lf 3162371) (lf 3162371))) (node (node (lf 11068532865974057410572) (lf 1144024264971190339) (lf 137452510462026) (lf 11068532865974057410572)) (node (lf 61029271330831) (lf 9371927868729675431980) (lf 61029271330831) (lf 61029271330831)) (node (lf 68727060930667) (lf 135247849160712) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227941) (lf 891797393312530452) (lf 3227941) (lf 3227941)))) (node (node (node (lf 43431850270731) (lf 3473761) (lf 129752439291926) (lf 43431850270731)) (node (lf 1515577) (lf 8043492068447412797464) (lf 9224480033421971603530) (lf 1515577)) (node (lf 135804250415255) (lf 8855401038958056620110) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 1062960569982205960) (lf 2023543) (lf 2023543))) (node (node (lf 84626873552489231146975240) (lf 756683906732064784) (lf 7748524308352129875994) (lf 84626873552489231146975240)) (node (lf 12819325087) (lf 9371783744745506291740) (lf 12819325087) (lf 12819325087)) (node (lf 122610245001371) (lf 10805690382) (lf 122610245001371) (lf 122610245001371)) (node (lf 9372081034554964132026) (lf 1062958370958917644) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1318945) (lf 1116985074618007587) (lf 137450094542886) (lf 1318945)) (node (lf 128107668906183) (lf 7600896320263237877800) (lf 128107668906183) (lf 128107668906183)) (node (lf 1827037) (lf 1319022) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 9530359822) (lf 3178761) (lf 3178761))) (node (node (lf 96768768655502) (lf 1080981565829988419) (lf 16375513198) (lf 96768768655502)) (node (lf 1712209) (lf 9298086850338686091310) (lf 1712209) (lf 1712209)) (node (lf 139104396091597) (lf 163848) (lf 139104396091597) (lf 139104396091597)) (node (lf 3457327) (lf 1098969576328445972) (lf 3457327) (lf 3457327)))) (node (node (node (lf 113261375897743) (lf 3211631) (lf 9002902903167637831702) (lf 113261375897743)) (node (lf 16711622837) (lf 9372080980121890029592) (lf 1126029657402884204) (lf 16711622837)) (node (lf 9076798001593970114710) (lf 9298276037806919712880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805995245751) (lf 78067741605900) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 50031738724379) (lf 756688304778575896) (lf 9224480007033692536858) (lf 50031738724379)) (node (lf 1564861) (lf 7895963155152276619294) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 137449758998548) (lf 6241869853) (lf 6241869853)) (node (lf 139104664527069) (lf 129749754937356) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1315079681447600162) (lf 1135001672419401772) (lf 8707908129171172032550) (lf 1315079681447600162)) (node (lf 99740291233317385788735498) (lf 9372062974519473537064) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 194620672196642) (lf 909835985037639750) (lf 194620672196642) (lf 194620672196642)) (node (lf 3178773) (lf 8560199055398266290190) (lf 3178773) (lf 3178773))) (node (node (lf 11879686313) (lf 1144050653250650147) (lf 1126010965704917042) (lf 11879686313)) (node (lf 16174948557) (lf 9372080995515052818484) (lf 16174948557) (lf 16174948557)) (node (lf 13503584177088541573198) (lf 84665750994952) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3473729) (lf 137447141163028) (lf 3473729) (lf 3473729)))) (node (node (node (lf 114361021759633) (lf 3252619) (lf 1125982378402889750) (lf 114361021759633)) (node (lf 1548349) (lf 9371657643955939688476) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 1318920) (lf 14564368585) (lf 14564368585)) (node (lf 136905775554793) (lf 10066509836) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15944730714125) (lf 783712101566103580) (lf 16509747236) (lf 15944730714125)) (node (lf 581699) (lf 8043600158137004769310) (lf 581699) (lf 581699)) (node (lf 16980353181) (lf 91270269943844) (lf 16980353181) (lf 16980353181)) (node (lf 115457138711704186097745982) (lf 7453160223793056235534) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 57727112241189) (lf 1116991671687995444) (lf 16509747250) (lf 57727112241189)) (node (lf 12249124504285802504204) (lf 9297969755648862617644) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 136355549880520) (lf 1157554860700041298) (lf 136355549880520) (lf 136355549880520)) (node (lf 3277083) (lf 9076897040647423164430) (lf 3277083) (lf 3277083))) (node (node (lf 64325255864357) (lf 6862900443329807499280) (lf 8707809067571555745862) (lf 64325255864357)) (node (lf 133055538430163) (lf 8855364999165921312826) (lf 133055538430163) (lf 133055538430163)) (node (lf 1153054011597586608) (lf 11140382728) (lf 1153054011597586608) (lf 1153054011597586608)) (node (lf 3293515) (lf 1062964968028782612) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 5033385995) (lf 3539285) (lf 1062931982679572502) (lf 5033385995)) (node (lf 93696104730989123407757334) (lf 5829873772398985314328) (lf 1044946171607187530) (lf 93696104730989123407757334)) (node (lf 65426781003799) (lf 9371873840927309676616) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664576213) (lf 134148203626504) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782161559) (lf 3473789) (lf 134150754304026) (lf 118209782161559)) (node (lf 16980091037) (lf 7896026204447548293148) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608357357961242) (lf 141301337702412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13946306040904549089338) (lf 14093533196) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 86441664369572614550798358) (lf 1080950779504255006) (lf 1126015363751493668) (lf 86441664369572614550798358)) (node (lf 1646665) (lf 9371927861033094037534) (lf 1646665) (lf 1646665)) (node (lf 14966972575) (lf 17248600134) (lf 14966972575) (lf 14966972575)) (node (lf 3252619) (lf 7453232281387094294542) (lf 3252619) (lf 3252619))) (node (node (lf 129754989985965) (lf 1117004865827602499) (lf 134154512400466) (lf 129754989985965)) (node (lf 114912858300559) (lf 9372080991117006307372) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722466349) (lf 747675606019325960) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162407) (lf 1107970178647539732) (lf 3162407) (lf 3162407)))) (node (node (node (lf 43433863667727) (lf 3162467) (lf 137449020801046) (lf 43433863667727)) (node (lf 3825639465) (lf 7895963151853741735960) (lf 9076843034835289964626) (lf 3825639465)) (node (lf 135804116164807) (lf 9371927887421373104206) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975031351) (lf 1126010965704917000) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84628054252200188107194376) (lf 837748700024881168) (lf 9224263834251578359834) (lf 84628054252200188107194376)) (node (lf 17114325175) (lf 8043735265026314502172) (lf 17114325175) (lf 17114325175)) (node (lf 138003407855771) (lf 945844441963970574) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084845) (lf 945866977925742604) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270353) (lf 783720897659125804) (lf 1125991174495420454) (lf 270353)) (node (lf 1663051) (lf 9297996775047603634216) (lf 1663051) (lf 1663051)) (node (lf 1826977) (lf 16510099574) (lf 1826977) (lf 1826977)) (node (lf 3326217) (lf 909805195020877838) (lf 3326217) (lf 3326217))) (node (node (lf 3288719405) (lf 1080983764853276739) (lf 137455329034356) (lf 3288719405)) (node (lf 5436465169) (lf 7896026217641687826484) (lf 5436465169) (lf 5436465169)) (node (lf 1135039063399416012) (lf 127550328307720) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3309875) (lf 13556596756) (lf 3309875) (lf 3309875)))) (node (node (node (lf 26939175837705) (lf 3375473) (lf 8707773012386257649686) (lf 26939175837705)) (node (lf 1531963) (lf 6641539521041959993372) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 10805583884) (lf 8120901719) (lf 8120901719)) (node (lf 1117028513516011702) (lf 909805195020582924) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 50031738707979) (lf 837753098071392280) (lf 1062940778772611108) (lf 50031738707979)) (node (lf 2105535) (lf 6862963501421172195358) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 1044923634303172630) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345131196) (lf 78067741655054) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1324083581899038754) (lf 918829986596020270) (lf 1098969576329035814) (lf 1324083581899038754)) (node (lf 129207314800843) (lf 8855220876281263800364) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642313) (lf 1157552660871446598) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326229) (lf 9224281842053018107918) (lf 3326229) (lf 3326229))) (node (node (lf 16174686377) (lf 6346364587667236257808) (lf 1126027458379579442) (lf 16174686377)) (node (lf 16174948497) (lf 9371864823832450269238) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 1062934181702746120) (lf 1974385) (lf 1974385)) (node (lf 3162439) (lf 1062958370958917652) (lf 3162439) (lf 3162439)))) (node (node (node (lf 46732801187861) (lf 3375481) (lf 945840589646364698) (lf 46732801187861)) (node (lf 8389107771) (lf 6641602571436743295004) (lf 8389107771) (lf 8389107771)) (node (lf 14564270233) (lf 141300800765960) (lf 14564270233) (lf 14564270233)) (node (lf 136905641238745) (lf 10334978060) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 51129237069837) (lf 900805692213452828) (lf 127550328553508) (lf 51129237069837)) (node (lf 1679561) (lf 7822257243650597011486) (lf 1679561) (lf 1679561)) (node (lf 8523604059) (lf 10804936740) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099733975230) (lf 9076473702282449567758) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 89464347826477860678582280) (lf 1116992771199623222) (lf 127556637229126) (lf 89464347826477860678582280)) (node (lf 15906480331) (lf 7896044227642150830124) (lf 15906480331) (lf 15906480331)) (node (lf 1925227) (lf 1157554862176436328) (lf 1925227) (lf 1925227)) (node (lf 3440925) (lf 10066509844) (lf 3440925) (lf 3440925))) (node (node (lf 12617973941) (lf 6420223621556246741008) (lf 8707908146763358076998) (lf 12617973941)) (node (lf 12544308438262711230546) (lf 8043735281518988918842) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16577896691) (lf 1107976775717404680) (lf 16577896691) (lf 16577896691)) (node (lf 3440973) (lf 1099005860212703252) (lf 3440973) (lf 3440973)))))))
set_option maxRecDepth 524288 in
private def p35646 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f025a2c7150e1e2d142af8be8968b1c543878b4518452f962b08be499031e1c4184c358a6a1d463b6888510691cc639887508f0f229c3c34c33a67a2072617c0bf0efa041a5f6c7bb10eb223c43a4b9f8292053468041e5829a1c4c388870f0bfe196c32e862f082a082c0f583e3255607925c6c7150e221c3c5c68b9f18b52fae2ac862c97d315945aa4b458ac22d125cfc59f173d2e3638a870f0b3616845cd47558e6a1d525a3c2f10e1e2d1c3888c350e2a30bc17381a3171a167469a4be5800e3202185c30b24f2155a5eec22d042e284a41fc83f0aad2f2600c8557252a0d4a5a3c7130e1e30cc38a8c2f0e22171c5e48d0d0af22d1c2b08d3097931c443878713186630d45e48d090e2a1c4c388862f0ab216fa3bec77d11361daa432c73110c92df617682e710c7183410447ed90ce1fb2397c8630e5e1fac1964a518fd6221443147af8e6a1eba509c70f0e2a2fa43898beb14262f742af8a510e222fb459d8b7d17be16746bf4bdf8e2a1c4c2bb4aa38e261c4417682e7266d284e38782ff17be153c17982f100ee284c387871517d21c445f6859b14a23294013932d1545294699a870f0e262fac38a87110b7e2f9452852bb839a0f2c2f54bc1850a1b32528cbc10e1e151417982e725764cac99785950e1e1c4c5f5871117da1c142a582f305da4d041248a50a5771c3c3898beb0e222fb42a585450c1a183c95d53418516138c33a86cd11024cfe44d889897cb11942348be505fa2f72528c0c914a12f0638a8711266a1704387871317d62fb41768bc12673180c2ad4bc1a5d62f02997c70f0e2a2fa43898beb0abe2f7499a8711267216fc17e932ea67b221444e532f8e221c3c5f68713265e2faa99dc7350ee54ce638a8711266a16fc3878be90e262fac2af8bdd05da0b9c17e933783fe18d299ac559266a1c3c3898beb0e222fb417682e704122f065e08d098c22342466981f11a9d4cd6388871305da0b9c999c1ff0c5d4cc6446883ea65f2f943078d3ca65b151417982e7021d4cae0878aa2a6530be400e8352902b0f9c390c005102a216c39047e1824a03b239bc88d0e6d1ea63d487e106214c9e220831ca64b07f40ab53238e1e14742a953218ae21a1a544d32104fe09ec544532195020a2455a531f85aa19cc44187d4a63b4b9c083410d8286043241cc8390a694c6e38384d10d2e4c5629a93150de94c662e693178a6a4b5c98ac8a510614c360a184eb26194c4e98484c4a62318042ad530f839e067a986c5110aa517f638a85fc8fa71f4c16a530b8bc2176a1d6c3cf075a154a984c3f307ea1824264530786b20e1a982c16d030d4be697c82d4a60717fc32e43ad86620eb2980c45f25cd4bfe39a883ca5fb059411548838e5e220a973c5350efa226c4194101a5ce04023d8c89b0f6120e6419881b9136206a399c733107214d2401c83b10054bee16a92d725f31f44452c8a711494bde1ac84c48ec7223c3b152f588fa1a12979c8130eeb21dc3ba52f18aea1a1a686c1d7052a0662685cd0b1a1a0bd2977c14525be152c17a52ed8c0a156a975c295040103060a280c0a5d316342ad52e78f060b5439987d8a5cb05040a28a2ea5c7346c68c82f49a27344468982f4a57f4afc3b152e18b0a3f12664ccc719920bd2063c14508fe031a96fc145018d04b60a082b702594b763fa8812a5b71e8c96cc8770e911f1e45387c68df31c1c28486f8a5af1c1c37c52d58e12138c16a81070fa64b4e44d877ca5a30b5443288670fad1696384870d0b49311e409889190ee22425d8c535104e229c4184821914e2082403c8a7100d210642085568f4b1e943b2c85b0ec92d7e38a87110e1e311c2e78c42967b1c445af8bb096770bc417381a2966b1c543898b3d166a157c59d47e7905e1f9a395c72b0f514b3e3d483130fc31cac3f4471b8e360bdc3f08312a59b0bec9614747911e1d1a965c44101551ef63f3882f0f4d1c8e3de872325931c8400252c7822202aa962c2fb08364b0e18983e725831f8495fc88f10211fd643b87f48e2f1c5c00252a182964a8295ec5810aad4aee2098be48f3b1cac3ce52af8e2a1c4495743e585f60f92942c005250a055a3abc88d0ead039600b80f701c9058e0a58162a5730bec308860f03ce4aac1f24817905e205a95bc613256921164228556a56b155c1f28845908a4ace42d8814a5630ccc2bb47a18aae1e844478840a55f0dfc2df52ad85f60f9c0f492ab902e20bc3df41638356058a954c17702c14a9e0a582172523155c94881e8a54b03dc04352a3a4d61eea950c21703d14a7e4228556a53b1ee494dc88d0f254a6694b92910aad4a5e0f981e6a52b49b43fa529383ea155c0f39291908a4a3e42d87bc8e3b21dc38e528d8c7a311293dd27506ad2d7e38a871124f62d7a3fbc82f0fed1c7e1aa87f50e3e4a2e38e8004a4eb49d43fa47f3a4ee1fca944c7130e1e10fc32d528785f2155a93dc7150e22167c2d08bbc96c349ec3d04b5f96c2166c5af47278aae211c392c7270e4a0012942c793111a1c5a941c01f032a0db4940c0f7006549fe189927d8fc249ee38d87198e32001293cc84124ef223c3f052758e3e49ce4218556a4e31564937c44107f149b643b8842a4d7223c3d0526985ee0be46ac526782ee33f2932c5811a69498e0a58162a4c305340f2525f85e20bb40c4c1650311) (ReplayFast.packedGroup 6 0x4d2098c141026117ee38a85fa8bf31c542fc45f78e2a17da2fac7150be903260a280c88187051406146e58e221b92343c7130d0d1c0e38787028d0b1c4c34246838e261a0a340c7130d0104be0a0812e8267050409947018e1e1c0237fc70f0dfd1bf638786fc8df71c3c37d46e38e221b8a370c7110dc11b7e38886de8dbb1c4436e4075828e01d23d5c8850f551f6e16a853525fe1f6a3e8c7d105a9346e16a87dd0fb53156092805298a304940794c4d82964aa2622c58b0b06463a5a1c5812369216617b841b16850ed62ab926d10b10ebe0d59126837b0ed429d83ae836f06dc16d81bc97fb151429e82e705be13241378bfc988716242c08d6c9767161c5d947a985ee1ea23dac8a70f6930ee93b87948f53052c3d44c29829a4ab25a1c4932585284e50987130e1e2d0a60fc7130e1e090c622855f183d2876388870f14392ff65fe8c2b18512fde12187150e222fda614c7110e1e30a25fbcbf70d1e310a610c5830b0e360a60dc7110e1e130430286b0983349dc3dd4bf98c2a3132187d27d061d2f8e389870f0cba196c5d6c20b082a30823c9c1490f252d5e21083128e3b006c38e4a138e261c3c5ab928d14252d5e31c863f17c52d363338644966f1c5459b8b4d0aca158460c4b4d8e2a1c4c620856318352d1625e8368966b1c4438784bb0d6121e642d887882af05240ab489390b6224a597cb35168a17345974b4396ae30ea596c71316592cde38a871316852cbe59a87130e222d343478b370ac22fe2596cb2d175a2cbc2af8b2a988f1afc17941e9829a07a261ec2f7061d1e4e0ab855726621e4a5a8c7130e1e090c62a856116a12f9e61e8c2b0e22284c61e868f17cd30e638a8711048631443478c04983b160494f4b4d969a158c60e4c25981a1f8a416c49b0dea20b441d88ae9087161c35f92bd0d3a22444214c2185ee4b3c93147498e2a1c3c3a44c0d90ee21625f8c14d25212cb638a871316592f8643b88590bb92d5e5f0863b18712d263748b48966b2d1438a871316ae1a3c59a8c0d0aca2fc25abc7150e261c446104b458e261c3c1218b4516ae158c6124bbb8d3e311c1f34bad8ac2158c5d64b2d97762cb42b28baa97bb04940554bb585ee49fa5a5c84507cd1e863d081609693350417882df05da0b9c6898bdd25c52d0e5a48b4b0abe2d0a5abc7130e1e2d145ab4bb38dd217725d4c7150e262ed45d9855f175130fe092805690af223c42b48499092155a610cc5716a615946104c3d8e22284c5ec868d17b530ae34b869305e530a65fe8c3f0d1e30f25fec7110e1e2fd45fe868d17f52e565c0868f172928662ea85d104852846421928693f3284450c803f13f12e1e6158c290b3a2e1a677c55724f20c3a3a4cba9183e173c60c471d8226011c002871d0e912e3609d807b048a02fa3b9c0bf06562e343b94cd38012071c01292948c3f187c2ad429b8536043a652c70d0396158c2f54c818a261c0a03ac3df03c201d2638c29f0dc531761ea84e70aa517a638685e898b7051404e813498b31c4412b86270d05043e0a1810e98970a2c3654c498c0a4ba2613c4710a2e0f3c2a94c2387820dda609c5351902048a605c13b04fa035c0814be988c2023405d4bd7827e009c270810695a304ec1438025020d295e0f981fd1f9d1d46124846d0a6a1d4405d40c588ea031250ec6050d650bce38287110e1e1c4c62e82f30a9e152c2a282f105da0b9c0878077041203245688a1d17ae295c03c8cd318e2184c0048c4b0602309a3d4c7a902c12f5638a871325612e6e3039288971b1f743f84b7d80f61374617475390761d4a5aac1cd079601a2567cd5f19c210746ba477d89c62fa455b86cc8e0b2b34387854f0a8a0bcc17882e7021e2b3c5a3877d00ee1c125a0c44101491df638a87110efa2d1a567c7130e220bb41738303266d2b3617882e703312ade450878390761e0a53bc5ff0ab5282e5058acd156e037453b4a0b94162c2c0688c0a9517180c937479199de351c1318d1a8e6b1cd43c84a55a5a217aa50dc2430e261c3c60985611681282e06b80cf163d27ce19983189133163c95747058e0a27cc0158a0a8e0b009c0148a8a84871c54387854505e60b9c121810f159d090e38787150a9e0bcc17882ed05ce0b7c121808900ee4bbc50d8a550e0a2d1c0138c6b015e323a3bec5c7171a3292396c4650276092403d80bf0efa040a382c7150e1e0bfc1818c2318922d5499642438e221c3c38a8c5b0516138c3898c590e0a0bb417382430e5a22645be859517821b344318bd496fb325c5be870f0e2a0b9c17881a31736065467e4b7d8e1e1c54121872d11321c4462d828b09c61c4c62c870517821b345be8bd4a65b1c3c38a854f05e20bcc03b8a1b0a960bb40648c71001229525aac7150e1e152c17982ed00f6032452a42438e1e1c5409d871318b2153c17982f10ed622041218bd5265a29542368249017a01dc50d800716aa1c1417882ed05ce08240c8860d0aba19d2121c70f0e261c5462c876b04862954996c54b05e60bb40644243848604ec236807901754cae09e84e300f22fa2617c13d185d4c0e389870f26054b9e3898711081a180c316476d910a1db23eac7d505a94a5609e80bf00da35fe3b688850e9d1f0e45387c29a134b9c082477190761dc2680c1c30bd5027e04f92de97d30a2c0834bc18c22)) (q (ReplayFast.packedGroup 6 0xe342c48baf99fa05246774a13942635025d5c8991a4d2ea639f87e88e93226469387491a712cde43288ac965b0e3468f4a19833217023a4c54f0a9614f444c83ab14320cf43a44a199132153c29e83ab063e347c1c68a19175234c250ccd310a9e14f444c83ab16be347c1c6831f05ce0b7c50c8c1f0b9e2cb46a3826d17ed2cb6389871518821c442a5853d0b1a1704988855b0c121814686844d179630dc30886391b1128665968a19166d1d2638a870f0e9228645d585cd175d4f9617882ed05ce0b7c68953e38b1e0d92336c1cd07960a2c271813b114221a436586cd0bce17ac33686ef05a94f861288684a7bf074c03953dd827e20cc41887310eda01ac16780bea7b7150429c847b08ea4c4a9ecc4e509914f5e0c2816aa7ab07542fc53d3836e06e40e8816aa7a30b0409953cf84b203229e6c609097e0fda9e5c6670ad14f2618f857aa78f015c9e2c0532787074c03b53c1902e0f9a961c1a525854efe20d831299c30c7c18d4cdf99c2337c17a53bd824e06c402b53bb883e4c923a2c7450ff14ee623a80c8a76f1b249dad33f0fa54ece105816aa763085c0b053af84162fc29d6c21b02c14eae25f936ca7530b8c1748202a74f08640f44c9f8262015a64ecc9f193a0bd29d2c6670ad94e8e10b9260a743199c30b539f87ae17f29cec1db0bf14e6e051847508992ec65d8849ea733044404c53978d8613543ed539588360c429c9c3d106314be697c86f6a7234aec611538f882a0c729c6c31f082a0c6a9c5c41506254e261e68304a70f18241fb83f5085a4dd29c2c6b90d660afc64053838d761ac414986e4a7030a64372537f84a21a0a11ac335063108c611a82d904614df631e856ca6f705e40b05379890a10549b6528984324a229bbc7ed10654dd625284b10aa54dce35c86e505ae1c0a626c21b18994dc694d9350a6df10341fa536d8c120fe29b5c31f06314da63f38312a6cf0614110816a94230d4c3fa8a10a6cb0f5c2fc536387a217e29b0c31f06094d7e2f0856aa6bb060c0b4535b87fa0f8a9acc219266d4d5e3328578a6ab0fec1f2535384921f6a35bc32f06311ad635b85590d694d460ba8152a69f0e1c182534d871a0c4a9a5c76301314d263c782d48fe71fcc1ab5347901620ca9a2c33306354d0e2bd857704b64d062398682a67b12141f347c98f921f4a99bc1f324c14cd6322856502c14cc61928310a65f082c0b7816aa65b199c30c4cd399a6155a960d2c107c54c9605780970eca4b22990c725263b1efc930531b824a014297fc16d02d2049c134c24d045d099e1338268a5fb498403e83e2a5eb07d4930426984d20bd2978c6a10ab54bbe27b829f021d00c602d8030a5d70e3c5da52d583d618c2967c17d02a54b0e105816ca57b05bc0a852bb882a0e2418e52b9892a0c6418d8389082a0d5c96e8c22a55f049461f8053035e01da954c16f02d14a7640b879aa50f07c4943529787fa07d41f192ab24c14a4e18f929187120c62946c05b25161d04018528983e64a1e930927fa53a055a93ec8750c89340639988ae99a7205c1f14c4b86da0d4a611c49507cd2ff61c7831297d3179c5e0c86510651dce235877297770bec5dd4b8d82764c72080c13b02012df6153931a914f0534949489b8792334a3a8c13d0ea11df609d877c911f1c249a041e585f60792446c13b25a922160a692b890ef1a245fe486f88ce2df2396c4dd0e5921b62338b8c90cf04f45f4485b89b2308a429c709189521363858bc090771c34680482f8e264c823f7c24d25f91f7638992f08ceb1c2c33a46738e1619ca337c70b0cdd041609d8104820704ec08141078276041a37ac7070de91bde38386f68de71c1c3794065827e0192033c13f00cd19c638586708d8f1c2436341538292054a186c2f706190c4617b831082ab05240aa415182920542036c13f00d901a609f80688bcb1c342f245eb8e1a17aa05fc13d017d02e609e80b8817704f405d40b7827a02da05ec13d01791b2638486c88d9b1c2436646c58e121b12365c7090d950d4e17c835286ab0be41aa435185f20d421a7c2f9069d0d5e17c83568bcf1c342f347cd8fba1f323c2c7dd0f091f3e41d87ee8f1f20ec3c740058f9e00123e0c7cf0f811da63e787688ebf1f3c3af47458f9e1d1239fc7cf0e7d1de641787788ecf20bc3b3475d905e1d723a1c82f0e851cf6417873c9017219c405480190ce20023dbc8670f6d208e4428822903b221440e47eb910a1faa414c89b10511ff644d87fc8f93226c3e44827914e209a425c85b10dd1dde42d87768eb7216c3ad484790ee214a3a0c8770e8120f6447884c8e73223c39c4837911a21b241ac88d1095155e42385568a6b20f429a4833906e14d2418c8350a691f6641985348faf20c429a42d58fb20b52394c7d705a900163948004905b1c2427f868d09aa20b21f1c2fb07c50f9e17d83e6823f04e408f412182720482035c13f00d549e60a6929683cf05340f34161829605820aec14b02b9057e0a5815e86270bdc18941238272048a5a1c5871685306e2c88c1a994b0f1c6524c5b8a36316a640c70f190149b638992f498e31c4463840c5828a03125aac13f16a9302e26b8c0a9aeb1c3495d4d6d82924c926afc25325d52d7e50c8b5e80ef051c03b4071828e01c2037c14700dd01ce0a380728217050c08541358282) (ReplayFast.packedGroup 6 0x1bda5c3cabb1622033c5f94b2d897e03b2572c877165a349a56fca5b15ca035c56f4885910a351a5a3c10514272d54398878093a705bc2b649c3907a21d42b6932f0c8922165948bd5110926665e78b46910f219444347a182961e82442c1b31a6a26645098884937b05e40af4999965222145cd8d311392349c2c582f90e261c4435f8d410cce274c420929f107a212c2b693a103661c4c38882f105ce066c67e814f173922162a286890a7a130c69381b30a9e0e1c44289991a6a06cc2a78545070e349c2c587150e222e1c1b68aa31886270c2cd89bc98870be495a4aa387f62a8c65483fd191d2e1e0d982f105ce067c5c349998b160be40d982f105da0b9c16f8d77193a00641b68355133249d2442c8851a4d2ebe0d98a1a96532ca469887150e2615dc18f8d2718860be468f8d39071a2eba649cad31666023451e4c7f842a498263dcc09019e2b2a616c74700892e2e5c58c2c970f1c543888b8698d72ddc2cf8bd298a71afc69a47f78fee1e6a618d29b02a92e2e3898711186216745c54c43836616146218d82988f0f041934c41803e0d5a60fd275069d305e649817d18d530564418830876b0ed45d94be7a7de19025efd29f17a34a3c9304937926e307a5dbc2f30e2a1c449f98bb6979f090c2cd82f2979b17844a94bbb8dd22eea5e4c41f16952e1635f8d3c96a312f41b34b4f96022bd40478a3296171a345854b2f9a8e49a46238d3c965321dc69389c90366153c2a2838716522cb61b68c96965315745a781b305e20b9c594819b17092ca638a8711182a167460b430b8c720c2a4e4c9c91652153c29e83ab1a722cb46ac832518fd2cb659681b30e2a1c4c62085e11a69272669c8d2710ee2ca418f87130e2a17844e4929105f22cbc9398841181a20f49858569034a05bc0b4926727c92cbe2c285811add2ca62af85650aba06cc38a82f105da0b9c0c8819b14362ca250ec6370de9286e69a8cfd032a325a50cc1b30a9e15141c3428985121f6a43fc87f114a1bd2509d2e71a79275e09d82870056342244cc11f0e6a14d2320c6e90c8122162498d2c90ef34d40d9c8990366349a0f2c44119b506cea01836b10ee07940d9838919fa325c0a48bc890ef162469c470582ee057a0d9d36b0365079668f81e5036634c41928c7a83cb06cc18f8bde83671c5438882f105ce286444c81b31a4d078e0fe8154836706cc5ea81e31a3e0e3469c41e38e261c3c2ac8715036615e438282f117aa0b7c0da81650cba4fd444c854f0a7a0eac0dc8a130e261c3c32e854f0a9614f422a92af10ed06ce69888991a4e275c5978b5118a628742ae87051aa606cc0f18d4724be286a0f1cc53143a079438a87130e221c3c32e86070b82351c50d8d5f1a7a34b43898711092622146038611181106ce6a989d7165e2d446298a1d03ca1c5438987110e1e34f40d9865d0c0e17046a38c2b17ce34b40f188851abe286a442c7130e221c3c5e68bcf110a2f420d9cb5113ae2cbc6298a1d0f22354c38282f105be35f40b287ef18a206ca6becb5113ae2cbc6298a1d1aa6286c6a34d5393ae2cbc5a88c53143a22642a2853d09863436303855a98a7053438987110e1e0b9c16f825f04da09ac30286b10cb6197424284bf082a082c9568d2c96a30bc417682e705be4b8a597c9d70aba226438287130e1e153c2a2853d05e20b9c16f85590b1a19740da816504da351c50d84c317360eac5978b4f8a9e152c19e4b2f965e34e20f2c8990e0a1c4c388870f05e20b9c16f85ff2606196c31683fb14ee16340da816504da2d3c50d8d5303ca4b9c6be4b4f8a8a14f41f484c2959b34340f349d793ae163438a871115992cfe395885093af275c6a3471f85f21c7a50dcb3f143630ac5a84b3f8e2a1c4c3888b4f18561a346078c110ac22cfa5a7c7111872314c2b08b4f0d1e2ce2629c7130e22314c3478c0693af1a246a089d71a7a4fb469c49d79132349c2c589d70dd234e24ebc6671132349c17c87050e261c3c4eb929f108221e441e86430ada082c0b782f105be05ac0da54038e2a1c4417882e70332171aa00c36b060949a69348d38a5834b041894c1b85ce0b7c60d53ff88360f9a60dca1d183609aa9fec6670c812cd63048b34a7f71f9c61e53f9845e05aa382c8990e094fde449869ea7cf06ac0af4d7180361c923a4c7111872173c3a48ba297734cfc3ec4b498aee34c23a4c5cf17711c163a493e71692082c69c86e91ae21c1469e4b4982da34e43a493e70c6e2d229f3d3e70ab64fd62c68d469ae31d2431b8d708e934f9c2ad858d0e92351a6b9c14d0aad1d266a0874927ce156c2bf87130e1e0bc417682e705be2e6c32d841525c6349c696814d1ae54fc624983e69ae70be42498b4a9ae31d249f3855b0b1a15fc5ea87130e1e34c49fa8d711ae6199c37489d927e14fd69f3855b0b1a15fc6a382f927e235029f9c5cd17794fc6389870f0cce1ba432189d727df21e494f53bb85f64eea5e4c2f917914fb69348704a7d7052c93953e985e20bb40c853e78e221c542ac8acd959a17025dcc68f17714aae17f831a80630054018528d802a4a32934cd470dd235026c4c5c90aad343695583e4910b1a3c4424cef82a630de3ca926b02c1307e4208bf7907a15b23a4c7491a712f2e5b0816097574a6c0a947498e921c543898577063e22649348bab1a3e))) (q (q (ReplayFast.packedGroup 6 0x1c0a5d1c25901452e7e05780129733124c5a94b9788fe4f3a5c5c57503212e2625d936c970b11c41394b5f87260d5a5a9c35725ba0f9a5a5d3e10c9a156a5a4c10f01dd2cfe1be833104092cf615e80a11677146c09a4b35857a147c0de83b1026a0f3c050831a96630f943af8818965f053468c4b29883a4b32593c26d01d52c960ba815f26e21e7a591c79526a12b9627986e0959f0f440ea85fa95471f9c4274a7987b617d251dc51b025d286e04c83130ed21fa250cc46f140b145c10249cda4ee1ce493583110026058420a80ad0416029a43bc58b09320d5a422c2f924f5210e0a5821517951f769bf864d25d11f1623986848e9311bc1f484508a6314a429785310d1e0a9c9db47158886181c1fa471384b61f72388c7b1032d026e04d92de8e1f146415f86590dfd1bbe1bf93e28b470a742de86e28aa7120412e80c883c3078403b454b82f215b459f81608a7b120423a8660875b11c423f80a6861b4c4437242f588960c72179ca3b166201ec53c42f1867615f2176c4bb06cd0b9e27384ed07ed0b7e0c2822302d505760ae938684eb05749ba426782ba099a139c15d18b9090e0ae8c26843f0574986420782ba0eb2102c15d0aa508060ae82f483cb09cc16b82748367081c170820482bb07940ae8591166a06cc388870f05e20bb417382df1a5a0bec1008d4125c6090c24286b504be0da410f8d1f074a34e40dc926517e24a9c105816d1a25087e0f2815d0b22090c24282e705be1c4438786b506d20e2412f821f0c0234f417682f125c62cd469682011a82152c29e83070836113417987e506250bce3898711251e4acc0f383e30c262fe2121c1b302ba087c3008d3d03ca164459a8d2d05be0b9c17682f1173e0bec69c92650aae205c1f283fd1991087e0f2815d0b221c4438782e705be1ac435984c104d508060f2815d0b22306a0aecd39173e286417d8d470366308442485570f3a205c43b820102ba0bcc12187130e2217842ce821f07f618d40f587150e2634c467e92bd0af1087e0ae824305e6167417382df04da28646a381b30e1e0bc40cd83e51706121442142019a7a351c0ae82f30366314a0aec1b31a6a2e7c50c82fb1a8e06cc61088451432057493485ff1a8e080418686bf1a9e1a3434782fb03663084389870f07ce10549d7866084032e7c69c8a1905f6351c377821f040230ac2d18d888ddf057493485ff170a351a2d1c41527810c3618681e502ba34e450c82fb1a8e06cc61085590e2a1c444e69273108e30342d185db06d60e241b2430d8402105410f8d47185634e450c82fb0366308438a87110b9e27345a5420182ba49a410f85ff1a7a351c6158d3914320bec0d98c210e2a1c4c388870f05e20bb417382df0cc2082c1008d310bc2273462b88490aae1f0440b92e324c2184c1f242018e261c5417882ed0af2061c38987150af249a4387866102ba17fc10f8d3d1a8e30ac69c82e705be09b450c82fb036630840f2871105e20bb40b2819b173e0804186874906b22cf450285cf256e315a10fcd471a721bbc37682e705be0574934826d14320f840f287150e261c441788c0f0b9e17342f08ba517f606d40dc8159006a0e940278b09043e195c0b28229180615e4567421f8e221c4c60886370e1e152c29e866117b6113c11e8089043e048c3c787c4943328640ae8d2d0c0e49a250cc15d1a8e06cc1798a190bfe181c6bc86bf1aed286669681b31a6a05743018b2e940b1c543888c6b178d272663d8b1c938b034455a4999802a1c920aec1b302ba34d24a3cba5174e1a345d148438e1e30ac3478b968f23186c1f2881710e1151694e83e482bb34e46a3815d0a8a1afc34682431332178438a87130e2234f4698862d05fa15da2a2cd4702ba30ac38a871105ce0b7c17985450b9e09b4607454585e649a438a87130e220bc416f8545036a0c345de83890bc21e445a4454585e6151493447918e1e1c4c32d82f105da0b9c16f81b51a260c345f183151a3d15166a3815d1856160c38a87130e221c3c17382df0cba082c1368ba5181e262c0b285e10af22fc46a5430d96be2eda0aecd470e261c3c17882ed05ce0b7c13685450d7e0bcc93492e30cb619740a688430f22251c20a814d1a8e160c0f288490aae1cac3f3881702ba30e425e83e71a590576105841505e61c5438982f105da0b9c16f85e10b9e173469885790aee05bc18f815d061a344c68f8165062a2eda4a3c1e50e220bec4e284bd1a59210e35f87111316210a442c35d0ab5151617387130e220bb49998d3c83cb22145948a19128e18242a281e519b5251e0d982f105ce067c4e48d27192e00645d788770e2a2e244a389991a4e161450885cd1a71272643b8b291a4e06cc38a871105e20bb417382df06da32745ea8b3b1a122a8c6508c17139228142d0859f16a528165918301164d151643b81b30e2a1c4c38882f105ce28142a28a1b18ae167c0cf8b9c94371c4c50287150a8a21dc2cd82f105ce06cc2d0819f1731153e28682b126291516502887703661c54389854f0a8a0bc4173838703462e2a502c089165206cc2a7854b0a8a0bc41768bd51676342496f838700ee2b9450d8715148628145c48be5164934265ea93e899b72ca4654c31b191f0c041fa4c43908220f49af4a2b94da022c5154a2594c202345124bcf8416105494b4b9b914a) (ReplayFast.packedGroup 6 0x14fc16e86a314ee1c0a360c141028629bc152814713e2251c2a8827f0de62b24360855d283a11b4124870902860bac09b82e51a36222c33a860d0c22080c54d46c18d7a092423686c10d6a1c240a1814713e214fc09b855105de0b742fe8ac7039a346c16a888b0ea61dc469c86730c6e1c0a69cc8a302860bbc2a885fd158e0c2c0a0855f157234e436386cb0c1e137c55f82fd170d34e60a182ef0aa217f4563855f1572228c0a389f1079611b41248709120e0504537830b165e04dc2cd8597170e34e436485350c1e184408d811710922d5405d875f254934e60a184db1a711b063848143028e27c40a08a6f061614fc09b855105de0b746c294050dfe282c28686c10aba17f456381cd0bc24be2360c141028629bc2868709028e27c409b9421158e07341e58d1b0fb6222c3608674a843154417785f8a80b1c240a1814713e204dc2a88637280a1574339888b1a3650760e381cd150e4e7456354058c6e0c2c6c287090286051c4f88141026e154417785fd1b022b1c0e6855f0b36346c55c8b871116501469cc2fd157d1bce13f87090d7a05040a18a6f054a051c4f889470616153417581370aa20bbc69c86b514163614a0e85fd0d0a1a1c6c08ac70c6e18342f081cd0de622a4458933f1a361b2412084db1536507e3148abea83b0c2c0a1814713e232240048007157215d453e4d398a7e0b743818141028629bc4a381450ca2193c55080a91a71109e4188823084d506e29f82dd0e0135860a3814113ee07345824c158282050c58380d1156527160a081431389289e0a08143028a289c0688a3286171a2429f82dd0e020c2a600cb5501ee02ea5cacac9019e2c6a51bc0cf09c62c724a3c1410286051451b80cf14591a2e385824908da3054339430b8a8e0b9434486e3028e05040a1855114165054a098a15128e0c2c0e381cd172a4e74602430b82862abc2a382e50d121b8c60484e305160504581850d056205145298147142a1c1c09b855105de506c16a8d1b1162222c96b8637283a30142fe855d0616301c2b78bef079211ac3ed430b82862abc2a382e50d121b8c60484e30d160504581850d028a294c0a38a15130e1c1c59781370c7211b460087330cea0f241df86bf17de0c2c5fa83151ac1507609b8d1b10d605145298147142a153417583cb1a5a1f6c2ae846d0d0a301aa0dc14116061434158814514a6051c50a87070a9a0bac09b8245047609241208b3917b2301c5e29419180a0f2ca0d868527ea18dc3298bff25ae300422d8d00a83715742ba85e917de21a42358732a833154417794178ae217f24a3c54705ca1a2437181410286282ca0a9413155e30241458b030a1a0ac40a38a150e0e154417785f9180a173c0e683cb128e05145298147142a0504581813705de0b740da81b9006a4d245ec81651672001c122806b0e621ca29a4c08b04764d2409154158282050c34b868f1391504e0a081430d1a27164e28b08a823106c9ad540f99fa0812390c72107c95036287844ea8171dd4071540984aa501e23d80c8a80b119430786708143028428d8130a80711742818534a7eb095c3148686a7e7076403b53ef803600129f6c40f082208129f4c37f06cd052e0a58004a4f7162400e927aa7cb0c6c1e7831ca7c7030c23a847b07e14f3e14e81cf03314f06302858d0d754ede1b383cd06d14ebe2c686010d9e1ae29c3cc5b08ea027416c92dea707139c1c35375907a1e529b8c3d10bf549ee17c839324f54dae3fc8356a667148437f5315968a12f42ac83f8a61b1564981c62d04ae18ca973c591270528661e6860905ce18249b68a1907ed4b8e21f831ca5bb160441f52bd8eb61e6295bc29d0dae068a95ac6ef0a220d9a956d273181a4c2a948c2fb256932466488c1e9a9f0ccc2bd471b8e362042648d29119220e246a78485255a05040a28cb301494abe0ca8152a55b4b3420e8cd8996710549664c91a4ea35f468e4c8b9916005400d8c909917322c00b8cb29777161c5dd5291828e05040299275992a005465b5269883a085494b5267863e49960b7857ca4bf104c1824d83828e05040294d7f8f7a30f26bec147028235e61d280529a9f353c69484bd1aef33b46b7c01719293566691801d196d353e0a0814305ca0b746a78d291aa72cb45934b41828205145a04d4f9a46007c6764d4b8cee18ba60fcc950032348a3fbc7f7069d000600080030b16307a6a3c76d0fa9350614586c89a7b220c3a74d3981163362391c72303d1319e0038c66984f094c6134d358ab20a5414c85c49a63125c1f341a181d613ac087419d833a0b8c0d04d2d839a0f2c2f44457849211b405e8d7f00d5114e22b853908a5349e238844c831309340e881889a3f0924338412d825a0adc099843d0a2a0fe2684c49707c933f623b846f0635336e29b854307613286198831a992f0e941b24c6b977a4e4c2fd4c5d83aa2b3c5de831898af1c0c629c59125d930e62398680985710741f14c27849605aa610c5110765306e1eb93d4982f08940b64c1187a217d2607c2c50a4204ca601c4e90dc52fee1e9807697f31ad435d86010dc92f9628e82bf0dfd2f8e18c831d170b143c5c24bdb8d7e186a5eacbb90d912f2e27a810e978f13c40874bbd87b617ea3efc7df106a4d7a0b3c16f02cd2ede1e683b0975f05240a690e6974f14743804ba58a3a)) (q (ReplayFast.packedGroup 6 0x4be456f430d8282050c53182e50a8e350458486e50c4a068ea138afe823b034c5138147028204dc0a182e50a8e034428089ed0346282c383942115620f2c08e86e30dca2fe43068591061a3054312862715562a54268846700fa1f64667881b092a100a186c14301a60344a108ab10a0205040d18a0b0e0e151c172811d0dca1834513824908da34bc3328147028627b455883cb026e15742bb867511121ccc164c4d309a22a9c17e8aaa823b051c0a180d301a227b4a108ab1079607340a081a314161c1c08e8501144e0c2c09b89c50d6a13546c28d870bc236041648c15049211b43ed87330d86222433a42c9828e050c4f68c890012001c552857514f5068e0a180d301a2154417781a30bf22ac20d1c11d01a6034429f814305ba1c0c38086370592305418684d5156a1a8c0d1430d81a6289c2368249028e050c06889ed07960734386811d0a0204dc172854705de1f6c39988890ce21834372819b15110b2629f82dd0e06051c0a180d113da0f2c0e6870d0a02289c1758141026e0b942a382ef028a19446308a9d01522ab4045823b19c6118467285e119be19dc3728ce7272e27120d1c14305ca151c26a84d1156a2aac30f86e4823b051c0a180d301a227b4513814105920ac408c8115055a0aa45058a8d153a50843288ab1182a0f2c22b8007285629ea069c0d30aa20bbc08e85f9180904760a280d314a61b04603846d04920c340a18aaf028e28540a08b03026e0b942a382ef163631ec37186e5023a03ec14381a2823b0504581814305621bcc50540fb823a0f2c0e687db05aa03ec07f87530ee22d5408980ba823b073408e4b1b839a11b4124828b1636047608e811b022e0b543a9877118012c6e14584e30796073423682490fb614d408c81150eaa2d5407b87508d830c34069814514a6050c5578147142a0504581830b0a9a0bac09b82e50a8e362c36082450476090459c8bd9178a50643288c0514160f2c2868b1b0dca1a0c3898c7b0c6e2fbc271846b0a9d2c6e0a28a5302862abc0a08b03026e1834314862717fe31ec26e846717a90c36069814116060c2c0a182e50a8e1c1c3848c65141631ec351830c8d83034ca178d8b0d8205145298143155e051c50a814116060c2c2a682eb026e0b942a382ef05aa1f4c3b8941d267e2fbca168b39000e21b45ff8b1b0dca1a1c63d856f09c6214c602859d0347068c5c0542d81a650bc6c586c1028e28541859419285a0f2c602542f82822c0c0a182b10552282c3288bd89b17050c0698aaf02822c0c172854705060a2c5e28d8b18f550b60a28a5302862abc0a38a1502822c0c2a6813705aa1f4c3b8933f283a2fbc3898b1b17fe1374233807b0fb6045c05d541d8ee21d4c2359404963718343128c7b09c61b22360c147142a07240e68b3928323012069c30b028e050409b8143128e1b04067827d13fa034c292852f0a52119c230846b08da2c5458b8b0d16362b246308a0b2846509468d81c9039a2b64a0e8b18a84b15340a0824504822b6457986290e25508e2a682eb028222c445186f50c6e1a0c30686252849318629f82dd0c9e1c0a564c14102860a841538af710c7194450540d382821b04067814713fa09f44a382eb026e050c17280d315b2001c0e482451592282ca108b190e1a0f2c5c582a115ee194458d856118c24a5403680790e9e2bcc44188630ce931860a0814305ca0bbc0129422971709140e4800705aa351c3a98c609593251c12281470282033c4fe81c9000e09f409b855105de1c1c1538d4705aa03dc3a9806d07962b22069c1410d82033c0a389fd128e0c2c09b814305ca151c5c580d3058e08ec124824115ee2c6c579941916320f2c3288a0b0de218dc3298b170a0a1bd44578733146e362e31386e48de305040a180cf0ca2282c0a389fd079609f42a682eb026e3164342937f146e2c7435a855d0c1a362c364889f1142219439986f11a59194629f82dd0ca21c0a069c6c1019e050406982a305422ba457b942b82ca0bbc16e81b4a8531bcc37240d38d82033c0a3814113fa154417780d3039a2b22a12c6c91639034e36080cf0282034c5798947028e27f409b8b8b04fa1f543b682d50ea65014586941d1632346c40f88a305ca151ca1286e50c1a18ac58a84dd284d034e09b86c1019e2e2c13e87d50eda251c03c80d3017d509e03d8404a84b1b04067830b0282050c17282ef146e2c74429859d2847066c56f541d8aa20bbc2b985fca80b00241e48d79817e318607b806c97170504386870b1632506458d40d382821b04067855105de034c3868ac98bf22c62069c6c10282033c48e8b2f128e051c4fe80d3000a20640048b0d00f209f409b81431a361f5416a881f0eda1e0c05d8bd7170e2b24565c2fd16292b265eb8b2f028e05042a8854709ba2b44083928d070e32bc6bc8401199a10741f346c1928e0bac0a38141026e050c172854705de29bc4f882a50d822b2c3728ac90c4e189454d8abf04f2090403e846718c2351c53e9419158e07343ea876d017e00245c58ab89a8f001c0e48d47017d4be617282ef033534e618a833c9593050c17785510d822b2c4a38ac9049211b469c85fd158e34be69b8d2f0bc234ca69cc14315921c2c2a382e50dca18340a08a6f054a051c4f881370aa20bbc2ae86750bf2222c56381cd1a3609ec0cd8a868de7) (q (ReplayFast.packedGroup 6 0x19445f78a0b08d6143441940fd819a051c50a814514a6034c2dc85bd180a2fcc01384e101fa1e04083828300f22f12141c2eb05ca080a07ec147142a0f2c0e680d30b2a14fc2a88731100221945aa83750bce00d41c980f9867e0ec45fa40cd823a050458180cd028e28540a28a5301a60b2c166828701fa0a0c07c828b17022f1460485b9180a261c0038621167218346af4987828e28541e5814514a6034c2ca854d00da4a543a9846708da21a45ff8af50bd615749fa46219702034c2d98bc5028e28540a28a53130e2cbc00387250f3605442ad86211a0d2ee636683c5177129560e683cb14a9321e0a1814713e22abc08e80d3038e073454385b9158d31ee2db941297830f2c5e08d7497d30f1401387d90ffa0dd240fc1410286047406993af180e1b14068941b141613fc383814713ee135c513860d026e18943138aff15da119c03d8241103d1b1608e8c07144e034c9d7860d0b2a051c0a08137028627b4531941b0a02282c38386c50c4a189c5558a9509a2119c120807d103f335c24b8403103e206c646933b0fb2018405f46c58282050c53182b10a02051c4f68a270a9a0bac4e2941309aa1b1444b889f114a219437a86370d0a15746ba8ab10ae22fa453d4c0781a64ebc306811d0b2a153417581470282050c0a280d701ba279c50f941b14161a5c27f82a7180e29d413f86c7112e227c45288650dea18dc342855d1aea29c42b88be914b1301e0a081450286287c312862714d6297c58cc07d19ad2b1e0a08143158e033c58c4a178282050c08e853f05ba1bfc505854d05d61a144a381470ae215bc6038bd9000e003450b4c078282050c53e80cf15b12fe65ea8bf89803001c122806d01fa346a5fcc54d05d61a140a38a15028a294c2b88b3917d3001c5eccc89190e1ba46414bd58aa20bbc33b85fa95eb047457a8c06939304740a0814313912f0e15386f4972b153417582e50a8e01ec03c820308262f0a58fd2a302c12c2e95287570e2d2c260678a9a95eb05040a18b94953b04740a0814317b22bd40688a9c9387199c4e14b0181a6163435c86bb156b16349784aad8d721ad43028ba4911b181c21f83f88f5707341e58be88de711b49a946c18dd2191a336c2451a8d195633b85768bb319dc2bc453190ae1762000c0010e3d0c36124846d263d0c2e18586930d1e2c7a185cb0b160504760a0814301de33b2069c141028603bc676830d0286034c08e80dd028e050406b89e7284229c41e581cd0e1a051450f830b05ca151c29886e514ea135413f865514161ad41538d850b36299c336846708d629ac338c2fd14c919b60a081450286287c2a681370fae1f6c452823b04921bd45308a730c6e4dfa32ac14301a6047406e814101ae151c17286e514ea09fc26a830d028e279ca108a7107961c34185853f026e154416e87030e0218ac30286b90fb2164499f86cb0b360e1c533462b828605040a28a1f08c211b45368c6114e514c6186814301a6047406e81470282035c4f3942114e20f2c0e6870d028a287c18581370c1a18ac53a84d504fe1b24450873308ce11842368a6b14da29cc3148c6114be282c12085308c571834186814301a6047406e81470282035c4f3942114e20f2c3868145143e04dc32a86270c5629cc535824908da134441888830cea157469746558a8e0b94371830d0286034c08e80dd028e050406b89e7284229c40e6870d028a287c18581370aa20bbc16e8a5f04f2090432a8a0b17f20a9c2c882d51a361d4c45886f70b9e29740dc803516aa0e1c0cf8a6700522b7a32ac54705ca1b8c30085978d46156a186c0d3023a03740a1814101ae14fc16e84fb09fe123c24684fd14da282c1868a68850b082452f411d828e05042a882ef023a27dc14283cb0bf22c12142c55105de17e40698a27050a305423681370282050c08e8a6309ae1b042cb8a0b09fe1ccc43480d5028e27dc48b8b2f160a1c9432a8d891a5919560a08147023a27dc0698a270286298c1428c1508da1b0426b81370b2e282c27f8b050e66035448b830b165e0b942a386550dc62fe42bf87268cab05040a18a0b138a1ad433685e11b0d165e0698a27050a305423682490d8205040a1811d14c6035426b891706162cbc29f813705ca15442a382ef05ba19543998889114217e43818b050c6e19c430686e5138a214c2cb87268d874cec3aa8d788cab034c0a0811d09f6123c24684fd16022bf429f82dd061b1c0c3808655061a16442ad430d8a7e15441d5843f1ad10a163608141023a034c0a186c3050a0c3427d84ff1602318450546c182820474185814305ca151c383870918ca282ca148b08850b050408e814314c6034c513854d05d6119c230846b15fe2c0457c8c6114161b046b086f30f561a1434393f50ca618945768af5138a0a1403c8241055622323d5c6c11ac2050458286c3028e27dc17782dd0aba15d456a8007048a01b43a787530f5621a40bf85e902b2173c0da8ae68de705040a389f70286298c01382fd15f51b062a882ef0d811b0e0a0814713ee154417783cb07922c1457c86c18ade17f2186c0d30282050c08e8a6309ae051c4fb8a27026e154417787330fb214d4450881b0eaa4cec1868b050bfa50642b78ad515f207241229404861b034c0a08143023a298c26b8a2706160b942a3830d0c1a1b944e288530b3a) (ReplayFast.packedGroup 6 0x2afc0a0811d09be2e1c2918aaf04fe1c2407c8a6f054a0514516814713e204dc01d93491542194457a82490e521cc4035826180120bf455c40fd939203f4066c6890a7e0b740a08143023a272403280cd155d065e324855a81fb050c0328aaf04fe1c2407c814114de0a940a28a2d023a034c2ca854d05d604dc36588971142228c4528d1b047609241208aa115ea2a6c3288a0b0a1a1bd4399863708ce507c34140f982860194557814114de0a940a28a2d028e27c408e80d30b2a153409b85330a560f141e58b87158e16ec2d685b713922a2407c86cb1146346c122823b049229f45508af50ae22d2a07cc11d0a7e05040a182dd0d12033634780698e02282a032c11d01a616545978147028203344a380cf13fa247407e828301f20b1c13082a315922bd42368069139228dc429889d113e228c3b68731032e02fc36180bd01ee0efc38e8064832f047406680cf0282051c4fe894701fa0a0c07c82c701a616541308069146e272442988a1283a2c3444f886505462ba41508af7000e2b640c4855d0ae635d45634069823a03344a380cf01fa0a0c07c8ac915ea11b40a0814305462ba41508af7028e27f413e80d30b2a14fc09b855105a22b1c1e5819715be16f4588802709c216bc434875310061ccc0348375072200d419f83b1162516be0a3814113fa0f2c17782dd0bd6158456c839782ca06d20cbc3cb004a065c3d987b10ea6218403685eb000e15740c48ad885a305040a389fd0b6e2c440138c948507051c0a0811d019a033c4fe80d30e1a1c245638b1d0b6e2c440138c5e81fb051c0a0811d019a033c4fe80d30a7e050c16e81c7039a2b7c56385af0b7203f4380870301ff181435c40fd828e050408e80cd019e27f40e68ac701a6050c0e38adf0b72272435a830b1a8503e60a0811d019a033c13e8947026e050c172854701f21494294846108ce11b42358b17162a2bd45868c61284a282c68d94230d12505431286e081f3050408e80cd019e251c0698595028603e411d824904822bdc57a8af30ca2282c07d89c9146e1ad4a0a88531142225c45280fd0a0a2c5c3298a170de22b1a07ec1470282047406680cf13fa04dc39983cb0dea2b1c31b8a1681f7034c2a682e50a8e316431393c10dc103e60a38141023a033406789fd04fa251c09b81430e521f4c16a8865283a2c3407c8b8b01f603f43ed84e109ba2b2c5c340fd823a0334067814115b22c3406985950aa20bbc07e85e7158e15cc2fd40fd806a050408e80cd019e034c29f81430aa20b741cb8b1307620ecc2c78315162e141450587010e06181455a86b881f704dc066827d0fa603e468d88a30e521cc40a38141023a033c4fe80d30b2a14fc0a182dd01fe01a42918025004e2b7c5c385bd13921b2c3448701061503e60a38141023a033406789fd04fa034c2ca8143078a0f2c5c38ac70b762b7c0128710819b04740698147028204dc0a1855105de05145818a53142a033407c80fd05062bd4385846d0c424ebca0d8a0b056203ec1688c0481ff1ca43ed873101fe01a2310c14514a60a0c57a846d0e1603f40668147142a0504581811d01a604dc0a182e50a8e18846028b1b01f6302415886e10fbb2ad4505462182822c0c08e80d30a7e050c16e86210562282c3bec70118921c0a310c14514a60a0c57a846d01fa03e40668147142a034c09b855105de0b46168855d0bf514be27186cc85a31c2c2ca888f0cea302444585b91a36071c5c0428381fa03e40668147142a0514529811d01a616542a682eb026e50bc1418c630d0e157452a8c05105e2ce40038c8485070474a1780fd01f203340a38a15028a294c0a08b0301a6165409b8143275e506c5058707050630140e680fb1a3614a423388a317fe1b343128c08850705040a1811d01a64ebca0d8bf9141503f607c80cd028e28540a28a5302822c0c08e80d30b2a04dc0a182d1047609241208a9d15ea2f143288a0b0a1a03f4313862913922ffc271846700f61b343be88a1004a009c3998b81170e0f2c2dd8c0481fb0514529824915ea08ec54e824516720b3c069854d05d60b942a3882f0fba30143708283139103e60a28a5301a6153417285470c1a03f460486e101f208ec1248a9d0fba2bd207cc0d305ca151c30680fd18121b842c6814514a6153407c807b17fe104c165c6090ab503e60a38a1501f22e040e380cd028a294c08e8137059614bc294846d15a22bd43c1942f05a90b2e0a38a1501f22e040a28a53023a05040a1889b17de0b2c27084dd170e0bf45ff42cb828e28540a28a5301f22e0444d8bef004a071c30680cd02822c0c08e854d026e2b44617877f0f06001c3b68b3901761c4c08a8af50e160b5207ec60d028e285407c8b81038e0a0c6028025028a294c2a682eb01fa2bd44178c67167103f630682eb05ca0b2a07cc60d028e28542a682eb05ca03f44e480f90392073459c8c05105e2bd4165c611059503e607e89c909c6051c50a81411606034c2ca853f0aa20a0c60285bb17e60f1401386210e6220040348375006a00ec07c4621828e285406980fd13920a0c60285bb17e6009c0a28a5305d60b943c0932b059708245e2428389c61c240668147142a051452981411606047406985950a9a0bac09b814316360f2c57a8687285e15746ba886910d621943a98d1b180208ec59c8a9d0e26))))) (q (q (q (ReplayFast.packedGroup 6 0x3e406940fd97822c1207cc53f05ba1df2066c55105de17ea05bc853138a2ad437040a980ca047406985950a9a0bac0a38141026e050c0a280b701a2135c06b89f714662c1c05480f90e261a1c4178af90aba03345828d6108d61c346ba8869283a1ccc11d84ff10c62a7207cc0a900ca047405b80d10282035c583855105de03e46b085710bf503e630680b7023a019406b80d102822c1c40f89c50516135c06985950d9a227c4328897114a050c9d7941b1416504c27f80a9028e27dc2a682eb01f20b1c37a86370d0a15742b880cd0bd62c1207cc60d016e047403280d701a20504583881f138a0a2c26b80d30b2a1b344518143275e506c5058707015204dc68d80f905562a7207cc707028204dc17782dd1a360abc1cb8ae68153019408e80b701a2050406b8b07028a28cc0a389f709ae034c2ca814315aa001c054860d275e506c40f8a0b138a504c14586cd113a1db44368aff0c522bb403c8cd68153047403280b701ae05140a080d11466051c4fb800703922c1c06985950a9a0bac0a186830d0e033407c806d004a009c56f8afb0b7a16d42ad89c50c921934325860506162d3c0548ce881f305040a389f705d6153434380cd0aba0514519800703921d3c3a987eb10d217ac582856f029e2be2066c3cb07922c142b78af8816f019408e80d30b2a15341758147028603f436280f90d0e033408d8a2713da02dc0bf83cb07922ac42b78aa482ff051c0a189ed14f6001c0e4817f00d502de0a3814313da29ec00381c9048a050453182eb0a9a1a1c2ae8595026e0b9401a811300760464554824115621c346ba8a5510d221ac3b887af016e06040fc826184122a52120c53f0aa215bc1d98c730377112c18d417f828e050c4f68a7b000e0724175854d0d0e15743a787530fd621a42f58ab10ade2a940a7c46b0659046e175854d00ca1b14343855d01f218dc08e81470282050c172814501ba279c50f811b14b209140e48007029e29c42b78a651906321423583c904821eb40c0817f037601ac3a7876d017e07f414241bb82b205040a182ef05ba00d40d581bb14b909060a181470282279c1e48145143e11ac29f85510ea61f3c035832b006a0c1c1ca83b314d1053e0a081450286047403280dd143e051c4f380070392091447980df01a6165459781370e1a0f2c6ba885f10d221ac45287530f5e01b40c092c925161d6c3a0814f0c56282c0cbc6971785053e3b882450e6602fc26984d1254a053c01940cd823a019407e82eb0a9a1b14343855d01a6165406687130482051c0a18a2713da2ac40cb8aa484830bac2a680650d8a1a1c2ae811d01a616540a381410286051406e89e7143e29c45328197879635d423580090e5d046e032811d0282050c27f84fb1416318453640fd8282050c60a80dd14e503e6032854d05d61b1434140cd80ca15341758143019a2acc362882e819b019408e854d05d605040a180dd14e6301c4174065823a153417581470286019455789f101f207240e68a7d158e033457a882f0ae22f5434240cd80ca03e408e8143155e051c4f881cd158e03f40e48a7d03822a4c167814114de051451682dd08da033405e808901161fbc55040cd80ca03e464389c90286051c4f881c7150e034c08e8aaf039a2b1c2dd8abb09be0b342ca876b267e033436541178226046c61a80bc81fb050c0a389f1039229f40a28a2d05d60bbc0048ab90ae6064207cc1410286019407c803514de051c4f88039152603ee17782dd037103e60a18065155e04740a08a6f01b2241c59780f90d12506c50586950e4d03e60a18065155e04740a08a6f01b20514516814713e2241c59780f9000e1c943cd80fb04f6054c67d40fb828a050c0328a2d01fa051c4f880f9000e29f40048ab901f62bd4124870b155e04740a08a6f165e03644838725054a034c09b82d50fa21f543c788a51106065c2c692f101a6050c0328aaf028229bc1528145145a0474175813705ba282c9e0850d02464d240448116832f05140a18065145a29f455c80fb15ea0924236884f155e050453782a5120e047459782e50a8e1b84306941b0cea282c28686f71b1215aa07dc1450286019451680d30a9a1c4c9d786270c4a2a6c58c8abe81f303f407c814300ca2abc0a08a6f054a051c4f880d30a9a0bac09b806b0ea603ec0cb8af50d06090462c93af1536319413c82d4832f050c0a3806513e203e40a08a6f028a28b417582dd08ae02240458117845e2a8207dc143028e01944f880f900d61d2c4528753155e050453782a5028a28b408e863701f62bd422b808b011a045c5508ac10dea196450540fb81fa050c0328aaf028229bc15280d3026e090413082d504f609e45438a9b0b66065c07d42618286047406981410e0e1f746324241828a050c0328a2d047609045508a9b0ca203ea07ec0f902860194557811d028229bc152814713e2272407e852309be136c5c38abf019a0a0c50582d104c201ac3a58375114a2872130c145028628b40a3826113e10dd6066814300ca2abc4e4827f0e12050453782a5028a28b406985950a9a0bac09b874d0ea64cfc16a86c7049218343418af485a305040a1811d01fa01944e484df170e29bc0a389f101a614fc2a8803500762af41bf83b08507050c032853f05ba0a0c55e8ba50e0218145804283828601944e480fd09b6) (ReplayFast.packedGroup 6 0x51c4f3870b01a6165409b869709fe0a9c0348a7509aa09fc36588a111461ccc68d83c50796071c5338a710b762b7a034c063054e0194054811d01ae05040a2814301ba287c124814713ce1c2c0698595026e01a426984d114ce29ac2db85bd14e22b7c13d8a550abe19c2034c0d3023a019403180d701ba02dc15384ff0d2e02a40a081450286287c23688f301be1c2c597813700d229943eb88a5104e1bdc37a86370c7229b406683e10936162439340cd8282050c4798b2f0a9a14fc226831514d2174c39340b78286051c0a089e7078a0f2c53385b714e101a603182a700ca13fc34b80a9023a035c0a081450286037450f824908da051c4f3870b05d604dc16e800907921f5c29a88a526761bd405e86370c7602241178a6080c702a43858065023a034c2ca8147028204dc0a18a2708da0924034860d275e018c06884d713ee506c50584ff016e00241e4817f019a1ccc16681c711421b3456f85b9138902de0328141028604740698069275e018c068941b141613fc0a389f709ae02a4513846d0e16165409b80b7004e2fa424c8cac816f019408e806301a205040a180d300d24ebca0d8a0b09fe051c4fb80d509ae18340548a27049211b4385859515f602dc06685bb0b5a2b7c1438025185e01e4576886f0ab6188c57f40cd8282051c4fb8137160a35841e5814e816f050457d8af9122e051c4fb846d165e001c39280cd11020bf440d81a280c704740328a27028e050c4f680b700122a941648065023a05040a18a63165e051c4f68a27016e036c47e87250012001c0698069275e506c50582b10a021834054824908da1c2c2ca813700c60334444888b0e66346c1e283cb154e2ac42dd85b715110336427824908da1c2c59781370cea15ac6c487aa80c7050c0a389ed023a019451380b700122a940038a7b0282298c0698069275e506c50582b10a0202a4236870b0b2a04dc0e681c70382018c5588a81151a1f5c39985730b721f0c45089c5109a045205bc141028604740698069275e506c505806514c614040a389ed0c1a02a4513824908da1c2c2ca8137016e033455880f9059a071c54085bb0b722a9c5dc89c481f3050c09b8a27028e27b40a08a630a02033455882b101fa0f1407c8c7b154d03360e683cb01f902de08e80d300d24ebc03284891a8501a6054811d00ca289c124846d0e16034c0a38137028602dc28080d113da01a455881cd0796033454080fb01fa135426989c50b7a2a9a07dc14300ca047405b80d1019a2a040a389ed00d22ac41e588fd0a02036c0548a2708da1c2c0698595165e04dc07d89c50b7a2a9c269883310020dc41a1872681f7019408e80b701a2050c513814713da001c53d806915621404054846d0e16034c2ca82eb026e0bbc26a8bc10aba0642066c14300ca047405b80d1144e033426984d11556046c069811d00ca033405b80d10286134c55384d11556051c4f68069156202a42ca8117006a00e407d8a8c8237050c08d8aa6822f051c0a189ed07960734035875310d235d42af81168237051c0a189ed0012045e17e8aa4819b051c0a18065023a02dc06889ed00d22ac41e581cd11fa140406d80a9144e0924236870b01a616545978137022e1eac5e087d70e6629ec2ae87c3019a0b541408115151a172c39341158286019408e80d111fa036c0548a2704922cbc17582ef031e06243928159153a1efc04581e704390336054811d00ca289c2368147028602dc06889ed00d22ac41e5870b0a0204dc069859517821574124811714f60ab41548a8d03122a72034c14300ca047405b80d10a0202a4513846d0e16034c2ca853f028204dc16e811b019a20cc3998801114207e45408181154e16dc08a8069138907e608d81430b2a0bac17285b9138a21341304181828e050c4f6802906ed045608d8595028616ec2db8a890d962712066c065023a02dc0688143022a29ec0a389ed07922a942b980cc822b034c08e806501a2046c0a3814313da14040548a27049211b4385853f028204dc16e8117078a2a9c2db89c5022a01a6344868d00d104560688143028e27b409b8a270a02046c08b83c5154e16dc4e285bb1512001c0e4859501f21b2c08a889d0eda02f208dc14309aa134c4e285b7154d045e00381c901fb045c29a875500d503e60a3814313da165409b852b078a2a9c2dd85b71512271468d88a30d9502de08e806501a6051c0a0814313ee298c05b8a0b03f206041e283cb15f62c142dd85b715be1ad40128cac816f050407c8ad5028e27dc0548065023a034c29f82dd016e0f141e58afb160a1c0c38085ad0b6e03fa05bca270282051c4fb80070392050c53184d7049211b43858595026e0b942a386c3114614d424880b681f305040a389f7023a034c0a180fd1ac2071c56f85bb15f60f1407c81f881fb01940a0814314c6135c0a389f701520474513824908da1c2c0698595026e046c50584ff02fe2be407e818103f20f141e583bf15f62c1457e85bb0b6e2b3c56f89c515ce0a1c36582af276907e608e80650282050c505818109fe298c26b80a9144e11b438580d30b2a153429f82eb026e0b942a382dd028a1ccc4508853138a1b842c693c10d7618245ca8751011208bc2288b4e83030b942a386890dc2504a07ec141028e27dc09b855d0ae603f20bfc0090792053e36185348237)) (q (ReplayFast.packedGroup 6 0x6c0898b6125912e1e8dd8601236d2e168cb860123252af655e865a970319dc32a857d03be4d8a5bec66525a92d863b2809896af21e43604b4f803239f25a5c01d00323962597c5ff165d2cfe2c191ba965f19dc3184b1d8cee196a58dc4ab06c52c660fa8bda9577197c32d8abb06390ae615c8702962f00747984b158c6618b4589c2570f892c462c2919696131af45844b0d84c643e2585c59105952c260f58632960f07d48844aed829205dc5764b0582ee293a581c25f03d12c0610a93208e4708543914aff83ea0cb257ec58126152bee3ce87c10d952be62c48848810b02bc0424af7803e45aa57acadf231d2a762c28a9c95e705f45274af19512055a50bc1490e4a285a576cb6127cd0ea61d483a104092bae22283a906392ba60f18fba95cf039c0f44adf8b1246ba56cc5890aad2b562608366876b161c1da437789c20dda568c0171cbd282e50580549597205c43d4ac98b023f1a248cd7d09212b1e20f830c958316048984399a68e0e6255fc2632311203e407816f17552af632f8abb857e2e9a55cc2190d812ad6219831a956706549464491992e0e9418c849106392abe19280af02f2004a555c3fd07c91d161b692830e8a0d52554c01f071e27f49b54aa784a21a1a3f9c38f0fe62ff21a4c41d05ee155c3f3881710d60f9c1a48726954b1c34385856895430d1c1f34a05940a07a254ec58123212a6e384870b0c2d2a5609d813d01012a4e40b86c6951b0bdc140838f0ff24ca2544c7430f352a1e3f38860950307c47df4a7d87124e2a3cfc9f702ee1e7c94d8a4e94f700547814a75802e05240fe8b0a94e706546b647b98eae1ee207ec1dd01f919b641b866c94e3076c2fe4a6f83e239c2536c1f30d8d29ae0f981f11f91299e89781951d1929962dc92a313ed010e3a3804281cf039c531c7790f7d29863df81e694bf108410c8a1a94bb05d452ccc37149d29562c0872694a713041b44a4f83e20552525c1f1146f0854519c175146330dc0aa4a278cca15b250ec2f71ae1188620d8620942f07c436346238712188a4fbc17713ed28560b6824d02d1282e0ee89868c434e8c3dd86210f7d28169a587ba93fb0bdc9f749f7842a05824f8c485185127b6111816c93af1fa440c85d2939345c44e2c58122e5261e0b4816d049a06424a3c17703c524de35f85e117a51f7e3ef8c3c8fab1f542d340d9902230a43b180d901312476114816a922f07c4196489783fa0ff444b48a3a57a021244fc1f5010922763e08894913705f4338c2450ce1225e04292bd03c5223e23a80c2911714dc2a183aa902b20540f148778b02466a437c17702fa37ea436d1810b02460a435c41d0625188e20e86228e37107438d8c2a90c70b040984861883a0c42310d2770c41214e29b8541089d213628893d8905f110418d481f82ee05d46d548158e7a1e6a3f7c3650a22131a3eecf2f0fb7161479a45a982ae16a43eac8470f2d1f4e2a281548f9f2fb45a647c38fd20c423d9cc810d651ec616d82e903064fe2134c16d04d205a23a9c0c109050ace15987528f5f0b5c17182e1045e06440b547ad8f5a1ebc52f80d715e51ebe06e8b088f5b2a545e280d115d91eae3ce81a5255205523becf2f0ee7162479b477186d24edc502476b84422e8c0b54753856a05b23a8cbbf15d60234525474f9e163c341c68f088e931d24578808b149d1d362c085871ee51d2e12792de8e9302440478a308d9b1b3477681f11e891cbe216833706351ca60aa872197a21e62389c2c30e011c4627486dc8de7212c30c46f18f3a1f0436246cd83e607f477246cb83e61b12363c79b0f7e1b160aa816f27664982361c25b0d0d1aee216831a8d170cdc339c435063519c63cd81548cdb199430c465989ca13b41b34651803e00122a7c54f265918ae0f993a28c530da45f183648c4f1cfc4284623890a4b32310c8170ba70c4c1c4933d06d1172e94d87b924f116e60f98c7e8b6b49840ba8c310f7116be0bb85a383e605521a2c1f910910d0e1a183450e41153e42587988a6714cc2c585831eb114ce7af85851ee51356249858b2521133626380628997098c24b8acc89232e141b444899e7a160c79a44578a72131a1c8c939126d0dde09f8be886eb04f4379432d829a2f7a195c58125590c3617d8cd28617161c5f342ed803e4ae2168c70d17810b3e09e830c859b04fc33642c9829a2052163c01d25d50ac60a49298855f04e42a742ad8b02310a155c4e113ad0a6e09e8772850f13fc5be4285827a1a2a141c3bb28050a060a693ee84ff0cbc59f426182923072122c1490e490906235889a84771c2c3a8421d8c064dba0fcc2f7029507861bf92b4838f0bdc5ab406588da01920e0c4e31a8106362c793e883170634174818a834711b468f409b849e026a0c7c50f0e91062600f887683031644176417f89c6214a0a7c2bb0fdd028615e80a0826f0b14999411d87be078208dc4f30b45045e278829a822b13dc63840ff890a10541fc40fd87a601ca07dc15503e607c477640f9899a14dc26540d587fa4a42069c42106210336114816c816f11a42af8672815313a437040698a261c02032c2490ce5018e29f814102860b74069811d00c6282c03287010e06163407f40658282050c08e80631416034c55a941a80c702a408e806500c6035c0a081450286037450f824908da) (q (ReplayFast.packedGroup 6 0x3ac076825f13e127a64f4826e8407331c10189eb1a5205040a1814501460294105841524c21efc40b83e71403121407649f5828205140518bcf0149080e6768d29040627ae0fa81f11a0d0bce002881884070b9417582030a8e1534209814702860bbc0a289f507fa358c6428a01144627ac003800905e62a5c1998190940303dc65349f58282050c54c8aef01a2033c56646af8d5e4c424f7c26f0282050c17282dd164d27a6988859117d909be29f826e8f8700143e149e7828e05044f78a0713ce00ac4fa803f1401279e0a38141028627a401f89e6940f05040a180290076009c52d49ef93de009c53449ef828e050c503802b13dd35ee20e84211af532c69a9835698fb31f40578cce98db32c46369325195d354610a821b1aa14dbe333854aa6972d3443cc879253d2a4699d8d5326952786006800b13c129a60a08143152200e4534536b987a00143f453538fea4a2a9a5c53f05ca151c16e826d0986018a5f6c53f05ca151c16e8bec9aa705040a182e505ba354a689c2eb05ca0bbc16e8d12a6930b9417781989a2706ac689533f871e30f299dc53f0a8e1324990533585f60be46b44bed84d62fb2999c22908992ebe392879a93332ebc4cc50c5975e4312187cbaf061d0d165d7834489ab2ebc26a4ac7975e2b1a57ccbaf15f12f265d78bc896c32ebc5b04a55975e295256ccbaf15b12aa65d78aa886932ebc1a45285975e4a1250ecbaf143927f65d789fc9b032ebc6c04651975e194206acbaf01a90d0e5d783428e4f2ebc39342c7975e0b1a93dcbaf24f54a465d79290a5bb2ebc96e432b975e0caa422cbaf108930765d78c1c855b2ebc156430d975e0c321dacbaf07690c2e5d7830a8e3f2ebc38f532b975e4eea508cbaf14214c965d793248e332ebc38c4717975e1c5a945cbaf25154b265d792c890932ebc424529f975e4a7a41fcbaf107d49ce5d792728aaf2ebc2ab4841975e2102002cbaf00091c765d7871c976b2ebc5da4cf782fa05e467b528d975e4a32990c06305ca0b741364725975e1c9298fc53f028e05042a883ab00a54c2e242825f00c54bee135806280032ebc2c580008baf1ba42eb52f984b20312979c47b01850b0e161865ca5e30c6c18c851708a12a8e192856d15460c4295ad2b525bd4bae0b581d102d94b562c69384a5731b7c60190d50dc54ad623a847b07e90b0e161816ca55b0ad460b52a983ba01da69cc3cf1a714a8e23784ef04094a662c69362a52b0af4053812ea507142438381cd0b9a4bea59bc34109a61f6441484a083a7074c0dc45e98b9a17a459b86f6a4bb1254071422b82d208aa049c0930eb1495e2c785c2a45b13c42094bdf97be0202049c7630125478e14b810ea1ab102c7814751849e1d4204fc24f013d431617d872496630ff459892a4a0ef21d493592770836085c99a939497730ff45dc475188ea027a3a4c7490ea13dd6a0783b29b5719646d54f7387a24f527acc4e706b21322786c4e7099135c66b8809888af139422b841284f3114c2288471063108fe13c823e9e1713dc086423f847e1f42781c60307ed3bb615d81d504013b6623e86809ce310d406480a29cbf170c2df829d1cb313bc3704dab88de1dc2187c325061d362e272846f0a1e08126c4c24b04a218ba6c3c1f11f5d361619a93930aed2ace0ca8156829305245594af985f22be23f9c01d0fe52b6617c8ad89b030bdc392465185f21942164c2fb05910b4609f82d0855f1c1c1574bc1867e2f026bcc59123212b7e2c28ade83c3163c0f04d47890a03ca502c1f11f791c8e36786b0829b006c78d40db8d9e18b206cc41d042a053406c80df01b628120a6c215083a053496482c91a8e1c8a6bac591262135c63b1881107cd2c060a68b009ac30e9418e4d4b874a0c6261ac5ff1a953016602927724d630f461a815e9abf1af40c985c4868f10741a3834b069a2ca21a3c14d176a0d1c1644ad58b222b52529c59114a5351e3b280dd0131036620e80d907cd35063e382649a5f19942be4d1f844e06c40b64d1b80323a6a674c3d719bd339e0b6865d0cbe339628c871295f72bec40c4ce38afa337e0ef85f899a73dd42c48f5e9913160476c4c87803e12541644bbb88362eea641c58f14ed2c262ff86770c59224e947889303ce2c2434e4c7f8b1e17e263dd1890b0e460a639c41d09260e349664859871a2162638c6cf0b7d1a66374869897832f042c590d498cf162c92e4c658b12162c8f14c41892a3102631c0191cfd31860ee807298bf146437d4bbf8b1e2efa621c49510321fe49c88c40986f162481c489d8b1245ca34fc89d0d3d30d60b793c8985316248ce4c15858a1c0a604c23b0025301e36c8634980b177c2ed4c018b1a4c425ffd2f301c92fe61d1831c97eb085c0b14bf3802a39da565c4930d822b2c1f34bef815e025a5f6c4c500c52fa60f886f097cf44dc2c3913097c7161c70a4bdf8f7249825ead1a30b0e46725e9c01f00363d525e8d18b0b16468a5e2d1970b0e46425e1cbc30b16162492b4bc3a45a161c9134723829a1c8a5e0c5890b0e43125dfc39d074608141c08b8b89560d9a266c14d171509be16e854705ca09bc2664bb983ea132a5d5c587207d2e965d2858b0b0e41825d2d0670b1241da3eac7d502a52e8e12887c49147228c0aa4b95800e3642390c721149d2e2e378884896c3) (ReplayFast.packedGroup 6 0x190c20a820b063605ac18f89d284d7018c1d1820509de09aa137c06306fe0c141998331065e07840c6820509d209ae2df85c503b62ef2120c3a50ddd080e09493c6831f125438f4147824a2f740a2c0a50287093c06441418b122112070ca890061018e0a38547028a1544120838704060bdc39287bf00c6097c0c7858d190a34649d392ed1a7d018e0a38c8501c210741018063090a09ba070c0e10282050c0c78b2d1a51063e0a28241028e080c17b80050ff20dac990848506aa348a0a3c0e10282050c500818e828b325463b934904d6321402d8145015e331a0a2c147028a278c4ef89dc84d732dc0708141028609ac076426f85923462135c26b090a063c183931e84d732140708ad5264212140c78d8307123234135841d1a5109ae0c782031769063e0c7820399222c3c070418f831e347429f8551040609041d8938e848327bc0704203828e050402983891afa03846a993351962348a0c7cd1d031e35f493a89f9199a03820c7ca9101c2051c0a08143031e307c5969335000a1fe4029838904060b246b48c2906ad080e6a4889d06ad067e39287bf274d063e9a48a9101c2067c17c9335097e063a0cfca911a3a35640708c850406067c6368cbb0592086465f8cc1041f10fc9d5419f9a4649ec69b418f990a31f40a38143028a28b44f28a47004a326a070c0e1031e4cea0cdca2b153d063e1378d3f031e34746428ced01c20b9416e82f7084235bc3928bb5071209c403184850dde066c0cf80e11a85067e070854705ca1b8c392819f144233420cfc53f05ba09bc07086ff0a9a080c0c78455028603dc5348ac50d1e2b0a0cdccad1442328a070cced04de066c07089eb190a051c6bb814104d635ec5da838900a503860a1819b1aee09bc2a682030a7e063c22a8c850282281c08982eb01c2067c57788f2833f09bc2a682030a7e063c22a819b1aee281c1758a0d01c332140898141028a0bdc4fe842101c220645da87c316c228d41c4820f17121bbc0cf80f700f60f8c64e419f8282051c4fd8145146a0b941778241033e2b8a175cd7704de063c6b282f705d5281e642819b1aee1644137854d040614fc0c78455197a330417b8421000a2e244eb8cbe85d732ac6608cd501ee03820cdc18f04062fb4175854d04de066c206853f08aa0b7411782eb05ca08246428141028a312c503874884d7063c68e419b8336018c17282dd04d528360c78cf11606038465e419b84de1534101853f031e11542a39312831f09bc101854d0a7e0b9416e826b00c628340cd8333268a11440c783ef0976156c2a885470b1a4d3a0cdca0d05ca0b7413580630a7e080c2a6826f05d608bc177819102d628e4521845109760fbc0c7868503fe156c318858d03352836506933a9487290c57a4a0d8a7e0b7413786ff1afa051c10182eb045e321417781b902da32dc6888a8f1aa228345d08c9500b62f62521ca43190928e651c8c7695eb32140a081451925290e5218091011e4b92521cc850282051451f808b15ad066e2a38551070e0bbc172819b05d6082416e8d2319f634ec64a8cc91a6607f45214a9d953a2bd266cc195259d333e1c68bb4996334dc2c48cb090d72a644354c9d85d60b9417782dd1939279e1bf858f0b7d09be13786070ab60b9417782dd04d6018c667858f06ba0d7c0cf8d8313cd333e99d826f0c0e156c2c68ccf19af10fc6544ccf8aa20b9416e826b00c64e0c9a4853f05de0eac98f89e6999b3234694435586aa162c6a14ccb8b02155a661c415176928862c1855693bf00ac4ef49dd828e050c0a289e3144200a44ee40e1990a4b243bb80e094870db40ca8b68945310745da49e3828605145148147028a290c01289e281c3044c070930b0226502c9454b998b162e6265ac5590b89279e0dc89e6995f0f9461e8ca787f64d8264cc79d109127be0a0814313de03b2646c4bd161d322e03d88dc990b080c66c4c4b84060bac0a082e5028a082466e8d4d19fe332c0fe8748988300642c28c4a979f4a6c0f14b5b802e1c925a0c17502a92cae1c98b278b123102587c141028603b2581ccf115df333407b8c9894732bbc67b8d1493ff2cac4ff800914712bbe0ba81791a092a5e39287a6951f344c69b49f985f62a5a4f3ccb7192a051c0a0814313ce27e45778b5b004a2a3a577c039007a2c3a566d2b3253d2a6693b88408407080c68c49ef897a13044f74a9785e60f9a541ca7f144201f45414a6981ca1dd494549f5882a0c7c3e149eb85ca0b7425d89f48407080c5a089eb1a39288e392931c8e4307c439049f580c6354c13547c385ee1f0a4f8c415058d27ae4f582031682050417282dd028a028c052820b082a27c44fa87bf14464bea52dc30307ed288e17b8c910e4927d693081e904be018c25d89f503e2335c1318cc293eb0bac17282ef05ba342c1318cea93e30bdc98f8c8b000a1c943f487bf24c227c44fa81f117fa340a4facbfd199d27c665781f1196927ae6a98202808b011496d815e8407080c69449e982ea19c2137c9f104dd080e10189e913ea05040a280a313d60294105841505ee330c51180171919288e1648725090a1efc581806293d327a469d4a0794d633ea4f5c141028a028c0528415041627aa4f8cc5317d9080e10189e99a5205040a280a3014a082c20a89e893d705040a189ea93d305040a189e913d7)))) (q (q (ReplayFast.packedGroup 6 0x2b72083c0cb161d017e14c829d08fe290423e8b7504921c2c2388b6f053e29fc3a584590a7204ec1498b6504ee0b8c16b8035020e009c02f806116d20b540818c0b0196033c5b88add0262022411d85030a0a2dac5bc86a51eb10b563bf878325a61db416a87d910ce0a8c2818c1395ba2d640278b6a820f11fc520800716421d2c08387810e622d545b98bed8ae62ef25d0c2e300ed2d3606780d715ba14545b84b1189f22d9428d850f15ba1eb4581c2a50241291623f80c88f1f0a7c14e829905260b8417182d70a6e150427986d509de13a403b8a7f16d214a45b28b711406009c73a86970f171c045bc4789820614a60648078885302f414e829900ba10a45b5829316ca0a9414f8a7f019e09dc3c4878f25a622bc0828103174214a45b3874b040a13cc2778b6916da009c5818a028e9711dc23f80788a5302f414e8299053e29fc39a805d0e1604ec17184690a6a0f041e38bd916d102f614e829900ba10a45b5829316ca0a9414f8a7f019e0b8c267852909ba135c5b68b710a2214fc1028b6f08f611dc5208b67011a092408f878b0eda02f437cc009177d19d635482738d4e156a02ec29d05260a645b282a5053e29fc06782d70a76152402e84e109ae2da45b8827307b20f5c1e68b6714062dcc5b5855f007604843c688651a5a17345bc80b18d4a1c0202ec3b7053a0a4c14c8b65053e29fc067870b02760b8435e850700ba1e1c3eb846908be11b45b38b6f14820f540628b1116d101761db854316ca0a94067870b0276048402e92d30fb211a422f8b6716de090c1ee8b6b0076280a02ecb65054a033c090811f076e141c1fd870b128209dc0828103002a2b5c3928a4110e20dd423680b113c601744448a0307be0f745b98b670abe186c33a450796ca033c385813b04ee2db423287d90a6a4b4c39a810315ae01e2214c29d05260a645b282a5053e29fc06782e30852141c3bd87871489128634b86f707261282214c299053a10a45b7829f14fe137437c846f16d9141e14c829d08522dbc1498b65054a0a7c53f80cf0e160b8413b81030e962db403c8465018a0224581850714051d2e14c829d08522dbc1498b65054a0a7c53f80cf0e160b8429f846f00c62dc428c8b790e9611b452080c501122d323a5c29d05260a645b28697054a0a7c53f80cf02760b8c3a589eb0dee2da42e68bd996e62f0e2db85f888530a74149829916ca0a9414f8a7f019e1c2c09d82e308be29143c384290fae0efc5dfc077140510a61718299053a0a7c53f829316ca033c1528a450f16208c22f82d709ba135c5b68b710df214e423d847714822d9c0468309085218dc31c8b790d4a1bfa37cc29d05320a7c53f84d716e2133c37c8204948b048401a803b14891d2e09d88af0f1e1ccc09083bf006a291237cc29d05260a645b282a5053e29fc067850f0a262dbc5bc845f0c722efc37c88af0f1e047c0448091011a2d8c3a58a40977f0a741498299053e29fc385813b05c617345b985f90bf616dc2ae8b6909c20ee43eb82850f0e2b5c5204ba189f21474288851716f22dc45b786970c721bd25a6c11f0f0e1c2c09d8b4d0fae11b45aec0c914812d361dd83b916ce0bf45b44b338c4a1a0a588c089053a0a4c14c8b65054a047c3c492d30e6a1e1c2a483b70a860a7c53f813b04ee1384082802714060f7c1ee83d316e62d9c5b5870d05061f5c5b7846908d62dd4520862504ba110c2094b0f819e035c56e8b71026714540994b03853a0a641fd807905c20b8c064854900ed2b5e5b282a5019e0b8408f808901812b4e1e087d925a604140138a4580e6280a03cc079148201ec5b6407980fe01e4522450782720efc01d850b18250aae067850705550ade15b8134947f13b41ea820484bb120412e8682947b18fc37a4a2f945e2b4c51f809114792b4e045808d166528be56b8a2f011e2b4a4f1c13d08da1cca327c64f0a321c0a1e5c3cb13c52bd68749181032a3a6a577c3cd260d02f604680bc95c7181c21d83f895c316240ca836d0bc21f5256dc2f715324e52562c21b0842025a561c3d3255129ee00b8a7a956f4fdc94f4a91952237e254fc12501452a466fe81f31bd12a3e831901d03e64102544c1771b69291e1318e1494870cc41024a3985f21c9a51ad295026528b655b8102945707f47354a2189520d9a50ccfef03e2474a506ca0d03e207f48ee4a0d9ffe07cc7e94a079fae07cc8054a0193de41e24fdc2d50f06040a4f7ce7f032a426a3ffc81d0ffd27ae27e83b9166d27964f2804b009a2b6a4f2cae100922d724f1c1cd00d5050e05280ab08f6050a4efc1250149024e04280af012514c63dd881125f913de2f085311081043627b829f021927764e98ded1be607d46d949d393a6387c0fe8db893a707cc0f88dc2909b0fd442683f88f7b1824974477188de1132347c493108918a66228b11178517262c884908acf1ef4189406380c64a8a2a8c0631dd915360318daa8a8f018c3b8453f80c6362a1d4c0631ee90d5e0318bbe86ab018c31442ef80c60ea2175c06327d90b960318a1884ff018c13f415d80c6057213ac06304e9099e031826684e7018c139424380c6090a16ec0632645081e0318206840b018c102420180c60802164c01d000909c643d884f0cce09c42e493cb0ace05bc18f816b0636082c20a8b4c84e3199c43d884f27fa) (ReplayFast.packedGroup 6 0x26c2ae868910fe0192024cb6716de18e45b282a70abe0b3c0e681c314062d6402481b8813716dc175871080d70a7414c829f14fe008c26b8b7105ae144c0584023853a0a640118b7900d60b5c124405f81622dc2011c29d0532008c5b9806b00be2d9c1418205013611e45ba855f0391026e0358283040a116404d829d0532017c5b3802316e60f1c05f829f14fe0a4c5b2827705c60b5c05c8b750abe047c2ca86d3050a14145b78475148201e480086eb0dda019444385e4850b165409d82e305ae1ccc28382d110d2280c2f2883b0b9a2d644f281b88173116409d847309022dbc52080790a0a20c429a876d0f0a040c06580cf15ba04c404486f90171026e14e829900be2d9c0118b73078e01ac05f829f14fe0a4c5b2827705c60b5c2ae809b0b2a1b4c36d8701040a2de42bb847908b204ec239848116de01e428287330a6a0b4443487851406179441d810300e6173406789e481370a7414c805f16ce008c5b983c700d602fc14f8a7f02760a4c5b2827705ae0a145ba809b16f20a9c141820508b219fc239848108f21b745b780790d1214143998535115e1e1437b81030b9a173c0678c13020d0a0e03580bf053a0a6402f8b67053e29fc1498b6504ee0b8c27984ef09d22da45b68b7108c60a0a142c55d053a0a6403582d7023e2de4124c0ef0e01047e14e829900be2d9c234806b017e0a7c53f829316ca09dc171811f040a13cc2748b6905062dc208fc29d053207245b6829316ca0a9c02f8b6708d2008c5b983c700d602fc14f8a7f027609dc17182d70a8208ec5b78475148201e412485090a1a2dac56e811f16c618ec1678065039a070c4408a0316b24b4c0268107020509261ba81cd177d08ee28286390e6622bc44486f50cde1a2430686dc83930a7414c805f16ce008c5b983c700d613bc031820516de11ec2828639050a2902011c06b053a0a6401181c916f1031604e80c483930b8c16b87010da617e2011c29d05320b8c0118bc316d1008e035829d0532017c1b580230a0a08ea08fcb3d0142012c0658a0300121cb2011c2cd053e0a7414c8a7f027601ac05f805f16ce047c5ba846907821f5c452836b049208141498b65054e0b8c2fc85fb0b2a1574011828725ad008e14e829305322d9434a829f14fe04ec03580bf00be2d9c23483c11066200441887eb05c609dc141836b0dd20a140e48a4116de11ec5b6885b064e0dc4011830910890b3614f829d053229fc09d806b017e017c5b3811f16ea11a41e087d7114a0dac1498b65054e1bd4143c63904750a0e1e0813b01ae1a5c4f584ff15a62dac29a80350f0a1cd4581810515ba009c0258a0284930b8c36d85f88393017c03581c884772dbc0e4c0630609047e17185fb05c6047c2ad85ab0bf1048633f8204823f0a7414c806b01362de42b88b21017e017c5b3829f14fe04ec1498b650c3a047c31b867b0c9608145b784f309de13a422e8b6916da2dc41e08286823f0a74149829916ca0a9c14f8a7f05c209dc341825d08b211e45208079059a0474501409b85ae047c04d40bf85320a7416b870d0e0e1c2c5b98b7916ea026c05f811f8cf61bfc077c6a10b2d02fe17185fa81370b5c10286d50e0101ae14e829900be2d9c14f8a7f05262d9413b82e30a6e14e45a6806b16d202fc04d870d0e0e2dcc5bc852105ba144c5b58b7101de0d0467a8c7f06c102fe29c829d05320b84231846908ba11ac5b68b7516de2904599844925bd026e1e08b4d09f204ec5698535006a1cd45818add0a2a148428f8b7116f22dac34b8b3680d70a6414e829316ca0a7c53f8b4d09f2017c5b3813b04ee0b8c0358a0301362b7415280bf1162047c0908535078e2f62090c299053a0a4c5b2829f14fe2d3429c853716ce1c1c5bc82dd0a2614645b580ef16de0c2418b8cf2823f14e427c829d05260a645b282e108c611a422e8b6d16ea2dbc599850f0a3218dc5b88b790d2e1bd205fc2e30e6a2c0c01a807281372d3409d811e80d70a6414e829316ca0a7c53f8b4d00be2d9c09d82e104ee0f2405f809b148211ac0358add023f1454290851f0a362dc45bc8b6b16de1a5c38382a705061f34132406b8a7213e429b82a500d600ec5b582dd0a2e2de45b78707011a2262035c1210f1a1e1c39887d705a601aa04dc29f053a0a6453f829316ca017c5b382e1017e0f2427c813b05c6026c56e8ad7023e1e34214873116ea0f2c0358b73039216dca0b8b20813714e427c85150a42146c04d8b7116f22dbc5b186970e0e0a9c22e8d011479047e1e4853909f214dc09d803b15ae2dac3c382dd0a2e2de45b7870708ba1f5a05fc539017700245ae405f853e0a7414c8a7f05262d9417082770f1e2e84501805f040a2d3405d8103020a009c5b480c905fa01e205dcb6514fe08145a684f90ef622943c38827017602fc56e82a50076047c5b5824305ba14445b78b7916e21a5c37a841f093d02fe27c85150a42147c5b88b7916d60a9c25040bb8ef6209c3c388a50f0a2d9453f8b4d09f204ec5888b6f16062b7428a85210a3e2dc45bc8b6b0e0e0a9c34b86f5077e127c20b853480bf0a6414e8ba114060a7c53f829316ca09dc17182d70a72116423e847108fe1d2c5ba8b6f1482092405d803500be30bc05f80270ede2da439883cb16e616dc19d85fc8177041c081877f0eda02ec4338089026a)) (q (ReplayFast.packedGroup 6 0x1b45b383d5079e0f6c5b48b6b16e6009c5eb85090a0613f40e6878116f22dbc5b887310d4a193c5aa870f16ea00d45b1823d020e0a84080406d85ae09dc170829f05320a741498b6500460124032806714fe01745b684dd076e02c408381030efe1e04441881d100202d45b980b716d60f340368b69004e216c20083730b32122c00e8844816f008c29d8299053a0b5c284850309fa142c5bc8b6f16e22b74352864f167a1bfc5ba8b630c6e08f405b40b584ee0a7c14e829914fe01245b684dd0526008c03282d716ca02c408381030f0220043bf881d05c2019c02e83d107ae2dac5b4850909fa009c5bc8b7110b6101435285950c1a1c42058c2d704ee0b8414f8299053a0a4c5b2802300920194033853b14fe00d40368b6b00bf142427e805f16f101b61e683d116d22dcc0138a1317ad01ae184839a80cf29fc02e8b6d09ba15240648a4100ce1c346378b7300120f6c5b340678a920edc09d8b8d0a6a009c3c28b6902060f540838b67006a02ec9ee406585c229fc2a4852880bb2db426e85490a4a118c232846708b62d9c5ba8a4116de0f3c1ee83db0c9e2dac5018b7316f20a9c2e6805d0f12033c0628adc80bb1dec3c088a510ca4b5c69686370aba1a12024c023053a0a64170804916e60f6c5b3805d08d6019202ec29f053a0a6453f802300922dcc1eb8b6909c20f7c501802707a22dac1ed8b670a920edc09d829316ca0b8413b82d70176017440287f106520dcc1c58c690a6901763c28755020a019c01a81068093008c2a483b7053e0a7414c8a7f02760b84386804916e2135c02e83d907aa0f345018b6716d613f40358b6f08ba0c2441887eb01760ca2035c29d053201245b8802300ba0f345b584fd07aa2d9c1ec8a0305262d9414f8a7f01ae135c38685490a760edc2a1813b05ae01ac5ba84690abe1ccc3eb8869104e34b42e68b790e021a2436880b080d70a74149829916ca0a7c53f804916e201ac605802300ba0f345b584fd07b2280c26b870d0a920edc2a1813b05c209dc16b86251666193c20986370c962de422182a70b9a4ad49419317016a2902035c29d053201245b8802300ba0f345b584fd07aa2d9c14f8a7f09ae1c342a483b702760a4c5b282e105ae1dec96988a50fb211a45ba8b330c9e18dc0cb8b7880bb0a74149829916ca0a7c53f804916e2035c26b8023076e09dc16b8b6900ba13ec27e850116de2dac56e83d3079e280c5b38027039a04145a38781006a1cc462d806d0012290202ec29d05322da41498b65053e29fc0248b7101ae135c3868023076e04ec13b80b916ea017456e806b1406009c05e810526022dba035c2d705320a741498b65053e29fc011853b0e1a01245b8806b16f2035c09d83dd07a62d9c5b5846913d61a2438040bd8e1a04ec0138105168e4b4c01a87d9270e11b452040b9853a0a640358b790092008c2a482e105ae1894599864f0c9215242a183f9082501ae14e829305322d9414f8a7f00922dc406b84d7004615242a182e1054e1a5c27f806b16ea189459986370dea22a441480b1893e0f84209406b89fe0a74149829916ca1a5c153829f14fe135c3868023076e04ec170805d15ba01ac457873313c6117c52080c516dd01ae37a86f70c7218ec2e685cf16de2d8c5b58b59009e2cf2024c0230a92150c14f829d053229fc1498b6500922dd403586890da61b443528b79054e02e45b484e101622dbc1f4841281730edc1ec83d5079a280c5b38b6b039a157c28485e880d70a7414c804916ea008c29d83b70a860b5c03583d907aa0f345018b6716d60734234855f01721b742ca837b0bd6130c42f83e107d220845b783090a06108c31b86390dfe2de205cc0230a76150c05c840d098502e6035835d0c3d01ae14e829900922dd4011853b0a860a7c53f82e105ae2da4270806b01720fa4261870116f202f4292846908da01745b38a4115ba027406340bd867e0fa414f829d053229fc5b484e10e1a008c2a4853b076e04ec05e844d060e0e745b585090b9a0e6205ec29d05260a645b282a7053e29fc5b484e10e1a008c1db813b0c6e187c1af8b6b0a124c6205cc6d9053a0a645ba80230a760b5c5b7878b0163117c3868023076e150c14f829d053229fc09d829316ca0a9c31c850504764c5c2af85cd16ce0f3c5b5406b853e0a7414c8a7f16d213840248b750e1a177c011853b076e150c09d829316ca0b8c16b86dd00d61bfc5bc82a70b86163c26183e916de117c31c850500ba4c5c56e85cd0b9e2dac5ac804f037101ae2ef8e5f0a76150c2ac858f0e02130c1f4865a80931c342ef80230a9214ec1db854305320a7414f8a7f05262d9417082e305ae189459986870c6e19d436e80490b8615642c7870109862de41f482a716de198c282806b25ae17342e78b6b16b20f3c0da809b82ca15ea035cb6909c204ec457873308c20196a038a40809314ec2a1837b0b62130c1f6855a80470a6414e829f14fe0a4c5b282e105c6008c26785230a56137427084d716da2da45b8806b16f20a9c0248b7508f218941028b330d0e144431b855d16d62f0c5b985cd25ae22b443285e50b2a1c4435492ec80930a74149829916ca01ac5bc82a7053e29fc01184d716e213745b6853f16de13845b4852d0a46133c13b82e305ae02f431c8add0a2a081423b847b148201245b985b7273e) (q (ReplayFast.packedGroup 6 0x2aaa506cb1f266d280e10b8a3293ff0be42c2884887170ff41c546518ca2310a042d2c90eb602124f5c01d0e49208e24988228aef15f4674857693cb338c2bb49e193fe278450780071491278e251820480d319dc444865f057e01a2458c1f3115518be317863308f24f82457ce710155136e73f8e9904c63aaa23bc51108ee136c2738359261114260d7877f0a1122b611480aa915705f40aa48a985ee4daa3c2c2f70f0914d617b8534820f11f4083407980f22a0a035c50300d5080e29d820281b30bdc06c48a585f2321a145c2f7253d070614581c08d33161c34c4139803e04e244cc2f7199522262ff8b1c910f139c577426f8b1e09ba441c5111eb1108e273842288ef11dc51f45218a423052162c521058a1c046248c1486870be41a1434585ee0d12440c6770bfe18b414c8b2e90ff197c28c865c90d70f74630403f9296244401d803f11724f7c49f486798ba05a215bc32502f20adc99842f385f60bca36dc6db0a7d2196331865d10a61b6c28d84730409218e1ee807090bf0f649e1485b832a4d4241dc191031609340b64831878e158c6528a51064d20a61ec838690472b341f34821832a3cd240ec195235d201623883dd0409200610b821920511fc621982048bcf4b442f347d78f1a472452b90fa8f9b1e348e447b980f61c8a3d1c2eb0c591dee10a87208df31dec37c8a2b1d0d138e7158eb900b63d3a0e0c1c109c628b2396c72d1f011e46849841b212d1e3e6a087d08f1b1e340f881f31fc51e365838fa88f1709d49b645eb83e23f0215cc5190571072e0e585ea8337076c2fd4121824217ea048c4e70a1e0812047c19b144a02440478a1e8f130bec5e447238e461cdc7d244db89ce144497b440389b6100a3c3c51109520e741024785872a161c54c83128f0707cc0ca927f24f11e0631d84b3896608123bfc2270446080234fc69f274d1dee37c81f503e639923b7c5e1063e29e449a82ac8edb181c1fc45fd892e2ffc68445458bfa357c2a28d6c831f007c0c7439783a20aec1cb4769897a2d441b1855907460e741fb83f9053e11bc2788204898b13145d94755872a4f9c0d587a3181a176a187c2f7061d1d2e17b87268e77014c431805485830b0459d473782ea05f47da47319f061cc47c6473382fa2832398c41b1f0d1cb60f881fd20911c8e6df8a891b651bfe0ba81771c15185e0f9883f106e185a37cce8b14de3aba153c707054e2e6c11f46f789e616c437146eb852e2f2a2f2c0790bc9036e27384c32706180406d46db8a76152422746d5803228e2369c2f900322952368c3790409195633b86550afa077c0c346c985f620fa352c6d90c5a34d431a46a183560caa34bc6010b1a1c8a34ac60719ad1a3e17d886a8ceb1034781466f85ee155a327c39d0d6d192e0f082eb073e1bba324cbe31c1d18ee1fc83f70c6310e430ec409040909de13b932c8bfb0ff40fe87908bf3005c53445e986fa0de41d1827f156a08122f2c6310aa62a0a2d5d3cd06822b522ccc5590c61165e1e783dd00a514d6665839526d114be1cf83648a5b10343018a5b060914a63f08c510522043a040c0810a5104e609d813924b914ae2c5868e8103331467c808102d604f409d820b1a2e07c45ef408182de0202294ccc5027a343c63a8cf902ea04fc007873b0eb614a454a4081827a04ec2948155257a0202294c1f11a2d149e05385530cbd1496513865e8a471cdc3b045158ed221f2285c5851c19142668f92eb0401141e0d88c1689bb143c2644437814610dc06444d7987e29f45ee44c5984a0c4a250c57f0aad127e00e8d8088d7145423584c701f2013c2738364891700742c48b5e88d714549e84043802a016c021871888bf005c17b8a6888b70fd4224c31d27ca14442728cfd040910a62c3855688071b246198402884714441e68204882f1bec289851907e5101623e868287db0ccc21f831a879707c436242f385e60f8a1ccc49507ca007c17d82f2871749843dc808486eb0be417941c7838e30649d343738c0e0fdc1fa84a3085e08121a0c4bd06f20df420382050612146c28f9314861303cc076829117950b5625e837d14b60bfc18d8559085a151a169c66717ee2102168c1dd00dd0b3e10b937a859b208c45542b79752004a154c0511586015a14fc0ed056e03c2143d3750ad90a1610b936e8507162c8df4277906e20fa11ec23b20ca11048f8423b887e110c82741cd863a4f9416e41c985f6005c96441c38b2228820cbc4711a71048e12c8186823f0aa42858122820f1524239831b0765041616b82e30371040e98781cf05ae06e2080c33313e64d143458517073a0bac102837d0609031628883b0817f07c40fa9086817b102418283f3062a0fdc2ac8367111502ee2df93cf0b8502e600f80b7802e3a7205ac1750163085c52c406d9f2e404c83e90b9214a1e7c8464067a562353c12d93412689019619e830480bf11c4102405d851614ba024c1df17d9008e14e8299053e0b8453f80230a920124294829d0532008c0328a0300922db41ec83df16e61c341e982d704ee0b841498b65053e29fc02e84dd0a760edc2a1813b00be14d44188785103a040c605840101962dc41f084c5098e1aa41b2405f853a0a64011806514060f4c5b5853b05ae017a032c04900460a6414e829f14fe0a4c5b282e104ee0b5c03280670a4e) (ReplayFast.packedGroup 6 0x263c4d088e302ff1a340048e3e80bb020c06d859505f2230c46488b5119e134c1b88803114201740bf860d0d1a1a4c20988d1117e10fc15c42898c1a1654015805d1172233c2d9861e846f020c18a83050a2e084c06d82f905f60814204918a842709bc327853f0319020e04181cb85ee28aa09bc50f0a2e0d8204fc983117e009c47e40838106163c06d837f013e278c1b08517016702f4102409f86fe163c04e83e90a99027618283cf06c9020e06d82f905ee020c05983b70706389404f8137060a030c1e7833907ba2e5c880809d23d2014c759817d1e92016c45b413785ee0be471280ad1aaa355c1fd83e9081a4bcca04940723de3f642a98089013a08dc12c823d2386227c0fa91010eb61d744b9896b125624544bb896f0f3221c4109817b0a0219a42698d6d0512186a059c08301b602cc2048205087a4bca059c08305ee0be47ec80db0166019488080c31c4a0324044843d26ce08f421991c322821e3450140b38106036c1c28205087a223a041c2f705f23f640e5808305ee0be40598c01081a47cc2198e25015e08f4827823b09d61c3c09b80a289d70bdc17c854309d61ba48f644eb936a01f403d897b23c6243a219c2f705f230048f9840d01b608141c286d71d66019433a8b0909d6129c8f891ed082e42d437480f7121d02ce0e5808305ee0be406d91ef016610cc1028b6323e6440471281fd015e08f411d84ff0e1e13f227fc2f905ee3894057904f23de44040fe91f3014604dc27ed1ed0dd206cc4bd443385ee0be41c183051c4a0c7c19c9101015e47a40be81fd115608f4143c667050d02ce17c82f70396020c06d840907d208141db83831c4a02bc059823d047610cc19c849d8bda4d0a219c2f905ee47bc6aa8d5701b616548f486670d0227044cf84d306e21ff43ec84ff0a02276429089208397020c17b82f9087a413c17b82f91fb202bc71240d18f9e4bd2041c2f705f23f6417b82f901b60bec20a80830cca03441c28383040a10ec5b4843d209e072c10c91c28397025c28a864481a3020c33282f705f2165447180d111ce0c1426c831f2202389421988e507720dc44018869039647a40be856d0c4e004a0e5c55d0aea15bc46b81cb11d510ce445824281a3238c06d840901a2239428b8759040a2dac469412d822e4bbc2e340d18772165417c82fb05ee10241f483eb11d2134c27e83710ff6201c413839b093a00d406580d10216234a068c0cb01a2035c46a812d11bd020e17c82f71aaa355c2ca88ed0b7a47bc21983fb08120fa4474883111c6020c3ac88e511c21d843ab889f23851d6617b82f901b6145c1028eb307a6009c459408391c60fa4474840907f6036c2ca808311a61d643b188e111ca145c1028b6b822e4bbc1e885c691c3134c17c82fb05ee105427e83b906e21fec3fe8807104e1f641cd849d0cd208f40898094906323b42de830308670be417b91ef0866239a2dec2f705f2180c206862d0dae16f418283f711c6143c4028eb325de22cc01388d28b7b036c1c180910ce9036e2ca82f905f60bdc2a4845908e211cc2378475060a0dfc06d8eb31c4a3f648f38431209e02bc47388e116d6180c31685b70b7a4bbc47588d911a620c401288d7255222ca5b5c8ed05f20bdc8f784338c2609ce0d988dc81b711bc238830506fe11d423985390a92150417c82fb085a10d47f38e3320b602bc47388ed08662dac26180db0b1a485c307827311dd2dae08882f905f623a418490c102160344469443388e611d417d847108de0c141bf82f9085a3f9c21a905b1c6602bc476910d0866486420a809511aa1d8494d8b6b242e300490d813711e22db6374921496d70be417d866703c649949084b69a43210e48f84b67a78a30fa5b2c9f30d160bba5b1c609081212941fb4a398b0a28e25afc899072a4fea5aecbef257e4d6a19bd3e5066e0c6a5a6c0151b192d1e1f392bf17dd2cf60ca8e9e9677468c35f919e93c712bc4f14b3787020dec1024b339222248c2d0891893a7005400d8e628e671ccc4e94b2182f215aa410ce5b10423c4219bc33704090b4e169938d269519b62bf865b0cda20fa12ec25d08e6029a58fc41b17f92c762c085851d8513de37484f69623162c4244b0f915630ec9984aa382fa2a8a4f5c2f913d52c1e00e838f11512c0e20a8bdc95df0c241824add883619bc40b8d3095af1c3c5f2831c95a74bbc07842f388360ff41794acd8836275a55acbaf26a12a6608584eb21a92a560ca8ea4952311d4048425584aa0322544c55926ce061433e865f10fe15f4238844e8b97172c45848799be23c542f08e8900e2016c4658a548c87199c43c864295070e9c10241c784be071a53fcab910f621d43b38a7d8a62025a35dc3310d750cae0b5816d02de06941954a6f80461b7a308ca6f0c222e3c30a8b9c8c23184c3088b9094df2ddc5ba860f16d929a6517874902fa05dc5484a5183c64a749ad4a498b02160c9294a4186622ad227bc58109ed28f617c8a3c85930b2457c432b86564a4c1564a3f82da28544c382db045d1dbe0be876e947b091456c410d92ea25c44b788dd0b3601ec4bc810d11f128b653c8c11063128ae17d917c942f0be400e8a16941b085c5064a2182ee28845274a278f764982512cc99149d063e2c2836d031d2886122879a943f007c51c4a1385f21c9456c4a0f892a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13fe2f086e913a10dc617c82f705f6479c225905b242201749098e331fce4be490a8a2d015e0dc227ec2fb05f238cc16884eb05f20bdc17d91e708960be417d905b1fce104e97c84328803150c2a484130805095617d82f9026e09548c5435786ae272c4c9856312710d5e1ab892f0abe24d21abc5650ac2264212ac60904aa12942a18401085a18ea165c8cd0c1e233a12ac401087e10e4216813704aa017410282cb065e1adc1e8934305f2463417c918f21d635e474e81950bc20d5a25dc2b92325043617c921d2442443c7f481fd021911964a989550ac2249a15cc2f90c220ae41df86672456445c0ca8ec6877f487488781951d810ae64d889770c2a275209bc40104aa01742c884fd026e182421c843f09764b9c15c9372826f13f4200859104aa017432785150a4217d42d985c90b6e175410284f90a1e145c28d8137077e111c97843bf8e160be417d82f710c60bf427f85bd135e232c4df89a7123e119409f84d1077e00ec419880b0735175620084fd0b9216dc32785b300ba095428a852108e211bc23a85f505f601c427f85bd132223ac46580091c92199c72344ff85f648f47b08ec91c82016c27f45bd8a9616f42f08667248916f69258667247516de12a840109fa145402e82fb0c9e14842fa89cb0b6e081428b85190a36111c52989a913b224842e68f6520da044c86445b780ba1004327825509fa145429085f5139611d421a88ed0b6e0bec8368ff9015e39122dbc2fb0b6e41a417d8ff5015e39022dbc5e120d63fdc0578e428b6711143f8454ba48e49342f0923e8a430ccc4f245158c9e11cc1028517088a27cc61c450180b6233227fc8c50c26183c45e9381119d13f61be81c289370bec599891911e624440158eca880310045b181ca8803072c304840104aa017417c82f709364b9c8bd44e185ee45ea24dc1cb0976095a233c4e1216d100612a805d05f60bdc28c840108ce47dc3b891fb089a349c229854105ee0bec88182f923ce000c1828eb506d606547ed8e2714e61e6c3a19281006242dc7a584c10a51119e200851908ce4f3425f840905721c0c29082d71691119e58586090802126c1f4840909fa148423344fd85ee0be485a8fd91d66042c07b890701ba23f4356855a89372c2c17b82f9216a18247ec805d23d60fdc25291011d66042c0ca849a88cf102417b82f9216a3f64759810b01ee23ca200cc5304ad0dee01186e484ab35d412a825785ee0be48bd425586f6095430082570ab61aac13ec3330a59095e12a837b087e1464381860104aa0dec21f82d90f8a156c351840d17d509561bd8601081a13fc319862d04ae095435a828d03fd09561bd840d0c02100427f862d08e618cc9e6805d094a09d408582550d5e183434482f7033a09f447a8af508071adc197938884fb067417c82fb09fa250c4a6895711b209f403d8467080513fe33a86a9262113f65008e9d01ee3efa270c10b0937067407b88f488030dec1dcc4bb0ce90e0639d807727860b6c64f437b9aea08da1b8c5e111d50d5e0ce895307a21ada144c37d0da105fe0bb80b0825b04b42c7835706c904b62c7838106f602442a340db85ee311a041c6e911e10186374855d0cce1a044ec405d8106036c17c82fb05ee084c02e83850706024410284f9088a145c28c851b16d210e475f812d242e0c6419982fd24223b647198667135227044ec8921051226c40bf84d112ce126c9e1882b119a202c030803b073504b604180db00ba0e0c1c282050a2e0c6417c82fb0106036c02e8383070a081421c8213088e416c22282f716d2105419982fd1c6604b41b8863503d6473410c92610f761d8c5f78fe686e3020c06d805d07060e14102843905f20bec10983332422111417b8b690122145c28c86972436111c82d8e33025a0a2433582fd0c1a35ac6b384f90b6e485437489ad138e26d44e884d1077a20e41ff428985f20bec5b689d8825b0be417d9211063e199493693e104b605ac8a3821b0a950176041821301b6165402e812d060a0ccc1978289088210e421f8205050e180c36b8b14850f133c447830505f20bec76c82731fde3fc47f486671352267c4d888ed0772119c1b887ff080109ce1828ed9111e0c7c17c828707d6138417c817d244241740fe80af04e50fae17c8def1c7a38ec71a81fd0cce06cc4bb428785f20fac6f78e3d1c760a1c71a43eb85f20fac270d115221e407488b8667015e23b21f5c2f907d61384831905d050f0a1c0f144e185f202bc5cf88e311ae1ce495487951166054c0f180291d890fae17c82f7047a48cc40a8b9e8513020c109823785f20bec8c5417f85f20bec2ea9214825b0174041830106310176041821301b6145c18a8305046e150c02e83e909863004209405d81060c54182823707a204b41e983b70a86084c2ca82f905f601740bf88c3116a13841b8880311420a2475f8e6f1b1e11041f593e31cf210ce05788b28513036c01582891172104c2d983eb0ab505fe02e8083062a0c1411b83d1025a0e8410982f909d60fac2ad85b31d3a00960bf8025004e25220bfc901005223d202ec51701060c54182823707a204b41e983a1076e150c10982f90b7e15642c6805d09d6110421f843327c61bec47f890f120e24340bf88d289d70be417d8ebf1c66016c7aa443385f2110421f93e30df63a7401389a31336) (ReplayFast.packedGroup 6 0x1afc2b1400984aa017400780950a0200fc28b808b023e0ef41be83590512090c33a847308ea1b740d992a905ee067457a8611128a22e446c80091c590ef604a803f0a2e022c08f800f060a11c412189e30179047e237861c811700fc1e783cd060a00fc1e683d107a6003c1cf8543012a140412a805d05ee103436e819d15ea255c4a488b912a6166c75b8e2900b63d3201fc095001e00fc238846f01060fbc442830481070fdc2ac8368807f0254007857506f2024433a8095001e15d4144843d0a36146427c837901220df4280825500ba0be417b86dd0ba24be408184eb007e00d42e689ad124a23c41de808307360e5c40689810e6a022c08f45cd85ee173c2e6863512c2246c4729059072e022c4be44eb93b617344d5410385ee460a01fc05d04aa003c04a85010aea0de404882890a32174428d82f70c2a13ac4d685cf0c6a25849048f530206167401f46158c2a4832275c00f012a140402e82f70106040c57a84ea8c6b1a342e689a48c2b481435f920a8ba3017412a800f0aea0df436e8095051214641bc80910a020bdc66f89bf139e274434691888aeb003c2ba83628107173404144e380ba0bdc0ce8af5129622e44a984eb09c515d604a800f0a02017417b850f097a0fa425189e3060a067457a810b100a148e1ed8949129623d445c8953004e13ac75c45158b36254a280c501087210b4144839d062a18c418245018d6e10e4216828913c60d8a1b0c64f13c60d8207ec0f117960d8a04ac00f05f6072c02e919b1d3e02541d28f3101fa06748768b3d1172016c704409585f6072c8ce805d233606748768b3d129613ac04a895289d709542e685d112b2339449f42d185a20bec04a84130dd213aa168c2fb012a3da42a58ecf05a23922275c2fb2482178417d8ed11ed6392c168c2d100b6232a209d2470dd249221b8c2fb012a268c4e883711ec6390c1688ecb00b6234204ac1df01290dc62cf859b12b2276c0eb829d0dbe4adc371425993c608141738362812b01249b18318810717444b44059874a1da2011c73b100a0c62007c05d001e15042a484710a29003e12c802300ba0dc400785430812016421f8095060a337c17384f30c06020c0338c3901a1025617f809481a306cc0ce82b881070be404140958046003c2048059087e0ccc3138315063e150c1b8816f05f21054139828703163fa47d58ff11cde3fbc95789c30f290166011800f0a6e0dc40b7805d05f20bdc8f58e25209e11547599101255e1e5439c860708120be417b8fd9173e0c7c1738304801f0be41b882f70046034420984eb209e389402e91eb02de10547599101255e1e5439c87630a0208147ec80af173e003c04a831f00b2044418283cd00a5140617c82fb05ee10ec2918b6889d710e417786b70409104e1b880d10046095402e840d082618c417786b68107175c17c923304aa48d462f8083245d104e17c82f709d6413a1b8c02305f20bdc220917a84b309649dc42cba5364aba068c575004610b40688631065e110497c805d04aa103420486dd08260be416882cb0c6a1404322866906e202bc30a8c390baa23b433392370d7e48aa30ac32f0c2919a647780091329191619784fd0c2b4d0c2b88d8489fb0be412a8e3f00ba38dc35f8e3d187213f471a450185f2233c4598371015e38fc35f8e3686e3417c35f906685970be47ad8e3b1d8a175c02d88b281a3008c2ba8439088210b4209816f04aa017417c841505a2185418f8333065e08143138ed90a0213cc97c80d11c763b147f785d70c8a22ca068c2cb0c6a0be41b880d11c690dc617c86451cf23b1c1b88eac81a338f46e78e1704320342322c2f900b63d7477b8f3f06e308641b842cb8596231231ac2f91fd63fcc7378dbd1dd216de35f85b68a03104c2ba86150666008c21c842d065e08143138ed905a2110431382f904e63fa47f88e6f1b7a3ba47f786670a01189e3018b1509d219d230ac57500460c1421c8bb70631175e8318e3b015e3fba2ead225243a1afc91045bd85f223bc4ea88cf132a273c004855f1c6915d62de82f905ee3acc7a4805d23d609548f9841300463894168805b118a175446786bf23de180c319862d1fb22c4c2a9857511660c1403d86eb11691756462825500ba0be417b8115116a3f6403f807b117a22cc12993b88b7b0be417b8eb31e9201748f5825523e6008c206840923de1b7435f8e2505a216de02d88ce8ac707f42d4441385f20bdc011843f1d663d2411d84431c4a0b4402d84131fb113ae17b82f91c4a47ac8f991ef0d7e102497986dd09d63f62291c2f905ee3f648e182190e4113be17b82f923d247c402e91eb04aa47cc61c91ef0d7e199c4ea86dd09de13cc18244fd8cce2752275c0af11dd0dc65f78523173d082643d876717dd008e12a805d05f20bec17b921b23ce0dc471992150046486462f86e9041213ac16888d084130ccc4cb831915860e8446885210012154c478402385f60be417b91e706e238cc199805d2426095490d844b20b63afc7f392f9015e13f418c8b810742485c290910d0d7e07f433e819511de008c10488dc86e301741b8831f05f20bec90982fb05f23afc908816f221a4abc3ca883d26be485228ac46f269d0dc60b782f905f648441b8921900ba484c17b91e704aa486c18c83891d7e4434957879510ae48542aa85e10bad)) (q (ReplayFast.packedGroup 6 0x1ec1ea8091082501ee123842b047601ec17c8477001210fc04883d707b2353c2598f5b1d8a30e423344b3881a100a233d2211c76016c233424788ee00241234477807e10ac18d841389020f5417e833109660fca123c60d085601ec17c805d04aa10fc048824707aa0f5c6a78c3906ae1752123c60d085601ec21f80910a860f541eb83d90dba26546a788cf082613f201fc07b04ae4aac01f83d5012100fe11d807b08ee4aac51d843f0872002412a805d05f200fc2a183d70992353c2968c390dba0d5c7ab90c320ba1754123408f81ee023a231c2f920ca13e423144ed8cce13b227cd06520ba199c83144ed9c7a02bc7f84285a43e38e48e8922f050a452a23bd32708820c6c17e847707e508ee11d83cd0122139c03d8303079a0fcc28884230d760eaa11dc23b09cf01ec11b423b885608ec18e448189ce13b41f9442b85f201ec270423b812208ec220843d04aa017403d82f905ee150c1ea83d91c4a10ac33a8c55099108ee12a805d00f60be417b8481047a08ec827906720be27cc21c809120ba0f5c37d84ff20c1120624086b7012110ce1ab843289030244004807b05f20bdc29d854907ae120422a85d922023f648f48e25018605f4268c0af11ad120602e807b05f20bdc2a183d507b23894215c2f705f209548f9800923d647bc36e86bf085510ce2ea85bc8857233c4ca8413801624ea1c3c1dd07b201da166c7eb10110a6e374869e82371ba420981198bc24902089c2fb20d23d847208ec908663fd203ec40713c501ee08d807b063a01f206ecf651ed61ba47b440d79fbe3f9435f8fe280fb046c03d81cb262a0df4085807d17120dfc06e83f103ca1b740ce80d6812b02548b440d785ee254447a894312ae035c34990be81bb01ec08d81cb17124c541bc89e3080e0df4085807d06fe087438880dd05ee06740d9807980f23ef206ec2f7090206740d986110f9a250203ec37f05ee2bd203dc38703c20e9c28f851d0a7213e429b84d106b60d6408d82fb05ee0c24085842b0ac63ad47a58fdb216e03dc479890f120a241c089811901ba23f403d86890abe0a4c37282cd0c6e0a6c31f8c590c4a23ec47c890304a201f406488d2859b0bec17b82cc80f703dc479890701ba23f448782fb05ee47f4374807b0a8d158e08d835906060fca215c10b05f60bdc8fc8eb91fc242ec1f88b8901ee1b7430a890c859b10ac16686f48abf03dc482890f0d62151c3028601053618fc9bf88fa8a8f03dc17c82fb11e6243c483890d023220b2212c2f71ea63d3472e8f091ea203dc35f890c87e3103430183f0879323ac47885cf11b50c9e17d82f71c4e3f6c75a90b7021603dc482890f11fe14142a38425104a1fb41e483268a8f0224057813111a60b6406043c9878e0f24484811d11690e1e26882fb05ee046c1ac8289070e45f227ac9b7011a247a277cebd01ee42fa219c05b086513461d1811b04fe0c6a233c8cb1182157c466404585f6490c722924b1d9a16dc7b240038712000c17d8c1108ce3d84764923b22a2390488d81ab00b605d40224467831601c427782fb00e2062c2338e431ec6454c2688eca89df0bec72291551d9a3d94268c05b02f222da233c00305f621e42f0886f1269118e4ec89b90c7e25fa1ddc9d912ce173c4e54387880e0fca14dc905121e18e448542478226248a08dc3790121025655f909281230bfc01f408b85f224cc49d893911ae183c2eb408382fa4432030c2fb233a468c8d08061233d00fe181803e80f70a4c371403f86d6095402e82f905f60bdc045803f00f60e1c4f993831d663f6427a84f323ce44048f991eb032a025486a86bf23dd01ee0458319007e0be417b82fb23ce01741c3938305ce435430384ee807f0244045808313c611cc287837315220fbc25e837d08c614041b5800904aa0174085807b02362c5401f407b85ee2bd417b894b124e25344a2895511b223d41dd82470aca003403d829a88c7169c4f18547065315641fb40918116002419489f3012211cc178409185ee0bec881805d23ee3ad40ca8fdb06fa0a24048851b0612119a194c08b06d6002402e82fb05ee158c144809109f2067418c8d5d1ab6440c8fa8af51296249c4a8894d128a05f426883bb08c64ddc19445638012017417d82f708e60c648fb85cd2205022e004805d05f60bdc28b808b0ac60a242398575220614845168357223515d628b828908e615d423a837d06d6002412a805d05f6169c2e685b3086a28b462f83572482390491d923f20d21ba47fa80af11e1173617d82f70aaa3ad48fa819506ae177c53887d5128a15944aa45a788e6002417845758012017417d82f723ee148451683572471158e045836b0012017417c82fb05ee155488691e724263f9c75f81950ac6055c3cb88470b4e177c6a792150bc248422b1c2f905f607c48e640958aaa24344d9807f0b51022e12a805d05f2022c1be84e709ea13cc17390d50c0e06cc4458441111e13ac1de8519012a48a40ca8ec48a333fac0ca8e6e89d70be488c901d1bde44547d580af11de1afc88843bd85f20ef42eb8a1911b90ef617c80951f0a3fc49448fd0812b07f447c8c8b12e1022e02e83870a2e0814216847508e60dac004825500ba0bdc1ac867505e206cc01f8af5124e251446c8941001a277201fc2f70aaa064c5388357240647fc7ee9201220a) (q (ReplayFast.packedGroup 6 0x91c0b48409040a10ac0618231039a0332089c039007a00ac6a781a5063e0cbc1c88c8e819b00f402281a505f20f241dd846309da175a041c2f922923fa48878e3520ba05d426840398072018601e802b1a9e069401f82fb01b6044c12a80cd192e0e9402b855901060d8c28d83190d6e201429f8077095613a416d83810e020bd48cc8b1506620182066c03f01b60332089cd61019b00ac0d28169008a0bec1cd4083834a00ac0b4804505f601541cd4039807a00ac6a7804505f20bec01c92111c66020c49a40b39e4236a40bc8f6080730be417d92110bc2484a015c009268a00fc0d2883b03ae00e401e9257008a023c0d2816d00120c7401c83a302464d1401f883b03ae0b8c16d831b172e4f9419882051ac221ac059831f041628540b7813d082235d4119803f05f603342ff8a77026a044c32d81ff04da0d7c332863301e615b408a88510f8245b40f484db004b009446188b5005622e209ec009011e0c6c5cb8045034a00f40b6831d00720e8c09183c9268a00fc41d81d705c60b6c9f28331040a133c6b0886b01661b0c1dd870b08da070c36f826d057218dc0668abb026a044c2ac8367043e126c09e89d1134626ec487898d12b2178c155413d827a00f4022803f05f6173c286899d136e232c27a83c5084d0ae601f800906360cc401c80b31ac24d14022823385a20dc2091c2bf18ae2e9a01cc2f905f600e404781a502da082c0b78fe7239a1c84886403980120c7401c831b06620bbc9a2803f007a069417c821d081202f423383f50d2a13a441d81b30ab216fc0eb84ba8073023c0d2816d00120c6c18e93e5066200e401e804505f20bec0628cdb07623d546d382dd07e62e5c2158ee9079202bc77b4039808a00d459a886b19b60b7409185cf11a200e44924123807a232c01c891e82073cbc0d5912881b7091c059408f8012040a01ec0db011e002401e8103a68a062a01ec2f905ee45ec01f808f0092077c00480db05f60bdc01e836506ce0f4428883050246061c175807d049a094c8fd8e2722063f6c05381fd20a202bc46e408f81b600fc08e808f07b60c0411982b9064e072c11d8103048612bc1f9410381b60474119808f07b60ae41938301007e018c11d820504860cec23f83f507e629e45de819b0ab212f417185c51e16040a15cc045034a0be417b914103563d2402a82cd00a108ce047830107b600fc199833114f22ef40cd805d04de08dc171821d07ea1e2c1f980a91969023e06d804505f60ae40478319074a0c6c280839a811f0ae418c82b901b60be417d83d107560b6c17182e9075e336c06283b1021e147c23b85390a2e051407691471f663a44812908f01921db4119808e88ef011417c81ab1e5d0ebe15c803f046e0c14123840905dd0eae1e885fb26c601749a242b9823a036c02281a505f20bdc15c914103563d2402a805107a20b3628f83aa8573047406d803f05f60bdc18282cd064e0f4415c9362864f01140d282f700aa0c9a166c03f075e0c1406d82e903b617cc2f782cd081a1024203807d040a2b8c34189e4875f00fc234830503b6036c02282fb05ee0ebc2069143059a06ac3258f4a88d34dc437785f6875f0bec17b82e303b62f1c1d785f105730ae40c643af823a036c02281a5007e0bdc2fa8c11059a150c02a836300c61b9425e83af084a3b9a1eac241073744ac0d58f30825710f40958142864f0ebc79642cd85f60bdc8a191f71d6a389c881819502ea249a06dc1a501b600240b442b980fa45f206dc1a502d2069417c82fb05ee05bc024831b01b644048f3821d23de3f640f18799251e05b410592f52385036e024831b007e077c0d282fb05ee00f41b283d126c64dc42ae8185060a047498283fb0cb20d9c0f0820b040a0ea403e82eb08b2014471391031fb647ec08882c503fa0c9c049812520a100f601f804903be0be417b858f18fe4d8c2fb83b707be2bd40ce855d0ae2255445c8949129e252c4a28469007a140c1cd82cd01b5016625e8b5106c649c402c410383160bdc04a81e5130a23f446f87b9125901160228102850b00fc11d821d0cea11c42878243100a278c02a83db09c508ee25180bd06c5018e01f8180808b018c01f81a5008a0f5418f832f0722119c123823b050a20ec0c582db05c60ba40eb831d02da0ae405e83f3040a0b74215822f0c0e196a15cc03f043a091c059804505f209d422480a90d2a171c0d982b9245d0a160d2828507a9119e10e86951db10a1618f832f050910ae0a1851f264d0a160b4803f008a0e4410e824701660be434a828524610f5e06184eb01161c8c0be83ea872300fc12380b305f215540048439087e110408f8169040a189c1398c391fd23fc47f787230cce0e421eac03f048e02cc11d804505f20c1420686950d02003c1ab921e801f003c18d4361881218c43c58781109a0c5a123c40706620c12059c2470c9e0d844f183a30165091e280855907ea101c204831b065e2fe4102423b808a00fc031823b0a02091c2c78c1114f20c5a123c501043a193c2fa819b0bf609bc2e282e317121024370423b85f246420a2c1450155024601f82f9126222dc49380291d3901ee0148e9e80c70bec8ce4045807e0bec199830513e64d1467e851700ba09540048d4f023a0f44318806305d601ec1d28045249d01ee17c82fb242900fe273803f0856) (ReplayFast.packedGroup 6 0x1c8a004c4410289001e01d803f004e00249a2818b063a091c0148089147e07440c882d9000e0bbc0dc40078076000c0078049000d00ee34a8026805300fc00493450006003c0248027043a06cc18e8b97048e1b0c01480a7028a2cd400382ee8053000c17c8a8f09f225da003c009004e00fc9a2831d0006003c1978247043a1b0c17c8409017a13a410f8ac3012203440ce80071d89009e0018236804b163c2e24007807e0092001c02705ee0bec8be8003074a0c641978003074a001c02a8d6100ba009c9ea89f30089001e0018d61074a0c6402e802707ba27cc2fa80448007193c001807303ba01d2001c003000e002418e4007800600ec17d8027005605ac0db88bb125227cc0594003805200ec9a28003000e05b4975800b83220b649e9400780524d140c58003807605ac0db803b02d600a49a2803f0c9e0bec013802b117624a404680070016000c46d895d04de163c23d826a805300ec01f864f05f6009c015805d00120c540b580031a9e14847b9939d0aa6257c45d89e1127e00a46c8403b80760bec01380631c963dac327802b1da201c402d88bb00f60594047407b80760bec01380631c963dac768805b0c9e01c403d88b700ba4d14920817d223d01ee17d8e4b1ed63b4402d9249249e00ac03888bb27aa353c08c88ca80c7018c01d8027013e193c56b80710156059406b805d27aa353c0638ba300f5031e17d80c71196234445b854b0dd248ec0be911c81af059456b82fb06360c749a28331159e4f8403d80c7118e233446588d1116e158431c923e80f70bec03d8e41127a27442b089d8818f0bec06b805b1ec203740638f1481af0bec7678ecd1d923a2437480c782fa24f2055c09f0c9e01c4031803b15ae0bec013802b142a02ac4b488bb06364d144b280dd00f6016c9368ecf0c72259a04fc1b70156027a059c0b3011a016c74981791d9102ae031803b05f6009c01580090e1e1d44494896911b601ec003800d1176218c4ae407b9c8a1ba4724406385f6009c015806300f6023c04f8751036e24a445d88db000e382204fc0270c9e0c6c9a2831d00060c04137408d9bf639040bb8df080f701d412681dd030d01d6013807500f6353c02e804480f7218c18d4063844e018c03d81d302d101ee004886b0635018e52082230452089c31b803b05f6009c015803f00c601ec004839706360c749f2895f12ca22ec06383a3174e04fc1e288db026a08144b484611226133c282808d0e0e109a03dc03f05f605a449888b70372073c03d892680c729041118229044e009c0b78169020a06e496f8551039e353c031809f0d0e29dc2c78044813f02ac0b7803f05f61194476899f013e2332055c16f007e0bec332856108ca232c4ce88eb013f00a45ca406385f64662026c44b015500ee09b831d007604dc013934504de3044022c19d05f646748cd90ed23322cf45e6403b807e16441b28659073a0e8c1d44027807e036c01f8027007612f401ec32916a100ee01d8027007e0d8c257823b02460bdc085819d15ea0d9401f82f70ab20fd41828471100a148c102403b804e048c031803f05ee08ec01e803b1fca042c0ce8af509de23d201ec04507e500ee031803f004e00ec0358417024608ec06686dd00560be417b84af13c60ecc22c810b033a2bd449f894911ea255c4ac8f73009a1c2430a86ed007a0ddc45c406b8c0e0dcc25783f68077009c1e7803f0609009e0918063007e0bdc204840d0dba045c25e807d00760f441e9810b033a2bd401e894911ea22e40138eb68077045c03e803b006a0edc1f484bd00c6048c204840d0dba042c03583db07ba027a035c03f05f20bdc0ce8af5128a252447a894b129e255c22e806b09be04ec2818709268d027e01f82f7012a07944c1898b013e26242cd8eb68077045c03e84bd095e1034204812300c61b7401582f70216067457a893f1296255c9e880d71222109401d88b907be00f48c04117807e0d8c08b8409080e012c031840d00560bdc0d987d712da256c15a810504d9045e206812300c60bdc12f809501e206cc3eb811715ea2502091c03f0b1e2d4402e806305ee08740f2809503661f5c4b6410387a21bba066c40d043a01161218304807b00fc022803d0b3a16844ce403d807e26842cf89ce8073098c0f3402b807e00f401c80cd00c6048c01580618b1e279c0c680610b8500ae081802b05ee4602081c123036600ac01c80cd007a00fc17b823b0fae040a091c0cd007200ac0d2803f081a0a1418241038b2a00fc081411386720c12081c96f12ea166c2cf837b12f1033601582568153163c72f404b873e2a0a022c03f12ae14544a44039839600ae02281a505f600ac0b4803900960f5411b804b8072017401e803f048e012c1978091843a0c043c583f507e615642e185bf00c30a74054404b807e00e402e80db048e06940158169008a0be41828409062e0bbc0814039807a00ac6a781a502d200fc17c80610072091c02583050d2a1024206868106ae452490e92211fd238d488783bf02ea07f41bd89351262166c49d404b8056018401e8d4f05f2463401f8039007a00ac6a781a5063e0184197839108ce0874123816905f2044c3038609019a0fcc388831d018a0f5c0a2804b033a0344703809102f24532066c0390226181c01f803d0056353c0d2831f00c20cbc1c88467043a)))) (q (q (ReplayFast.packedGroup 6 0xc57f438180064a121bbc00314e90a06001828086e7000c96e43718006210a130c00304c10d5e0018c1c855b000c156433180060ed2197c00327d50c2e001830a848b000c122414b8006052a196c00326490c9e0018718862f000c38b431580064a2a17dc00325910be6001884885ef000c94f42f5800620fa16ec00324e50ad600185568557000c420400580060012139c003251909ae001871c84af000c3c9421f8006229a0eec00317e1075e00192a6838742a486790150386377205fc1eb1869023642b8c04807f422c046803f211242546f290b121ae000c0ba858b04e500fe0469079017e000c84a8257043e075c01f858b253e4acc0ee403f800642cc85f90d1042e106c83b8177007e2044550884083af42540ba826b0b160aac0eb82dc843f425415a8ddd1bce087c6eb42b5800642540ba826b0b160aac364929f041220d495982b127e20c7c9be42aba15202c47cd426ba166085c155820884af0ad412b82f5083609aa17ac0030b16208a135cdd902ea0b7420d849304d64fc216ed0a501623e5a15ac33304ae0ad46eb8db103e24e8c3df881705610ad62498175268a10541f3826b93f2204400c926b27623a0212bc2571bcd077615a8dd8817f41e404680bf03ba4254135800310822124935879d0f820b4410b816102ee3e6c97a90ce85a342a485789471f290ade80a9017128e3df20eec08d20f202fc84a81dd219a431c853821f8b1605dc10f41dd811a41e415c80bfa12a0adc0ee80bf21290b368578f9503fa078c30c825582de34ba0eec003212a077486690a70b1609520eec0030c06156c2bf82c3063e07746eb8db1042e245a0eec00302ea2104104821703ba273485242c3881a14b410e83050a1e3c3212bc17504ad0ade16180bf800602fc2c582b71bae378c6d8821715fd0ade001858b02ea0b3458882090f3a085c15b42cd82ea3e7405890ae817f42cc6f38fa1042e02fc2da42c384fa429c6ed80b51f31091e2ad83330b5a17b41238361060909f6199840d04fa27cc4418304857f05e409e42bb883627e215cc40d043a19d431384dc856f078c7ca42858186425a046c08d2141089e00189e8811b41e484a82b705720a1411382bf1bbe02346eb4227a1a6378c8578585044d0a1600193110afe0a1215ccc0100060ae46f18dd7042e07cc19685891bc10ae60ba82b9141a0aea15cc2b9215d0afe0ba81b7141a3e5215ccdd50572424215dc003215e378c741817500322a5c9d842b7856e425a15cc1f314050ade84a80030f7a2b7c142c84124d60a146ea415d88060572061c0c304390ad620d93f085630a1c18d42ab97824252143c41527e10a160ba93b1212109ce424879d149e3e7a12bc257216509ae2c590d1216605dc12bc0b11f41095610b89171f31094e0018724849b000c15840ab888202aa124c609212d018e031831a8467161484d408d842e08cc04642378882116c9374233a51e4cda113c175043f085c09e420982ea04f20eec21b2021075e1928ada83a3107c0e941cd8006155c3f386770bfe197432f8415061a0c441fd831f1612220418280ef0ded060e33b85ff268a07446c282df088a060c0e682eb110107565ab87e483a7082436041d193e64d1428b833302d2353c2be81d51ee60f4409082eb039f0e1418241cd8efe0b0c10041cb950e22620e1c1f3146d06ee2ff86770caa15f416c824d04a621fc32e8249186906e619981ba836f0ff40fe81e314a228c43cc863d0de5068620f821b17de1e949d641638006326442d40d18cca034209fc0c9014d04f600187a0826f181c38a82290eda198c2ad81358a261aac9ec41238006133208cc00302ea289208bc6ab111104365518b7d161d0416001832c81bb22040ff8b2e81af02bc15b40d1a4ee49ac18880c7a4ce0582061c43f087210b4206862708060812059c003152e058a055c60308b62a2a031c0630631027e0018587076a1eac424409180061282047c4a521a902360018585253d022e20a821c810705e420a8443087e403c83e8215064a1ea203fd2bb13f101ee0f888a280eb11041f9405f8a1e017a039c1f11f8d01c60d080f280c710b4177405d842a00fa022c51d0df500fe2b38160807728d4052402b8c0e0fdc2a6876c80530c946bf89bc804f000c3934007a68a27cc20a83891731000e00182f9000e1382007c65b154e198a003c0270d2a00fc0018027000e091c17c800f005200ac02e8439007618c410283050666189c14382731fda36f47d5876f1fd100ee01486b680570c74014c027007e00a42a18409017a13a40159345060a0fd42ac803b14f2066c2e2403b800e00fc013802b043a003c0018247018600a405e84e908124d14340808b060a06cc2538543043e09d417c809109d604341de817d07d61462015c029007e009c2048315060900a601f8027048e000c003800f01860be4066802900ba095421c83150dba08141e983d11a9e1a042194029807e009c066824705de001c00793e5040a0b7428f802902d205ac15d822f05d206e2014c03f004e091c9a286810006001c00780c30462118c517800305f206cc041872314d21d2488a81f521f9003e01f8027048e110400493270a3e003c9f28204801f009c01f82470006001c0049327088208749a2802b0a86102466d80bd009e087c0d981691252258c4ad88f700fe) (ReplayFast.packedGroup 6 0x89c0f9917289db383c7098bf51c0513ae7088f39099a46da273c0170036396a271c58105f1137694d837289a307cc11344cfa306133c26e84d089c3192c18244df842e4a1a201c4cf080513762678e05044e295c600918489b7133470244d1872e4602201c4031c09133e00b8e9a897712ec585917d0b9216446299311099e13447b38e6103e6005c1138da889a3006c26682530f4e2fd472444cf9e82006c70c84cd82ea105c9f344bb96164672259c0191089004e17a929b02ee0c944588012894b070c0f1446d84f61e3a056c58908d901ee056807a894305f4570447b82ea4ec2236c38d088908ce2ff82328717162c212432b88360b1a119c67719cd0236046832a82a329ac091403f807e054484a9079071641e430292e90465116610c81dc82a3054401f909520f20e2e5e0845a865f00645cc427d88da0f9a124c27d0185054601f909502a209248509079065e08ce1199090865f41e460083e10f2242447c9909f252e4cbc5284249a14242541249079212200fc119c23308b109260a88c0104920cbc84890111f26427c5358dd504320e2a197d00f210e41ec6e9841f04322d747c84249807e30040a8907921223e4c84f8a6b1baa0ff412490990a9e22c2124d34526ce0ccc20a934124ca29420a8c03f212a092419790970c124ba40a8847b2122428411990792022427c10c849b83e6041223dc60908f5054630492e902a24244119849f20f1054630492e9081a4c44047821d0cea10f421884850d5208149868b150c66280419c81eb03fe0c14171836b26ca15ec0b7823320f242740a8838d0fed11ee988840d043a19d425886a908aa11cc316432fa126092684b9095007e41e4124847b0936030c119832e893f10ec84f449b8c121ec42ad89f302ba4a64206806688f7425c23bc609046d092612492e888db4acc17b4467835e4d72232c01d00ff01fc42242878b160a1a231c1f308c3091436342878a560ad41c48817050e0c7222dd09108b310cc7c94445976a4de44224137888604da166c2cd269910ee17c879d05ee4a3c365443383e2048a212c01d004d0cbe17c879d05ee4a3c84f86cb2121027e1c6809e85a307cc10c801d07750ade93e82aa850b127c33741a384320eea063c205066a018a046c20b0209020e0fe838080db07c41c0403fa11601b40469095018e00fc83c8bc1010605dc17a929b21220f542d18f9c8107433c868858b092603547cd403f807e42540d190790c0a4ba411980828347023484c40c7807e023484c90790bfe156c2bf808382ee42441ea8f9280270aac15a80270e7220f44f58019002600442b5856d034634f45aa406da12e0a14046803f00da031c84a8bc101060cbc16890950c0e2f0415b87150886102420383f9084a1322168c2f525360b42214c1c311610cbe6ee90a902323e6a041c607210241ec83e8dd302f2020c19282ab027a20f41058524856f05dc15b40c7807e01b4142808d018d070e3ce82f8818f181c9749095018e10a40e18177086608cc19782b785ea04f494d8215056d10ce85290bd14ca404a214c6070e2a110c20383f9001e1aac2ad432fa15a375c19790aa82631e7457c40c7a0fa420c063908480db00fc142808d00da04c2166d277055504c61618675059a0872036c03f011a103438a90790c0e156c974806d0afe103484a8675043a121425886a9082a18cc98687f313de07ac0ff815705ae0b8c3ca8131036a49dc189838900ae1d3a142c08d007e42542148433218e429c14290cb1bb622c43ce8af9219110ce34a803e84eb10fc35d93e504ea2232214d07f20f6181c11b80c3201e421c2ad82150afe0e447c844258a26003a19ec19508050cbe192838d0fbd0b3621d842f067a03be2a184c8818f161419787f5071a310473d408da0f203bc84a803f011a031c5e09091213e07cc17a8dd525362d02063c08d026a031c84941cd84a62982063c6770bfe428c848909d1f26124c1c681f1259a105432f820b018e289a046c60525d208cc83c81cd059a424c7c982f7251e0bd494d82ab213e424484e81e3011a4cda166c23305ee4a3c17a929b037210945009350839b1814974907925da04d47c9823305ee4a3c84981cd041610a4848424b8afe009a077c03f01de425a09ac333037503be83c80ef049642543038bc10ab6427c1668f930e2a110c0fe81348497181c20682c316120ce410e83f709d2017a063d27724d6031c61e40efa12a1814974823320f2425c077824b059b0bdc808928f213e16e4848424b8c0a4ba411992ed0e2a110c1fd840726da1e2c35583390cc6082c17a8f93253620dc16681f1020903be3028677081a22045848b2f03fe03bc125865c88574acc9aa8892885307c4930442785c21b8c6c444259b92378c2dc8dd6882f094c3d3413587f60fe409a8416811b0e340ad808c85a706541c0400380060b4a13bc00304ed105e001866c8807000c55a43eb800613da1efc00314410f76001867087b7000c32143d780061a821eac00314490cae001832a87a7000c44d408580060212164c00305910f3e00186168793000c2fc43c5800610a21dfc0031995010e0018042833f000c0cf43bd80062ada1ddc00314450ede0018d72876b000c5ad43af800626621a3c003068d0eae0018b008753000c576439b80062d820a4c00302910e5e0018a548723)) (q (ReplayFast.packedGroup 6 0x17cc9b189f2859f11e432d415b8036136c8c140478036094c3cd83270e8e0bec947875b03e2293c04383bb03ce033c0ad8046855f0c9c935821717ea4ec41dd817703e23ff2153cfbf0a0646520fdc67711122eb432e40e18b122842019c0e11e6207ec019802f01c2462c5e986370d1245b458382c708ba0c9c3a381f910ba0e3c614919d15522a340d582a683f700bc0708bd303f50a9e02385dd0782121c15741fb864e49ac27540e1806600bc0708f2f03f60a9c30281a8854f007c1a241fb9e5e007c24a82bb1e7503860178033003627f43fc80e1071e2c1c24a81f706a20d0c1fd836b26c107261798fd081c3038450e8689010245ac8c788991af204e450e887b0f7e1e9c00d841b057612340e440e1943a1efc2c68c0125da03820fbc495155106a62bf855a834f0bcc7df4139a5da4652070d16b232a18ac8c94033805e00cc09c81a701c23d8c6d4833d1cc103860d38139005e466c74f918b06da03820d3c139034e00bc72d8f35031e3cba0d3c139005e00cc00287f9034e06a40fb81fb16563b5c58e802683f707ec76141f7a18a1e6c0fb818f000a1fe459590c50f3647849288177149e400a0fbc1f703f70ea41cb921c83ef489c27a921e83530bec95990c50f3606a40fb83cd1d8507de1e6922710b638e20d4c0050ff22cac26683971c6d069e09c802f0352069c75c41a9806600143fc8b2b099a38920d3d1ed031e481209cc139189200bc0198c0104a61efc2764139805e00cc09c82fb256606a462481f7079a300417d92b3218a1efc0d38a0f1cd618ac0f98ed307a6365a0d3d0c50f4e069c75741f7989243143df8ec71d5a18ac6008ec483533acc6008ebb141e39b209cc02f006604e40d48c491e5e125460081f703f6207c15382cf1e8e13446d742cfa18a27e4427841519c24e92153cf43141a3dba0fdcf451eda3ddc6d68417059d07de1ba83cc83533cb409cc02f00660ebc17d87a70f7e4acc1538c4905ca0f346008139034e18ac0f983dd044e05dc72741a7834e05dc1ef93b12011069e92a847b1c9904e617d92b3079a00143fc8b2b0eee04e41d7884f0f4e16548ba8a0f07323f4c0bb870507ba06a40d381f703f6184c2b68569078e1c342f343cd984610549a242e5875e1efc2c6931125da0b9426691d1246218ac91742e59c2e38ec3158e3c854f00cc8bd82fb25660ebc3df87a70b1a4bb46008231141e3f3c31581f3044e38ba118d1c9241e11ec71641c9842e2fd49d892a12746191c0b882a681b307f45984033803e006c568402f961600cc01790ec806707240198a5309822b54172802f01b23a7c0c6837d233614a40ca9033042a33bc0ba8e0881b300bc06c8032839300bc01984c114a62b54172836b1e623a7c1bf919b01c338240ca80e110b503662608a5315aa0b948b6403381b200bc5859096805f08c40e4802f0066294c56a84c1071243cc1bf837d21e214a42c0868f203108c60178e85005e07240198f11002a294c1c48591176a106c97690f6839300bc295802f0066294c56a8389079a0dfc87483a304fe14fc14489e508e64d12019c1c920f200be017803309822b541be85290a1a0dfc529838904623a8c7528e770b021a3a118c50d00662b541bf819d06fa294c1c4802f098217242c8852925da0f840ac823108a614140ca851309be107410a8b7a89bf3dfc26f903c8a2740b44e2868e8a0b45c48d985051f89143601785c900662b541bf8e9b230646042c081631c0913be0ba8cee806707242c88f93212237540ba8a59042e00ca267c9cd0f2909ce20e8a1a805f00bc13984cf15aa0dfc72d8ea30b224bb4754841b0a6a3a92267c1c91cfe09ce017827315aa0dfc26780151e6a16449768f3b0a32226479b44cf94a60e245da841b04a61e6c56a837f0b224bb48d9885b1c2509ce01781c91e0e0054002859113ae106c019d2ed214100be0e484ef0a262b541bf802f1d36151c73b8ea31d4a14346c6402f95aa0dfc1b58a53098209cc1d18547053e03d40178f371b42133c79a402f802a0c543a08033005e065402d8e0c8a8f2b542a78a5284e72bd479682731c0913be2a38ad506d60dfc74c84ef1e55153e1d1854d851209fc33945478392424228ac4351941144e7838e7f075e1e9c84e8bf518a642821dfc3251641072628980d91d0a005c0e481f904a64acc3f484bb21e20efc87945138a2a144a295c5c921d1144e29585128a7f43cc8778f1107ae43c2295c0d921e6036429290c50f4e3c445fa8c5321ed149600b801b1cad148e3378519902e1f9c20d85d28a2b172406c90e88a270364873450d82ea1432288d06f14ee41c2282c1f10c4112ee1bf818d0dde12141c48cae81b3036425d8b0b1d3d12ee25d80d90a0a3a62286c2150b0204f2282c59125da3aa456682170f8249840f88e6881c70634377848507124b1206cc0d9002e164497680e3161645b48d0850383e213fe10b83ba81c72c2c7e040d98976005c2c881f9159a0c543ba90c50f4e1e6c976917701b2275c81e84151c2605d442d81612366082c0c68fcb090a03dc96380e289fb4bb48bb44f99b7e13347fe44f794e63f0a27ac177255d13be8b881491c0513b68b691a10c56467a275d16d23422fd48ce44cf8b02058a25dc4cf0b92139c25d8591218a1e9c6ba84eb0ab618142768da109a23caa276c4ed099a) (q (ReplayFast.packedGroup 6 0x10541fd808701ea1f8481e8dcb041e2c3c817404d805e004c0c782a301120bb401f817f02ee293c81981250f2a49ac93b8a590e0a082c0d291a1009a135c8be42ed803e0f7a044c2a300ba00bc0448091054605dc1b8879f054f006473442a39d3200bc151817722d6006470182450f36216c8b88c0115d245d2108c21b22ed083601f81bf897e07e49e641ad831e01748cc418f831e06b410682a702e2004c01a808102c200640bb8d8d1cee39a419281be841b08340bb81ad031e01740178e07064a3efc04881bf899e293a0d6c08105da0a9c0bb818f002600d40b080191cd20f5405885851d523124751416182ee0f7412981ed03de1e6c3d3884f15b2054c3828161037e08440d687b506790bb60c782a7005e3a748bd817700ba004c0178fbf01220f7c0588721002e465410581b7007d0a9e0c7805d005e46347e181f1054e0b3600c8ea0854f089c70542a380ba45ba106c05d005e46320b9ca9d004d04d65358104826736043df40c78872031a068c0f5042a4e64596405d81a204cc9d58415279a12fc009802f02e619d409a820d054605d40fc82a7042a017452c838d1f8d0a9e7bf8c3702310a8e7078589059908367dd8e0322ea45cc0ba81e318764d3209ac13522d507e63f084f10a5105ce099802f02ba45a4106917a82e30d1c1a4413382e200bc8c5813300323a7a0b8c1f900260344017817102e508fe20a814282e304d401a80cb010205c411f80191cd23a942c48118847f009c113858900e505c63448db718f205c42bf92ed1c26056c26d41359f7e381c0f88119140604d20b9c08103f2004c06880cb005e1a240ac8173041a27cc9a283a10a2e08fc15182a714d628dc11382af803239da153c3330376300422884730a410a8e199812516ca12b418487e109e20c1211fcdb718f2383c2c48170841b3ef470281f102ea280c106815482e73efc703917b02ea4d1420a817314a2464a118c339040908363ce84de83f345b40c7c3991d320064129879b1c0605d442d8fbb031e45c20f3c12516cd06de2258bdc831f163460092ed22ea06dc8bb417183e20bd417b810525364a3c108820d149e055c0f3817108d90346017803f01a2063c0178231003e02b40fc87bd13fe46ba118d16b1f7e07c470380b7044d063e068802f02ba00fc8bd801f1426460a068c0d1005e00fc8c5801f0267284c8ce40d181a200bc01f818f047e125400f823103f20aec3fc89ff026646e430284cc8463007c4528005218a10543d387bf268a137c31b862b046108fe017803f031e007c11f81f90ff227fc0998c01235d08fe017803f031e0344452841518024d1457a8402831f0344017803f005e02dc01780270afe4bb41534173a62215fc7df81191c0d04e619982ec826b15fc09c40d1805e00fc1cc8495003e3a6406891690576063c07dc4fd0b1a45c2068c9f3071222744224091a31a3efc3cf90308067005474e4013882e00bc019803f012204d406880131e6205cc79993ab14ca3bcc22182ae80273cbc07d877d1e66004c6d040fb8d12136c0ad80fa81a304d40488417005e00cc01f80d11e5e08fc1a58f31275610541668f36847f1df407d41739e6205cc79c40fb842e1a240eb82f9027a0414395817103de498c1518265010232e411f40d1805e00cc79780d10696056417c82b50f3a1f9c79d8f37071a30f46d0831f02ea06ec07d434b8afe4bb479d40d18d12136c0ad841b042e0aac06882b682b70d341a592c4826b04d40488417005e056c79d8f33189205dc3ee83d51dc5056e20b8135012218dc0ad4135805e105c0488f2f09da3cb427a821502b23cec09a877309363ce227acef303723cea276cee3042e29640ba8da089b7085c12984ff0f4e1efc0f793b124c64a840b88027054609942c481ad0f6e1f2a266d2e9235d08fe3e3823e82e710349e6409182e6105c00e89eb0f4e136c266809125d9133670984cd237113ae26891bc89bf461c30292e913fe460226dd3b117ea05d47074173882e00bc0198173002a00bc74e417384a61e9c002817303e60be42bf92ed09b64c4491944dba76205d4703448d805e3efa0b9c2530f7e1a241c083dd24c2079c0b98171042209ec1328d211a4a1f2223dc1111a8d111600e8a3922e1105e1cc8f2b079b00741e3c89d004d0ea654e8424873300bc8b54375953a0be21a8c3fb28010d0e24a801f02830e340a0433d954a1f42172c01f142504ce1c68b26808f0e4c2c49328806700bc019804702663cbc00f80ad1e6d04ce0238033005e0d0c796817501960cf401d8133003e094c3cd87a706a2293c129879b02ea078c7a282e506c310fc10e43519dba3b944fb8eea82673ba477b8f570f3e3cfa01dc60924de110425883f50076050ca0382d902650d0e0238033005e36946cd8da302ba207c34a80b11b5d0cf60ae8f2c85cb3d1c7a18ef502ee105c9d642af9e56056e7998ee302fe3cea023c2e502b6006c0198609000a1fa419e82af071e2ff499f8445082a16241fa83fb008e3ff41928dc0855f006c157834302ea13341a883df200e1a547f0435184a61e6c52784f88687006c1578e0b07be36ec34a8dc4867b380c00d84cd22e5056e0ad803305ca0e3c00d860903521112172c01b005e0b94266919085cb00bc703415b806600bc0ad815d8f7a18241f6833302ba1034203806706c2) (ReplayFast.packedGroup 6 0x44ca1f4c017004d0eae16c8700873b005473f439b84ea465211ecfbf03ea464a0b9c695246d036e00a8026809b48d41c88ff2802703441f980d107360344009804d047a4652009c01301a3140406d803b86360c741d1827e80270eac31b80d102e618dc0268013232e161c02680c307d20be43e0916b23264d648184013809a004c9d593cd081200ec3d78a3f021e0b045964173807e05cc00d804d0d12100a0b9c04d232e182401f801b25d205ca11ac39d0469100e5e2802687e7013479743df84a61e6c3df8a810d890f3e0bf8fec875701348c843a98b0e3cf21cdc04d21d50e0e2198f7e86c32a74198c4331f7d0bf60f8803885db10541f942db880a15e215fc1f10036098c0e64013802644a2135c39b258609aa005d2eb001605aa151c1f521c5093e7d181f31f6d08f6303843f07da087452093e5063a08f400741dd84c6077211bc263043d084613181d682c343bc048c2bf1bd501360b08091006a3c440b082a3012200d400e84770c1201349748a39203d013601a804d042a27ac3d390ef26f637aa0d4c383060903162c4858b237502ce2c9855a8157162c8e0409181220d840558f2b05da02ae05980911e22058405586030352031477f821704123672062c161042a082408281f11b3502ce048860303521092048c695066202440b08159067e03140598c6505f21cac2128f471e863c4c6268ef48167084405983a8818b110411b93e5105e4c9c2ac80c50762336c03a851f25960294127822d05ae0b6c3708c6b05fa16fa1d4c33f174a10921ccc58b21f108461d482110b163dc47bc8a651e310cc61f6839902c20eac198833f07562e940b084251dfe3bf477781f3140636721d5c161075631942128f471e26086c1048da28757058419f80b30756162c66943ab84220582059c215003a02cc1d590f303e6319c01343a99dfe3bf47778f01042e07cc2c58104842308541ef409182c208441d483cf0c0e08dc2019043208e41140488ef48807058419f862905ea4a6c2128ef91dfa16bc77743cf8752084419f83cf07d311049f29327076214e428f8008879f0cfc31484251df23bfc77a8efd1df63bbc78086670d7e0f3a198d0471dea4134825839303560cc21d4c3a904220e6481643a987da08440b083a9042e0fa40b083a9042e10942c2858b24b50ea61d4833f0a66100c78b83911dbd100e0b082f704124a3c99b8dac87d30e6477f43a982c210942c2858b24b244840f98a331ca1084634a81610752085410843a9867e18a421283df1e55068e00c801d1cb5000e0b68169041605bc001416182c2068c15180c307523cac1d4860925d211121d4c60907524ba43ed83e887531824974833f075108f628e83b0834705840d1823d1e550f6e37483da87d33ce421d8f10847b3cf42c5823d1e210f7e0828f3903e63c421d0c4331f15068e176816113d60e840d143d798ca009a1d0c603071706a415a42ed98ca10920d1c9eb0f7e1e6c00e80270b1646fc0d186c521f1068e0f981f51f5905860b0827503463c6a01dc441275600ea0d1c1610c12068c00e80270b0a4ba486f41a383460a8c06141a3854605840d1860905da007400289ff25d244f2176c01d05da458c0f983d31bfd0bb600e860913d60b2401387bf10e215fc8af81f324f24cdc99693a104be0fec35e86b31002082c9e68c0f2595068e00e90dd2276456c0d19159180228e48ab41a3803a07cc0d18477204d058634a82ed088205841c5858b21ca3ca489f801d043a38048b281f307a50e2e0b082ed08820be43ce84251e3a3c3c10e8d9f11623c92176c38b07ae0cf4176438ba0560e2c77842ed87420ad410c89eb020a0bb478743d7a2ce0e2c79343a19e3a0e2c89f4399866620ba19ac33509390d361bf80a886971034313406186fe01821a4c2231511081e1038680813b0de404e4347880e18c2083c539020d0ba600f8c62804b0dfc012423b86fa08ea16ac3e90db5016616a805885a30ff42a2413b827627ea063c603031e32a421680c682c30a8c17480c3067e0b44220831d0636058401f801f22de43bc23191a885a345bc06186951e6643bc81a91ab05a246a2174c2a32259019e033852126c60ba4341433d8b1616248b042ed83e23b82151c33f07da034214dc4990535091e23191be847b10cc771420f8492156c03382470b2508363c084a70c75058622086bb0826002428f8160840f1a0c9bf93d6835b07c4503418f894e43520b0c207094e02f2068d34513e610e466d8bb707620f440668066814f11fc0a3409187260f5a044c3a10d6d01ee2c490f280bb1f9493b876514f90136873803580ba00bc01a918d009a00d402e807b059a02b48d3404d806a0a8c02e807b0c12022425f917f1f8649bc166804c811301ec304803505460174017803f003e094c3cd8fc303e213fc8bf8cd71682393a03dc0350359013617d8765062e1d5c9e683fb275610540f884ff010e0344829820f20e500d601a804d091900d61518013006a00bc0488081011201ec1064089809a02247bf4091809a063c7e0407b803e0582026c089054600bc02682ed0c1202440bb817f03e22964105807b082a08f42218b0f1c7901ee1fa80a707f601ea048c2a300ba00bc04842ed805e063c8c5804d809a0a8c0bb8a4f0f361d740bf81f10112004c01783df003e00fc25f93ab279a))))) (q (q (q (ReplayFast.packedGroup 6 0x9de12c80c5054e009a13ac01d04ed096613a825903160aa407083fd05464d1420a80c306190a8e06182a2855309640b0827504b2062c07082a906664d144f98415071209dc2bf85892622457a154c1f1054615fc1e9931122b10a8e1ea817d225909d67d7825984ea096214dd2c3077509d60f880e102461bc42bf8589103221cc98891b707fa4d6c9968415268a469a12cc275054e118c153934513e60e2420a833301c2096413bc30d06a2284213acfc3031603840be827503e610ec2e586f10e5215fc12f881910a221cc10593a5274205ac975831f0d7a064418d831905b2105499e8aac84eb0a9c01382598afe4c447e4425587c60d441a9418b84aa36dc07081f11bee062c37883fd103221cc1f1932d082a4d1470542559b6e07c41ea810502de082c0b58df6849f124c232424984324caa10dc01f218906de00c8d8c8317162c2858e111802385207cc2a902d1038600490ed0012003c070912b001238240ba80f9162e3f040f880b10e4228dc8d0820b036e40ca07cc5eb044d02fe0f883d2801f0024876833f007e003c004801f067e44ac70484d1006a05d48cf80f9234607945e8800505f612641318895251e1a7459c92a100721af40c580bf2341003e007833f007e002400f81d782623f020b9c245076d04c60f8846081c300248768009185202f2063c13115e502f62198fc081230ff404840b783e24e8a053c4331cd102963788872812307d413b40758012315418e8053025209e2026c2630bf9008e1c980e080271dd416e400fa1da0026007844100263584011821b00124252011c00f0882004c4ef80a70635002610d8023001e110410e93450012475c87e91d323a2473c70b8fd10b0e05f42524009801e032c0048441268a087410d8023014a0244026821b00461a549118e3d00ea445a052c00f00260444220821b00460c7418d86bb05de013c17f80b7232e05b405e8263041612145734075a46248cc0b9858708510136026808d00ea161c1e7921e80eb3fcc0bf9224809b085c02681d68013003c22080a50012050c9ed80748123003c22093450046031c048823d85ea0bdc94d928f007208d6872915d11563802048c00f08820874048421b8026003c0118441018a0c7435d838905de120405e81470435030e2c49130804711dc007c02307da004c011843f06364b8c575860704ea2af423e80c3001d086e24282e91089003e00783ab0d0d0846129879b259d083e2b785c6841b46540eec0191d51058600c8e8c82130424078415d85f21cac10d93ad04aa0ada068c6bf03ea4e82063c33d2296161c8a7404d84c60132031c3d722d5008e011823501a2031c03140d182ba0924031c0130e5e018a048c24f03e20a8a031c08906664d144f98347060a0964031408d873243aa02cc2832325008e0119173011a01641c2837104190236011917301a20b948484023811a02441c280c300b2008c0b091b923222004062820e82c30dc40bc8215080a05848d591bd0852384a0bcd03b206a40642148dca8123008c04880d1237242748c8813d23760314108413d806a43ca048c0d1004602441f98179027a07720bcc23d202104f61f9813d231a46b484c8263053504f61f9821708b204f40bb8b0d007d02460118035012243dc00985c9042e05e4818903b0b120f6a0bcc0350026172487585890809024600985c918022a74048903d214205e48d54091806a43bc10b8090804702340118059033f067c898438580264eac9e68089068d067e8948e8d21b2006451e4023811a44c40469023011a004c89a8219004644cc1cd85c9070a44a2011d1352116008c894801f033e0e5c131912f180244da1edc3911efd0dc6009857f06e10e6e1ed9136870b16241c88fae86e30fcc1d28b44841f0aac013926b003236349bd8ea082f34654709801f02f20dc2011c60300260e946b084390046128c205836309e62c520eed0a1238208540ee4207943e00fa046c01301a21aec044808d02ba081a046c08d22e6023481c808d018603448c891b9236e083c56f87bd0189083e10c810503e643ca046c013041e034435d8089011a081e199934513e6081c0318347018e0c1412cc38500cd0236046820f01a20fcc106d16b0daa3a62046c20f0186004c04486bb011a0964808820d0ab228fc3d781a5035e31740cc839b206a0fae81e903f07d640da12cc20f018603441f9801301121aec12c820d0ab228fc3d781af18ba0664204839b81762b942e0425981a2023401f42358e5e004c1d284911ac208d42ac843904b10c2e6f68db903c6387a063c0c70025083e0468b0b0c12004c35d8089041a00fa046c0d1011a083c11ec3f3206240b481e903f04c61ba424c83bc811b0344107860902ba4ba40618a9d205a40d47bf9037207607d4046420f819608f412483f3041e47048bb91bd04c6093487b420f819608f4103824907e6083c8b58af722f245bc8ba84990cce211495d830a841f032c11e824907e6086422c82f704c64a3c8df92f51f99081e00986bb0492081c199934513e6083c6c2806313ca0fbc1c280bc847b08f4172d16b15ee284a11ec15d0c124ba4061823d05ca0e6a11eca9d04320414013801f0479102620290f7235646cc535808c880b086417c81050f8229ac7d292f521e9100e8bb84331f950fce2c48bc487b7161c896913507b6) (ReplayFast.packedGroup 6 0xc6213fd0e9074a0c64101827f06c50dc625e802a85db0cec182410b8842042a0e3c1c705d90d5e2928a7b1cf507560ea934c86a7063431186ee86a3086453f434f8d1a10aa1a4c58101b50ca633d85768637124c25943138a8214e426143018dde078403081030765072e00a81ca85df17fc33c87a285db2ca423d8a5e85b3005c00242b1892e098c5dd42a98a1e130c2a0844c8547156c064860a85170b7c06e425998a21f8414892ad04d907e621084c4807b12f4092830903f200f212aca53009e087a11fc3951769087e56a84c1061107ee092939b17b900a601490f283eb110c3b640ff8c0e211407f8bb483a7181c11484430a4d072e02d8c2d064d00a601490eb0b121b5474240f780323a12021c5290a86222c0f34029a1e6439c02180f7005201240c0c37f0301012611e837f0dde0634030810313c601f4182833b00922b3c0b440f79f4a010c2c7802921da038c87b8a7721ea312487c830707fa2ee483c86ef03c201841c4810325821c6c1d98415203208a45ee40439f4a43c42c090e703ea43d407b82ed0192010a026c26304b1010e87680291aea43e46f58fa5060e01340219019083a042c87b8a7706920372085c21903a5010e87680291bd635d487c8e85060e4d9c02180d11e2243dc04b82a920f103262a4833b0cfe279204bc125019205140e583a70899010e1ca801500862ed40888415083622b487b404da1da00a46ba90f91d0a3e941fd840f0822013483c810b203230ac408876310ea025a085d0ed1bd63a141839367280e042c788804b039704940a382032666028a085c3fb072a010c9608111047d025e8768deb21f202bc20e80971572082c11990f681ef439c8788fa503ea43d42c090ef0bc203dc876810b21f2164453b82d921ed042e87690ef21e200a41588deb064a0ab40e5816f123a406207bce851f4a0cbc11d9079021603dc0fd8b0b21f107ee301840d0d12098c0f2828b11262ac42428a790a5907d67428581043e07d41ab825f056a1d6c42587e703f643b458590f9161a1afc83c861b097a0fec194825483f70ff406a8087254a121407a80f120f10346114823280bb063403084ab020611a40cd82e30dc20092014d0d900ba16540148c83047a0a8a014d0f521ce43cc017827700520dfc87c83071f4a07d406890ed24d22ee41fe901920f21bbc0c681e100c20e24255810325820ecc18d820481a30dfc2c78b5120f200e43df83b51d09017687890e721b243cc017827721f23e9406890f5069e43b402e9079161a125c22f8e8480bb439c86c90f3005e09dc0148fa521f243c406890f5069e43b417790f703760c7c0fd8f1100ba0c0480c405d842a218420e805c86030ce453b81250602079c584835f25de03b20fdc5ff072a06ac61e81fb0fc61b9c5f042ef842e106c17786c11e2221ec43e88750fce1d9c39585310626498c5628389034a30fc80c434f805e10343018e85065e41e458683c9068312141fb432f897a19d2068c6bf03ea0d5c082884b042a085c30d8237203243dc1fd871521d900a6877802f21f23e9406890ed065e3a141a090f5005241e4586825880530dfc377818d03c200a41c4839f090a12ac1758b29259a08141829019082a0d1e23f89de8683035419ec48503190cbe87790f10bc20dcc41a83bf1bd508de1fe8b1881a33e9401790f901a2163c1bf823d16a243d411b907881a33e94877802f21f243c4145884b01a243d4176c603081a0fdc25e82ec81a3034435f81f5072243dc30d821507f61c5480c431b824a0cec20a814306090bbe1ca81ab09890bb674283e920f10b961ca93be85630ac487b42d9a1f2164429142b1a1e643b420d83c50fce4cc46f5423d86fe08ec11e42a9892e005c15d42a3a1da43c407190f6850f0dfc0c681e1098e15042a1865900c909de87c858721e5096624b83c884ab12f45a28b5107120d041768312847b03343774235872a006c45440299e220e540d580291bd508262c7804b166e0d920eec3250f8505fe01380191d4202c400c82a7018e3a92058c4331b6d02ae0008035016202ac058817f01c207740c5c00510321fe4199934513e610541c482548163000401a818b0b161624729817501623f320c5c001042e05fc01a80e1031605d49d88a59004e1e9c00c8817268a10549f88e7483170384000821702fe00d401380190315057620f815c83174d1420a8d99159636520bfc001006a05fc2c591c10b1600d410b818b02ea1c847e6418b806a38520bfc17f0002009c00c818b02ea0f54739418b9c9e05dc1ea8dc482ff000410b82090002382c0bf8db68003000489a8001031616248dc418b886600047e5413997d22062000c001268a27cc28b8389082a0ccc12c818b01c209dc11a833d0272124c9f88b9901aa204c00c8b4b0fea3a54044834f05d6500209cc0e1268a10544f98389046a3a5c00c824920560ccc19f813904ea2d4c01f8f29090a04940fc8aee846b3ee41978e66800309dc12c818b01c200040f88287067a07c419f82b505f208f41ea8105102e1e7401f817d0416086411a8f23204e2c0c9f84287803a0f4c143915c800309dc12c818b067a038415a82ab0e7a205c41e8fb927e2106420f87371f6a4fc420a84d509260ac418e831f071215b42b5800109b20f0c604427784b20a8c13b41d184320742151c0c50865)) (q (ReplayFast.packedGroup 6 0x444093904705264762093c1270051046e04b83b51a3e015c014811b04621564110804b06be2e9c42980ed1112198c027820b02d205bc8b981278e421ca40f99004812f015c8c180970b1e156c305858f06fe048432582ec81330e2496291b8812f015c014919d013245cc08d80972371046e1288120812f15fc09384330406025c10c8f88821f10ec21990048133026403c40c187f60a2a049c4331f7901de693834680af030402b809318f6024403b8a770fae017457a825680ef01dc0608093021e0894377410f98f6024457a82f90f3a054c8bf817d1c09030602b80930122048419d8251031a0dfc242830507f6103c23c87d705e205bc3e9917c80f304940769367076a0c74090855b06b20cec12884e10c15015e048809322fa046c63d834900ae347c0878203045606bc2c78af5033a156417c879d02a6055c0b781eb0fae05ac111877f01820744242929103220fec977807883a30d8c148837905de0a2202bc0910126046c1a4858f15ea156463d81270f5e015c0d881af04da080407e8c27090a300c0e880bd238907460488c7b03230be4948879d07f6055c31987d68237024c2c78af5033a026408d83a7073e0d7c09380ed1a3e08c40278701089e05a44448cdf0fae06cc5bc8b730b9e2d6208dc11b1a3e088208dc2030b1e015c0d8811b032247da08dc58f15ea137404887b10b1e15640a98157023605bc3eb836302d612ac213822e832338a490491c71fbe41540e89206813304949b380ed06be0c72049c09900ee0244090809303221bbc02e8a77044906465a1819106510a8e207830483232d0c090809103220e241128a770d1e40b421d83a0844b28fc3d781b1009e01c20c8c36906ca121417f8303168614e42ad8055034a06bc38982b5044a205c15983e702d614f420a819104b6120a049c5390ab60cec128818d06fe0c141fd840f1cbe11e416a860b023a0bc431b8d1f02de1c04330820b029e014408882a317aa024c17c879d03c63f02049c5111c8e3fec8ed81f101250a8e0c6848506a60f9440b8bab0569094611882a2824304841d3804b05122e2a090c20305120d9204cc0770242094468f8099021f0e7c1af835b01da013c4c382e304da03c408784f10a82019204cc57f01320ca6048830d9f8210cc8b6409980ee024404c848504e715fc15a881707ce1074816857f070508ae68f89ed02da282c115409980ee15fc2c7812104a2347c10187010ab20244076836302222194144837900aa306c10582230a120a4417781b3026a45c404c841d207e41243968937208502661558763061a026482483fd1f0109462c785590afe024451f81270f5e06940d881af04da080461380fd090a300c112919b05f22cf43ce815302ae05bc399862f02d5089615a881727fe0f9c8d5841d07d504862c785590afe01dc04881211a3e0b7c118822107120e9c1af8ba7089e03b444486630222013c105822b02de08948b6857f0269089613982f9026a1e7439681548443163c11882030e0208841b184ab044908c62a4867b06762792112d40d040a222419c925e8443163c17f8329051104862c7857f00ee02443d881270406015c09081b123362cf417c879d0236054c1b1816f095605ac117825105e208c42be412786be03b4093804f04d1048603b87b10b1e15fc048820305f21e740908433012e082c0b5816f1f8a4abc73441218afe0be43ce82b5102e163c8b8811b06c612141f393ff083a412a08dc58f01220bfc1449365019215ec0b792af0df2055204bc57f056a205c2c78433026a03241448363090a0f9c20e873080ef0d2409280ed095612dc24283b503f60884112831d012e01c41c4839f06b20b8c03b8051034a05940908acf01762d0c1ab82ab10ae176c2ee811b0a950d5e15a881725220f9c1fd841513be11fc18241218ab60cec2bd82f10242182a1a4c12501da0d7c3b5831d876a079c2a4809680af4bfc02b43098b0e428a159c2230c9a195c3a94293883a35c2148c29315a5015602a838702d103b607980ed05220acc136407184da01c2164c1450592131a029c05700a6217c1b142c98a760e9c9e342a98552130c29c8146828b14dc2a0844d02890b060448333268a09fe4f2847325e109e618c864f05fe2c6c2d941df863a080c13c409180520d24009c09100260b24788410790ce077c635401381220e14009810704fe43ac6ba803b06ae009c2c0825321e243d48778271189243da01dca5309822b541d1803b0bd20c242a682c1147d041e0488385020e004a13fd0eb005e4362083c333063243ac327839900ce314c290810725e1024687383850026172413f83b71f4a16247428019031643bc1df90f11892300487b809121e90efe3698e84876f172487543b5824a08a4456876b086d0eae0148348802700a40098349801243a2009c01321cd09fe070910c802743b413f90f920f23e9413184970b0e004c0728e8484ff439c1c2827f04ee038487c849301ee01fa13fc27f069243aa033c64f268a019c4f94349805243a41cc8e851e220d24878439b8732193c199934513e614841d18101020e11441028289030612ac182922d053d0e66109818d089209ba080c64f268a019e08081b90d16084c03343918c9e0c7418c8435088e0bfc58d8204870b00a4874427fa1d600a413f84ab096e43a41d2864f1486) (q (ReplayFast.packedGroup 6 0x1bc42c48819237250447e3410fa37a2e1c753841b021d04e636786010b1a119c09c816d02d606c40c282670f664eba09cc6cf0c02362413392d4824f04740078c49023a00a40099195024e003a099c55b034e2e12093c58d0d123efc0f8855b170a2a4ca084121897207ea08ec02900260d8454e8433056a0a9c122410f8032333a009c01322da004c8be801301d2043c007818d06fe1bbc60084c107123f0474f919f212e005c4548ca706ed046e012819b13cd043e8ce8fc110ee10ca085c091220d004e007859125da004a04cce051f7a2bcc8bf40138216004c0078d750236043c8b489c905f20bdc15a875f256602647dd83fd03fa50449528eb081330264757410f823635d42c8815110da043c0f986f11032047456691b2823b160456494112371043e08d8d750b221a242ad91b10b022e1a085c00f0b224bb4009800f021642446ba811b021e127a08dc59125d206341bf81e10d4e1214254852f004a279c104819303360cec18283fb08f20f9440782f0821f42742c0909a8217095402a40138052004c88340f980fe0cc2022c045277a1bf2076d16d01c2462a074c02922050396632916a8183161c8bc405580aa049407c409b859a463203fc0c5178901560b68269057a03e2026cd1f08ce0b7c4408200801f01fc7e0804d00fe01548ce8091212e468c8b6800f05fa462c947824104c2466a02ac04d00fe45b4070918b074a358413c805480ff0304026809b1f7e3f340628493054e01fa060c04d013603048b5917918ca124c03f80dd80323a62060c04d0136015c0f880c1018a05fc9a2841501ba2a4c9f840dd9d56006409840c1978a10ca04dc04d074a0c646b08415092215fc17f8363090a09f202bc09121e501561d281df074a0e42026c05522fa015402690e923123ef48bd916909263a6c02b803f012a0bf453180e480af013402a917b00ae43a47de91691d3600640f883b5205e38141e9808522fe0fec1fe82df01ba461202bc05522fa01548c4804d22f6124c7de90e922d2015c01f809505fa1efc3bc80e51d35015e02a9169230e01348bd8fbd1d36381402b8019049240ba02ac04d00aa00fc04d90ed23163f048d1916d003e04cc17e409b80aa013401f80290136125c074801f018205047e340c184361efc17e8ad922e5026e8cb83432375015601480ed009a01541da802901821074074809b18e64fc47e3813922e503a65e28fbf086645aa060d031174a40fc81c8493071a12cc73b409ba3760e3451480191d550156026805700aa46848ce8fc1234645b4704810b2065015604d841d018203a42498c731c1e3f1c8dc917304320152074d1bb238245e41c681c6818346448ca91971f7e0d448b5409ba06240f481f88592071015e092804d028a0aa42944055883a2d1a026c04d070a31ec7de843322d1013601480ed0052015402b80c1009a45cc7e38433013601c2026c0e90b0e1b2494d845b01360134087916f1c06336474c410f892e0b7444882f704c605441de869d0bfe0d3a074cfcd22f210cc04d8b42818300a402a805701d245cc8dd8fc7213a07c45dc84cb018246da074c02900aa015c074857f0b0e2d0c1848a771f9a45e48df81f11d560cf459840e985ee4acc03c845b092e34241fd828b02a245d45558fba80f33f342199178809b45c4751909b236a01347e2405580ae01548be918318f6462484991870dd2125c04a83bc80ab01545ea8057212e0fa474f405580aa015c03c809b8b1e0a1a03cc02900f203a204cc0171b0101e602b8055168600a42018b43005202641b9929b00ee2b748d691791f9a2bcc70a4077a13242447c98af31ba9015604d917d00f2026c63d846700ae01540c681e106fe1bbc24284c7071213a427289e7004a0c142ef8199052a15bc2b99187180e05a403b81a5083e0f9c40888570bb6460a02ac09b00f20e1457a9181230e460c63d902f06e61e2420f929b090a054c0b7805480f3026c02b850700f21bf40ce8af503ca02548c38b8323061ba48c4409b80ae026a07ec005002e3aaa04dc4670136163c0c681e106fe156c263860b09d213944f38025060a06642b786a481db2f54186409b8052026c074c071012e45ca04dc02916860c345a1802908062d0c014841b013209841b992b325360f9c242805502de4abc73f8e9905623aaa02ac16b02d2082c02a8f7326ae0ada04cd09b22e20ac48da40798b1e06340f0837f098e0b2427484e508d6279c182857302d101de7c180d520ad01c659f91ae80bb0b6c2bd405586c60bfc02a8c1b0135015e02b918300f201c42c7807714ee017203bc0710b1e01e40f0837f0dde017409082a300ee0892038c05722e6015c014919d00e20ed404c848501d23f1c0f886f110320f9c555841d20e903a6038805700520264242919d076a09cc53b4099876a03b404c80e902420da41b3804f06060bfc0b682b30ab503a62bf810e813329dc2bf809788663f1a038c0570052467403c80cb033a025c22982250f5e28fc9de826d035e01c407e820101d212146018c2722e646e404c8afb27fd02668dc841b235e4ffc54a92b316de2e4c5428b7f05ee07c434881c0812f015c8ce812501da1dac2428099063901e602b9183012e347c02b811b0b1e320c03c818d03c20dfc0308121090a1c0408e833b0cf60c142be82d502de1984105814f00a2) (ReplayFast.packedGroup 6 0x3e4a005c0030016041c0168ea300e2036a016c58f06fe09bc4f3861f0151002e001800b014e160c644400b802a065400581310422016c0a48245062a0e04524836f0f361efc42a874125b207b40f781530b4a00b40b7817b02d605a410581a503d2010415280cf0275002e0ca800b04164a1c6db403b86fe2b52011c00901c23d52005c00b02d9000e01d9169007601248b580091e5645b48b9889d0726000c1999345082a09d2001ce99113a45cc00e8e0321ce45bc083817d15c245c4600858d189245d48bb800300460dac05d40499e5600248b680791aea45cc74c916f22ea0054024839701f501268628271004d00ee02b803b00923cb47de8a1722f5012600480ed02b201dc7718fbf00020074624846325c2062c024407780120564042934513e6145c03b8f2f0002060c20083b0810b056403b8f2f000205fc62487dc80ef04c400e8032807700ec7968e9b002a35d42319184807701e401d807700ab3c1c02a8ee280ef01e401d8591262201dc4e984631f9101e632780090b22156c199934513e60404302839904fd01de629803b0b220d541c483a300ee15341b385150f0d01de51f81a500aa39fc0e58dd480ab139c098404982b200040bf8c490afe161453b91b0805700ac009800f00922c2c74c917322d6162400c80548093003c009802b00923a6400c8c6500ab01dc8b94049805601248b880551d310126007804922d501560158fbb001e004c03c801722d6424425e8054810745ac197909080f301e40ca8595001e004c0e9802b0c0e360404183810f3607ac957816f02d645ac0ce917504460cbc20692b51532179203cc02b21cd01de1c680fe80d7330c10e40558c0e2b8c3b683f714b6047c1cf83628057003c01580291616015401f806b003e003c6c0879b0f7e02b41e58fc680d7004c007802b161600a402a803f0c0e3efc0f892e901723a74169918e80ab004c0158029001e181c974800f16162a749e6840d02a1012e0f88084805700ac19f807f0052012c1c680968097003c00980ff08660a9a015c02901f200a4009800f1a3e00ac038800f004e0be421981510f3a39a4197804b002e01da015c6070b1e00ac25184af04121c042a4842f059e01aa022c1c3259d004e0078013008a01543de8ade80ab0cfc103800f00124eac9e681bf08de115428b82028027004c007800922d2011419f801301ca081c02a8013008a01e48bb9173205a0e3421081f92586075203cc013008a037412c84850026042c0224055a2f2004e02280c50026003c004809300aa0114009800f067e01e499c86030012034c10e840d0cea143c22a847108e60c142d8862c80ab003c02280c50026002402a811d00f30314219807914d63f1c04f8fca808b003c02287bd008a02ac8b5800f0012011405580f9010d034e33a821d0a1e103421880d305720d2c09282050b2e06a2069c40d0c06119c9b3850704021b64319862d052a0a3414b80d305860bfc10740d3824a03aa055c00f161602aa059cbab207102ae024800e811303048b94075a37e161c8db4045801e01d40228009010e0dd43ce918f1f7e29cc74e4045801e2c2c0449171001e022403882dd056a0aac44887e710ea45e48bb91730d7e1ba434c869b090a097c022909101be009a022d17722f245cc374800922d2011401e80f101e640b408a81290842034c62793fd0c820c7c22a916f0cca15244f24089801e00241c281f300e2048a03ac0752326003c004808922ea003c585807108663f22050c263213d02260149108810f00a48804075810e022402a807522d5022602a8075153a0be43ce918f1f7e07c45598e9c810f015487580759616003a038cb4300e1015602a800f0c0602ca02ac00f0096180c2ad8053881a180c33a821d06ba2c5418292b9053211c417086850b31012e301855b081a032411d804b009e0d8c02983f10a360a22027c35d0226278a009c3ab001f0154007804f189201d402b800f002617240278c01015622748bb91750ca20be401f875f1f7607f41fe80d5158e021c242902d01ea1f8203ac00f009e312402b800f002617240278c01232a45ac8c981f30de220644398fbf07fa4d6c9968415268a4632027c04f00ab004c00785c901d9013e007801300ae1724050804f22d645bc8b98e9922e21284701404f8026013c050805708ce0ccc9a289f303064d8c2bd841502de3eec5289174809f004c0278089014245cc009800f0b9245ac54e82dd0ca2303401f8055034a4f0c03a838922de2bf48b840a1801e004c02b85c9153a04240bf80a08213004c044800f00ae043c5758a41040a347c2e48a9d08ce0b7c1008109007e02e40b94109895a099c084410f8026056400080a1801e004c2e48360809f0224233833313e6148416093630af6096c0508165009e22ba050c08902d24aa40b693452562194c0288055014103a624282d0817b2e142ad4043854e3efa009c04322da010c0748013233a462c2c480bc8087010c08780dd078d043e021801322d5042e0a091728087010c009917b0216043c8c1411d88764612087c5890125010e009800f023a049c0218c49007e007c24a8141057646e2021c11d001e3124093811d0052004c087800f180229ac0b880430b1246e48db8fc702b60bca021c10502f2082c0908042821f003c2c686890272156c535810f0876)))) (q (q (ReplayFast.packedGroup 6 0xb2008c00700220002010c0151d51004601880151d3e005401080b1006e004475283950d1e034473b4011802a0ad43f3873d00223a8201bc015056a1f9c75282e51d5100c601380218042005474f80150afe29dc7558ea90b06038c751402183ae0c9c93b82fb256600142bf8acd14ee47042c184bb23650036000800700060034010802d8066009a008c17d064a004401b8c3c804335d4003400d801a15fc344860d01790036529857f09824edc18383b30a3e087a003c021000200b4001800d000e07cc00e80cb050a27ac1c083dd0776162c3df8081038a08e41639279082a09ec15093ab0061001e000802d001a001c00e804113d601643374041815a46da016c007000200b40039192801b0034010c0071e723cbc23180191cb500360108001000e000c00681f3019600b400e89eb07020f741dd87bf038a08e493c82a104f60204212858b006335143c7402d9d3a00546c08a6c801b1a240f980cb005a0034624858d0d123a748c59195002a04ca006c68903e6032c006802d803a27ac1c083dd07761efc43881c5047249e413d82a1010209943e38a9b0fa100360f98e9d001a463a010c001000e00848cf9193237e3a9c02c838f0635008670880211892467c8c9832b237900868d88ea702920db48c940078006000418380070b560c040d9819d00421b344108a6f16ee3ce479a86bf1e790086001800700020c1c2d5830100820084751801508c500860f985ab001a3aac2c1843a800f001c0008307000600b401883011e6a0004001802d060e00c418080071e7207cc2448f3d0d7e067472d8821070229bc2d48b7700424ea40378a08800f00041838003005a00c4180800723360004001802d00620c1c1808007233e07cc59d819d1d3e2cf402d8a6f14122ddc9d4806e800f00041838003005a00c4180804503e6001c751801508c1001e0228001000600b400081f3001a00c475580071cd101160008307000600b40188301008346c47538015032a29ac1c040318b22130456a818d06fa00c479c8f311e6a396c41081f30f060dec0ab825f0f3a1ae456686051e7500c6260818d15aa0dac020919b1d3e467c59e803103e62bc2020c4c1031a2b541b58a53071201140f980411d4600540e583bb07ba06941058166808313040c68ad506d6164434481490082226428c8048808b3a9c0a491b0805b36840168e09008a011c5a680268097055c0ca8d8c808f38542c18047000a00546ca40478fd2206425d8e0c808b01145f18027056a00543f388170976364a022c899169a3602016c4c1031a38446d08e0d1b1a07cc006c01505a5000e0169091005a3cac0168001008a000c8b5804722da0d0c4fe87e900f1000e01680450002380c8ba800d22da000c8b9400da2d607dc025857f25da3192001c001143a1e6c00d8307072a08d40de830f0366000c509831f239e3f440fe81e302de00342be85531499000e4fe87f90036474c00180ad23c9012e00d89fd0fd2206402591d5141e3f52025cb1f0391011e0259172808b00b4022916d003645cc58580c1004d011600089fd10321fa400d90c522e6226425d9170805b0154000802d007e011402382810ff2006c036801b009630040394047808a00040168046810b2f443374047807e0a043fc801b008e01b6036800302623f32036d197057e3efa023c2810fd201b40238079a33a07dc03bcb1f0afe29dc8dc40478102183400d82fb0eb60a043fc8235047e0d0c245804708ba0f04695848f090e1f647e0881b03e20ffc9528e9e80db01b48c84045800200b4022803e80db1a2400d80270afe16248c592ed02664652016c077005a01e411e8f93073a27bc036407980ee000484f81f30d8e0e746c04077805a0004022801b047a012c039cfc71d4a07c440e83808097006c045823e80933aac9768ea8808346bc0a48ea4805b00040168041009200047c981f1213a0e7418383d3077608fc84c820b0f2235d411990a0809300b4020909f073a118a020c045008201cc50e87bf007235d48dd4045943a1efc3cd8a6b0d89010600d8395061e01040228fc1057e35d48d14045872a28743df82810fd2006c1728a291aea01140f88fc31f9603447bf4045877600e410591ad04664702020c01b14d61182016cdd5003604c46db402387f6012a005c32502fa0ab2001c38f0311000602b800100063cb2003c1f1014a08da001c0011d3600040018015048a0f148c140038002000c8c4400180023cac00080090006001c00580e522d6093c8b6400b80160004004934513e6019c1cd8415071240b41359090801700040048003001603b40018001000e002c072824f22d5002e083802d1d3200548b9839722e1001e000800322f100060018001001601040118f3d1e5e068c003404180163cf40208f2e80173cdc0048f311b420024327800b06664d14033839913ca105423992f10306194c0b5816f1dc6294479c400b820e00b43a68f3310420112000c009000605640058049268a27cc20a838901da01dc000801d1732060c12340779c0e3efc74e81f1002a0a6c0e540498016000c0ac8049000200740bf84630afe29dc02c40499d3a00541ef40418b1605fa005c0090006193c0058333268a27cc033839b0732279420a83a3025e11cc228828903060c140d98457245a079453586f10f5a206484b909f26b6) (ReplayFast.packedGroup 6 0x16e001842480b3000c034405580060aaa028d29b008f000c17a403780060ad2017c03706fe1bbc03083d1012d009e0018256804b00040018027011a2c2c5a58f1e8047009c001c0250006162401180092305008e0078022804b00ac011c003067e00940614003800602f40118003018a000c0158c7a804702a4001c047005e0094028800300e202ac892902321b209bc0118fae80a300948938051064e001493b8819004a01c40c084bb2255011e012912900a200940234051804a2f9a023ce8d002e033c845402fa25200960178035015a0094017c09100f609dc0179112804b000c01280350165009602380ab015e00940ba857f22da068444b917714ee45d2023ca4b0155009601280ab02ea00d4001857f14b2293c05a82150f324a3c81f903d174a0bf41b89010804b00d4044400d814a449a001c003001a01fc001808d01850036001800d001e04dc0094003800601c4012808b18f500960128003001a01c42bf830706fe1bbc04b83d10a860274030840d01250096001800d00e202ac2bf837f031a022c297827718f6011c049800f0cb213a40e78be7004a0c7c0ba8193139a2c8a023c071031a0dfc2bf9339047601f44f18061060a004619d805a800701c40018181001d000e5858003001a01c40128071031a00bc03886cf226644ac84584851d1a027c06c8fae800700bc585800303b6003c86c912b005e01c42bf837f008e3ebc058913280070664147829d05c20b5c0388b0b001e061c00884b509520154104854927e606d4028800300e215fc62482c5045a1acc1d6860104ba15f2001c00300e10156585802f001a003c038808700aa000c25484b51aea1a2c6248337066a081202ac057001e064c0178071015615fc129879b259e44b46248c810d66180402e85bb0bda025a008c18d00e1003606080cf00b2015c05580cb001a064c0088be702ea4d443ca879b24d6057c1d7805480b3015c06080cb001a064c0388be701a2082c54f8bdd00b211d40968c7a80b302ac02b800d03264d443ca927701a2082c02c8b2481a313bc05540cf807601c2060c057019e02ac0ba800d03264d443ca926b02be06943cd8253006603040ec931a819f030c065c00f00eb074c009400d801a15fc03a808d01864bb4009407580fe00360068071015615fc02b803b0dde0dfc0c681e116a2170c05684ab001e2f541e881f101622f9c1028a3300ea082c1d682a2801b0034044802f0b56003c89240c3818644a2060cc3f17f64c6a038ca9d00e20304062cb0b001d030654e8071005e2b0489740bd8012003a010c0211e7502ee75e80091da102e61bf8407060902c60c6837f01d102ae055808d0c9102b67e385871f9902ae0558df7001e2c2c32440ab8156162470740ab9bee02a60078009005645ea036c06d01ee0d12046c03500ad01b62c4813d00da00642c58eaa80db01b4054858b011a448c0f882271ca902362c5857f067e29dc046828309a23852054c57f0b163eb48068a77035a089c6e3406d8b1643e427f833f03e201b2053c01f0b0a1d12052d0e9006a462204fc09121c1025e1b38c2106c9024e3f783668117193c01b81e105d609ba043c14d1e0a005473e40858fce205c25d40318cea0874206803102b206ec58483390dae017a041cfa721f637b480d80d721fd020638a844303ea04ac0a1812527b101e61d78ee280ef14a42a0814680e70abc818404188860102037c215065901b67e6858b1f7d0106301804107f101ae0f383d918a901a6019802680c72fcc779405b80062ef417186e080b3069426b40559d4a06ac72d404981720ba484a4033834600cc79740418bfe01a2003c041000d011e2c68c70808b0584894404180360e72015c02b0001004e0098000801f003c000403784de084c1a6934508d2000c1718e58805b3cb46d0810d1e65000e4f38103023500060008003005100461d48f36801b22748b5400789ce3c1a001c0071e560004003800d0006010460080468007003400380030196020c0008007001a00448b583070b1e078437783b3013a040c30f89e6802300340038001005a0114008402d939245b401389c9006d0036006802d000e0004023cc6505090036016800d000600044f893aa805b000c0068001000e0c1c0168041060201140314041800e00040208045802a3a62020c9c90e9500b62d5916a801b001c1e6800700060004183800d005a0c048b5402d807645aa006c00722da001c8b8800d0002001c016917922e61e145af8415083610741929177205a45bc1149367046204fa016ce191c36387429a84e3083610743ce8e211b9a24740b7830a801b001c000916d22e245ac8b985350836314c8bb4007801a001c3b981a3004d001e003802d000600341978f2e805b00347718007001a00040208f37086615fc53b802c8083001c0068d751e5d00b62c3874d1ebe3dac0718f7a801b001c000800d005a00761c7801d00d500b6003800d000600b400040318cee180c3168881257100b6301832f1d3a00546c0838a8023092c53b400d8002001c00180cb001a0cfc4f58011010a00741939277163e009c2bf858b14ee4702008c081003a0c543fa838f0d1200447048d2b005a211499484d3233a00741939277269a2c1c27d832306422ec2016c57f2621004600e8027003a284c193927700ed00360068011178a)) (q (ReplayFast.packedGroup 6 0x248b681f1001a01a4704401f8002003c0068e6901263f1200bc001001e003474c8e03012645c2008c0791cd100360118045002200dc00b800d225e009404580850015005e00b908a803700040f385430a76130c2944015805e015495992770975004e0008147062601da008c001225500362ca80512249002e000800f224e43a47028175007645a2004cfc10003002400a802900160004036400b801201ac00a91248013002c0068009003d0036009800b8012449c005802b0035002e00d800921d200348c18011230200c438a800b04c20fec8c2884b00c9002e0fa84430016010408b8a7680170024005916922fe00c4023929b006601d48934033801243a45828fbc805700248c3803d21d1002e014803f0056002c0198177002200048db91b10bc2022479c803922e9002e005913102ee01347e3400b8022014c02d800b225d016e0bb8011009a011c1658fc480a73a340bb804d1cd1002e0058df6807f00a4023929b000246a400891a509ee3a8201ec00900c23ef201dca05007d007e0e98052802301ac02b80090022449c00080091c0a3ef401e9184802301bc00f806b00ae00043de801100ba29ac04f80730b1e0dfc5a8805f000e016c0e684d1014200ea039cfbf003b025c703401180220072037c06b00ae0004037401f80d6015c000801f00df4494036cfbb1c0645d401ec1750099007e01e8011003d01ae004801303a600ac029c05322d100f6015803c802b00ac00a803d80d600c4746807100460b64022803d211501ae00a8039805200d4018800114d600e401e805f00d305d401f405f80be3754523807c807300c401a808100d2017c01c8e1280d3000402d820d09d5016e0ba80b5141a016a013ce691b1a02d475440158052009c00a805d9b4205d40008f39009a3b8a00ac029004e00045358069008e005494d815502ea3632013c0290056009c015801c806300c40158052803f002400f917a80a700248748053006300c403582150002017402b403b9a1a4702018c03121b2009e0088a67004e07cc019403180760024893800921d201ac10a80311f7900ee0cf806b0002085402e803a80d701ac01590232032372c04b8f7e80d70024817406583e62f6a030c2170061017e0008e1080b700047e44053801202747de404d979e011a01fcc31008d005e00b8e8c807743ac03690e68073085c03d4033800244ca018c1f100fd009604680250076067a00ec01d225100966248012803f346c011401d813e3c6a00dc00922d10006000801f22d6000400e836b003e19d4027848500c1000600e836b003e087420a8603081a000400d8025008a010c0398215005a43ac52e8e06805b03dc52581b6804b0d04030912920623efc0378e068037007400f821d00361a24301843d086219d41738423099201ac02c4001803e1034004802b002600040268fbd004a43a200ec01f081a002400e802b00260004026838522d23ef4012d17f22f638140639182803b0874206830508e20c7c33a850f090a007c20a801b0c0600240128455003a0ce402f84e9031e4c0c319803f009229140f581ff05ae08b40518111005a00e413180e6805b1f0c8b4401d843a19d4287840d060a11c4004802508aa007c20a801b0d12180c1a581970572201462a8057006245ac8b4801d005900c6004840d00ae007c0198305063e087420a805a804b08742068305063e19d400f84150c06002438a8025031e017c19c8053009e00c404191691c0604348b7405380a60e1402d80430dfe1dec039405b800a0c5c3f4929b06220262029c04500a6449c6fb810d2259014e6f490dd03ba436a027c0dd22d5009610e840d060a11c433a850f003e006c34484c9004a13a4584401f843a105400d86890c061034004823d04760cbc99c804f0cea0c1406684850a1e007c18f880500a61c5439d800705f61f0c04a808722d1013e99c8603081a0d741fb40318f8644e2012c01b0d121034004867501de019200fc23d0192009200dc40d0036007c0188013000200241f0804d00563f9488591f32406472c71880bb003202fa018d339065e08ec018801f0c06103433a83f506ba12bc1af8001060a201439d4031803e103438a8012804b10340279338803f00c489b801b8062006c00f805b0049006e00f8025077210349e690950036008a00fcb0b180210349e68603001219d41fa808f007e121425880a90486201439d8715002644a400f89f5228a3a3c7d880a721b502a6585840d060a023c60088290cea221c9e684b10e761c54009836b090a44a40248060806300240188035070900c60ac8009001a01c43e0803122f202a487c872b0f3a05d49d88edb10b6052c92d8019047a48da054cdc71caa02dc6fa40318062103438a800501fa1cfc05680ab01523f5a056ced521a200641979224815702ac6e38df50f3e3742055c72b0f3a4dec10a8f8f15e64082054c40d0e2a388c8268aaf23bd029629b84e5053d014653380511b0e055a008c1810021007e00f8b4e8007000c0ae409f80060a1204ec0030865025e00181188127000c0b1409180060f52044c0030ea9021e001889280ff000c082407d80060932030c0030e3d00be00182f68023163c11e802f047a163c1bf823b0a5e07840308205002202e203dc003093501c600182f8802f005c011406980060d1202ec0030269) (q (ReplayFast.packedGroup 3 0x5dc038879d0012293c0278004801301c400180430009001e0008003001e003401a80230136001c7558019232d001e000800f0006013c0068043003a00040078003009e00340218049000e00d40048019092600b40138e770372006c009800b071232ca003c0590007000c0058009002a0004007800d003e005c0f8800700e2025c3ce804a800f0004007800d003e005c04b8e0c8007000c0088241000e007a008c001001e003401a808b000600dc00880078002003c00686ff0122005a001c0010c9e003c00680090666019c6a58023000e018c001802113e64d142f485b3060a13c4052401f803e36da004c001001e) (ReplayFast.packedGroup 0 0x570002000c007800d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35646 : (runProg 6 (evenMask 217) (s35646,get4 s35646 0) p35646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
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
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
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
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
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
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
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
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h66 h67 h74 h85 h89 h98 h114 h115 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35646 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3675,(R Z7282 u74 74),(R u1 Z13 1)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4799,Z7784,(R (R Z1355 u82 82) u89 89)⟩,⟨(R Z2158 u34 34),Z5738,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u113 Z2924 113),(R Z6817 u68 68),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3859,(R Z7405 u82 82),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1530 32),Z5091,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2287 112),(R Z6008 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3099,(R (R Z6935 u70 70) u89 89),Z3099,Z3099⟩⟩,⟨⟨Z692,Z4155,(R Z7531 u82 82),Z692⟩,⟨(R u98 (R u66 Z1753 66) 98),Z5262,(R u98 (R u66 Z1753 66) 98),(R u98 (R u66 Z1753 66) 98)⟩,⟨(R u48 Z2405 48),(R (R Z6360 u82 82) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R Z3261 u119 119),Z7067,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z1015,Z4511,(R (R Z7655 u21 21) u85 85),Z1015⟩,⟨Z1958,Z5459,Z1958,Z1958⟩,⟨(R u49 Z2682 49),Z6670,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3455,(R (R Z7177 u74 74) u89 89),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z251,Z3716,(R Z7319 u82 82),Z251⟩,⟨Z1394,Z4906,Z7805,Z1394⟩,⟨Z2209,Z5784,Z2209,Z2209⟩,⟨Z2979,(R (R Z6837 u68 68) u89 89),Z2979,Z2979⟩⟩,⟨⟨Z557,Z3878,(R (R Z7432 u21 21) u85 85),Z557⟩,⟨(R u32 Z1573 32),Z5133,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2319,(R Z6080 u70 70),Z2319,Z2319⟩,⟨Z3132,(R (R (R Z6976 u21 21) u70 70) u85 85),Z3132,Z3132⟩⟩,⟨⟨Z748,Z4243,(R Z7560 u82 82),Z748⟩,⟨Z1825,Z5314,Z1825,Z1825⟩,⟨(R u112 Z2437 112),(R (R Z6461 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3323,Z7100,Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z4615,(R (R Z7671 u21 21) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨Z2010,Z5531,Z2010,Z2010⟩,⟨Z2754,(R (R (R Z6736 u21 21) u68 68) u85 85),Z2754,Z2754⟩,⟨Z3500,(R Z7201 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3767,(R Z7345 u89 89),(R Z321 u3 3)⟩,⟨(R u32 Z1425 32),Z4953,Z7822,(R u32 Z1425 32)⟩,⟨Z2230,Z5832,Z2230,Z2230⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6863 u68 68),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4011,Z7461,(R (R Z612 u68 68) u74 74)⟩,⟨(R u96 Z1606 96),Z5178,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2341,Z6162,Z2341,Z2341⟩,⟨Z3175,(R Z7010 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4319,Z7597,(R u112 (R u96 Z813 96) 112)⟩,⟨Z1873,Z5372,Z1873,Z1873⟩,⟨(R u112 Z2477 112),(R (R Z6488 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3375,(R Z7121 u89 89),Z3375,Z3375⟩⟩,⟨⟨(R u32 Z1209 32),Z4699,(R (R Z7687 u21 21) u85 85),(R u32 Z1209 32)⟩,⟨(R u48 Z2041 48),Z5597,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2782 u114 114),(R (R (R Z6760 u68 68) u74 74) u119 119),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3561,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z366,Z3827,(R Z7373 u119 119),Z366⟩,⟨Z1482,Z5061,Z1482,Z1482⟩,⟨(R u48 Z2249 48),(R Z5887 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3050 u115 115),(R Z6894 u70 70),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z639 u9 9),Z4083,(R (R Z7497 u82 82) u119 119),(R Z639 u9 9)⟩,⟨(R u96 Z1648 96),Z5214,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2363 48),Z6272,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3207,(R Z7040 u74 74),Z3207,Z3207⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4391,(R Z7629 u119 119),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1918 u97 97),Z5429,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2646,Z6582,Z2646,Z2646⟩,⟨Z3422,Z7152,Z3422,Z3422⟩⟩,⟨⟨(R u96 Z1247 96),Z4737,(R (R Z7723 u89 89) u119 119),(R u96 Z1247 96)⟩,⟨Z2083,Z5681,Z2083,Z2083⟩,⟨Z2841,(R (R Z6789 u68 68) u119 119),Z2841,Z2841⟩,⟨Z3644,(R (R Z7261 u74 74) u119 119),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3683,(R Z7290 u74 74),Z159⟩,⟨(R (R Z1359 u74 74) u82 82),Z4811,Z7790,(R (R Z1359 u74 74) u82 82)⟩,⟨(R u98 Z2167 98),Z5745,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u113 Z2936 113),(R (R (R Z6822 u21 21) u68 68) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z512,Z3863,(R Z7409 u82 82),Z512⟩,⟨(R u32 Z1534 32),Z5100,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2305,(R Z6026 u68 68),Z2305,Z2305⟩,⟨Z3105,(R (R Z6952 u70 70) u82 82),Z3105,Z3105⟩⟩,⟨⟨Z707,Z4175,(R Z7536 u82 82),Z707⟩,⟨Z1770,Z5266,Z1770,Z1770⟩,⟨(R u48 Z2409 48),(R Z6392 u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7073,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z1037 u82 82),Z4539,(R (R Z7659 u21 21) u85 85),(R Z1037 u82 82)⟩,⟨Z1977,Z5477,Z1977,Z1977⟩,⟨(R u49 Z2693 49),Z6704,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3462,(R (R Z7184 u74 74) u119 119),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z263,Z3735,(R Z7328 u119 119),Z263⟩,⟨Z1406,Z4912,Z7809,Z1406⟩,⟨Z2214,Z5807,Z2214,Z2214⟩,⟨Z2988,(R Z6851 u68 68),Z2988,Z2988⟩⟩,⟨⟨(R Z563 u67 67),Z3882,(R Z7438 u89 89),(R Z563 u67 67)⟩,⟨(R u32 Z1578 32),Z5140,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2329,(R Z6092 u70 70),Z2329,Z2329⟩,⟨Z3139,(R (R (R Z6980 u21 21) u70 70) u85 85),Z3139,Z3139⟩⟩,⟨⟨Z765,Z4259,(R (R Z7570 u21 21) u85 85),Z765⟩,⟨(R Z1840 u34 34),Z5323,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u48 Z2461 48),(R (R Z6466 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3327,Z7106,Z3327,Z3327⟩⟩,⟨⟨Z1165,Z4639,(R (R Z7675 u21 21) u85 85),Z1165⟩,⟨Z2021,Z5543,Z2021,Z2021⟩,⟨(R Z2759 u50 50),(R Z6741 u68 68),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3506,(R (R Z7206 u74 74) u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z334,Z3774,(R Z7350 u89 89),Z334⟩,⟨(R u32 Z1432 32),Z4969,Z7826,(R u32 Z1432 32)⟩,⟨Z2234,Z5849,Z2234,Z2234⟩,⟨Z3026,(R Z6867 u68 68),Z3026,Z3026⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z4031,(R Z7470 u119 119),(R (R Z617 u68 68) u74 74)⟩,⟨(R u32 Z1629 32),Z5184,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2345,(R (R (R Z6188 u21 21) u74 74) u85 85),Z2345,Z2345⟩,⟨Z3181,(R Z7016 u70 70),Z3181,Z3181⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4335,Z7606,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1886,Z5393,Z1886,Z1886⟩,⟨(R u112 Z2481 112),(R Z6502 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3385,Z7137,Z3385,Z3385⟩⟩,⟨⟨(R u32 Z1218 32),Z4709,(R Z7702 u89 89),(R u32 Z1218 32)⟩,⟨(R u48 Z2048 48),Z5624,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2789,(R Z6764 u68 68),Z2789,Z2789⟩,⟨Z3591,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z377,Z3831,Z7377,Z377⟩,⟨Z1508,Z5065,Z1508,Z1508⟩,⟨(R u48 Z2259 48),(R (R Z5955 u68 68) u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3055,(R (R (R (R Z6905 u21 21) u70 70) u74 74) u85 85),Z3055,Z3055⟩⟩,⟨⟨Z648,Z4103,(R (R (R Z7503 u21 21) u82 82) u85 85),Z648⟩,⟨(R u96 Z1652 96),Z5230,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2377 112),Z6290,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3222,(R Z7045 u74 74),Z3222,Z3222⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4419,(R (R (R Z7634 u21 21) u85 85) u89 89),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5434,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6602,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3430,Z7156,Z3430,Z3430⟩⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z4754,Z7770,(R (R Z1280 u9 9) u57 57)⟩,⟨Z2110,Z5704,Z2110,Z2110⟩,⟨Z2865,(R (R Z6793 u68 68) u82 82),Z2865,Z2865⟩,⟨Z3651,(R Z7266 u74 74),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3699,(R (R Z7295 u21 21) u85 85),(R (R Z164 u2 2) u3 3)⟩,⟨Z1371,Z4817,Z7797,Z1371⟩,⟨(R u98 Z2179 98),Z5750,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2959,(R (R (R Z6826 u21 21) u68 68) u85 85),Z2959,Z2959⟩⟩,⟨⟨Z531,Z3869,(R (R (R Z7423 u21 21) u85 85) u89 89),Z531⟩,⟨(R u96 Z1548 96),Z5107,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2311,(R Z6042 u70 70),Z2311,Z2311⟩,⟨Z3114,(R Z6963 u70 70),Z3114,Z3114⟩⟩,⟨⟨Z724,Z4195,(R Z7541 u82 82),Z724⟩,⟨(R (R Z1789 u3 3) u51 51),Z5280,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2429 112),(R (R Z6402 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7083 u21 21) u82 82) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z4575,(R (R (R Z7663 u21 21) u85 85) u119 119),(R (R Z1041 u68 68) u82 82)⟩,⟨Z1992,Z5492,Z1992,Z1992⟩,⟨(R u113 Z2724 113),(R (R Z6724 u68 68) u70 70),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3467,(R (R Z7188 u74 74) u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3758,(R (R Z7335 u21 21) u85 85),(R Z270 u2 2)⟩,⟨(R Z1410 u89 89),Z4924,(R Z7813 u119 119),(R Z1410 u89 89)⟩,⟨Z2219,Z5814,Z2219,Z2219⟩,⟨(R Z2996 u114 114),(R Z6855 u68 68),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z568,Z3886,(R Z7442 u89 89),Z568⟩,⟨(R u32 Z1582 32),Z5144,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2333,Z6106,Z2333,Z2333⟩,⟨Z3152,(R (R Z6990 u70 70) u89 89),Z3152,Z3152⟩⟩,⟨⟨Z773,Z4279,(R (R (R Z7574 u21 21) u85 85) u119 119),Z773⟩,⟨(R u98 Z1846 98),Z5345,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u48 Z2467 48),(R (R Z6472 u21 21) u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3335,(R (R Z7111 u21 21) u85 85),Z3335,Z3335⟩⟩,⟨⟨Z1191,Z4663,(R (R Z7679 u21 21) u85 85),Z1191⟩,⟨(R Z2027 u119 119),Z5557,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2768,(R (R Z6749 u68 68) u74 74),Z2768,Z2768⟩,⟨Z3528,(R Z7218 u74 74),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3800,Z7363,(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1446 96),Z5001,(R Z7833 u119 119),(R u96 Z1446 96)⟩,⟨Z2238,Z5864,Z2238,Z2238⟩,⟨Z3032,(R Z6877 u68 68),Z3032,Z3032⟩⟩,⟨⟨Z622,Z4047,Z7478,Z622⟩,⟨(R u32 Z1638 32),Z5192,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2349 48),(R Z6214 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3191,(R Z7021 u70 70),Z3191,Z3191⟩⟩,⟨⟨(R Z905 u50 50),Z4351,Z7612,(R Z905 u50 50)⟩,⟨Z1893,Z5411,Z1893,Z1893⟩,⟨(R u112 Z2485 112),(R Z6526 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3395,Z7142,Z3395,Z3395⟩⟩,⟨⟨(R u96 Z1232 96),Z4719,(R (R Z7708 u89 89) u119 119),(R u96 Z1232 96)⟩,⟨(R u112 Z2064 112),Z5646,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2797,(R Z6778 u68 68),Z2797,Z2797⟩,⟨Z3614,(R (R Z7240 u74 74) u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),Z3848,Z7381,(R (R Z401 u68 68) u70 70)⟩,⟨(R Z1516 u85 85),Z5069,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2273 112),(R (R Z5964 u68 68) u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3075,(R (R Z6914 u70 70) u74 74),Z3075,Z3075⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4119,(R (R (R Z7507 u21 21) u82 82) u85 85),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1656 96),Z5241,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2387 112),Z6314,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3228,Z7055,Z3228,Z3228⟩⟩,⟨⟨Z990,Z4443,(R (R (R Z7638 u21 21) u85 85) u89 89),Z990⟩,⟨(R Z1945 u34 34),Z5438,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2672,Z6624,Z2672,Z2672⟩,⟨Z3437,Z7162,Z3437,Z3437⟩⟩,⟨⟨Z1315,Z4763,Z7774,Z1315⟩,⟨(R Z2130 u97 97),Z5713,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2882,(R (R Z6799 u68 68) u82 82),Z2882,Z2882⟩,⟨Z3660,(R Z7270 u74 74),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z3706,(R (R (R Z7308 u21 21) u82 82) u85 85),(R u1 Z201 1)⟩,⟨Z1376,Z4868,Z7801,Z1376⟩,⟨Z2201,Z5764,Z2201,Z2201⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6832 u68 68) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3874,(R (R Z7428 u21 21) u85 85),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),Z5120,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2315,(R Z6066 u70 70),Z2315,Z2315⟩,⟨(R Z3126 u57 57),(R (R (R (R Z6971 u21 21) u70 70) u85 85) u89 89),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z738,Z4219,(R Z7545 u82 82),Z738⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5303,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2433 112),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3319,(R Z7094 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z4601,(R (R Z7667 u21 21) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨Z1998,Z5503,Z1998,Z1998⟩,⟨Z2737,(R (R Z6730 u68 68) u70 70),Z2737,Z2737⟩,⟨Z3493,(R Z7195 u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z308,Z3762,(R (R (R Z7339 u21 21) u85 85) u119 119),Z308⟩,⟨(R u32 Z1418 32),Z4938,Z7818,(R u32 Z1418 32)⟩,⟨Z2226,Z5825,Z2226,Z2226⟩,⟨Z3005,(R (R Z6859 u68 68) u119 119),Z3005,Z3005⟩⟩,⟨⟨Z587,Z3991,Z7455,Z587⟩,⟨(R u96 Z1602 96),Z5152,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2337,(R (R Z6123 u21 21) u85 85),Z2337,Z2337⟩,⟨Z3156,(R (R Z7005 u70 70) u119 119),Z3156,Z3156⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4303,(R Z7579 u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 Z1856 98),Z5368,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u112 Z2473 112),(R (R (R Z6480 u21 21) u85 85) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3352,(R (R Z7115 u21 21) u85 85),Z3352,Z3352⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z4683,(R (R (R Z7683 u21 21) u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2032 48),Z5579,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2775,(R (R (R Z6753 u68 68) u74 74) u89 89),Z2775,Z2775⟩,⟨Z3553,(R Z7226 u74 74),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z353,Z3821,Z7369,Z353⟩,⟨(R u96 Z1456 96),Z5057,Z7847,(R u96 Z1456 96)⟩,⟨Z2242,Z5870,Z2242,Z2242⟩,⟨Z3044,(R Z6888 u70 70),Z3044,Z3044⟩⟩,⟨⟨Z632,Z4063,(R (R (R Z7489 u21 21) u82 82) u85 85),Z632⟩,⟨(R u96 Z1644 96),Z5203,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2359 48),(R (R Z6246 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3202,(R (R Z7033 u70 70) u119 119),Z3202,Z3202⟩⟩,⟨⟨Z936,Z4367,Z7620,Z936⟩,⟨Z1899,Z5418,Z1899,Z1899⟩,⟨(R u113 Z2515 113),Z6572,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3413,Z7147,Z3413,Z3413⟩⟩,⟨⟨(R u96 Z1241 96),Z4727,(R (R Z7714 u89 89) u119 119),(R u96 Z1241 96)⟩,⟨(R u112 Z2071 112),Z5658,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2809 u51 51),(R Z6784 u68 68),(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3618,(R Z7257 u74 74),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z471,Z3855,(R (R (R Z7399 u21 21) u82 82) u85 85),Z471⟩,⟨(R u32 Z1520 32),Z5075,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2280 112),(R (R (R Z5983 u21 21) u68 68) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3081,(R Z6924 u70 70),Z3081,Z3081⟩⟩,⟨⟨Z677,Z4139,(R (R (R Z7511 u21 21) u82 82) u85 85),Z677⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5258,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2401,(R (R (R Z6353 u21 21) u82 82) u85 85),Z2401,Z2401⟩,⟨Z3236,Z7062,Z3236,Z3236⟩⟩,⟨⟨Z999,Z4463,(R (R (R Z7642 u21 21) u85 85) u89 89),Z999⟩,⟨(R u98 Z1951 98),Z5442,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2676 u114 114) u115 115),Z6644,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3447,Z7171,Z3447,Z3447⟩⟩,⟨⟨Z1324,Z4775,(R Z7778 u119 119),Z1324⟩,⟨(R (R Z2135 u73 73) u97 97),Z5729,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R Z2890 u119 119),(R (R Z6807 u68 68) u89 89),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3670,(R (R Z7274 u74 74) u119 119),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R (R Z7283 u74 74) u119 119),(R u1 Z14 1)⟩,⟨(R (R Z1356 u74 74) u89 89),Z4800,Z7786,(R (R Z1356 u74 74) u89 89)⟩,⟨Z2159,Z5741,Z2159,Z2159⟩,⟨(R u113 Z2927 113),(R (R (R (R Z6818 u21 21) u68 68) u85 85) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3860,(R Z7406 u82 82),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1531 32),Z5095,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2292,(R (R Z6014 u68 68) u119 119),Z2292,Z2292⟩,⟨Z3101,(R Z6943 u70 70),Z3101,Z3101⟩⟩,⟨⟨Z694,Z4163,(R Z7532 u82 82),Z694⟩,⟨(R u98 (R u66 Z1756 66) 98),Z5263,(R u98 (R u66 Z1756 66) 98),(R u98 (R u66 Z1756 66) 98)⟩,⟨(R u48 Z2406 48),(R Z6370 u82 82),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R Z3262 u119 119),(R Z7068 u82 82),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z1022,Z4519,(R (R (R Z7656 u21 21) u85 85) u119 119),Z1022⟩,⟨(R u98 Z1962 98),Z5463,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u49 Z2686 49),(R Z6676 u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3456,(R Z7179 u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z256,Z3719,(R (R Z7320 u21 21) u85 85),Z256⟩,⟨Z1395,Z4908,Z7806,Z1395⟩,⟨Z2210,Z5785,Z2210,Z2210⟩,⟨Z2982,(R (R Z6838 u68 68) u89 89),Z2982,Z2982⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3879,(R (R Z7433 u21 21) u85 85),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1574 32),Z5137,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2326,(R Z6082 u70 70),Z2326,Z2326⟩,⟨Z3133,(R (R (R Z6977 u21 21) u70 70) u85 85),Z3133,Z3133⟩⟩,⟨⟨Z749,Z4247,(R Z7566 u82 82),Z749⟩,⟨Z1827,Z5317,Z1827,Z1827⟩,⟨(R u48 Z2456 48),(R (R Z6462 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3324,Z7101,Z3324,Z3324⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z4619,(R (R Z7672 u21 21) u85 85),(R (R Z1147 u70 70) u82 82)⟩,⟨Z2014,Z5537,Z2014,Z2014⟩,⟨(R Z2755 u50 50),(R (R Z6737 u68 68) u89 89),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3501,(R (R Z7202 u74 74) u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3769,(R Z7347 u89 89),(R Z322 u3 3)⟩,⟨(R u32 Z1426 32),Z4957,(R Z7823 u119 119),(R u32 Z1426 32)⟩,⟨Z2231,Z5833,Z2231,Z2231⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6864 u68 68),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z4015,Z7462,(R (R Z613 u68 68) u74 74)⟩,⟨(R u96 Z1607 96),Z5181,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2342,(R Z6174 u74 74),Z2342,Z2342⟩,⟨Z3176,(R (R Z7012 u70 70) u119 119),Z3176,Z3176⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4327,Z7598,(R u112 (R u96 Z819 96) 112)⟩,⟨Z1879,Z5374,Z1879,Z1879⟩,⟨(R u112 Z2478 112),(R (R Z6490 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3378,(R Z7122 u89 89),Z3378,Z3378⟩⟩,⟨⟨(R u32 Z1210 32),Z4701,(R Z7697 u89 89),(R u32 Z1210 32)⟩,⟨(R u48 Z2044 48),Z5601,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2783 u114 114),(R (R Z6761 u68 68) u74 74),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3572,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z372,Z3828,Z7374,Z372⟩,⟨Z1485,Z5062,Z1485,Z1485⟩,⟨(R u48 Z2253 48),Z5943,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3051 u115 115),(R (R Z6902 u70 70) u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z640 u9 9),Z4087,(R Z7498 u82 82),(R Z640 u9 9)⟩,⟨(R u96 Z1649 96),Z5216,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),Z6274,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3208,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3208,Z3208⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4395,Z7630,(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5431,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2647,Z6590,Z2647,Z2647⟩,⟨Z3424,Z7153,Z3424,Z3424⟩⟩,⟨⟨Z1255,Z4742,(R (R Z7729 u89 89) u119 119),Z1255⟩,⟨(R (R Z2107 u9 9) u57 57),Z5684,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2846,(R Z6790 u68 68),Z2846,Z2846⟩,⟨Z3645,(R Z7262 u74 74),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3684,(R Z7291 u74 74),Z160⟩,⟨Z1360,Z4812,(R Z7791 u119 119),Z1360⟩,⟨Z2168,Z5746,Z2168,Z2168⟩,⟨(R Z2942 u89 89),(R (R (R Z6823 u21 21) u68 68) u85 85),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z518,Z3864,(R (R Z7411 u21 21) u85 85),Z518⟩,⟨(R u32 Z1535 32),Z5101,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2306,(R Z6030 u70 70),Z2306,Z2306⟩,⟨Z3107,(R (R Z6956 u70 70) u82 82),Z3107,Z3107⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4179,(R Z7538 u82 82),(R (R Z719 u70 70) u74 74)⟩,⟨(R Z1786 u51 51),Z5267,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2410 48),(R Z6398 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7074,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z1038 u68 68) u82 82),Z4547,(R (R Z7660 u21 21) u85 85),(R (R Z1038 u68 68) u82 82)⟩,⟨Z1988,Z5478,Z1988,Z1988⟩,⟨(R u49 Z2698 49),Z6710,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3463,(R Z7185 u74 74),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z267,Z3738,Z7331,Z267⟩,⟨(R Z1407 u89 89),Z4915,Z7810,(R Z1407 u89 89)⟩,⟨Z2215,Z5809,Z2215,Z2215⟩,⟨Z2991,(R (R Z6852 u68 68) u119 119),Z2991,Z2991⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3883,(R Z7439 u89 89),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1579 32),Z5141,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2330,(R Z6094 u70 70),Z2330,Z2330⟩,⟨Z3145,(R (R (R Z6981 u21 21) u70 70) u85 85),Z3145,Z3145⟩⟩,⟨⟨Z768,Z4263,(R (R Z7571 u21 21) u85 85),Z768⟩,⟨Z1843,Z5330,Z1843,Z1843⟩,⟨(R u48 Z2462 48),(R (R Z6467 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3328,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3328,Z3328⟩⟩,⟨⟨Z1167,Z4643,(R (R Z7676 u21 21) u85 85),Z1167⟩,⟨(R Z2024 u119 119),Z5547,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2762,(R Z6742 u68 68),Z2762,Z2762⟩,⟨Z3510,(R (R Z7207 u74 74) u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z335,Z3793,(R Z7351 u89 89),Z335⟩,⟨(R u96 Z1440 96),Z4979,(R Z7827 u119 119),(R u96 Z1440 96)⟩,⟨Z2235,Z5852,Z2235,Z2235⟩,⟨Z3028,(R Z6868 u68 68),Z3028,Z3028⟩⟩,⟨⟨Z618,Z4035,Z7471,Z618⟩,⟨(R u32 Z1632 32),Z5185,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2346,(R (R Z6190 u74 74) u89 89),Z2346,Z2346⟩,⟨Z3182,(R Z7017 u70 70),Z3182,Z3182⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4339,(R Z7608 u119 119),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1887,Z5394,Z1887,Z1887⟩,⟨(R u112 Z2482 112),(R Z6512 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3392,Z7138,Z3392,Z3392⟩⟩,⟨⟨(R u32 Z1219 32),Z4711,(R Z7704 u89 89),(R u32 Z1219 32)⟩,⟨(R u48 Z2050 48),Z5628,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2791,(R (R (R Z6767 u21 21) u68 68) u85 85),Z2791,Z2791⟩,⟨Z3594,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z378,Z3832,Z7378,Z378⟩,⟨(R (R Z1513 u85 85) u89 89),Z5066,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),(R (R Z5956 u68 68) u70 70),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3060,(R (R (R Z6906 u70 70) u74 74) u89 89),Z3060,Z3060⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4107,(R (R (R Z7504 u21 21) u82 82) u85 85),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1653 96),Z5235,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2378 112),(R Z6294 u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3223,(R Z7047 u74 74),Z3223,Z3223⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4423,(R (R (R Z7635 u21 21) u85 85) u89 89),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1924,Z5435,Z1924,Z1924⟩,⟨(R (R Z2651 u50 50) u51 51),Z6603,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3433,Z7157,Z3433,Z3433⟩⟩,⟨⟨Z1307,Z4755,Z7771,Z1307⟩,⟨Z2112,Z5706,Z2112,Z2112⟩,⟨Z2866,(R (R (R (R Z6794 u21 21) u68 68) u82 82) u85 85),Z2866,Z2866⟩,⟨Z3654,(R Z7267 u74 74),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3701,Z7298,(R (R Z165 u2 2) u3 3)⟩,⟨Z1373,Z4848,Z7798,Z1373⟩,⟨(R Z2185 u74 74),Z5751,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2962,(R (R (R Z6827 u21 21) u68 68) u85 85),Z2962,Z2962⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3870,(R (R Z7425 u21 21) u85 85),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),Z5110,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2312,(R (R Z6048 u70 70) u82 82),Z2312,Z2312⟩,⟨Z3115,(R Z6964 u70 70),Z3115,Z3115⟩⟩,⟨⟨Z735,Z4199,(R (R Z7542 u82 82) u119 119),Z735⟩,⟨(R (R Z1791 u3 3) u51 51),Z5287,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2430 112),(R (R Z6404 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7084 u82 82) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1095,Z4579,(R (R Z7664 u21 21) u85 85),Z1095⟩,⟨Z1993,Z5497,Z1993,Z1993⟩,⟨(R (R Z2731 u85 85) u119 119),(R (R Z6726 u68 68) u70 70),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3488,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3759,(R (R Z7336 u21 21) u85 85),(R Z272 u2 2)⟩,⟨Z1411,Z4926,Z7815,Z1411⟩,⟨Z2223,Z5815,Z2223,Z2223⟩,⟨(R Z2997 u114 114),(R Z6856 u68 68),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z580,Z3975,(R Z7443 u89 89),Z580⟩,⟨(R u96 Z1599 96),Z5145,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2334,Z6110,Z2334,Z2334⟩,⟨Z3153,(R Z7001 u70 70),Z3153,Z3153⟩⟩,⟨⟨Z774,Z4287,(R (R Z7575 u21 21) u85 85),Z774⟩,⟨(R u98 Z1847 98),Z5357,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u48 Z2468 48),(R (R Z6474 u21 21) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3337,(R (R Z7112 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨(R Z1195 u85 85),Z4667,(R (R Z7680 u21 21) u85 85),(R Z1195 u85 85)⟩,⟨(R Z2028 u119 119),Z5562,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2769,(R (R (R Z6750 u68 68) u74 74) u82 82),Z2769,Z2769⟩,⟨Z3533,(R Z7219 u74 74),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3813,Z7364,(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1450 96),Z5007,(R Z7839 u119 119),(R u96 Z1450 96)⟩,⟨Z2239,Z5866,Z2239,Z2239⟩,⟨Z3035,(R (R Z6880 u68 68) u119 119),Z3035,Z3035⟩⟩,⟨⟨Z626,Z4051,Z7480,Z626⟩,⟨(R u32 Z1640 32),Z5196,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2350 48),(R Z6224 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3193,(R Z7025 u70 70),Z3193,Z3193⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4355,Z7613,(R (R Z906 u2 2) u50 50)⟩,⟨Z1894,Z5413,Z1894,Z1894⟩,⟨(R u112 Z2487 112),(R Z6532 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3397,Z7144,Z3397,Z3397⟩⟩,⟨⟨(R u96 Z1235 96),Z4721,(R Z7709 u89 89),(R u96 Z1235 96)⟩,⟨(R u112 Z2065 112),Z5648,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2801,(R (R Z6779 u68 68) u82 82),Z2801,Z2801⟩,⟨Z3615,(R (R Z7242 u74 74) u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z403 u70 70),Z3849,Z7386,(R Z403 u70 70)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5070,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2274 112),(R Z5966 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3077,(R (R Z6915 u70 70) u74 74),Z3077,Z3077⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4123,(R (R (R (R Z7508 u21 21) u82 82) u85 85) u119 119),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1657 96),Z5242,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2388 112),Z6315,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3233,(R (R Z7056 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨Z991,Z4451,(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119),Z991⟩,⟨(R Z1946 u34 34),Z5439,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2673,Z6628,Z2673,Z2673⟩,⟨Z3439,Z7166,Z3439,Z3439⟩⟩,⟨⟨Z1316,Z4767,Z7775,Z1316⟩,⟨(R (R Z2131 u73 73) u97 97),Z5720,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2885,(R (R Z6803 u68 68) u82 82),Z2885,Z2885⟩,⟨Z3663,(R Z7271 u74 74),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z3708,(R (R Z7309 u82 82) u89 89),(R u1 Z205 1)⟩,⟨Z1380,Z4900,Z7802,Z1380⟩,⟨Z2203,Z5765,Z2203,Z2203⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6834 u68 68) u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z544,Z3875,(R (R Z7429 u21 21) u85 85),Z544⟩,⟨(R u96 Z1559 96),Z5122,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2316,(R Z6070 u70 70),Z2316,Z2316⟩,⟨(R Z3127 u57 57),(R (R (R Z6973 u21 21) u70 70) u85 85),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z739,Z4223,(R Z7546 u82 82),Z739⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5304,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2434 112),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3320,(R (R Z7095 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4603,(R (R Z7668 u21 21) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1999,Z5505,Z1999,Z1999⟩,⟨Z2748,(R (R Z6731 u68 68) u74 74),Z2748,Z2748⟩,⟨Z3495,(R Z7196 u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z309,Z3763,(R (R Z7340 u21 21) u85 85),Z309⟩,⟨(R u32 Z1419 32),Z4939,(R Z7819 u119 119),(R u32 Z1419 32)⟩,⟨Z2227,Z5827,Z2227,Z2227⟩,⟨Z3006,(R Z6860 u68 68),Z3006,Z3006⟩⟩,⟨⟨Z588,Z3995,(R Z7457 u119 119),Z588⟩,⟨(R u96 Z1603 96),Z5160,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2338,(R Z6126 u89 89),Z2338,Z2338⟩,⟨Z3157,(R Z7006 u70 70),Z3157,Z3157⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4307,(R Z7582 u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z1858 98),Z5369,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u112 Z2474 112),(R (R Z6482 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3355,(R (R Z7116 u21 21) u85 85),Z3355,Z3355⟩⟩,⟨⟨(R Z1199 u119 119),Z4691,(R (R (R Z7684 u21 21) u85 85) u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2035 48),Z5581,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2776,(R (R Z6755 u68 68) u74 74),Z2776,Z2776⟩,⟨Z3555,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z354,Z3823,Z7370,Z354⟩,⟨(R u96 Z1457 96),Z5058,Z7848,(R u96 Z1457 96)⟩,⟨(R u48 Z2243 48),Z5871,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3046 u115 115),(R (R (R Z6889 u21 21) u70 70) u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z633,Z4067,(R Z7492 u82 82),Z633⟩,⟨(R u96 Z1645 96),Z5208,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),(R (R Z6248 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3204,(R Z7036 u70 70),Z3204,Z3204⟩⟩,⟨⟨Z941,Z4371,Z7621,Z941⟩,⟨Z1900,Z5422,Z1900,Z1900⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z6573,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,⟨Z3417,Z7149,Z3417,Z3417⟩⟩,⟨⟨(R u96 Z1242 96),Z4731,(R Z7715 u89 89),(R u96 Z1242 96)⟩,⟨(R u112 Z2073 112),Z5661,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2810 u51 51),(R Z6786 u68 68),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3619,(R Z7258 u74 74),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z472,Z3856,(R (R Z7400 u82 82) u89 89),Z472⟩,⟨(R u32 Z1521 32),Z5077,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2281 112),(R (R (R Z5984 u21 21) u68 68) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3086,(R (R Z6932 u70 70) u82 82),Z3086,Z3086⟩⟩,⟨⟨Z678,Z4143,(R (R Z7513 u82 82) u89 89),Z678⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5259,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2402 48),(R (R (R Z6354 u21 21) u82 82) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R Z3258 u119 119),Z7063,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z1001,Z4467,(R (R Z7652 u21 21) u85 85),Z1001⟩,⟨Z1953,Z5448,Z1953,Z1953⟩,⟨(R (R Z2677 u114 114) u115 115),Z6646,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3451,Z7172,Z3451,Z3451⟩⟩,⟨⟨Z1325,Z4778,Z7779,Z1325⟩,⟨Z2136,Z5730,Z2136,Z2136⟩,⟨(R Z2891 u119 119),(R Z6811 u68 68),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3671,(R Z7275 u74 74),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3679,(R (R Z7287 u74 74) u119 119),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4804,(R Z7787 u119 119),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R Z2162 u34 34),Z5743,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u113 Z2930 113),(R (R (R Z6820 u21 21) u68 68) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3861,(R (R Z7407 u82 82) u119 119),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1532 32),Z5096,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2295,(R Z6018 u68 68),Z2295,Z2295⟩,⟨Z3103,(R (R (R (R Z6947 u21 21) u70 70) u82 82) u85 85),Z3103,Z3103⟩⟩,⟨⟨Z695,Z4167,(R Z7533 u82 82),Z695⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5264,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2407 48),(R Z6378 u82 82),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3264,Z7069,Z3264,Z3264⟩⟩,⟨⟨Z1024,Z4527,(R (R Z7657 u21 21) u85 85),Z1024⟩,⟨(R u98 Z1967 98),Z5464,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u49 Z2687 49),Z6686,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3458,(R Z7180 u74 74),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z261,Z3721,Z7324,Z261⟩,⟨Z1403,Z4909,Z7807,Z1403⟩,⟨Z2211,Z5787,Z2211,Z2211⟩,⟨Z2984,(R Z6848 u68 68),Z2984,Z2984⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3880,(R Z7435 u89 89),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1575 32),Z5138,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2327,(R Z6084 u70 70),Z2327,Z2327⟩,⟨Z3134,(R (R (R (R Z6978 u21 21) u70 70) u85 85) u119 119),Z3134,Z3134⟩⟩,⟨⟨Z761,Z4251,(R (R (R Z7567 u21 21) u85 85) u89 89),Z761⟩,⟨Z1828,Z5318,Z1828,Z1828⟩,⟨(R u48 Z2457 48),(R (R Z6463 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3325,Z7104,Z3325,Z3325⟩⟩,⟨⟨Z1148,Z4631,(R (R Z7673 u21 21) u85 85),Z1148⟩,⟨Z2016,Z5540,Z2016,Z2016⟩,⟨(R Z2756 u50 50),(R Z6739 u68 68),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3503,(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3771,(R Z7348 u89 89),(R Z323 u3 3)⟩,⟨(R u32 Z1430 32),Z4959,Z7824,(R u32 Z1430 32)⟩,⟨Z2232,Z5836,Z2232,Z2232⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6865 u68 68) u119 119),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z614 u74 74),Z4023,Z7467,(R Z614 u74 74)⟩,⟨(R u96 Z1608 96),Z5182,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2343,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2343,Z2343⟩,⟨Z3179,(R Z7013 u70 70),Z3179,Z3179⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4331,Z7600,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1881,Z5381,Z1881,Z1881⟩,⟨(R u112 Z2479 112),(R (R Z6491 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3380,(R Z7125 u89 89),Z3380,Z3380⟩⟩,⟨⟨(R u32 Z1212 32),Z4703,(R Z7698 u89 89),(R u32 Z1212 32)⟩,⟨(R u48 Z2045 48),Z5603,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2785 u114 114),(R (R Z6762 u68 68) u74 74),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3578,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z374,Z3829,Z7375,Z374⟩,⟨(R Z1490 u21 21),Z5063,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2254 48),Z5951,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3052,(R (R (R Z6903 u70 70) u74 74) u82 82),Z3052,Z3052⟩⟩,⟨⟨(R Z643 u9 9),Z4091,(R Z7500 u82 82),(R Z643 u9 9)⟩,⟨(R u96 Z1650 96),Z5217,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2375 112),(R Z6278 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3210,(R (R Z7042 u74 74) u89 89),Z3210,Z3210⟩⟩,⟨⟨Z967,Z4399,Z7631,Z967⟩,⟨(R (R Z1920 u69 69) u97 97),Z5432,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2648,Z6594,Z2648,Z2648⟩,⟨Z3427,(R Z7154 u119 119),Z3427,Z3427⟩⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z4746,(R Z7731 u89 89),(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5692,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2861,(R Z6791 u68 68),Z2861,Z2861⟩,⟨Z3647,(R Z7264 u74 74),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3688,(R Z7292 u74 74),Z161⟩,⟨Z1362,Z4814,(R Z7793 u119 119),Z1362⟩,⟨(R u98 Z2170 98),Z5747,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2946,(R (R (R Z6824 u21 21) u68 68) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z519,Z3866,Z7414,Z519⟩,⟨(R u96 Z1546 96),Z5104,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2308,(R (R Z6034 u70 70) u74 74),Z2308,Z2308⟩,⟨Z3108,(R (R (R Z6959 u21 21) u70 70) u85 85),Z3108,Z3108⟩⟩,⟨⟨(R Z720 u74 74),Z4183,(R Z7539 u82 82),(R Z720 u74 74)⟩,⟨(R Z1787 u3 3),Z5272,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2411 48),(R Z6400 u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7078 u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z1039 u68 68) u82 82),Z4551,(R (R Z7661 u21 21) u85 85),(R (R Z1039 u68 68) u82 82)⟩,⟨Z1989,Z5480,Z1989,Z1989⟩,⟨(R u113 Z2712 113),(R (R (R (R Z6719 u21 21) u68 68) u70 70) u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3464,(R Z7186 u74 74),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3739,(R (R (R Z7332 u21 21) u85 85) u89 89),(R Z268 u2 2)⟩,⟨(R Z1408 u89 89),Z4916,Z7811,(R Z1408 u89 89)⟩,⟨Z2217,Z5811,Z2217,Z2217⟩,⟨(R Z2993 u114 114),(R Z6853 u68 68),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z565,Z3884,(R (R Z7440 u89 89) u119 119),Z565⟩,⟨(R u32 Z1580 32),Z5142,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2331,(R Z6098 u70 70),Z2331,Z2331⟩,⟨Z3146,(R (R Z6984 u70 70) u89 89),Z3146,Z3146⟩⟩,⟨⟨Z771,Z4271,(R (R Z7572 u21 21) u85 85),Z771⟩,⟨(R Z1844 u34 34),Z5336,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u48 Z2463 48),(R (R Z6468 u21 21) u85 85),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3331,(R (R Z7109 u21 21) u85 85),Z3331,Z3331⟩⟩,⟨⟨(R Z1172 u21 21),Z4647,(R (R Z7677 u21 21) u85 85),(R Z1172 u21 21)⟩,⟨Z2025,Z5548,Z2025,Z2025⟩,⟨Z2763,(R Z6745 u68 68),Z2763,Z2763⟩,⟨Z3514,(R (R Z7214 u74 74) u82 82),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z336,Z3794,(R Z7352 u89 89),Z336⟩,⟨(R u96 Z1444 96),Z4983,(R Z7828 u119 119),(R u96 Z1444 96)⟩,⟨Z2236,Z5860,Z2236,Z2236⟩,⟨Z3029,(R Z6871 u68 68),Z3029,Z3029⟩⟩,⟨⟨Z620,Z4039,Z7473,Z620⟩,⟨(R u32 Z1633 32),Z5186,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2347,(R Z6198 u74 74),Z2347,Z2347⟩,⟨Z3184,(R (R Z7018 u70 70) u119 119),Z3184,Z3184⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4343,Z7609,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1891,Z5395,Z1891,Z1891⟩,⟨(R u112 Z2483 112),(R Z6522 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3393,Z7140,Z3393,Z3393⟩⟩,⟨⟨(R u32 Z1221 32),Z4713,(R Z7705 u89 89),(R u32 Z1221 32)⟩,⟨(R u112 Z2058 112),Z5644,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2795,(R (R Z6768 u68 68) u89 89),Z2795,Z2795⟩,⟨Z3596,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z379,Z3842,(R Z7379 u119 119),Z379⟩,⟨(R (R Z1514 u85 85) u89 89),Z5067,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2261 48),(R Z5958 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3067,(R (R Z6908 u70 70) u74 74),Z3067,Z3067⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4111,(R (R (R Z7505 u21 21) u82 82) u85 85),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1654 96),Z5236,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2385 112),(R (R Z6302 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3225,(R Z7050 u74 74),Z3225,Z3225⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4427,(R (R (R Z7636 u21 21) u85 85) u89 89),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1934,Z5436,Z1934,Z1934⟩,⟨(R (R Z2652 u50 50) u51 51),Z6612,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3434,Z7160,Z3434,Z3434⟩⟩,⟨⟨Z1309,Z4757,(R Z7772 u119 119),Z1309⟩,⟨Z2115,Z5707,Z2115,Z2115⟩,⟨Z2878,(R (R (R Z6795 u68 68) u82 82) u89 89),Z2878,Z2878⟩,⟨Z3656,(R (R Z7268 u74 74) u119 119),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z3703,Z7301,(R u1 Z195 1)⟩,⟨Z1374,Z4854,(R Z7799 u119 119),Z1374⟩,⟨Z2189,Z5757,Z2189,Z2189⟩,⟨Z2965,(R (R (R Z6828 u21 21) u68 68) u85 85),Z2965,Z2965⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3872,(R (R Z7426 u21 21) u85 85),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),Z5116,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2313,(R (R (R Z6054 u21 21) u70 70) u85 85),Z2313,Z2313⟩,⟨Z3120,(R Z6968 u70 70),Z3120,Z3120⟩⟩,⟨⟨Z736,Z4203,(R Z7543 u82 82),Z736⟩,⟨Z1796,Z5293,Z1796,Z1796⟩,⟨(R u112 Z2431 112),Z6426,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7088 u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1114,Z4583,(R (R Z7665 u21 21) u85 85),Z1114⟩,⟨Z1996,Z5501,Z1996,Z1996⟩,⟨Z2734,(R (R (R Z6727 u68 68) u70 70) u119 119),Z2734,Z2734⟩,⟨Z3489,(R (R Z7191 u74 74) u89 89),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z300,Z3760,(R (R Z7337 u21 21) u85 85),Z300⟩,⟨(R Z1412 u89 89),Z4931,Z7816,(R Z1412 u89 89)⟩,⟨Z2224,Z5816,Z2224,Z2224⟩,⟨(R Z2998 u114 114),(R Z6857 u68 68),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z581,Z3979,Z7453,Z581⟩,⟨(R u96 Z1600 96),Z5146,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2335,(R Z6114 u82 82),Z2335,Z2335⟩,⟨Z3154,(R Z7002 u70 70),Z3154,Z3154⟩⟩,⟨⟨Z775,Z4299,(R (R Z7576 u21 21) u85 85),Z775⟩,⟨Z1850,Z5363,Z1850,Z1850⟩,⟨(R u48 Z2471 48),(R (R Z6476 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3339,(R (R Z7113 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z4671,(R (R Z7681 u21 21) u85 85),(R (R Z1196 u85 85) u119 119)⟩,⟨(R Z2029 u119 119),Z5563,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2770,(R (R Z6751 u68 68) u74 74),Z2770,Z2770⟩,⟨Z3536,(R Z7221 u74 74),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3816,Z7365,(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1451 96),Z5053,Z7840,(R u96 Z1451 96)⟩,⟨Z2240,Z5867,Z2240,Z2240⟩,⟨Z3037,(R Z6883 u68 68),Z3037,Z3037⟩⟩,⟨⟨Z627,Z4055,(R Z7485 u119 119),Z627⟩,⟨(R u32 Z1642 32),Z5197,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),(R Z6226 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3194,(R Z7026 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4359,(R Z7614 u119 119),(R (R Z907 u2 2) u50 50)⟩,⟨Z1896,Z5414,Z1896,Z1896⟩,⟨(R u49 Z2500 49),Z6569,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3399,Z7145,Z3399,Z3399⟩⟩,⟨⟨(R u96 Z1236 96),Z4723,(R Z7710 u89 89),(R u96 Z1236 96)⟩,⟨(R u112 Z2067 112),Z5649,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2807,(R (R (R Z6781 u21 21) u68 68) u85 85),Z2807,Z2807⟩,⟨Z3616,(R (R Z7246 u74 74) u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z404 u68 68),Z3852,(R Z7392 u119 119),(R Z404 u68 68)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5071,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2275 112),(R (R (R Z5981 u21 21) u68 68) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3078,(R (R Z6916 u70 70) u74 74),Z3078,Z3078⟩⟩,⟨⟨Z671,Z4131,(R (R (R Z7509 u21 21) u82 82) u85 85),Z671⟩,⟨(R u96 Z1658 96),Z5247,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2389 112),Z6319,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3234,(R Z7057 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z992,Z4455,(R (R (R Z7640 u21 21) u85 85) u89 89),Z992⟩,⟨Z1948,Z5440,Z1948,Z1948⟩,⟨Z2674,Z6632,Z2674,Z2674⟩,⟨Z3445,(R Z7169 u119 119),Z3445,Z3445⟩⟩,⟨⟨Z1317,Z4769,Z7776,Z1317⟩,⟨(R (R Z2133 u73 73) u97 97),Z5727,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R Z2887 u119 119),(R (R Z6805 u68 68) u82 82),(R Z2887 u119 119),(R Z2887 u119 119)⟩,⟨Z3665,(R Z7272 u74 74),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z3710,(R Z7312 u82 82),(R u1 Z207 1)⟩,⟨Z1381,Z4903,Z7803,Z1381⟩,⟨Z2204,Z5766,Z2204,Z2204⟩,⟨Z2973,(R (R (R Z6835 u68 68) u89 89) u119 119),Z2973,Z2973⟩⟩,⟨⟨Z545,Z3876,(R (R (R Z7430 u21 21) u85 85) u119 119),Z545⟩,⟨(R u96 Z1560 96),Z5127,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2317,(R Z6074 u70 70),Z2317,Z2317⟩,⟨(R Z3130 u57 57),(R (R (R Z6974 u21 21) u70 70) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z740,Z4235,(R (R Z7548 u82 82) u119 119),Z740⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5305,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2435 112),(R (R Z6458 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3321,(R Z7096 u89 89),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z4607,(R (R (R Z7669 u21 21) u85 85) u119 119),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨Z2004,Z5506,Z2004,Z2004⟩,⟨Z2749,(R Z6732 u68 68),Z2749,Z2749⟩,⟨Z3496,(R Z7199 u74 74),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z310,Z3764,(R (R Z7341 u21 21) u85 85),Z310⟩,⟨(R u32 Z1420 32),Z4940,Z7820,(R u32 Z1420 32)⟩,⟨Z2228,Z5830,Z2228,Z2228⟩,⟨Z3009,(R Z6861 u68 68),Z3009,Z3009⟩⟩,⟨⟨Z590,Z3999,Z7458,Z590⟩,⟨(R u96 Z1604 96),Z5167,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2339,Z6134,Z2339,Z2339⟩,⟨Z3158,(R Z7008 u70 70),Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4311,(R Z7583 u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1869 u68 68),Z5370,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u112 Z2475 112),(R (R Z6484 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3357,(R (R Z7117 u21 21) u85 85),Z3357,Z3357⟩⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z4693,(R (R Z7685 u21 21) u85 85),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u48 Z2038 48),Z5582,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2780,(R (R Z6756 u68 68) u74 74),Z2780,Z2780⟩,⟨Z3559,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z356,Z3825,Z7371,Z356⟩,⟨(R u96 Z1458 96),Z5059,(R Z7850 u119 119),(R u96 Z1458 96)⟩,⟨(R u48 Z2247 48),Z5872,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3047 u115 115),(R Z6892 u70 70),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z634,Z4071,(R Z7495 u82 82),Z634⟩,⟨(R u96 Z1646 96),Z5209,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),(R Z6250 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3205,(R Z7037 u74 74),Z3205,Z3205⟩⟩,⟨⟨(R Z958 u51 51),Z4383,Z7622,(R Z958 u51 51)⟩,⟨Z1905,Z5423,Z1905,Z1905⟩,⟨Z2628,Z6575,Z2628,Z2628⟩,⟨Z3418,Z7150,Z3418,Z3418⟩⟩,⟨⟨(R u96 Z1244 96),Z4733,(R Z7720 u89 89),(R u96 Z1244 96)⟩,⟨(R u112 Z2074 112),Z5671,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2813 u51 51),(R Z6787 u68 68),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3620,(R Z7259 u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z475,Z3857,(R Z7402 u82 82),Z475⟩,⟨(R u32 Z1522 32),Z5083,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2285 112),(R Z5998 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3087,(R Z6933 u70 70),Z3087,Z3087⟩⟩,⟨⟨Z679,Z4147,(R (R Z7514 u82 82) u89 89),Z679⟩,⟨(R u98 Z1749 98),Z5260,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2403 48),(R (R (R Z6356 u21 21) u82 82) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R Z3259 u119 119),Z7065,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z1005,Z4483,(R (R Z7653 u21 21) u85 85),Z1005⟩,⟨(R u98 Z1955 98),Z5453,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R (R Z2678 u114 114) u115 115),Z6652,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3452,(R Z7173 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z1327,Z4779,Z7781,Z1327⟩,⟨Z2146,Z5731,Z2146,Z2146⟩,⟨Z2892,(R Z6815 u68 68),Z2892,Z2892⟩,⟨Z3672,(R (R Z7279 u74 74) u119 119),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3680,(R (R Z7288 u74 74) u119 119),Z158⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4805,Z7789,(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u98 Z2164 98),Z5744,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u113 Z2933 113),(R (R (R Z6821 u21 21) u68 68) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3862,(R Z7408 u82 82),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1533 32),Z5097,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2304,(R Z6022 u68 68),Z2304,Z2304⟩,⟨Z3104,(R (R (R Z6948 u70 70) u82 82) u89 89),Z3104,Z3104⟩⟩,⟨⟨Z697,Z4171,(R (R Z7535 u82 82) u119 119),Z697⟩,⟨Z1765,Z5265,Z1765,Z1765⟩,⟨(R u48 Z2408 48),(R Z6390 u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7070 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z4535,(R (R Z7658 u21 21) u85 85),(R (R Z1036 u68 68) u82 82)⟩,⟨(R Z1974 u70 70),Z5476,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R u49 Z2692 49),(R Z6698 u119 119),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3460,(R Z7181 u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z262,Z3733,Z7326,Z262⟩,⟨Z1404,Z4910,(R Z7808 u119 119),Z1404⟩,⟨Z2212,Z5788,Z2212,Z2212⟩,⟨Z2985,(R Z6849 u68 68),Z2985,Z2985⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3881,(R Z7437 u89 89),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1576 32),Z5139,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2328,(R Z6090 u70 70),Z2328,Z2328⟩,⟨Z3137,(R (R (R Z6979 u21 21) u70 70) u85 85),Z3137,Z3137⟩⟩,⟨⟨Z764,Z4255,(R (R Z7569 u21 21) u85 85),Z764⟩,⟨(R Z1839 u34 34),Z5320,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u48 Z2459 48),(R (R Z6464 u21 21) u85 85),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3326,Z7105,Z3326,Z3326⟩⟩,⟨⟨Z1154,Z4635,(R (R (R Z7674 u21 21) u85 85) u119 119),Z1154⟩,⟨Z2018,Z5541,Z2018,Z2018⟩,⟨(R Z2757 u50 50),(R Z6740 u68 68),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3505,(R (R (R Z7204 u74 74) u82 82) u89 89),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3773,(R (R Z7349 u89 89) u119 119),(R Z326 u3 3)⟩,⟨(R u32 Z1431 32),Z4961,Z7825,(R u32 Z1431 32)⟩,⟨Z2233,Z5837,Z2233,Z2233⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6866 u68 68),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z616 u68 68),Z4027,Z7468,(R Z616 u68 68)⟩,⟨(R u32 Z1628 32),Z5183,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2344,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2344,Z2344⟩,⟨Z3180,(R Z7014 u70 70),Z3180,Z3180⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4333,Z7605,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1885,Z5389,Z1885,Z1885⟩,⟨(R u112 Z2480 112),(R (R Z6492 u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3384,(R Z7126 u89 89),Z3384,Z3384⟩⟩,⟨⟨(R u32 Z1215 32),Z4707,(R Z7700 u89 89),(R u32 Z1215 32)⟩,⟨(R u48 Z2047 48),Z5623,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2786 u114 114),(R (R Z6763 u68 68) u74 74),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3589,(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z375,Z3830,Z7376,Z375⟩,⟨Z1502,Z5064,Z1502,Z1502⟩,⟨(R u48 Z2255 48),(R (R Z5954 u68 68) u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3054,(R (R Z6904 u70 70) u74 74),Z3054,Z3054⟩⟩,⟨⟨(R Z644 u9 9),Z4095,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R Z644 u9 9)⟩,⟨(R u96 Z1651 96),Z5224,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),Z6282,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3211,(R Z7044 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4411,Z7632,(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5433,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6601,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3428,Z7155,Z3428,Z3428⟩⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z4751,Z7769,(R (R Z1279 u9 9) u57 57)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5700,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2864,(R Z6792 u68 68),Z2864,Z2864⟩,⟨Z3649,(R Z7265 u74 74),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3697,(R Z7293 u82 82),(R (R Z162 u2 2) u3 3)⟩,⟨Z1370,Z4816,Z7794,Z1370⟩,⟨(R u98 Z2176 98),Z5748,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2958,(R (R (R (R Z6825 u21 21) u68 68) u85 85) u119 119),Z2958,Z2958⟩⟩,⟨⟨Z522,Z3868,Z7415,Z522⟩,⟨(R u96 Z1547 96),Z5106,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2310,(R (R Z6036 u70 70) u74 74),Z2310,Z2310⟩,⟨Z3109,(R Z6962 u70 70),Z3109,Z3109⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4187,(R Z7540 u82 82),(R (R Z723 u70 70) u74 74)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5277,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2428 112),(R (R Z6401 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7082 u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z1040 u68 68),Z4555,(R (R Z7662 u21 21) u85 85),(R Z1040 u68 68)⟩,⟨Z1990,Z5491,Z1990,Z1990⟩,⟨(R u113 Z2713 113),(R (R Z6723 u68 68) u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3465,(R Z7187 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3756,(R (R Z7334 u21 21) u85 85),(R Z269 u2 2)⟩,⟨(R Z1409 u89 89),Z4921,(R Z7812 u119 119),(R Z1409 u89 89)⟩,⟨Z2218,Z5813,Z2218,Z2218⟩,⟨(R Z2994 u114 114),(R Z6854 u68 68),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z567,Z3885,(R Z7441 u89 89),Z567⟩,⟨(R u32 Z1581 32),Z5143,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2332,(R Z6102 u74 74),Z2332,Z2332⟩,⟨Z3151,(R (R Z6989 u70 70) u89 89),Z3151,Z3151⟩⟩,⟨⟨Z772,Z4275,(R (R Z7573 u21 21) u85 85),Z772⟩,⟨(R u98 Z1845 98),Z5337,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u48 Z2466 48),(R (R Z6470 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3333,(R (R Z7110 u21 21) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z1180,Z4659,(R (R (R Z7678 u21 21) u85 85) u119 119),Z1180⟩,⟨(R Z2026 u119 119),Z5550,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2764,(R Z6746 u68 68),Z2764,Z2764⟩,⟨Z3515,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z346,Z3799,Z7362,Z346⟩,⟨(R u96 Z1445 96),Z4985,(R Z7829 u119 119),(R u96 Z1445 96)⟩,⟨Z2237,Z5862,Z2237,Z2237⟩,⟨Z3031,(R Z6872 u68 68),Z3031,Z3031⟩⟩,⟨⟨Z621,Z4043,Z7476,Z621⟩,⟨(R u32 Z1636 32),Z5189,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2348,(R Z6202 u74 74),Z2348,Z2348⟩,⟨Z3189,(R Z7020 u70 70),Z3189,Z3189⟩⟩,⟨⟨Z894,Z4347,Z7611,Z894⟩,⟨Z1892,Z5410,Z1892,Z1892⟩,⟨(R u112 Z2484 112),(R Z6524 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3394,(R Z7141 u119 119),Z3394,Z3394⟩⟩,⟨⟨(R u96 Z1229 96),Z4715,(R Z7706 u89 89),(R u96 Z1229 96)⟩,⟨(R u112 Z2061 112),Z5645,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2796,(R Z6771 u68 68),Z2796,Z2796⟩,⟨Z3613,(R (R Z7239 u74 74) u89 89),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u70 70),Z3847,Z7380,(R (R Z400 u68 68) u70 70)⟩,⟨(R Z1515 u89 89),Z5068,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2269 112),(R (R Z5963 u68 68) u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3073,(R (R Z6909 u70 70) u74 74),Z3073,Z3073⟩⟩,⟨⟨(R Z668 u69 69),Z4115,(R (R (R Z7506 u21 21) u82 82) u85 85),(R Z668 u69 69)⟩,⟨(R u96 Z1655 96),Z5240,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2386 112),(R (R Z6304 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3226,(R Z7054 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z989,Z4435,(R (R (R Z7637 u21 21) u85 85) u89 89),Z989⟩,⟨Z1944,Z5437,Z1944,Z1944⟩,⟨Z2671,(R Z6616 u119 119),Z2671,Z2671⟩,⟨Z3436,Z7161,Z3436,Z3436⟩⟩,⟨⟨Z1312,Z4760,Z7773,Z1312⟩,⟨Z2121,Z5712,Z2121,Z2121⟩,⟨Z2879,(R (R Z6798 u68 68) u82 82),Z2879,Z2879⟩,⟨Z3658,(R Z7269 u74 74),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z3704,Z7304,(R u1 Z199 1)⟩,⟨Z1375,Z4863,Z7800,Z1375⟩,⟨Z2192,Z5759,Z2192,Z2192⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6831 u68 68) u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3873,(R (R Z7427 u21 21) u85 85),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),Z5117,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2314,(R (R (R Z6056 u21 21) u70 70) u85 85),Z2314,Z2314⟩,⟨Z3121,(R Z6970 u70 70),Z3121,Z3121⟩⟩,⟨⟨Z737,Z4211,(R Z7544 u82 82),Z737⟩,⟨(R (R Z1812 u97 97) u115 115),Z5298,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2432 112),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3317,(R Z7092 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R Z1119 u21 21),Z4587,(R (R Z7666 u21 21) u85 85),(R Z1119 u21 21)⟩,⟨Z1997,Z5502,Z1997,Z1997⟩,⟨Z2736,(R (R Z6729 u68 68) u70 70),Z2736,Z2736⟩,⟨Z3491,(R Z7193 u74 74),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z304,Z3761,(R (R Z7338 u21 21) u85 85),Z304⟩,⟨Z1413,Z4932,Z7817,Z1413⟩,⟨Z2225,Z5824,Z2225,Z2225⟩,⟨Z2999,(R Z6858 u68 68),Z2999,Z2999⟩⟩,⟨⟨Z586,Z3987,Z7454,Z586⟩,⟨(R u96 Z1601 96),Z5147,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2336,(R (R Z6122 u21 21) u85 85),Z2336,Z2336⟩,⟨Z3155,(R Z7004 u70 70),Z3155,Z3155⟩⟩,⟨⟨Z777,Z4301,(R (R Z7577 u21 21) u85 85),Z777⟩,⟨Z1852,Z5365,Z1852,Z1852⟩,⟨(R u112 Z2472 112),(R (R (R Z6478 u21 21) u85 85) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3351,(R (R (R Z7114 u21 21) u85 85) u119 119),Z3351,Z3351⟩⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z4679,(R (R (R Z7682 u21 21) u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2030,Z5564,Z2030,Z2030⟩,⟨Z2774,(R (R (R (R Z6752 u21 21) u68 68) u74 74) u85 85),Z2774,Z2774⟩,⟨Z3540,(R Z7224 u74 74),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3820,Z7367,(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1452 96),Z5056,(R Z7845 u119 119),(R u96 Z1452 96)⟩,⟨Z2241,Z5869,Z2241,Z2241⟩,⟨Z3041,(R (R Z6887 u70 70) u82 82),Z3041,Z3041⟩⟩,⟨⟨Z628,Z4059,Z7488,Z628⟩,⟨(R u96 Z1643 96),Z5202,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),(R Z6230 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3201,(R (R Z7027 u70 70) u119 119),Z3201,Z3201⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4363,Z7618,(R (R Z908 u2 2) u50 50)⟩,⟨Z1897,Z5416,Z1897,Z1897⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6571,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3412,Z7146,Z3412,Z3412⟩⟩,⟨⟨(R u96 Z1238 96),Z4725,(R Z7711 u89 89),(R u96 Z1238 96)⟩,⟨(R u112 Z2070 112),Z5652,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2808 u51 51),(R (R Z6782 u68 68) u89 89),(R Z2808 u51 51),(R Z2808 u51 51)⟩,⟨Z3617,(R (R Z7247 u74 74) u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z3854,(R Z7394 u119 119),(R (R Z405 u68 68) u70 70)⟩,⟨Z1519,Z5072,Z1519,Z1519⟩,⟨(R u112 Z2279 112),(R (R (R Z5982 u21 21) u68 68) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3080,(R (R (R Z6920 u21 21) u70 70) u85 85),Z3080,Z3080⟩⟩,⟨⟨Z676,Z4135,(R (R (R Z7510 u21 21) u82 82) u85 85),Z676⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5253,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2390 112),(R Z6350 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3235,Z7060,Z3235,Z3235⟩⟩,⟨⟨Z993,Z4459,(R (R (R Z7641 u21 21) u85 85) u89 89),Z993⟩,⟨(R Z1950 u34 34),Z5441,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2675 u114 114) u115 115),Z6636,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3446,Z7170,Z3446,Z3446⟩⟩,⟨⟨Z1322,Z4773,Z7777,Z1322⟩,⟨(R (R Z2134 u73 73) u97 97),Z5728,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R Z2888 u119 119),(R (R (R Z6806 u21 21) u68 68) u85 85),(R Z2888 u119 119),(R Z2888 u119 119)⟩,⟨Z3668,(R Z7273 u74 74),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),Z3715,(R Z7315 u82 82),(R u1 Z212 1)⟩,⟨Z1385,Z4904,(R Z7804 u119 119),Z1385⟩,⟨Z2205,Z5767,Z2205,Z2205⟩,⟨Z2978,(R (R Z6836 u68 68) u89 89),Z2978,Z2978⟩⟩,⟨⟨Z548,Z3877,(R (R Z7431 u21 21) u85 85),Z548⟩,⟨(R u96 Z1561 96),Z5132,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2318,(R Z6076 u70 70),Z2318,Z2318⟩,⟨(R Z3131 u57 57),(R (R (R Z6975 u21 21) u70 70) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z747,Z4239,(R Z7551 u82 82),Z747⟩,⟨Z1818,Z5306,Z1818,Z1818⟩,⟨(R u112 Z2436 112),(R (R Z6460 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3322,Z7099,Z3322,Z3322⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4611,(R (R Z7670 u21 21) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z2007,Z5508,Z2007,Z2007⟩,⟨Z2750,(R Z6735 u68 68),Z2750,Z2750⟩,⟨Z3498,(R Z7200 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z320,Z3765,(R (R Z7342 u21 21) u85 85),Z320⟩,⟨(R u32 Z1424 32),Z4946,Z7821,(R u32 Z1424 32)⟩,⟨Z2229,Z5831,Z2229,Z2229⟩,⟨Z3018,(R Z6862 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z591,Z4007,Z7460,Z591⟩,⟨(R u96 Z1605 96),Z5173,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2340,Z6142,Z2340,Z2340⟩,⟨Z3163,(R Z7009 u70 70),Z3163,Z3163⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4315,(R Z7587 u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1871,Z5371,Z1871,Z1871⟩,⟨(R u112 Z2476 112),(R (R Z6486 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3359,(R Z7120 u89 89),Z3359,Z3359⟩⟩,⟨⟨(R u32 Z1203 32),Z4695,(R (R Z7686 u21 21) u85 85),(R u32 Z1203 32)⟩,⟨(R u48 Z2039 48),Z5592,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2781 u114 114),(R (R Z6758 u68 68) u74 74),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3560,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z365,Z3826,Z7372,Z365⟩,⟨Z1466,Z5060,Z1466,Z1466⟩,⟨(R u48 Z2248 48),(R Z5879 u70 70),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3049 u115 115),(R Z6893 u70 70),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z638,Z4079,(R Z7496 u82 82),Z638⟩,⟨(R u96 Z1647 96),Z5211,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),Z6270,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3206,(R (R Z7039 u74 74) u82 82),Z3206,Z3206⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4387,(R Z7627 u119 119),(R (R Z959 u3 3) u51 51)⟩,⟨Z1911,Z5427,Z1911,Z1911⟩,⟨Z2645,Z6580,Z2645,Z2645⟩,⟨Z3420,Z7151,Z3420,Z3420⟩⟩,⟨⟨(R u96 Z1245 96),Z4736,(R Z7722 u89 89),(R u96 Z1245 96)⟩,⟨(R u112 Z2076 112),Z5679,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2840,(R Z6788 u68 68),Z2840,Z2840⟩,⟨Z3642,(R Z7260 u74 74),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z478,Z3858,(R Z7404 u82 82),Z478⟩,⟨(R u32 Z1523 32),Z5089,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2286 112),(R Z6000 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3092,(R (R (R Z6934 u21 21) u70 70) u85 85),Z3092,Z3092⟩⟩,⟨⟨Z680,Z4151,(R (R Z7516 u82 82) u89 89),Z680⟩,⟨(R u98 (R u66 Z1751 66) 98),Z5261,(R u98 (R u66 Z1751 66) 98),(R u98 (R u66 Z1751 66) 98)⟩,⟨(R u48 Z2404 48),(R (R Z6358 u82 82) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3260,Z7066,Z3260,Z3260⟩⟩,⟨⟨Z1014,Z4503,(R (R Z7654 u21 21) u85 85),Z1014⟩,⟨(R u98 Z1956 98),Z5458,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2681,Z6656,Z2681,Z2681⟩,⟨Z3454,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4785,Z7782,(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R Z2157 u34 34),Z5733,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u113 Z2921 113),(R Z6816 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3674,(R Z7280 u74 74),Z3674,Z3674⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35646 ok35646)
