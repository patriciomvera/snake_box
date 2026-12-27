import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30879 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954865386523361338) (lf 57349) (lf 57349)) (node (lf 34637770711055) (lf 81373390077966) (lf 34637770711055) (lf 34637770711055)) (node (lf 981901281160872082) (lf 1044926380934758438) (lf 981901281160872082) (lf 981901281160872082)) (lf 3522841)) (node (node (lf 24740957921293) (lf 76974471397388) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655861) (lf 909805197973864462) (lf 3825655861) (lf 3825655861)) (node (lf 8389369885) (lf 1044946171204288562) (lf 8389369885) (lf 8389369885)) (lf 3424597)) (node (node (lf 117108525703317) (lf 747672307484622856) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819325111) (lf 6125012669280108625942) (lf 12819325111) (lf 12819325111)) (lf 1144046262788374702) (lf 963859940119330832)) (node (node (lf 103364630364308) (lf 78074720927756) (lf 103364630364308) (lf 103364630364308)) (node (lf 50033081294923) (lf 127553684439066) (lf 50033081294923) (lf 50033081294923)) (lf 114852675792889672121417788) (lf 900812295390167080))) (node (node (node (lf 4630618117) (lf 1144024267454660680) (lf 4630618117) (lf 4630618117)) (node (lf 3288719377) (lf 747675606019506190) (lf 3288719377) (lf 3288719377)) (node (lf 52232641372183) (lf 127556503011396) (lf 52232641372183) (lf 52232641372183)) (lf 3211559)) (node (node (lf 1171471) (lf 5239505895649074839560) (lf 1171471) (lf 1171471)) (node (lf 12416524441) (lf 675621315885056020) (lf 12416524441) (lf 12416524441)) (node (lf 1925283) (lf 1126030756914511922) (lf 1925283) (lf 1925283)) (lf 3244399)) (node (node (lf 118208171548823) (lf 7748380183268449107976) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564849) (lf 107762206408726) (lf 1564849) (lf 1564849)) (lf 1085498367919587504) (lf 918823944382414872)) (node (node (lf 270367) (lf 82472767504396) (lf 270367) (lf 270367)) (node (lf 12249124504285601103884) (lf 13153894436) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 140204511707326) (lf 927836092177694764))) (node (node (node (lf 22541666230281) (lf 1144027565989544014) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686377) (lf 108861181181966) (lf 16174686377) (lf 16174686377)) (node (lf 8120901717) (lf 13556957258) (lf 8120901717) (lf 8120901717)) (lf 3375425)) (node (node (lf 927828394321764490) (lf 639585917232857096) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4094124085) (lf 115458653700116) (lf 4094124085) (lf 4094124085)) (node (lf 131957033337000) (lf 8707773038774536716358) (lf 131957033337000) (lf 131957033337000)) (lf 3473785)) (node (node (lf 101715094446217) (lf 891787497708077064) (lf 101715094446217) (lf 101715094446217)) (node (lf 116561655931074) (lf 82471291338774) (lf 116561655931074) (lf 116561655931074)) (lf 16913170612) (lf 900809546141335580)) (node (node (lf 100067236438178) (lf 8707610877302113878028) (lf 100067236438178) (lf 100067236438178)) (node (lf 61028197523471) (lf 945864778902454308) (lf 61028197523471) (lf 61028197523471)) (lf 3482023) (lf 981880387217866798))) (node (node (node (lf 1812045835) (lf 6198817656675055681552) (lf 1812045835) (lf 1812045835)) (node (lf 65424767508519) (lf 1125977980355887118) (lf 65424767508519) (lf 65424767508519)) (node (lf 138003407855771) (lf 16778215542) (lf 138003407855771) (lf 138003407855771)) (lf 3342663)) (node (node (lf 792713258540826760) (lf 7748299118475156291592) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16980091061) (lf 882786898744475668) (lf 16980091061) (lf 16980091061)) (node (lf 1135039063399416012) (lf 1071967769908330570) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3473791)) (node (node (lf 120409073901723) (lf 891787500929466376) (lf 120409073901723) (lf 120409073901723)) (node (lf 57729259986953) (lf 8781713111068560949270) (lf 57729259986953) (lf 57729259986953)) (lf 69827377979483) (lf 900809546275553310)) (node (node (lf 1044936280432255142) (lf 1125976880844259340) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1695889) (lf 91267384360998) (lf 1695889) (lf 1695889)) (lf 3440913) (lf 1144013272338382900)))) (node (node (node (node (lf 1204363) (lf 1116994973108994106) (lf 1204363) (lf 1204363)) (node (lf 131403519221903) (lf 7453151216593801478158) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544200349672429731860) (lf 13153894450) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3473693)) (node (node (lf 81000834017446539126980612) (lf 91262820859937) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3825639449) (lf 8781695092272004923406) (lf 3825639449) (lf 3825639449)) (node (lf 6376087583) (lf 1044950569250865202) (lf 6376087583) (lf 6376087583)) (lf 3391835)) (node (node (lf 954848893111279762) (lf 891787497707962376) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819292335) (lf 747680004066017302) (lf 12819292335) (lf 12819292335)) (lf 1974385) (lf 1134996725959720976)) (node (node (lf 17044242358287) (lf 8781289767206029213708) (lf 17044242358287) (lf 17044242358287)) (node (lf 1486237360156401674) (lf 137449289236506) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 139105067180221) (lf 963862690173468712))) (node (node (node (lf 1006706695) (lf 981896879892283468) (lf 1006706695) (lf 1006706695)) (node (lf 7583703085) (lf 1071934784022020110) (lf 7583703085) (lf 7583703085)) (node (lf 103367511432038939215151126) (lf 137452107808836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326247)) (node (node (lf 43432789811215) (lf 76974940848136) (lf 43432789811215) (lf 43432789811215)) (node (lf 33539064487963) (lf 81367216193556) (lf 33539064487963) (lf 33539064487963)) (node (lf 66528037642313) (lf 891820486278299716) (lf 66528037642313) (lf 66528037642313)) (lf 3408241)) (node (node (lf 963857191877664914) (lf 747672312853348360) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 104466222612656) (lf 127553416003606) (lf 104466222612656) (lf 104466222612656)) (lf 1007699) (lf 981874339165716504)) (node (node (lf 1368227) (lf 693631310845132812) (lf 1368227) (lf 1368227)) (node (lf 130305886871749) (lf 15570108452) (lf 130305886871749) (lf 130305886871749)) (lf 1056889) (lf 1080958479508570156))) (node (node (node (lf 79791760605864921497911300) (lf 981902377450422358) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3959873587) (lf 129751902421006) (lf 3959873587) (lf 3959873587)) (node (lf 8120901657) (lf 130855977467986) (lf 8120901657) (lf 8120901657)) (lf 3506497)) (node (node (lf 9346855575561) (lf 8559928836122088685576) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094074925) (lf 137448886583316) (lf 4094074925) (lf 4094074925)) (node (lf 15906726091) (lf 8707908146763358076998) (lf 15906726091) (lf 15906726091)) (lf 3219847)) (node (node (lf 101165338640520) (lf 1062924286098292744) (lf 101165338640520) (lf 101165338640520)) (node (lf 12027664488512367419398) (lf 7453376400973216923670) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 69827109511223) (lf 963859940924637212)) (node (node (lf 22542605918217) (lf 108861046964236) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714443) (lf 127551268519972) (lf 16040714443) (lf 16040714443)) (lf 3211529) (lf 1144009973803499566))) (node (node (node (lf 5033385995) (lf 9298077833243826683932) (lf 5033385995) (lf 5033385995)) (node (lf 65424633258023) (lf 8560172033800502018062) (lf 65424633258023) (lf 65424633258023)) (node (lf 137453652033690) (lf 1044942872669356082) (lf 137453652033690) (lf 137453652033690)) (lf 3162443)) (node (node (lf 10403111059) (lf 666607519560531976) (lf 10403111059) (lf 10403111059)) (node (lf 9298010295745849426076) (lf 8781541973183208931348) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1135039063399170220) (lf 1071972167954841682) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 734172510832263184)) (node (node (lf 8043618172539877081226) (lf 8781559980984648679432) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12101532535098123517960) (lf 10335059994) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 69827243499579) (lf 963859941058854942)) (node (node (lf 59926672416805) (lf 8707754992490189996044) (lf 59926672416805) (lf 59926672416805)) (node (lf 1974473) (lf 882796794349125670) (lf 1974473) (lf 1974473)) (lf 3178773) (lf 927841589735833654)))) (node (node (node (node (lf 1597587) (lf 918844288233209928) (lf 1597587) (lf 1597587)) (node (lf 855780697969049742) (lf 666610818095415310) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14295916693) (lf 15570108466) (lf 14295916693) (lf 14295916693)) (lf 3473695)) (node (node (lf 95118293082253) (lf 14093533217) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639513) (lf 9224443971639603740686) (lf 8120639513) (lf 8120639513)) (node (lf 8523604047) (lf 1126015363751493682) (lf 8523604047) (lf 8523604047)) (lf 3408225)) (node (node (lf 30238650343447) (lf 1062924286098178056) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325167) (lf 91269531746326) (lf 17114325167) (lf 17114325167)) (lf 13577380161132188991536) (lf 756694357796782104)) (node (node (lf 87421577519247) (lf 81373255860236) (lf 87421577519247) (lf 87421577519247)) (node (lf 8634058124478159274122) (lf 1125984577425653786) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 69827243728991) (lf 1134999476013858856))) (node (node (node (lf 1543626759) (lf 1144026466477916236) (lf 1543626759) (lf 1543626759)) (node (lf 11879702701) (lf 7305658328797149446158) (lf 11879702701) (lf 11879702701)) (node (lf 14430126230) (lf 129755660517446) (lf 14430126230) (lf 14430126230)) (lf 3309875)) (node (node (lf 81605370723237347941498886) (lf 8559919828922833928200) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11585104751533025091610) (lf 7231871355800711905300) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1621361844068098088) (lf 945863681806843972) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3506545)) (node (node (lf 13745439023113) (lf 111059801817096) (lf 13745439023113) (lf 13745439023113)) (node (lf 1728707) (lf 137449020801046) (lf 1728707) (lf 1728707)) (lf 16980582613) (lf 1144003925751349272)) (node (node (lf 1315079681447600132) (lf 882782497342259212) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 13758931085) (lf 16778215460) (lf 13758931085) (lf 13758931085)) (lf 3227907) (lf 810743601377476654))) (node (node (node (lf 110512261243017) (lf 1144031964036055126) (lf 110512261243017) (lf 110512261243017)) (node (lf 29140480991253) (lf 882783596854001678) (lf 29140480991253) (lf 29140480991253)) (node (lf 67626072694859) (lf 130857453863016) (lf 67626072694859) (lf 67626072694859)) (lf 3195205)) (node (node (lf 10035244966473436856328) (lf 5534689829625983565832) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 8389107757) (lf 945837291111596052) (lf 8389107757) (lf 8389107757)) (node (lf 1941613) (lf 1062958371630317638) (lf 1941613) (lf 1941613)) (lf 3441021)) (node (node (lf 50029859676187) (lf 7748515291257270468616) (lf 50029859676187) (lf 50029859676187)) (node (lf 963883583378350274) (lf 891795197510860822) (lf 963883583378350274) (lf 963883583378350274)) (lf 69826975031351) (lf 1144003926019784732)) (node (node (lf 57727112241161) (lf 130851279847436) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714383) (lf 107763280150566) (lf 16040714383) (lf 16040714383)) (lf 3244301) (lf 918833290969448500))) (node (node (node (lf 10403045515) (lf 6862999537914772619308) (lf 10403045515) (lf 10403045515)) (node (lf 65424633159703) (lf 7748524301755060109326) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869901) (lf 1126007667169984562) (lf 6241869901) (lf 6241869901)) (lf 3342667)) (node (node (lf 1220629) (lf 675614714251886600) (lf 1220629) (lf 1220629)) (node (lf 4228341791) (lf 8781559987581718446100) (lf 4228341791) (lf 4228341791)) (node (lf 62129856700463) (lf 1126027458379694184) (lf 62129856700463) (lf 62129856700463)) (lf 783715955024183312)) (node (node (lf 85837127537679366701088780) (lf 945830696458010632) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15638012103) (lf 8781397861293667696666) (lf 15638012103) (lf 15638012103)) (lf 140204578660539) (lf 1134996726899245086)) (node (node (lf 130304007577741) (lf 945832895481266188) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 7748542329347709157414) (lf 1728595) (lf 1728595)) (lf 3277079) (lf 981884785264377910)))) (node (node (node (node (lf 2483101701) (lf 981894680869027912) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664227982) (lf 7453160223793056235534) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106488855) (lf 16778215474) (lf 48934106488855) (lf 48934106488855)) (lf 3195173)) (node (node (lf 918820095555379338) (lf 1056886) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16711622839) (lf 7231799298206673846292) (lf 16711622839) (lf 16711622839)) (node (lf 778329) (lf 1126027458379579442) (lf 778329) (lf 778329)) (lf 3514795)) (node (node (lf 10256632915856673923078) (lf 747672308289945608) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 499761) (lf 8560036930209727168534) (lf 499761) (lf 499761)) (lf 16175194289) (lf 819744752580083736)) (node (node (lf 87421510402190) (lf 7748299120674179547148) (lf 87421510402190) (lf 87421510402190)) (node (lf 42336231399437) (lf 1062940778772611108) (lf 42336231399437) (lf 42336231399437)) (lf 115457138711701987074490430) (lf 819749701120606252))) (node (node (node (lf 4764917767) (lf 1080977171206242382) (lf 4764917767) (lf 4764917767)) (node (lf 11879686313) (lf 747675611388231694) (lf 11879686313) (lf 11879686313)) (node (lf 5973401673) (lf 115462277578826) (lf 5973401673) (lf 5973401673)) (lf 3359031)) (node (node (lf 113810124972175) (lf 5534662808028219293704) (lf 113810124972175) (lf 113810124972175)) (node (lf 137451705696443) (lf 9932521492) (lf 137451705696443) (lf 137451705696443)) (node (lf 136905372803241) (lf 1071964471373447236) (lf 136905372803241) (lf 136905372803241)) (lf 3375481)) (node (node (lf 84628054252200188107194376) (lf 130851011411976) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1459212463588810756) (lf 945838390623223830) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 16913465556) (lf 783715955829489692)) (node (node (lf 1324087979945549830) (lf 747674507313201164) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 61028197556295) (lf 130849266090020) (lf 61028197556295) (lf 61028197556295)) (lf 3318163) (lf 918829992434565166))) (node (node (node (lf 109962438312073) (lf 1144046257687216240) (lf 109962438312073) (lf 109962438312073)) (node (lf 12685058197) (lf 1044913185855258638) (lf 12685058197) (lf 12685058197)) (node (lf 104576584825608357357961242) (lf 15838658668) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162439)) (node (node (lf 11879456911) (lf 666607514997129224) (lf 11879456911) (lf 11879456911)) (node (lf 12685107357) (lf 1125981278890770452) (lf 12685107357) (lf 12685107357)) (node (lf 68726792233005) (lf 945866980341727306) (lf 68726792233005) (lf 68726792233005)) (lf 3359103)) (node (node (lf 87421711769739) (lf 7748524298456525225992) (lf 87421711769739) (lf 87421711769739)) (node (lf 1646665) (lf 8560235088593331830806) (lf 1646665) (lf 1646665)) (lf 13872528070709319761976) (lf 810737553727979550)) (node (node (lf 128104447402121) (lf 909804095509250060) (lf 128104447402121) (lf 128104447402121)) (node (lf 1071970524325265550) (lf 11141038118) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3244303) (lf 981883685752750132))) (node (node (node (lf 1155085) (lf 630578723279699976) (lf 1155085) (lf 1155085)) (node (lf 104465954168982) (lf 7748542316153569624078) (lf 104465954168982) (lf 104465954168982)) (node (lf 8389369941) (lf 1062958370958917682) (lf 8389369941) (lf 8389369941)) (lf 3359055)) (node (node (lf 46732801187861) (lf 8707538817509052563464) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341879) (lf 1044916485330108436) (lf 8523341879) (lf 8523341879)) (lf 140203907735759) (lf 900809545336029200)) (node (node (lf 86322065875085) (lf 1044909888260341768) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490495625) (lf 107762474844186) (lf 13490495625) (lf 13490495625)) (lf 1144052309766652090) (lf 878297596123529256)) (node (node (lf 129754184654988) (lf 1062926485793112076) (lf 129754184654988) (lf 129754184654988)) (node (lf 120410953392339) (lf 945847189132427302) (lf 120410953392339) (lf 120410953392339)) (lf 3408153) (lf 1144014371850010678))))) (node (node (node (node (node (lf 90117) (lf 963872585778118714) (lf 90117) (lf 90117)) (node (lf 61027123585063) (lf 666610813532012558) (lf 61027123585063) (lf 61027123585063)) (node (lf 981902380672499858) (lf 1062940779444273190) (lf 981902380672499858) (lf 981902380672499858)) (lf 3277083)) (node (node (lf 42333143965709) (lf 675618011645919246) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655849) (lf 8560235084195285319694) (lf 3825655849) (lf 3825655849)) (node (lf 6376087639) (lf 1071967769371164722) (lf 6376087639) (lf 6376087639)) (lf 3359063)) (node (node (lf 117110136316053) (lf 9127100424) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819325103) (lf 84672461881366) (lf 12819325103) (lf 12819325103)) (lf 1080995317913600174) (lf 981874338628845584)) (node (node (lf 103364630364300) (lf 639588116256112652) (lf 103364630364300) (lf 103364630364300)) (node (lf 43435877294091) (lf 129752707727386) (lf 43435877294091) (lf 43435877294091)) (lf 14020102025498287898684) (lf 918826693899681832))) (node (node (node (lf 2483200005) (lf 927853684363739212) (lf 2483200005) (lf 2483200005)) (node (lf 7583703087) (lf 9529753614) (lf 7583703087) (lf 7583703087)) (node (lf 65427317907479) (lf 129755526299716) (lf 65427317907479) (lf 65427317907479)) (lf 3227943)) (node (node (lf 17043571204107) (lf 5460866824533992112136) (lf 17043571204107) (lf 17043571204107)) (node (lf 16711622825) (lf 84672327663636) (lf 16711622825) (lf 16711622825)) (node (lf 1597603) (lf 137447141720114) (lf 1597603) (lf 1597603)) (lf 3285391)) (node (node (lf 118209782161559) (lf 8560036922513145774088) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548473) (lf 108861718052886) (lf 1548473) (lf 1548473)) (lf 1007735) (lf 927831143637172248)) (node (node (lf 270365) (lf 7305586270103599759372) (lf 270365) (lf 270365)) (node (lf 13758980293) (lf 13288128548) (lf 13758980293) (lf 13758980293)) (lf 17114710206) (lf 954857689941966892))) (node (node (node (lf 40133852274697) (lf 963886879429279828) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686353) (lf 111060204470286) (lf 16174686353) (lf 16174686353)) (node (lf 5973385241) (lf 137452510462026) (lf 5973385241) (lf 5973385241)) (lf 3408193)) (node (node (lf 927837190414786698) (lf 7231763262812585050120) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4094124077) (lf 129752305074196) (lf 4094124077) (lf 4094124077)) (node (lf 136355079848104) (lf 909835984299442246) (lf 136355079848104) (lf 136355079848104)) (lf 3506553)) (node (node (lf 828746454143238280) (lf 909801896485994504) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 116561924366530) (lf 7305793441184017317910) (lf 116561924366530) (lf 116561924366530)) (lf 8121147479) (lf 918823944650850332)) (node (node (lf 1384489) (lf 747674511876603916) (lf 1384489) (lf 1384489)) (node (lf 12322920488879339945998) (lf 1044943972181000228) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 3514795) (lf 1080959579020197934))) (node (node (node (lf 5033271307) (lf 7822176175558769311768) (lf 5033271307) (lf 5033271307)) (node (lf 34638307680295) (lf 7305793436785970806798) (lf 34638307680295) (lf 34638307680295)) (node (lf 138003407790235) (lf 891820483057057842) (lf 138003407790235) (lf 138003407790235)) (lf 3424585)) (node (node (lf 10134659219) (lf 8559955857719852957704) (lf 10134659219) (lf 10134659219)) (node (lf 12684992669) (lf 9224254823753788719124) (lf 12684992669) (lf 12684992669)) (node (lf 1135039063399415980) (lf 1126010965705277514) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3506559)) (node (node (lf 6862900449933387776138) (lf 7748542312855034740744) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 57729259970569) (lf 1062931983351250966) (lf 57729259970569) (lf 57729259970569)) (lf 69827377979451) (lf 918823944785068062)) (node (node (lf 1044931881915957384) (lf 8707745985290935238668) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1679561) (lf 1125991174495420454) (lf 1679561) (lf 1679561)) (lf 3457297) (lf 837769597188259894)))) (node (node (node (node (lf 1335435) (lf 1135009371618508858) (lf 1335435) (lf 1335435)) (node (lf 105015105872015) (lf 7748299121773691174926) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544200349672429617172) (lf 13288128562) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3490077)) (node (node (lf 81000834017453136196747268) (lf 409633) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8120639541) (lf 1044913186795225102) (lf 8120639541) (lf 8120639541)) (node (lf 6376054863) (lf 1062964968028782642) (lf 6376054863) (lf 6376054863)) (lf 3490139)) (node (node (lf 954862087250813074) (lf 909801896485879816) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819292319) (lf 891795194289356822) (lf 12819292319) (lf 12819292319)) (lf 62129856946281) (lf 1144003925214478352)) (node (node (lf 34636696870927) (lf 639588120819515404) (lf 34636696870927) (lf 34636696870927)) (node (lf 1486237360290619402) (lf 891797393312727066) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 139105000063164) (lf 981877088682983464))) (node (node (node (lf 1543577607) (lf 1080976071694614604) (lf 1543577607) (lf 1543577607)) (node (lf 3288670225) (lf 78073244712974) (lf 3288670225) (lf 3288670225)) (node (lf 118211661586583) (lf 111063962566726) (lf 118211661586583) (lf 118211661586583)) (lf 3522857)) (node (node (lf 43433863553039) (lf 630578717978099720) (lf 43433863553039) (lf 43433863553039)) (node (lf 67623924949019) (lf 882786895388770324) (lf 67623924949019) (lf 67623924949019)) (node (lf 66528037642281) (lf 7748542345840383574084) (lf 66528037642281) (lf 66528037642281)) (lf 3441009)) (node (node (lf 963870386017198226) (lf 9127215112) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1614019) (lf 129752439291926) (lf 1614019) (lf 1614019)) (lf 1007667) (lf 1080953530968047640)) (node (node (lf 29140078370853) (lf 6125012663782550487052) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713566560397) (lf 15838576676) (lf 112713566560397) (lf 112713566560397)) (lf 1056881) (lf 1116987276527599660))) (node (node (node (lf 79791760605869319544422404) (lf 1080981569252753494) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1378133375436881971) (lf 130851414065166) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1794139) (lf 14093828178) (lf 1794139) (lf 1794139)) (lf 3522881)) (node (node (lf 10035172900632860393480) (lf 8707502788712033533960) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4094074909) (lf 882786895388885012) (lf 4094074909) (lf 4094074909)) (node (lf 16846282987) (lf 8781695123058330501190) (lf 16846282987) (lf 16846282987)) (lf 3375485)) (node (node (lf 101165338624136) (lf 1071931485487251464) (lf 101165338624136) (lf 101165338624136)) (node (lf 1468216364308684806) (lf 7748524306153106620438) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 66528440148023) (lf 1080953531236483100)) (node (node (lf 57727112241189) (lf 111060070252556) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893197967) (lf 129750291808292) (lf 13893197967) (lf 13893197967)) (lf 3293449) (lf 819754099167117364))) (node (node (node (lf 9597722763) (lf 9298113862040845713436) (lf 9597722763) (lf 9597722763)) (node (lf 65424633258007) (lf 8707745986390446866446) (lf 65424633258007) (lf 65424633258007)) (node (lf 137453651968154) (lf 1062957271447273522) (lf 137453651968154) (lf 137453651968154)) (lf 3195211)) (node (node (lf 14161207443) (lf 675614713312362504) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 891794097999233044) (lf 1564735) (lf 1564735)) (node (lf 1957999) (lf 1126015363751788626) (lf 1957999) (lf 1957999)) (lf 734173610343907344)) (node (node (lf 1286173) (lf 909801899438981128) (lf 1286173) (lf 1286173)) (node (lf 13490512069) (lf 747682203894595610) (lf 13490512069) (lf 13490512069)) (lf 140204713140443) (lf 981874339568369694)) (node (node (lf 59927477723173) (lf 891789699952721932) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646737) (lf 7748524314949199642662) (lf 1646737) (lf 1646737)) (lf 3277077) (lf 927848737836482614)))) (node (node (node (node (lf 106663500726410) (lf 927851485340483656) (lf 106663500726410) (lf 106663500726410)) (node (lf 1071961176731410598) (lf 6124994650483552600078) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295802005) (lf 15838576690) (lf 14295802005) (lf 14295802005)) (lf 3490079)) (node (node (lf 112711552868493) (lf 14093918290) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639157) (lf 1125977980356444174) (lf 12416639157) (lf 12416639157)) (node (lf 6375989279) (lf 1062977062656868402) (lf 6375989279) (lf 6375989279)) (lf 3440993)) (node (node (lf 47830836387863) (lf 1071931485487136776) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325151) (lf 747680004871340054) (lf 17114325151) (lf 17114325151)) (lf 132507192107241) (lf 774708756306296856)) (node (node (lf 105014032031895) (lf 666609714020384780) (lf 105014032031895) (lf 105014032031895)) (node (lf 1679437) (lf 1125984577426210842) (lf 1679437) (lf 1679437)) (lf 115457138711704186634747998) (lf 1144006675268616232))) (node (node (node (lf 2617368583) (lf 954876381639639118) (lf 2617368583) (lf 2617368583)) (node (lf 11879702697) (lf 7453232281387094294542) (lf 11879702697) (lf 11879702697)) (node (lf 14430027926) (lf 130855172161606) (lf 14430027926) (lf 14430027926)) (lf 3375413)) (node (node (lf 81605370723245044522893318) (lf 8707493781512778776584) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 138001394393243) (lf 8560036929110215540756) (lf 138001394393243) (lf 138001394393243)) (node (lf 1621357445551554600) (lf 8781695121958818873412) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3539313)) (node (node (lf 84626873552489231146975240) (lf 115457848393736) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1613893) (lf 882787994900512790) (lf 1613893) (lf 1613893)) (lf 16980582581) (lf 734173611149213724)) (node (node (lf 1368103) (lf 1044912086343516172) (lf 1368103) (lf 1368103)) (node (lf 15906480269) (lf 107756703334436) (lf 15906480269) (lf 15906480269)) (lf 3260675) (lf 819750800632234030))) (node (node (node (lf 92369178460297) (lf 1080983768276009050) (lf 92369178460297) (lf 92369178460297)) (node (lf 31339638464533) (lf 891790796242960398) (lf 31339638464533) (lf 31339638464533)) (node (lf 50033349713947) (lf 15570223208) (lf 50033349713947) (lf 50033349713947)) (lf 3227973)) (node (node (lf 79724190736521) (lf 666607514057605128) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107741) (lf 1044916484390141972) (lf 8389107741) (lf 8389107741)) (node (lf 68727060930637) (lf 1071965570885075014) (lf 68727060930637) (lf 68727060930637)) (lf 3473789)) (node (node (lf 50031738724379) (lf 8560172030501967134728) (lf 50031738724379) (lf 50031738724379)) (node (lf 113263121064130) (lf 7748542320551616135190) (lf 113263121064130) (lf 113263121064130)) (lf 2039929) (lf 756694358199435294)) (node (node (lf 26940786647049) (lf 9396207628) (lf 26940786647049) (lf 26940786647049)) (node (lf 113813078204559) (lf 108862791794726) (lf 113813078204559) (lf 113813078204559)) (lf 3293453) (lf 927840490224205876))) (node (node (node (lf 13624270987) (lf 9372026949020989390894) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 8560181040999756775438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369947) (lf 909835981346619442) (lf 8389369947) (lf 8389369947)) (lf 3391821)) (node (node (lf 29139004497941) (lf 7305586267904576503816) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523341883) (lf 909808496508747796) (lf 8523341883) (lf 8523341883)) (node (lf 69826438094895) (lf 1071986461606002796) (lf 69826438094895) (lf 69826438094895)) (lf 810737552788455440)) (node (node (lf 85837127663781805736280084) (lf 9224317867551502254088) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13490512009) (lf 747682208457998362) (lf 13490512009) (lf 13490512009)) (lf 1144052860663447770) (lf 1144003926154002462)) (node (node (lf 130304812884109) (lf 8707908114877520871436) (lf 130304812884109) (lf 130304812884109)) (node (lf 50033618231379) (lf 8707773021182350671910) (lf 50033618231379) (lf 50033618231379)) (lf 3293463) (lf 1080963977066709046)))) (node (node (node (node (lf 4630585349) (lf 1080973872671359048) (lf 4630585349) (lf 4630585349)) (node (lf 1450033) (lf 8781325797102559870990) (lf 1450033) (lf 1450033)) (node (lf 65426781003847) (lf 108864805060676) (lf 65426781003847) (lf 65426781003847)) (lf 3260709)) (node (node (lf 918828891648401546) (lf 107760058925089) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416622761) (lf 7305586274501646270484) (lf 12416622761) (lf 12416622761)) (node (lf 1056863) (lf 1071986461069115442) (lf 1056863) (lf 1056863)) (lf 3539297)) (node (node (lf 10256777031044749778950) (lf 7231871349203642138632) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 96718788214909369626001440) (lf 8781397859094644441110) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16175177961) (lf 837759151089598488)) (node (node (lf 104464276209814) (lf 8781316788803793485836) (lf 104464276209814) (lf 104464276209814)) (node (lf 59929625469003) (lf 1071947978161569828) (lf 59929625469003) (lf 59929625469003)) (lf 140204578824383) (lf 837764099630121004))) (node (node (node (lf 4765048839) (lf 1117005968225271886) (lf 4765048839) (lf 4765048839)) (node (lf 11879686289) (lf 9224119712466432475150) (lf 11879686289) (lf 11879686289)) (node (lf 8120901719) (lf 127556905664586) (lf 8120901719) (lf 8120901719)) (lf 3359035)) (node (node (lf 113811198713999) (lf 639585916293333000) (lf 113811198713999) (lf 113811198713999)) (node (lf 137451571470490) (lf 107762072190996) (lf 137451571470490) (lf 137451571470490)) (node (lf 136904835670185) (lf 1126007667170394180) (lf 136904835670185) (lf 136904835670185)) (lf 3408249)) (node (node (lf 84122774184073) (lf 9127772168) (lf 84122774184073) (lf 84122774184073)) (node (lf 1459212463857246212) (lf 1044917583901769750) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 16913465524) (lf 810737553593761820)) (node (node (lf 1324087980348203014) (lf 7231871351402665394188) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 43435743043599) (lf 7919255588) (lf 43435743043599) (lf 43435743043599)) (lf 3326211) (lf 927837191689322542))) (node (node (node (lf 900812294652559497) (lf 1135043456478969976) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 103366442524820) (lf 1062927584633176078) (lf 103366442524820) (lf 103366442524820)) (node (lf 104576584825608357357895706) (lf 137454792163436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3211591)) (node (node (lf 9731940489) (lf 7231790284410349322248) (lf 9731940489) (lf 9731940489)) (node (lf 16980091067) (lf 7453367392674450538516) (lf 16980091067) (lf 16980091067)) (node (lf 139104396091565) (lf 8781695125257353756746) (lf 139104396091565) (lf 139104396091565)) (lf 3383707)) (node (node (lf 102815008792731) (lf 8560181037701221892104) (lf 102815008792731) (lf 102815008792731)) (node (lf 48933166964805) (lf 945838393039405078) (lf 48933166964805) (lf 48933166964805)) (lf 16712016057) (lf 819744752982736926)) (node (node (lf 128104984289417) (lf 945832893065084940) (lf 128104984289417) (lf 128104984289417)) (node (lf 1695949) (lf 882796790993535014) (lf 1695949) (lf 1695949)) (lf 3293455) (lf 1080962877555081268))) (node (node (node (lf 24740152582155) (lf 747672313591545864) (lf 24740152582155) (lf 24740152582155)) (node (lf 101167352037526) (lf 8560199055398266290190) (lf 101167352037526) (lf 101167352037526)) (node (lf 6241820701) (lf 1071965570347876402) (lf 6241820701) (lf 6241820701)) (lf 3440975)) (node (node (lf 10182981059645284720644) (lf 675614718815289352) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4228243487) (lf 8781713109969049321492) (lf 4228243487) (lf 4228243487)) (lf 140203907735727) (lf 918823943845543952)) (node (node (lf 103914386186389) (lf 9224416946743304585224) (lf 103914386186389) (lf 103914386186389)) (node (lf 128106595131529) (lf 108861986488346) (lf 128106595131529) (lf 128106595131529)) (lf 14020102025499227553884) (lf 810740302842593320)) (node (node (lf 1062952877965025420) (lf 9224434963340837355532) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 981902380739748034) (lf 9224317884044176670758) (lf 981902380739748034) (lf 981902380739748034)) (lf 3424537) (lf 900822190994817082))))) (node (node (node (node (node (lf 90119) (lf 981886984287633466) (lf 90119) (lf 90119)) (node (lf 61026049777679) (lf 7231790287708884205582) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 9224443984833743274022) (lf 1744981) (lf 1744981)) (lf 3375389)) (node (node (lf 42334217707533) (lf 675618018088370190) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825655833) (lf 8781596013080202592270) (lf 3825655833) (lf 3825655833)) (node (lf 6376087631) (lf 111058593857586) (lf 6376087631) (lf 6376087631)) (lf 3424599)) (node (node (lf 117110136348821) (lf 74770146426888) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819325087) (lf 693636809342795798) (lf 12819325087) (lf 12819325087)) (lf 1144046262788145326) (lf 1080953530431176720)) (node (node (lf 103364630315148) (lf 7748272099076415275020) (lf 103364630315148) (lf 103364630315148)) (node (lf 12175256455500821782538) (lf 130852219371546) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 16980599021) (lf 927833893154439208))) (node (node (node (lf 4630683653) (lf 954875282128011340) (lf 4630683653) (lf 4630683653)) (node (lf 3288703017) (lf 78068681310222) (lf 3288703017) (lf 3288703017)) (node (lf 65426780905495) (lf 130855037943876) (lf 65426780905495) (lf 65426780905495)) (lf 3260711)) (node (node (lf 17043571204103) (lf 630578717038575624) (lf 17043571204103) (lf 17043571204103)) (node (lf 16711622809) (lf 693635709831168020) (lf 16711622809) (lf 16711622809)) (node (lf 15705063586) (lf 7748524331441874059332) (lf 15705063586) (lf 15705063586)) (lf 3309935)) (node (node (lf 118209782210711) (lf 8707610875103090622472) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548465) (lf 111060741341206) (lf 1548465) (lf 1548465)) (lf 974931) (lf 954852741401444376)) (node (node (lf 270361) (lf 7748308127873434304524) (lf 270361) (lf 270361)) (node (lf 15906480331) (lf 13556596772) (lf 15906480331) (lf 15906480331)) (lf 1056895) (lf 963864889196724268))) (node (node (node (lf 40134926016521) (lf 1080980469741125716) (lf 40134926016521) (lf 40134926016521)) (node (lf 32439284441139) (lf 115458251046926) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120901705) (lf 127557442535506) (lf 8120901705) (lf 8120901705)) (lf 3440961)) (node (node (lf 927837191354310794) (lf 7305550239107557474312) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4094124061) (lf 130851816718356) (lf 4094124061) (lf 4094124061)) (node (lf 16040960235) (lf 8560235114981610897478) (lf 16040960235) (lf 16040960235)) (lf 3539321)) (node (node (lf 84122707067016) (lf 945830694041829384) (lf 84122707067016) (lf 84122707067016)) (node (lf 1630279) (lf 7748515298953851863062) (lf 1630279) (lf 1630279)) (lf 8121147447) (lf 927831143905607708)) (node (node (lf 26940786663461) (lf 9395650572) (lf 26940786663461) (lf 26940786663461)) (node (lf 12322920488879339913230) (lf 1062977062656868388) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 3547567) (lf 1116988376039227438))) (node (node (node (lf 1812062219) (lf 7896026202248525037592) (lf 1812062219) (lf 1812062219)) (node (lf 65425170161715) (lf 7453367389375915655182) (lf 65425170161715) (lf 65425170161715)) (node (lf 137453652033738) (lf 909834881834975282) (lf 137453652033738) (lf 137453652033738)) (lf 3457353)) (node (node (lf 10403094675) (lf 8707529810309797806088) (lf 10403094675) (lf 10403094675)) (node (lf 16980091053) (lf 7453376399873705295892) (lf 16980091053) (lf 16980091053)) (node (lf 1080994218401956012) (lf 1044950570190569554) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3539327)) (node (node (lf 8043492070650799079562) (lf 8560199052099731406856) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12101460469257547055112) (lf 1071939182606008342) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 68727731871803) (lf 927831144039825438)) (node (node (lf 1044936279962468488) (lf 882782500697964556) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1974477) (lf 7453367402570055188518) (lf 1974477) (lf 1974477)) (lf 3490065) (lf 900819991971561526)))) (node (node (node (node (lf 1597579) (lf 1144016570873266234) (lf 1597579) (lf 1597579)) (node (lf 131403384938639) (lf 8559955861018387841038) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916741) (lf 13556596786) (lf 14295916741) (lf 14295916741)) (lf 3359007)) (node (node (lf 112709673787531) (lf 1056818) (lf 112709673787531) (lf 112709673787531)) (node (lf 3825541145) (lf 8781713106670514438158) (lf 3825541145) (lf 3825541145)) (node (lf 8523604055) (lf 1071972167417741362) (lf 8523604055) (lf 8523604055)) (lf 3318163)) (node (node (lf 954862087519248530) (lf 945830694041714696) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 17114325175) (lf 1044917583901655062) (lf 17114325175) (lf 17114325175)) (lf 13577380161132323242032) (lf 734172511369134104)) (node (node (lf 86441664369572614550798350) (lf 666609713080860684) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8634004080183119200394) (lf 945840589646479386) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2089087) (lf 1080956280485314600))) (node (node (node (lf 2617319431) (lf 1117004868713644108) (lf 2617319431) (lf 2617319431)) (node (lf 7583703081) (lf 91268994875406) (lf 7583703081) (lf 7583703081)) (node (lf 14430126278) (lf 115462009143366) (lf 14430126278) (lf 14430126278)) (lf 3457325)) (node (node (lf 43433863667727) (lf 7231754255613330292744) (lf 43433863667727) (lf 43433863667727)) (node (lf 11585104751533025091634) (lf 1044916484390027284) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 62129453998121) (lf 909834884787814468) (lf 62129453998121) (lf 62129453998121)) (lf 3457393)) (node (node (lf 963870386419851410) (lf 107761266884616) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1630403) (lf 130851950936086) (lf 1630403) (lf 1630403)) (lf 679987) (lf 1116982327987077144)) (node (node (lf 1315075283132653572) (lf 84671790792716) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 130305886871693) (lf 15972810788) (lf 130305886871693) (lf 130305886871693)) (lf 3162371) (lf 1135001675037114412))) (node (node (node (lf 92919001391241) (lf 1117010366271782998) (lf 92919001391241) (lf 92919001391241)) (node (lf 1482805) (lf 9530425358) (lf 1482805) (lf 1482805)) (node (lf 51133398212635) (lf 137453047332946) (lf 51133398212635) (lf 51133398212635)) (lf 3547567)) (node (node (lf 10035244966473436872716) (lf 8781289765007005958152) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 8389107765) (lf 891794094777843732) (lf 8389107765) (lf 8389107765)) (node (lf 16040943819) (lf 1044943973120802886) (lf 16040943819) (lf 16040943819)) (lf 3391869)) (node (node (lf 1269787) (lf 74774709944328) (lf 1269787) (lf 1269787)) (node (lf 1468220762355195910) (lf 8560181045397803286550) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 8523800631) (lf 1116982328255512604)) (node (node (lf 26940786663433) (lf 115458116829196) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714439) (lf 130849803452452) (lf 16040714439) (lf 16040714439)) (lf 3326217) (lf 837768497676632116))) (node (node (node (lf 10403029131) (lf 7379517371482252951582) (lf 10403029131) (lf 10403029131)) (node (lf 34638307581975) (lf 8781532962685419290638) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126020317460381850) (lf 1071964470836232242) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3244363)) (node (node (lf 14161240211) (lf 6124994647185017716744) (lf 14161240211) (lf 14161240211)) (node (lf 4228341815) (lf 7748542319452104507412) (lf 4228341815) (lf 4228341815)) (node (lf 69826572574799) (lf 1062977063327989864) (lf 69826572574799) (lf 69826572574799)) (lf 756694357259911184)) (node (node (lf 15944730714125) (lf 8560235080896750436360) (lf 15944730714125) (lf 15944730714125)) (node (lf 128106595147973) (lf 7453232287984164061210) (lf 128106595147973) (lf 128106595147973)) (lf 140204713140411) (lf 1080953531370700830)) (node (node (lf 59926403915789) (lf 8707809035685718540300) (lf 59926403915789) (lf 59926403915789)) (node (lf 1974417) (lf 8560181054193896308774) (lf 1974417) (lf 1974417)) (lf 3293461) (lf 954863187500105782)))) (node (node (node (node (lf 872488965) (lf 954873083104755784) (lf 872488965) (lf 872488965)) (node (lf 1071953480082833550) (lf 82472901722126) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 117112082825364) (lf 15972810802) (lf 117112082825364) (lf 117112082825364)) (lf 3522847)) (node (node (lf 112711552966797) (lf 15972966510) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639145) (lf 82473304375316) (lf 12416639145) (lf 12416639145)) (node (lf 8523603999) (lf 1071984262045827122) (lf 8523603999) (lf 8523603999)) (lf 3473761)) (node (node (lf 47832447000599) (lf 74774709829640) (lf 47832447000599) (lf 47832447000599)) (node (lf 516157) (lf 7305658333195195957270) (lf 516157) (lf 516157)) (lf 16175194349) (lf 783715955561054232)) (node (node (lf 105014032031887) (lf 7231790286609372577804) (lf 105014032031887) (lf 105014032031887)) (node (lf 51132458688581) (lf 91262820859940) (lf 51132458688581) (lf 51132458688581)) (lf 115457138711704186634616894) (lf 783720904101576748))) (node (node (node (lf 4764852231) (lf 963883580894396494) (lf 4764852231) (lf 4764852231)) (node (lf 11879702673) (lf 8560036925811680657422) (lf 11879702673) (lf 11879702673)) (node (lf 118211594469526) (lf 13288521798) (lf 118211594469526) (lf 118211594469526)) (lf 3391797)) (node (node (lf 87420906365067) (lf 630578722541502472) (lf 87420906365067) (lf 87420906365067)) (node (lf 138001528610971) (lf 8707610881700160389140) (lf 138001528610971) (lf 138001528610971)) (node (lf 1621361843598065704) (lf 1044942873609175108) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3539315)) (node (node (lf 84628054252200188107210772) (lf 127552476479496) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 46734412161093) (lf 891795194289471510) (lf 46734412161093) (lf 46734412161093)) (lf 16711852213) (lf 756694358065217564)) (node (node (lf 30239724216359) (lf 1062926485121433612) (lf 30239724216359) (lf 30239724216359)) (node (lf 1062962225558880396) (lf 108856349179940) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3285391) (lf 837765199141748782))) (node (node (node (lf 109961364504713) (lf 1117024659922944112) (lf 109961364504713) (lf 109961364504713)) (node (lf 11363464596172608782356) (lf 909805195020877838) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 67626072694811) (lf 137454523727976) (lf 67626072694811) (lf 67626072694811)) (lf 3293509)) (node (node (lf 9731956877) (lf 6124985639985762959368) (lf 9731956877) (lf 9731956877)) (node (lf 12685107381) (lf 1071938082557018132) (lf 12685107381) (lf 12685107381)) (node (lf 68727060930605) (lf 8560235117180634153034) (lf 68727060930605) (lf 68727060930605)) (lf 3506557)) (node (node (lf 50031738740763) (lf 8707745983091911983112) (lf 50031738740763) (lf 50031738740763)) (node (lf 117661167575234) (lf 8560199059796312801302) (lf 117661167575234) (lf 117661167575234)) (lf 13872528070710259286072) (lf 774708756708950046)) (node (node (lf 57727112224777) (lf 137448349712396) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532717199) (lf 111061815083046) (lf 131405532717199) (lf 131405532717199)) (lf 3326221) (lf 954862087988478004))) (node (node (node (lf 13624369291) (lf 7896107283534492270646) (lf 13624369291) (lf 13624369291)) (node (lf 855785096552431766) (lf 8781541969884674048014) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 6241869853) (lf 945864778902454322) (lf 6241869853) (lf 6241869853)) (lf 3457357)) (node (node (lf 46731190542357) (lf 7453160220494521352200) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228309039) (lf 8560235087493820203028) (lf 4228309039) (lf 4228309039)) (node (lf 1648379043718479918) (lf 1126030756914577518) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 819744752043212816)) (node (node (lf 85837127663781805736280076) (lf 8707908112678497615880) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 128106595147913) (lf 9224119719063502241818) (lf 128106595147913) (lf 128106595147913)) (lf 1144052860663447738) (lf 774711505823563816)) (node (node (lf 103365905588364) (lf 1044912087283597324) (lf 103365905588364) (lf 103365905588364)) (node (lf 6107603027) (lf 8781559997477323096102) (lf 6107603027) (lf 6107603027)) (lf 3326231) (lf 1116992774085738550)))) (node (node (node (node (lf 1409392645) (lf 1117002669690388552) (lf 1409392645) (lf 1409392645)) (node (lf 3288719405) (lf 675618017350172686) (lf 3288719405) (lf 3288719405)) (node (lf 47834326425623) (lf 111063828348996) (lf 47834326425623) (lf 47834326425623)) (lf 3309861)) (node (node (lf 918828892453707914) (lf 115456640434209) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416622745) (lf 7453160227091591118868) (lf 12416622745) (lf 12416622745)) (node (lf 778273) (lf 129750291808306) (lf 778273) (lf 778273)) (lf 3178857)) (node (node (lf 10256777044239291965446) (lf 7305658325498614562824) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564861) (lf 747680009434742806) (lf 1564861) (lf 1564861)) (lf 16175177905) (lf 878304192119652376)) (node (node (lf 104464276209806) (lf 666609718583787532) (lf 104464276209806) (lf 104464276209806)) (node (lf 59928551710733) (lf 91267384262692) (lf 59928551710733) (lf 59928551710733)) (lf 17114808558) (lf 900814494413422636))) (node (node (node (lf 1122313) (lf 1135020366734786638) (lf 1122313) (lf 1122313)) (node (lf 16174686381) (lf 9529868302) (lf 16174686381) (lf 16174686381)) (node (lf 5973401625) (lf 129755928952906) (lf 5973401625) (lf 5973401625)) (lf 3391803)) (node (node (lf 113811198828687) (lf 6124958618387998687240) (lf 113811198828687) (lf 113811198828687)) (node (lf 137451705688218) (lf 108861583835156) (lf 137451705688218) (lf 137451705688218)) (node (lf 136355549880520) (lf 7748542346939895201862) (lf 136355549880520) (lf 136355549880520)) (lf 3424633)) (node (node (lf 101715094462613) (lf 137448081276936) (lf 101715094462613) (lf 101715094462613)) (node (lf 954875284611965122) (lf 1062931982679687190) (lf 954875284611965122) (lf 954875284611965122)) (lf 138555109834932) (lf 819744752848519196)) (node (node (lf 95668787273890) (lf 7453232280287582666764) (lf 95668787273890) (lf 95668787273890)) (node (lf 52232104534031) (lf 1044942872669356068) (lf 52232104534031) (lf 52232104534031)) (lf 3350935) (lf 954858789453594670))) (node (node (node (lf 1138699) (lf 1144050655733727352) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 1071934784022134798) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 15972876398) (lf 138003407855819) (lf 138003407855819)) (lf 3227975)) (node (node (lf 11879456909) (lf 7305577260705321746440) (lf 11879456909) (lf 11879456909)) (node (lf 12685058221) (lf 7748515297854340235284) (lf 12685058221) (lf 12685058221)) (node (lf 132507057627309) (lf 1044946172144058442) (lf 132507057627309) (lf 132507057627309)) (lf 3408255)) (node (node (lf 120407194837147) (lf 8707754990291166740488) (lf 120407194837147) (lf 120407194837147)) (node (lf 57729259987013) (lf 1044917584841736214) (lf 57729259987013) (lf 57729259987013)) (lf 16712007864) (lf 837759151492251678)) (node (node (lf 128105521160329) (lf 1062926485121548300) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695945) (lf 891803990382493734) (lf 1695945) (lf 1695945)) (lf 3375377) (lf 1116991674574110772))) (node (node (node (lf 42332338626571) (lf 666609719321985036) (lf 42332338626571) (lf 42332338626571)) (node (lf 104465886920854) (lf 8707773007988211138574) (lf 104465886920854) (lf 104465886920854)) (node (lf 8389369933) (lf 108859570569266) (lf 8389369933) (lf 8389369933)) (lf 3457359)) (node (node (lf 10182981059645553156100) (lf 84671522357256) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8523341871) (lf 1062930883839623188) (lf 8523341871) (lf 8523341871)) (lf 140203773255855) (lf 927831143100301328)) (node (node (lf 103914386186381) (lf 639588115316588556) (lf 103914386186381) (lf 103914386186381)) (node (lf 15638012041) (lf 111061009776666) (lf 15638012041) (lf 15638012041)) (lf 14020102025499227553852) (lf 819747502097350696)) (node (node (lf 129754989961356) (lf 1071933685047869452) (lf 129754989961356) (lf 129754989961356)) (node (lf 8043744303020015894674) (lf 8707908129171172032550) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3473689) (lf 918836589504331834))))) (node (node (node (node (node (lf 141837671120900) (lf 1080966176089964602) (lf 141837671120900) (lf 141837671120900)) (node (lf 11142328850567662002190) (lf 7305577264003856629774) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 46734814781461) (lf 1125991174495977510) (lf 46734814781461) (lf 46734814781461)) (lf 3391773)) (node (node (lf 42334217805837) (lf 882787998994300950) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639543) (lf 945833994992893966) (lf 8120639543) (lf 8120639543)) (node (lf 8523604059) (lf 1126010965704917042) (lf 8523604059) (lf 8523604059)) (lf 3359067)) (node (node (lf 810733705035423890) (lf 882780298319003656) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 17114325179) (lf 693636813906198550) (lf 17114325179) (lf 17114325179)) (lf 1144045712696787118) (lf 1116982327450206224)) (node (node (lf 1302559) (lf 8707502790911056789516) (lf 1302559) (lf 1302559)) (node (lf 1486230763086635018) (lf 10335731738) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 16980598973) (lf 954855490918711336))) (node (node (node (lf 4630814725) (lf 963882481382768716) (lf 4630814725) (lf 4630814725)) (node (lf 3288702993) (lf 1044913185855143950) (lf 3288702993) (lf 3288702993)) (node (lf 103366625961301253300994070) (lf 13154304068) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3309863)) (node (node (lf 25840603766799) (lf 6124949611188743929864) (lf 25840603766799) (lf 25840603766799)) (node (lf 9150418326558640242840) (lf 747678904554389524) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1908841) (lf 8560181070686570725444) (lf 1908841) (lf 1908841)) (lf 3375473)) (node (node (lf 819742003801809042) (lf 8781397851398063046664) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1515697) (lf 115458787917846) (lf 1515697) (lf 1515697)) (lf 974899) (lf 963859940656201752)) (node (node (lf 270353) (lf 675616917838544908) (lf 270353) (lf 270353)) (node (lf 13758980237) (lf 14093533220) (lf 13758980237) (lf 13758980237)) (lf 1056893) (lf 981879287706239020))) (node (node (node (lf 40134926082057) (lf 1144030864524427348) (lf 40134926082057) (lf 40134926082057)) (node (lf 3691421747) (lf 127552879132686) (lf 3691421747) (lf 3691421747)) (node (lf 5973286937) (lf 129756465823826) (lf 5973286937) (lf 5973286937)) (lf 3473729)) (node (node (lf 1187857) (lf 7748272096877392019464) (lf 1187857) (lf 1187857)) (node (lf 8389107771) (lf 9933078548) (lf 8389107771) (lf 8389107771)) (node (lf 16846266603) (lf 945864781318471750) (lf 16846266603) (lf 16846266603)) (lf 3187075)) (node (node (lf 101165338640532) (lf 1044909887320375304) (lf 101165338640532) (lf 101165338640532)) (node (lf 47834058006599) (lf 882787998256103446) (lf 47834058006599) (lf 47834058006599)) (lf 69827109511255) (lf 954852741669879836)) (node (node (lf 31338833174565) (lf 107761535320076) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893198023) (lf 1071984262045827108) (lf 13893198023) (lf 13893198023)) (lf 3178761) (lf 1135002774548742190))) (node (node (node (lf 5033287691) (lf 7822338307344378200092) (lf 5033287691) (lf 5033287691)) (node (lf 30239992635415) (lf 7748515294555805351950) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410617757850) (lf 945863679390810162) (lf 120410617757850) (lf 120410617757850)) (lf 3539273)) (node (node (lf 14161191059) (lf 8781316786604770230280) (lf 14161191059) (lf 14161191059)) (node (lf 16980091037) (lf 7748524305053594992660) (lf 16980091037) (lf 16980091037)) (node (lf 1135037413930401964) (lf 1062964968700084306) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 734170311808974864)) (node (node (lf 8043618171440365453450) (lf 8707773004689676255240) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12101532535098123534344) (lf 1125982378402955286) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 8523833403) (lf 954852741804097566)) (node (node (lf 1417261) (lf 9224254819355742208012) (lf 1417261) (lf 1417261)) (node (lf 1679505) (lf 8560172046994641551398) (lf 1679505) (lf 1679505)) (lf 3522833) (lf 918834390481076278)))) (node (node (node (node (lf 1335443) (lf 918844286085726280) (lf 1335443) (lf 1335443)) (node (lf 131404458745999) (lf 8781316789903305113614) (lf 131404458745999) (lf 131404458745999)) (node (lf 117112149942421) (lf 14093533234) (lf 117112149942421) (lf 117112149942421)) (lf 3440927)) (node (node (lf 112710479093899) (lf 13154394180) (lf 112710479093899) (lf 112710479093899)) (node (lf 8120639529) (lf 1071934784559497230) (lf 8120639529) (lf 8120639529)) (node (lf 6376054815) (lf 115456640434226) (lf 6376054815) (lf 6376054815)) (lf 3375457)) (node (node (lf 1237015) (lf 1044909887320260616) (lf 1237015) (lf 1237015)) (node (lf 12819226783) (lf 82471291224086) (lf 12819226783) (lf 12819226783)) (lf 13577380161132323209264) (lf 734173610880778264)) (node (node (lf 86441664369572614550765582) (lf 6124985642184786214924) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8634058123378647646346) (lf 84670314594330) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 69827243729007) (lf 1116985077504344104))) (node (node (node (lf 4764803079) (lf 1135019267223158860) (lf 4764803079) (lf 4764803079)) (node (lf 7583703057) (lf 747675606824828942) (lf 7583703057) (lf 7583703057)) (node (lf 118211594469526) (lf 127556637229126) (lf 118211594469526) (lf 118211594469526)) (lf 3457327)) (node (node (lf 81605370651179753903570950) (lf 7748263089678137262088) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 94905178124558541550665754) (lf 81371779596308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66527500509225) (lf 8781596042767016542276) (lf 66527500509225) (lf 66527500509225)) (lf 3482023)) (node (node (lf 1253401) (lf 108860778528776) (lf 1253401) (lf 1253401)) (node (lf 1663171) (lf 10067296278) (lf 1663171) (lf 1663171)) (lf 1666398940255895602) (lf 1134996726496591896)) (node (node (lf 1315079681179164676) (lf 9395535884) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 15906480325) (lf 966692) (lf 15906480325) (lf 15906480325)) (lf 3195139) (lf 1144008874291871788))) (node (node (node (lf 110511187435657) (lf 1135024764781297750) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538661834789) (lf 137448483930126) (lf 33538661834789) (lf 33538661834789)) (node (lf 52232909840411) (lf 129757942218856) (lf 52232909840411) (lf 52232909840411)) (lf 3178821)) (node (node (lf 10035244966473436872712) (lf 639585921796259848) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 4094009373) (lf 909808493555761172) (lf 4094009373) (lf 4094009373)) (node (lf 16846250187) (lf 8781713137456840015942) (lf 16846250187) (lf 16846250187)) (lf 3416479)) (node (node (lf 32437673631771) (lf 1125974681821003784) (lf 32437673631771) (lf 32437673631771)) (node (lf 1468220762757849094) (lf 8707754997987748134934) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 7986667575) (lf 1134996726765027356)) (node (node (lf 31338833174537) (lf 129751768203276) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893165199) (lf 11140481062) (lf 13893165199) (lf 13893165199)) (lf 3178765) (lf 900818892459933748))) (node (node (node (lf 13624254603) (lf 7896107270340352737310) (lf 13624254603) (lf 13624254603)) (node (lf 65425170161703) (lf 882783600209592334) (lf 65425170161703) (lf 65425170161703)) (node (lf 6241869909) (lf 107760058925106) (lf 6241869909) (lf 6241869909)) (lf 3293515)) (node (node (lf 945840594210685075) (lf 82472499068936) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 4228341807) (lf 8560199058696801173524) (lf 4228341807) (lf 4228341807)) (node (lf 69826572574767) (lf 1071984262582747240) (lf 69826572574767) (lf 69826572574767)) (lf 774708755769425936)) (node (node (lf 85835946946058649289785356) (lf 8781596009781667708936) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 110514274869385) (lf 7748380193164053757978) (lf 110514274869385) (lf 110514274869385)) (lf 139105067032763) (lf 1116982328389730334)) (node (node (lf 11068532865974057410572) (lf 8781596011980690964492) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1080977173958426768) (lf 891803993603883046) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 3211543) (lf 963870386754863158)))) (node (node (node (node (lf 1409359877) (lf 963880282359513160) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176731410574) (lf 675618012786769934) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1761367) (lf 966706) (lf 1761367) (lf 1761367)) (lf 3178789)) (node (node (lf 774704907479523466) (lf 966689) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416639129) (lf 675621311321653268) (lf 12416639129) (lf 12416639129)) (node (lf 778333) (lf 127551268519986) (lf 778333) (lf 778333)) (lf 3490145)) (node (node (lf 47832447049751) (lf 1125974681820889096) (lf 47832447049751) (lf 47832447049751)) (node (lf 516145) (lf 7748380190965030502422) (lf 516145) (lf 516145)) (lf 16175194345) (lf 810737553325326360)) (node (node (lf 105014031999119) (lf 7305577262904345001996) (lf 105014031999119) (lf 105014031999119)) (node (lf 59928551710789) (lf 882796790993436708) (lf 59928551710789) (lf 59928551710789)) (lf 115457138711704186097745982) (lf 810742501865848876))) (node (node (node (lf 2617434119) (lf 981897979403911246) (lf 2617434119) (lf 2617434119)) (node (lf 16174686383) (lf 8781397854696597929998) (lf 16174686383) (lf 16174686383)) (node (lf 5973401685) (lf 137452242026566) (lf 5973401685) (lf 5973401685)) (lf 3424565)) (node (node (lf 96217938927759) (lf 5460875831733246869512) (lf 96217938927759) (lf 96217938927759)) (node (lf 104466222637210) (lf 747678909923115028) (lf 104466222637210) (lf 104466222637210)) (node (lf 136905372803273) (lf 1062957272118689860) (lf 136905372803273) (lf 136905372803273)) (lf 3252619)) (node (node (lf 84628054252200188107210760) (lf 129751499767816) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1459208065542299652) (lf 909809593067388950) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 16980287669) (lf 774708756574732316)) (node (node (lf 1324083581899038726) (lf 76973733085196) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1695823) (lf 127550328553508) (lf 1695823) (lf 1695823)) (lf 3293443) (lf 900815593925050414))) (node (node (node (lf 109962438246537) (lf 1135039058432458864) (lf 109962438246537) (lf 109962438246537)) (node (lf 11363464596172608667668) (lf 945833992576712718) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 67626072629275) (lf 130857722298476) (lf 67626072629275) (lf 67626072629275)) (lf 3342661)) (node (node (lf 9731956873) (lf 81372987424776) (lf 9731956873) (lf 9731956873)) (node (lf 12685107373) (lf 81371779710996) (lf 12685107373) (lf 12685107373)) (node (lf 62129722466349) (lf 8707809069770579001418) (lf 62129722466349) (lf 62129722466349)) (lf 3539325)) (node (node (lf 10404368998033204142090) (lf 7453376393276635529224) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 117661570228418) (lf 909809596020375574) (lf 117661570228418) (lf 117661570228418)) (lf 113643749955258445145505848) (lf 783715955963707422)) (node (node (lf 89464347826477860678582280) (lf 882782497342373900) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 131405532684431) (lf 129753513033766) (lf 131405532684431) (lf 131405532684431)) (lf 3211535) (lf 963869287243235380))) (node (node (node (lf 909811796654784651) (lf 9298113888429124780108) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 104465954168998) (lf 891790799464349710) (lf 104465954168998) (lf 104465954168998)) (node (lf 6241820749) (lf 1044943972181000242) (lf 6241820749) (lf 6241820749)) (lf 3490125)) (node (node (lf 46732801155093) (lf 8559964864919107715080) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309023) (lf 945837293527777300) (lf 4228309023) (lf 4228309023)) (lf 1648386740299874350) (lf 837759150552727568)) (node (node (lf 85837127663781805736230924) (lf 8781695088973470040072) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15638012101) (lf 10335174682) (lf 15638012101) (lf 15638012101)) (lf 1135045110511911098) (lf 783718705078321192)) (node (node (lf 129754989985965) (lf 8781713105571002810380) (lf 129754989985965) (lf 129754989985965)) (node (lf 6107619411) (lf 9224281855247157641254) (lf 6107619411) (lf 6107619411)) (lf 3375385) (lf 1135007172595253302)))) (node (node (node (node (lf 2483134469) (lf 1135017068199903304) (lf 2483134469) (lf 2483134469)) (node (lf 3288719401) (lf 84671925010446) (lf 3288719401) (lf 3288719401)) (node (lf 65426781003799) (lf 115461874925636) (lf 65426781003799) (lf 65426781003799)) (lf 3162407)) (node (node (lf 918828892453732493) (lf 127551268519969) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622837) (lf 8559964871516177481748) (lf 16711622837) (lf 16711622837)) (node (lf 12987084340327049003040) (lf 130849803452466) (lf 12987084340327049003040) (lf 12987084340327049003040)) (lf 3309929)) (node (node (lf 100615985504407) (lf 7453232278088559411208) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564857) (lf 10066739222) (lf 1564857) (lf 1564857)) (lf 16175145137) (lf 900809545872900120)) (node (node (lf 104464276177038) (lf 9224038646573628030988) (lf 104464276177038) (lf 104464276177038)) (node (lf 59928551661581) (lf 409636) (lf 59928551661581) (lf 59928551661581)) (lf 17114808510) (lf 918828892922937388))) (node (node (node (lf 13745036271623) (lf 1135020368882270286) (lf 13745036271623) (lf 13745036271623)) (node (lf 11879653521) (lf 107761669537806) (lf 11879653521) (lf 11879653521)) (node (lf 5973385289) (lf 130855440597066) (lf 5973385289) (lf 5973385289)) (lf 3350935)) (node (node (lf 783713206245908618) (lf 78074452492296) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1548349) (lf 111060607123476) (lf 1548349) (lf 1548349)) (node (lf 136355549880488) (lf 8560199086184591867974) (lf 136355549880488) (lf 136355549880488)) (lf 3449251)) (node (node (lf 101715094462601) (lf 882780298319118344) (lf 101715094462601) (lf 101715094462601)) (node (lf 112163609419970) (lf 1071939182068645910) (lf 112163609419970) (lf 112163609419970)) (lf 16644735156) (lf 837759151358033948)) (node (node (lf 100066833784994) (lf 8560036924712169029644) (lf 100066833784994) (lf 100066833784994)) (node (lf 61028197556239) (lf 107760058925092) (lf 61028197556239) (lf 61028197556239)) (lf 3449251) (lf 963865988708352046))) (node (node (node (lf 1006739467) (lf 1144052854756982908) (lf 1006739467) (lf 1006739467)) (node (lf 31339772796967) (lf 78073244827662) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 137454926381166) (lf 120410684874907) (lf 120410684874907)) (lf 3293511)) (node (node (lf 11879456905) (lf 7453151213295266594824) (lf 11879456905) (lf 11879456905)) (node (lf 12685058205) (lf 8781532965983954173972) (lf 12685058205) (lf 12685058205)) (node (lf 139104127393965) (lf 8781713139655863271498) (lf 139104127393965) (lf 139104127393965)) (lf 3441023)) (node (node (lf 120409073885339) (lf 8781541966586139164680) (lf 120409073885339) (lf 120409073885339)) (node (lf 40136939708425) (lf 9224416954439885979670) (lf 40136939708425) (lf 40136939708425)) (lf 2056315) (lf 878304192522305566)) (node (node (lf 828759099802173576) (lf 76973733199884) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1974479) (lf 1044926379994791974) (lf 1974479) (lf 1974479)) (lf 3408145) (lf 1135006073083625524))) (node (node (node (lf 42334217674763) (lf 675616918576742412) (lf 42334217674763) (lf 42334217674763)) (node (lf 1515577) (lf 8781559984283183562766) (lf 1515577) (lf 1515577)) (node (lf 6241755165) (lf 945866977925742642) (lf 6241755165) (lf 6241755165)) (lf 3391829)) (node (node (lf 99516339658901) (lf 8559982879317617229832) (lf 99516339658901) (lf 99516339658901)) (node (lf 8523341855) (lf 1071938083094380564) (lf 8523341855) (lf 8523341855)) (lf 1144046262788374734) (lf 954852740864573456)) (node (node (lf 86321998758028) (lf 6124958620587021942796) (lf 86321998758028) (lf 86321998758028)) (node (lf 1044945627757707400) (lf 115459056353306) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 14020102025499227422780) (lf 837761900606865448)) (node (node (lf 1433647) (lf 5534689832924518449166) (lf 1433647) (lf 1433647)) (node (lf 963886882651390098) (lf 8781695105466144456742) (lf 963886882651390098) (lf 963886882651390098)) (lf 3490073) (lf 927843788759089210))))))
set_option maxRecDepth 524288 in
private def p30879 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x160a2bdc5a70af516062d385808a1b16ac286463f8d321a2a309c6990c2516ee31f85ba8beb18fc2fa45d58c7e17522e6c63f0b9917ce34685f28bdb1a342f645d38d1a174a2e5c68d0b9519f6357867c8ceb1abc33a462f8d5e18ba316c6af0c591a1635f86848d031afc34046638d7e198a344c6cf0d1119ce36786728c7b1b3c31e46878db61a1a301c6a30c0517ae35185ea8ba31adc2e845c98d921722349c6c70d3914be35a852e893f1a6c24f46918d2a127a324c693093d191e348849e8637192418d45ad8c8e0c6a003c5ad000d16ee2dd80068b5f16bc0034dc9865634120c6c1a10319033e0d380ce831f06840c74da5834e37226a0c5ab1a81366e1988da4867f0cac19f438d865e0e321a1c32b06850ffe19883fe87fb0cc41fe43fb86620fea67bc5ab19ed0cf6195833c86ab0cb41aa4353865a0d4a200c3310801100e198840287230cbc1c841bd835206f21c7c32f071d06fe0d481be838306a40e046bd8656366a34bc2e30d2d192e18d849f0d7a192a326c31b0c9a192a6fbc191018134ae1eb835699d701ac069809a992301c46954bd397a63244651852d19d53246294852b191d2f4e29285270a46324210cc20517a5085610a83210431176603285d89beb10146f64df39a021862314c03b0c5137c60138ddc9a3b00d468e45b38b66001a6f7cd8f069537b601383388bb71a342ed4deb884a0d3a6f4c34f09ea1a8432e4cfb807634e467d46a18d6e1a826f3c06908ae0e2a6f2c1bb0b6f001c2db86269bc7007c0d646678076199a6f0c0e9032204b26efc039084a37761a7865b800e196c36485ae9a57064406246679a7e06ea2ecc189006202cc0038d2b0bb1180609c83670cce18026edc043044e02046d84dd98b5608b425685109baf13d41c3866f0d491836173858a8c0b063430686db0bba1814066831902e9143e2d5850e9bab04840cf4dd385a616026e8c3130b45373e0918dcd852e051a25bc4b70972015a1d0c3350741178e24f85e3031d0d9621f833506c905de0d182cf010205da6a9c33101ce354a314c6290371179e2f386678c9a199a6dbc0ed1b6d368607a847b1b41372e35885e58d3217926e4c22f0199369e2408da719fe160a6e3c32d06de0cfa6e2c1a50522112409a8dab0ab1370e24082d30b0605cc67fc6d50c171a643054615865a03ac67f45c58b8a18526e0c4ab051e36fe6a585109b7b05740604dbb87f210c235dc2d3090215fc35d85549b4306946d04db981d236de03680128c8b0c6c09b86450bf71afc2fd4db581ca004a6d9c645063536c60d2813901a236be2fd86bf0bc118e636d86389b5b35c40ba4dab8d8617fe34c85fe9b53048c0a44da785a605da6d2c0e707fd1a3e24f80cd0b821a522f1cda30d1d17062e085e28d4f1a9c6d1c6db0c19368609c860702ed18de31b82549b3f04ec071812a9b3b041429c4d9b86f60cfa32ac655035d36662e285e69b2f098c6a64d95866e19540d646078c0e1b3c2fc46ad8b821ab2332c6c10d5e1992315c5c50c55364e03a80129b230d346c7c3391b1b193c32c4d41845e144235dc6bb0d9b1b3c3664d3d9a8206e232ac61d0d1a195231bc6370d7e1b422e3c067070d012e003804b0b5a1b1c2e346298c5234f41a64d138662344a6c5c42b06ad36260768071002535e66ba8d7886af0cb41ab4d879ae205da6c2c06d013536062d2846f0ad2127c6c085949b07127c2cc8d818db21a3a6bfc3ff08cd33e6193831f19f135f616a82b69af7039408346438c860c6a6bcc1c103bd0d0619583409aef05e45634d758352077a6b9c06d012d1af62e2869a8b7f16fc35e4d71893e181c36786909ac335840b74697812a060a33fc6cf0cfd170e2e18697093d19de34c86768c830c6c2cc86410db31b6c36c45ef8d9217ba31ac6cf0c6935be12b831b0c6a1b3c3214d6d855630226b5c4c709cd35a611c82dd03e9359e16e82390651359626384a49ac70eec1a54d618c160c6c2e186489abf0cc420684009abb0a840a44d5b87260e1a2ebc5d70d9219aa6acc0b31aaa19726abc6231aab1adc2ec4d538822100231dc6db0c7535261988d489aa3132c2524d4981ce35221a8c32d06a116662d285989a9f1b3c3034d4d8b56143c6a5c31b0d5a1abc32345b584ce16d26a4c40f080118961338271182d17c624f86870db61a3a2dac1190be216d431281b88d071b6c3414d478d4e19e636d86789a8b18946a1c6a30be134e669c834a8cbf1a3432f4d2d9a5a0e2a2d8c5b1000d350630b861e8b73001c2dbc5b90b6d346668c834a8b7b16f43144d3f8c520d3c69ec5bd0cc134ee36485d69a73197c34686268cdb1adc33641b1804e06c2684c0071a1206c22f4c6c70bd134de01d81b89a6b00cc10281ba9a670d741a54d3182da007407e46178d8e185a2e7c6c70b9d34be1c48d2d800e19b4695c6b70b6134a6069806b0185349e01381ac9a4b0e5c01383891a2a0cda337c68d0cdd348e1cb83889a4301a41c54d1f877234761c58d1b869e3466680866a9a2f0e2419d8d158cd2193e363864e9a2710341a14d1187f214e2687c03704e206e2686c1af1a17001c684c6170d8e16b2683c02300d207b41ce816d0115341603580129a070e5c19d4d018d92196a67fc42b08051886364862099fb0ee41a74cfb807606ea67cc1a9042133de11684ad0a1d) (ReplayFast.packedGroup 6 0x89c326440b81ea04e4205867f0bf1191622482910c8936fe1178dbe8d9f1b3c6a04f53805e0d327a8c4c509493d3e117850c82eb33fc0ba46098c1203427a3c4730aca116a146c28d1e8d3d360ff80be9e97129c2ac4ec7892a3b1a7a4c4cf09493d1e020822b1b6736cc09c463980f20342139c63904e53d16324868508513d0e32686c50aa93d062e085ac9c4704441428e23031d3cfe79a803b0cc20d2a6e6c0e701d607640df8dcd00b13cf614e810302953cee0ae81829e7304940cd4f3780ca16ea79ac03b0b753b9e1df82051dcd3cce1aa83dd06ad3cc616e825a9e5f00040c481189e5b0b9411881f49e570e3c794c3db07213c9e26385850aed3bc600d8ef09e4b19c41c54f23880a0432790c1f90f3d186e2f5861a9bc707b46f14f1f84ee049a6d9c5fb1b653c7624a82ff03193c6e169857e9e3305d430480cc9e2f0a5c0df407180e20644074818502c507f61ba835283f307e419281fc9e2b00d41dd8ddc9e2701641f580529a670f046994f11845e143a787c30f09f6168a6d7c291089204dc6d780ce9e1b11dc3244f0b872a1922784c2910aa93c1e182819c9e0b01ac10580bf06160702781c07307a60e32780c3e907da015a77fc0ed181d0f5626683d507193bee77d8eff077e0f046394eff99060eec63d4efd8626067277dca5d14a60ee452a4ef98ae2167a747c3111d1d3bde1f183529deb0e6419b4ef38732345419d4c77841a07022e6c5cd009131a663b835f18d117362e686569de30d7c19b4eef88ba100a776c1d903793bae1df838a9dd3194c33685c69dcf0e2c2eb80b29dcb08e416b83289dc70ae40b14ee186ba12cc1a5865f0d3d17d608e834f0bea198276fc45d071d3a4e1338e929dbb0b8c0c04edb886210440a3464385da0a043214ed98902021c26c817519fe160276bc28b0aa905c604181709dab0c342cf4ed3854a052a303c60702693b4622e838f00121002766c5131d9a3b3e18884fe9d9b144c2814df98a26139215ec0311a7617bc0598df902390aee15d831d05793b2e01a834a8cab009c32a83389d931e443c684d50ee93b1e17f85969d8b03b423081649d870fe42334ec1894215cc0b085749d7f034c02a46098b82182275ec2d3090205d430586d50afd3aee35686c09d73143c6e580ce9d6f109413886289d6b01c46fb45e78bce0d9a759c027066d3ac6036817901393abe0e486289d5b01bc1d5838c9d57010c6d84dad85a6020c6d64ea983460b3c0438dac9d4f08840c680cf1d4b17043084ea3839606da6cac0271b293a861fc84649d3f06240594e618396398274ec205006606da74dc78d0f2613bc3bb4e998f9213b43e14e978d9a191a74acd411b963692044c05f01113a4e2db81b8875b132403783ad07193a466c6834a9d1f13f42d14e8d85321572745c17f03060b7c0854e8985b2060a743c30f03393a1623080ed08013a0e32d834a9d030d642604e7f861239f614b82769cf70ee41c34e798d9a190a73bc39706760e2473ac4050896100259fc0eb167d39ce18282b69ce310141ff4e6f88c203b42014e6d8062395a6dbc3311b6d36261988d889cd711842bc4d47878a351c2874e698a6e15da733c39d072e26ea732c0070c9e340a731c5bf0ab1361e01a8d869cc300dc0dc4e2f883e38ba72fc3df06a539761bd83409cb710ac6c583dd06a9396620284009caf16c471c866d1b4d395672a801b002e2aaa72ac907004a234a729c3cd1c49394668581ac9c8f391c04c4e4f879a39361b883529b0f0eec6c34e4b87260cf213ec3fb082e0d041ac8e1e84f709f418f827a9b0f361c1a54e49889a192a723c2e303ed391620683409c870db419f4e179c2e0cea6d3c3591b4d390613488f09c7f112c20b84029c7b072c4584e3b80462ac26adcd5b067d38e670b83369c6f00ac00b85b29c6b197c1a64e338996370a718c2e70aed38be1388037023938b6160864a9c5708d41094e2984e200dc0dd4e2786de0d02712c36b06a537ee0e48dfa9c47184c18d4e2188960e2a137c5bf0dbd098613782610c95387e01d834c9c3b19f43484e1b8c7a190a70cc13b00b1345668a83869c2f193c0034e1584ee384e14b81289c2300742dc4e0f88960e22706c2b51c05382e01a83bb1a360e1a704c0290b71381e33883869c0b1ab428742b585660ad2701c4cb0af215dc2cd858706510ad615a83289c030b9c0c24dff872e006c19b4089819202226fec0390699369e6d383529bf700640d64df9882e0edc1ab4deb841a06f26e9c06d1b8b0cac0094dc3865612926e0c13b021136d62e186e28c5f18bc2d64da7876e0e1a6d0c07101d2004a6c3c3871b030d641c9833e9acf16bc680834c8db700d436d4d61873a0e1a36dc3bb069d1b3e35686908d93104c1a1460583461812300c4470c011b1e1168dc08d7f068c6c346bb8346358235bc2f31b011ad62d386ba8d5f068c6d346a3807237aa34ec4431b411a6e0d18dc28d3316a46e243a188ee0e8234ac5a71ba51a360368db48d170a6c6b345598b5215622abc5a90aad05d60d1817482e7068c0b9416f834605ba0b8c1a302e116562d285948b2f16942cb45938b4a164a065c1a7019515562d485548afb169c2be40d1834e0342066c1a7019914462d585108273069409c4135834a04d2099c1a5026504de0d281368aff169c2bf45838b4e)) (q (ReplayFast.packedGroup 6 0x42267b784c28a5f193429750878a4e23a2842c52716c933d6293852b19e92a462958a90a10732542938ceea103149c5ae4da7872e01a46d34b9197222e4e293852b172541fe2938c52a0fb149c2958c60990f321c2918c84a0f70dd46e6507980563e6283bc573060e168a83ac5410a7241ce14f855c9b4f369c19b4b73960e099c5b9507185562ec2821d043157141be60b906d8a463062835c52b0a4e004400784a5099e3182834c0e715713ffe7ff8ac0a0cf2f8c2918be097232e3c2918b90a0cb327c2918ca0a0c73c145cf4de5806e099c6f24b4b8a4e03b45c34a9b9536038c0758ae695372d2c0738a9aa0c300cc814505f8a5a41762938cc6a0b714b465e5035839600cc81a44fd862213f42d050598a4e2cba82bcb2d01d6312282ac52716ad414e0198f36950f14b454350518a5a40be2938cd89e0b149c5d74d29803634a25cacb950a4e2e726ebc527122934a61b1802b1c7119962ab866506cd28ae2938a2a8013034c6948f05076e00240ff8dd68013034c004902ea09f01a4606504d86e63afa825c52718b141262938c02a08f149c6204d159a2a3aca822c5271499410e2938ac6a083149c51c503f87263aca81ec527151d40ee2938af2a073149c61a503780ca40d62db8e9c9f3301a47cc4ce78a4e339a819cb770a4e2e1a552caa50a4e2bda818c32103ed40be0cd80be88c7118c1c7502d8a4a3212815c02b117540a61cf805f1c2d409e01b8e16a04340845c550258a4a297a811c52518f9394601b8e50a0430394566501f876e02ca736c0671cd93c0e10885029a570c241084c779e060f4c77b43d7801234ac1068c7707ae3ce4062501d80623cda80dc2671a6930de1558c36a03307440db501798fe039c5674d2380d2114c6915015966603ac6334c8988ce15e259dcb3b01d63222809cb3701d631fa792c06907763f347925011966e038c5674ad39912039c5694e5183963942802d00501d6039c54b500f81da2dda68eceff16ed2e361dd8d1c954b2e3407680e715492d162928cac95eb2bd4075900e95eb2c9c0738a9495bb2bd407580e315b92bd65a280e715312a7e57a80eb01ce2a7a7aacb2101d6307a6d5cc1f01ce2aea5acc52d183d2bd65ac80e315e91a067aa8dab026d10263408408a01f038c5604d199a320e1a806c6711cf5402e010835d1c7140262968ac09fcb14b47f250079ffa26c27f5c1891fd5401659c80e315a1400e7e881cb0c3f187c30b8fe2a00307b46844b8d95a203945c64fff81ca2dfa7fec01f003a2aaa7fdc52515ad18fe31f86d49ff333dc7fbc1d70c561aca7fac05f0b713fc663380e71fe1356601a8d5906953fce212826b0be93fc65d9802315953fbe1e082050bb13fb62028fa29fd7109408e4fe9804e00945534fe78a4e24ea7f2c52718953f8e0118251035d3f862938ce49f7b00bc7de4fdf9f8e3f766258fdb8a4e303a7ecc02f1c713f5612888e29dbf3b7c22e8fd4955f00945574fd780462b827eac3930722385c1db84051bba105c1fd4fd38782377207ec15301f93f461338e609c5f35147174fcf81a6014a7e6c0351e6d3f2e0328e828d3b0b1434e4fc9839634da7e3c52d1f8b149460b4fc386ba243a7e0c52b12f53efe5db81d11729245e29589169f7b00e44784b3f967e32327ddc52d1f7314946374fb7847207da7d4c02f1f513ed62968a529f670d8c0ea8d949f63149c5374a8b8a4e2a2a530ca611527149c2958a9294c329842918a5e9f5f295c543c527150d3eb6292852d14bd3eae294852d14c1186e30d80fa9d7f034c75f4fa986be0d2a7d3c4531f023c9275fcebf1edb3db402b4fa5828e014a748c35d1d223d9a7d1c35f1bdd3e8600c802311b534a600480d31a5203047cfc30f033537f6203835d004a0ce46c68dfc9f3b299c2928a6e9bfb10746fe4f9b80d2287a465c39711953e661cb8e56848708f4121809a9f2f0b740fb4f7b86ba3dea7cac29d0291172e2e5861c9ef700e47bd4f9386fa015a7c8c30106513d4e1af8f529f1f0dcc02a4f8d863e067a7c5c2d903013b8e0cf8ee29f130c342834f8781320b8c04d4f85861e067a04fc2d7013d3e0e18885a083e707cc0f883289f0301a42dd4f7f86ba387a794c45d1e523b7a7bec37506a934be22980691a5d3dee0348d668cab0d7c0e486549ef308dc1084f778292041a6c3c0671b0d388e0d28e228817110c20546cf8b561b3a322c1a50c8936fe0d38dbe851b069c1464f1580ce3c52749c0371d2517d601c85f49d5311fc7544601834a1802363c5a90d8d1ade24386b68b5b0bb42d6467f834e19fa786c1a71e19190e16086429c17019c7054ddb888e376a357c2d30d5d3d961ed8f649ec308bc7b04f5b84463d6a76cc0e3002534ce01a8d3281130054044417188fe05c2168c2d11db11a6e2d3869a9eab11247aa4f1b89023c6a0f2c4130681078e0f2832703c53c262248f089d9b13147664edf899e3b7a768c4cf1da13dd601d81b68d2b120434a4f3986163ce27b9c3130b3d3dc6189819e9edf0a940a34ef9860e3be27b6c2a1028d3dae19681a909493da628984be9ecf0d747594f6587ba0cfa7b1c321064e09d27b0c0cd1b963d3a7afc42506993d7611882108b5b0b0414085ac9eb713c42874f5994e62a241dc8a7a9eaf0c9c192825a9cc7143c73186aa9eab0a442ab467f8586) (ReplayFast.packedGroup 6 0x273a8bbc23922eb0b5c0fa51738542002c04e8099047201346ba517189ba07e226dc2e509b645be11e81f6a2db002c25084e7013a27728b5c381078545a60d482310425459e69587c0a2cb01440f14119806e04628acd15916d1458e2968c4ca16742cc626516196fa11445bf515f938e0e5c4e549a9a2b226a22b1c7fd1062158c62d89d503da2ec28aec9dd13f714ac4fd431b8636182e3058172a2b71d1c19a8742a2b326b40f68b82a2af209407a8720a2ab0204041879ea2a713042ae5151895a25d28a7c23d09ba3e5a324c4a1229e07e2204c48307e610dc2048648a29f138411e81f488b7121422d4e6d80160264736809ca29b0e7c1ce8c1ca29730f41cc8c22a29320a43fe856518b5451e3a784d90e8545161828d7ca28706a413d5141924625e41348946a27f0a3c2558556a27b08bc0674143853a050a89dc40f21d50036006800b1aa144e600784a4a26f059416c82b8837700dc13381bb1a8a047289ac0e3027604a2899c2e7030144c61ed8377067d44be1ed833ea25b11ac201512b881a43aa894c3311ac9449e1ba8056a24b3eb452247eb8fd21fac00950ed86e643b47c74c77899e31da891cd3f1ee9204640788110949196e01a865a9de7018c77951218776171a88fc4131cb944761c98d2ea2370e4c70b4e078b76381a88cc1e71ad50f5603983d49ac3018c6b04e1180c2384288bc03b0b6e3dd288ac3bf1a41444e01381ae9d9700640e48d0c90eb0ee468c486f89561a62314c1c306b218a2436c86f10ea044c436486f822a0444437465b8cb63b2a888c32d1aa13c9e2638f269ac700d46b150bb805a42ea68bc3991a2d28ce5198a37077228c2887c31f063a096a886c30b02560662320c4910b4a08bc2768640a21704ac0cd5109853a03fc0a351078ada167a882c56d1ee50956140824504a9440e19f84149b2704040a345e7888a011425785e7019d1a261978d9288b70e0423886470d12116a1b3c34706cd0f161a383c4a20301bc009462b8b0a14ea0acc1590339075e0eb862b0d8943fe0d482748e3b1c6c38e8012a1fb0b8c0fa50fb847207d27fac23b03e918fe31f857e8ebf1d743af80129f230b6415b4ee18c1a15020abc45302ad30160198ff497f70b8c1948239180922465fd88909b533bf42834c058476014a5fdc525112d2fde01385ae8d270dbc0f2462d9116149c44b454585be061225ac2971b5107be01d81cb004e0d747488ee117ee0d2c6f786590cc2185c34985bd035e12d40dc82c9050e110479f807f03de1b042a2855483df08a431681ee97ef3a4426b8ee097eb0bec0c64bf385263e425f8c183020d2f961bb84c096eb040c0a34b7197e62f941cf89bc96df30145b8845717e92db65b68bfb16de115c5f84b6d96ea11542288b6c96eb2fdc5ba50f981fe060287bc309046e0ca287ac131002e03ea879c14b024d43c620683fe9b7b36f404c50ef9ad21302876c3e106a50b8629c82e104b543ae86f8340a1d320bc79084d51055439e03183990711439626184bd048235d2871c1a921c32f3c2938bd8a1bf0f8c1a150dd85360a7c26150db8f9e1f4c1a387d6a1b30eac19f50d7984a08145e850d58f861e5426a87c6a1a706a400950d1840a3052867c18701653abe1af8eae9c470bdc7114b8d80ce2e32205c47b08151b3e0d386ce9b7f16ac6df4ee780ce3b9a7a4c32f1e91419667a90649e53133c79446af8b4e1aba7fec0211ff93e6e0d48db69adf019c7cd446380ea118a0e7c0d300ad07360e781cd1add43360bc8162a19709ec3d950c9865a3412863c4c71ed507ee11c82e503f5431616b82b6a07f0d6481f50c3810a0122860c1cb209942fe19781a91e9142f60ec81bea177342c6fd50b9865a004a6b5c5851ad5426629690989f4f01a41dc8fa6a16f16142714e8180763404310834b1d023dd285acd8d0675118e2678462a04714b481142b18c760ac2859c453188542c63138e9ca15f161427049d980ce017c4ec4d2188a6348284cc525213142b628984c09d03070c740509d8a4e4272855c29504ed42a602c8055047e078283bc5b71a693c9e2c290771e4d429e2c28540a14309a469a42bd83120af283dc06900ca29e24b9c52b12e541e61558c5aa0d700440078d6497ef114c5fb4b13963a149c589504d9a7a06b2807c06520693e668508c0e969714b462540098012004400784a5099e2d2c8374e6d84763e5a5a5d06b001117562938b5715e6400c66e400980123034004904687af03ac58f4009969600247ef80eb20c6009c1eb8f99163d0f5e5a5900f1fbd00261cb8fdf20c6009c8538e6d1696403c6d390790baa2f3c03480e701d603b48218a3d1256341c1eb907b138a30540048c109697429c7368fdf01ce03ac83180271696369c83c85d50a4e410c49d8a4d1a0e41344e94b4b96963f7a853cfdf01d62c7c7ef90a581d64162004c50b0011186e30d81aea147149c2968bf8a1433f947e24da78cae19c46d34b7384d62dca84fc011001e3542736c39720c6009c7364fff9ffe039c0768aa2a13b427407380eb154142765ad80e315ed42560328031031242542d9509b8a5a305a84ccad701c62d0284bc525193d42566a1811c8dcb14b460a45c58b32063c2e286e4a12714b458f50918a5a40b283cc01b20f1423e2938970a11b105429f508ba05e31fa7ccc0371f31))) (q (q (ReplayFast.packedGroup 6 0x44e08981150eb523465a18b4d06c623ca436c435035221b43c08817162e2c2c0e488f290670724468440b9e9a0d1c3c28823081620ca7a6c7891086209c205c047066a102a785c7410e920d1c3a24df781ee03cc3a34df185460a947894b1d80f207d40c28713010e1c3258bcb15163a106c58b4de98e2206d438a4ab183522e5c558825117b51a7638b869d0f9936f60da90e29b531e64048873c90e30b1416782cb10e119460d482950ca1367e12081a90542145c0f04d5b835242aa5fbc48f092a214230bc0ff04b5097e007800b05760c0c89b41bb9ef213fa0a1cc17169606ec1ac8baf21c6097c5638023028630d401d8617082e359c0338069149a2e1c1ee800b07d637dc21946178376003c005840307ba0f8c1f5861700c6019c03489d3149a36f45c346178376003c1f483dd07fe101412f8143186a2ebc563802306b2438c2508f351e7e195c1dc833918ba309c281837903fe445c49d41439e660dcc215814284bf2ebc89d8c27004e06ec1ac8c1721c6003c2958c610822354c23083ff170e105c1ee806904be30d401d8d6684bf305c5d790e31b160dcc597893b03923a4a0ddc1bb04be003c84d8c4b075f10441ff41bb83760ebc61a861721c600cc03383af186a06ec6ad8baf233e31741ed8e9d067e18845fb8c26875f06ec6ad841704be0d141d78a4d171a112c6a9842c9ab72ebc87181c30396314c44cc3df09810ebe0dd83b721c600ec20b834f0cc216f460b8baf224634dc0ff8267165e0ebc05c819102422e1c02a8069127600642dd43af8016077212fc1bb076e305c5d790e300162b1c12f83af186a00ec44c806300ce01a44e98a4d170e034c0e781c30c3e099c6ad8b2f082e06447a691228c3f187c0dc4d5b84ba099c6f08b2e9133438c1d78c3500762ebc5638023182e06ec1db800f1e6a377433884170716112c2018b4a875f06ec8718899075e00cc30b48998376019c30bc3cf14990ebe1aa825f175e2b1c0118c1704a206ec1db90e30b76001c3388617070e0e4c19f8c27222614b40e181cb18960164629842b2111097e5d78ac70046438c49d802d0392097c52680670b5e0ebc3108c351d3a467c62e425f82862ebc871893b039200b456381bb076e0f3c61a83af00d22e1c0c8825f1cfe07fc20b9122875f438c0168baf004606ec1db8f3f0b760d7c3388d5b184d097e12f814392762ebc60b8ac704a2438c0d4827b165e099c09887cb02861c6212fc00b032207761f080be8377305c5d790e300160d4c61a81bb09d60ee40ee825f158e09443e98f57112e46943dd83af040a1fa452681b51922030c3c2829b1132034c6ba4899970e2b1c4e9817f02da1d1244bcf570352443c109425f86a630d40dd83b903ba204c07891ad127604ec44b805504be018c03389d301a6293244bc1dd226a0ebc6cf425f86a630d40dd83b903ba043c40984eb21c600ec44c8c17112e105c1a78de90cba07fc33691a51cf60e2c1d781211ba20e4c3f4872310820cfc12f8447026a121c61385fb1e1506ee8718353186a00ec5d781bb0776019c6d484171c160e4c19f8df1184d36a61a98c3503760eec0ee881300ce028462e90e30076003c25091a3075e04ac8d591af233a3a1c6d451af9b3e24ec8d6c35f03ca309a8cecc17175e003c0058ac704a2008c3e985bb04b619c416f82d5233a0e2a8d5c1dd182e2ebc14e813d0fa6094456343af83ba2ebc87181a90616047c13b82950f0a01641d751a3801e06a425081291cfe04b42838f89852e1946186827683bb305c87181a9234506ee62e8c1721c606a40058a4d037603040ee86511f12468e13d8b2f04ce1fa2328d1a903fe438c1a98c3500762ebc20b912301ae0ebe0e4893a83bb002c52681bb01820d4c61a84a107ce0ebc06b80d5184e24ec4e9835f073220420ddca4d18ba46a405b91ab06a630d462e91a9016e083c10481ff09420ebc61381bb03ba14541f28c59072e20420eed0e306a630d401d8baf07de0e4c75986510c423dd475181c3234506ee0c38c5d21c6305c44b834706ba0d7c0dd8c5312762cbc28b84c100aa077408f812106521fbc380884b057e098c12f822f1a990ebe61a8baf06820cfc1d883af13a607e462c81ed0f3a0d1c3d2840d085946ae1a98c35175e204c37e91ab184e0cfc1d883af13a607e462c81ed0f4146ae62e835d06be314c28b88391d7308bc75c51a98016128428191a787da030a8d2d0e300161eec0628205149937a6871803b175e37a489185090386072c8d1c4c118a546861198210a33f0f341a94f89801e06a400584a1025204b473f8297018a09dc7c48a8e9cff003c0d481291cfe04b28cec44b02cd445e0e48019222d466e23e80cd0b021b342ef51998352078c005804d0542078411c83db0135416e82d8c72a32f03e407b870ca32b002c25083a7071a464e1f08098a2ff45fc3cb42e1853a0b828c8c00f001620140a8875ea31f0f8c1f284bc955706a45538aab11a62ab41b181d10f0146361bf918b231e241c484835d2319463e0d4918b03a22e5c1b1918d903a12ac40d518b8f1a1e3c2548780a31308e46ba51879f2e07dc172853aa30b20ec1a3881ca21b44340ce5183901a13cc3da517b801607e416b917a99ff33fc0b9518189a207b41ce8f20a2ff1e8c07c8736a2fb009c681517b813208ec0fb5179a296) (ReplayFast.packedGroup 6 0x1a1e1768e2c8bef1bcc0d481f50dde06ac7df82450dee0ae42fb83e30df517de37781a9072635ac1f4870509ae2f140e88b98826721c40b78df10ab6003c00584a105460a7c14c82a504fe0c8c193831f0c7203c408581070822104c298837f07c60fa47998431071a1384087812703ee04cc04d85f717e23cec343814d02b615dc2cf86af102a2dc42b189210fd21f4c12287fe8ac71e7c2b1882e92430e044904b718fe21f641228804924306a45b889651233072c48546af8f0a1e443c1878b0efe0e047a346399be2156c151829f053209fc19183270d5e14c431c877d0ef61e1c6d480f711b118e640a86391b5224843f680f711c6072c4694639902a06a43e586f318d21f54115892911aa110c13580f5026e1cec2fe81850b8218e2357c1a9001612842a08919081a0f8c1f4838d09c207dc04d81851c4620543578c690fa2247c73389248d5f36a43f386f50fee1cf43f9915501e6134c3574e23894213843bd87910f061e3439a84d3229644da48cc9190efa1dec7588da9924209a46d48914924306a4480825111a9246620a81a9102a38947118929123a240446a8921085a094420d87d690e305bc6f8855b05460a7c14c88710682104c7228fc30fca1e0420589191926388c0e589049f873f0c02380430dd93f0e48c8e231d63253429289449c4731a46eb8da904a21df40e588e298d31f2c3bd8c9304d2072c48a49198352428c48c487186a605bc6f8855b03520a8c14f829910e218fc634890d0efa1bb402188d1192637f41288da911a937f649f835d128136a6128826911d1324e0d4914098d306a43e5877b0816324c468895d2112248a4aec1cb12360d7448e490d8352102c64988d104a2238c479c1cb11a923464848fc3120d18fe6f8855b05460a7c14c87e50f021f3c205863f0ff6091440ac90d120918fe14f87cf05461e046f8855b06460c9c18f82b7057218fc2988585102a07dc479463f8abe05343e78541103e105416683f108c22064239863f08b121c60b78df10ab60a8c14f8299054a09fc1918327063e089221ac2ab12790896007810b0822041c0788353085a04ac11281f502f2442c089843511de102c436c7850f020d1c3c4440b8082011c37c422586a6089443687cf21b6102a436c3530d3a1f943ce88170df206ac08a804111d51a762238047027217e431a840b1e9a06ac16482568817011c0d48909123a072c300422586a61a720b7cdf10ab6003c25082a3053e0a641528323064e0c7c0b7810b020e1044209853107d60d4c20583ed07ce10b4270812b03ee089434ec77b0f0237f443688d0844b0d4c25084e103ee31a434e82250fce1f943cc87f31066135c8a8469d86a61f3c3cb87d121b61f6c02384d712b908961a984a10d3a15dc15b8eb102b6089234ec4a100160e341a984671d620574112c0e1022610d4050886d0f3a207c3b082c9044a169c711440b8e321c44438871e82df37c42ad82a305320a9420583eb1c8a05bc38f87190e221a74298887099272ed45db890c90e31cbc0d484a107da0f9c395872109c2134c2568ced192609a45fe469d87d61c7c0d4872507da0f9c3958721095a0cd45f3895303922ef20b7c40b07d60d4c00782a3053e0a64152827f06460c9c18f887103ce07dc0fa8091075a01e40499117057242ac29883ff080210cc235810f029a1a746fb919d026a17e46a7863502de1cfc6d482c104a905be165816ea33b110c22388148d3b1dec3e7873b0faa011c34e50ab894242aa89bc0f30d5d445e250858521570fb427048718816156c6f883eb1c8a0d4c00784a105460a7c14c82a506460c7c6348871056e39bc2308e850a6215cc21985a307da049c0c88cf90a0521c618f832305320a7c151855b1be2102c1f583531c8a31a4250887108c23a14298857698d30ae463487cb0ef61f3c0238903121a438c0e5908984d225e2486c1a9121931a65a1877d0f021dfc1228bb7127e25041ae8946976f31a41b0836318c52ed64828bb506c22eda5a1c1a916861e6c3f187fb0356011c4828f79922a09a44804b4383522d0c4198047048a1e740d58fbe968706a448181ab0f320914486c9190396251a438cdf107d60a8c14f82990646060443887410e761cd439e873f0e6e011c12281ab120921c60d2855b1be2102c1f582a3053e0a64152827f10e2243407980f50f961dec3e687cf0f2e1f5411282ed088e14c43ef85a70902192a486ce45155624343bd87cf008e235a486c00f121a237467c80b7024e3de40d5877d0efe2d0c3a94f798f321e6c3aa8b43848a0444558c14f160924360d4890d03561e643cd879d036a09140238918921b1df43bf8245157123763bb81ab0f29102e1f3840a90671df402387e4881737c42ad800f05460a7c14c82a504fe0c8c1f5833f06a6440c216812b08161c6438b871f0e421c943938723066a0d1c5588b4304ce318a205c353067e003c095840b11ba20cc3e748dd835223446fe8047123a250446e89092006256a205c353067e436c419840b1e160614048886d1e9a24346fec77d022a1e22486c0470356243455589071bfa243a7a6c7a1068e1e92419c1a90fca1e0440b8815022a2c5c07b8833155523ce3ce80f703562aaa436c8f3068e1e1443687a091e71e243d2886d808e06ac4754435886a044c468886c8227044c3f781110ed1)) (q (ReplayFast.packedGroup 6 0x13a419e89e2924304040a5490d840a293a485c01b00422292480c5510f7d23de0da87b08d5f102c35786e68bf306a42fc8814906720cc72088fa91d71eec41c84ef108121ee77d8245230520ce0d485f904e2253236bcde90e311b4627d82128d3b1a9c0c7463f8a2e130231cc71500821bc231acbff03aa2e6a300c719106601041f586f48bfb37a40da804700821edc1f586f08bef128428b85028ab7128428b84fe89330adc15c8571029a157c22d878a827309a4099cb3508362ce207bc2a3054a04cc09c871101ee0a361f083dd0dda095e021878081ef0a8c15281390e2204cc1f080f707ba111c3c040f782720a8c376829f0ef60a9438881331be2128413f8323064e0f7c1ed878d045e05bc0fb81f509c201e42988db101ee1e1a0b7c7830f1a1bb400584a101361dd4272808509ae22ca09cc16f026637c42ad800f09420a8c14f8299054a09fc1918327063e095c1f083dd07be0f6c146840b0272126427381270bfa17dc08581070a621044270842d03ee0f3c0ce815b168517f620588150dea1f943f9822b088e12b448781ab04a21e646d8807903e9126640a81a9021e17e421987e50fe60d142568601087b0944487413987c20f74205881507b60cfc1ef800f03523ccc095849909ce09441278113033e02f42fc87ef0fe61ecc21e84ef027117e613582671251139e0d484e711ed126e0d4849b1926139e47581cb11d9126e0d481d309362c2424ec1d51631126e0e4868684af1f2c38b83e107ba0f7c20587cf09361f6a0b7c1331be2156c151829f05320a9413f831f02de0f841ee83df051a095c20587cf0fb6126c3e54257863e09fc1528299053e0a8c2ad8df1026605bc1f083dd07be0a342058257233e168c41088590ff2126e2568c9284af156c6f8831f04fe0a9414c829f054604cc0b783e107ba0a34205881507b60cfc0d48499049e095c41087f912ba324a24cc1a9122a240446882690fc90a3609983db07c20a94273872084af0c7c2d184eb02663a3c1ee83db067e0f7c1f08df10ab60a6413f840b04ae04e407885f7121a1f9212bc13307ba0f6c19f83e1093210f4223919d102e18fc112c411085904e620581390bf217f431a86ad04ae08943f28cf70fe5089620581a9192625740e586f90f6e21ec17a828c82df1df4388877b0f26069474785a307c20f741e683df07b61ddc37687810f1a0cfc17a8221088e010c46885ab192637f4128824f1b6504ce6f8855b05460a7c14c82a504fe0c7c0998497093205bc112877b0f0a124424584850f261e243c5859f1df215ac2af877f0a821e4416083f91b7615fc216810f0da238942fd841501e204d2112c133093a126c24b829f053209fc18f82250f961f4c248848b090a1f843eb87d90b3e3be42b5855f0f9a15043ef82ed058e0fe42bf842d0dae0d4c32683eb04561bca112c31f04fe0a9414c829f0546156c6f8813302de0c8c4c686390922089231cc815001e1fa412285f70ffe041c15b815f02b620dc2448764844b156c6f88299054604cc18f827f054a0a7c0b7898d102a126400584a106460c9c242822507d60f8c4908639071a08ac0788db1027201e42fe81f50b82033c05083bd015633e446e890a844b04cc242848b05320a8c2ad831f04fe0a9414f8df102de26340078323064e0d4c34e8b1d0bee042c2098224963b1fc43fc87ef0b3e10b42b58aad87f2150234ec3530ab637c414c82a302660c7c13f82a5053e05bc4c6881507da0f9c19f869d0bee1f943f988d1095a3f5234ec13307ce0fb41a9831f04fe0a9414c829f0546156c6f8816f001e1284191832701e2042c298841109c210b40fb869d102d26360d480470082074c4388491090a24841f58833104220641228ef90ff5248637a870b0e06091477c86f690e3204c1f586fc8d0f07441348bc883a73efc0e481d517bd05be24e849b092e003c0d4800b0e321c5c38887230922121439887290b3e3be42b5855f0e3a1cbc12282ed058220542bf8fbf0dae074c3264133854a0c8c193816f0266139c39086870e2607dc1d981f48d5f011438f4687854a04cc0b786e709ce1c841518711053e1c5c14c87191be2156c0d481ab07c60d4c38f80451ef22ed22fbcda91029160e55381d11559139e15286e705461c4414f871705321c646f8855b001e002c13f8323064e0c7c1c984e70a62042c3928b1d0b061c4c04d81ab030a465c4c64583801e06a400581f709b613442c2872b05721c7412282ed058220546df81d51f7d139e373822b034e09fc19183270e5e169c166847d08861c4c0fb81f509a201e42c186d30dae170432680cd05ea028467c871488870e4c00584a103ce06ac04284d90136139c4da413382de06a4151829f05320a94191832710e204cc3be877b0dda1a1c0fa877505920f8c3c18085088614c43c885f709b227044ee826913f1110e3bd800f02161e1c0c2844301ee11dc39a887d0d7d1a1e151813302de21c434383e30f051a1e15186ed053e1dec14c877d034a002c13f8323064e0c7c1c9809b03ee17dc298858509b61e1c15c878d088611dc3bf85ab045e1a1a2fbc39309422482099c13310e205bc2ad800b09420a7c14c827f06460c9c18f80410dea17dc1f186fb013607dc357853112430fa427046af8de606942a086ff0b0a136c221847705721c1437b85ab045a) (ReplayFast.packedGroup 6 0x15d417080f708821d6c17c8b190dba1b7c36685fb08821d6c3b88437080a150416a8f1b04b61ccc07880ff026a1c3a220c1a923a50b862028538839b003c3b484370ee61694246800b0abe15bc3af82f3039a1dbc2a38bb50dbe1b8c2df84410eb20b84784870e85c3101417080ff0e66068c23d85c2839b1dcc007800b0ade1d7c179840507fe16943b481a901ee14cc3ac82c10b8a15443ad827b04ee04a418e8321054a16140fb87550c5a073409d88dd181e2e9c1288ac091bb106c46e41cda1c603dc0d481df1da61d4c07881ab039a240a46ec4051efa397409d8c1b080e2af22e2c5330eb2003c005856f0ebe10141ff87690b8a04b43ad82451682323c089841d0e1e31f41528f7d168517162af87730ed21234007800b0ade1d7c17985950dc21ab437185330eb203dc21b85a5035209ec13b810f1cfe0c7419087570b0a23740fb91a30eca3d6c27987530b8a2eb246ec3db0ec60f8423b88dd0dd547be0d483c9079608528f1c43723c6205a8f6c33512a547ae0e48a369eb703dc0d481e1094e12e47ad876ca3d314c40864f9182be3e4226cc4d709b2215a8e4c1a90f1a206c3d491c90fb5479e1f0805691d723ac74cce9909e613c442c51e5951a26241cf8a6ca3c710fc21c8842a3c3431416b815f0c9207cc8bd474f88fa11fc3a751df873e457a8c8d19102a6053c3b551dd905e1e7c88b8742a2b716ac2d48854a1df0d0c4a9915b08fe0cd43d190ef0dfd254e0d488f312a607540e48be692a706a44688952a3b7045424d51d986220c0c2ba495d919e149c46048d192ba23422abc4930aad475e1828161033921ce17a82f910e54756116851090c306840d38860a3a70c0413b48ff862603120b6c8b102da23fa853c48b0d9a188a469cfc714f121a645e8927078224722c1c8d310d2160a544c0a71511191e0c384170226045c38c457b8b4e11f432386cd0af5188e0d384390c8d0a7e2c284c70a72429c14f91d323aa13841d983e30c45475628d855ca3a7161426391d19ad60f9427150ef808a05da7fcc8f312ba248a7f4c14318813e7e20f82710fdd3c8e2128e3b8a4e31d270fc0471237238c4a981cb123538261af8e1e857b019415e4b75853a2dd26b9c02f06be0ee47414b979fd238ec5cb4ab3895a3fe243bc1791ae51a8613481b88c4743bc2ae43fd87823a7410286230d4213d21b6c36d07f921ae09d8054867703047cf80c282d70064704408b8b9e193c045833b02d63c8a044c1ed073a0222434c1c903aa2aca34dc347015229da0e0c1c103c103e607c869a90cf21ac433847908f621a2433c86b10ce120443b486b88ee11f423f886aa39f0acc2ba51cd816e3a1a46ec1a70b85171646e81ab0eaa1ebc3d082fb0b89472e07b855ca39306ac4794bc381e603d43ea4bbd84820782479c8e311a20d8c1af8bc291c7241c5de81d1172d234e47188f311a5218e21f844710c50a96152855c8ceb11dc21f86910cea0e828e3c1c9039624d28e2d1c30c6a249a8e1c1c9039625da6c1c5a5091a15446c151c18ade162a8dfc2ff0b29346e68d8384a37b0f3c1b58350a1b314b44994ead899e24be75683dd21b10cce49783331206438c0d4893503c60dfc0e5835d0f0146ee295893c9ebf00e47af51b980e63ca20bbc22702ed3b7604c8edd01352ab62b78aac9b1f0d746c78f7ea36f149c49551b587ba0fac0605029804240a28d9c4531e4946c61e5838c87fb44c41a9438b88620d521a4c35f003600bc1a4838b082e112c19c840507f946be09d812682af068c0d08156916b22d429388aaa35b149445a51ab9f8e22ba8a8c3e709c945061988d50803b007401280210036228a00ec01d11b600544ca401d803a005c456445588aa115c61c5137873a382a7dacfb514e13bae0338eea875b08c40fb83ad03e93f661af8fd89d4b0b0412286430c7a0aba5f8c0cd1d4a2fc209ac285022a04d288bc227090205da5f9c2d517e536b62d38daca22744c40fe5107865a129268ac3991a29436e18e832504212ad60b4816505b20612553c98f154e07b455a50ab8466077c18f82109e330efc1cc85c68b973c640db40498b960122778c13b1e2536367a98d8d1de13abe1348eae9a7b0df402a41af9a7a06ba844c1cb04d234f48894ff782ca2ce40b34fd58a063f0e6f884fe9f7f103c7424cbb8a56149c65d4f7996ae10ac6614f4788223a1278ece8b02113c6605580489df3035c0604ed788ba1002753c31303352ed62468bb49633123458c4e67823e067a304c241052a0ca2303c0f508f6181c0b9417782ee02043044497814e0bec24b8ea69c831b3478d41d78956075c89f4dd99bb201142568ff68b8b125405684f30b891a7615081de8aaf3d6c05682fb0d3909be24382f90a921654137855685ef0bdc249818e826f010c1428447026d38b61df8067006234b26f8c3110b3d37a62708f2d09c91a9e78e86a71e2136ce2238043051203cc6d842a385460ca26cdc4111b3533ae2d284ef1b05324e14585589863129c2ae46bf81061afa5ffc31d0b452fc6178818c978b15ac2cf4bb58a8e16525d1c0a70442033a220c4411dad2d0e152814886cb3c34331836496730c140cf4315862e0c5478c4b1d80d633ac1718098813f0b6404f4b198aa216521e2c48b078927261839106931b2e8c61881ed139113a61c984d9066a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a6a067c0f1001612842af81dd019e166c2fb832907b60afc2c3825909c21504080809903f21b5437587710e66445c3aa46d58342123c08b87f30fca1f9c3fb84390b011a6e0d4800b0466077c77c82108d2308cc109458188fa16ac2698e970b0112de25b875701561baa25bc0ad01521bc2210c1a9162a2c2c0e58b4c843303dc0d4821885f70fb407b81a91e0212dc5de421989722ef2067c2fb0eae1d84375876d0872033c3b284f1068e02ac53a40cf8b5608840d3800f0352002c250855f07b60f643b18f2b0ad615c43b8875f08fa134c16385810da61b542e086ad0b86033c286842104310bee00584a10342123c08b87b30fe61f9437a85ab0872029c5d185dd0b8219e434882fb0fd20f6c1ec87e71e5611f42b587f685f713c41e2421f8eb636f43ab41d79562289c30582f11e6607340a181a904f6191c0eb82a1029200f4028804d043e045c3f286f505f60f7c34d87e885f71f943fa84bd0fe612a4629421f8c1e06a43ad876f0ec20a1c10f84bd0eda12a45838c00843f06a41ef8bbd0eca129c1a3866483af06a413d854d150a0bec01e8b010eb61dbc143843b16121d5c0da821f03ae30043b684af07d21d82584c28703520c4410a821109f6086c3b684ab03ae2c1e1338c969603153408b87f51e021fcc2558c528d8f12842cd83290a32037c28183dd00ad0bee0d4827b150a15340a4831f064e0c8c14e8cf90b462c040d081170f661fd43e582fb0d8e1e640d58bae8d8f12840fa81f709a20ecc28a84e10fe615b436382c10fc52c060d4875b0eae17e40da8b9d03aa3002558ca2705e207340508436950b1df408b8752944f182c1788b2e8ecf140c2d1460b8286003c0d4860a8d0b14b4542460f887610e440e45fb814e178a178c143001e06a43058f33039a050c00781a904f61d9c1f88e6f08060ffc2b882f10c8e109430785270bf62e2c3ad87e3029e1cf2307c10103020c8c0a342f18a9e0bc2213c4a107b60f7c27042f1835209ec005875b0fc60bc43f48e8f07c21ecc37a80bf014e2852178c75b05e206a42138a15015a2ac2213c75b091e002c05091b5031e1f943078439068e1a142134767835209ec79981cd083e289c3b34ab181521ecc37a8311146b08d41084a279e6607347cf8f2294430d7c3c0441f962e107c5f7841d17f1107e20f842517d504ce1348271026504e60d48b1702722cba387c1a900161c3a3b3c52702651c3e1098215046a0302273c1a9215112760d484e7093a1d9a323c64702261c3a24ec1c909391d9e0d484e7161207445864625835209da0e6c143001e06a40e6860b825a3e240944553a38e240c0e88ba88a9b130c1f484be893706a424d81d103aa288224dc1a9144e072451a447988f2438a23dc2150f7d11e68688a3c839b073440181a904f61fbc124855f039a126c42681430aa615ac58f8803109e0b1c0d4827b0fde1da408887271ede03c423d854d1086150423c91090afe1d2436a814f0c1511ee0d4827b08f61fba2a9c1a904f61fbc4018769001e002c42481690c4a1d9c580449b835209ec3f781cd10061da40a1800f0016126c2a9856b109205a4312876782aa2dca2a9c5530a761da40d4827b0fde0444393855316ea14e224dc5530936073440187690286003c0058b010ad61d9c5838b0502c62ac43a44b078aa614ea3b3c1a904f61fbc4018769001e002c12287d7160a058c3a4814f0ecd2c1616f8d9d04b52c060d4827b0fde200c3b4800f001621240b4862502aa1d9e5808269160d126e3b481cd10060bc40d08143063e0c9c191827f01ee213458287270ece1f5c149829b0fde044c3c486d116820b1416182c70e921e9442781f50122136c02984bf09351b460d4821f045a1efc368884a968311242d4864d0c8a1b1401e8f4b09351d9e0d4827b049a03dc0e6880302861d9c3f74b0581ee07344018143052e0a743f787d70ecf091431286378ad614ea312c8030ed2003c0d4800b109205a40aa8b8f160a09c45b541cd8ece1da40a183070ae2212431b856d03522d0431287ef1ec60732312c62521c52d06871800f001603dc87f87ef0226099c3938b771ede059488488dd820215023b3c1430ae2003c2019093164d18de0a68151056e0b643a441cd97e614ea0a1c1430a4e0732220c80d0a8e20220e6c143039a18dc3b3800f025204b414b8441094215d420d858521c6303c5cf8c13007639bc77783ff075e43c45bb8c0d080a2ae4604904f004639923b3c425163d1b7e2a3854b0ff11b7642e85510fe918de7998c0a8bf706a459a827117b9153607885310a6a040442787d70e920a0416686371e3507362a685fb147a07343df80ad014e20d41f0870083bb002c0ee45fb801615340eec1dd018915364288143035239fc13d854d0fdd050e0a18c168b8b0fb427f4143801e050c6208eef169515be0808164886f003c0a18a4d18823bbc63b8c4b083a30d20e6c773039a10dc3b481a904f61d6c2a88b2f08f7099c87144378ed206a413d875b0aa2305a170c245182d07360e687670ee61da4246800f0942157c0878e7f025a04a43ab829705fa11042ba85310ede151c21d8bb50dbe1a1484d8428839b1dcc3b4800f0352128420283ff05c207342bc876b07e610dc13d8e13088110de3b4800f035204b43ad8551191e2fe41338b5a85c31dcc3b484a10abe) (ReplayFast.packedGroup 6 0x8c411c85f707ba18fa157c4631cde05340678dd100a20c4c28b85e70abe3614157815d02b638346e885170942139418985e7035209dc007821b064a1dc47b8812b0562185c1748185226203c40808255034e08b418b80850633457c4e742e987de0df476980f102020ba412ac6f50de61bdc160825485d312842728f33034e09941168317010a0ba44e5838110910c5e18b87a4845b1f9c41587fd045a1f4218bc7a90f4e1e7c3d185ab08e21022174c98d13960eec4c5841b13090abe0678dd100a20c4c2a782ae8563145c25f84bd04660f742fb42af8016027428b84a109ca39bc0a680cf0bce129c2758f330abe182c14782b105a21d0c3748737228e0aba168cebd1e3645543698e050e090ac60a6855f04360c5c18c8329056a0bc417482d10a6a219c2bf82b10d95179e25083e1046a02dc281454f801e002c882856b02cd0a3e25084e510ae1c24417828f0f590abe4c680850515073639e81cd0fed09561768255048a18cc31d82ae85a3202c3fe873f05a21e6a132c7e910721ffc3e9822d8b56075e1768ea480a306a4067831304ee3744007800b0aba075c77e8f71029a04ac02883df07ca0fb41f485150a322ef402b8329056a052c0bd816701e202642b581f905d23cf4433822d109a1c1c41d882d0e9a216c30781a7091636b2116c0571e6616a41328445045a153c87786fa845b1e243c287830e6a08b43ba4265902e183c132454f808a43bc8ee42659026203c3a0879d045b122c7544051801e06a4067831304ee075c7b8812b1dfa39bc0a6855d1ba23ccc2af915b00a208d411687f310aa1c14143854b0876069c1328e8f04223d7441c82330f52122c3c6854f10360f8c415845b1d52214c0ae874a8a9f10ec1a38045095e1992132c55d10aa06a425085030f860f7440d82650f1a06d42578c0084cb0f6c1ee833f0352078c0f0813b1eae4232116c2350aba06a413b84eb094208b43fa87070a9e140c3e283db07ba10a440e82650f1e08e40f04265845e06d414182648a9f1c1c0d48e8f04223d74119878f08520f8c40e918500ae12b4022895a88531eac38384a1105a3614272828f810a135c4c6828b93f2106c4f64235835212841f08a350a0508b62ae81a904ee128411684ab095208d42a5828b2316078c0f0813b04663d5c2818f6521190a2e0d484a107ba0f8c28182111eba08cc3ba8d8509ca1bb43c1808509ae27e211ac1a90efa45943f2422d835209dc275822d0dea3c4435585bf046a0a2c14787cb0efa078c0f0813b1ead08d621d8558845b152c6294051a2b6003c0678f71025613ac0d487ef109a212c143822d0f12078c0f0823902760144026821b04661e947ab88170e021efc3eb84a9034e3c4417a82c91a9508b6143884b09d61284255822d0a1e08d428187bf07ba0f840da88170e0209960228ab2846b1aa436686b3019e3bf418981a904223d7411a87a50e020994401842185da19fa132c0cf0abe15b40ad884f0e92135434a41d78aba075c0d480cf062609dc6e884eb1e6602841e8877103c20ca415f88891e1e02dc21084290fde21343c4884b0e020a1c36884ab0b02069c1324429a2b6269421487f510aa1c1c2a785e684cb353475c826503a50f0e2e0867d0d5a03341e1839d1e9d179e2f390e3034e08b414181cb03a22eec89e868384c63d022f3c1a9160110a62f384290fd21a0c41c45e7851e06a437a87050a9612ac116889f1802365c64b442988520f8c2f387e510361a0e2a585808bcf08ac1a385e68b0306a458344298352002c250838d08521f9c584882a8853069c245843b0abe2a14585856b08ce0fc4214854b0fe616043fb442988763d14214847d0d06215c35c913e961706a43f888531613152c583c4ab160330045e48ab183923ae24d2d15b0abe1df43c787850f1a1bb421d854b0916069c4d283e30f0616043c88a850ad61e2a542d16b08e238724d2c78123160d1c66644218142157479980cf1cde0644513842102721df2210c49d08423c4c02b814707c62cbc09c817b163a1f9c20d86f50e7a020c4d24a27909a1e244258701093a12ac01e8eb891130f448d4477187a210de005877083af033c6e883131e66002c087819b1ee20f440eb855d086e0ca43b8c20901b2030a21bc0cf021e3dc40508e6f029a06a418982770abe0c9415f82b303c210dc3f78803109a1e2414382ed0b521b443b8827104d60abc4448e1a8ee306a43b790a317c11dbe1338bbb0396325a21bc10f0352107c21184368dab31f420e8c8e8847043c7cf842502662f0466281cb0ef9075e1e880a1019e043c0cd8e6f035209dc2758f330abe129c28b85f7016e082419482f11c1a161c0ae860b083e075c099842508461fcc37a87e9045e351a305c84b0e02213c78887491c821aa2178c517035212fc25e837d03bd075e7378f330352043c20f82bf056a145c253814d09d6033c00584a10abe38342c3815d02860f8c1be84e101322d0c0fc82e90a6a219c0eb857f0d961b4c31d86ad05e21fcc78886f485e30454133826d055e1c6a0ebc7f7022a1cba0a1c2bf094e06a426081df007a01547b780f104b2050c0e688571d721c220e6cf1b090233fa0a1c73f0e761cf4785824518f9033e0d48143039a3ccc178860b03ae03dc13d855d165e191c5a18f6f007a0bec1be84c1009a076c06783111d1e)) (q (ReplayFast.packedGroup 6 0x19fc34b83b9123a256c0e589088d2f06a44b28919123d19fe0d489132386249a114c1a90016030c1ee84bd04510a361ed828d02dd04d6393871f026a1c4a2bfc78f0dda1c443c1878b089215fa33ec3e303ca0ed2332c00f0016199233ccf4d0f3919962b5856d02cd19360208dae8c7b06a40f184a109ca021c4e7863b0b0618f4321c7370f2e03cc389463d8942002c1c6860b1396135c1c088388c771e3426b8774810f120404387368c6729f45358399130d183e3d487990e6e1e6c37787970f4e16ac11782ed0346054c75245e7894213940058097001e059c8ac84810bcd182e414885309ae273a2f3c9cb138a27342298b708903179c04084808bcf1ba404287428b031bd412286f68aff069c22d42658dfa069c132457d87b220e43f988070fb6091477d455986861bec37c91ed0dfd15561af81c917d9152e251800f0352002c1ed80c304260c940c18181074e150e0808d7e851712840ae828a89b312841c984e103520cfc260805709b2206c3f2881f0f6e134c0da8bfd124a07545cc44d989420e4c27081a912a6136428e87050f861fcc02281b51ff1147625684d319920d7c4ba44d98352215c38487f70f8e12b402281b51245120604386fa828713640a14463835227044da81c91165021e8aa80870ddd110e4e583b913ed10ee8ee86fa88471bbc0218712884306a411f804d03bd102679980d901ae03546ba81f9057d0d9e21c836687ab034411782210f850c5e39b8f0b131906ae00583ed07be030c1f283e9067e12841c68f33048608f428e82410a3e04e478082bf05d21e74408881303561eda174c0450666254a15fc7890eea1e1409a8780855f06a411b8212855b030c7b84051819e0c4c6e8811500a10a3e04284d71ec109660d482588517056c2bb4259854208a602a81e282871ea426987ac822b0fb42f3405180a203dc19180cf1ba23ccc00584a1022a0f7c1f283e91e1e14548b7838d01360cfc0618efd1cde04e40a187a5104e20d43df81ab810a02ac8af89868287050c3ce87ab0f421e547a680ab0a8629da0a1c33f0942002c1c6898d028620441a38822828702148af828a82731c0437786fd0df204d61a3898c822b014407b827f06460c9c0678dd109d63ccc00781430ad6161420181f7026a1c0438287070dde10ec1148e6309561bb414a82a10dea04ac3738115027104d60288323064e050c2c281f7001e15ac20180cf220a03dc8ad827f1ba213ac2af81ab094e12fc25e829505420a6c1bb82af211a03c409a884b10061e943f782ad0fad04d621d85590d821b0c35685ff1e221fcc09a872a83570144191832703ee003c20180f7019e374427583131e66157c14781ab05260a7414d812b1e263dc405082588357157c2758323064e07dc14781a701ee456c13f80cf057e0abc21d81ab05d21fcc40387a90fb6152c16082ed044e3d0a174c28f04fe03dc157843b034e456c11782e90a96155436086c50d5a143c7a784a9062e1e5c21087cc862f08bc0d382f10f360b04176864c85e30ab426b87fd07c61fea174c0f722b6003c0d487f10efa0a840f1910b00aa05341ee83e304ca116c3f342afa2b61fd442a88090f560ab43ee41ab855e1fcc40387a90fb609142a581ab17750afe191832703ee03dc14a82971e260afc42a878d0f521f6c39581ab00820ba215fc1a904f6043c14b829506460c9c0fb80f704fe13ac11782f1055e1f743d581ab057d0abe21d84ab055e1562178cf1301ee0c9c0d484a10f1e1e2c388843b09060bc40b78daf07b6028478142f1834e03dc8ad84eb09420bc215fc295052e3c4c0d384a101ee456c27582bf0f1e1e2c388843b09060ba4178c28d0086140c3c2878119f20f8c0508a850f050ba62a18914857f0afc39680411bae205215fc43b0956324c157cebb1e210a3e0d380f722b6213442588030f4a08bc161828f0fae0ab43f78295052e1e247898727095606ac020890e855b0b0c11781a705da0914321863d05590a3e07b884d04fe0a4c14d87ef0f120bb42558d4c8287014407b80cf1ba213ac1898f33001e14ec149829d053604ac789910b0a9a3dc473780a1028609643f78a270f121c9c02085f884b3003c09582590f1e1df4388854b022a2cba12cc1a9083e1274211876f0fea16043f94143801e04ac38086f50dda476c3734051819e374427583131e66003c0d4800b0abe09dc02884a70a2e179c0a18ea71dfa442c05083d10ee20ca417882bf0b0e0abc1ea83ef09760df47698259075e150423381011c06026430590c5051e0ba437d86e90dfa1c0c3778381010e272a174c2e91e221aa4366857d1e36134c3a142e990561e343d484430fb50abe2538f3303520f8c26081df007a04ec157869702fe0b7c16c807905d23ae4065884b1072206c2ee867907890ba625084e30e021bd438287090dfa1bdc37c86ef0de60d1c26a824518f10abe30582af0e0a1ba438486fd0df216ac0d184811e36122c21c8e96855f3ae43a588571072206c2408f1b0b4e429a0e6c6e91d7a1c220a1c0cf1ba2014418985170bce129c0d4827709d63ccc250855f029a39bc15783db07c6463c28184c10466077c19482b51c1a084402a82bf0b0e057405081910c16107c0a18f6f026603c40e642af819e374402883130a2e179c00584a1055e0ac4194858705c6138404c81f88563) (ReplayFast.packedGroup 6 0x102c18f832301ee45bc04d8709010e0afc304829b2216041c737908c857f015479981a90a9a0afc3578429914e38f4452440b83820fb41f483af00aa06ac20483e500160f7c0288f33019e35d421484db013604d438482bf0816021c4544429838206ac1f683e9075e01546ba840907ca128400583df00a23ccc06785750ae60c147c891e10132021c09a82bf081622a21d7c429038206ac250800b07ca0f7c1c683ed00a2033c00781a9090215d42b981fb056a156c2338bbd075e3c040a54481885207040d5840907da0f9402880cf0016136c2c3848101361c220d5c237035512061f283ed22de021c005809b09420f7c2848f3303520ca4185830f0a0e030c2908481038612e42a38c5d138627ac1fe898a8903003c780854d029614cc8f44429881207041f483ed07ca0f7c0288f33019e06a40058327064603dc14b82a103ee151c2a6809b057e1c2404389b71386072c4fa440983820f7c1f68051019e14542c281fb894215d418284a28383014479980cf001e06a425081c101ee10a424083eb07ce0f8435c88eb081214cc3b784c1084208fc0ef80d701b644343608d7b0a6207ec272858903e907ee250800b071a07ec18b8bad026a2f0c57d8af12302266a09ac1350e451dbe8e581c08813014406781c10852120435c83e111d60f9c1f580f7035212842ba857309c2475c20480d7038613043a5d1c50cfe2e6c0e88bc68903070407b8c31090118963609132894706a400584a10aea15cc0b091d71ce6030c19282128903033c02884a10902128c85b84a109be15d42b9830502c24312251c48107c60f6c0678051038210a407b800b0c4a0e9c25180970a861b7c8b484c111d6314236fc4a11dca08e42ba82e50651150e18e903089470f6c02880cf0946003c00584a10d821b7c061819d221a0c7418281810a8615e236fc0cf00a21b040e08429001e06a4250830f04260c940c08e73075e3222312c48107c6033c02881c1085203dc312859322a518960678f3300a20704214848107b60f8c31281f90272002c06186df01020c5c3608183063a067236fc8eb0f5e1e943d487a10f3a1e54246822f1e9a02ac6a346258c4a164c47589d08c4b07e40d484c100ae0afc4d988b1039226fa240c0cf00a2070421480f70abe18942ae86dd0dbe07e4384808713a23ccc0fc80870902263439388eb07ba273c3a2885910961c1440d882b0fe621cc3a585a5091a069c21c8b1908fe36d23a2c4d7106213bc3dc47278352002c2508215095602841c689cb07721bf441c882309ae3a52240c7af0f4a1ea43cc855113fa1b2c27684ab0f41021e24080870f3d1c2625086c10306161c16c85748dbf002c04d809905c61b040fb8321047208c40ce84c107ba030a36ec4a1215d1b4e1dd8e828d8312840ae815b0af1189606781c101ee152e1858624851b0f7402a84a109ca002c04d81a903c608a4357828d0d2d12ae0d486d2885303dc0d484a10a0213fc1e8830f07ba08441199152851b243c458918112e908a61ee83e100ae0a3438841c180a23ccc06781a9094208a435585470382140427f83d1061e0f6c1ee83e104223d7474384bd046639bc629918b0d822154214884c8383014406782290d56151c0d4800b094212ac62e81c111d60c3c109821522d2164c1928327097e152c1f1838d0136139436e83790dbe2f244fa8cdd230233b236fc4a109ca002c04d8c590a161c1441587a9010a457a36ec0511e6612840a4814b06fe378489d82b71911152e067805104521aac2a384ab18ba07044758593097e0c3c0d48213064e0c948b4821509420fbc02b81491bc20adc2bc854b0dba314c8c586c110ba13b442a46dd8016025c3a286fd102620ec41c87a1010212a44fa41c18d56151c2558c5d1e6606a41db83db07ba0704369c0bd0429070625e833f0a8e06a40e08c0117d22fbc1ae86d19042206c366c4ef0f6d07062a386cd03822eba366c4bd0a8e314a0e0c4bd067e002c25081cb23160a840e0823901361394365898d03de309a365c7af0f5213bc3ca46c59be606b2355c1a9061639f22a3c6ab0dba2132255c3e10d7223ac25582a1084112ae1f584bd09561b0c84144ab897a151a114c0511e66033c250822907d60f9c1f084bd067e13fc2558f130d7223ac35985478f261e3c3c4918b0a8e33ba35cc1a9061e38aa359c1a9238a46345e344ab801e06a4348823f03c6164c09581c101ae3e32114c051019e003c25084ab0d2204ac359805506fa0f7427f85930452067c18f832103811ace0d484a103c612f41ee84ff0b2608a40cf831f0642077a355c6df10a215243f746918616356a2c9c1a9061e1a42255c0511e66002c250855f1e261aac1ee83e309fe0e3435c84ab0f261bb43c687890f0a1e0c246822f0a8e13b42c98cd319c21b841dd83c28957014478986ab07ba1ae425f81a90956216442587050e56151c02086cd122a072c49444ab80a23c4c35583dd0d72128427f8359097e12ac36586cd0e621acc36287228d9b010449a46cb8e161c0443885470d8b13b467746b9894213fc25f885d10aa1c1c396878f10760104276867e8d573c4c02886ab0d721b0e3608855095a2072360c4ab095e206a35cc0511e261aac35784bf12691ace39387310a8e1cb2355c4bf0f261e3c37687890e22462c3c08547008625e2354c1a90d5e))) (q (q (ReplayFast.packedGroup 6 0xf8c1f4800f0942116c27281fb064a3cec29f810707f242341b5842c88b711240e6803f0c5607e2224c03f00a20acc09084a100160f741f1838d07d2003c04c809b05c6116c27084490d821894739810b1d8615e2224c00b00a20f8c04d845b03e20fa425084e109a202641718079039a456c01f82b3024206941ee8125062615ac19482a709aa067405080c30b2613ac39388971ec221543958839089220aa44bc1a50e0e1b9c37e86fb089311242428a8490df1d9c7b086fd07021bea3b3c839070220aa393c7031ec2214a132c22d04ca0e043f887d903ae201226ac313094206a40c88f5d0ecd12ee111822f0de1116e00583e30136026417183e907ba128422d41cd8942002c1ee83e307d2073404c809b05c61b7422dc54303ee08ec118819d0a06168c36041cd87c60fa436e80f70566128400583dd07c60e341f481a903f2116c19281cd09fe1c2404389d111d608540c88e730af2119c6c5855d094e128c393898c89471e843d484ed0f5d073622d8325064207e407b803f00a20acc09084a100160f741f1838d07d2157c2d1855d0a061dc41be83771c9e12ec74386b5085a05347428f470a6206140438e23116a01040e6445b83f203dc01f805105660484250800b07ba0f8c1c683e9035220d46ba81fb0626168c2ae83290a060ddc727858721b61ad42168541032210440bf80871c46118c22d88b483f707e41f183e907ba128427f88a903f623ac4e880870d820b9c0c1445b81ee06a402882b3024220d46ba81f90942002c1ee83e3071a0fa4189855d06520ddc2c384a30d6900fe02882b30242128400583dd07c60e341f481a9007e03dc29984e108b6026c26a8f570a8a14d40438343106a35d445a86b5139e128e7648143094520d6789837d03c11356005805107c60f7401f80f707d2128429984e108b6026c1598121071a17e443788970b3613fa22dc54303f23e5c798823b08b6067201fc3e307d21b7401f83e307ba002c26a809b0a863e5c11d819c89ab00fc02884a100160f741f1838d07d221bc27f831309aa14e47618d7d1cd113560fc805107c600fc250800b07ba0e34159812107d221bc27f8313112e05fc043800f0a6e15ac2008343106a10b414d83730d6a26448d584d501ea1cd402086e8912f014400784a1123d21be02882b30242128400583dd07c60e34007886f0186065c44b891f9e3a219c7618e6890df0144159812107ba003c0ce8efd063a0c7c0fd818304b61c8629b8108807f014415981210e4200fc7c78f4708591c8615981910326128400583dd07c60fa40d48f570dba08447cb85030136151404387210b463b02390c4a10a0614dc3328e8511d627f429289ee807f03c4159824d00a2048408784a100160f741f1838d07d206a436e8f4708b607e4216836b06e2078c35a8721123a00fc38386ed10de1c1248ec7ab0eea21bc3d44721905a20ac4378782807f06a40f181f9122618ec042816f13f2278c4da89c113ba27cc01f90888d6b07e438987110e42244c373445b82f239b2159c05105660c8419283270336116c12d8f47086117e600785350a660a2c084445b80a20acc1ee8321033e10dc0cd845b0b463b042988e850861102620485f90e75116e005805105660f74190819f086e030c2c9819b064e116c7898373028e3d1c217445b87d2456c00583e305660f74190819f0476026c25084e5086e030c2c9819b029a0c9c192821b071a0494007855f0292069422d822d0d6a05740c2857f01e2042c12a841312261e5c3cd81d70f31244e042915f08c51ad6028800b001e059c7bb8461085e0dac846445b80a20acc193814907ba0c840cf84370016030c2c983e922b60f8c11d809b094213940cd814d0abe05840ad857f010e118c4e884a100160f741f1838d07d210cc6e8836b22be20c441184ed10550ace02883e307d20f74092800b0942157c219843106e60dc448480c306760c3c454814d08c213fc48989c90566056c15a84e101ee07dc29d808701ee456c0058099094213840d481e3053a06942bf845b08c603c424081430876128e02086fa88b70a7407b86b512321124251845a8aff15fc3c249198e5e3af4386491380a210c474284610352078c092800f001612842bb81670a621f1c194890f0a6e0a9a487c1010289242625081991ee22ce473548a983520c3c109412580a206a4092827a913f002c1f38097076921ce1e7835290cf003c15b82d905aa041a21ec43d102921760d48d7503c6090425e485b807a011c021877b0de608fc6ba4857810e274a426c7e90f6613cc3fc483584b6161c29c481f8e1a1c4c04086e68edf1dbc20f41a5834e06923fbc4f90b4506960d286e68fbf152c09547c785ce0a2a11dc00b047608c406147c58942161c8e7476f82661c964d3826713bd1b5613386d48d6b216c75e874c8c13081487145f988122f0c38b454f8352128427f821511d62b1212bc6af0dda095c388452183522edc0e9878089ab1c943c380410dfd12e639a8ebd0f21128e07b827f0352160c24e85f903a604c4135872d0e1a1ad4397445b8fea1fc43f385a908b61fa2240c72b0e261354397440b8c761e0a204d1971bee1c921d7c00b012e1e5c39d877b0fb61f7c379808109aa118a0e0c6650a75033e2a7853a80a3033c007800b00a207041ef83e507da0fa419f8409075e) (ReplayFast.packedGroup 6 0x15d41898efd02ea168c27d888882eb130483981d282db05d40b680f503ce00fc02a81a904de074c07b81df22a505d60238051001612840ba83df07ca0e3476181c10a76161c73985791dfa3c3c06141c180a2128400583e507be0e3476185310aee15cc1828f070b4613ec0614175801e041c07a81e7081226441f2808682db011c0058321033a05b411b83df018505b602383251ce60144190819d001e041c07a81e7007e015420b81a9094209bc8ac81d310e61dc44c685a30aea14c41a08409003a264455380610076235c55d835f1acd03d602380f503f20704190823d033a08ec1ed86dc81eb05d4023803f00aa049400787990f3a1bbc39b8423050a111c137827f04c61dd411580f501e23c746d8808707ca14d40e940f58eea1e7446b80f50f4614d426187ab095e05b213fc00f020e190c46b426f894216148e841c1808e00fc02a81a9094207e40e081f522ea0c74191858903be15d431585a30c7e15720bac047007e01540d281250352157c38c871f0dce1c340ba871303f213440e0871705020b2c13781f522ea0c8c2c4871b03be1cbc17687110b4e1a541158e7884df086c11c8231047a1c4436b8dd90e5507060fc800b05ba07d41908231047a067436e83db018505d6373870d00aa0694040817504c61c4435782830381098e00781a9053621740ef8f570a6a3c720bac6e70e1a02041138055034a003c083871704c61abc38881751aea0c7c19180f7033a39cc39680a10e3616a406685c10b5905d61928e730e3609144e24047807e0154092800f035205340ba80f704ca041c02387190dce1c3438b8281059609bc0f382270102098c35787110432077c0f182330e56129c38a85ab05ea1aec6df84090a621202137c047007e05d413280550e2609bc0fc85851d81011e01f817504ca0154092804704de3b04028814d024a14c42c28e85233a07e421887990f2e1cdc3d1810f050a0b2c303426f80a203dc0a6803f0352002c250855f0626168c332855d09d6467c2a084a70c7e145c216918903be138c794840d0e6e1eb410d83b505a1099602880f70bf214cc12d85351d820c7474281fb8b46467c216404781ee01540d280470f9e1f2c39d86f310b60a1404081c190f20aca023c0f7029a015402381c10e82020437c41c183ce021c1ed83e50512003c08381a50892111c0e080431b5224aa0e0c2c9029a1ba438286fd01e616ac55c858102c21c0c23a848502e735c40b9404785920a24007810700aa06a40fd844904c6011c02186ed0dd2077c079821b0381098e49588a504a2228a0fdc2c9051206a43f287410df203cc11381c190fa2ae44c782630d7505d60a6803f00aa049400781a90abe07040fd817510ba078c12083230536129c0fa810705a6099440e871f0fca1d0437c87cf010203cc55c82cf131d0996092803f0abe05340e081fb02ea015442e829b0352078c2538241064607d4169826f0e5a1c1c3a682650fba089c6d9426f824a00fc02a855f029a07040fd817510ba09fc14d81a903c6129c120832303ea0b4c224800f020e06942d484450852116c373881f0e2e089c0eb871b02c21ca413787310cca246222dc0430dd21bcc0798ab9059e438a224c7190dea1cf43e580f31bb510a6871892b088a16a40d282f10dce0acc38642f184ce09a434042d3801e041c02a81a90f321eac3ce86430e26108c46a88d9059f099c34c417580aa06943c7877d0f021c4437687350b520a4402182b30eea05d40fc42b383520b3c113808101a2229c34188aa82eb134426d84dd0f221e0c23e82d30d2a020c0ba41fb838200fc02a84a103861abc26180cf03f6099425787410df2020c040881122e21e72132c7070e9a020c040882d22e21eaa116c7f5095e1f920fdc03f00aa070c26186af1269070601f8055024a12f40e984d1038204de0d48055097a078c3be87810e221bb48c5878d0086350449189470d62099c2ff813683a706a402a84bd03c607e40e987810e221dd4376918b0e6a010c04088b083a712f40e6c05503831abc0a9c6c31269033e0d48428807f0494028800f0352002c250855f07ba0fa41f182b3024207348ad844903f608b40a9814d02ce00fc27084e51bd215b48bb850311d63c4c2a6857f0cfe471431a86010d0e074a01fc153007e08b422481cd09420f741f183e903f2021c067850313a2070447540cf845a0acc0a98191007e0fa40e683dd0352128410a80cf09fd054e11681fb089201441f481cd22b600fc15981210942002c1ee83e3071a0d64092855f02a639cc2bb85791dfa02840618de91e5a021c307853f1396179c305840d0ece3744275886f112e457c3f382f10fa1054e007810707c60fa41ee81a90016128418e83250646067441a80c31aea37a42a681f9010e2644321815304ab0b6c29d4153a2b207e4043800f020e18f4305874302a61ff2116c1fb0892128411681831d1238c2116c0510566048401f844908b607ec1f481cd22b6069408784a100160f741f1838d024a06a42af814d032606443e386c102b60614078826503f2354c20982550b46140c216821104660dcc10d857f0d6a08b4489891c84cb456c0d284a100160e342af84e51bd207d410d8327047209945fd854d0afe1a5c30085fd21c5116e0078e8b02161f1c0c241fb839a00fc31b8449039a00fc02882b30242)) (q (ReplayFast.packedGroup 6 0xfa404c80c105c607dc26885150a3608541318283063e096413f8f01039a21843c887830f1e1e043c282890b4e111424c42898ea61bb43bb87910f061dfc11080a7058e466a141c0950476002c1f2809905c6098c0d4803f07be030412181f70a2a085428d84d100f2157c58281e11e0207343a986ed0eee1e443c1877b0442029c166919a839b06a400580c1042a04940e6849b12b9099629388ce84c708ec00583e5048607dc28d91ca812b08ec03c803f0352002c250855f04c6150c132809507c60f6c0608f5d0a060a0c07b85a30aea1b7c47590c500ae13040a6812509710a0e1ed84a10a0606a48c78105047209640f042658476098c2a1800b013209942d1827f894215cc7c8857484cb00fc005823b04c6026417181f7046202fc11c83270436150c03c8051001e06a4250855f0562140c28083dd079a1b1c13b855d08662c14093814b020209942ac827f09b21d8c05387b884cb1d4c37687770f221e0c3c6877b014e0b34269919a84c712841d984e0847700fc0d4800b094207e411d84dd09be099413184270182140c8ec8f5c84cb08ec1f3826504760f6c0d4800b007e030410a823b03f20f8c26e84c1239604160828057097e002c05f81cd04fe1ddc3c684f10f0909fe361811484cb07e411d84df094245dc11c857517fe07d2131c3e7047508f6273805506463fd211dc1f90476136c11e864922ea43f418e84a10aea15dc00582630fee0e32131c03f0016003c0b180511d860a7a11dc6dd03f107ee25b87650dfa029c3dd41d78eba1bdc05387b4839b12dc30487ba82db47ac466412583521d2a08ac49b1191041626080570352041436191c5178d0416260800b017e1d4c376877723162a2206ec13b06e610ba06cc03f001e002c2b6856b02d1011e0fc80d909c100fe082803f00a2011c09283eb06a6037408a84a100160f9c1c683ed001e06648e6819d1dfa3b0c0908503063a0c7c4758e8b1e3a096c0e64125820a011c06e91d7007e0494028800f001612841f583e707da036c19f838d02da02740ae8199239a067477e8ec302420c742ba80cb030214cc085416d807e0f9c1f6804702da06740e9c6dd0a8505b601f810500a20fac1a980dd022b1184216410587c200fa06ec03f07c2041401f80dd1d820c4c08a85a281bb00fc1f680dd008e00fc1898109094205b206ec4a100160e440828047007e04942bc830502120fac1f383ed067e074c06e80db056a03dc06541d3807e011c182810907da23ac1f583e7067e0d4c250850700a237543608125082e036427289d103a60ad407080f71e2612f414d90831af614fc7fe84050a9e190c4c690e31b1e30920e9c3ed07ce128406c84e511d60fac19f8507001e037c11f80cb098214cc298810b08122bec555918115e104260d48a34820b011c250819d1dfa0c142bc40d985ca3fd2065c4a10a0e0d4c0d484bd11d6032a023c03f016e02e4092800f001612841f583e707da036406a80d710e6222419f838d008e23ac08280f70e1204241948305032e15d45a185330a62041c0e6c4091589042602884a10b0e1f142ba857305aa2ab42334105835212f4065c1e30d661e4c3be878f231615246294047807e02dc4448dd0807f014401f80470242032c02880470242242421840cb90e610ca04bc0cb1d2a177c40d8845105619cc1d04047807e1284023809705be041408480f704ca14cc8a285750626168c77e87710651041616f8105030214dc1454109807e015404b81d7008e0b7c09284a102121b048a281830aea0d040d4805503c6095c0fd823b039a1e0443181d28477002c1f284db0135054e12b81528213003c08484010ad614e2084c03f021201420fdc1a903c620544a387812316397c6fe41d7a1ba43920e9c1a903c61c443be878f23160a44178892281eb06a44bf898304d2262a04bc047007e014404b86c101ea3a1408441a5897a0962084c31303f503d6028800b0942011c04b815d1e5603d4360831302b60b9c01f81250b0a14c4084818503f23d1c33e81a507be07061a9842c834b01540d484bd07de078c11486c3051904260a682e700aa06940d4800b0abe05e40e0809b07ca463c8ad81e3054e0ca410d81090d5e160c40a86c3087a31a449141c180aa06940d484db03ee08c48ad84bd043608e408486af0b061b0c21e892311ee1f2a084c77d0ef6075c3bf4097808e03d41738051001e002c2509133012e060c0858109062615e476183a70b0a150c04d410980a203d400780472266042c01f819d10e6089207ac047007e01540d484a1051614ec07b80970aea0c4c77e85a30ee215740ef863e812f0c144338f8a808f00fc02a800b008e026404b80f502120f9429d80f702eb46248a9410981ea002c0238097013201e401f8055024a128426d82e509be150c0fb821b047208c426081090a620ec41ed83530476140c0ce866511d61acc8c58c5082131304007810700aa06a420485830e221df43c086ed10c60a1475540f58016011c04b8099001e03d429984df230e1c847ab40f5a29e06a425081091d820c4c1ed80f51eba05b62818dd0821312848a285751dfa03d61d983db04763e5a023c16d007e03d40f3800f0016128413780470a6614dc0e9834102120f9404383df1322273c1c6915f22ae1d0a023c0f503ce09bc023816d228a00fc02a82630942) (ReplayFast.packedGroup 6 0x28e01f80a503fe0774048826f01ea070c005814f0382096c1f483df07da0cfc1a981fb0136288c051879f0c66479415891811485028e0a8876510461bf405191e484b707fc0ee81c300161db43d4882b04b60f741f0833f01361c14051808513a1096e0d48839015a05441a9837106e6078a0e0c1ff03ba0f6c1f283e307ce096c41c414f812209bc05280f5007e01440058f29029e0f6c0e0414f83fe077400584a1071a0f741f083df067e026c3b687a90e0a20ac053808505624792052c0510016053c0528f2905ba1eec178c3c708590b7600584a1076e0e340e0c3e303810296048814f0f2a03d401f826f03ba02941f583e707da0f843dc87c30f760d4c26b82d182a20b4466783bf19810b461e083bb19bd02960ee8757014a0f6c1f187bb04b707ec1a981519482292c1dc8a42814b1bc43ca81c30352002c04d87b9010a2744051833f06f20ddc0f140a3810a06a48af8987136a27044f180a3014a3a7401385b6829f03d40e18091007e014420b81a90016128410a82330522084c18e831f23b207842c291b510e6035c02a80c1076e0f7c1ed84bd0866026c298853302760614043825b030226e429389c281eb070c01f81a90016128407a814f076e0ad42ba857905a60f841ef83db0792112c28081ff046633e485581e107ba0244005809b0b0e09bc02884170352467c19f8055097a14c42998433085a04ec7428185010e054412d8181172e26f479289aa84b726348bf899682a3262c2938982829f03d401f84a109fe141c0d4800b05a6156c67c8bbc81eb00fc028800f0352002c2cd865101ea08cc74782110d3646d443982a1024e10ca07ac1a9094203d428185f707d20fb412c8bbc81eb00fc02881dd012209bc328859b09d6105c00781a900160f7427c83e107b60f241e6809b067e10b421981270542053c34e83290276161c12d80871d8a03d44c889cb131a0b442b882d502a20b7478a897d04a2260a16ec023004a401a168c03f00163b1404880511c060fe416e40f58f321e5414180f484b70b640bf84611c05053e048800b01360c940a7821b830a3d1c0c1414f864a086c007803f0ca2049c048800b0136014413781a90abe021c76282b704b610446a9813b0ad6078c25382dd0eaa1cdc3cd87ad029e0b4216ec9a905e2273c16e81430ec50bc63fd8801101613a43fe42dd829e451c4e7425b810e0c94150800b0136096c0a581db0aba14fc1fc860f13524644305873302aa1cfa167c13b03090ad600584a105a60ad40d482ce85a70f442e2828a859f0c0c8d042cd8eb21e5c37987db0fa61f44054828e85971e5416487b0858f015c78080d704690ad628083df0a0d0ace3e984f30f61063e24a818e82a31d643cb873b0fb205444d442b18c122602148c1a90466077c18f8212851307b462b42838eaa029c377427f8f2a1bc404287b884eb0fb48a8423b85be43e204ac60918a1024604a83eb0121054e134826b163503763ad87e9015a1eca048c23b012a036c04840939df611e43dd40918476025404883e101aa06a406e8214812308ec04a8093067e00fc0288417035212840a983ed0122090c26083e106a6140c13187b70f861ddc47984ad12a6155449a42638c1204940e8c785015a1d4a0a9c03f03b90246049833f0122079c0d484a107da0f848ca83530a06054c10f87b70f7628cc1218777098204540e888d0848706a40f1918901ee12f210fc353117e074c520835f147d074e40d84f11025054e4668a29146e29b453a81c91a4e37cc70441418d86462a06ec1a909423d748ec859b09b613fa04ac09509b60b9406e814104fe128428183db05621b740fb4141812a136c06e815307ba0b940a084c0830300ec891415381ba129c04a82e509b600fc0d4800b018208540fd815311d628a451b8a5d0302150c0fb8327047209dc54782690dea1fcc558877c8303161404a4153812a136c0a983ef09be150c2d14153812a136c1f181d30b45037604a82e501ba050611c826281bb025414181530486025426d803f22d20a240e6805707c6054c8b4809509b6090c144803f039a1284005838d047602648b4809509b60b9402b805301ba23ac1ac803d007e02fc03c80510352157c1b98291028204046e7821f0dba07dc1938edb021e06042ee83d50de221c437a81b5096e28ca0a0c05706e61284005838d013223ac1ac8053007a00fc05f80790352157c74282b71dba43e40a0813b065209d410d821f0afa06842d582a707aa17742e086d91d8e1fe43f085ad10190a9e37988710b023bea148c05706e610b20c0c6d91b463b1c3fc8841096e0bda06ec051001e002c2b580d907c602640c080dd02021002144c03f001602fc1ee8057024a0f6c2d182890936182437880450f6d0a2619f81a9126a1b0c29882890eda1c14415881b10b2211424a88d10b4a10fc1a28364851312b4366882082a7090c04a82e509b608ec01f8051001e06a400584a105120a2c7ae85030a020f742b580d900ae467c1ed842d013210040c085310202054a146c25712690a2e1e880c085130254141c5850a85090e04a82e509b608ec03c86ed048609fe11882638b0a07da121c78d045e00fc3a9855f0eee029c06685dd0db2368c121856d0ad61dfc3c5848902aa2fd2121ce9b1d8e1e4a04ac23b00f200fc0d4800b0abe02541f2824307be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x454789837306f20df4152842d0866086c09d80871d8a3d5c15b853f059a0fe430782f1132226d412889dc822b024400580a50516036405084a109fe166c11a81d107c6026c1c681a9007e03d467c827721b609bc028800f022a393c21684330436049c043814b139e354c2b581430f3e208c4c683bb139504560d480a505160364050803f01ea33e425084ff0b3609dc86d8051001e1574174843121e6049c08a82e9014a0a2c02881d107c60a0c72980d90142128427f859b046a06a401f80f521b60244137800f00160b440b1857102c90b46043800b013612841c68467056e273c16882f10eaa02a43d042f1a2b2457c8c8874285a31bec16886ee85d30294145805103a20f8c1418e530122002c06c80a1094213fc2cd823501360e340d4803f01ea33e413b90db04de028c6c581490d6a086c04388b5139e102c24e80410c020444375428386fe344c21641d18352029414580d9014200fc07a8cf9094213fc2cd8277046a436c048826f01460144007800b06a6130416383ef085a10cc8e58f291c8a049c44f816f8296045630b80c9820214fa052c0d901420294051809100a2105c0d4800b07ba09bc1f083df07b6026c02b80c9042a1ddc3ca87b90f861bc426b808508c503261ed833f07be13041f080570016026c1db83cd079203243ba879d0dde1ea43cf8953008a12b48ef89748193130402b800b0136263406490e3238e2eac5d29137135d032626080570016026c0d487810dda05bc0c080c906c226fa06cc0a50146024400580d907ba09bc1f083db013604541e483d103a104561ef84c107c2015c0d48283042a1ddc3e187b7095a0452141c3db067e0f7c26083e100ae0f2c1e782830eea1e7417486ee8507130402b800b0136263417882830f1a1e04376878302de0d840428e9485070cfc231914b05050bc619f84c100ae002c04d840b0506244c168c4d70e090a0e19f84a110220ba437d40d981b20a0c145c0a50146024401f81a9001609bc14583e307ce015c26080c1039a08543bb428b80160a2c06280c1236a21cc38780d701aa130418882d10eea128c09242d1867e1284005838d05a21e1441c882309ae0b768a5846285a3130419f82d10f0620ac41884ed02490b464c684c105a218ec26b915f10360e7c4a942d1a296110a145c4a100160e340d482150f2a1eec3dc87c309ae0b44712835306e60fac0a8428381b202940518091007e06a400584a104de0fb478083e907ca030419f838d042a054206cc0d907ca03641c980a3007e014420b800b094213fc2cd83e307ce0d4c16384c1051610b48e58e45028223245398d8d14d1036627580a3012200fc028800b09420e346b58283086e0a2c16e84ff07d621cc06b80d5067e130421682f123960bdc2b580d905ea1e7c3b188290ffa05548ac42f780a21284688857685eb13042758091007e003c2508e030aee10046a980f7080a14dc8ad91c905ee135c17a42f78eaa1e843ce87a70f560684249844515090bc6260833f012235ac250800b071a00fc007856d0ae210046a9840505e2050c17a87750f3a1ea43d6851d12a50bd60d4898d229622d44ee8991136a278c4e082510ca90bc6260833f09421e7c3c1882310561d8c4088829105e263431685ab19ee124c4a984730d620d6c2e142dd801600fc14183ed05150a0e0488d6b0942002c1c682dd09fe140c2cd810905050b76250800b071a0fb4141c09b03a1096e0d487750f3a045424d88d082a3002c04d87770f2a1ee448986f0814b024401f800b094207fc052825b018a0544281826f07da0f9404d838d03a10546005803f03fe096c06280a51446028c048826f05060f941f183e709820d4c02b81cd0eea1e143c680cd02a213c41d389888507002c250838d03a2026c06d83eb07da0cfc10f8a4a84b702940ff8091007e014400583dd04de07741f083db01360cfc12d814f1e520bc212dc3db07c20244005809b007e077413783c903a3288c5218a4923022602052c1ff014600fc05280f507ba0f341f083df07b6015c31f833f03a20966199892c83a30cfc12b8521054a050483f40f58942140c1f681fa814b088c30480a3012200fc005826f014a0f841ed809b05060a244e840a5a1c6088c30481ff03f607441f583ed0396130462840a3814a07fc07a803f0016077423c80a31e522a1c0058f2908f218242968c48844718245d640a3807e02940ff81dd012209bc07a800b01460f741f083db01360cfc0a782830c1227441448bac829f288c0a782b1019a1e7c319839d073e2992066c1ed1491028e051803f014a07fc0ee809104de03d400580cd06b20fac1f181fb0136288c0a782b109e21e8443880851045053e5468a7f23022742066c0a3007e02940ff81dd012209bc07a8353029e033416884d702a207fc0fd80ad07ce1d8a066c03f012203d4052826f0146053c0ff80cd03f618241f3882309ae315a066c03f012203d4052826f0146053c0ff81dd019a0f9c41184d71491033607a803f014a07fc0ee8051012209bc051825b0446142423c83ef0dfa0ed403c80cd0bca1ac412c822303fe129c2878527234909664098259148e12a42ae883a84b70d4c722842c829f0d4c0ff81dd08f21d543ce87a1015a13c453f8a8d14ea053c1f386ef038229b4722868483830d7c1ae8eb8829f0cfc3cf839714d9) (ReplayFast.packedGroup 6 0x11443af87ff003a044c09c87b5015a0ebc2ce449b835216b453f43af835212842818d9f0bee0f941f4877f1e02126c19f83530ff623444644139807e37c2089c01d007e0aec3ff800f001611443af849303521284406813905fe085467c83af09d613fc3f185490dc6184c29a81131aa6051a2a4c03f057620142fe800f0352165c2cc856104d215244058b6d101214c42004535821e00fc15d818f01520fb437b4451807e0aec2ff8805003a04d406ec00f03320484201401d807e0aec250801d01ba11b40dd850708a21ffc8c185ff100a317c61f8457170906ee00781a90942085406c81ba88a30374236801d09421144283833288db00fc0078efd08ab3b5409344518bfa00fc87184550556310c527890d08a111565be8a1f0c1211461df87ba875f06a4250821521b633e487b84fe827300fc15d87ff09421ed42839183015a292a06ec01d007e0aec007800b01ba1c7409c846b100904e6007800b007e0aec0cc875f0ffe04e43da80ad149e287c22b8a428273003c005803f057606643af83170fc6044401f8b251606115c59840dd833217f401f813902fe037418b90e304ce1d6c0aa8b890ad237c43fc431783520c5a06ec17f033217f401f84a121c6099c1d782ab0ad2287c06e8ed50a0e1f243048b84875f05fc2fe90e304ce066401f81a9149e09ec06e417f8bfa00fc58182ab166104e609c8199003a05fc50a85ff106e1dac0548703075e02b43e043af8352128410a83af1d9e04221d7ccf90352436c2fe803f057608dc87b821116e2354c887417f803a00fc235817e87230aac50f43338bfa00fc5c282ab18bd0c5e7b18d2a82ff06640d487290ed6044413d87f0827300740cc8113807e11b415d8113100a04d601f812922c22e22094c455007e42ca089c03f08da17f408982ab188631345988a4f08a606243b54113a1c600fc23685fd03522dfc5c48b0316fa287c2288267106e1dac3f880ad1ec6459a00ec01d007e2f4a079c11304ce191c432401d8942002c1c8838d007e0aec0d483a307c60e941d383e507ce0d4c02a860f02fe00741fc80f30982095c19985710aaa1dfa079c055007e06a41b590ab097a17dc07b8d7506423d5c0ce85a1081207ec4758a0e803b05fc1f3805503f20d4c1f2803f001e06a41ff910d026a0c5c2028129027203dc2988535003a0dac6ba90ab0bee3d8c0fd859d022623ac50d401d80aa00740bf81f90352095c1d780f31322235447288db20c222da307c4a100160e341d3800f057f104478e413983f20f9c1a9813900aa0f940d4918f03c60afc12b8141010219e44ad460b801612841c68587079211e21a3c851068e2082303c7b90f7a0cd43db46058f761efc1a387b68c0300fc2ce45ff807e11aa2fec03f20dd17e625085070125074601d83611a7207422f3c1a91ea1177e6099079170515d67e380090ae908c65608023174d084e1188213063a07da2e2c3070b4116b6521820517a916ae01f91408b5307dc7c381f88b4f25ac0988af28b47198c33d459b981630dc5bd407380e60cec1f5835286d706a40f1433d86d60cf41ed8e248b1300fc894458780e646c22c1c40d053d0fd61bc833e871319c432b838907ea340a26ac67109a915fe20e8b8c8af3006485d4577806200ac45f45559236238c2aa81d517cd15d66738c8a8ae7167c10885068ae330a46b68b788adb09c484a456b8ad6007c00a89068ad726c400c88ac8ab314b45bf45558392238a025c0290095153e15b8336819b26040668a228a733eec60f42a384720a8a28ec41b0db5143e018815980ce16e2083c03500ce1b4a05ac13b10d6016411f80b503c20c7c14d8159020d091e12381b880eb01d479444f9a1e2357c274c41708962e3226fc2052036355c24e44dd86be3a0a02dc12f00b513662d885bb0cda135632b8e7689a704840cd44c58872360a25fc7790eee004a25cc4c51bf112de03690cc895f0cbc88044a987721a8a251c03906ba3a0a24ec06500623a7a242c019003e22aa240c485006e1202242c485142600b445c4485806600c42424499806e00cc50c448985423c5a242c02911d91206018802b117911f610d805688eb149c61344738396008c6858fe288cf149c656445b8a5a3292224cfb918cd108e01682690845110e71b85eb21e910f686b8a3e886f101414f4429807e0cb47a84423803207240d743d5935a271415589d4876b0fe4881439d9eca38921bfc063073234a21b2c1a70c810c5601c8fea81270f64049422987be08a2182c0631a290bde00d8fd882af01a40ab42f580423bca178c0331dcd063e17f818e85d310148f142d1892a46fa166c30b1ccd0ade013890a8517004489c428385b6470211ac3150c0908b60748128843707e411c8e4683a300b480c411583da37ea06cc30f0612049a052d0e3126a20cc116877c814706a44a9855511e502468228a3c80a3050449a403f812200fc02884170016128405180d9014a04540e8838d1ad60fb478083e901360d4c19f8235131a086c137914b1396118c1dd878484df208c3b180a90df5086e4c684a100160e3410d81ed226e2e9211ac7550f4202a4377421b8942002c1c6898d22be272c1dd882283a30f9408ac0a501b202840518091007e01440d4800b0942157c137828b09d603d427f8cf921b6166c108823504ee07441f1838d0136)) (q (ReplayFast.packedGroup 6 0x7425082d2809700742fe803f0576003c025880301b2014c2ce880d02aa02fc3f1812d0aa202e20aac03f05761674406804b10060554220855101ee152c3f14155807e167402982bb0ffe00742fe8155032e33d4406918309da0abc4034155807e167415d80530ffe03645b2819b061e460a06ec03f001616847c188fe80a700fc15d804b1006014c3f1859d101a154400e83cb1fd102e62958b6680a7036401f82bb0096200c00e85fd001e06a400580dd017a02e418591430f6a1bdc2d0811f0442203438e85a505fa09dc6ad80f705261dfc029880908821f340208645049e245206ec04b01ba044209cc52b0b29044600781a91c2a09ea06ec01d0612077206cc03f057617f40d4810f21c6099c06e40bf80160314184870e809700fc15d804b0f6a00747c1880d017e1ffc06c83ed07d6035c403829109da1dfc081c4c10249036601f82bb017e1ffc02587b51f06203400e80a1001e002c19d80c10dee065c2c98121055e3c4c3bf871d100e01042768eb9094e049205fc03f0576012c3da8f83101a169400e80a1001e002c1e583dd07c20f7c1ed84ab08d61fec37b88070ffa1d7c40281a7045e11c417f8495017e1c6c06c868f1b4a11142ee88091b4603dc0c7818d23221cfc21f810f1b26200206cc7fd0352128403c80851bd2084c3cd40bf834e111c021849f1b3244f2025c01d03fe012c79c81dc809707fc00e803f0576040c38d804b03ba134c18980d8809700fc15d81030e361f8c0ff801d0bfa002c13381b500961dfc09082a1084202fa081c03f05761f8c0ff801d0bfa003c0978103024e065c2d080a901b209a47f44103807e0aec3f185fd0352012c133826b0a56301a06cc03f057620340ff801d035202a4235880516de460c27787ff07be201a054c00b0942161c1e583e70185012e2fe803f0a562cc200ec03f0576003c0d4800b009603640cc80a90e3a1d7c08187e30222007410a8154815303640bf85fd0352438c1338139003a085419982052195007600e83c9015104e62fe803f027105563da8a150c122cb209ac52d025317f401f8b7f0556313206cc04b003a036478983dd07c20f7c12b84c12396014206cc01d0096003c0818127033a0c8418f83dd01b235e4084c3e100a9040e00e83dd00960f841ef805502060a546ba83211ab5040e02a84c104ae3a3402840f3807634fc69b40d98096003c0d48cf901b2067478f40a9809602a47438129003a012c1ee83e10152438c74385fd062e0424081841701e504a667c800f0352036478f4103803a06a40548215079a0f741f081ff00960edc2fe803f05760c5c08482670fc6199c2cd40dd84f61f8a054c01d009617f401f83e107ba040c054846d01ba0f3476a8109086603cc871410980aa00fc15d800f001605fc477871d0ff6010c37b40dd8c0202a600e84a107be14041ec85ff01ba06a430a827b02060f842fe803f0576438c094817f0212099c5c480a90fe104a625085010f6a075c406880709de292a084d0e3003a0edc2fe803f05560ccc0bf84df149d0376081804b003a0f841ee80550bfe17f401f82bb026a0374402872910321c0c02184348207012c00e83e107ba01541ef85ff007e06a42508efd03320674280831f06420f640ef86150982095c2ae814112da14a44bd404b809603d62fe803f172503762ff8a1f026a1dac3e080a70e0502a62fe800f0ad215945b4813510be100429b80a90fc1012e2fe803f0576037407a85ff02522014155804b189903d606e803f001612842348f2a81bb00742fe803f057606a41ef83dd07b60cfc06e846b23de0f241e381030ff61ff43da8109087a0cd440080f50446288a07ac2510a5603d2081c5fd007e040c8384109803a0f248f783db07c200fc15d86f70ffa1f343da823b0e7e465404182b113a1040e87185fd003a0edc01f82ab0ae20ccc2cd8a4f004e182401d8065206a16bc7408c5481bb007400783db007e0aec00584a11e56100406e9191068e04240aa8537020608ec14e8f31084e1cfc39b91470bbd05563e6875902aa1f621a3c5fd007e0aec8388bb1174a115c4024109801e10042fe803f0576094407a82ab100a1cfc22b8101157d03d601f8411159102a612884111545012e29685fc803b0424054801d025e17f401f834701ea41c415590e31886293c6b783bb077e30dc199835306b2393c72983730ae2471c21a8027009503d61a3803f021211ac00e839101ba0424054801d007e287c5be83bb077e166c19983531b160dcc07a8cf902910e462ac85fc868f00fc084846b106e04d401f810908d60d1c41b80a90bfa003c2008b89007e003c00585690aca210441e8ed50a6e1fac12287d2868f20dc08480a9003a055409a80dd0ec9042605485fd007e002c250838d02120e9c1d281f907aa177c3d081ed20e2456209cc391149d044e1a384f30c090426250800b071a02a401f81a9074e0f941d283e306a6166c0848fc30429042608481f901521284281879506660f04066410983f202a425081ff0a060ccc1e084f1019a1ea2054c03f0576002c25087ff02260e3405487b5074a0e9c1f381f90dee1e6c05580cc815312840058113071a00fc15d87ff0352085486d83ad0f3602a41f284fe8153003c005803f05763a1c3af831102121bdc1d383a501520332089c03f08d6003c005803f0576) (ReplayFast.packedGroup 6 0x3e48a180b9014a0a840a1847f02aa051c0b8873f0e9e1d1c09b8537048a1cea0b8c0ff020220043ea8245026d05563f68d930e79050e07c848d0b4a450c05c80a5054200740a681430fca1fb431181470202353c07881710e79050e07c848d034e02e405282a1003a003c005855105f2051c1ef81430ff6201c4008439098a040467584eb02c612ac3da41438542051c09b8245028603fc08087d482870a840a380f1029200f40a18b751ad21e8c0bb8746828712342d287cf0e7610e416286be826f154401f8567194503e607a804b228602e405282a1084200740a687010fde21444138803034e169417c80f910862dd40a387d701e204041ef828105821d24425847f021308bc18d40f98e02205c413833f003a053400582e908ee0cd408487a50472086c6b481f521fa0b9426887d70e9203e442741098b4a069c01f81a9010a089c16189e51376279c2c88260814b02e405282970211029605280b923ce2d0a052c0f500960d5401f84c30a8e479c89783df014a0504290852b19e103d605c80f5017a0c7c084d1e7029103d608480b90542007400781a900160f7c0a380bd06420c4c0f08163097a040407a4109860e02f601f859e817300fc05c8bd2817703dc08440b9817202ec05e810987be0f840d240bd817602e4084885c817702ec05c803f0016128407b821907b60f8402a8d7523120c94272809b0b1604a449b40bb801e012c1ff80b9007a02ec07b82191aea46241ed83e1064a00fc25084e50b16002c04d81290822061404389ce817702e401e836b07be12f205cc3df07c213048e5805184ae01642618050809702ec025912f003a00fc00781a900160f7c1ed83e10286130402b8481017a095c05c809902aa07e421382e503ea0c8477140b981760f84897804b07be0f6c05e825700ae007401f800f001602e403c81791f0e36144968137084e150c0fb819f05723d5c0b4818d876a15020bfc39712e904de12b8057098205fc09b881482ff095c3c087110f1a1e0c3768447045e0cd406887870bc214dc29885bf0ef60504649878e826f00fc49a90e30396245a05cc0bb07c244bc02583df028602f412b81a900ae1204260801d007e003c005815503f243f417184d1084e0c847b18185033e0ae40b4846507f2042c2998137028202e20aac3b7035208a42aa8697019e0adc1cc80631c0d02f602b801d001e002c0a48b431f2a0c7c05b819f02c6243c29f40bb8096007401f800f0352002c25080bb05420f7c1ed80bd01ea12f40f08321064a08e40cf82b909ca058c30691090a7903d61508149007a0f6c1ef8147003a03d4884817b02f243ec01f84a109ca3b820a1c01d001612841e38f2b08be10ba094c4a109ca050c87440f587b60f7c07882a10842003c8b9810d0a6635a4213843b010e050c4e740bd803a00fc007800b1b263fdc1fc842f078e119205dd143009644bc01f81a909420f7c1ed83e100aa42ac1b58243097a139407b8d7906420c9415c858b001e00740cf800b02d21284272809b007e10c42cf845f0ac6050c8bc40438f6e1c5402186f08173205401f8fc0814b130c05240b7807e0c7c19182b880970f3c219401d807e17f400e804b21c602dc0ff80b9076e02ec0bf826701ea105c33380bc81eb03d487185fd009602ec0bf8267003a02dc05c83b703fe00fc00783550b36199c20e8129079644b207ad0e30bfa012c05d817f04ce02dc00e80b9076e07fc01f835901e902ee05c83dd017503d667d80bd879e166a05dc01d016e02e405d83b702aa07fc871804b007e0f3c2cd80bd082e06040e181c900ae063205ec01d016e02e405e8e7e8173063c0aa81970172438c0e585fd03321e14025803f0016128407a82ab07c60e343c1846b18860e043c5418fa1c6065c05c81550396066405b801d031e083c025803f06a61e042cd8361058e063602585fd007e06320ccc1a9016e00740c78209032e0784150829506d6070c10781ff21c6012c01f800f001643b406b859b0182015401d8f7522160d6431384171c69065e05b801d031e083c01f859f0ab5063e05b801d0016063c11b88a907da03020c7c0b7003a002c0cb80c1031e035c148418f803a0374025818f0665065e00e80dd00960ccc05b8593031f04d4871804b0bfa00fc0aa81cb039202e4260837d031b10d447e41358f1a1e4c27687848173012c2fe803f17020aac62a40b78096007425080b9016e140c19980dd11d502de2fe804b016e04d20aac04b0bfa00fc0aa40b7876e02dc025801d0bfa00fc007818f0b360634896841703ba0f4479c8f730666065c27782490ff1065e02590e30bfa0924333418d8796007205bc01d031a0f2c025803f016e02e400e85fd001e44b40ee8f3904921fca0c7c3cf0039063605c804b003a128428188390666037474c4155a0e22da206cc2b30fc102e6029801c816f012c09a85fc80a7002c1ef91a68097012c00e888900a60c3c05b810f033502de01f82bb00a6007405b86f70142003c00580b90d56152c348871d01ee1dfc404822b0c9902e601f82bb00a6007405e80b700161f8c19d803f0576014c7b9880d05f2007405e87ff016e1bdc0d384910096128427f85a509d6028400583e907ca1fec1c687fd0bfe20142388a85098a111c40181210e35014e01f82bb00a620346f881dd0039014e005858d0096))) (q (q (ReplayFast.packedGroup 6 0x13046ba842d0642100413b815d024d03c61ee809707c201540d4836b04ae08a44928911039625d205dc3dd012e01441f0805507b60f7c07b800b030a05d404d40b987ba025c02880f70096007400787df0459025e025801d007e003c00584a101e204841ef83db07c2025c04c81630176109c27282db017102ee005804b01e2048400e800f012e05940b183db07c245ec141808700160f6c1f0809907be03e204bc0f107b6012c090801d001e002c0868169012e05ec17382df0319025e02883e107b603dc00e800b012e02ec0bc809b08fa052a05dc03f012e183402880f70c2e23740c2409780a203dc30b83db07be1284272809703ea08e405d40a3894214041b1835f1996028c74d40a78942140426087810da2049204bc4a100a203c41ef83db09ca03d4268801d0096048408683e1024644bc07b81a900f205e40f8814b007a015c0f084a7012e1be437f86fb0de6160419a8c08812f00fc0d3809709fa029c1178511022f372c06840a7908a216440d876d1056169424a8674812f025c08b876d014e1f0a086c05101e20f841ed83df0096048489780f7021e007401f81a90016128416c815f0c2e0ae4795825f05d60c84183850103ba0f64215855d094e130434e803d027610540c2854100f2162c2688117108a216440d88530eda1f0c382843f08de169424381a10bf503c602580f10276014407b801d007e003c0d4800b07b60f8419f8057021a04cc306821b1b0a15140c2831d0a82105413b840302ba04b2099c10d01e20f8402b83db07be012c09d803d00a2043c00e814d001e1284268842709ca03d41738e01054601e48cc82eb0326129c73f812d061a18b408b884b10b2206c3b687c30e0a10e42d2848d014e125c2f141178976144435885e50cee034437c86ff07421bea086c0f107c2015c1ed83df0016128404c810d084e139417290fa821b012c00583db07c202641ef801d007e003c0d484a103f2021c07c858b063a0b6c0b1816703222f1486d850113a2273c15886cb0e8a1f0a07cc1f9007e04a44fd916c81e30d54028803f1da603e4078853301fe0f7c1ed83e1084e39b40fc8087021304a48ae40f980a23b4c080840500a20edc00583df07b60f84897809901ea07e404380f90a6204a207cc1a9116626d44e089e313d200640168fa281eb0144298842681e30144769801d001e04340bd803f0a82162c07b84a107be0f6c27291890177130415240a58682003c00587b7097e181c4a9409fa1c629241028c56810b04944bb8cb31442332a028c3dd0096007401f805103260f7c1ed83e1067e0214090811f06aa167c2a380a50542012c1ee801d00a20f7c25e83e1010a0f6c19f812106aa047c0c9803f0b3e151c05291990352027c0f0823910ad029625e81a90282015c5e48c01196a33344bc81c91441021625e805506d60504146405187ba012c00e800f0016021405b816907b60f7c1f080bb00a20a5c09e829d025a0ed429f408587ba0074007800b010a058c1ef83e1097a027c02b8051029605ec1ee808507c2002c007801d02c60f7c25e809f00ae05ba04fc3dd009606a442e81e109ce0c948cc82ce810b0f74025803f001e06a404283df07b60f8425e809f024e02940f080c986420c9415c40a5897a050402b814b014a03fc06440a5807e002c04c80a505ae02e68ba83210571029600580990352128404384e5116226fc4d989f30392102a04fc4bd007e048c180805505720dac16c82d7013e050412b808711610216025803f001e04b418082b904aa00fc16a82b88107154c871404b87ba00740a681a9009602e407a80a5054210848a1808301f245dc1ed833f0212205c3808851104e1e9404280f102c2057c3b4874917ee11fc11a80a1014e0ad423d40f1854210843808827010a16940d3800b09420e3c424915f090e11c433a88431aba051c080803d01e205dc3a44109a2ee0a842108355001e06a408487f91062208438587af0872021408b84030edd045e00e814d02c2057c3b98751091e045c43f8ea8821345dc150842106aa00740d481330aa204240af80870e4a270a084c00f08060422099c48d0b4a0cfc00e814d001612843f286f50fce1e6421c81a7010a3aa439e815502be19d41c7915e821306a420f85510daa2cba07cc3db0172029415080f90039020e05c80a5054200741ed808301f345cc0bc8146810703d4025914301720294150842106aa003c19f80f90106101417483ff021211dc09981370df21bd419a855105f2226c09c41338352107c3fc882102660cd46378267168d04de17481370fc61fec17c8142826f0ba40d48355001e10141ff841f05e6050c3f28551026e099c5974143891a16947868663034e11dc19a81430a8e04e609c8c6e82872d0c152803d094e0da209cc5a5091a170c3718138821306a407a804b22860d54007840507fe107c17480b9014a0a84210803f0fce1bec3fe88310aa2069c35b882908ca47bc3dc8b2f04ce182a041c0f901ea450c05c80830fce1ff441288310aa22dd417087d0810703e405c80a50542108407a801d029a020c37c870b0dee1bfc21c85a5091a2dd40a381010de603c437482c1034611fc0b94083a28602e405282a101ea00740a681a702861fe4423880d16ea051c08082ed0fc203c43a883df048a0a04160808308fe216444081088287) (ReplayFast.packedGroup 6 0x6a418f83211aea34f40f04051807e16841898050815b012c08881a9003a3ad4038c21511d600fc8324051809e00fc0078454809f012c25080bd00a204fc02783e307ca0f9c02b807109fe140c188869a80e301c4025800b017a013c1f380c11dee0f941f1810f035208540fd80ad074e0e940fc80cd0f421d543ca879d0f52155c21e835d148102b602783e7017a012c00580c1035208540fd8ef707ca00fc064809280e3013c1f18051001602f409d801d007e003c1d183b1156a3914232404f80a20fd405e8051027e01c4005804b09420e3409d803f035201348da804f06e602b410a809303f60326300810c815b012c00e803f001e06a400584a109fe140c86d831105723d740b18d8503090136005804b09420e341f780d7009a025427f850306220b1a04ac4c1009606a4062843d015a20e44098785095a025452340ad818a13040258353017603243c0875306ba02b452040c98352012c1a980c90ec2074c0568a370396288a064c35d095a2904056876c818b06a410a84c100960d4c3dd87c30f6e1ddc25680bb9eb202ec66d83bb199502ee1e083bf197d01c6005804b09420e3400e81a907d23c041f6833f177a030428b851b042a086c0fd8d85026d014605e80c500a201c2052c04b0016030419f83530352073405280bb08790146005804b09420f941c680c907da03041f484b5007e06a402885150a2e14642b9831d0b1641d2070c04b06a6047a028c00b009612841c680c1067e0d4c20b803f03520854049859d03f6288c028800b009612841c6835303520854049833f109a032c3dd8607146609a453740cb80960d4c0d4849b148222fc0a1843c819300fc750801d001e002c0b48165016e2482038c0bd003a003c00580e107c601c41a083a30762032c2b78ab480e304440d48071042a02f402580e107ce07ec77b83e3003a003c00580c902d2032c1d383a503f203343ca879d0dde1ea410f8a41038210f2064c1a9042a012c01f80c90b8a1a7447584c1014e23340518a6c81c304440d48071042a02f4025801d001e002c250838d019605a40b280b70192052c34e81790202038487e834303f613940a78150819704440d48071042a031425a8417017a012c01f84651b160fe404990eb0b3a23ac06581fb1446014651b88cd14ea014454740cb80960fac06580f7054a10842604071817a012c00e803f001e002c2508c911d6a1c3c07a83e701aa0c7403881631bd2162c07f4111809600fc2508fd4818b02f4025803f001e128409680c507d2044476a84fe82230fa41f183eb001646d414b81a902221a7419082768223012c0d4821503f6288c01f811102da3b544754111809607ec00e814d001e002c25f87830dda1e343c287530f120884278848b078618445fa40c5801e02f4096829700960d5c01f81a9001604840888e7f02463b5419080c511d61a740898a2914ea05b44364121852e012c1ab81a9001612840d583ed07ca1a74060838d067e34ac0fd8121144605543bb86f10c0a1edc02288c482ab012c1ab81a9087a126c520886d02da22fc0a1c3b906be204a099c04b03f6002c0608357039a21b45204121835234ac1f2833f07da012c00584a10bee1454283830d06523e1c0fc811f819a096a089c04b03f610842608263024a1dda05ec01d007e064409080bd03563dcc091803f009606a410a815e817b00740c981910352084405e869d009604841ab811f007e3dcc099814302aa28e451b8a3b1462163c475884107d2044a0aac01d0322047c09081a90326084401f8f730266055483241438286055462e816121a2088c134893903921df20b0c7c912021eca0aac04b06ae002c25088eb109a18241f483e50f921eec3df8605071a0efc2a88cc28287012c1ab800b0942050c475884d07ca0e342fc82691499050e4668a8f145229740e482690ef902f60258121003a064c08f8191007e06a409f80bd02860844099832902aa151c17d815f91d641920aac04b06ae06a40058c5d11d614241f48f0107da0f940e18bbd1f0e1af428d81550c1205143028bee82ab07e4005804b09420e341ab8a77029e18120a2c1f90c120ff44c687948287012c0d484a1035613fc10a88eb027a0a942a38c5c827b037c0ed8f9281ff03fc46e4139807e2a4209bc0cd029e1e52099c04b003a00fc0d484a1032615ca091c04b007e128428184ff1ee639fa086c8eb152103e600e800f0292051405b84b681eb0324025830311521c3a064c03f019102ee3c38781066a1e0a05cc04b109a292a04fc251156d025e47581fb149501467578a6c809702ec1ee8097003a012c028809f0a6635ec07b803f035212841ef83db07c202e42728055010e162c29883250812077c12b88a281770f7404b8051013e03dc26d83e100aa05d204fc09f084e07e405cc04b00160f6c8c9409f884e012c00e83df07b60f846c280870252273a025c3dd012e014407b801d007e06a4250912f07be0f6c1f08055017202ec0258179078e0f3c1e6855d0b3a08542608d7523120c8427282b90c1a04a42b180f1013e010a078c8b312aa0e644b340b987ba025c02883e100aa0f6c1ef80f7003a06a4250832502fa0b8c17381df09ca04a426080f0809702e405d8225003a02ec0bc83dd012e02e402883e100aa0f6c1ef80f70096003c0d4810b0a661924213812901e2)) (q (ReplayFast.packedGroup 6 0xfa41f683e50a36147c038833f071a1eec0618043127221a404281511b0a1e540e181450199021600585a8809b010402581a9001612840f1804d07d20fb41f28353067e0e3403887bb0de21ddc3db80c3008a234405d407187da012c00e81a9001608541578195018101360d481e30082013c025801d007e003c005804d00e2049425f86ed0f0a1e3410a80f51f06028406081950efe1e4c454916905e60c9c7b1877502921df414782c30e221e0c14283e306ca095c0a9894a80e306a40f18041009600fc007800b010612fc7c1813480a7013c025800b055a23aa026c1a903c60104025801d007e003c00584a107d60f9c1c6833f018a037406a804704ea013447581350d7203d40b1860d02520b742b1404d894206a40f1804107d6002c02583e7071a031406a804704ea0cfc08b4041809606a400584a103fe0104444805301ba030c06a80a911d60fac1f380d7008e0cfc13a804d00e2078c08940718082002c0ff804b0186222406e805300e10136020800b03fe012c06180d707d6014c44480dd11d6070c081404183fe012c02085f7010a028c0528939014e013411180ab013a072487140ab8146013c02580ab015a07ec05e819e815b0fb411f84bd01ee35d2055c4c107da095a04ec04f0096002c25083eb07c607ec1c6819f017a0272026c0a50099029e0258e4c814b010402581ff0bee00fc04a8609010a012c0ff80410bee002c25083e907ca0e3419f80ca8147013c0a48b4305421532042c04b03fe01042fb801d001612841be80a307da0f94780851b00aa0e3435e81c3043604bc6c280850c12053a051c04b008207fc2fb803f0146167403840a380820df426081c3009607fc2fb803f00aa04bc04280958b3a23aa042c04b03fe01042fb804f009a07ec0c38b2d21c60134018804b03fe01042fb85b508f1013602581ff008217dc09c8478808307fc02584a100820144281804c80a306a41f483ed1e0201541508bbc809b11e402081ff009e012c01f81a9009a0f8c1f3805500ae0a840f083211ec6067c2d081fb11d6285451b826701710136020803f09420214028804d07d6036c78984e7047a0a6c19180f704ea0402042c00b009612841c68479008207fc02781a91ee223ac04283ef06b20de41b9843d0272088c0138c33020e30fa042c1ff0096013c7b888eb033e0c74250803f01b6011c13a858b0252315a026c04100a20fac19f804c80a3012c23c81ff007e06a40fd81390a56243451d404183fe013c02581a9001612840f18051010a029404a83eb07c60e3402081fb039a288c24d8a150f061e343c28019070613c451b8e9308f1010604a83e307d607fc02880a5010a06a40f1804f00960074250819f1ee20c7c4758149024a03243768d8509ca1dd402080cc812b07fc02880a5010a06a40f1804f009602541f3825702922d0c18f819f02090256025835303fe014405280850352078c027800b09420e3419f8095087a3dc405180a6814b02140d481e3009e0074007800b07d20fb41f2825702920c7c05b819f02d204cc6dd80a4810b06a40f1804f0096128428185150a32141c1f483ed07ca3dc412b833f03f6052407c80e1064607d2028c1ff0096128405f89390a060fa41f2804b06a60cfc12c404f809600740d4804f010a0fa41f683e506a60cfc02a8eb500a2145c0f1825701b202b407f810d0f021bb43c280ab118a0d74461410d81fe02141f6804f07d20154025801d1d6a002c25083e5071a06a4028851703c6095c06c80ad1262145419f83530aaa234440986f9101e02ac46540ff810a0fb402783e903520154028851703c60a3206cc0510096007404283ed1d6a013c27d81ba815b02141f6804f07d206a402a80510a2e078c12b85150016012c25083e5071a0cfc1a987150eee1ee43db8e1f0d2e23440bf40518016012c250808507ca0e3400e83ed1d6a013c1f48055067e0d4c0d48215015a014412b80bf0f761ddc354851b0a3e16a40a840bf8c1222fa028c0ad0096007404283ed1d6a002c25083e5071a0fa41a981a9042a024c028804f00aa09046ba8295053602dc42680d9048a21ec3ff40ad810a0fb41f4804f00aa00fc056821904820dac6ba829b0a360c8c08040ad8096007404283ed1d6a06a410a800b09420f941c6804f07d201541a98257119a257c4b480ff07761bf204ec0ff0dd9021602581a90222014405683eb07ce0d4c19f8071017e23ac04e804701b6078c04291cb02810276025811100a202fc47580ad00e2002c25083e7007e06a413a810d013a036c30681e3024a3b2462b40bf815a0444027804b001e06a410a86b9017e049a086c0ad094209d4027811100a201c4005804b07ce0e341f5833f021a3c4c08bc12502271e0c205914b13a1043605684a104ea04440288071007e06a411f81e1064603dc14d81018b1614ea038c04b07d606a426084bd047e03dc0ef80d700e1011e1f384a1008d03fe02580410f761ddc31c895f077625a2020c04b01561c8c3c28041127103260d482150096003c00580c900aa078c09282570dda1e1425f80ab119903260d48215009600fc007800b0192078c09286ed0f0a12fc0558a9108f10326005804b09420f8c1c68359035200f478990ed017a1a2c11c821b03c2134419180b7052a07d42be82a700f208bc08b850c815b044402880ac817b) (ReplayFast.packedGroup 6 0x47e71d8cc6822f0ee46ee83f71a59044e208829e807f04bc01f4111881a389a07cd0f101f2357a086cd5301f2366a085c3b901b904261af80de820b39141ac810682070e4c6894101882607941a180ff86b20e4c68c40f9882e112c68f40f783ca104c86f40f5872e0e22078c1d906ea22640fe40e19ece194c33683b91cf6001474840df9bde0d2c202865d080219b471040dd9bba38fc69640d9880a110a067c06700521362066c01903aa00a468640cb9e6a4032005c00b1b8903260058e32818b002c88340c38016370a060c00b222102fe0058688817b002c86440bb801642e205cc00b1e9102de0058d04816b002c76c40ad80163542055c00b1b6d02a60058d88814f002c6e940a580163682051c00b1b710276005868c8137002c6e440138016004a04cc00b0949025e0e580578b723434313824680a7015c029409580163d42049d0ad207e12e2047c397224102361b1802d1c71021e1ac81ce810b00cc0ac408388363d4a007c00b065604ec76c80e308260d0c6e0810b05be003a040c08d10d501c61e082050301015e4358e19047e0a540f04053816a46ba028c35f1bd9013e2028d90809b103419e404b806641da023c00b095d01162068d1306820e4c1ac8874804b0094251404380163592020c3591c8900fe128861a803b3db402a400f811e060a005c00b007e010c02283e307ce015c1f2800f0082013c02584a1003a0c84119819f0f86140c378805303f63d8200ec045003a0ecc023804307c60f9c02a805705420f94020804b035212840f0832903ea129c8c782eb1d9a138c10a85330f86014c3d882cb01250076023803f008601141f183e700aa013c02b82a1028e003c00e89cf1f6e21da01fc043008a0f8c1f3805707ca010401f84d10016011c2c5804d046608e486a404d89a200fc00580470b16010c02283e307ce015402b82a107ca010402581a909420ca40fb808721a9011e021804507c60f9c02a8057054206a418e832521b6078425380828017010c02283e307ce015c02583e5007e002c25080c301823f0c2c94045807e1284022804b1faa01140078043009600fc0d4800b0942011c10a80d701820c3c4549169064a026c272858b0211011e0268045001e010c01e8041009e012c00e800b0f86011c37880c3097603442f286b100a201c404c817900a60324286814709a20c9c042405380821f0c25d86f100961eec007801d029a00fc47580530b8a1d5c0fd87b509262fc2038c04700a2003c02086f1008600f402287c3097603442f286b1009600fc25081f909a213847a782e511d607d419085a080a3010c022804b07de0de400580410f7212841c6800f0136139418c4047809601043dd80450f86013400584a1071a003c02183eb01b6035c023827506a627444e7850b01750136022800b009612841c6800f008601040d4837d0d7a0fbc06d80d7008e09d44e7821522be1ee2022c00b009612841c6800f008601041f483ed1e02014428b851b00e20cfc10d87b901360c62007c04100f20134022800f07da145c28d807103f209fa022c043009a0df409e80a7094e00f4027804b00160f941f380450142030c06088a909d610cc04a8eb90df21bf40408700812b010c1be84a7007a012c40d8839109602061e285a306cd01161f28043009a04f402581a909420114021804d06fa0f9c02a83e5027a129c03c8041009e012c01f84a10f861bc4281808305d60c740fa879501021ce488487b105960254049c0410de2069c25d8043007a012c75c8d4d03f60a0416687b28107012c1f284a10a060f9c02086f10f86010c01e804f007e067c2d081fb11d63ae2026c043009e012c01f81a900161284028800f07c60f9c02a80570542078419082330186140c0cf85a1012d003e02680790086010402581a90942003c3dc8de90106037c06b8044810f3b3c10a408380f207e4025801d007e002c043860d105e020c060815b02ba4522041cf2100821ee4027804b1f0a09bc066404d80f2010c020804f009600fc0d4800b09420e4c1c6804d008e07e41f784e11bd20dcc17280c30a06024c0fa83211ec6067c2d087b303f623ac5968267146d01361c9800f0016012c250838d0086139402683ef06f2452a026c4a107261394007800b00960e341f5833f2295011610a8ecf0421003e03c8043009e007401f800f001613440fc81290b16183416d831d010e058c06b819e8087012c00584a1013a0fa41f2838d067e0134022914d013a0f9402181a90a2e078c0418782808b02741f6800b07ca010c28c8515010a026c0d4851703c60fa425080a30df61e0c4088045019d028e026809d07da002c1f280430a321454042809b07d20cfc02584a1071a457a026c09d07da002c1f280430a321454042809b009612841c681a90a2e078c1f4833f06a6013204ec1110085013604187810f061dd4078914b131a0d7c4f140438096007401f81a9001612840268043013a13045f283eb07c60e34051821501ea3e0c0608195115245a41928d8509ca162c0948563229627dc23181348147012c0268043013a13041f580a3008200fc3bb8639012a24e204ec043009a028c2538291013a0fac056409d80821f0c027804b003a053401f800b017a1bc4061819f0b421d5c0fd88eb0d4e1f22021c04d0146029c020804b003a06a400584a10a12)))) (q (q (q (ReplayFast.packedGroup 6 0x14e0968c7a802701940198c731cb6004c5ab81890b66350c79984170b4e046a009c06500662cdc2d786211a1e07244a1400d80ca00cc040814d017204dc0e080130272009c06d800d0776014c2938077081e35241ff844b082e346c1bc8e4a80ef0eec0e88b4680a70cc40d9807700a605f40c3835906f210f46ac400d8172020409b81c1002604e406d802702ca149c89d8033168e06240ed81a30176003465c41a384ce07546534165866205340d981a702fa0de460d40db804e05340b283bb01b6149c0d181d18312099c0e885f4834744ec5a34165a276009c0a6852701b6077405d81fd001a0edc65c84df168d04e60e08065006602040d480b9010204dc0e080130346053429381df02ca02ec006813882cb019401985af0c42078209cc065006616bc310816504ce3f4409c416582ca2ca20f0cc2f1fa22c8a0efc1a71869068e03280330352053406d81a283bb44ec6544013826e004c29380650066075a0c2cabb01922b12009c1850046009c09b8081029a02e4293801315c1076e1df84de830b070409b80650066020405c81850352149c0ed8065006616bc31081dd1fa211cc55041dd999a2d740b984171e65076e03285270066076c2398e5b15d5076e72d8ccc83af314c2398ac6830b00cc03281a9030a068e03280330b5e188419881a302e6406c20b8f7d015a30ca0d1d0530662068c59684cb012a030c2938b51168e369c5b141a3806601942d7862121422cba0c2c06520a6053472d8013034616240c241d59fa2189c2f981d10239074e0b981d1882e366a0e6c065006616bc31081cd02863f4466e41cd96aa2d5c1348fc8832316bc310819103961a842398af2833f41547f78143033d014e19881b3016a01dc0298efd07ba0fa47438504838304dc0d6c0b9208d067e0568ce0826f04dc04080b9035a067c013913b1811067e05c8081026e06b40dc819f182206ec604840f1a9213a41ff41bb83960eec1ae81ef0d8a358a0cfc06500660cc40a6913b01b62c7c0cf8fef012a30520dcc0b9181906b60d68065006606a460641b5884a09c42fa4077866206cc89a80b5235e3bc420b805304ba18a2009c6bd0662004c1d8807683570eec032803301b906a61dd80dc826f04dc0138081035206b40d58c08835b008c55c41ab881e389a0d4c1370046009c0408c6322762b3209bc1370102302c89580b90102303403280330b5e18846088ea321a210a40cf41a7885604ec886842b226904de0408137034b103472e4137810202e409b419b89b231e209bc03300ca16ec0cd8c0b1cb616247be8417034a135409b41a598b215b459541a389aa306a0cfcc0909b2304a06dc331016a01dc1be80db10d5066e6398e5b1efa105c59b856d190902060408faf01023eb20c9c3bb020106360c48ff282af444c1bd818c8103064c0ab8019126602e40ab81930336009c60f8c39033e0eec00f800304622734040816981923122040c32b040a137c593801302d20204622419f82ae064c0138c1f185a1a4c118419b82ae064c007819b017231fc1dd8003000206760808230801f064c0ab8019029a066c4a28231001e31d41b7838a8337009c633419984d2008c5778a9d032f3f446a28314832b0f0426f40818d7a0dec04041938326055c06481948327055c0c986e5031714b40c54195804e3eea0c5c4530032007c0018001222a08141df82f10cd606240c58d3b0c4202c474e8d35038e0714068852504e617720c0c20501963bac27a80b1072a0e5c22786ce82fb014c05a415782ae3f720b4c1cb00763a8c0e881810c4e24cc20b85db219e44d20abcfad017204f48d99090827b055c09e8fae82af02e409e907b02ae00cc60780971889055e83d8c2d18720cb40b480330b5e34ec10283bf024640dc05889330386053e0639126827b3eb40c7817d2046019401985bb0ce216cc30185b90d3e189c30e80b9032a055c88a814f032e34841de8d2f07260e6c6e391c7035a07a40f584d7027a3a8c04b84b1096606e4100888d088a0a1c32541978192315a0a7c0b9032a019401985bb0ce2065c691814f1811065e0328033189e025c609419580ca00cc61d8097181905f60199023032605f488e8e4282fb019401985bb0ce24454196817d00ca00cc2dd8671222a06520becd2302f906560568c56832702e484841918a4e33720c7c17b204506360f28ae6830b149c6684183a06a32048508cdc82ff149c670417d865a051a045c08b000d05ee196804282f329542938a8082ef048c6414175880a0a7c623417384ce42520b8c027003e275a079c271084a03ca0b7c027183d05b65608473188905ae5058473150504fe056813e82d302b4624416794be3fbc64f4165a01e2cb20b1c0271f4105860138c0882bf057c0e584731bc6304a0afc01f1822313c128900082bb149c4e9415b899e3b7a0aac4371585016e1ac805a82a700ec00f85af0b9207241af857921860bda0a8c0ad195d053e04b8c20829714944ef4147815a30920a2c027007607247d4835f0b9504960928938828710942b6408b811634220a0c0ad19d104fe6078c4b2142312209ec52d182104e60928c50811709340454137984e15b45904135925a30940918a3e826740f452e412d94a6250403281228253149c4b04127804e3fc2092c0650095048e0e4816b21610486013801f138d) (ReplayFast.packedGroup 6 0x634313865f0bb617cc6b180af1e5e0d64063812f00aa25c2098c3bb153e063467241239f3200ec0348123012e14b4541412380d200ec2dc86271f3246cc091400f8172003402980b300d204f400080270032003c0988a7114ae05ac5338693118d04c67d6800f827a006401180270172003402980b3029a003c296909d021e076c077905d213e25bc3498cae82473f842398fd115e9038e0608ccc81a301a401985bb0ce2445481a83bf040a176459d40b3824602cc469802301a204c466a8aed01c62d4c66c8267032d04c6011852d01a1049601d8065039a038c0c841238166008c0918027004600642968aed197a32ac349896282472954068cc81202e40440e58189190a38bc68740b3981a01dc2968a7880ef01dc84f8c3e80ef00cc03285b90c4e060a029c00d0172014c1f880eb01ce16ac03b80b301a2009c0118019024604b40928a00825b039c56f81a511cd04960ed909c82470d140348ff11df6280c54b8ad511b20dec19f8205072612742eb8e7a81a302cc03b800d00a616ac07580b901a2048c09983f101d6039c2d58123007601a400385e90b7218c479a8661077233f479f8d2d082e10e4225844f089a0fec202812504ce1a8c508825101fa092a092c8851106149c7a24123807601a42d785ef094e157c08380b106b2421413381891d2604640e181c9025e016449c40d180d20d142d580eb07e23bec0688a171bbe059a068c4a701a22cfc0a1816681a301a479a86710cc23fbc0a88d87202902ce03b800d00a616ac07380eb07e202cc013802301a2048c09281db02720db4502412595be0db4574412395320db454d40d19fe20db456640b3816641140758a53142e0db42c480371f0229446d38a5a816701a42d580e701d6129c2af80330b5e17bc09280b1165a06240b98267082e04642938aff026224e47be8c32816301a401985b11aaa16ec33881590d4a189c10283bf024640dc85080b3016213d427b81c505a21b842e086ad01a235848ea412580d200cc2dd85ab01d6049463d836d0b1231b46d38c9a824b01a401985b11aaa08141df8123206e127405881c3026a053c59a4077801a014c2d580e701d60fc405c8077024a008c5048a9d15e2065480b412581720034029807702f216ac07583f10022067c8098fef190501de075849901ce290c03b802700462b941b68ada80ef16ac07583f100ca16e42d886271aaa049403b8c3f0246406c5a4812d1ef23df2092c06518e6049480981a31905014e00680b900a644940088157004606041dd818b033642740ed818d0281066e0c583bb004640140c481b5191d062e01184530afe42620c0c1570032008c013909115da32ac88f896282af047c8d98fdc82a3041c78a8439077600ec03285b11aaa16ec33885b90d4a060208fd0912115014e0068053023e3ed41b68f9c80a7003408f815100a60db429c4053807a417c00880ad00a5054600680b90336047c00881a90046055c1b6818b0a5a2b740ed81508317319c0c580c118d9055e0d480230382116c296815712b107064a08c63223e2b320d4c03300d216ec33881a906da2d6449f8c6703fa0edc69041a98066417c0d441ab877e171a0d4c94118c631d488e86bc823f3f1c008811f034f010c2ba419b8336069c1b6905a834f2d1465541a383fa0624102901e833700447e38cbd0012010c66b417f86be00642dd8d670cae105c738805081bf0ee406f417793fe280c7e88a0c82cb282450c8a7b200629520a2c1c9005a015a09cca072276298a048c5271439003600680908103297c52c8a17039600dc2db8d0e8027354c2748d9a801b004c0068081027244ec00c8027125904e600680130046006446b413591e2396c4a0412d92ae396c47a401380260034040812d026a019401985af0c4217242dd8661017244ec09c81c9028a1a840d48cac827300cc03280b9035200cc03285af0c420cc40568969214225aa09ac12d00ca00cc009800d010202e489d8139024605942c48331015a04d20b2c065017204e40918331017202b461f4139a27600cc03281390b1204da09cc9571cb6074c47a412d8026003404080b9025a019401985af0c4217242dd8661227604e40a281a918c904e603280330352250a096c0b9010200340098065006616bc310913b025a04e40e481650b12396c0bb84d918de343c5994177967a343c64e41658662014c6318095033504d609a84d918ad04e689d812d00ca00cc49f858909b2252209bc92d09b224da096c065006616bc3108943039231cc72d8b371a1e321208dc1c900ad036e60b8d0f163d004e00680650066020405c801301b606a408d40db802602040d580da80e33a740388627082e19bc201844b1dd5036e0068081066202b403280da824b05dc4a140db817205dc05c89428027003404083310172004c08d80db015a013472d858900ca00cc293812509b22d1c0ed8cb8824b019409681db19e5036e19880ad00ca149c06d411b80ca0cc4056807712d6048c0bf4077806616bc31090a102fd004e00680810172004c08d8077009a02040068331024a02b4032813500ca00cc26c858919390496040800d066202b42c4803300ca049409684d91641049603280330b5e18841388d0f03920492096c8f902462d8203bc0770101046e0408e5b00ef16ac03b40db92c2048c6694077801a)) (q (ReplayFast.packedGroup 6 0x3f1c0068119225600340368fc702320cc405b812082330064011801f02de24cc1958e5d016e104c4cc40b1817240ea036c1232066046c03680b9001a02c4034803b0b56042c08c40b1807644ec6068abf04a206944988ecb00c202c208dc1250076048c7e380b9206604a461c8069181e046c49941298d7a002c1c9805d1872032c0b44125817240cc7e38123187204940348c0f028a24ca092d1131859048e0918fdf00da40cc01d80b9183a01a40858331028d048e7ef806d206603d401d806902160256198800d016e031419880950233305408ac52718b903d605c80f281af035c1be886a81e7411c60640e3853a423205ac06b0169021e0e1808681a3131c14f8585080a446c270406d801a01b4061c37110e501b6059903300da302c0348145025102ce00680c3016640e2062c0bb09b2273a061c00d0166302a05dc5bb0ce20e648738e751c2d01b605c800d1f8e02ec4988c39185605ec01681c91cb630f45928c4104e241340f6806c817702e40068c2b01670f3c0fe40b18136272a053c0bd13ad0246604809b13890216565809b132501de55d809b132101b605e89ca80a703d42038154801b01b4006903300a603b47d78fad00db01dc05c800d2066014c7e380ed1872019c0368efe80ef02e4006903300a60394076808500462a9400c8023004e0394074852d15962b3c46c8a9706da1af403b9020810b02e4006903300a63f1c77f80ed010a019c8174085806603b400885b90c4e04fa036c03301ca03b40b64053810a0034819805300da02c40538023003e149c4ce8fbf13e10216036800d206602c400f80270103271c0558c1e80db02140368053001a40cc296808114890216006903300a6024429685270166021478a40b381723102048c06d00a60034819852d0a4e02440268c4a812330b4040c40d1d0901b6036904500a501c65208a451cb62852036c07100a60034819808100ce00cc2dd86610a4e14b40368c350db6021620b8e6f189501b603680ba810301c405c800d206602c40558c3880e3014c05c808100a601c4019809100ce16ec33080850c3a0944293800d2066028c05880b318361b6c20b8e6f196102ce1288033065a342402181ed184502c6296805281470e640d88e1703da10142038e8502e902460d6805280e3014c05c80710103271c4e58067006614b44e684d90b12273a038c08100e1022e14f89368103014c23a80b9001a40cc029808100be00cc2dd86570abe0e647598e17080a3a140458891087e00cc2dd867107763c541c2848307e611bc22c88930be1022e00690330732385c2028e8500a6022c0f6852d185a05ec62340819e8e4142038c07100a6149c4ce40718102017c602861d022a2aec0a980711579020602980b92076421c029808100be00cc29381d68103014c006903300be00cc0408abd1e2a105c7379008810316ec33881fd076e3584038c32d00862b0a029c00d2066014c0118071140640947a38a5680e302e4006903300a60584195801900462ae46068071010230440e5806d014602ec58f8c0b077603cc60b4081a27601b4195892b181e028c05d86bd163e302c03bc393083a382a038c01f1389014e51e8053017200348198c0d1f8a304c6078e8500ce00cc20684d9181101661df844b1a59014e029800d2066016452c8fad14ae3a142028e6f082e118479384290b06294c6c78a5080b306e4029800d20663f146088077181e10a42c18c090376302a029c05900a606e4006903300e2020481285ab14ad02067e280810996303c73780c3082e30241cb8e0a81030eec033803b01ba322a038c0590182302a02cc053037200348198059147a3f1460a8c13181e39bc03884170392382c4958393072e1af46044059947a06e40298fc521a2019c6058c0f1826305c0268e5b18122c7c26a85bd1c51014e0dc800d2066014c2d58059181e3eb428984c7053e1614064840509c20e4c60b8c09216a147202cc00d206606e402985ab098e063c0628c7480a7014c812805514ad014e029805900ef01546074059982e106c5c6844b1e4d01562308f2680a7131c0628c0a801f40b463f400d81720034029800f07e203ac07380770102016400180270046024402a8177140a189c689840d0cbe19bc1c98e0f04f9015600c8023000600ec1dd80b1213a099c0c4818d1fa2189c32f85db0be6358c0578f2f06b2031c097805511d102c61dd8a9f031a2be2048c02302ca06645794059807602440348059012e291a02cc03b00d216e431380d1020e0d6401d80690b5e17bc840814304ce0624749811903860724097805912f10246092816481030204011901714062b4c80283bb039603cc56b4081981a01a4040803b00d216e431381231676050c64b4077801a003c0738053017202cc03b80270046006404880b1116e28140888a068163039c1f8909d03b60612048cae511be044456d407781ce03ac03b816500d22a2c0e58e93012101de07380eb0066019403b85b90c4e02c4068c4731fa22a52058c5270abe02c40718cee8167003400780e707e2014c05c80b3004e008c7f8839d159902ce07380eb016605940348080816703ac008803300ca16e43138c0d01a202cc091c1cb01b502ce0568c94801f014c00680b90166003c7cc8a87024600640118f99007601a41dd852d0262427413381891fa2) (ReplayFast.packedGroup 6 0x149c6034011929e148c4a6400d801a230401888f0801b00a40158a168017005c4824005801600b40088005001a0cc4011801f004e01dc89d80a0805b00347e380050022039c07580190046007c01388d71b5626441bc8ebe8023001400f80271f8e003404281cb0032008c0138ac11266307c57a869303ca30b41ac8eb718950016002800b80da004483f4005801a02e401b8005007e0cc459280a5001a002c01f8331017200dc051800500ae2c9401d806d002240cc01680b50366272c4988061027605f402480071e3a0d6460e864f1be900b601e80b9001a002c01f8331006e001459280b5139603dc016405780ae02e401f8087001610ac00683cf06a20dcc8de8331016a001401689ca80af001405c8c2a8017001400580b100d900fe7e380b9000a40bc036400580da003403e8331000a00ec043803f00fd001603e8087012210ac6cd800d00fa021c048861508c210ac05180b9066235fc03d84050896015c002800b00da149c03c8d1715c1024681c806c80af021c03e81cb00da024430a8461206601a402b4091810e01f4198800b00da003455e80b5186a09a486081131319021e01b905900d901e605e899c807f01a404b400b814600dc0e5806d001a02e41288fe30a4e18742f6808700f2029c005803b1ef239bc04890328017072c7f186191a02149c30f847304ba017401f84171ef23dfc0058cac807f0ffc0958405007d029e036852701722d5a03cc079010f01b429380a3006e072c006807d014e00ec043903308c22cbc30a8c34810f3f8c30e85ed0ba609440438091986a10ac1ff84051a6202f44e940878662021c05e89a71a0e34c421b8b62810f024404340a780fa0cc40368527006e003423980692066029459740a380da00dc852807c8123341c6988437169d01f67f2806c80f301b47e380b9205d00de0e5806d001a02e4749900300f200dc03e80a32066018404889ca814711846a98abe81230cc405b407d823200de0368fd10c4e17cc01b82672182079c0e58e9300ba400c7e3800d00d2018c819807d1cde105c08e81871d8a149c6bb8f47132101f656089cd01aa21da03cc06d021e3f1c00880b900f240bc07385d480f301b480181cb1d263f1c0348ffe80db3f1c0368079004641a4607407980223044036807d1f8e02e47cc80ed206641a482781cb006e157c2dc8e511a1a189c446888b0592094c0db8e611a1e0874136852e80db00340368027003e0242036c06d00f20244006406d80da01f40088c1103960d7475b8c16814302dc4e34085939a026c60f406d9f3200340508027003e008c036913b01090286006811b00f33e6403c807d006e003405c8c0d014202ec604407d9f8e03cc58f807d1f3201e4051800d066202dc4e240a38662003403f80a3014e03dc0518c08814f018401d80111572384430e815f0b063022051c061007606e41cc900a80ff0294819407d9f32302c72d8b1e80f710ac8de407980223042024c00b00ba11cc07b8abe805b072c05c8c1d126200b41b180a300f23ecc693807d009101e603c807f00f617342a740a3983a02342bc8393073e44648a540a1839600dc087809b138a018c2dc862701b5021e05b89a280db029c631405381ce028a008c12f00a6004400c8023004e03bc01d80f500da021c0b485ab0259021e01183b9010e039c821408780060672029c0110046009c036812f1b550046077801101ea01b40068053025e028481980ed01d2028401d8fff164e099c30f81c3039224cc35e837b0726073c4e680630196021a050c03b00d23cd433086710242021e0b485ab0229014e006806d01ea0044077812f010e40cc07680e500a603a401d8fff164e2734128811f04ce034c0d781c31f9e3e947b780e2810f021c2d58fdc810f18b401d80690b7218c479a86610142021c13381311bca3a4c07381c7038a03f44478abb184a09441dc8cfd0406092c696848308320aa472440fd80d23a4c0e281c7007616e43188de504ce18b4099825104960bbc15480fd112a18bc10340fd807601a400385e90772032c6968e83066a03f2099c0e7158a032c83583971585021e034803b1eaa2bd482b8fdd1ae609441dc80cb01d623bc1cc8087134104be296801081df004403680ef025e0db481c412fa07204940048474824b162482540ef9fca0046097806d01ea3f1c07981331a3a00440568037021e03bc2068377068103be034814d191a0494077413380da03d40978fc701e6049c7cc80ed206600dc7c08661002202b460a84a9182d04c601b85af1a0231242548c4a825f04bc1b68c0a825f30247e3806d01ea03cc0938011025e40cc07681a718e904be01b8f81181e302c6d381298b12304a090c3b91cf636041a540f387ae3f72059cc410a4e06e204acffb15a101b60368fdf1e8e01b47ef84611abe00340368fdf06623a1405b80b3017203cc094809500c6057204acfdf0662003405b81210076042c04a81468177018c05d41299572302401180b7080a271405280630732409c58f40b3816600340948fe701862af41288423186904a60618c0a824b0ee408041238a5a258a08fd08f158209442118c4a8147149c570405380a6303c60f803b00c62b041288d0b0145014e2968fb900c60e64029411b981602f44e240879a1a021c74141198172047a029c03b1e6a014c70b406d80da))) (q (q (ReplayFast.packedGroup 6 0x2c4076903300d203ac07383f100763ef400585af1a0201cc03c894d129612a4478407980f2327c59f809118d901e61dc804919fa0234212901480e703ac7de85ab00c701dc60a403b9fbe00dc00685ab20c602c40769033007601a4293807918ba012449d403b9fbe03b481980690b56039c293803b00460064474403b98ba24ec0178076801b3f7c004800d181600dc7ef85ab001a3f7c198803b016e2714058912b18120e640318b9f003e00dc0548c1520660ee473d80e1060a19a43388c1106b2173c045858903b22c7c6098e191a0e2ae201dc00d1fbe00dc0588b9f125600bc01d8c15017603248198c0900d205fa01dc00d173e24ac00c8fdf006e02c401d8c09010a013c039403b801a02c47ef809b138a018c040400d9fbe002481c8fdf01620cc4293800d041a37ac0e1803b016e3bb478289d318a644ac0308c2718b20e641ae81ed1b2900ee7ef8037001a149c05880bb2066021c034803b127600bc0bf80c9184d00ee2938915005e032403085bb00750036293803701623f7c1989063017a02dc054800d206631744e983b92256007c06e8c2700720bd41cc8b2f080a038473d829f18a619a462c80d70b9e341c82140bda0c6149c7ef80bb206601a462e80811275021e7ef83312256021a05dc0a91fbd02061dc8019010102e605d8523192e31bc05c89de817732644f08c7101730e6407040b5816a148c4a68019005e021407c8c6e816b253c00c802f01f2253c0428c7081670cc404c40b1806e02c40598c0c809f0d7c017804e816700dc82380b1a3723f7a051c0270145029e00f8019115d0296011801911c1028e00c8950814303245e9409f927e006c0178116812f007c011899e81230d7c7af408d929a3ea4637407d86fa01f2045c0391f01022633086710cae0d22043c0b700ad0216017835f01bd020601780dc80ff0d7c32d404f9cde3a1420b804e80fb42f414c81d9098501b601a806c80f700d47e940778b761984338812080e701a481940718752344a036c3c11f9501ae22f80ed1abd01361d58d12807b14a456c402b9f8a00aa010c0211de900ae0048fdb1896002672d8008801b018c4e940098012030c0064009809a0024015802d982e41b40028b9e801300ac0048bce805700b40159047001200f483e832d0086149c5ec8b87184e314c49d8c5900d20e5c036405d841609e201ec00d06e621ca004c009007a00b45bb403d8012149c5c3802d81520032004c03d001200b201ec14d005700341e980728013013401b802b1ed6131c01e8c270012316201ec0770012149c609402b801a053406183cf10e60fac1b9833b00d600ac6138c411276314c1bf89d280570034863887306e605341e783eb067601ac02e8071007a0d6403c807b080a1004225807d0056240c0458d25126101f629380c5181901c60a6800d01ce02f4439837300e20afa03dc3390cae16ec01591b680f311d460440778a4e3022038c48902910036006906f001a41f202dcc87006714ac2938ce2801b02e400680b28017002c46c80191551002e011800a801b013400640318062009c55740319fae2efa006c00d006200ca02cca25004e2942018c0310019012e7d88027145500c60188474807b058c72a401b807a009c00d8904807f24b400c8ba0807b2ecc00c893e802b005400c801f1141005645d801512f900ce0b08b9e8063009c782400d801a00dc0028031144a003401b8005145600c6006803d006e00140338033006200fc5878bcd00b2185201fc005173e019c134804b175900c6006803d006e00140338031001a00dc01e827100ce00140258527177100c65dd8031179900f6060803680772efc26a8bca806308146f24017872e005a014c39718dd00360068037005228f48228029809a431c72d802918262c7c0338031007a3022014c04d1cb616ac2938b2f0a4e019c0188029007a309a014c067006216ec338850f0c3a16bc863852719e632dc5e58e2d1e32112c4fc8d5315fa3f8c0e181bf037a3e6c12e81ff057a40ca00bcee9066d00360148b95001a005c01f803b009a2f6a01dc0670a4e2fa408889292276027c0664017802e00a68208a2e802f2e545e78029002e016c215803b00622c4a01dc067007a00ec089904880b7366c01d80311cb62c4a01dc06702b200f42dd85b30c3a195c2f5852718062adc14f82511fc6101406880cd038637b407d83ed00b624a2014c03f001b00dc01d802906da01c403b8c090012003426c407780ce28f2006c0f11cb60032038c129005301dc2c480f106da396c1a28b2b00e240cc59080691cb616240788b2b001200a426c407187e203b40388b21019e23ba03bc58901e20db403b807920662eac5d08069072e002426a8e57203a40aa03cc0ed175615dc5118ba100ce136203bc12506da16240788077206611d403480f1072e002426a8e57203a00ac132407780ee019c82240778aee03b41f885b109b204dc2e88a3f0112020201dc03706da396c2c4807720662c442c4836d00d22f5c5e8803b145901de742840517ae2f445888a2d072e00c40338e1680db006c04640618662179a02bc2b70ad5012600d8d72807f2f7c2938c00802f00fc00b8be2807f14ac833403d8012136201dd01d0012135201bc03718c2149c60c40378a4614ac60b402d965e149c58f40298a4e23ec0148a1c802f) (ReplayFast.packedGroup 6 0x2c003852b0036019c1dd8d2d1e2a041c2dd85af0896120c20b83590ce234ec201912101da039c0758dcd08e240cc010835d003a031c1f680af01a206245af4021882e100c07580e708720d6429383f1003a031c05781a10312221c7a2401b8b1200ca00bc02f0032002c0038025003614b42938539002e00d42dd865719b2041c1ae8ce503b242f477690ad1ed2024c14c830906b207cc01089cc803700bc00c8025068a0f6400d852d002e00d42dd86710a56149c29684d117a6336444e80430b0a0eec69691211e2a041c41f848306b615ea017c5270a5642fc6304019805e3f7c012800b003200a460980350b7619c4604808f181900666098063181200d400c8f9b00de00e40ad906e80330064604804120dd00fe60a8d33182100e60328b768053019401489d8805f412c01c85271fbe009401f802f006a16ec338808f188100fe7ef80250a56149c630845d0a4e00fc6a990428083133c01a828b008e3bbc76b8417080a01ec020403f806a094401f84cf0516011c4e9403b9aa6265201cc00b08e900be032806700be40cc7cd89ca80533e6c819401b801614e200bc0671871002e003800b002e3e6200cc05f1389005e8958fe4802b03b405f4011800e3f94005c40d06f20d02003c0070022006400588c1002a02ac01c400b8022001c00b801b00161214195809c802f00440038017005202ac02b4029a256005e00b803b0021005e01280170776004400180010a5a04040524017802200640288019005e048a008c029147a004400b80610092009402283bb00ce00d401484dd1d61012602e80290891005e0128045000e01240128007005201740088045002e0eec033807f00ce31b404f8c66802f00d4033894b022e251407680550169004602e8025006a00a4003804500ce0eec02780ed0022005c0848c6a802f0094003802900ba01140278011002e3022008c93f12920e5c89086690c9e45f42028e850021013e1dd8067006a3ac402784dd18d5013e00b8448808b00a402280631819011602e8029004a001c034804f1256016c076803508be100c20b8045069e0d341e0835f18d9011632c864f008a3022027c92b00ea013c632405d804a01ac003805d01420094035802900ce00d46078117212d01ae0038069081a01ac742805a80d32f4c01490bf001d00a60148007004a01a4543807114c101ce030805480e322fc0278a3e80d300a4034840d000e3a145304069950e00a600380251fca0124014405d81da13e2014cfe5000e0094295805d005201c41e08069188501c602e8029006a016c076845f080230a47f6893c80d3018c62f402980ea00a460e405d80d61034742803280a314b44b940498776019c01a80ed01b9011622f80ed1cb20142020d02913a100fe02f9000800f001c01f801b0016006489d8eb0802f0eec1af8016807f001c5bb8007147a001c012803f006a019460683bb0082302426e892a808301147e680410ce2305401b80c9183101168d98c0e807f0094003892b007e30240228c0f06be019401a806d00fa3052022c03f18123f343308083182d00fe7e28c0f00c6010460a4007800e00640118027007e235c89d90d8805f006400f8ead0089001e02e802500d2290c45f8d6f005e001c327852d148a012451f807115250126024835f149637fc0308a4880e3032403b8a4a80d3017485f8a9280bb009402e903300e200d479b86570ce201940398069010200dc49e835f00f237fc0308c5a8103019401a8f37006601a632b86710cc202041dd8069010a02241af8051213e37fc202829f18ad02162d5893880d301a40d583970b1224da040c93100d216ac61f4073806a3cdc3388073006600dc0828c2880e70cc401a8f370ce2019403983bb010202b46128103070d02061f880351e6e19c4032810d008201ec775810b125a2aec20b844b1eaa094406c83fa80e7307402080c9187d01c6012805d006a40cc79b867100e640cc03880351e6e195c828852d12660d7c0288dff02e901c601a8f370ce201c4039d051006e458a038d05100e22d6406491b3189101c601a8f370ce219847d38d87183d017602e807080c70cbc0314071a17e2e4202ec025006a019479b865700ba01cc038805105ee10141c98ed100f201f6266828b02fd01e601a8f370cc201a467a4071804a01c485f8cba80e30194197803522760134038804100c62b144e8825105123422020c04100d901ce85f91ba80d30f047d44063899a026202ec52d0a5642fc6264045a35a029a01dc52d014500e629688c6806f0eec6f3402b8662039c8694025804a302c012802a8053013c498400d804e007c4f340099fbe00240068c0b001a00967ef8009207100360588fdf001a03b48198069006e16ac07383f120c600940148001024e008c0228ad480533f7c01b8589004a00ec7ef8037001a16ac05880ed206601a4075805d00722c7c04586610ce200a464f8c6d192a10947bd4029895239ec0148c9c80733f7c01b800d0b56009405880ed206601a41eb803900c500960588037001a3f7c2d59063007601cc076903301d601742938c5d00d2039c0758527165e0ee48218c27004a314a02eceed217a01f402e40739fbe03b481980690b5601cc000802301ce149c0228afe80e73f7c2d580ed206601a40758527165e00e403b8c5c80773f7c01b800d0b56)) (q (ReplayFast.packedGroup 4 0x9400380010006007c011800b001a01644c18a032276280c1a28a57002a3eac52a810101923bea006c00b000e0044025400b800e008c0138025001600340b88acb001e00ac037801318c9003e00380270a720036895800b000e008c0018001004a00341dd81010129003600580070046007c006800f002b0eac49784cf0d9200f4568400d8296276a005c007004a002c0068015002e149c0098030802f009c2334015801a001c01280150776000c000840d1a2603fc1a04015801a002c00380230a4e44ec579400d800e00340138538801b002c003802300060004012852d0a4e2bdc0c98cd88017001c01180271fca002c00a800d008e039c00b400d8a56003200bc52b15c50056026852b2276025a005c023004e44ac0058053008d002e013802308ba007c01d4007800e28f482280078032006c030801d004a001c0058019002e006c010801500e603b41a28efb0052076485e8eed0612085c11b84c106b200ba014cf9b005100be01a8def080a0ffc200841708962e346064029a0ca02e402d40218032006c030801d0036005c00c8025006a001c0108029206616ec338802f03b242f477685890612085c11b84c106b201b46508037190500be01a85bb0cc200fa010c4c90165007600b800b1811006e7cc8017802e00bc00c8025006a) (ReplayFast.packedGroup 0 0x40168f050002149c295800518c10006870800920c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30879 : (runProg 6 (evenMask 217) (s30879,get4 s30879 0) p30879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [63] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h57 h66 h67 h82 h85 h89 h104 h111 h114 h115 h122 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u40 := (R u104 Z2030 104)
  have u48 := Z2454
  have u112 := Z2455
  have u110 := (R u112 (R u104 Z2478 104) 112)
  have u108 := (R u112 (R u104 Z2481 104) 112)
  have u128 := (R u112 (R u104 Z2484 104) 112)
  have u80 := (R u112 (R u104 Z2485 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s30879 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4526,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1165,(R (R Z7041 u21 21) u85 85),Z1165,Z1165⟩,⟨(R Z2134 u121 121),(R Z7621 u123 123),(R Z2134 u121 121),(R Z2134 u121 121)⟩,Z3439⟩,⟨⟨Z261,(R Z6059 u89 89),Z261,Z261⟩,⟨(R u32 Z1414 32),(R Z7150 u123 123),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2364 48),(R Z7706 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3710⟩,⟨⟨Z498,(R Z6793 u82 82),Z498,Z498⟩,⟨(R u96 Z1599 96),Z7294,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2835 u115 115),Z4026⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R (R Z6889 u21 21) u85 85),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1873,(R (R Z7428 u21 21) u85 85),Z1873,Z1873⟩,Z3182,Z4274⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4586,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1209 32),(R Z7082 u82 82),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2207,(R (R Z7646 u21 21) u85 85),Z2207,Z2207⟩,Z3500⟩,⟨⟨Z300,Z6713,Z300,Z300⟩,⟨(R u96 Z1456 96),(R Z7186 u123 123),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u113 Z2517 113),(R Z7729 u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3821⟩,⟨⟨Z545,Z6811,Z545,Z545⟩,⟨(R u96 Z1645 96),(R (R Z7333 u21 21) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R Z2888 u128 128),Z4086⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6920 u21 21) u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1950 u40 40),(R (R (R Z7502 u21 21) u82 82) u85 85),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R (R Z3261 u111 111) u128 128),Z4338⟩⟩,⟨⟨⟨Z158,Z4646,Z158,Z158⟩,⟨(R u96 Z1245 96),(R (R Z7109 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2254 48),(R (R (R Z7665 u21 21) u85 85) u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3614⟩,⟨⟨(R Z348 u67 67),(R Z6737 u89 89),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1520 32),(R (R Z7231 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R Z2677 u114 114) u115 115),Z7771,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3862⟩,⟨⟨Z605,(R Z6830 u89 89),Z605,Z605⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z7351 u89 89) u123 123),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,(R u122 (R (R Z2997 u114 114) u121 121) 122),Z4150⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z6966,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1996,(R Z7532 u82 82),Z1996,Z1996⟩,Z3335,Z4402⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4768,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1369,(R Z7127 u89 89),Z1369,Z1369⟩,⟨Z2340,(R (R (R Z7687 u21 21) u85 85) u123 123),Z2340,Z2340⟩,Z3651⟩,⟨⟨(R Z400 u80 80),Z6757,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u96 Z1558 96),(R Z7255 u123 123),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2781 u114 114),(R Z7813 u123 123),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3884⟩,⟨⟨Z660,(R Z6854 u123 123),Z660,Z660⟩,⟨Z1828,Z7388,Z1828,Z1828⟩,Z3108,Z4214⟩,⟨⟨(R Z1037 u82 82),(R Z6991 u89 89),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u112 (R u104 Z2065 104) 112),(R (R Z7586 u89 89) u123 123),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,Z3394,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4542,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1184,Z7045,Z1184,Z1184⟩,⟨(R Z2159 u58 58),(R (R (R Z7633 u21 21) u85 85) u89 89),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3455⟩,⟨⟨Z270,(R Z6405 u89 89),Z270,Z270⟩,⟨(R u32 Z1425 32),Z7159,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2405 48),(R Z7712 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3735⟩,⟨⟨(R Z507 u66 66),(R Z6797 u82 82),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1603 96),(R Z7307 u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2840,Z4042⟩,⟨⟨Z735,Z6897,Z735,Z735⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z7433 u21 21) u85 85),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z3193,Z4290⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4602,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1216 32),(R Z7091 u82 82),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2212,(R (R Z7651 u21 21) u85 85),Z2212,Z2212⟩,Z3506⟩,⟨⟨Z309,(R (R Z6719 u21 21) u85 85),Z309,Z309⟩,⟨Z1472,(R (R Z7204 u82 82) u89 89),Z1472,Z1472⟩,⟨Z2645,(R Z7739 u123 123),Z2645,Z2645⟩,Z3827⟩,⟨⟨(R Z560 u67 67),(R Z6816 u123 123),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7337 u21 21) u85 85),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u57 (R u49 Z2910 49) 57),Z4102⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6932 u82 82),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1956,(R (R (R Z7506 u21 21) u82 82) u85 85),Z1956,Z1956⟩,(R u48 (R u32 Z3283 32) 48),Z4354⟩⟩,⟨⟨⟨Z164,Z4674,Z164,Z164⟩,⟨(R u57 Z1267 57),(R (R Z7113 u21 21) u85 85),(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u48 Z2261 48),(R (R Z7669 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3618⟩,⟨⟨Z354,Z6742,Z354,Z354⟩,⟨(R u32 Z1530 32),(R (R Z7237 u21 21) u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u113 Z2713 113),Z7782,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3868⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z6834 u89 89),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1787 u33 33),Z7362,(R Z1787 u33 33),(R Z1787 u33 33)⟩,Z3006,Z4166⟩,⟨⟨Z992,(R (R Z6973 u21 21) u85 85),Z992,Z992⟩,⟨(R u104 Z2006 104),(R (R Z7555 u82 82) u123 123),(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3352,Z4418⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5163,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1375,Z7131,Z1375,Z1375⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7691 u89 89),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3661⟩,⟨⟨(R u65 Z443 65),(R Z6762 u123 123),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1570,Z7261,Z1570,Z1570⟩,⟨(R Z2786 u114 114),(R Z7828 u123 123),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3978⟩,⟨⟨Z670,Z6859,Z670,Z670⟩,⟨(R Z1844 u40 40),(R (R (R Z7399 u21 21) u82 82) u85 85),(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z3121,Z4230⟩,⟨⟨Z1108,Z7004,Z1108,Z1108⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z7595 u123 123),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,Z3412,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4556,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1195 u85 85),(R Z7051 u123 123),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u122 Z2172 122),(R (R (R Z7637 u21 21) u85 85) u89 89),(R u122 Z2172 122),(R u122 Z2172 122)⟩,Z3464⟩,⟨⟨Z287,(R (R Z6465 u21 21) u85 85),Z287,Z287⟩,⟨(R u32 Z1432 32),Z7169,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2409 48),(R Z7717 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3759⟩,⟨⟨Z518,(R Z6801 u82 82),Z518,Z518⟩,⟨(R u96 Z1607 96),(R (R Z7320 u21 21) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R Z2866 u40 40),Z4058⟩,⟨⟨Z761,(R (R Z6905 u21 21) u85 85),Z761,Z761⟩,⟨Z1923,(R Z7443 u89 89),Z1923,Z1923⟩,Z3223,Z4306⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4618,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1229 96),Z7098,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R Z7655 u21 21) u85 85),(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩,Z3560⟩,⟨⟨Z323,Z6725,Z323,Z323⟩,⟨(R Z1490 u21 21),Z7217,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7752 u123 123),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3831⟩,⟨⟨Z567,(R (R Z6821 u21 21) u85 85),Z567,Z567⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7342 u21 21) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u122 Z2984 122),Z4118⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z6949 u82 82),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u104 Z1963 104),(R (R (R Z7511 u21 21) u82 82) u85 85),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3321,Z4370⟩⟩,⟨⟨⟨Z187,Z4690,Z187,Z187⟩,⟨Z1315,(R Z7118 u89 89),Z1315,Z1315⟩,⟨Z2312,(R (R Z7674 u21 21) u85 85),Z2312,Z2312⟩,Z3633⟩,⟨⟨(R Z379 u40 40),Z6748,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u32 Z1534 32),(R Z7241 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2734,(R Z7789 u123 123),Z2734,Z2734⟩,Z3876⟩,⟨⟨Z622,Z6841,Z622,Z622⟩,⟨(R Z1812 u115 115),(R Z7368 u123 123),(R Z1812 u115 115),(R Z1812 u115 115)⟩,Z3018,Z4186⟩,⟨⟨Z999,(R (R Z6978 u21 21) u85 85),Z999,Z999⟩,⟨(R u104 Z2013 104),(R (R Z7568 u21 21) u85 85),(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z3375,Z4434⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5432,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1380,Z7138,Z1380,Z1380⟩,⟨(R u48 Z2350 48),(R Z7696 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3670⟩,⟨⟨Z459,(R Z6768 u89 89),Z459,Z459⟩,⟨(R u32 Z1575 32),Z7268,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2797,(R Z7842 u123 123),Z2797,Z2797⟩,Z3994⟩,⟨⟨Z693,(R Z6867 u123 123),Z693,Z693⟩,⟨(R u104 Z1850 104),Z7419,(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z3147,Z4246⟩,⟨⟨Z1137,(R Z7020 u123 123),Z1137,Z1137⟩,⟨Z2083,Z7605,Z2083,Z2083⟩,Z3427,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4570,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1200 u85 85),Z7060,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2198,(R (R (R Z7642 u21 21) u85 85) u89 89),Z2198,Z2198⟩,Z3489⟩,⟨⟨(R Z295 u66 66),(R (R (R Z6487 u21 21) u85 85) u123 123),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1446 96),Z7178,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2457 48),(R Z7722 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3763⟩,⟨⟨(R Z533 u9 9),(R Z6807 u89 89),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1633 32),Z7326,(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u104 Z2876 104),Z4074⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z6910,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1931,(R Z7496 u82 82),Z1931,Z1931⟩,Z3236,Z4322⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4634,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1238 96),(R Z7105 u123 123),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2247 48),(R (R Z7660 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3572⟩,⟨⟨Z335,Z6732,Z335,Z335⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R (R Z7227 u21 21) u85 85) u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2672,(R Z7764 u123 123),Z2672,Z2672⟩,Z3858⟩,⟨⟨Z591,(R (R Z6825 u21 21) u85 85),Z591,Z591⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z7346 u89 89),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z4134⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R Z6960 u89 89),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1989,(R (R Z7518 u82 82) u89 89),Z1989,Z1989⟩,Z3326,Z4386⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4718,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u122 Z1352 122),(R Z7122 u89 89),(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨Z2318,(R (R (R Z7680 u21 21) u85 85) u123 123),Z2318,Z2318⟩,Z3642⟩,⟨⟨(R u104 Z389 104),(R Z6753 u89 89),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u96 Z1548 96),(R Z7247 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2754,(R Z7801 u123 123),Z2754,Z2754⟩,Z3880⟩,⟨⟨Z646,Z6849,Z646,Z646⟩,⟨Z1818,Z7377,Z1818,Z1818⟩,(R Z3078 u58 58),Z4202⟩,⟨⟨Z1025,(R Z6984 u89 89),Z1025,Z1025⟩,⟨(R Z2029 u111 111),(R (R (R Z7576 u21 21) u85 85) u123 123),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3385,Z4450⟩⟩,⟨⟨⟨Z247,Z5955,Z247,Z247⟩,⟨(R (R Z1409 u89 89) u123 123),Z7145,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u48 Z2360 48),(R Z7700 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3680⟩,⟨⟨Z478,Z6774,Z478,Z478⟩,⟨(R u32 Z1579 32),(R Z7281 u123 123),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2821,Z4010⟩,⟨⟨Z702,(R Z6872 u123 123),Z702,Z702⟩,⟨(R u104 Z1857 104),(R (R Z7424 u21 21) u85 85),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R Z3157 u121 121),Z4260⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z7029 u123 123),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2110,(R Z7616 u123 123),Z2110,Z2110⟩,Z3433,Z4510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4530,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1166,(R Z7042 u89 89),Z1166,Z1166⟩,⟨(R Z2135 u121 121),(R Z7625 u123 123),(R Z2135 u121 121),(R Z2135 u121 121)⟩,Z3446⟩,⟨⟨Z262,Z6105,Z262,Z262⟩,⟨(R u32 Z1418 32),Z7152,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2402 48),(R Z7708 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3716⟩,⟨⟨Z501,(R (R (R Z6794 u21 21) u82 82) u85 85),Z501,Z501⟩,⟨(R u96 Z1600 96),(R (R Z7295 u21 21) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z2836 u115 115),Z4030⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z6890 u89 89),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1875,(R (R Z7429 u21 21) u85 85),Z1875,Z1875⟩,(R Z3184 u58 58),Z4278⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4590,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1210 32),(R (R (R Z7083 u21 21) u82 82) u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2208,(R (R Z7647 u21 21) u85 85),Z2208,Z2208⟩,Z3501⟩,⟨⟨Z302,Z6714,Z302,Z302⟩,⟨(R u96 Z1457 96),(R (R Z7190 u21 21) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u113 Z2520 113),(R (R Z7732 u89 89) u123 123),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3823⟩,⟨⟨Z548,Z6812,Z548,Z548⟩,⟨(R u96 Z1648 96),(R (R Z7334 u21 21) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u57 (R u49 Z2904 49) 57),Z4090⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6923,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u104 Z1951 104),(R (R (R Z7503 u21 21) u82 82) u85 85),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R (R (R Z3262 u111 111) u123 123) u128 128),Z4342⟩⟩,⟨⟨⟨Z159,Z4650,Z159,Z159⟩,⟨(R u96 Z1247 96),(R (R Z7110 u21 21) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2255 48),(R (R Z7666 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3615⟩,⟨⟨(R Z349 u67 67),Z6738,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1521 32),(R (R Z7233 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7774 u123 123),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3863⟩,⟨⟨(R Z612 u80 80),(R Z6831 u89 89),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1763 u66 66) u114 114),Z7353,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R u57 Z3002 57),Z4154⟩,⟨⟨Z989,(R Z6969 u123 123),Z989,Z989⟩,⟨(R Z2001 u40 40),(R Z7533 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3337,Z4406⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4945,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1371,Z7128,Z1371,Z1371⟩,⟨Z2341,(R Z7688 u89 89),Z2341,Z2341⟩,Z3654⟩,⟨⟨(R u65 Z434 65),Z6758,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1559 96),Z7256,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2782 u114 114),(R Z7817 u123 123),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3885⟩,⟨⟨Z665,Z6856,Z665,Z665⟩,⟨Z1834,(R Z7390 u123 123),Z1834,Z1834⟩,Z3109,Z4218⟩,⟨⟨(R Z1038 u82 82),Z6996,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u112 (R u104 Z2067 104) 112),(R Z7587 u89 89),(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,Z3395,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4546,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1191,Z7046,Z1191,Z1191⟩,⟨(R Z2162 u58 58),(R (R (R Z7634 u21 21) u85 85) u89 89),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3456⟩,⟨⟨Z272,(R (R (R Z6449 u21 21) u85 85) u89 89),Z272,Z272⟩,⟨(R u32 Z1426 32),(R Z7161 u123 123),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2406 48),(R Z7713 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3739⟩,⟨⟨(R Z509 u66 66),(R Z6798 u82 82),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1604 96),(R Z7311 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2841,Z4046⟩,⟨⟨Z738,(R Z6899 u123 123),Z738,Z738⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7435 u89 89),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R (R Z3208 u110 110) u128 128),Z4294⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4606,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 Z1218 32),(R (R Z7093 u82 82) u123 123),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2230,(R (R Z7652 u21 21) u85 85),Z2230,Z2230⟩,Z3515⟩,⟨⟨Z310,(R Z6720 u89 89),Z310,Z310⟩,⟨Z1485,(R Z7205 u82 82),Z1485,Z1485⟩,⟨Z2646,Z7741,Z2646,Z2646⟩,Z3828⟩,⟨⟨(R Z562 u67 67),(R (R (R Z6818 u21 21) u85 85) u89 89),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7338 u21 21) u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u57 (R u49 Z2911 49) 57),Z4106⟩,⟨⟨Z894,Z6933,Z894,Z894⟩,⟨Z1957,(R (R (R Z7507 u21 21) u82 82) u85 85),Z1957,Z1957⟩,(R u48 (R u32 Z3284 32) 48),Z4358⟩⟩,⟨⟨⟨Z165,Z4678,Z165,Z165⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R Z7114 u21 21) u85 85),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2295,(R (R (R Z7671 u21 21) u85 85) u123 123),Z2295,Z2295⟩,Z3619⟩,⟨⟨(R Z375 u40 40),Z6743,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u32 Z1531 32),(R Z7238 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u113 Z2718 113),Z7783,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3873⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z6835 u89 89),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R Z1788 u33 33) u51 51),Z7363,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,Z3009,Z4174⟩,⟨⟨Z993,(R (R Z6974 u21 21) u85 85),Z993,Z993⟩,⟨(R u104 Z2007 104),(R (R Z7559 u82 82) u123 123),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3357,Z4422⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5176,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1376,Z7132,Z1376,Z1376⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7692 u89 89),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3663⟩,⟨⟨(R u65 Z447 65),(R Z6765 u82 82),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1572,(R Z7263 u123 123),Z1572,Z1572⟩,⟨Z2787,(R Z7832 u123 123),Z2787,Z2787⟩,Z3982⟩,⟨⟨Z671,(R Z6861 u123 123),Z671,Z671⟩,⟨(R u104 Z1845 104),(R Z7412 u89 89),(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z3134,Z4234⟩,⟨⟨Z1113,(R Z7007 u123 123),Z1113,Z1113⟩,⟨(R u112 (R u104 Z2074 104) 112),Z7598,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,Z3417,Z4484⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4558,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R Z1196 u85 85),Z7055,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u122 Z2182 122),(R (R (R Z7638 u21 21) u85 85) u89 89),(R u122 Z2182 122),(R u122 Z2182 122)⟩,Z3465⟩,⟨⟨Z289,(R (R Z6467 u21 21) u85 85),Z289,Z289⟩,⟨(R u96 Z1440 96),(R Z7172 u123 123),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2410 48),(R Z7718 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3760⟩,⟨⟨Z519,(R Z6802 u82 82),Z519,Z519⟩,⟨(R u96 Z1608 96),(R Z7321 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2867,Z4062⟩,⟨⟨Z762,(R Z6906 u89 89),Z762,Z762⟩,⟨Z1924,(R Z7488 u123 123),Z1924,Z1924⟩,Z3232,Z4310⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4622,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1232 96),Z7099,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R Z7656 u21 21) u85 85),(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123)⟩,Z3563⟩,⟨⟨Z326,Z6726,Z326,Z326⟩,⟨Z1502,Z7221,Z1502,Z1502⟩,⟨(R (R Z2651 u50 50) u51 51),Z7755,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3832⟩,⟨⟨Z586,(R (R Z6822 u21 21) u85 85),Z586,Z586⟩,⟨Z1712,(R Z7343 u89 89),Z1712,Z1712⟩,(R u122 Z2985 122),Z4122⟩,⟨⟨Z936,(R Z6953 u82 82),Z936,Z936⟩,⟨(R u104 Z1966 104),(R (R Z7512 u82 82) u89 89),(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3323,Z4374⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4694,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1321,(R Z7119 u89 89),Z1321,Z1321⟩,⟨Z2313,(R (R (R Z7676 u21 21) u85 85) u123 123),Z2313,Z2313⟩,Z3635⟩,⟨⟨Z380,(R Z6750 u82 82),Z380,Z380⟩,⟨(R u32 Z1535 32),(R Z7242 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2748,(R Z7792 u123 123),Z2748,Z2748⟩,Z3877⟩,⟨⟨Z628,Z6842,Z628,Z628⟩,⟨(R (R Z1814 u67 67) u115 115),Z7370,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z3052,Z4190⟩,⟨⟨Z1001,(R (R (R Z6980 u21 21) u85 85) u123 123),Z1001,Z1001⟩,⟨Z2016,(R (R Z7569 u21 21) u85 85),Z2016,Z2016⟩,Z3378,Z4438⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5583,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1383,Z7139,Z1383,Z1383⟩,⟨(R u48 Z2351 48),(R Z7697 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3672⟩,⟨⟨Z471,Z6770,Z471,Z471⟩,⟨(R u32 Z1576 32),(R Z7270 u123 123),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2807,(R Z7844 u123 123),Z2807,Z2807⟩,Z3998⟩,⟨⟨Z694,Z6868,Z694,Z694⟩,⟨(R u104 Z1851 104),(R Z7421 u123 123),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R Z3152 u121 121),Z4250⟩,⟨⟨Z1141,Z7022,Z1141,Z1141⟩,⟨Z2084,Z7607,Z2084,Z2084⟩,Z3428,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4574,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1201,Z7064,Z1201,Z1201⟩,⟨Z2203,(R (R Z7643 u21 21) u85 85),Z2203,Z2203⟩,Z3493⟩,⟨⟨(R Z296 u66 66),(R Z6561 u123 123),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1450 96),Z7179,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2459 48),(R Z7723 u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3764⟩,⟨⟨(R Z534 u9 9),Z6808,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1642 32),Z7328,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u104 Z2878 104),Z4078⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z6913,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1932,(R Z7497 u82 82),Z1932,Z1932⟩,Z3252,Z4326⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4638,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1241 96),Z7106,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2248 48),(R (R Z7661 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3589⟩,⟨⟨Z336,(R Z6734 u82 82),Z336,Z336⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7228 u21 21) u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2674,(R Z7768 u123 123),Z2674,Z2674⟩,Z3859⟩,⟨⟨Z593,(R (R (R Z6827 u21 21) u85 85) u123 123),Z593,Z593⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z7347 u89 89),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R u122 (R (R Z2994 u114 114) u121 121) 122),Z4138⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z6961,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1990,(R (R (R Z7520 u82 82) u89 89) u123 123),Z1990,Z1990⟩,Z3327,Z4390⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4722,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R Z1354 u82 82) u89 89),(R Z7123 u89 89),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2319,(R (R Z7681 u21 21) u85 85),Z2319,Z2319⟩,Z3644⟩,⟨⟨(R u104 Z392 104),Z6754,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u96 Z1549 96),Z7249,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2775,Z7804,Z2775,Z2775⟩,Z3881⟩,⟨⟨Z647,Z6850,Z647,Z647⟩,⟨Z1820,(R Z7381 u123 123),Z1820,Z1820⟩,(R u122 Z3093 122),Z4206⟩,⟨⟨Z1034,(R Z6985 u89 89),Z1034,Z1034⟩,⟨(R u112 (R u104 Z2058 104) 112),(R Z7578 u89 89),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,Z3388,Z4454⟩⟩,⟨⟨⟨Z250,Z5979,Z250,Z250⟩,⟨(R (R Z1410 u89 89) u123 123),Z7146,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨(R u48 Z2361 48),(R Z7701 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3683⟩,⟨⟨(R Z483 u9 9),(R Z6777 u123 123),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1580 32),Z7283,(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2822,Z4014⟩,⟨⟨Z703,Z6873,Z703,Z703⟩,⟨Z1860,(R (R Z7425 u21 21) u85 85),Z1860,Z1860⟩,(R Z3179 u58 58),Z4262⟩,⟨⟨(R Z1145 u85 85),Z7030,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2130 u121 121),Z7617,(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3434,Z4514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4534,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1167,Z7043,Z1167,Z1167⟩,⟨Z2136,Z7629,Z2136,Z2136⟩,Z3451⟩,⟨⟨Z263,Z6107,Z263,Z263⟩,⟨(R u32 Z1419 32),Z7154,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2403 48),(R (R Z7710 u89 89) u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3719⟩,⟨⟨Z504,(R (R Z6795 u82 82) u89 89),Z504,Z504⟩,⟨(R u96 Z1601 96),(R Z7296 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z2838 u115 115),Z4034⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z6894,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R Z1893 u33 33),(R (R Z7430 u21 21) u85 85),(R Z1893 u33 33),(R Z1893 u33 33)⟩,(R u122 Z3189 122),Z4282⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4594,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z1212 32),(R (R Z7084 u82 82) u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2209,(R (R Z7648 u21 21) u85 85),Z2209,Z2209⟩,Z3503⟩,⟨⟨Z305,(R Z6717 u82 82),Z305,Z305⟩,⟨(R u96 Z1458 96),(R Z7191 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),Z7734,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,Z3824⟩,⟨⟨Z557,Z6813,Z557,Z557⟩,⟨(R u96 Z1649 96),(R (R Z7335 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u57 (R u49 Z2907 49) 57),Z4094⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6925,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u104 Z1953 104),(R (R (R Z7504 u21 21) u82 82) u85 85),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u48 (R u32 Z3274 32) 48),Z4346⟩⟩,⟨⟨⟨Z160,Z4658,Z160,Z160⟩,⟨Z1255,(R (R Z7111 u21 21) u85 85),Z1255,Z1255⟩,⟨(R u48 Z2259 48),(R (R Z7667 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3616⟩,⟨⟨(R Z352 u67 67),Z6739,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1522 32),(R (R Z7234 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 Z2708 113),Z7776,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3864⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z6832 u89 89),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1765,Z7355,Z1765,Z1765⟩,(R u57 Z3003 57),Z4158⟩,⟨⟨Z990,(R (R (R Z6971 u21 21) u85 85) u89 89),Z990,Z990⟩,⟨(R Z2002 u40 40),(R Z7552 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3339,Z4410⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4996,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1373,Z7129,Z1373,Z1373⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7689 u89 89),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3656⟩,⟨⟨(R u65 Z437 65),Z6759,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1560 96),Z7257,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2783 u114 114),(R Z7821 u123 123),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3886⟩,⟨⟨Z666,Z6857,Z666,Z666⟩,⟨(R Z1840 u40 40),(R Z7393 u123 123),(R Z1840 u40 40),(R Z1840 u40 40)⟩,Z3115,Z4222⟩,⟨⟨(R Z1039 u82 82),(R Z6999 u123 123),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u112 (R u104 Z2070 104) 112),Z7589,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,Z3397,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4550,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1193,Z7047,Z1193,Z1193⟩,⟨(R u122 Z2170 122),(R (R (R Z7635 u21 21) u85 85) u89 89),(R u122 Z2170 122),(R u122 Z2170 122)⟩,Z3460⟩,⟨⟨Z277,(R (R (R Z6451 u21 21) u85 85) u89 89),Z277,Z277⟩,⟨(R u32 Z1430 32),Z7163,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2407 48),(R Z7714 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3756⟩,⟨⟨(R Z510 u66 66),(R Z6799 u82 82),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1605 96),(R Z7314 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z2864 u40 40),Z4050⟩,⟨⟨Z748,(R Z6903 u82 82),Z748,Z748⟩,⟨Z1920,(R Z7437 u89 89),Z1920,Z1920⟩,Z3211,Z4298⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4610,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1219 32),(R (R Z7095 u21 21) u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R Z7653 u21 21) u85 85),(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩,Z3531⟩,⟨⟨Z320,Z6721,Z320,Z320⟩,⟨(R Z1488 u21 21),(R Z7209 u82 82),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2647,(R Z7746 u123 123),Z2647,Z2647⟩,Z3829⟩,⟨⟨(R Z564 u67 67),(R (R Z6819 u21 21) u85 85),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7339 u21 21) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u57 (R u49 Z2913 49) 57),Z4110⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R Z6934 u21 21) u85 85),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1960,(R (R (R Z7508 u21 21) u82 82) u85 85),Z1960,Z1960⟩,Z3317,Z4362⟩⟩,⟨⟨⟨Z184,Z4682,Z184,Z184⟩,⟨Z1307,(R (R (R Z7116 u21 21) u85 85) u123 123),Z1307,Z1307⟩,⟨Z2304,(R (R Z7672 u21 21) u85 85),Z2304,Z2304⟩,Z3620⟩,⟨⟨(R Z377 u40 40),Z6744,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u32 Z1532 32),(R Z7239 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u113 Z2719 113),(R Z7785 u123 123),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3874⟩,⟨⟨Z618,(R (R Z6837 u89 89) u123 123),Z618,Z618⟩,⟨(R (R Z1789 u33 33) u51 51),Z7364,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R u57 Z3012 57),Z4178⟩,⟨⟨Z995,(R (R Z6975 u21 21) u85 85),Z995,Z995⟩,⟨(R u104 Z2009 104),(R (R Z7562 u82 82) u123 123),(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3359,Z4426⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5248,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1377,Z7133,Z1377,Z1377⟩,⟨(R Z2347 u111 111),(R Z7693 u89 89),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3665⟩,⟨⟨(R u65 Z450 65),Z6766,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1573 32),Z7265,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2795,(R Z7835 u123 123),Z2795,Z2795⟩,Z3986⟩,⟨⟨Z676,Z6863,Z676,Z676⟩,⟨Z1847,Z7415,Z1847,Z1847⟩,Z3135,Z4238⟩,⟨⟨Z1114,Z7017,Z1114,Z1114⟩,⟨(R u112 (R u104 Z2076 104) 112),Z7599,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,Z3418,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4562,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1197 u85 85),(R (R Z7056 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2184 u108 108) u110 110),(R (R (R Z7639 u21 21) u85 85) u89 89),(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,Z3467⟩,⟨⟨Z293,(R (R Z6479 u21 21) u85 85),Z293,Z293⟩,⟨(R u96 Z1444 96),(R (R Z7176 u21 21) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2411 48),(R Z7719 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3761⟩,⟨⟨Z522,(R (R Z6804 u82 82) u123 123),Z522,Z522⟩,⟨(R u32 Z1627 32),Z7323,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u104 Z2869 104),Z4066⟩,⟨⟨Z764,Z6907,Z764,Z764⟩,⟨Z1929,(R (R Z7490 u82 82) u89 89),Z1929,Z1929⟩,Z3234,Z4314⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4626,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1235 96),Z7101,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2241 u111 111) u123 123),(R (R (R Z7658 u21 21) u85 85) u123 123),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3564⟩,⟨⟨Z328,(R Z6729 u123 123),Z328,Z328⟩,⟨Z1508,Z7222,Z1508,Z1508⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7757 u123 123),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3841⟩,⟨⟨Z588,(R (R Z6823 u21 21) u85 85),Z588,Z588⟩,⟨Z1723,(R Z7344 u89 89),Z1723,Z1723⟩,(R u122 Z2988 122),Z4126⟩,⟨⟨Z941,(R Z6954 u82 82),Z941,Z941⟩,⟨(R Z1975 u110 110),(R (R Z7513 u82 82) u89 89),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3324,Z4378⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4710,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1330 u58 58),(R Z7120 u89 89),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2314,(R (R Z7677 u21 21) u85 85),Z2314,Z2314⟩,Z3639⟩,⟨⟨(R u104 Z383 104),Z6751,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u96 Z1546 96),(R Z7244 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2749,Z7797,Z2749,Z2749⟩,Z3878⟩,⟨⟨Z634,Z6843,Z634,Z634⟩,⟨(R (R Z1815 u67 67) u115 115),Z7371,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R Z3075 u58 58),Z4194⟩,⟨⟨Z1005,(R (R Z6981 u21 21) u85 85),Z1005,Z1005⟩,⟨Z2019,(R (R Z7570 u21 21) u85 85),Z2019,Z2019⟩,Z3380,Z4442⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5666,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1407 u89 89),Z7141,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2352 48),(R Z7698 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3675⟩,⟨⟨Z472,Z6771,Z472,Z472⟩,⟨(R u32 Z1577 32),Z7272,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7851 u123 123),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4002⟩,⟨⟨Z695,Z6869,Z695,Z695⟩,⟨Z1854,Z7422,Z1854,Z1854⟩,(R Z3153 u121 121),Z4254⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7025 u123 123),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u57 Z2089 57),Z7608,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3430,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4578,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 Z1203 32),(R Z7066 u123 123),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2204,(R (R Z7644 u21 21) u85 85),Z2204,Z2204⟩,Z3495⟩,⟨⟨(R Z298 u66 66),(R Z6645 u123 123),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1451 96),Z7180,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2460 48),(R (R Z7725 u89 89) u123 123),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3793⟩,⟨⟨(R Z538 u9 9),Z6809,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1643 96),(R Z7330 u123 123),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u104 Z2882 104),Z4080⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z6915 u123 123),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1934,(R (R Z7499 u82 82) u123 123),Z1934,Z1934⟩,(R (R (R Z3258 u111 111) u123 123) u128 128),Z4330⟩⟩,⟨⟨⟨Z141,Z4642,Z141,Z141⟩,⟨(R u96 Z1242 96),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2249 48),(R (R Z7662 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3591⟩,⟨⟨Z346,Z6735,Z346,Z346⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z7229 u21 21) u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R (R Z2675 u114 114) u115 115),Z7769,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3860⟩,⟨⟨Z594,(R (R Z6828 u21 21) u85 85),Z594,Z594⟩,⟨(R Z1759 u114 114),(R Z7348 u89 89),(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u122 (R Z2995 u121 121) 122),Z4142⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z6963,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1992,(R Z7525 u82 82),Z1992,Z1992⟩,Z3328,Z4394⟩⟩,⟨⟨⟨Z194,Z4726,Z194,Z194⟩,⟨Z1360,(R Z7124 u89 89),Z1360,Z1360⟩,⟨Z2338,(R (R (R Z7683 u21 21) u85 85) u123 123),Z2338,Z2338⟩,Z3645⟩,⟨⟨(R u104 Z395 104),Z6755,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u96 Z1556 96),Z7250,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2776,(R Z7806 u123 123),Z2776,Z2776⟩,Z3882⟩,⟨⟨Z648,Z6851,Z648,Z648⟩,⟨Z1821,(R Z7386 u123 123),Z1821,Z1821⟩,(R (R (R Z3103 u108 108) u123 123) u128 128),Z4210⟩,⟨⟨Z1035,(R Z6987 u89 89),Z1035,Z1035⟩,⟨(R u112 (R u104 Z2061 104) 112),(R Z7579 u89 89),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,Z3392,Z4458⟩⟩,⟨⟨⟨Z251,Z6035,Z251,Z251⟩,⟨(R (R Z1412 u89 89) u123 123),Z7147,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨(R u48 Z2362 48),(R (R Z7703 u89 89) u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3684⟩,⟨⟨(R Z484 u9 9),(R (R Z6781 u21 21) u85 85),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1581 32),(R Z7285 u123 123),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2833,Z4018⟩,⟨⟨Z705,(R Z6887 u82 82),Z705,Z705⟩,⟨(R u104 Z1863 104),(R (R Z7426 u21 21) u85 85),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R Z3180 u58 58),Z4266⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z7032 u123 123),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2131,Z7618,Z2131,Z2131⟩,Z3436,Z4518⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4538,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z1172 u21 21),Z7044,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2145,(R Z7632 u123 123),Z2145,Z2145⟩,Z3452⟩,⟨⟨Z267,Z6255,Z267,Z267⟩,⟨(R u32 Z1420 32),(R Z7156 u123 123),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2404 48),(R Z7711 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3733⟩,⟨⟨(R Z506 u66 66),(R Z6796 u82 82),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1602 96),(R Z7305 u123 123),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R Z2839 u115 115),Z4038⟩,⟨⟨Z724,Z6896,Z724,Z724⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R (R Z7432 u21 21) u85 85) u123 123),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R u122 Z3191 122),Z4286⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4598,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1215 32),(R Z7089 u82 82),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2211,(R (R (R Z7650 u21 21) u85 85) u123 123),Z2211,Z2211⟩,Z3505⟩,⟨⟨Z308,Z6718,Z308,Z308⟩,⟨Z1463,(R Z7202 u82 82),Z1463,Z1463⟩,⟨Z2628,Z7735,Z2628,Z2628⟩,Z3826⟩,⟨⟨(R Z559 u67 67),Z6814,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1652 96),(R (R Z7336 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u57 (R u49 Z2908 49) 57),Z4098⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6930 u123 123),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u104 Z1954 104),(R (R (R Z7505 u21 21) u82 82) u85 85),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u48 (R u32 Z3280 32) 48),Z4350⟩⟩,⟨⟨⟨Z161,Z4670,Z161,Z161⟩,⟨(R u57 Z1258 57),(R (R Z7112 u21 21) u85 85),(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u48 Z2260 48),(R (R Z7668 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3617⟩,⟨⟨Z353,Z6741,Z353,Z353⟩,⟨(R u32 Z1523 32),(R (R (R Z7236 u21 21) u85 85) u123 123),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u113 Z2712 113),(R Z7780 u123 123),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3866⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z6833 u89 89),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1770,(R Z7360 u123 123),Z1770,Z1770⟩,Z3005,Z4162⟩,⟨⟨Z991,(R (R Z6972 u21 21) u85 85),Z991,Z991⟩,⟨(R u104 Z2004 104),(R Z7553 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3351,Z4414⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5158,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1374,Z7130,Z1374,Z1374⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z7690 u89 89),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,Z3660⟩,⟨⟨(R u65 Z441 65),Z6760,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1561 96),Z7258,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2785 u114 114),(R Z7825 u123 123),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3974⟩,⟨⟨Z669,Z6858,Z669,Z669⟩,⟨(R Z1843 u40 40),(R Z7397 u123 123),(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R u57 Z3118 57),Z4226⟩,⟨⟨Z1095,Z7000,Z1095,Z1095⟩,⟨(R u112 (R u104 Z2071 104) 112),Z7591,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,Z3399,Z4478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4554,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1194,Z7049,Z1194,Z1194⟩,⟨Z2171,(R (R (R Z7636 u21 21) u85 85) u89 89),Z2171,Z2171⟩,Z3463⟩,⟨⟨Z282,(R (R Z6455 u21 21) u85 85),Z282,Z282⟩,⟨(R u32 Z1431 32),(R Z7168 u123 123),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2408 48),(R (R Z7716 u89 89) u123 123),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3758⟩,⟨⟨Z512,(R Z6800 u82 82),Z512,Z512⟩,⟨(R u96 Z1606 96),(R (R Z7318 u82 82) u123 123),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R Z2865 u40 40),Z4054⟩,⟨⟨Z749,Z6904,Z749,Z749⟩,⟨Z1922,(R (R Z7442 u89 89) u123 123),Z1922,Z1922⟩,Z3222,Z4302⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4614,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1221 32),(R Z7096 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7654 u21 21) u85 85),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3540⟩,⟨⟨Z322,Z6724,Z322,Z322⟩,⟨Z1489,(R (R Z7213 u82 82) u123 123),Z1489,Z1489⟩,⟨Z2648,Z7750,Z2648,Z2648⟩,Z3830⟩,⟨⟨Z565,(R (R Z6820 u21 21) u85 85),Z565,Z565⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7341 u21 21) u85 85) u123 123),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R u57 Z2916 57) u58 58),Z4114⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R (R (R Z6947 u21 21) u82 82) u85 85),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u104 Z1962 104),(R (R (R (R Z7510 u21 21) u82 82) u85 85) u123 123),(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3319,Z4366⟩⟩,⟨⟨⟨Z185,Z4686,Z185,Z185⟩,⟨Z1312,(R (R Z7117 u21 21) u85 85),Z1312,Z1312⟩,⟨Z2310,(R (R Z7673 u21 21) u85 85),Z2310,Z2310⟩,Z3632⟩,⟨⟨(R Z378 u40 40),(R Z6746 u123 123),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u32 Z1533 32),(R Z7240 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u113 Z2724 113),Z7787,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3875⟩,⟨⟨Z621,(R Z6838 u89 89),Z621,Z621⟩,⟨(R (R Z1791 u33 33) u51 51),Z7365,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,(R u57 Z3015 57),Z4182⟩,⟨⟨Z997,(R (R Z6977 u21 21) u85 85),Z997,Z997⟩,⟨(R u104 Z2010 104),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3372,Z4430⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5271,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1378,(R Z7135 u123 123),Z1378,Z1378⟩,⟨(R u48 Z2349 48),(R (R Z7695 u89 89) u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3668⟩,⟨⟨(R Z455 u89 89),(R (R Z6767 u21 21) u85 85),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u32 Z1574 32),Z7266,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2796,(R Z7838 u123 123),Z2796,Z2796⟩,Z3990⟩,⟨⟨Z692,Z6865,Z692,Z692⟩,⟨Z1848,Z7416,Z1848,Z1848⟩,Z3141,Z4242⟩,⟨⟨(R Z1119 u21 21),Z7018,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u104 Z2079 104),(R Z7603 u123 123),(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z3424,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4566,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1198 u85 85),(R Z7057 u89 89),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2189,(R (R (R (R Z7641 u21 21) u85 85) u89 89) u123 123),Z2189,Z2189⟩,Z3488⟩,⟨⟨(R Z294 u66 66),(R (R (R Z6485 u21 21) u85 85) u123 123),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1445 96),(R Z7177 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2456 48),(R (R Z7721 u89 89) u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3762⟩,⟨⟨Z531,(R Z6805 u82 82),Z531,Z531⟩,⟨(R u32 Z1629 32),Z7325,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u104 Z2872 104),Z4070⟩,⟨⟨Z767,Z6908,Z767,Z767⟩,⟨Z1930,(R Z7491 u82 82),Z1930,Z1930⟩,Z3235,Z4318⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4630,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1236 96),Z7103,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2243 48),(R (R Z7659 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3566⟩,⟨⟨Z334,Z6731,Z334,Z334⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7225 u123 123),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2671,(R Z7761 u123 123),Z2671,Z2671⟩,Z3854⟩,⟨⟨Z590,(R (R Z6824 u21 21) u85 85),Z590,Z590⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7345 u89 89),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R u122 Z2991 122),Z4130⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R (R Z6957 u82 82) u123 123),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1977,(R (R Z7516 u82 82) u89 89),Z1977,Z1977⟩,Z3325,Z4382⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4714,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1333 u58 58),(R Z7121 u89 89),(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2315,(R (R Z7678 u21 21) u85 85),Z2315,Z2315⟩,Z3641⟩,⟨⟨(R u104 Z386 104),(R (R Z6752 u21 21) u85 85),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u96 Z1547 96),(R (R Z7246 u89 89) u123 123),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2750,Z7798,Z2750,Z2750⟩,Z3879⟩,⟨⟨(R Z640 u9 9),Z6848,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7375 u123 123),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z3077,Z4198⟩,⟨⟨Z1014,(R Z6982 u89 89),Z1014,Z1014⟩,⟨Z2022,(R (R Z7573 u21 21) u85 85),Z2022,Z2022⟩,Z3384,Z4446⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5800,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R (R Z1408 u89 89) u123 123),(R Z7143 u123 123),(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R u48 Z2359 48),(R Z7699 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3677⟩,⟨⟨Z475,Z6773,Z475,Z475⟩,⟨(R u32 Z1578 32),(R Z7276 u123 123),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R (R Z2813 u51 51) u53 53),Z4006⟩,⟨⟨Z697,Z6870,Z697,Z697⟩,⟨(R u104 Z1856 104),(R (R (R Z7423 u21 21) u85 85) u89 89),(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R Z3156 u121 121),Z4258⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z7027,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u57 Z2095 57),Z7611,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3432,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4582,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1206 32),(R (R Z7070 u21 21) u85 85),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2205,(R (R Z7645 u21 21) u85 85),Z2205,Z2205⟩,Z3498⟩,⟨⟨(R Z299 u66 66),(R Z6665 u123 123),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1452 96),Z7182,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 (R Z2471 u40 40) 48),(R (R Z7728 u89 89) u123 123),(R u48 (R Z2471 u40 40) 48),(R u48 (R Z2471 u40 40) 48)⟩,Z3799⟩,⟨⟨Z544,Z6810,Z544,Z544⟩,⟨(R u96 Z1644 96),(R (R (R Z7332 u21 21) u85 85) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u104 Z2885 104),Z4082⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z6916,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1943,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z1943,Z1943⟩,(R (R (R Z3260 u111 111) u123 123) u128 128),Z4334⟩⟩,⟨⟨⟨Z146,Z4644,Z146,Z146⟩,⟨(R u96 Z1244 96),(R (R Z7108 u21 21) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2253 48),(R (R Z7663 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3613⟩,⟨⟨(R Z347 u67 67),(R (R Z6736 u21 21) u85 85),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1519,(R (R Z7230 u21 21) u85 85),Z1519,Z1519⟩,⟨(R (R Z2676 u114 114) u115 115),Z7770,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3861⟩,⟨⟨Z599,(R Z6829 u89 89),Z599,Z599⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z7349 u89 89),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,(R u122 (R (R Z2996 u114 114) u121 121) 122),Z4146⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z6965,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1993,(R (R Z7529 u82 82) u123 123),Z1993,Z1993⟩,Z3333,Z4398⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4730,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1362,(R (R Z7126 u89 89) u123 123),Z1362,Z1362⟩,⟨Z2339,(R (R Z7684 u21 21) u85 85),Z2339,Z2339⟩,Z3649⟩,⟨⟨(R u104 Z398 104),Z6756,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u96 Z1557 96),Z7253,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2780,Z7808,Z2780,Z2780⟩,Z3883⟩,⟨⟨Z654,Z6852,Z654,Z654⟩,⟨Z1822,Z7387,Z1822,Z1822⟩,Z3105,Z4212⟩,⟨⟨(R Z1036 u82 82),(R (R Z6990 u89 89) u123 123),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z7582 u89 89),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,Z3393,Z4462⟩⟩,⟨⟨⟨Z257,Z6039,Z257,Z257⟩,⟨Z1413,Z7148,Z1413,Z1413⟩,⟨(R u48 Z2363 48),(R Z7705 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3708⟩,⟨⟨Z497,Z6787,Z497,Z497⟩,⟨(R u32 Z1582 32),(R Z7288 u123 123),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z2834 u115 115),Z4022⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z6888,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R Z1868 u108 108),(R (R Z7427 u21 21) u85 85),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R Z3181 u58 58),Z4270⟩,⟨⟨Z1148,Z7037,Z1148,Z1148⟩,⟨(R Z2133 u121 121),Z7619,(R Z2133 u121 121),(R Z2133 u121 121)⟩,Z3437,Z4522⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30879 ok30879)
