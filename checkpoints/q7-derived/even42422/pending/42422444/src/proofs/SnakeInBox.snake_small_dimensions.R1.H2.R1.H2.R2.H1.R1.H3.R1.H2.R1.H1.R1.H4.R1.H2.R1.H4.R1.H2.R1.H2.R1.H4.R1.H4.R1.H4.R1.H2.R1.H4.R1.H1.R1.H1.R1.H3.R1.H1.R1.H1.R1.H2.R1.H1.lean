import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s41101 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 3187075) (lf 9076870025646728658970) (lf 1335443)) (node (lf 91277957943850287122137102) (lf 6346391609265000529936) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724033677) (lf 945844441829752844) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528305913909) (lf 7453232280287582666764) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 26939175854089) (lf 878288799225069596) (lf 882796790993469478) (lf 26939175854089)) (node (lf 11437512784544570728486) (lf 9298077833243826683932) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1744981) (lf 91270269976614) (lf 1744981) (lf 1744981)) (node (lf 9298289549712696230074) (lf 9224065669270903930894) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10404369013426501156891) (lf 927836092177694764) (lf 1126010965704917034) (lf 10404369013426501156891)) (node (lf 12685107357) (lf 8043699245025388494892) (lf 12685107357) (lf 12685107357)) (node (lf 52232909840411) (lf 1157555959674814538) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178773) (lf 84669643309076) (lf 3178773) (lf 3178773))) (node (node (lf 30239724216359) (lf 918844288233209928) (lf 909835983628353606) (lf 30239724216359)) (node (lf 5167980613) (lf 9150566947541339553850) (lf 5167980613) (lf 5167980613)) (node (lf 958533) (lf 74774038790152) (lf 958533) (lf 958533)) (node (lf 3473729) (lf 7305649328194964455450) (lf 3473729) (lf 3473729)))) (node (node (node (lf 92369178460297) (lf 3539327) (lf 891802890870800420) (lf 92369178460297)) (node (lf 3288719377) (lf 6346391613663047041048) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967751) (lf 1157536164438687758) (lf 131405666967751) (lf 131405666967751)) (node (lf 69827109511223) (lf 1098955282677383180) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7674638256168252850316) (lf 1116982328255512604) (lf 7453367402570055188518) (lf 7674638256168252850316)) (node (lf 8120639541) (lf 7895963155152276619294) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 141300398063658) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 7453232281387094294542) (lf 2089087) (lf 2089087))) (node (node (lf 33537051025429) (lf 927848737299611694) (lf 1107993268392067122) (lf 33537051025429)) (node (lf 8523341879) (lf 9371783754641110941742) (lf 8523341879) (lf 8523341879)) (node (lf 1126020317460381850) (lf 141304022384748) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3473693) (lf 909818389160312852) (lf 3473693) (lf 3473693))) (node (node (lf 10920724719606218129416) (lf 1135019267223158860) (lf 1107996566927278154) (lf 10920724719606218129416)) (node (lf 113263121064130) (lf 9372062994310682837068) (lf 113263121064130) (lf 113263121064130)) (node (lf 8389533805) (lf 9003083039456151584776) (lf 8389533805) (lf 8389533805)) (node (lf 3490125) (lf 9076545766473557393434) (lf 3490125) (lf 3490125)))) (node (node (node (lf 24740957921293) (lf 963859940119330832) (lf 1125990074983792676) (lf 24740957921293)) (node (lf 16174686377) (lf 6420178592157042720796) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 84665214181402) (lf 5436465169) (lf 5436465169)) (node (lf 2039929) (lf 909804097791148044) (lf 2039929) (lf 2039929))) (node (node (lf 12282175635) (lf 954870333990141982) (lf 9076870032243798425638) (lf 12282175635)) (node (lf 67624059232307) (lf 7600896314765679738910) (lf 67624059232307) (lf 67624059232307)) (node (lf 16577650887) (lf 141303753916458) (lf 16577650887) (lf 16577650887)) (node (lf 1153061709118619838) (lf 1125977980355821582) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10551816850933027127310) (lf 981883685752750132) (lf 130849266565170) (lf 10551816850933027127310)) (node (lf 516153) (lf 9372080995515052818484) (lf 516153) (lf 516153)) (node (lf 8523604055) (lf 6124958618387998687240) (lf 8523604055) (lf 8523604055)) (node (lf 3457321) (lf 111055640870932) (lf 3457321) (lf 3457321))) (node (node (lf 3959791659) (lf 1135023665269669972) (lf 3959791659) (lf 3959791659)) (node (lf 13490512009) (lf 9372081016405773746266) (lf 13490512009) (lf 13490512009)) (node (lf 132507192090799) (lf 9224011624975863758860) (lf 132507192090799) (lf 132507192090799)) (node (lf 3359067) (lf 84669643505690) (lf 3359067) (lf 3359067)))) (node (node (node (lf 43432789811215) (lf 819744752580083736) (lf 8781559996377811468324) (lf 43432789811215)) (node (lf 64324987297813) (lf 8043555121041219354652) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948497) (lf 90162772344865) (lf 16174948497) (lf 16174948497)) (node (lf 69827377979451) (lf 78068681179150) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10330573028833030774804) (lf 927833893154439208) (lf 1071964470836232234) (lf 10330573028833030774804)) (node (lf 1126004373065261210) (lf 9371927861033094037534) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384921) (lf 141300398391364) (lf 14564384921) (lf 14564384921)) (node (lf 3449251) (lf 891790798793261070) (lf 3449251) (lf 3449251))) (node (node (lf 1319069) (lf 1080963977066709046) (lf 945863681135755332) (lf 1319069)) (node (lf 1548465) (lf 9372080996614564446262) (lf 1548465) (lf 1548465)) (node (lf 1777873) (lf 693629116653715464) (lf 1777873) (lf 1777873)) (node (lf 3277107) (lf 1071967769371164692) (lf 3277107) (lf 3277107))) (node (node (lf 103365905588388) (lf 1135043456478969976) (lf 103365905588388) (lf 103365905588388)) (node (lf 129207314800843) (lf 725157614727577612) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194321) (lf 7748326142271943819276) (lf 16175194321) (lf 16175194321)) (node (lf 3441009) (lf 9076689881661633511450) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 22541666230281) (lf 3391869) (lf 747687701452734500) (lf 22541666230281)) (node (lf 131404458746023) (lf 7527046280379342618640) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713499443340) (lf 1157562552583929868) (lf 112713499443340) (lf 112713499443340)) (node (lf 139104664576181) (lf 76969169731596) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 82209907429036952849055752) (lf 810737553593761820) (lf 91266713206822) (lf 82209907429036952849055752)) (node (lf 12819292327) (lf 9298113862040845713436) (lf 12819292327) (lf 12819292327)) (node (lf 64327135043605) (lf 1157540564095877158) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727732019293) (lf 7231862345302922264590) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 102814874558611) (lf 981879287706239020) (lf 130849266565162) (lf 102814874558611)) (node (lf 16980091061) (lf 9371864818334892130348) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694811) (lf 141301337915474) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293461) (lf 90162772344852) (lf 3293461) (lf 3293461))) (node (node (lf 100617059377319) (lf 981894680869027912) (lf 9076743949046417866822) (lf 100617059377319)) (node (lf 117111747322053) (lf 9298239979323086733370) (lf 117111747322053) (lf 117111747322053)) (node (lf 16712081577) (lf 1071931485487251464) (lf 16712081577) (lf 16712081577)) (node (lf 3178821) (lf 9002749782979330211866) (lf 3178821) (lf 3178821)))) (node (node (node (lf 900812294652559497) (lf 734173610343907344) (lf 1071946878649974820) (lf 900812294652559497)) (node (lf 7583703085) (lf 8043492068447412797464) (lf 7583703085) (lf 7583703085)) (node (lf 113813078204559) (lf 1157555955648282638) (lf 113813078204559) (lf 113813078204559)) (node (lf 1684415537855774774) (lf 7748515293456293724172) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1728659) (lf 774708756708950046) (lf 9002893904764476096550) (lf 1728659)) (node (lf 12416639157) (lf 6641611579735509680158) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856315822162) (lf 111055640805409) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 69827243663423) (lf 9002758783581515202574) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 85837127537679366701088780) (lf 1080959579020197934) (lf 108858899480626) (lf 85837127537679366701088780)) (node (lf 12819325111) (lf 9298239972726016966702) (lf 12819325111) (lf 12819325111)) (node (lf 6241869853) (lf 1157562559160598638) (lf 6241869853) (lf 6241869853)) (node (lf 3440927) (lf 3355787284) (lf 3440927) (lf 3440927))) (node (node (lf 12416524455) (lf 954876383787122766) (lf 1098993765584830546) (lf 12416524455)) (node (lf 48933166964805) (lf 9298140911126400680014) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129722466349) (lf 6051171644292049518604) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457359) (lf 891797393312661530) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9887797121271134814221) (lf 1134996725959720976) (lf 882795694166409252) (lf 9887797121271134814221)) (node (lf 1378133375436881971) (lf 7379409283991684235292) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965257) (lf 882794047985975322) (lf 7583965257) (lf 7583965257)) (node (lf 13872528070710125068344) (lf 9224281840953506480140) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 14429905049) (lf 1080953531370700830) (lf 108856349179946) (lf 14429905049)) (node (lf 67624193450011) (lf 8855274911780210950174) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973401673) (lf 141301337702450) (lf 5973401673) (lf 5973401673)) (node (lf 1056895) (lf 78072573739022) (lf 1056895) (lf 1056895))) (node (node (lf 10551960982613844549646) (lf 1135006073083625524) (lf 1099009158747635762) (lf 10551960982613844549646)) (node (lf 499745) (lf 9371864823832450269238) (lf 499745) (lf 499745)) (node (lf 8523603999) (lf 9002650693891923230728) (lf 8523603999) (lf 8523603999)) (node (lf 3244331) (lf 134148203626516) (lf 3244331) (lf 3244331))) (node (node (lf 26941055131685) (lf 1080981569252753494) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502109321) (lf 88520216551438) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203773485263) (lf 76969169551372) (lf 140203773485263) (lf 140203773485263)) (node (lf 3375457) (lf 7305793443383040573466) (lf 3375457) (lf 3375457)))) (node (node (node (lf 96217938927759) (lf 918823944382414872) (lf 945846088949710884) (lf 96217938927759)) (node (lf 134702859460773) (lf 8043591149838238384156) (lf 134702859460773) (lf 134702859460773)) (node (lf 1522266157846528083) (lf 891802890870751265) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1702428837122097210) (lf 1071934784021889038) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 14563877001) (lf 981877088682983464) (lf 909835981346619434) (lf 14563877001)) (node (lf 4094124085) (lf 8043618178033072422952) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 1157560357318737988) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 909805197302775822) (lf 3383707) (lf 3383707))) (node (node (lf 1368227) (lf 900822190994817082) (lf 9224317900536851087428) (lf 1368227)) (node (lf 1515681) (lf 8855355991966666555450) (lf 1515681) (lf 1515681)) (node (lf 1712289) (lf 738665108498317320) (lf 1712289) (lf 1712289)) (node (lf 3424565) (lf 1108000964973576212) (lf 3424565) (lf 3424565))) (node (node (lf 846773498580074636) (lf 5756068777307456864272) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1053962173398212802) (lf 738667307118895116) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577896691) (lf 6125057699778824273932) (lf 16577896691) (lf 16577896691)) (node (lf 3539313) (lf 8781559990880253329434) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1188972293469110281) (lf 3506557) (lf 7748380198661611896868) (lf 1188972293469110281)) (node (lf 1071961176731410598) (lf 9372026932528314974224) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 43435743043599) (lf 1157515273717448718) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664330421) (lf 945832893065019404) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114908697059465) (lf 918823944650850332) (lf 882796790993535014) (lf 114908697059465)) (node (lf 1107989974287311014) (lf 9298140883638609985564) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134704470319301) (lf 1157559255793827878) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792889672121417788) (lf 738668411462385678) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 120409073901723) (lf 1135001675037114412) (lf 1108016358136594474) (lf 120409073901723)) (node (lf 9298010295745849426076) (lf 9372026947921477763116) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138003407855819) (lf 1157560358258262098) (lf 138003407855819) (lf 138003407855819)) (node (lf 3424537) (lf 909817289648668692) (lf 3424537) (lf 3424537))) (node (node (lf 1384489) (lf 1144024267454660680) (lf 1126008766681940038) (lf 1384489)) (node (lf 116561924366530) (lf 9372080998813587701818) (lf 116561924366530) (lf 116561924366530)) (node (lf 16644964520) (lf 8781541966586139164680) (lf 16644964520) (lf 16644964520)) (node (lf 3293511) (lf 747682203894595610) (lf 3293511) (lf 3293511)))) (node (node (node (lf 614413) (lf 783715955024183312) (lf 882795691481907236) (lf 614413)) (node (lf 11879702701) (lf 7527046284777389129752) (lf 11879702701) (lf 11879702701)) (node (lf 936862535504150670) (lf 107756703195156) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 136905775308983) (lf 9076680866765797359628) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 46732801155093) (lf 810737553727979550) (lf 9076689888258703278118) (lf 46732801155093)) (node (lf 12416622761) (lf 7379508364282998194206) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415315) (lf 115459526115370) (lf 135804250415315) (lf 135804250415315)) (node (lf 115457138711704186634616894) (lf 882783596853936142) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 103914386186381) (lf 819754099167117364) (lf 945866977925742642) (lf 103914386186381)) (node (lf 12819292335) (lf 9371765743541136310324) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 1157562559697469558) (lf 8389369933) (lf 8389369933)) (node (lf 3178789) (lf 115454224187412) (lf 3178789) (lf 3178789))) (node (node (lf 101716168319113) (lf 1117005968225271886) (lf 1126034055449444460) (lf 101716168319113)) (node (lf 12101460473106039078920) (lf 9372026969911710318676) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1957999) (lf 7231763265011608305676) (lf 1957999) (lf 1957999)) (node (lf 3277139) (lf 1071941381091835930) (lf 3277139) (lf 3277139)))) (node (node (node (lf 112711552966797) (lf 734173610880778264) (lf 9224254832549881741348) (lf 112711552966797)) (node (lf 1482805) (lf 7895918118056491204636) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 1157536165243994138) (lf 14027448521) (lf 14027448521)) (node (lf 16712130745) (lf 1071933684510982156) (lf 16712130745) (lf 16712130745))) (node (node (lf 14429905055) (lf 774711505823563816) (lf 130849266090026) (lf 14429905055)) (node (lf 67623924883483) (lf 8043681222930297585694) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901717) (lf 135247849472033) (lf 8120901717) (lf 8120901717)) (node (lf 2105599) (lf 7453367389375915655182) (lf 2105599) (lf 2105599))) (node (node (lf 12819095695) (lf 918834390481076278) (lf 891820485607211076) (lf 12819095695)) (node (lf 401441) (lf 9371900852629469298742) (lf 401441) (lf 401441)) (node (lf 778273) (lf 74774038609928) (lf 778273) (lf 778273)) (node (lf 3506477) (lf 1098986069003108372) (lf 3506477) (lf 3506477))) (node (node (lf 24741897609229) (lf 1080983768276009050) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 630578723279699976) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080995317913600174) (lf 76973061865484) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3490145) (lf 8781532969282489057306) (lf 3490145) (lf 3490145)))) (node (node (node (lf 95668115996815) (lf 963859940656201752) (lf 1071946878650515492) (lf 95668115996815)) (node (lf 134152768102564) (lf 8043618171436002656284) (lf 134152768102564) (lf 134152768102564)) (node (lf 120410953392339) (lf 141298250907684) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204713140443) (lf 693632410759413774) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1269787) (lf 1134999476013858856) (lf 1098987168514752554) (lf 1269787)) (node (lf 4094074925) (lf 6862999537914772619308) (lf 4094074925) (lf 4094074925)) (node (lf 1794139) (lf 1071965570347876385) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 1071934784022609934) (lf 3260681) (lf 3260681))) (node (node (lf 3557138469) (lf 963872585778118714) (lf 1126007667170312260) (lf 3557138469)) (node (lf 2105505) (lf 8855364999165921312826) (lf 2105505) (lf 2105505)) (node (lf 1925283) (lf 9002749773083725561864) (lf 1925283) (lf 1925283)) (node (lf 3359035) (lf 1099009158747635732) (lf 3359035) (lf 3359035))) (node (node (lf 26941189316623) (lf 6862873421732043227152) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551710733) (lf 76968632786956) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880275) (lf 7305649320498383061004) (lf 16577880275) (lf 16577880275)) (node (lf 3342711) (lf 945840591391571994) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 92919001391241) (lf 3408255) (lf 9076545771971115532324) (lf 92919001391241)) (node (lf 1071961176664227982) (lf 7379400274593406222360) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100949364644900102929432590) (lf 78073983025166) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135041812513849524) (lf 1107962482066276364) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 114910844559501) (lf 963859940924637212) (lf 1071947978161668134) (lf 114910844559501)) (node (lf 3825655833) (lf 6420223629252828135454) (lf 3825655833) (lf 3825655833)) (node (lf 134154915848402) (lf 10804936746) (lf 134154915848402) (lf 134154915848402)) (node (lf 1153060609606975676) (lf 747675606287958030) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 981886983818403986) (lf 837765199141748782) (lf 891820483057057842) (lf 981886983818403986)) (node (lf 4228341791) (lf 7600896323561772761134) (lf 4228341791) (lf 4228341791)) (node (lf 137453652033738) (lf 134151224066156) (lf 137453652033738) (lf 137453652033738)) (node (lf 3244315) (lf 1098968476816801812) (lf 3244315) (lf 3244315))) (node (node (lf 31338833174537) (lf 963882481382768716) (lf 8781596046065551425610) (lf 31338833174537)) (node (lf 179226167279687) (lf 9298113888429124780108) (lf 179226167279687) (lf 179226167279687)) (node (lf 16846282987) (lf 9002920909869565952008) (lf 16846282987) (lf 16846282987)) (node (lf 3539273) (lf 7748380193164053757978) (lf 3539273) (lf 3539273)))) (node (node (node (lf 352283) (lf 900809545336029200) (lf 90167201644580) (lf 352283)) (node (lf 11879686313) (lf 9372026936926361485336) (lf 11879686313) (lf 11879686313)) (node (lf 1712209) (lf 17247862804) (lf 1712209) (lf 1712209)) (node (lf 1144050661371822262) (lf 891789699281633292) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 10182981059645553180693) (lf 900809546275553310) (lf 9224281855247157641254) (lf 10182981059645553180693)) (node (lf 16711622825) (lf 8043600158137004769310) (lf 16711622825) (lf 16711622825)) (node (lf 16577667287) (lf 141303216980010) (lf 16577667287) (lf 16577667287)) (node (lf 140204578889919) (lf 78072573673486) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 103364831715468) (lf 927840490224205876) (lf 1126010965704917042) (lf 103364831715468)) (node (lf 17114325167) (lf 9371783757939645825076) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 630578717441228808) (lf 6376087631) (lf 6376087631)) (node (lf 3260711) (lf 135247849406484) (lf 3260711) (lf 3260711))) (node (node (lf 12416524425) (lf 981901277938794580) (lf 9224480056511715786868) (lf 12416524425)) (node (lf 14027399367) (lf 9372026971011221946454) (lf 14027399367) (lf 14027399367)) (node (lf 69826438094895) (lf 639588120148426764) (lf 69826438094895) (lf 69826438094895)) (node (lf 3359063) (lf 882790193923768346) (lf 3359063) (lf 3359063)))) (node (node (node (lf 112161730035853) (lf 878296495538143256) (lf 8781541981979301953572) (lf 112161730035853)) (node (lf 33538661834773) (lf 9297870667660967264284) (lf 33538661834773) (lf 33538661834773)) (node (lf 16174948557) (lf 141297579819034) (lf 16174948557) (lf 16174948557)) (node (lf 16711884985) (lf 9003083041655174840332) (lf 16711884985) (lf 16711884985))) (node (node (lf 117659959279768) (lf 819747502097350696) (lf 891820483057057834) (lf 117659959279768)) (node (lf 138001394393243) (lf 8043744273325080887326) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901657) (lf 1157536168062566468) (lf 8120901657) (lf 8120901657)) (node (lf 3219847) (lf 9002893891570336563214) (lf 3219847) (lf 3219847))) (node (node (lf 270365) (lf 963870386754863158) (lf 909834884116725828) (lf 270365)) (node (lf 1564849) (lf 9298140897932261146678) (lf 1564849) (lf 1564849)) (node (lf 1056857) (lf 6051225685288554807304) (lf 1056857) (lf 1056857)) (node (lf 3522863) (lf 1071965570347876372) (lf 3522863) (lf 3522863))) (node (node (lf 90673421238059478307602444) (lf 1117024659922944112) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107553867) (lf 909801896485855240) (lf 6107553867) (lf 6107553867)) (node (lf 13577380161132323242032) (lf 6125012663782550487052) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3244399) (lf 7748524308352129875994) (lf 3244399) (lf 3244399)))) (node (node (node (lf 113261375897743) (lf 1134996726496591896) (lf 9076870031144286797860) (lf 113261375897743)) (node (lf 31339772796967) (lf 9371783744745506291740) (lf 31339772796967) (lf 31339772796967)) (node (lf 8043744303020015894674) (lf 1157560355171254308) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372081034555501134042) (lf 7748326143371455447054) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 3959676955) (lf 819749701120606252) (lf 111057922768938) (lf 3959676955)) (node (lf 8389107757) (lf 7527109346167288709164) (lf 8389107757) (lf 8389107757)) (node (lf 51133398212635) (lf 945866983227408458) (lf 51133398212635) (lf 51133398212635)) (node (lf 3440913) (lf 9076870019049658892302) (lf 3440913) (lf 3440913))) (node (node (lf 94569275629730) (lf 1116994973108994106) (lf 9076897070334237114436) (lf 94569275629730)) (node (lf 1663171) (lf 8043744288718243676218) (lf 1663171) (lf 1663171)) (node (lf 133056612024482) (lf 74770146476040) (lf 133056612024482) (lf 133056612024482)) (node (lf 3350935) (lf 6125057707475405668378) (lf 3350935) (lf 3350935))) (node (node (lf 61026049810471) (lf 7379400270195359711248) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114897932) (lf 1157532865769537548) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727597867093) (lf 8781388846397831544844) (lf 68727597867093) (lf 68727597867093)) (node (lf 3449251) (lf 1071941381092376602) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 1597587) (lf 3219847) (lf 9224443978236673507354) (lf 1597587)) (node (lf 97318524477583) (lf 6420178585559972954128) (lf 97318524477583) (lf 97318524477583)) (node (lf 114362968260804) (lf 1157540562351046668) (lf 114362968260804) (lf 114362968260804)) (node (lf 8389566517) (lf 747674511205515276) (lf 8389566517) (lf 8389566517))) (node (node (lf 82209907356971112272592904) (lf 756694358065217564) (lf 891803990382428198) (lf 82209907356971112272592904)) (node (lf 12416639143) (lf 9371864809538799108124) (lf 12416639143) (lf 12416639143)) (node (lf 64327135158341) (lf 141298384584742) (lf 64327135158341) (lf 64327135158341)) (node (lf 9372076526007534436538) (lf 6125057700878335901710) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 87421711769747) (lf 954857689941966892) (lf 115455969345578) (lf 87421711769747)) (node (lf 16980091067) (lf 8855355984270085161004) (lf 16980091067) (lf 16980091067)) (node (lf 67626341195803) (lf 1157559258209747018) (lf 67626341195803) (lf 67626341195803)) (node (lf 3195157) (lf 1098962979258581012) (lf 3195157) (lf 3195157))) (node (node (lf 161631296618535) (lf 927851485340483656) (lf 9002920943954426413126) (lf 161631296618535)) (node (lf 5704851525) (lf 9298140900131284402234) (lf 5704851525) (lf 5704851525)) (node (lf 958501) (lf 1071931485487185928) (lf 958501) (lf 958501)) (node (lf 3506497) (lf 7453223280784909303834) (lf 3506497) (lf 3506497)))) (node (node (node (lf 109961364504713) (lf 734170311808974864) (lf 909817289648717860) (lf 109961364504713)) (node (lf 7583703087) (lf 6420178589958019465240) (lf 7583703087) (lf 7583703087)) (node (lf 114912858267791) (lf 141296774512654) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528440148023) (lf 1125976880844259340) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7674638256168252850312) (lf 1134996726765027356) (lf 7748515307749944885286) (lf 7674638256168252850312)) (node (lf 3825541145) (lf 8043537107742221467678) (lf 3825541145) (lf 3825541145)) (node (lf 48934106587207) (lf 108856349114401) (lf 48934106587207) (lf 48934106587207)) (node (lf 69827243729007) (lf 7748380186566983991310) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 51129237069845) (lf 954858789453594670) (lf 1126007667169984562) (lf 51129237069845)) (node (lf 4228243487) (lf 9150548926545760272430) (lf 4228243487) (lf 4228243487)) (node (lf 6241869909) (lf 1157559260625666158) (lf 6241869909) (lf 6241869909)) (node (lf 3490077) (lf 945847186716147732) (lf 3490077) (lf 3490077))) (node (node (lf 92919941079177) (lf 1144026466477916236) (lf 1126010965705195594) (lf 92919941079177)) (node (lf 117661167575234) (lf 9372081008709192351820) (lf 117661167575234) (lf 117661167575234)) (node (lf 7584194637) (lf 9076870015751124008968) (lf 7584194637) (lf 7584194637)) (node (lf 3359055) (lf 9224119719063502241818) (lf 3359055) (lf 3359055)))) (node (node (node (lf 42333143965709) (lf 981874338628845584) (lf 7305793448880598712356) (lf 42333143965709)) (node (lf 16174686353) (lf 6641539521041959993372) (lf 16174686353) (lf 16174686353)) (node (lf 5436448841) (lf 88521021145114) (lf 5436448841) (lf 5436448841)) (node (lf 13872528070710259515480) (lf 8781559983183671934988) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14429659283) (lf 963859941058854942) (lf 9224443984833743274022) (lf 14429659283)) (node (lf 67624059232299) (lf 7822257243650597011486) (lf 67624059232299) (lf 67624059232299)) (node (lf 1108004270019068102) (lf 141304022384682) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153061709118554302) (lf 891790796242960398) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10551960966121102983182) (lf 981891933230809140) (lf 134148204101682) (lf 10551960966121102983182)) (node (lf 516145) (lf 8043618185729653817398) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 639585916695986184) (lf 6376054815) (lf 6376054815)) (node (lf 3506473) (lf 115454224252948) (lf 3506473) (lf 3506473))) (node (node (lf 3959808043) (lf 1144030864524427348) (lf 3959808043) (lf 3959808043)) (node (lf 14027399365) (lf 9372063014101892137072) (lf 14027399365) (lf 14027399365)) (node (lf 140203907735759) (lf 738667307118788620) (lf 140203907735759) (lf 140203907735759)) (node (lf 3391835) (lf 1071941381091901466) (lf 3391835) (lf 3391835)))) (node (node (node (lf 43433863553039) (lf 837759151089598488) (lf 9002920925262728740900) (lf 43433863553039)) (node (lf 93091568025198314593337380) (lf 9297933718055750565916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8855378520966094717072) (lf 141298250367012) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 68727731871803) (lf 882783596853755918) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10330573028833030774792) (lf 954855490918711336) (lf 1098986069003108394) (lf 10330573028833030774792)) (node (lf 137451571470490) (lf 9372026940224896368670) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564368585) (lf 1157555959272161348) (lf 14564368585) (lf 14564368585)) (node (lf 3482023) (lf 8781541969884674048014) (lf 3482023) (lf 3482023))) (node (node (lf 1319065) (lf 1116992774085738550) (lf 8781596042767016542276) (lf 1319065)) (node (lf 1548449) (lf 7822320309438543102010) (lf 1548449) (lf 1548449)) (node (lf 2105561) (lf 9076491713382424199176) (lf 2105561) (lf 2105561)) (node (lf 3309875) (lf 1107996566926999572) (lf 3309875) (lf 3309875))) (node (node (lf 96768634421388) (lf 1144050655733727352) (lf 96768634421388) (lf 96768634421388)) (node (lf 981897982156300482) (lf 76974471151628) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16175194289) (lf 693631315676971020) (lf 16175194289) (lf 16175194289)) (node (lf 3457393) (lf 9224263834251578359834) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 40133852274697) (lf 3416479) (lf 7231871364596804927524) (lf 40133852274697)) (node (lf 131403384938639) (lf 9371765723749927010320) (lf 131403384938639) (lf 131403384938639)) (node (lf 114362968211596) (lf 141296773791758) (lf 114362968211596) (lf 114362968211596)) (node (lf 139104933028053) (lf 882782497342308364) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 79724190736521) (lf 819744752848519196) (lf 1098969576328478758) (lf 79724190736521)) (node (lf 135802505322663) (lf 8043744272225569259548) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400518164) (lf 141298385125414) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727329366109) (lf 7305649321597894688782) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 120407060603027) (lf 981891932693938220) (lf 134148204101674) (lf 120407060603027)) (node (lf 12684992669) (lf 9298113870836938735660) (lf 12684992669) (lf 12684992669)) (node (lf 67626072629275) (lf 1157555960211685458) (lf 67626072629275) (lf 67626072629275)) (node (lf 3326229) (lf 90163309215764) (lf 3326229) (lf 3326229))) (node (node (lf 95668787273890) (lf 1080973872671359048) (lf 9224317901636362715206) (lf 95668787273890)) (node (lf 954875284611965122) (lf 9372026955618059157562) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16174882985) (lf 1098953083654127624) (lf 16174882985) (lf 16174882985)) (node (lf 3162439) (lf 9076536759274302636058) (lf 3162439) (lf 3162439)))) (node (node (node (lf 122893) (lf 878288798419763216) (lf 1098968476816850980) (lf 122893)) (node (lf 3288670225) (lf 8855148807692109463576) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717199) (lf 1098956383061966862) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905775538391) (lf 882782500026875916) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14161240211) (lf 878296495940796446) (lf 9076680881059448520742) (lf 14161240211)) (node (lf 12416639145) (lf 6862972508620426952734) (lf 12416639145) (lf 12416639145)) (node (lf 12618104419557713788998) (lf 111061479538730) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 69826975227999) (lf 9076545759876487626766) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 85837127663781805736280084) (lf 1116988376039227438) (lf 1071965570347876402) (lf 85837127663781805736280084)) (node (lf 12819325103) (lf 9372026949020989390894) (lf 12819325103) (lf 12819325103)) (node (lf 6241820749) (lf 1157560360539963508) (lf 6241820749) (lf 6241820749)) (node (lf 3473695) (lf 107756703268884) (lf 3473695) (lf 3473695))) (node (node (lf 11342766217) (lf 963883580894396494) (lf 9224480037820018114642) (lf 11342766217)) (node (lf 40136939708425) (lf 9371927887421373104206) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389501005) (lf 6124958620587021942796) (lf 8389501005) (lf 8389501005)) (node (lf 3162451) (lf 909811792090578970) (lf 3162451) (lf 3162451)))) (node (node (node (lf 95118293082253) (lf 1144003925214478352) (lf 8781532974780047196196) (lf 95118293082253)) (node (lf 168228903354419) (lf 7526983236581629083676) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436416017) (lf 891801247240732698) (lf 5436416017) (lf 5436416017)) (node (lf 16712130805) (lf 945832894810177548) (lf 16712130805) (lf 16712130805))) (node (node (lf 12282224787) (lf 1116982328389730334) (lf 111055640870954) (lf 12282224787)) (node (lf 32439015923739) (lf 9150422816960100646942) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901719) (lf 17247862834) (lf 8120901719) (lf 8120901719)) (node (lf 1056893) (lf 1071934784022134798) (lf 1056893) (lf 1056893))) (node (node (lf 10671579279) (lf 1144013272338382900) (lf 1108016358136594482) (lf 10671579279)) (node (lf 466993) (lf 7896134305132256542774) (lf 466993) (lf 466993)) (node (lf 778333) (lf 738665108095533064) (lf 778333) (lf 778333)) (node (lf 3375405) (lf 137447141163028) (lf 3375405) (lf 3375405))) (node (node (lf 26941055131661) (lf 1117010366271782998) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490495625) (lf 10805583892) (lf 13490495625) (lf 13490495625)) (node (lf 140203773255855) (lf 882782497342128140) (lf 140203773255855) (lf 140203773255855)) (node (lf 3408225) (lf 7453367395972985421850) (lf 3408225) (lf 3408225)))) (node (node (node (lf 113810124972175) (lf 927831143637172248) (lf 8781596025174830497828) (lf 113810124972175)) (node (lf 103366442524836) (lf 9371756723147742019612) (lf 103366442524836) (lf 103366442524836)) (node (lf 185823237144659) (lf 1157533966891794468) (lf 185823237144659) (lf 185823237144659)) (node (lf 1702429936633724986) (lf 1098956382188765198) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 14564139161) (lf 981891932425502760) (lf 945864778902454314) (lf 14564139161)) (node (lf 4094124077) (lf 9372026945722454507560) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 1157562556342026308) (lf 14564270233) (lf 14564270233)) (node (lf 3178761) (lf 8781559984283183562766) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 918836589504331834) (lf 1071964470836559940) (lf 1351717)) (node (lf 2105529) (lf 9298077849736501100602) (lf 2105529) (lf 2105529)) (node (lf 140751985574048) (lf 738665109035188232) (lf 140751985574048) (lf 140751985574048)) (node (lf 3359031) (lf 130849266565140) (lf 3359031) (lf 3359031))) (node (node (lf 1433647) (lf 5829855753602429288464) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 738678858970333196) (lf 1679437) (lf 1679437)) (node (lf 16846332147) (lf 738667307521572876) (lf 16846332147) (lf 16846332147)) (node (lf 3211639) (lf 9002920919765170602010) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 1188989885655154697) (lf 3539325) (lf 747687705345048612) (lf 1188989885655154697)) (node (lf 1071953480082833550) (lf 9372080975723843518480) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 61028197556239) (lf 78068144414734) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135043461982863572) (lf 76973062045708) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 114910844559503) (lf 927831143905607708) (lf 891803990382493734) (lf 114910844559503)) (node (lf 1515577) (lf 9371927859933582409756) (lf 1515577) (lf 1515577)) (node (lf 134704738771141) (lf 1157560355305472038) (lf 134704738771141) (lf 134704738771141)) (node (lf 114852675792886373586534460) (lf 8781388847497343172622) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 837756402579759250) (lf 1144008874291871788) (lf 1126030756914511914) (lf 837756402579759250)) (node (lf 1564735) (lf 9372080991117006307372) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 1157562557281550418) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473689) (lf 945846087204503572) (lf 3473689) (lf 3473689))) (node (node (lf 26940786663461) (lf 927853684363739212) (lf 9076870049835984470086) (lf 26940786663461)) (node (lf 1630279) (lf 9372026963314640552008) (lf 1630279) (lf 1630279)) (node (lf 16107765928) (lf 9002902895471056437256) (lf 16107765928) (lf 16107765928)) (node (lf 3342663) (lf 7231871359099246788634) (lf 3342663) (lf 3342663)))) (node (node (node (lf 221199) (lf 810737552788455440) (lf 891802890870865956) (lf 221199)) (node (lf 11879702697) (lf 9371765728147973521432) (lf 11879702697) (lf 11879702697)) (node (lf 1071971074416656526) (lf 141300532297748) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 140204310421719) (lf 9224254819355742208012) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 46732801187861) (lf 819744752982736926) (lf 7748542329347709157414) (lf 46732801187861)) (node (lf 12416622745) (lf 7600869293167915466782) (lf 12416622745) (lf 12416622745)) (node (lf 14564384979) (lf 7248101409) (lf 14564384979) (lf 14564384979)) (node (lf 115457138711704186097745982) (lf 891790796242894862) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 87971467575436) (lf 837768497676632116) (lf 111057922768946) (lf 87971467575436)) (node (lf 12819292319) (lf 8043618184630142189620) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 630578715964833800) (lf 6241755165) (lf 6241755165)) (node (lf 3162407) (lf 7248101396) (lf 3162407) (lf 3162407))) (node (node (lf 12416524453) (lf 1135020366734786638) (lf 1126035154961088620) (lf 12416524453)) (node (lf 114912455614661) (lf 9372081013107238862932) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826572574799) (lf 7305550241306580729868) (lf 69826572574799) (lf 69826572574799)) (node (lf 3293523) (lf 1098962979258712090) (lf 3293523) (lf 3293523)))) (node (node (node (lf 94568470151309) (lf 878288798956634136) (lf 7453376408669798318116) (lf 94568470151309)) (node (lf 31339638579237) (lf 8043492070646436053020) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948559) (lf 945844442769276954) (lf 16174948559) (lf 16174948559)) (node (lf 16712114393) (lf 1098955282677858316) (lf 16712114393) (lf 16712114393))) (node (node (lf 100066162573458) (lf 783718705078321192) (lf 134148203626538) (lf 100066162573458)) (node (lf 94905178124558541550665770) (lf 9371864810638310735902) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973385241) (lf 141303753916466) (lf 5973385241) (lf 5973385241)) (node (lf 2105597) (lf 7748515294555805351950) (lf 2105597) (lf 2105597))) (node (node (lf 855771900802187406) (lf 927841589735833654) (lf 8781541999571487998020) (lf 855771900802187406)) (node (lf 96718788214909369626001440) (lf 8855401025763917086774) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761945) (lf 1071931485487005704) (lf 761945) (lf 761945)) (node (lf 3359023) (lf 1126007667169984532) (lf 3359023) (lf 3359023))) (node (node (lf 59926403964965) (lf 1117012565295038554) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 1157502079175065608) (lf 1663051) (lf 1663051)) (node (lf 1144046262788145326) (lf 1071933684510261260) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3514795) (lf 9076680874462378754074) (lf 3514795) (lf 3514795)))) (node (node (node (lf 113260302041231) (lf 981874339165716504) (lf 1098968476817391652) (lf 113260302041231)) (node (lf 134153036538020) (lf 8855274910680699322396) (lf 134153036538020) (lf 134153036538020)) (node (lf 118211795902611) (lf 1157555957124677668) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204713140411) (lf 693632411296284686) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 32437673631771) (lf 1144006675268616232) (lf 1107994367903711274) (lf 32437673631771)) (node (lf 4094074909) (lf 7822230229749414133804) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978131) (lf 1157555959406379078) (lf 67626206978131) (lf 67626206978131)) (node (lf 3244301) (lf 1098956382189486094) (lf 3244301) (lf 3244301))) (node (node (lf 1315079681447624741) (lf 981886984287633466) (lf 9003083072441500418116) (lf 1315079681447624741)) (node (lf 9445588753034933305504) (lf 9298086856935755857978) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1990851) (lf 9076536749378697986056) (lf 1990851) (lf 1990851)) (node (lf 3391803) (lf 1108016358136594452) (lf 3391803) (lf 3391803))) (node (node (lf 61026184060967) (lf 7600743184681767469072) (lf 61026184060967) (lf 61026184060967)) (node (lf 59929625468997) (lf 88520081621004) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315731) (lf 7453223273088327909388) (lf 16846315731) (lf 16846315731)) (node (lf 3375481) (lf 8781596019677272358938) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 110511187435657) (lf 3441023) (lf 9224119724561060380708) (lf 110511187435657)) (node (lf 1450033) (lf 7600761203478323494936) (lf 1450033) (lf 1450033)) (node (lf 114912858300615) (lf 882794047180668942) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135043461982617780) (lf 1125976880844193804) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 114910844559497) (lf 981874339434151964) (lf 1098969576328544294) (lf 114910844559497)) (node (lf 8120639543) (lf 6862945487022662680606) (lf 8120639543) (lf 8120639543)) (node (lf 1098997070630109380) (lf 17247387690) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1153060609606975676) (lf 747675606824828942) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 981886983952621714) (lf 900815593925050414) (lf 909834881834975282) (lf 981886983952621714)) (node (lf 8523341883) (lf 8043618181331607306286) (lf 8523341883) (lf 8523341883)) (node (lf 120410617757850) (lf 141303619682412) (lf 120410617757850) (lf 120410617757850)) (node (lf 3375389) (lf 91262283989012) (lf 3375389) (lf 3375389))) (node (node (lf 89462576903014139050622984) (lf 981896879892283468) (lf 9076743951245441122378) (lf 89462576903014139050622984)) (node (lf 179226167328839) (lf 9298140910026889052236) (lf 179226167328839) (lf 179226167328839)) (node (lf 16040943819) (lf 945830695786921992) (lf 16040943819) (lf 16040943819)) (node (lf 3375437) (lf 747682207786909722) (lf 3375437) (lf 3375437)))) (node (node (node (lf 614427) (lf 918823943845543952) (lf 1071946878650040356) (lf 614427)) (node (lf 11879686289) (lf 9372080980121890029592) (lf 11879686289) (lf 11879686289)) (node (lf 5436465229) (lf 134148203487252) (lf 5436465229) (lf 5436465229)) (node (lf 1117028513516011702) (lf 8781541968785162420236) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1243039680132481045) (lf 918823944785068062) (lf 9002956955159259398182) (lf 1243039680132481045)) (node (lf 16711622809) (lf 9371765731446508404766) (lf 16711622809) (lf 16711622809)) (node (lf 135804116164807) (lf 134148203560993) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578824383) (lf 1071934784022069262) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 34636696870927) (lf 954862087988478004) (lf 115455969345586) (lf 34636696870927)) (node (lf 17114325151) (lf 9371864822732938641460) (lf 17114325151) (lf 17114325151)) (node (lf 8523604059) (lf 630578717978099720) (lf 8523604059) (lf 8523604059)) (node (lf 3309863) (lf 137447141097492) (lf 3309863) (lf 3309863))) (node (node (lf 6789194545579406164104) (lf 981901280086278228) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912455614601) (lf 9298276023513268551766) (lf 114912455614601) (lf 114912455614601)) (node (lf 1648379043718479918) (lf 8781289767206029213708) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3424599) (lf 891797393312727066) (lf 3424599) (lf 3424599)))) (node (node (node (lf 918828892453732493) (lf 783715955561054232) (lf 9002902910864219226148) (lf 918828892453732493)) (node (lf 29140480991253) (lf 9371657643955939688476) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432081) (lf 1098966830100152346) (lf 14027432081) (lf 14027432081)) (node (lf 9445854497302812229816) (lf 9076870017950147264524) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 117659959279762) (lf 837761900606865448) (lf 909834881834975274) (lf 117659959279762)) (node (lf 138001528610971) (lf 8855419026968287068190) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384981) (lf 945863679390810145) (lf 14564384981) (lf 14564384981)) (node (lf 3285391) (lf 9076680867865308987406) (lf 3285391) (lf 3285391))) (node (node (lf 270361) (lf 963877534855512118) (lf 9002920942854914785348) (lf 270361)) (node (lf 1564833) (lf 9372026953419035902006) (lf 1564833) (lf 1564833)) (node (lf 729121) (lf 6125012661583527231496) (lf 729121) (lf 729121)) (node (lf 3162419) (lf 1098987168514752532) (lf 3162419) (lf 3162419))) (node (node (lf 97318390243469) (lf 1135039058432458864) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416455883) (lf 141296371859464) (lf 120410416455883) (lf 120410416455883)) (node (lf 111225898279995991998988336) (lf 693631311247785996) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3285391) (lf 891797395863027738) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1187857) (lf 1144003925751349272) (lf 9076897052742051069988) (lf 1187857)) (node (lf 34638307680295) (lf 8043681221830785957916) (lf 34638307680295) (lf 34638307680295)) (node (lf 8929188018558074372242) (lf 1125990077601628196) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9372081034555501134010) (lf 693632415188598798) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 6107160603) (lf 837764099630121004) (lf 1071967769371164714) (lf 6107160603)) (node (lf 8389107741) (lf 8043618180232095678508) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978075) (lf 1157540566511796298) (lf 67626206978075) (lf 67626206978075)) (node (lf 3457297) (lf 9224443971639603740686) (lf 3457297) (lf 3457297))) (node (node (lf 98967322140834) (lf 1135009371618508858) (lf 9224471022924181962820) (lf 98967322140834)) (node (lf 1728707) (lf 9298122885732774887482) (lf 1728707) (lf 1728707)) (node (lf 958573) (lf 882780298319052808) (lf 958573) (lf 958573)) (node (lf 3375425) (lf 738675004102967322) (lf 3375425) (lf 3375425))) (node (node (lf 61026049810447) (lf 7600761199080276983824) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724082885) (lf 891789696731193356) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727597867061) (lf 9002749775282748817420) (lf 68727597867061) (lf 68727597867061)) (node (lf 3473785) (lf 1098962979259252762) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 13020446866) (lf 3244411) (lf 9076897047244492931098) (lf 13020446866)) (node (lf 131403519221903) (lf 6862900443329807499280) (lf 131403519221903) (lf 131403519221903)) (node (lf 936861435992506508) (lf 141296640294924) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 68727329169461) (lf 8781397853597086302220) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907429036952849072140) (lf 774708756574732316) (lf 909818389160345638) (lf 82209907429036952849072140)) (node (lf 135802102669479) (lf 8043708243428550230044) (lf 135802102669479) (lf 135802102669479)) (node (lf 46734814781461) (lf 1157532867514368038) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072701) (lf 738668407033200654) (lf 2072701) (lf 2072701))) (node (node (lf 102815008792731) (lf 954870334929666092) (lf 1098993765584617514) (lf 102815008792731)) (node (lf 12685058221) (lf 9150503889449974857772) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694859) (lf 1157560357721391178) (lf 67626072694859) (lf 67626072694859)) (node (lf 3227925) (lf 1107970178647539732) (lf 3227925) (lf 3227925))) (node (node (lf 161631833489447) (lf 954873083104755784) (lf 9076707920249398837318) (lf 161631833489447)) (node (lf 5704884293) (lf 9371927876426256826426) (lf 5704884293) (lf 5704884293)) (node (lf 565285) (lf 1107960283043020808) (lf 565285) (lf 565285)) (node (lf 3522881) (lf 7748371185964799000602) (lf 3522881) (lf 3522881)))) (node (node (node (lf 109962438246537) (lf 878285499884830736) (lf 945846087204552740) (lf 109962438246537)) (node (lf 3288703017) (lf 6641539518842936737816) (lf 3288703017) (lf 3288703017)) (node (lf 131405666967695) (lf 1071934784021995534) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826975031351) (lf 7305793435686459179020) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7674638256168252833928) (lf 1144003926019784732) (lf 882796793678037030) (lf 7674638256168252833928)) (node (lf 8120639529) (lf 6862963501421172195358) (lf 8120639529) (lf 8120639529)) (node (lf 52232641470535) (lf 108862456250410) (lf 52232641470535) (lf 52232641470535)) (node (lf 69827243728991) (lf 747675610717143054) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 33537051025421) (lf 963865988708352046) (lf 909835981346619442) (lf 33537051025421)) (node (lf 8523341871) (lf 9371909855430677545006) (lf 8523341871) (lf 8523341871)) (node (lf 6241869901) (lf 1157560360137310318) (lf 6241869901) (lf 6241869901)) (node (lf 3359007) (lf 1071947978161569812) (lf 3359007) (lf 3359007))) (node (node (lf 11342766245) (lf 1144026468625399884) (lf 9076870052035007725642) (lf 11342766245)) (node (lf 117661570228418) (lf 9150548944137946316878) (lf 117661570228418) (lf 117661570228418)) (node (lf 68727060930637) (lf 9224443968341068857352) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408207) (lf 84665751126042) (lf 3408207) (lf 3408207)))) (node (node (node (lf 42334217707533) (lf 1080953530431176720) (lf 7453367401470543560740) (lf 42334217707533)) (node (lf 8855234388183685070992) (lf 6715326497336932417564) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965261) (lf 84671052726298) (lf 7583965261) (lf 7583965261)) (node (lf 113643749955258445950812216) (lf 9002920912068589207564) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282224793) (lf 981874339568369694) (lf 9224471006431507546150) (lf 12282224793)) (node (lf 67624059232283) (lf 7896044219945569435678) (lf 67624059232283) (lf 67624059232283)) (node (lf 1777753) (lf 141300398063666) (lf 1777753) (lf 1777753)) (node (lf 1153061708850118846) (lf 909805195020877838) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10551960982613844549658) (lf 1080962877555081268) (lf 135247849947186) (lf 10551960982613844549658)) (node (lf 516129) (lf 9297996782744185028662) (lf 516129) (lf 516129)) (node (lf 8523604047) (lf 639585921125171208) (lf 8523604047) (lf 8523604047)) (node (lf 3522857) (lf 7248166932) (lf 3522857) (lf 3522857))) (node (node (lf 1342104577880981547) (lf 981902377450422358) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114912455598217) (lf 9372081028500401651824) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203907735727) (lf 747674506507747340) (lf 140203907735727) (lf 140203907735727)) (node (lf 3440987) (lf 1098962979258777626) (lf 3440987) (lf 3440987)))) (node (node (node (lf 3154370575) (lf 878304192119652376) (lf 9076707901557701165092) (lf 3154370575)) (node (lf 93091568025198314593222676) (lf 6715398554930970476572) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 90163309215777) (lf 1728595) (lf 1728595)) (node (lf 69827243499579) (lf 945833992576466958) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 84628054252200188107194376) (lf 954870334661230632) (lf 1107993268392067114) (lf 84628054252200188107194376)) (node (lf 137451705688218) (lf 9372080983420424912926) (lf 137451705688218) (lf 137451705688218)) (node (lf 16711885013) (lf 1098986069003108385) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 9076689875064563744782) (lf 3514795) (lf 3514795))) (node (node (lf 1319057) (lf 1144014371850010678) (lf 9002956971651933814852) (lf 1319057)) (node (lf 2105533) (lf 8043681238323460374586) (lf 2105533) (lf 2105533)) (node (lf 1777825) (lf 9224065665972369047560) (lf 1777825) (lf 1777825)) (node (lf 3326259) (lf 115455969345556) (lf 3326259) (lf 3326259))) (node (node (lf 103365905588364) (lf 1144052854756982908) (lf 103365905588364) (lf 103365905588364)) (node (lf 1053955576194228418) (lf 141296639574028) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16174948529) (lf 8781343810401557757964) (lf 16174948529) (lf 16174948529)) (node (lf 3482023) (lf 7748542322750639390746) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 40134926016521) (lf 3441021) (lf 7305658340891777351716) (lf 40134926016521)) (node (lf 131404458745999) (lf 8043618164838932889616) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 693632416597884942) (lf 1695823) (lf 1695823)) (node (lf 139104933028021) (lf 891789696731267084) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 97316511015053) (lf 837759151358033948) (lf 1107976775717437478) (lf 97316511015053)) (node (lf 16577454263) (lf 8855419025868775440412) (lf 16577454263) (lf 16577454263)) (node (lf 119311307530437) (lf 1071947978161569825) (lf 119311307530437) (lf 119311307530437)) (node (lf 114852675792889672658419772) (lf 7453223274187839537166) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 120409073885339) (lf 1080958479508570156) (lf 135247849947178) (lf 120409073885339)) (node (lf 16980091053) (lf 9298140892434703007788) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357961242) (lf 1098993765584617505) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375385) (lf 882795691481792532) (lf 3375385) (lf 3375385))) (node (node (lf 100066833784994) (lf 1117002669690388552) (lf 1071965570348187718) (lf 100066833784994)) (node (lf 112163609419970) (lf 9298276008120105762874) (lf 112163609419970) (lf 112163609419970)) (node (lf 16711753897) (lf 882780301003620360) (lf 16711753897) (lf 16711753897)) (node (lf 3211591) (lf 9224110711864247484442) (lf 3211591) (lf 3211591)))) (node (node (node (lf 221197) (lf 756694357259911184) (lf 1107975676205809700) (lf 221197)) (node (lf 7583703081) (lf 9297870665461944008728) (lf 7583703081) (lf 7583703081)) (node (lf 131405532684431) (lf 141298384551956) (lf 131405532684431) (lf 131405532684431)) (node (lf 140204444672215) (lf 8781532961585907662860) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 29139004497941) (lf 783715955963707422) (lf 891803992932794406) (lf 29139004497941)) (node (lf 12416639129) (lf 8043564129339985739806) (lf 12416639129) (lf 12416639129)) (node (lf 12618104422856315822150) (lf 141300800765994) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 115457138711704186634747998) (lf 9224119712466432475150) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 85837127663781805736280076) (lf 1135002774548742190) (lf 1098987168514752562) (lf 85837127663781805736280076)) (node (lf 12819325087) (lf 9372062977818008420398) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 1157562559563251828) (lf 8389369941) (lf 8389369941)) (node (lf 3490079) (lf 108856349114388) (lf 3490079) (lf 3490079))) (node (node (lf 97318121808009) (lf 981897979403911246) (lf 1099009158747635820) (lf 97318121808009)) (node (lf 48933166964745) (lf 9372062995410194464846) (lf 48933166964745) (lf 48933166964745)) (node (lf 8389500973) (lf 639588115719241740) (lf 8389500973) (lf 8389500973)) (node (lf 3195219) (lf 945840589646413850) (lf 3195219) (lf 3195219)))) (node (node (node (lf 112710479126669) (lf 734172511369134104) (lf 9002893903664964468772) (lf 112710479126669)) (node (lf 168229171789875) (lf 7600770212876601507868) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965201) (lf 891797397272313882) (lf 7583965201) (lf 7583965201)) (node (lf 136905775554777) (lf 9002956940865608237068) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14429708435) (lf 1134996726899245086) (lf 115454224252970) (lf 14429708435)) (node (lf 67623924949035) (lf 9297996769550045495326) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973401625) (lf 141303216980018) (lf 5973401625) (lf 5973401625)) (node (lf 1056889) (lf 1098956382189010958) (lf 1056889) (lf 1056889))) (node (node (lf 12819095707) (lf 837769597188259894) (lf 1108019656671526962) (lf 12819095707)) (node (lf 466977) (lf 9150512902146787754038) (lf 466977) (lf 466977)) (node (lf 778329) (lf 747672307484491784) (lf 778329) (lf 778329)) (node (lf 3391789) (lf 909834881834975252) (lf 3391789) (lf 3391789))) (node (node (lf 59926672416811) (lf 1135024764781297750) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027399305) (lf 17247862817) (lf 14027399305) (lf 14027399305)) (node (lf 1144046262788374734) (lf 891789696731086860) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3440993) (lf 7748515301152875118618) (lf 3440993) (lf 3440993)))) (node (node (node (lf 113811198713999) (lf 954852741401444376) (lf 9002956954059747770404) (lf 113811198713999)) (node (lf 1098981675520925860) (lf 9371765730346996776988) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 185823505580115) (lf 1157536165915082788) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204713140467) (lf 6051225688587089690638) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 119309428007049) (lf 1080956280485314600) (lf 108858899480618) (lf 119309428007049)) (node (lf 4094124061) (lf 9372080988917983051816) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 1157536168196784198) (lf 16711884953) (lf 16711884953)) (node (lf 3211529) (lf 945833994321805326) (lf 3211529) (lf 3211529))) (node (node (lf 29140078370853) (lf 927843788759089210) (lf 1098986069003436100) (lf 29140078370853)) (node (lf 1450145) (lf 9371864826031473524794) (lf 1450145) (lf 1450145)) (node (lf 1990891) (lf 7453223270889304653832) (lf 1990891) (lf 1990891)) (node (lf 3506487) (lf 134148204101652) (lf 3506487) (lf 3506487))) (node (node (lf 26941189349415) (lf 6346364587667236257808) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551710789) (lf 1157515273583230988) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443662547) (lf 738667308058443788) (lf 16443662547) (lf 16443662547)) (node (lf 3252619) (lf 9076707896060143026202) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1188989886728896521) (lf 3359103) (lf 8781397866791225835556) (lf 1188989886728896521)) (node (lf 1071961176731410574) (lf 5829873772398985314328) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 61028197523471) (lf 88520215838734) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135043461982863540) (lf 1071933684510441484) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 97316510998665) (lf 954852741669879836) (lf 909818389160411174) (lf 97316510998665)) (node (lf 3825655861) (lf 9372026939125384740892) (lf 3825655861) (lf 3825655861)) (node (lf 1098997070630109380) (lf 1157562554328760358) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 139105067245757) (lf 9002749776382260445198) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 981871590655615122) (lf 810743601377476654) (lf 1108019656671526954) (lf 981871590655615122)) (node (lf 4228341815) (lf 7896026214343152943150) (lf 4228341815) (lf 4228341815)) (node (lf 138003407855771) (lf 130849266565153) (lf 138003407855771) (lf 138003407855771)) (node (lf 3490073) (lf 90167201529876) (lf 3490073) (lf 3490073))) (node (node (lf 22542605918217) (lf 954875282128011340) (lf 9224480031222948347974) (lf 22542605918217)) (node (lf 47834058006599) (lf 9372081006510169096264) (lf 47834058006599) (lf 47834058006599)) (node (lf 16644636840) (lf 7748542312855034740744) (lf 16644636840) (lf 16644636840)) (node (lf 3424585) (lf 7305658335394219212826) (lf 3424585) (lf 3424585)))) (node (node (node (lf 352271) (lf 819744752043212816) (lf 909817289648783396) (lf 352271)) (node (lf 11879702673) (lf 8043618169236979400728) (lf 11879702673) (lf 11879702673)) (node (lf 1071971074416623758) (lf 115454224113684) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 140204310192311) (lf 7453376395475658784780) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1243022086335823893) (lf 837759151492251678) (lf 909818391442309158) (lf 1243022086335823893)) (node (lf 16711622837) (lf 7896017198347805163550) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415303) (lf 10805411882) (lf 135804250415303) (lf 135804250415303)) (node (lf 115457138711701987074490430) (lf 909805195020812302) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 103364831715482) (lf 900818892459933748) (lf 1071967769371164722) (lf 103364831715482)) (node (lf 17114325175) (lf 9150422829054728552500) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 6051162634893771505672) (lf 8389369885) (lf 8389369885)) (node (lf 3211559) (lf 130849266024468) (lf 3211559) (lf 3211559))) (node (node (lf 11342749833) (lf 1144027565989544014) (lf 9224471046013926146158) (lf 11342749833)) (node (lf 119310502125765) (lf 9298140915524447191126) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826572574767) (lf 7453124193896525578252) (lf 69826572574767) (lf 69826572574767)) (node (lf 3342675) (lf 1107970178647670810) (lf 3342675) (lf 3342675)))) (node (node (node (lf 112160656195725) (lf 756694357796782104) (lf 7748524313849688014884) (lf 112160656195725)) (node (lf 31339638579221) (lf 8855148809891132719132) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027448465) (lf 1157540563290570778) (lf 14027448465) (lf 14027448465)) (node (lf 16712114361) (lf 1107962482066817036) (lf 16712114361) (lf 16712114361))) (node (node (lf 117658348617874) (lf 878297596123529256) (lf 135247849472042) (lf 117658348617874)) (node (lf 94905178124558541550665754) (lf 8043708244528061857822) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901705) (lf 141304022384690) (lf 8120901705) (lf 8120901705)) (node (lf 2105593) (lf 882783599538503694) (lf 2105593) (lf 2105593))) (node (node (lf 1318945) (lf 927848737836482614) (lf 9002902928456405270596) (lf 1318945)) (node (lf 1564861) (lf 9298122883533751631926) (lf 1564861) (lf 1564861)) (node (lf 761937) (lf 1098953083653881864) (lf 761937) (lf 761937)) (node (lf 3457327) (lf 909835981346619412) (lf 3457327) (lf 3457327))) (node (node (lf 59926403964941) (lf 1135026963804553306) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033081294923) (lf 141296371138568) (lf 50033081294923) (lf 50033081294923)) (node (lf 1144045712696787118) (lf 1098955282677137420) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3539297) (lf 9224254827052323602458) (lf 3539297) (lf 3539297)))) (node (node (node (lf 113261375783055) (lf 1080953530968047640) (lf 1125990074984267812) (lf 113261375783055)) (node (lf 1098981675520925860) (lf 9150422815860589019164) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 120410819158163) (lf 1157559255659610148) (lf 120410819158163) (lf 120410819158163)) (node (lf 139105067032763) (lf 7305604285601620901902) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 50029859676187) (lf 783720904101576748) (lf 1126008766681628714) (lf 50029859676187)) (node (lf 8389107765) (lf 9297969755648862617644) (lf 8389107765) (lf 8389107765)) (node (lf 51133398278171) (lf 1157559257941311558) (lf 51133398278171) (lf 51133398278171)) (node (lf 3375377) (lf 1107963581578444814) (lf 3375377) (lf 3375377))) (node (node (lf 99517413531813) (lf 981891933633462330) (lf 9076870048736472842308) (lf 99517413531813)) (node (lf 1614019) (lf 9371873833230728282170) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 9224110701968642834440) (lf 1990819) (lf 1990819)) (node (lf 3506491) (lf 1108019656671526932) (lf 3506491) (lf 3506491))) (node (node (lf 34637770743847) (lf 5829873768000938803216) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928551661581) (lf 141296639754252) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 7748371178268217606156) (lf 2007157) (lf 2007157)) (node (lf 3408249) (lf 9002956948562189631514) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 110512261177481) (lf 3473791) (lf 90163309264932) (lf 110512261177481)) (node (lf 3288719405) (lf 8043483061248158040088) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967755) (lf 1157532865903755278) (lf 131405666967755) (lf 131405666967755)) (node (lf 2023543) (lf 882782497342373900) (lf 2023543) (lf 2023543))) (node (node (lf 6493974569610265067656) (lf 981891931620196380) (lf 1107976775717503014) (lf 6493974569610265067656)) (node (lf 3825639465) (lf 7379454321087469649950) (lf 3825639465) (lf 3825639465)) (node (lf 134154714497220) (lf 107756703268897) (lf 134154714497220) (lf 134154714497220)) (node (lf 140754468946108) (lf 7231871352502177021966) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1286173) (lf 918829992434565166) (lf 107759387836466) (lf 1286173)) (node (lf 4228309039) (lf 8855274920576303972398) (lf 4228309039) (lf 4228309039)) (node (lf 137453652033690) (lf 141303753916524) (lf 137453652033690) (lf 137453652033690)) (node (lf 3391773) (lf 91262820859924) (lf 3391773) (lf 3391773))) (node (node (lf 10920724719606218145828) (lf 1080976071694614604) (lf 1071967769371443274) (lf 10920724719606218145828)) (node (lf 118211393167559) (lf 9371927886321861476428) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250187) (lf 1098953083654602760) (lf 16846250187) (lf 16846250187)) (node (lf 3391821) (lf 8781397861293667696666) (lf 3391821) (lf 3391821)))) (node (node (node (lf 614443) (lf 927831143100301328) (lf 1098968476816916516) (lf 614443)) (node (lf 16174686381) (lf 6198817663272125448220) (lf 16174686381) (lf 16174686381)) (node (lf 5436465225) (lf 141303619682324) (lf 5436465225) (lf 5436465225)) (node (lf 1144050661371592886) (lf 9002902897670079692812) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1243039680132513813) (lf 927831144039825438) (lf 9224317884044176670758) (lf 1243039680132513813)) (node (lf 1531963) (lf 7379535385880762466334) (lf 1531963) (lf 1531963)) (node (lf 14430134471) (lf 141303619682346) (lf 14430134471) (lf 14430134471)) (node (lf 140204310388927) (lf 1098956382188945422) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 52228882915343) (lf 954870335466537012) (lf 1071972167417741362) (lf 52228882915343)) (node (lf 9371806279240076607646) (lf 9298113875234985246772) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087583) (lf 7453115184498247565320) (lf 6376087583) (lf 6376087583)) (node (lf 3326247) (lf 107756703334420) (lf 3326247) (lf 3326247))) (node (node (lf 32438747504683) (lf 1080980469741125716) (lf 32438747504683) (lf 32438747504683)) (node (lf 14564270279) (lf 9298239996915272777818) (lf 14564270279) (lf 14564270279)) (node (lf 1648386740299874350) (lf 9002650696090946486284) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3473751) (lf 909811792090644506) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1171471) (lf 878297595049787416) (lf 7748542328248197529636) (lf 1171471)) (node (lf 64324987412517) (lf 8043537106642709839900) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948553) (lf 1107974029354909722) (lf 16174948553) (lf 16174948553)) (node (lf 2056315) (lf 9076897039547911536652) (lf 2056315) (lf 2056315))) (node (node (lf 1253401) (lf 900812295390167080) (lf 945863679390810154) (lf 1253401)) (node (lf 104466222637210) (lf 9150566932148176764958) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384969) (lf 945863684692525124) (lf 14564384969) (lf 14564384969)) (node (lf 3350935) (lf 9224254820455253835790) (lf 3350935) (lf 3350935))) (node (node (lf 270353) (lf 981884785264377910) (lf 9076707919149887209540) (lf 270353)) (node (lf 2105535) (lf 9298276005921082507318) (lf 2105535) (lf 2105535)) (node (lf 663585) (lf 693629112224530440) (lf 663585) (lf 663585)) (node (lf 3195187) (lf 945866977925742612) (lf 3195187) (lf 3195187))) (node (node (lf 103915460010125) (lf 1144046257687216240) (lf 103915460010125) (lf 103915460010125)) (node (lf 129206509478091) (lf 1157559253780561928) (lf 129206509478091) (lf 129206509478091)) (node (lf 13577380161132323012656) (lf 693631311784656908) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3375473) (lf 8781541976481743814682) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9346855575561) (lf 1144021517937393688) (lf 9224471005331995918372) (lf 9346855575561)) (node (lf 65424633258023) (lf 7822338307344378200092) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929206032956583854226) (lf 1157562554194542628) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9372081034555501002938) (lf 8781343811501069385742) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 50031738740763) (lf 900814494413422636) (lf 1098989367538040874) (lf 50031738740763)) (node (lf 12685107381) (lf 8855274919476792344620) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905995) (lf 141300801044554) (lf 52232909905995) (lf 52232909905995)) (node (lf 3490065) (lf 738675003700232212) (lf 3490065) (lf 3490065))) (node (node (lf 98967590576290) (lf 1144016570873266234) (lf 9224480030123436720196) (lf 98967590576290)) (node (lf 1613893) (lf 9371909862027747311674) (lf 1613893) (lf 1613893)) (node (lf 892997) (lf 909801896485928968) (lf 892997) (lf 892997)) (node (lf 3408193) (lf 738675004639838234) (lf 3408193) (lf 3408193))) (node (node (lf 61026049777679) (lf 7822122127965194256400) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082829) (lf 891801246301208588) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121131093) (lf 9224110704167666089996) (lf 8121131093) (lf 8121131093)) (node (lf 3506553) (lf 1107970178648211482) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 1122313) (lf 3375485) (lf 747687700915863588) (lf 1122313)) (node (lf 105015105872015) (lf 8043492064049366286352) (lf 105015105872015) (lf 105015105872015)) (node (lf 114362968260748) (lf 1107974028415385612) (lf 114362968260748) (lf 114362968260748)) (node (lf 139104664576213) (lf 9076545758776975998988) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82209907429036952849072136) (lf 783715955829489692) (lf 945847186716180518) (lf 82209907429036952849072136)) (node (lf 16577405111) (lf 8043735265026314502172) (lf 16577405111) (lf 16577405111)) (node (lf 64327135158293) (lf 1157536166049300518) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727732084845) (lf 738668407570071566) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 120407194837147) (lf 963864889196724268) (lf 1126015363751493674) (lf 120407194837147)) (node (lf 12685058205) (lf 9298077842039919706156) (lf 12685058205) (lf 12685058205)) (node (lf 50033349713947) (lf 115459526328402) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277077) (lf 747687700647411732) (lf 3277077) (lf 3277077))) (node (node (lf 161631833538599) (lf 963880282359513160) (lf 9224281872839343685702) (lf 161631833538599)) (node (lf 1459212463857270853) (lf 9150666026733141884986) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16712081609) (lf 1125974681820938248) (lf 16712081609) (lf 16712081609)) (node (lf 3547567) (lf 738675008532152346) (lf 3547567) (lf 3547567)))) (node (node (node (lf 109962438312073) (lf 734172510832263184) (lf 90167201579044) (lf 109962438312073)) (node (lf 3288702993) (lf 6862900447727854010392) (lf 3288702993) (lf 3288702993)) (node (lf 131405532717255) (lf 1071934785297694734) (lf 131405532717255) (lf 131405532717255)) (node (lf 1684412239320891446) (lf 7453367388276404027404) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1269907) (lf 756694358199435294) (lf 8781532975879558823974) (lf 1269907)) (node (lf 8120639513) (lf 8043555122140730982430) (lf 8120639513) (lf 8120639513)) (node (lf 65426781003847) (lf 141300532297770) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243663455) (lf 8781397854696597929998) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 85835946946058649289785356) (lf 981880387217866798) (lf 945864778902454322) (lf 85835946946058649289785356)) (node (lf 8523341855) (lf 9298140893534214635566) (lf 8523341855) (lf 8523341855)) (node (lf 8389369947) (lf 1126030759531855982) (lf 8389369947) (lf 8389369947)) (node (lf 3408159) (lf 1098969576328445972) (lf 3408159) (lf 3408159))) (node (node (lf 11879653543) (lf 954876381639639118) (lf 9224480033421971603530) (lf 11879653543)) (node (lf 1646665) (lf 9371909873022863589454) (lf 1646665) (lf 1646665)) (node (lf 68727060930605) (lf 5682236762817187397644) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440975) (lf 882790193923702810) (lf 3440975) (lf 3440975)))) (node (node (node (lf 42334217805837) (lf 1116982327450206224) (lf 7748515306650433257508) (lf 42334217805837)) (node (lf 32439284441139) (lf 6862900449926877265948) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448785) (lf 141297579278362) (lf 5436448785) (lf 5436448785)) (node (lf 13872528070710259286072) (lf 9076707888363561631756) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14429708441) (lf 981891931754414110) (lf 107756703334442) (lf 14429708441)) (node (lf 67624193450035) (lf 8043618172535514284062) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973401685) (lf 141300800766002) (lf 5973401685) (lf 5973401685)) (node (lf 2105473) (lf 945833992576712718) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614550798350) (lf 1116991674574110772) (lf 137447141638194) (lf 86441664369572614550798350)) (node (lf 499761) (lf 9298077847537477845046) (lf 499761) (lf 499761)) (node (lf 6375989279) (lf 8781289765007005958152) (lf 6375989279) (lf 6375989279)) (node (lf 3195179) (lf 130849266090004) (lf 3195179) (lf 3195179))) (node (node (lf 1417261) (lf 981902379597906006) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 9372081032898448162936) (lf 14564270277) (lf 14564270277)) (node (lf 132507191861423) (lf 76968632680460) (lf 132507191861423) (lf 132507191861423)) (node (lf 3318163) (lf 1107970178647736346) (lf 3318163) (lf 3318163)))) (node (node (node (lf 43433863667727) (lf 900809545872900120) (lf 9224281854147646013476) (lf 43433863667727)) (node (lf 134702591025317) (lf 8043564128240474112028) (lf 134702591025317) (lf 134702591025317)) (node (lf 50033618231379) (lf 1157532867380150308) (lf 50033618231379) (lf 50033618231379)) (node (lf 1702429936701104186) (lf 78072573493262) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 12416393353) (lf 963862690173468712) (lf 1126007667169984554) (lf 12416393353)) (node (lf 1548349) (lf 9371765736944066543656) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 1157559257807093828) (lf 14564368537) (lf 14564368537)) (node (lf 3547567) (lf 7748542316153569624078) (lf 3547567) (lf 3547567))) (node (node (lf 1351843) (lf 1144021519950659638) (lf 9076743947946906239044) (lf 1351843)) (node (lf 1515697) (lf 8043699252721969889338) (lf 1515697) (lf 1515697)) (node (lf 2105553) (lf 6125057697579801018376) (lf 2105553) (lf 2105553)) (node (lf 3391797) (lf 1098993765584617492) (lf 3391797) (lf 3391797))) (node (node (lf 103365704188044) (lf 1144052856904466556) (lf 103365704188044) (lf 103365704188044)) (node (lf 1053962173263995074) (lf 725164211797442572) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1153054011731607728) (lf 9224065668171392303116) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3506545) (lf 909811794372542490) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 40134926082057) (lf 3473789) (lf 7453232293481722200100) (lf 40134926082057)) (node (lf 855780697969049742) (lf 9371864802941729341456) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028197556295) (lf 738668412871671822) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905641074869) (lf 909804095509184524) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114908697059469) (lf 900809546141335580) (lf 1125991174495354918) (lf 114908697059469)) (node (lf 16577388711) (lf 9150566931048665137180) (lf 16577388711) (lf 16577388711)) (node (lf 134704738771155) (lf 1157555957258895398) (lf 134704738771155) (lf 134704738771155)) (node (lf 114852675792889672658288700) (lf 7748371179367729233934) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120407194820755) (lf 1116987276527599660) (lf 137447141638186) (lf 120407194820755)) (node (lf 16980091037) (lf 9371927868729675431980) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608357357895706) (lf 1157559258746617938) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3408153) (lf 891802890870751252) (lf 3408153) (lf 3408153))) (node (node (lf 100067236438178) (lf 1135017068199903304) (lf 1098987168515063878) (lf 100067236438178)) (node (lf 116561655931074) (lf 9372062984415078187066) (lf 116561655931074) (lf 116561655931074)) (node (lf 16644964552) (lf 8781532959386884407304) (lf 16644964552) (lf 16644964552)) (node (lf 3260743) (lf 747682203357724698) (lf 3260743) (lf 3260743)))) (node (node (node (lf 352269) (lf 774708755769425936) (lf 1125990074983727140) (lf 352269)) (node (lf 7583703057) (lf 9371657641756916432920) (lf 7583703057) (lf 7583703057)) (node (lf 1071971074416656582) (lf 2818842644) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 140204444672183) (lf 9002893890470824935436) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 46731190542357) (lf 878297595452440606) (lf 8781541983078813581350) (lf 46731190542357)) (node (lf 16711622839) (lf 6862999530218191224862) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748167) (lf 115454224187425) (lf 119311441748167) (lf 119311441748167)) (node (lf 115457138711704186634747966) (lf 78068681359374) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 85837127663781805736230924) (lf 1144009973803499566) (lf 1126008766681628722) (lf 85837127663781805736230924)) (node (lf 17114325179) (lf 9372080992216517935150) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 1126035157578367094) (lf 6241820701) (lf 6241820701)) (node (lf 3522847) (lf 111055640805396) (lf 3522847) (lf 3522847))) (node (node (lf 11879653541) (lf 1080977171206242382) (lf 1108019656671527020) (lf 11879653541)) (node (lf 12101460473106039095304) (lf 9372081009808703979598) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 68726792233005) (lf 639588116256112652) (lf 68726792233005) (lf 68726792233005)) (node (lf 3227987) (lf 84669643440154) (lf 3227987) (lf 3227987)))) (node (node (node (lf 112711552868493) (lf 878287699444989976) (lf 9076680879959936892964) (lf 112711552868493)) (node (lf 168229171806259) (lf 7822131141761518780444) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448525) (lf 909815645750247450) (lf 14027448525) (lf 14027448525)) (node (lf 16712130777) (lf 9224317869750525509644) (lf 16712130777) (lf 16712130777))) (node (node (lf 14429905043) (lf 1144003926154002462) (lf 7248166954) (lf 14429905043)) (node (lf 67623924949019) (lf 9371783745845017919518) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385289) (lf 141303619682354) (lf 5973385289) (lf 5973385289)) (node (lf 1056881) (lf 7305793436785970806798) (lf 1056881) (lf 1056881))) (node (node (lf 105014032031887) (lf 900819991971561526) (lf 7453376426261984362564) (lf 105014032031887)) (node (lf 1056825) (lf 9371873831031705026614) (lf 1056825) (lf 1056825)) (node (lf 778321) (lf 74770146295816) (lf 778321) (lf 778321)) (node (lf 3457325) (lf 107759387836436) (lf 3457325) (lf 3457325))) (node (node (lf 33538124898341) (lf 1144031964036055126) (lf 33538124898341) (lf 33538124898341)) (node (lf 14564270217) (lf 137449759055994) (lf 14564270217) (lf 14564270217)) (node (lf 1144046262788374702) (lf 909804095509004300) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3473761) (lf 882790196608270362) (lf 3473761) (lf 3473761)))) (node (node (node (lf 113811198828687) (lf 954870333587488792) (lf 9224317882944665042980) (lf 113811198828687)) (node (lf 134153036562613) (lf 7600896313666168111132) (lf 134153036562613) (lf 134153036562613)) (node (lf 185823505596499) (lf 90167201529889) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204713140459) (lf 6125012664882062114830) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 972878685320454280) (lf 1116985077504344104) (lf 1071965570347876394) (lf 972878685320454280)) (node (lf 8389107771) (lf 7527055302971760164908) (lf 8389107771) (lf 8389107771)) (node (lf 9150562459341049888920) (lf 141300532609094) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3227913) (lf 9224317870850037137422) (lf 3227913) (lf 3227913))) (node (node (lf 3557105701) (lf 954865386523361338) (lf 1107993268392394820) (lf 3557105701)) (node (lf 2105521) (lf 8043708259921224646714) (lf 2105521) (lf 2105521)) (node (lf 1925315) (lf 8781388844198808289288) (lf 1925315) (lf 1925315)) (node (lf 3522871) (lf 137447141638164) (lf 3522871) (lf 3522871))) (node (node (lf 26941189349391) (lf 6420151563962208682000) (lf 26941189349391) (lf 26941189349391)) (node (lf 42336231399437) (lf 1157516373094875148) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846348531) (lf 7231862344203410636812) (lf 16846348531) (lf 16846348531)) (node (lf 3277175) (lf 9224281848650087874586) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 9740205152083657228297) (lf 3383707) (lf 9002758795676143108132) (lf 9740205152083657228297)) (node (lf 8781505959783715618958) (lf 6862891440528599253016) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929465358) (lf 141296773971982) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117027414004367540) (lf 1098955282677317644) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 114908697043081) (lf 954870333855924252) (lf 945847186716246054) (lf 114908697043081)) (node (lf 3825655849) (lf 9372080982320913285148) (lf 3825655849) (lf 3825655849)) (node (lf 118761551708356) (lf 3355787297) (lf 118761551708356) (lf 118761551708356)) (node (lf 140754468946164) (lf 9076536752677232869390) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 981886983952629915) (lf 819750800632234030) (lf 1126035154961088554) (lf 981886983952629915)) (node (lf 4228341807) (lf 9150404811357684154414) (lf 4228341807) (lf 4228341807)) (node (lf 138003407790235) (lf 141303216980076) (lf 138003407790235) (lf 138003407790235)) (node (lf 3522841) (lf 1071946878649925652) (lf 3522841) (lf 3522841))) (node (node (lf 26940786663433) (lf 954875284275494988) (lf 945866979670638666) (lf 26940786663433)) (node (lf 179225630408775) (lf 8043735291414593568844) (lf 179225630408775) (lf 179225630408775)) (node (lf 136355549610152) (lf 8781559980984648679432) (lf 136355549610152) (lf 136355549610152)) (node (lf 3457353) (lf 7453232287984164061210) (lf 3457353) (lf 3457353)))) (node (node (node (lf 614415) (lf 837759150552727568) (lf 945846087204618276) (lf 614415)) (node (lf 16174686383) (lf 9371864807339775852568) (lf 16174686383) (lf 16174686383)) (node (lf 1071970524325265550) (lf 10805411860) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1144050661371822294) (lf 7748524300655548481548) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1243039678521868309) (lf 878304192522305566) (lf 8781559997477323096102) (lf 1243039678521868309)) (node (lf 12416524441) (lf 8043591150937750011934) (lf 12416524441) (lf 12416524441)) (node (lf 14564384967) (lf 17247862826) (lf 14564384967) (lf 14564384967)) (node (lf 140204578889967) (lf 945833992576647182) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 846764701413228684) (lf 918833290969448500) (lf 1098989367538040882) (lf 846764701413228684)) (node (lf 12819226783) (lf 9297996781644673400884) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 6124949611188743929864) (lf 6376087639) (lf 6376087639)) (node (lf 3227943) (lf 134148203560980) (lf 3227943) (lf 3227943))) (node (node (lf 11879653513) (lf 963886879429279828) (lf 9224480053213180903534) (lf 11879653513)) (node (lf 13490512069) (lf 9371927891819419615318) (lf 13490512069) (lf 13490512069)) (node (lf 62129856700463) (lf 7748272099076415275020) (lf 62129856700463) (lf 62129856700463)) (node (lf 3391829) (lf 1125984577425588250) (lf 3391829) (lf 3391829)))) (node (node (node (lf 112161729937549) (lf 774708756306296856) (lf 891802893421166628) (lf 112161729937549)) (node (lf 33538661834789) (lf 9150296715071022415900) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432137) (lf 88521021685786) (lf 14027432137) (lf 14027432137)) (node (lf 136905641107641) (lf 1125976880844734476) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 117659959230610) (lf 810740302842593320) (lf 137447141163050) (lf 117659959230610)) (node (lf 94905178124558541550600218) (lf 8043735266125826129950) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973286937) (lf 1157533969039278148) (lf 5973286937) (lf 5973286937)) (node (lf 2105585) (lf 8781532962685419290638) (lf 2105585) (lf 2105585))) (node (node (lf 270367) (lf 954863187500105782) (lf 7748542345840383574084) (lf 270367)) (node (lf 1564857) (lf 9371909859828724056118) (lf 1564857) (lf 1564857)) (node (lf 729169) (lf 1107960283042840584) (lf 729169) (lf 729169)) (node (lf 3506479) (lf 108858899480596) (lf 3506479) (lf 3506479))) (node (node (lf 59926403915789) (lf 1144034163059310682) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 74769609531400) (lf 5302231115) (lf 5302231115)) (node (lf 1974385) (lf 6051225687487578062860) (lf 1974385) (lf 1974385)) (node (lf 3211631) (lf 7453376403172240179226) (lf 3211631) (lf 3211631)))) (node (node (node (lf 927837191354318991) (lf 1116982327987077144) (lf 9003083054849314373668) (lf 927837191354318991)) (node (lf 1499191) (lf 9297996768450533867548) (lf 1499191) (lf 1499191)) (node (lf 8929206034056162730178) (lf 1107975676205760545) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140204578660539) (lf 7453178238191565750286) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 50031738724379) (lf 810742501865848876) (lf 945866977925742634) (lf 50031738724379)) (node (lf 4094009373) (lf 9371765739143089799212) (lf 4094009373) (lf 4094009373)) (node (lf 67626206978123) (lf 1157562556476244038) (lf 67626206978123) (lf 67626206978123)) (node (lf 3408145) (lf 9003083042754686468110) (lf 3408145) (lf 3408145))) (node (node (lf 810742502202319010) (lf 1080966176089964602) (lf 9224444001326417690692) (lf 810742502202319010)) (node (lf 1630403) (lf 8043735281518988918842) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 8781397851398063046664) (lf 1597603) (lf 1597603)) (node (lf 3522875) (lf 1126034055449444372) (lf 3522875) (lf 3522875))) (node (node (lf 25841409253391) (lf 6862891436130552741904) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344237589254090412032012) (lf 882794047046451212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389599349) (lf 738667311950757900) (lf 8389599349) (lf 8389599349)) (node (lf 3424633) (lf 9224317877447106904090) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 110512261243017) (lf 3506559) (lf 882795691481841700) (lf 110512261243017)) (node (lf 3288719401) (lf 6198817661073102192664) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300559) (lf 1157533965415399438) (lf 114912858300559) (lf 114912858300559)) (node (lf 69827109511255) (lf 76973062111244) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7674566190327676371080) (lf 1080953531236483100) (lf 7305793449980110340134) (lf 7674566190327676371080)) (node (lf 3825639449) (lf 7600815249972386922526) (lf 3825639449) (lf 3825639449)) (node (lf 134154915848388) (lf 107762944606250) (lf 134154915848388) (lf 134154915848388)) (node (lf 140754468896956) (lf 7305658328797149446158) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 15944730714125) (lf 927837191689322542) (lf 1098986069003108402) (lf 15944730714125)) (node (lf 4228309023) (lf 9297996778346138517550) (lf 4228309023) (lf 4228309023)) (node (lf 137453651968154) (lf 137449758998636) (lf 137453651968154) (lf 137453651968154)) (node (lf 3440925) (lf 882796790993436692) (lf 3440925) (lf 3440925))) (node (node (lf 10920724719606218145800) (lf 1117004868713644108) (lf 1098989367538319434) (lf 10920724719606218145800)) (node (lf 963883583378350274) (lf 9372026965513663807564) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 137454927306954) (lf 1125974681821478920) (lf 137454927306954) (lf 137454927306954)) (node (lf 3457357) (lf 9002758790178584969242) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155085) (lf 954852740864573456) (lf 1107975676205875236) (lf 1155085)) (node (lf 11879653521) (lf 6346391615862070296604) (lf 11879653521) (lf 11879653521)) (node (lf 7583965263) (lf 738675003700289562) (lf 7583965263) (lf 7583965263)) (node (lf 1144050111280234678) (lf 9076689873965052117004) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10671562899) (lf 954852741804097566) (lf 1071947978162143270) (lf 10671562899)) (node (lf 33539064487979) (lf 7527109338470707314718) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577650899) (lf 135247849406497) (lf 16577650899) (lf 16577650899)) (node (lf 1153061709118619886) (lf 1107963581577904142) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 52231030431771) (lf 963869287243235380) (lf 1126015363751493682) (lf 52231030431771)) (node (lf 516157) (lf 9372026952319524274228) (lf 516157) (lf 516157)) (node (lf 6376054863) (lf 630578721870413832) (lf 6376054863) (lf 6376054863)) (node (lf 3424553) (lf 108856349179924) (lf 3424553) (lf 3424553))) (node (node (lf 3154485291) (lf 1117009266760155220) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125705) (lf 9372026973210245202010) (lf 119310502125705) (lf 119310502125705)) (node (lf 140203907735787) (lf 9076437672385918910476) (lf 140203907735787) (lf 140203907735787)) (node (lf 3539287) (lf 945840589646479386) (lf 3539287) (lf 3539287)))) (node (node (node (lf 25840603766799) (lf 810737553325326360) (lf 909817291930681380) (lf 25840603766799)) (node (lf 64324987412501) (lf 6862963500321660567580) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027399313) (lf 1157560354500165658) (lf 14027399313) (lf 14027399313)) (node (lf 69827377979483) (lf 9224470992137856385036) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10330573015638421438472) (lf 918826693899681832) (lf 107759387836458) (lf 10330573015638421438472)) (node (lf 137451705696443) (lf 9298140884738121613342) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885015) (lf 1157540566109143108) (lf 16711885015) (lf 16711885015)) (node (lf 3416479) (lf 7453376396575170412558) (lf 3416479) (lf 3416479))) (node (node (lf 1319071) (lf 981891933365026870) (lf 9224281871739832057924) (lf 1319071)) (node (lf 1548473) (lf 9372062982216054931510) (lf 1548473) (lf 1548473)) (node (lf 106390194915959185433296928) (lf 7453178234893030866952) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227955) (lf 111057922768916) (lf 3227955) (lf 3227955))) (node (node (lf 846773498580074636) (lf 1144046259834699888) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 129207314784459) (lf 1125988426656464904) (lf 129207314784459) (lf 129207314784459)) (node (lf 13577380161132188794928) (lf 7231817308207136849932) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3408241) (lf 9002902905366661087258) (lf 3408241) (lf 3408241)))) (node (node (node (lf 26939175854093) (lf 734173611149213724) (lf 91262820892710) (lf 26939175854093)) (node (lf 11437512784544570728498) (lf 8043699236229295472668) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 8929206034056095482002) (lf 91262283989025) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9372081034554964132026) (lf 9076491716680959082510) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6107389979) (lf 918828892922937388) (lf 1107996566926999594) (lf 6107389979)) (node (lf 12685107373) (lf 9297996777246626889772) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905947) (lf 1071967769371164705) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522833) (lf 84665750994964) (lf 3522833) (lf 3522833))) (node (node (lf 1368103) (lf 918844286085726280) (lf 7748542346939895201862) (lf 1368103)) (node (lf 46734412161093) (lf 8855419042361449857082) (lf 46734412161093) (lf 46734412161093)) (node (lf 892965) (lf 945830694041763848) (lf 892965) (lf 892965)) (node (lf 3440961) (lf 7231862351899992031258) (lf 3440961) (lf 3440961))) (node (node (lf 91277957943850287122169870) (lf 8043483056850111528976) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 909815644810723340) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121131061) (lf 747674506776330252) (lf 8121131061) (lf 8121131061)) (node (lf 3539321) (lf 1125984577426128922) (lf 3539321) (lf 3539321)))))))
set_option maxRecDepth 524288 in
private def p41101 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d842d28c05008649e453644738da21b545af86d716b61b4c5b0896512ce159c2b185d90b4e169457b8b49252e4a4494a840b007e013c0288a0b14da0574117853505f62f6c37b86df0e3a04b40979289092e132c5ab847300094a5e36886d516be158c1b8836b054e4a7494152918da21b545af8b5109a21b4c5b085f90dae2d6c2ec85a51692169c57b86c706de0d9432487f70dc21be4948928117ba282c117861b17b649fc0f452918da21b545af8b5109a21b4c5b085f90d8e19243fb86e10df21b5c5ad85d90b4a2d242d38af70ace4a5c5ed83cb08152f6e01f804f1416057494845d98da21b545af86d716b61b4c5b086c717b60f041e592970bb21f8437087f7253a4a6c5a885f909a2192294dc6d10daa2d7c5ed929d07820f2c36b8b5b252e17643f086e10e7e338494d84d91466007c573858503411e263c4878aa53b0a941538ae7003e28ca94dcbdb07820f2c36886d716b64a5c2ec87e10dc21fdc36a8b5f0d8e158c94cc649169f17d424f45d98da21b5c5ad86c70ace177c2ec8445087e11342d88b49169e282c205808b08694a5e116822f15ce007450552958da21b5c5ad86d316c20e245a485a507962f6a944c0f10da21b545af86d716b61b4c5b086c70ace158c1b88365093e04d42fa8a6d0c924a2408f87f70b4e16943708af716921be4205804f14164a4e1179291889a0222947c22f089a177a946c2f50d254a2e536805102714a2617d85350c921a4c943c7f5250b202c404528381de28ca940c56706e20dbc02780a48e2f1b9c38b527f82ea164293ecd2d197a0b34667527b996e30140e88c70a4f30dc41b28138a4ef0d941ae86db05c147e665b8d1703f2322a400c2cd23cd005600a87338e661bae40086ea8e7b1cf48fc8398a4eb12f41d2527381560012938c50508d949be368856aa4a349349284a63847205d40dd4a5f94be0bbc1758a6294bf297c17c8a76a4db48ec3bf43a586ee0e9292bc45724ad49ae1ae8152821304240025269860e499e0b08134a47b157c91e87cc8fa3157c3e8848aa4c7157c93186b0a4cb157c9059263a4621f22930c353247a1dfa40ac815102e201a92fc16106020ca41b9525d88f2146a8dec36706ae46f292dc5eb0af1496611881e4a4af0e241e8525589c61262923c37508a2491c2b583db09c60e425fccbf717f20dca929c77d06a5491e22892470ad511e623c847b0be6147a928c18f0375493e1ba838ea46748cc1a9524d82ce05a40dd524b86ea0e42924c5e90c71491e1da8430a48b0ddc00252438bde18da920c2cd049d48fe37387d4a47b191c91dc6e10fed48e62af871d10161f2a90cd219024d48de0b08051026d1f463e587a190161eda372c6e50fa2157a3a8c5310b5e07641fc87510fa61e8291ac353241648ce3bd9231902e2052917c3db0a3541be837850720cd48b64058766a45709941a9876710161df238cc7ed0e3148a616790c6a44f08e4182817517d72fb45f58372a44b08e4182922382ea077a63ec35503c131ee63d8c7d06e51da609782650e3e1fe43b452218bde15e290fc30504d948761aa835903c1486e182823906e5486639183530dca1e0a64dd0cf0af6434a64ccc9b19320dca640cc8119060dca90bc32905b948561ba8578a42715ec70f46b58d92150435a4771902e1dc2908c64b0c75483e1ea83f6873f0ddc1cf520d8d92151435a520b8d921ad2904c80b0e39481e36785dd240b0d4c3f187e50f01480e3d788058fda20123dcc8170f7148063ee87a3902e1e8a8ffc36f06ba166c10851e18be247828f9d1f3072d1e463e38790a3fb1cc439946dd8dba1cf28fdc73d073647e636e87928db31b640c351f784fa477c67a51f58dae1b542c78591074e06441cb818323e71e443e3873aa3e316648f4c6d70da217328e7c4a71a070e6c237878d8f1a200c3d646db8da61b4468186db239e19fa67ac27d049d1b6e36d8d0323d217ac67a51ef86f20ffc1c851ed98c615fc65b51eb86de0d941ff81e100b1472e3c487aa99eb333c2bd8cca8e0320043804ca184fa129c8f34b558bf617e45a9c24d23ca11b23d8c7c70f651d863ed87b08db732848f585eb0bde470c8f686db1a3605fc1ae836b052234ac36b86d50da6158c2be8ce70b1e0edc2618cf5094e2d4c2d08b548db747b40bf835d06d60a4427886d70daa1d8436d873923952d760c881848ec31b5436987610f62092c5ae846ca3db09f4695857b1a3947ae68191e98da61b441b2835d05ba19ea8f3c46f049e47963d987c70ec5478e0fe8186994317cc2888ca0a3c31b5436884bf0c6d2d76300860516b91cd60c286d98e6a1b643ae824ea3bf061c8e0875ca3bb092c3ae86d90e6a06128edc57f18e91cc64008730a3b3160c68d51d78fb61d828e9c08b00e92cb63128b2c975b188c5d64ca1a3a6328465b51d3807200f46284d038da61b442b6859d239e19f468191d3007631628e9c51b0ada474c650cca123ab15ec65e4ca18daa1b4c30984910afa32823c4c8010f11474e01e8d02a3a315f46714d038a3615b467e86d50da615ec6818613092233662be8cd8a39f0d741b282dca38b471469151cd83a631ca8e5c185032216428e4c8030f191d263f68748a38f12f423f51c58af6345a8e1cd0f0af634223a3c7472383200c39a51bf881e0e6a8dec169041d46ee224822d0bb9) (ReplayFast.packedGroup 6 0x277c1708c9381960012170c3850da21b5c4ee89df05c2001262fca950a6a02b45cf8abb01c11e7e3bf835285c31b4436a86d717860b8431180cd17710b8605382e08ed70dc41b2810302690b865ab817f0da21b5436b8bc324d628e415384d90da62f14363837106ca0d743cf81350bea2a54322853505f61fcc3fa86e90dbe1dac40482810d1e0c5432e82e117152d5e36b86d113ba277c36a8bc3000a029c5ab8ae3019603341c28bb90c7a188c62f8c9319a61b6c93b8d31059e2e2a5abc6d10dae277c4ee800524d628e43cf85f50daa2f0c15384d90d8e4a5c36f8b56a52f1b4c36886d7178a0d944ef89dd000a029c1b88135152a0bec29a926b14721e7c2fa80a902b600fc363871d101204b434780f50cba14745df479f8da61b4436b8bc50daa2f0c2b1837106d60d9405480a704de126409a8b3f17621e7c2fd8c3ca52b0dac1b28274a4db49b41a9529182b60394044928d8e221fe437c528b8a162efa935d2890edf1b5c36886d3178a1b545e186c7017e49ac06180c10152029c5718a9517720e1431e84cb0c460a6c18f8c5f1a22334c07a80f316aa2e2c32292770ffe0a04373876ea5131b5c36889dd13be0012941c1fb191d4a0640b876aa4d70dc41b280a70269322e91c812c97b70a9c32280e5179b1ff45d0c7d30e292e7e17d812e973b17ec9464b6d8abe021437187ce96c32cec3e446fb8e221fe43e646e38dc61bea5afc7dd1677205c39245fd8da61b4468d86d5178e17f45d94b3181ca2aec09747eb90061faa584c1a302f52bde36a86d30da217a431b86390c2a128413b825115a711ac8f2824a95071b54368836b06ba0a442f484c10c6d28de0da817a94671b5436985750c291d9e6778d09094e34723a6c6d70da61b443a687671789283e6658d1d06d60d74598417b82ce05ea4d2cce907da34123b4c55f0c9248ec3e647678b522c4a3a6c6d70da21d323a7c6d70daa165a3a6c5a50b5e2c423a5c6d70daa159c2b183d10b1d050e36b86d1173e1b4c5d185a11996050c63886d10e962cec12d8c388e970dac1b2826a8dc30f2c1c642c78dae1b540d5859084cb1b9c37f41d986de050c36886d317461b5c5cf836503d22c242d3927a82872d3c36a86d70b1e28cc01f816b0da21b4c5d186d7173e050c003801d141e0574117844d01121bdc36f874d04ca2cec0ba8b090b4e0be40ec42658da2050c00f8a37003a283c36a8ba10da62e8c2fd826482871b4436a8ba10da62e8c1b58365028617d42fd826f1675050e519803f02d61b543688ba10da62e8c2b1837106d60b1c50781431506016429a82fb02ea2cec15086e1015a2bda370c1590ed1050e2b3836f06e2028c02e8a33007e05ac36886d317461b5c5cf86c706ca012c58482290b4e0be45e681d90e961d3c37486e30e4a203c09a869301e2152c0a1814b15a50b1e519807b058e05d402b42c78da2158c1b8836b16762bdc132c6d50da22e8415086d317460bd436b8b9f045e05740b586c706e20d9426c8265015a2a0c09a8b5f0dbe1d9c4048263058e0d4c3bf86e10fee1922163c6d10da62e8c36389a515a604140838b6d173a0b1c293868e934b1b444d289a3063204245b64b5f8daa1b445d082a116b71b1c5abc7f50c91099636a86d11742136415086d317460bd40ae816b04ca1d9c36f870f01c12d462b3837106de00740524a338da20dc41b28b4f146604e45414b4f8dae1b542c84af781de28da519c6d115ee2cec3698ba30dae2e7c2b3837106de05d40da8b09014a28cc5074b498dae1b540d2859095ef1b543688ba10da62e8c36b836b06ba09442fd8af71a36185466585e90b2234740d28b3195ce322a57bc6d10da62e8c36b85a1173d2b9e148827d07092aee38e880b0e1d29b637187e294d70dac1b285f504e928ce08e81c70b4e010402d8c0494171b5c36a8591003e163a4b3c7fb0f2f1f943cb479f816202bc535474582d609d22ecc6e70e8911ce0548004870b0e141c8c6d70daa163a1c2c6d10dae2d6c3698b6112ce28cc5a485a508e62d441c8838519c111ce536837d0da21b5c5ad8a33169211143698b610b4a14c436a8b5f0d8e0dac1b28473007e0fe43ce879f0dbe1b8c3ef880f0bbe0d1c114822d0d262bdc57385f50bf62cc40ba827488e71b445198b4908e6001c2b3837106de02942ec8a0a94db11cc00385630ace0f441b8836b01de125c05484bd01ad28ce5198a6d1a362aec36886d50da6158c5a886130bd217b468e8d09169e33841db8cef0986129c5ab4b4f890a30e255dca3314da346c23980070da225944b385670ac60e2492b8403092e17b42bc83dd24e929b636886d516be1b4c5b085630bea17e45a88389093d28ce23980070da21b5c5ad86d316c2159c2b185a7252e2bdc9408a0b1466102c01f805114da2f6c5a8926b169e2aea935c473000e1b4436a8b5f0ac60dc41b584d925052aee36986d116c20bec29a86d716b61134117815d0daa2d7c363837115752f6e36986d116c20bec29a86d716b61134117815d0daa2d7c36383710bf2134455dc6490fea1fdc36f86e10e3a1be43e6812d010a157c078813d00ba49ac55d4a338da21b5c5ad86d316c2169c57b929708e6001c36a8b5f0d8e158c1b8836b06ca0df41c48b510bf2134429686490fea1b7c3db848b01de28cc057928a8bb31b4436b8b5b0da6)) (q (ReplayFast.packedGroup 6 0x10d45d74a9587ee1b4c368856306fa12243fb42178ace0dbc1ae821694730fdc36986d10daa2f1c2b1836b06ca09d424f8b410c022eca3fbc49f1765085e21a82170da61b445d7807f165e16dc36986d1175e1b5c59785d300c630a23a8c7e70e3b1f4c37e44fd845e113404243f78bea1b4c36886d5178e1b5c363837106ca0fdc1c8871d02722a5c3a88a3b054e136432487f70ff21be427e8b510b2113f60ac800700fe1b4c368836f06ca284c010822f089a06d427e475194160fda38ec3f70da61b4438e8a0b14751c7601f83f7000e17d436986d10daa2f1c03f86c702b60a9c26c86490fee1fe437c871d2526284a38ec6d507ee0e4436b801d0b2113f6044804103d22c4a1fbc5f50da61b4436a8bc70d8e0dc42b1836b01de28ec4ef83f70da21b4c51d89e513ce0dc42b18365252e04d454b80af0ea22eca1fbc6d30da21b545e3837106d6158c0778a3b09b20a9c2fa86c70c921ff43e9871502b6038c1c887f70ff21f343fa880b0f3a159c1b7836506fa4a6c51c838917460fdc09c80a5152e284c374800900862d04576871d0e990fde03f84450da61b444f289e70d8e0dc41b2803f252e04d454b85330abe0fdc1e9851b178213f42808c5494731b4c36889e70d8e17d41b8836b0ac603bc51d86d5178e277c1b28bb3015e2a5c51c8134952714949074a7987ea102c5d14a6b854a0a9c576801f1475296e29a8b9f10121a4a51cc0a714651d363a68142946700141b5836502ce09ac5194a118bd22bdc240861293bf056c15384d901c22f34324480990221c8e3e987228f6f17a42bc42e185c22a4c53c80fd14b50b861708acf01ea2e123bec3770af11dbe1c4840a8e5f0ddc05485ed238d1b9e373872e8e9f48142ef42e181ee03cc570407f8dae1b441b8836505c201fc09c8a948e9b1d34602471d86de0d94911459782b2165a36fc4d102b20a9c057859781ca2aec09541d986ca0d7416f408185f614d434792870c8901fe36b86d113ba277c0ec80050da61b4436b8bc500fe1b7c38e808106d60d943b78a3904d64a8459f41d983b21b4436b82e106ca0dbc04081e9162207540eb8c6283b31b4436b808100fe1b7c40486d3178a0bec29a86d517861b1c5ce869314d62cfa040c1d900fe1b7c3db86d30da21b5c5e2853505c227744ef86d51786159c040840b06fa0e245d885f909a2165c2454081810201fc36f874f0da21b5c4ee89df0ac61d462398496810302041e581d88e9f050c40486d30da21b5c5e282fb0a6a1b545e186c7176217e426886930e9e1edc38e853502b22e7c1fa848a8e9f1b5c36889dd13be165e0578a390ede00120ecc081036a1d3a040c6d70da201fc36f859717621c740ec80810da21b5c1b8836b0ac603bc51c80ad167e159c1b782e1014a28445c9874f0efa05d40208b1083b31b4436b856706de0dc417080a514221b4c5e2853502b22e7c02181d908160e245c986d10dae159c1b7837105c20294508856306d603bc5ea800b1471165e36886d70ace0dbc1b882e1014a28443db871d0da62f1429a81590daa2f0c2fc84d10ea22e7c245804306fa165a3a8c6d70da2158c1b8836b015e1d423bec6d10dae159c1b7837105c20294508856306d62f4c005875181de28e2040cb490da21b5c2b3836f06e20b840528a1100fe1b7c3ce871d0da62f1417d853502b202041be83890286010c223812d17de0fdc07886db07a6302428f928a81032d242b3856301020f422cbc40b03b102062b1837106d603bc24b849f015212f454180d680ff1b4c36886d7178a0bec0ac82e10daa2f0c36385670ac60dc41b7870f0fea01fc59f80811472136415380e301c2001c05780a517622844004800b15d62e4c2cb816b02ea2c440209299044e0df41c48143088e1d422cbc6c706d60d945ab408185c21b4436a86d70ace0dc41b780811422029400c801b0b2d020636886d50dae2f0c0408bb915c60a943be8aea95c71b4436b807f167e02045dc87f515c52d5e13a85f50c912b8e1b586d10daa1b5c5e184cb13ba277c3638365000a2d5c13785f50c891df61b8836b0ac603bc36886d50dae2f0c26587cb0da62f1429a815913ba277c363801f1726112c2af854315c602fc002408181864a2203fc77d0e4e1c3c36986d10dae2f1417d815905c21b545e186c70ace0dc41b782a10dd228e45ad854d09962ee406380c915c60e1418f8353029201740508a1101021b5c368834300fe05240638ae281031b4436b86d517862d6c26a8b9309962ee42a6870f0dd228e4150877d0e4e1b4c5e282fb02b20b8436380c701922b8c1c2831f06a60524115808115d6007c5e94b5b8da21b5c36a8bc305421b4c5e285fb16b52d5e36886d50dae2f0c06180c11772188c1c246e98542056426c80ad01c10b8636986d10dae2f1436a8bc3007e49ac51c815b09b20a9c5ab8b3f18be1b4436b82e115c649ac51c815b13ba277c1b88365026a03c408492a3000a2e2c403810b06321ba45df87250a7a0512951c6d30da21b5c5e286d517862d5c59f85fb05ea27744ef86c7021200145c5810b177e149c331868ea543056c29a80ad173d1d063f28740a53f033c1d24b3182b62cc25abcb57253b0dac1b28b4904d5492636a86d124914a6e36a86d3092217b43095297814e00123bfc35301c61dfc388c7f90e210b8636b86d113ba) (q (ReplayFast.packedGroup 6 0x1b4428b85ef0cf12e568e4875c972718145dd4b91857a1b625c5c27709422c425c2c50908dd2d368e68cb8870b1b543688b4d175a0e125a6c61f0c4a2d323dec7a90fca1ef25bec6d30da2144433c47ef8736189c3c787db0fdd2de628b86da967f2cfc5d34b7196e234925baccf716ea34c25accb7916b233ca5bdcb7b03ee07f465c4b7ba506320a5bcc413082a33b25bac4a71a252dc667984a71a152d662088d0095d72bac5728b5896cf14245c24b598da60e14575866116b12d8636b86d300fe2ef43308b7e96b747cc0c34aed8da61b445768ae516fa197c5bd47d98fda1f625abc507239d2d463518b4f80b62d2e2d0807e95db1b4c3688aed16f12d062bd8d0e967f2d2c3108ba4965f18848f34b2d8cd6480c2374b29814e052c06d4b25814e052c08d4b23952a1b5c3688b710b6a2dd23d9c7c70f6611ba573ccc106de0d741b5836519022b9c64c4b17963a19845944b158d4616f2509c6d50da2284c58b86210c3e2c5258bc6d10daa284c1c2862316492c4e0a580788faf200c3eb4b11a3f6061a586cc8904fa332257bcd2b1a224a6c6744aed976a19845db4aeb8da60e145a1865f16892b96332866300b52b8e5708bab0cc22ea2570c6d30da22dbc5ba865f16e52b3e369814316d6197c5b34a9795f619845864a958b7216dc03f4a7980c2018c5564a6b82b202bc15180e49477002c11380412521181e3038578947308ec0504a13962e2cb459147478e8e07124f3c4610486028a3fbc30f0d391f8e22b856a8bbb1b3c2ee479988be028234dc6110d351dae36982b50c1a196a09cc16102711d3611d81e48e4b0bec34846fb89ba11442b545578b0e162401244458abe2d840a443f782b20bb407b812a86e31334070421782b20bdc020812e826b09741308f3e82170a9c26c81098abe1bec070405b8f32016c02e86d30da227944f3807f06e20d9410b800701160014509844502ba08bc2268087152e1bd409a81090ed6042c40b80f117222b945e08725063214f40a3421787ee0dac1b286d10da6158c10b849f17661b545e3874d0da21b4c1b8836b0ac603bc51d83f7042e127c5d989e513ce0d9461e80af0aae2a5a3ccc6d30da249e42228a968e7b17bc33d4445842e0fdc36986d10ac60dac1b2849f176611140598798888b1b4c36883f70ac6085c24f8bb30daa2f1c1b583650e9a30f210bc6d30da227944f3821700090e4639e8184842f0e441fb86d30da21b545e3836b06ca30f410b87e287231b4c36883710ac60dac1c883cb01de28ec10b8bb3015e111454b421787ee158c054849880b7085c02d839107820edc1fb86d30da20dc42b1836b06ca09d40778a39093e2d0451d8c3d01622eca38ac3b707211bf615281a0842f016c36986d10daa1b5c1b8856706de085c50980a30782163a10bc05b042e0f0410b807b036a009210bc05b07ee1b4c36886d5178e158c1b58365042e00fc37e8b950e2a30f41db849f0fc72ecc3a6c6010f311c5636986d1007e1bf45ca837106d6158c0778a3b00b60fdc2228a97015e2ecc1db849e8dfb1b44369837106d6158c0778a3b07ee1b545e3807f00161c545ee8a9517a9085e36886d306e20dac2b180ef147605ac1fb836502721bf454b80af015a2ecc5a0849f042e01045898175169d085e1be86d30da21b545e3807f06d60d745e9871500122e545768389244e1d3202dc3f70da61b441b885670ac60dbc1b58365042e028c509805b01de04e451d8a970dfa02b43ccc26f16811bf65f28bd500fa302a02dc6d30da227944f3837106ba016c572929702a517f61ff805480b71b4c36885fd152e00fc2b3836f06e2085c0518a130daa2f1c03f856306d603bc51d86fd06fa1c545ca879900122bb402d8c0b1866017c0308baf23ea10c46168b4923d51e6610b86d10da6159c1b783710146284c2fe8a970dfa158c03f86d5178e00fc1b580ef14760df438a8b950dae2f5402d85908e2b1364226822f02ba002c04483b10dff1bfc3c387988dfb1b44369837106d6158c0778a3b07ee159c1e8849f172a2ecc00580af17a917f636886d306e227944f383650aaf4a5c09a444587ee1b4c36889e513ce0dc42b1836b06ca03bc09a8a3b000a02ac92a826f176602c45a0405b87ee1b4c368836b06ca2a5c05780ad17662d041c4827502ea016a10bc6d30da21b545e3839114d60e4457083cb088a1b4436985571426057400382170fa61bf404380890e2a1f8c3f287fb0daa2f1c36385fd15da007c0da8a3b09b228e43244715807e01fc36986d10d8e159c2ee85df159e29e466b45fd83222d3a10bc6d10da6155c50983910796111457080070daa2f1c03f86c70e861f9c2ee85b1042e05fc0d58aed054a067a2abc39107962b8400383f70da61b4436a8bc706e2159c1b780a1003a006c01f8aed14760a940ad84d90aae1fdc5d985fd1626012c54b80af0aaa0394179871516821f4c94a874302d606822fec6d10da62e8c1fb807f0b5217f23fbc3f70ac6127a2abc6d30da21b545e384d9007e0fdc2b1804f009a2c4c54b82f70fee1556057852f1661111600383f70da61b4436a8bc700fe0dc42b3856306de155c2aa844d088a284c5d180a1003a006c027804d007e2bb451d8b13152e0a9417b8b31015e1fda570c07f0da61b44116822f15da00745094acf8da61b442b385b1082a) (ReplayFast.packedGroup 6 0x12841cc4beda4f64c7c63181d517d94c7e0e981d717e94c7609c8112a6371a8c6914c8b82b20bdc0238c8aa6330514373855ea62f09f45885315834605e266bd1f519d90b1e1638cd723ea3212989c4710a314b260c892c89983330465c4b3f967e33b25d1c6d70da20dbc1ae8211041e10ac2e6473d86ca0d7439e8ba305b92df62f98b7ca6231b5c36884270b994c3e0fe8182a61b24bc2d98928962f1b5c3698b16964f1b4c5b085b5164e2c6a985d2850f914c265dd875109f92c9e2da8b2698eb2d2463a4b278cc22c9a983c71519d534c664a8d3104fa335258ec3db0a312c6658c86d70da22c7459053059a221a8c6894cc199861a8c6604b1d8b662c72981ccc10d462d2457352ff96b24bfa60fc413081e307a980c36f06d60d941ae92fd007a305c64092ff96f647d297ec03d194d4bee536881c8f3b0af433e43f98f3a0fe297cc7a910394bde2e586c4869705743e687cb0dc61c44043834b01c94bd611b85e6a5e70cdc0a94c1d803e0adc0774c1b983630742b552f18be61454055847ca5df0cc4976c2ad05214bae11a80a4a5d319043134b95972a092a973c0db01a64b9627080eea5c71a3c9429252a5c309dc0c652df80c6021a96ec32d05b94b6e2cc8578a5b31454055928a987b071c61e52d785fa0b72939c37b24e5300e182823106e530066018c0106e54b5620c92d3a4021772968c5eb0c221a02967c27d04954b362418f26a59708f42f352c984a205ea963d23b0c912e9e8e48ba6a58b129c1cc52c38af64592960c45307414afe0d2818aa46748cc35952bd8ba2090c03a41b383664aee133817aa573116c51c52b7894211aa95ac3cb249d4ace341867906061a7a958c3090d3d4abe157865aa54f4a9c02a52ad88424aae1dc83a0a55315f482352a786160782952c491249d4a8e2c9858f0572196a3cbc3b10f2e1f3294cc3a707194a560008578a527428c0fb8ed2a51f1244925528b8be611fa944c08d00a54a1e0d4818aa50707546f6527983520a0c0c6526b8262044a92bd1c9237d48fe22c85e6a46f163c913c4530bcd488e2bd8e94a43716645d55219834e062a907c57d2095481611a8210a3e70ecc1d0467f876e0e8233ec67f0ada19f28f5c72d06a547362be8e88a38f48ec40d51bb8e5a1dd279fc7a90f9933ee1db83a299e7493c26d856a9993137c32d4c998afa402a647c29119130ab406a4c8388d6317e1d38481249d31560458024987b06440bc4c33834605da616c2db17a9302e1c6924b074e1204604c39917df1e342354be5890211aa5eec14b00e12f6e53685dc85b70b6416d4bd58bd6166434186810d761a541b94bd3849602c42354bc788b6028a16dc2db06e52f16187813897871fd4942868e9783082c0c54bbf861a1a7a5cfc48704be2b4a5cec6e5103d29ae1bb8a5b82ce4a5a51dc16724b5277e1bb9296902f141c237480b88220e6a401c5db14da1f323fcc62908de1a8427886828fdb056490c47e5889628ea040c6cb0101042e0ad810a8fb7056452d47d58d9a2f6a23cc37b08f1155626985548dbf14bc36f47d389a629aa3e7c6cd13bd0dc60ad83708e4b1b2c39247c78d9a2e723c3c159173d1de6158921a8c931b3432446478d9a191a321c6cd0c8504b60ac812c82570564095412782b2049a094c159025104be0ac812e8d631b2435846b38d921aca356c6c90d591abe36486ae8107057404146458d9a1912346c6cb0d1902260ae8088810b057404245df8d9e177a072c15b01c9037e0ad80de81c3056c07040e382b6038a347c6cb0d1d1a4e36586928d231b2c34845db8d9e176a3bbc7870eed1d663c387588e5b1f4c39647658ef21d92385c7790e151c263e387088f531f943d447558fca1d523ddc7f90f751e563fc87948f87202c3e1479d90161e723b9c80b0ee51f0640b87c08e0f1f6c38346f38fda1bca376c8030dd9157e3ea855e8f9b1f3c2af47cb8f9a157a3e4c7cb0abd1e0e3e4855e86a71e0c1a947818f020d4a5dec375000905160ab8144828f055c0a3414182ae0502043c15d010d05260ab8148974716745d1469b8da61a6a3fbc6d30fed28e60b28a388f3305943cc44fd82ba13f21fbc52907ed2eee367928e9773138c92b4a638562298a052c1650149027e0b2809e813b059404e40a382ca028a1c6c375071902860b280a082670584099413782c204da1f2c37907c9179e36b85e688f70dec23d447786f611da5dbc6cf23750e2e1ba838a87470ddc1d143a186ee0e8223ec37b08f911fe1bd847e87d30de41f440ef82c603ba0c5c16903150f8e1bc83e287cf0de41f3469f8da61a7a0c6c1690319063e0b4818e8d8b1b44362465b8daa196a0bcc16702f105de0b3817682fb059c0be415382be054a361c6d10d851b0636886c08d7f1b4435f469d8da61a7234cc6d30d311a5e369869693cf05944f346e186ea1b825dac30b246d1cfe3fc873e8f0b0d4c2af923f0f092ece2bf91968ef71dec1a94bb186a61e1c3c24baf829601ca54ac42d07491d2e04580568433129c2828d028427084c1ac8218858f0b1c3a54385870a2a545094bad8bda15e25d2cba5191d1d4e40b875297570dd492d4ba9831216425d3c3a707312cfe68284a719f52b8e2f98578870b0e1436a86d1167d1cf636986d10e792b865708ae50da61b445714ba5999a09f46924ba38da6)))) (q (q (ReplayFast.packedGroup 6 0xb7c36a86d30da22b9c31c8d1d0d46016c5c785f7154e346a573c6d70daa2ea20e6c0cf0ace32dc163837906ca0d7466582df059a0734570c1690009168e58f8b210cbe2c6a0e6cd17058e0de436986d106de0d7410891f91642246458f865f0af20f8459340cf819e159c16383790da61b441b7836506ba0b7c0e685a30af2059c0f088fb1226198448845a38ace033c1b2835d05be073416386d70daa1b4c1b7859b199a32e416685a30d0e348c30a8ae115fa2b9693f81e095c316842d1c0cf058e166c65c8567199a0b341b2835d05be0734369836f15fe07943698567059a1b5c5c485a3058e166c1ff91d08db74bec2ee41cd858e1b5c3698ae50b361b6c6668cb9059a07345738b891a520f741ef8ae1170614e45a486d30dae2e2421f82c70b360f4c8ff8b1f16f64b4c20b4ae7858e1b5c2d385af00fe2da432f83df16c12b9616383790dae1b442bc816702d22e8c2e78b4c819f159c16383790dae1b4c1b7836506ba033c5728ae70af2059c0f082df11f625dc2d3897a95cf159c0678ae70cbe2d2a573c05b0ace033c57282c70dae1b4c1b2835d05be2e242d98b7307ba168e2d18b6a8287159c02d86a31692050a1c2c2df1711050e2bf8c78819f15ec2b386d50da61b4406786371606184c30a848104a22b9c0a18cd3059a2d4c2be8af682871b4436a86370b620b1c1bc836f06d60d74351807f00b6050c2d38b05052208441c283dd07b6275c2bc4b05858e0de4368836f06ca05a42bc83df18422c3a573c5b10ace0b1c1bc86d106de0d94660807f00b6050c57385a702d24c0c2bc81e107be2c3a067c0cf0afa2d3c2b385630d462bdc67484650e2a130a581c56716a234aa067c4a10ace1b54368863904ee033c65e8ccf100247846874a338afe31d2067c6d50da218e406782c706f228ca575cb1700fd2a9e94e86148db70b1c2cd8b4c8acf3484575856719ee348436b86d506de0dac1b2835d0b1e0e9c2be857f19d631ec94d86db1a26335439d8a0b0f222dd41cc472f87fe1b8236dc6d50dae16440c88b49192a061413b92491a61159e690857d260d0b1e39786db167e0dbc1b28567058e059c58381e1160a01645f688ff07e22a9a163cb47248a0b1a553caa7167d159e16385671605305e47888ed0b4e23425a3c6d30da20d941ae80a9014e2d1a5fcc549064e498a5fac3270d6528c62be8a3096b348c43594aa7807a2fd2552c0ab0a2a045251fca3f154e03dc5524b4785ba146c33e4b0d88e2146a583c6d30da215c42ba8678960b1b4c368836506ba15c42ba867b021a0b72397c72f167e00f46614b038e2a100a580c5710aea19e4088867a95df022c0114aeb8af634b2567c12d09fa2a0e371872094232d246384143a64e050a397c2c70e5e1b6c38a8a110afe319a397c6db0e5e15f41638715146315ec6734a118afa1b6a504c2a709b2191c4d2c5dd14da1fea397c6db058e1b5c36a858f07820dbc1b58591249a19744d2872f24e6147a4d2c2c716922a0c92485670e2a100c32e8b3f0da614644d28505141234440a18b0d0cbe2d1a4d2c2c716922a0c92485670e2a100c59f8a11159e2bac1f689a5190a09f46624a118cba076236dc6db167d282e36a86d31421282668483ed19bd1b6e01e8cb6858f2cfc36d82c7190e00f401d8c468db732040bf8b3f0dae1b442b3836f06ba10c410785d316b24c02163c36506de0784640817f167e1b5c36a856706d6017416385910b1e307c0dd80070796100c3a58bf917da2bbc50481431606088c2da844d0d8f17743a88086858f32040f586c702fe1b5c36a836f06d616442c791f5037631ac1e58585058d1b1e36d86c703b2282a363c6d1190205fc1b7835d04221b5c20685cd0ae21b6c640927324ee147c3634a0b8db61464363c36506de0784640817f167e1b5c36a86d30d8e159c1b585910b1e307c0dd8a0b0796100c3a58bf917da28245188b0102862be45828b0716060574220822f09b20a9c29c852706360bbc3c246db99022cfc36b86d10db647c42cc85cf03d610348fa92fc8db7305c36d8c8102fe159c1b7835d085e084403a8c1f8dae1b541b7836b0b22163c00e81ba982f32040bf8b3f0ace10c48f8803d194e4bfc60b4b59967e307c5ac8c288db7320436d8c8782ce1b5c36a85670ac616442c781b507a20dd494b4c81967e0dbc1b5836506ba321c01e8c80990f2cfc5a4803d23d931b62508c5184ee0e42610cb4903c12cfe59f8b4918da15fc67e4b3f99b231440f58c21190e1b5c36a836f06ba33b410885910b1e47d40c883a7081a060c8f4873b0ada15c42cc879107324c7c2508b3f015211fc9958baf0a3d314664386d70daa1b446288cd919da32b40fc85910b1e34040c883a70b9e174c2b6840d072e1e4c36e818504ee18e4682827d198d31466568c2119ae2c4c01c8c50a657159c2b1801d177a0f4266cccd919f9335e66b8cfd0ace10bc66cc71519b1335e6108c870dae1b442e9842d081a335a610cc21006a32b2602cb8301e62a425cdc4bd08fd2b3e3698143173619845674bf986de0dac1b2835d180a0fc45fc83ed180b33841f78c048dff1bfc1d753299a3a074c63c532780fe169402d53258d462cb2991c51307cd2c665918b18a6430ffc1f24d298b52169c5b54b7183c2014a576c56309862dc45768d28a63f1b54368863724f7) (q (ReplayFast.packedGroup 6 0xac41384ba5866e17143624ba3854e1364071928d010d2e4e1bd837706f210c42b084c297230dec1bb8b8f89ba130a5c6c05f064605225c4c57304d21854186817c970f0ddc1bc845108612df6153864496f70cb40a94b7989c6136c1d141dd83b607741384b75866a18d4362469b86121a6a5b9c42907c9174e1d285d10ba616643b64b6b8b3610ac1f24b678512063a5b0c45f0b252d560d192bf02f64c5402dc18d06620aa402d4b4f969e2d54209841522492d5689a841122552d4619d8152969f3b2c761840f1d892d3611a806d01412d2e33b86c096930ce497b4b478cfa1a0c2f5869e968b0cd43604b4196820f921c7c27309ba136c1c74b41a4960e34271845104e52cfe1d08b0307492ce6985868e966b06c40bd4b2f8416063a593c179060a05ea591c50508dd2c862278432963f0c1c02c4b19803203ba58bc2b701a52c3e288928a960f1184582c2430bcd2c0e26e836495ff0ed41394afd84720bfc138470b8e161ed257bc16502c6068c0104aed85be044a575c4db04e52b9e35b8636954f022c3a5805514ef0c2c9334a338c624aba3bcc5a70ef128c62cc925a8ab7154c2ac855b0cc20c6c9714a13815212fc2f8847a833b17645d8827b033928460568370941f0c5414a92528fc714d402385af025a2024348479d854217ec32247798452176a3b6c3350c6a1b023b3c30d0d391cf627682bb01dd1c5612180a48df7137427580d68daf17042f346d58bce1b4e34e85990da3496c34f46a981de1b8424f46a789820e92343cabb01c1182630483090af2166434e4603878e16522b5c51107cd159e02c80550476028a0d4c1a9050a063202dc05b1805158e02d8c2c86e7016c5ea436b80b633ca16dc05b05b50d9602d87e286bb016c37d42e580b6491a171c05b0ef10b1e02d925e84e7016c2b5427180b60dca0e6c2cd05a23bfa0a1c2e306aa0b92067c27306be09c202dc05b019e17ac1ae836523b6016c06785eb06ca333c163859d0e7a34ac0a18d23039a1b4c3688b4919222de40fc827d172219f21b2c57b06bb050c02d80cf0bd60b1c2ce873d16fa158c1b5835d1a3a346c1b28c710b0233845a4871523f22e8c14884c314250d9602d80cf0bd647620a1c05b23e21034163859d16fa158c39e931109860d9406785eb0da61b442b38cef19961d9c68d839b1a061e3c278879d0285159e163805b0b3a1b5c36885cf1746033c2f5857b14650d9602d80cf0bd60b1c2ce8b7d2385073602d8cb7019e17ac8ea41438daa1b4c8eb8761049a11ac3008b92819f0b1c02d859d0da61b441b2835d0cf219ec28b82dc80b7050c2bf81cd058e033c2b686d70da2016c2e78ba31692318a0e6c143058e033c2b686d70da2016c2e78ba323d210ac01a857f169230420a1c0cf0ada016c16391e9085632dc01a8c2280ff013c012405b8286016c03f85a106ca0d7406782df02861a1c2328ccb039a029c1638575070b0de4002436f89e210341f441438ace033c36b86d306de0d941ae81430bd20b7c1c286a7196e332c68d82cd0c062e242da8b1f0b06284410846038d4e32dc2b380cf0286332c16686870bd2346c1b2835d05be1b541b5865f16aa180c1378b348d4f033c0a1836506ba0b7c2f485670d521a9c33082c70dae0dbc1b28a310b5a16ac57e8b6907fe0792354c5a10d4f033c0a186a70bd215ec93e46a78ace0e1435486a706ca0d740a182df0dae1b54369836f171216d42d98b1f16e6084410a817f00ba01bc5668ba90da61b545c6861d168a0a6c14081490e5a1db21c2c0cf028617a48e24143828634941c286210c3e283c68b868708ca159c1b2835d05be2a9c8f384f10afa2bb438a8ce2870b283c1c281431a2e1b54369836506ba0b7c2d08b8c941f159c0a18a0f19810e160a18cc10ace0e14507c2cd19990e160a18d250d0e159c36b86d506ca0d741c2865f05be2a9c5c3861f165d0e1636b86d306ca0d741c241439982159c16386d706ca0d743518d1d05be2a9c16681430cbe16845b08a0f16460f6c2d58b68941f159c0a186a31a3a16b41b7835d0ace33043518d1d154e0b340a185a106ca0b7c57582110dae308457e41439982159c3518aa7059a0d941ae82df1a3a1b5c369836f171216d40a18211163d1a1e0678567141e29dc2f685f115ce1a1c68b86a31a392b9e98d8d2a8d0f283c0678a770be233042b38aa7059a1a1c5734aa7954e3332573c36506ba033c53b82df0be2283c36b86d306de0dac5c48ae7169208441488b1f168a16d45d24ae786ca0d740678a7705be283c2f88cc10ace1b4c1b781e115fe074c99486a318e529de50780cf1a122b9c53b4a0f819e159c02d8a0f0bd217c468786871a11283e02d807f141e16846844a0f80b6033c2b386d50da20dac1b2835d0bda0b7c5a78cb71996346c50782cd16922e3c13685fb16712b9e2f48b40954f1a8c6694a77a60a342a505cc0515bd076607a8a76839b159c62c82cf154d033e16383790dae1b44067859b0b9e15e40b48ba2819f033c65b8567039a076466582cd1416029c0548aa798b2159c3688d090a3a2d9a505c0cf196e159c68b81cd19961b5436886a31a3a18dc31c84a104ee00e462c80ab1a1230e45058b9f1a35071661e81c4839b07340678d17196e159c1b7836506ba332c16f82cd163208440678cb70ace332c166836506ba) (ReplayFast.packedGroup 6 0x19f44fb8227044208bc5308a67151a171496549f789b20a9c365816106d205541b18bb10ffe19242fa85fb04de29a2345c16102be09fc1ad8d1f13ee1b04170815f02c2294c2a486cb02ca27fc0aa8a17151a08bc2268bb10f0a1ffc3458648942f057c0b08a530a921b2c0b289ff02aa15a41b685e70b621acc40d881f104248ec5d8864904421a2c53386e50b8e110454249f78d9605840b289ff04fe057c0aa85690c3a191c3f987ff24622ec41138221045e29845338a8d259617142d886af05c10d2e3428a0b069619f413f816102ca27fc4fb8bdf0016002453d858d14b927de0b2816313ee163401049f782ca058c011434b8d0a15941b4835b06961b14360865b0b3217ac340434b82be058c4fb427f82be0d6c0b1865d06961b0413f89f78c5e18b406c45038f960b263dd84a884ff0d2c1b1865d0d3a057c0b0827f059203f407b866314b10b2632e835b0d821874361816502c2168c164850301ea27dc226844114e6170c53742c9859213ea344c16502be28141178ac88b47057c0b08acb01ea29d20ecc15f02c20762281c16502be281422684411592170c56044fb82be05840b18a1701ea289a164c50309f605542fb42c589fa047c070427f8cba0d6c1a586c10c3a1b0c1b1869d02be05842d182cf058a0b24344827f151e03cc56e427f941618740b2815502c21b3415384d90c8e1fcc3fd87ff250229b45d88a290bee2a5c07985470a8627fc5428a8b04fe08842e5863514c92a5e2d8816502be281c5ea822115b617145564a298b6205940af8a2901e6281c5ea844115b6170c56a4a298b6205940b089ff17aa110454685c315091a2616883630cba1a740af8161143a2a443448cb4943b03cc29a8ade9417057c0b08163145203cc50e45f78d9a0a9c26c923c8b4716c40b2815f02aa05840b18ac7141a2e0c5388a3517021b2c29a82a709b2191c3fd87fd14da2f545bf85c316de151c22086e486970d8c32e869d02ca057c0aa81610ad2058c17086c91416327c5638a0d170629c451a85490a6a32c42fb8227045e08ac1108a9716fe2ba42d192cb0b12162c2e38b8116ca2dbc26c800b089601843e6834b0dc6047c04145f782c229c41b1865d0d3a2e0c29a82fb02be2b1c2a4832702c628d40b28a0d0d92055465b8bb10ffe32e45bf85f71702161c5b2844b09ae1e122fbc3630cba1a745c18163146a13642fb8648997305545d887e902ca2f545064cb782be2b1c2a48163146a059450686c902aa0a8c1538ae9170216245bf844d0b1a17745b287e709ae1b92658c3630cba1a740af816105c2282c64f8a7117060bec5638549064e059450686c90ad20db42d885e716fe16d4117844d0b46058c51a8165141a057c563815506da0d6c108821500ba329c5a1818915d200241518cad810e32ae3718780994f0a64652d1eb0291282e0af81610cca19845054c9f82be058432f81d983b22b3264ac3ff26420f9c5b982e5071932466488f19090a4132648c483090e3c32643c2b3190b139c0774c7799a2097463b4c81820e04da63dc6c114621b1263cc027014531d6028813898e708ec0524493892609ca638c28f165d31ae1d184510749319e182826a98c70c3411881de98930f9c22783e89873078c47f438fa49e115c1c74c078ada11fa5ffc3ff07c52ff62ce92b297e7113c2f9928b15d611f25f0c48d249d2dc6242846c95db166c1f4466988da480c3344a5b95da11945b8851b17fe296c5f04beb876e164a52dc16102ca014c1ba836306da296c0f04be18ad2100c61c4b7195da11942b284f116e210341ed8bfd17c2120423687ad2392125c94c839697c32dc41ed924b16e20f6c0b2815f06da0d6c5f08bf308562fac624816917ef08440384bf396e20f6c0b2816117e52fae1b4816502c20d8c1b6835b00aa2fac2c28bf688d30e6c3c6846897c32ff45b883db081a2bb4278816718722f842158c491a0605940af836d06b6058c25084a7180e01c406c828f042131261bc802d005e4a5c6214bfd98922f846008bfc98932dc41ed8c3982ca058402a4c1b8afa312260ac6b70b992ff6652802f17f92dc65b8816502c20f7c61c8bf380aa2f825b8cc1517e6059c0b2816106c60db45b84c1595da30541bc846518c6306c0b0815f0a2e044c1b1835b05bd318e0538c1ba4b6147260acc1b17e705940af807317c330545f0803517e5306e0b2815f02c217f40398c1b0b0215f468c4c1b8aca15a460d8035193d3056017802b1829314e1d38c3d8322165261cc16502be01ca600c16502be10a40394aed95da05940b08c3d007200bc60085fd18c630e46294c638072144c624857d18ad30061b4836306da0d6c600851317cd30f65768cb10a26310c0168bf302ca05842fe8c9f0afa32d2576c15f02c20d8c1ad8c4f187a00f45768cb0987b057c0b0836306b633e4576c0ab154a2bb25ffcbff1879316612d824c989f31646558039189d316601d803d1885311e325861497ff00f40178bfe987b2fcc0188caa98730da41b1836d06b600bc2898c0102ca05842fe8cdd0afa341a616c12b028a2cec38d4c298e221e7a611c549064e051a610c2fb0d1d307e3258594969b11545a64c118296029c98e41e787820e820f1c1e306c2079a601c0270042137422f827297db08cc11b859097ab08bc22685dc975315cc30986170612))) (q (ReplayFast.packedGroup 6 0xdb41ad858d1536002415180890df21c7439f87e7033e17740bf85b10b6a084455541a182be05945028161148e15a401f80430ede2afa09ec15f02ca2814226844b1592161c55e413b81ca057c0b080fb148e14a40b28a0509f6055437287c90abe20443a192090f42099438b813b159216242c38a9b157a08ac1518a16827703940af816101f6291c2948165140a13ec13f83630ad2175c117813b0bea1a7c0ec87250b4a169c55f8a3f027a2b0c09f8aaf053e4a8450b803f0ede2af209fc15f02ca28141b48363027e00fc044800904ea05d454d413f86c615a41b681e9081605d41c48592827b057c0b28a0502c2291c1b1836d015e18143c38aaf007e07a40b581751536002415181a08277057c0b08a4706c63084566869f0c162b0c057848b0afa30da085c6db0d6503ee07d80e582be05840728ac702162dfc09d832706460b845298b1a827705840728a7102be2b1c4ba89730ad20db40858b7f0bce048460282fb0a6a16c40b18a3506822e0426c82a706960594506827f02aa04ec17085490d66207c41086e5176211041108b6f0b8e2c6a09dc56906da179c0b28a0d02be2b1c0aa8a530b862c6c5b782210a8e11043c241258a922fd2091cbc30c9104861b186d28217058c0728a3506822e0426c82a7069605845388165141a057c563815506c60db4117844d0216301434e869f0276048c17982f7024204945998afb252200245148ae8827725cc4ba815f158e0584193868b05c1048e09d844d045e1e141a981231742038209dc22f0275042e11784d9054e0bec085813b827e04f41a9871d17420b12085c2fb0a6a113411784d9054e1e142af813b04ca13f408f810a86830d2c072897312ea058c51a816114e20594506815f158e09fc2b2836902aa0d8c2ac834105460a6414f8ae916862ccc2c48a6516fe0b8422685490aa61a7c32d858d180a18745b2853509ae2fe22a9c163146a0584538815f158e05542fa860f0c1a2ddc602852f09a62ce21a5c0e512e625d40af8ac704fe05841b186c90d962f3c1708c050cde1b421a0c0e50dae15641a08163146a05845388165141a057c563827f02aa0d8c1b6835324a61e7c38e8ba10a9a4a1439f8b650aa62ba400487d316ee0d2c34f8c050b0e14d439281a116fe05ac22685a701122bec01f81e88aa7039436b85590682154a36bc97312ea057c5638161064e0c7c1708a65168515660b080e514e2057c563836305e60bec599876b1809154e0b18a3502c229c40b28a0d02aa0d4c2a6858d16c915365d0871d09ae285a1a5c5f50c16301429a868e86830594506822b045e2ba42c48b7e81cb09fc0b2815f02aa0584505834b01e60bb44638a07118a03942a685590aa6134c26684d709b22b5c56c8ad115ba0d0435582e10dae1d045d8822b045e2a8c2c58ada8e83057c151858d15451b5e2b2836902be208440986b10c3a196c2fa860b14b91aae2b2836906b618b463d865a8683057c46288c702c20c5418d8ab914ca0b82072c15f069603cc4628165140e231c1768a0b04fe0da40aa816106c60d04551800904560a8c35582e10dae2b6c367844d11360c5455c8a6515ba03949488089015a1be455b923b0e7e192437e85f50e890396151822b0012057c0b0836306da00fc020811f147e03940f4871302d61d0437e489b854608ac0048353113a1c744fb46d782ca057c50381550ad20db42f385c314a62b5403b8aad088229e418b8bc919591aae50582a302ca057c0798a070456002417681550ad20db4364831b113a2ec41a9811f10421c74044854f089a1acc56d85b10bcd0d060af834b01e623140b28a07118e282c13f815502c20d8c44d86d706820a64153829f15722b7455b858915b6113453282e10d5618743188ad90a821ac440f86e5143a1dae306869e8d57057c0b080f3118e231453282e102ca281c22682ed0aca05543b592af143a2b7c33e85f51a5e1a3c407881114da1b943558bd494cb15941ad862f18f64aba36bc34b01e6057c46288c704fe058436b8317062a0c6c5568ab905c206245298adb14ca2b7c5338a6f06d20d6c1484a6f8d6e29a62d08d1e94cf0db41ad821094cb0d8c34e8a618d161a7a529c56906da17142f346d7869603cc44d816502be281c13f815502c20d8c2b4836d14a608841178aad15b61b5c2f3858b0b62171c2e28ad115aa0b845a3844b0a8a1a743598a1d1739294e1a580f3113605940af8a0705da282c0aa879f06a61c4438e8a1715a2294c2c68adc94bb1a3c56f4a53869603cc0af8a0b02ca281c0aa889b05da1e7c38883530e3a285c568858b15b62ec440987ff06c6294c34f85f50c91294e1a582ed01e609fc0af816106c60db450e8adf0e4a1a3c2fd85a7156e28fc514c17503c1285e005844b13ff03944fbc11f0111226e0af86cf0d9a2b6c2c48adc8697282c0b2815f02aa05841b18a5313fe0c641a58a910d3e226c306860b14d22a1c174829f0162134c5e5889d14ba1624546822f0f3e1c44072800b0b1a29ea44ec009045630a4072489b82c20d2c5488a0b151e0a9c26c8161151e1b341b1869d0d3e17d40af8a53063205944ff889d113605542b4836d146219242f387ff151a08bc5d882eb05d229845728a688d170d6c33787b718f50d2e0af816114a60c640b289ff141615a434282ef06962a3c15384d90d16) (q (ReplayFast.packedGroup 6 0xec6153864687131364153877e86d308bc226874e8697129c60543418eee204a170c66d24290b162158aec84ff18845884275845e176a132c22f089a200a0f4c6a30c51045e3e0871a8053057c0b081170052313a0b2ca83011100a60af8161022e00a462b8c4302ca00bc5f3416582ca05842fe8c1a83b3149c331850e834306d40bc41638c96163a09fc64b0b2104f614f855482772fbc1cd4121894e4c5a07dc1eb00e1039615384d924c100a60b2815f02c209fc07280fb01fa03dc4fa802914aa08bc2268121027616c409e82e10636042a09ec13b0b6204840b080e501f603f40b2815f01ee27d40148a55089a1b3c440887f02aa0d8c09f8bd50fce1b94293852314b2293c34e869f0cde181a09dc12102c2039407d80fd02ca057c07b89f500522954226822f0d9e22040b18a1510fe09fc2b2836906c615a409d869f14b2149c177813d05c219f418d8d1f1a4e16942d98a4b149a068426984cd09ae13645278a511492295c1c4865b0c56100c1ee85788343057c0b18161142a15940aa87830f0a48c414c82a70d62291452b861d255d04f60b080e501f603f40af80f7027a290c1b1869f14b20bbc293812102ca27d40148a55089a08bc3678163142a09fc0aa856906da0d6c36286c3027e17bc34087c90f9a167494286e30d2216942d38a4b147e101c0f0803f02ea02240048a3c827b03ec0af80e501fa03dc0b083630d3e29641778527024205944fa802914aa113411786cf1102058c50a887f02aa0d6c14f813d0d8a187409f87cb0f0a48ec18a879d148a299452b413f82c2057c4408163142a21fc26684d914a21aac52b413d81ca03ec07e815f02c203dc1b1869f14b200a452a827f0cfa29a209dc12102c2039407d80fd02ca057c07b89f500522954226822f0d9e22040b18a1510fe09fc0aa85f50276296429382ef0d1e204437284d3099a13645278a5114ae183c3558a4305c20a7c2ad413b8bea04840b080e501f603f40b2815f01ee27d40148a55089a1b3c0b18a1502aa04ec306861114ae293c15384d90a461da209dc3630d3a04840b080e501f603f40b2815f01ee27d40148a55045e1b3c0b18a1504fe05542b4836d06b6290c174829f02760b845a3831b0b3a0d4c5d8871d10421acc2da8a41042a017427e803f080e07945258045147d04ee0b0815f06c61a742f5888110fe19bc2bc412181ca03ec07e816102be03dc440887f06b614dc29d850109fe14e452882e1149a07a40b080e501f603dc07e815f110221fc1b1812105de0ba452c8a430c121a7a090c0fb01ca03f407b815f02c214ec1708539149a172c52083170b62058c50a888110fe14dc52886ab14ae0a9c0b289f500522954226822f02aa481a014c0e501f603dc07e815f02c215a41b685e7005214ec29c82e10b862932014c0e501f603f407b813d0276057c0b0888110fe15a41b685e70242296417785270d9605944fa8163142a09fc2b2836902aa1b943e588110e861e5434785f5027e292400583b106fa068452b85890cb600a45ef86b70cf906862fa815f02c215942fc849f149d04fe2fa815f02c2220443f856906da179c0908a5902ca27d40b18a1506d20d8c2c3858b14ae28f42fd800904561bf43a28a42827b057c0b18161142a135c26c8a490b0e295a09dc0fb02be039407e80f702c2220443f856906da179c0908a5905de1b2c2d8816513ea058c50a827f02aa153c220844b149a292409e85c70b0e0b845208a5706360884153923281f7039413f816502be05540b083630ad20db427d80fb116e291c50288b504ea04ec2d182a7027e153c226844115922b042f3813d0b8e1b542d882e115560764192822105f648ca09fc0e509f604ec2d184d9054e09d40af816101f6291c2948165140a09fc0aa856906da04fc170853b0dca157c40f82650e2e06842f385b10d660d0c50b82c5157a00242c58a9a8343039427d813b0b4613640aa815f02c203ec523852904ea04fc170853b0dca1f9c3fe82a702ca281456486490af62eea09fc0e509f604ec2d1815f02c203ec523852902aa0d6c09f81a10d8a18742fb41a184ea039427d813b0b4613640af816101f6291c2948155027e157c38b82650dca1ff415388b502ca281445b834b15820d045298121155619240ec822100c617e450b80851586068455e434182be03ec2d8827501ca13ec09d85a309b20584523852902aa04fc37287e706810d2e2d8827501ca13ec09d85a309b2057c0b080fb148e14a40aa813f0dca1f9c09e834195921a242ee42c58e2e09944ff41e98d8a1b0c31981e90b3a15e20f4c569085e12ec67c413f81f6057c0728539158204f43448537158a13ec09d85a309b20a9c45a8165140a058452388b706c615a41ad813f0d8a1b0c30e86330c8e1ff42a68abd073a10bc2ce87b70d3e1a0209fc0fb0d12057c56480e509f604ec2d184d9054e05845238529116a059450288b704fe16c40908bd503b21f9c3ef82fb0e3a4a1409187250bea17e42fd85a50b4e2b0c5578abf027e28fa09ec56906da170c2f3413b84ea057c07d88b5116e03940b0813d03d204ec29b853b158a1aac170427582be03ec45a88b704fe05841b186c90d962f3c1708a61159907a60af80fb116a058445b80e509f6134c26684d715862b1455e86ab05c206842c3868902be2b2409e8165140a) (ReplayFast.packedGroup 6 0x16045744d01800600045184cf98b0241ea679c58520310db61b68cc7998e334e2be85850072409a663c57d0b0a32d60538f86900709f48f1439d8b3a2cca1b6ccc706da0e7467c8cd30afa00e465a8803221200cc75c8b33085216741d2910f09420b3c6794cd3890a334a5aecb5d02f5334e2be8cef1a02029c6694d058b3a28ea680cb33085216741d284a108d61ed43b28cf5059a33f60538ffe99f3335c67bc57d00723cca1cec39d0afa443401c8cec86db0db42be9089014e00e47cd4cf38a124c921b6c36d198d315e0538c5699df029c7d74ced814e3ff2675c0a71fcd33a62be90b487833ebc0fc8ff881871f6c0da80c307812dbe2cd8b6e983b17a460e4ce78afa417a671c02f1b691c2e385846a95872b0c1254ce18afa422266fc585204d33762c2905c99b30b3c8874cd58afa33525f2c4a117c9335e2be8a78999f1ee42564ccd84b612143c34ccb814e3e6a5bbc58123510e761ce86a70afa2ddc2149103006a3bb25bbc57d073a2b2401d919687c300e4881439d8afa000c000839d0af217bc2f483e116662ddc0198cc18b023bca5bbc0a7093715f466543e1814e15f455e8ccb07c21e1c667803b04be467a1f0c58123610e7626087d30d4e029c2be837d000600042b68ccd1982166c21483e10286329c2748cd319ae121466c82cf0a122ddc1ce849a99b300e48874cd79e6600d47334cd39f5e00d473d4cc1999a1a9c0538cc10afa334a66ac5811ed9334e2cf842d007643e401a8ee899a300f47994ccf80763d7a666c00300023084663ccc71985332e2c08ffa998f15f45be4cc5807643e2661c0a7198315f45cd4cbd8a0e42e265cc25f0f0d32de21486a6996349b43224cad8eca4b3a60ec49718390e763db856d193e192c1ce8ca7967218da64fc64b02c61654120922698030b346ba436d80b64afc0d2835b06da30040c68215084e4a7a1f1c4570a3a0f8a645c0a71f1d31ee01e80371d3131d680c85e9202d313e0538f7a988717a460e4c39a41630de0a48c298dce2082610c59d244130763258616983730045818b72982b0614964824a980b192c31b4bf98c9605f45fac7670c292fbe24b861697cf0b347d1405ba57e06940bd805b02f12f8619786c497bf00f401b8eb68ba710b410585d3165d2f3e2ce8a609007166c4014bcb85960b3c8174ae38b3a2b8a5e4c25f20b52f1e19c85cb0d852eee12f824a92cf191c4b383ae97372d547f34b8389123cc25c0c03b0072432a5bfc03b007243f25bec03b007243e25b7c803084e296c1f44b65884609ca5aac03b007a3eba5a5c51707cd0efe1df83a2968f0cc41074b3398022cca5a1c2cf21e92cfe0fc86d8967318ec19a86c296672dcc2148b3e9637090c120802495ff029c7de4afb814e3ee257bc0a9014e3e12576c0a9208d291e2b08a4695d3029c7c44ae7814e3dfa572c0a71f052b2e0548aca95bf02a486e4add8d3e19ea56dc15902b602d256cc3b115af2f340714ad58152440a564c0a915912b4688180ab1f5d2b3601780391bb92b2e0538ff49593029c7f84ac784c2450a562c0a71f812b0e380875a958308fc2ed4abf80421e640134aad890a2ab255ec48509063db255cc25b1ba92ade12e825b1e6d2ab62418f369547145c1f44a97855209aa549d0e71faa0b2c8914a91855218ea547c08b00412a3604580529517029c77e4a858f261ed41b74a83814e3df253dc4b90cd929e60538f0094eb0eac1cb4a7383564b8205dc25f017529c60f08a6694df08d41384a6989b6125a533d26700a5299601e803b1ce12986521827308360f9252ec44f0805296611e824300ad295e0298bc700b10f061e0802694ab0c140f04a5389b6127a528c2fd04d9293e250863a949b47942354a4b879a0092524c3390c71291e2018058948b0ca41384a4387fa09ca520c3ab073128fe0d5818c947b29dc02b4a358602499a519cc4904e528a6195818e943b0cd42ea4a178ac2127a508ce771cfa103c73a4a0f80aa0c2c02b4a0d881e3ba2505cecb04ba3bda503c2350145227644e8e6b04b63b324ffc3bd074527de19c86c2918f1a7c90b867a913b09741308e60913706ac0134803884e2cfc1f247e5877a12dc1d1436f87360dbc23747e38a2215ac5f983e88fb70f041d147d5832a35123e9c4c107451e86167850923cd1e1e167850916a51dfe270839e8eef08dc107476f89061214735419d852e06723b5c15b194d0e260ad838886d305741b4426582ba0992072c15b01c91aa627386a88ed3055c5fc474f8a66322a27fc31509fd0e3e1ba838e8e8b0ba4507474387662bfa1b9c02906e51d0626b87e48e4b0bec3ed471782b61f522d1c44f0b451596117856489f7088c27d471582ce30e237ec59924411b5e14f8a108dab0be43f146d388762a4a1d8c4d9076109d622682748da314d461046ab8b323052345c3c717c11a2626c8b7c8cfb02a45cd456b8b3a15aa336c5ef15cd18ce29a87248c570c2c63a462986761b02304caf716a9181e26f8a328bfb118438a45f7865e2d2a2eec4eb1839176e22a80a08b4711441c64569882a07f45884565889a02143a882748ab71f6439b455989aa191a2a9c231041d1536159826e8a03088c2ee44ff85d20a543c044fb8b6e177225dc23306620624107448b86ce0d84135428181c60a04940870c87bb0fec1c6845107c9))))) (q (q (q (ReplayFast.packedGroup 6 0x4b3463f41a3992e055413b92cb05060a240d18ac398c22b0c61741a3834607740bc52cba54232bc60a8cbf04ee31fc96580c1185e2b0c6308167259b1d1c9228ca2a597305465f8c7f254232bc0ad815902ae09dc9658c2f158631840b387471a36328c025837719262852965c15b02ba055c4f580210666344a60ac277051e325c63f8c15185d4ace185827104724aca60acac318c21d24381870923821d8c60a4ac384b62b0c3a452c9820a4b061809216a57f1d8c38480b8a56708ec01052a1a542325c1bd80a9185e096c66f8c60a55f32cc2be8c9ca543325c13b8c2f02b6056456180b4a53f0c1c09c529d8646051a522c2a9148932e60fc818296cf121c65c420984122d9a0c6c28f0319457e1e185929ddf39e4773850b1ddd42f685e929d0a0e14248af529da2d2142c8ab50bd9faa3f342828fcaa0df41bc7c68f850a0a3e0a837d06f0a16142482e50b5a16a42841fa8e00a177430c7ce850b216d32f665e90bd1f32142c8594cbd997a14242828f96997b32f47d150a988a6171c97a50a387b6147a791cf23214642a42438f1e9e4742ec9668f22a177122424290baa5370ba494cc29d0ef51d663ac8820a51b090c05052818bda11f293fc331046e09c293ec0ef01a549de2f6849108f549b626d8a32a3ff47fc309526388a24986229858ea4bf268438a92538b4e2672924c45908ae163a923c0e9247b03ac915c5952407163c120924ca3ff0c2413546578cae13b406b80d523f30ccc14850898afe42228facc4924dd2a5e30a863b060e2a5a8f8c169211205a40b3857f200d47b60a182df065a04528f4c60f0b294796167908ea3c70ac415a8594a3c324d449c8395127d476e06b84e704e547660eb88fca3ab0ee4960858ea3a30ffc1c651c5a1c207f484051c3925223d42d3892c9707120c5c1518783ee07f48685135859a359285cc57d1c7141ee2be8d80a00b15f469f4fdf88522a8a7eec02b1bd50e461d5819507211dae18f876a87c711441f142658d9e09921b4c6cf06d11da6364876895c70de45714b9b96fa2e6a3f1c59d0fc50e3e1c7924a8e4b1b2c3924a65806e299227dc43f09f53c060cc819724551dfe275877e9ab70acc1364d2f9d1634a601a90209a3705f468d817898430de46104d0784720c340f24cfd85fe0b7267bc03900663a62213c427074933ae2be918e99bf059c0024cd788ba4b2a669c37902d2167492d4ccb8a0e469a661c039220128ee0b483848b7b10a41d24255814e40120d2c1a51476330a0d2c1a5147616f20d2ccd704aa167400181a519be335c6698485147615f46758747199533ae000800304aa167451d857d244233b266fca3b20f5335e12a859d1476000c000858524b6341a669ccd7147715f401c8a3a998b00ec8654a3b9476433a65ac58321a528ee2be8039198a15f4001825519a6167465a81a580b6069493c836302f628ec1374cb5807234bc12a859d19a633dc2428003000248848448747221931762be8cde98b7129c8164c5780724082625c57d20ad0e0e1c192c496e3103409d4b5d8f1e1e4c8eb8b4b8dba1f5e96787d719e91e363c6839895d316745a54aa38b3a2a8a1e0c57d21d9095612a83c10afa33f23a3c4a70e8e11ac3d687b523821d943eb92ce958b1dc416b43c184aa0f042dec57d15890f0612a85bd21720b342c2857d078229ce01e8cea949b07e40e243c18b3632d462b805b1996071405383c08e9305643a447d784a2091c5ae474982b602da2dec5bd21720b34780848504aa16142be8581014e1f5c3a48003000229343db8a73094e11ac3d687b523921d94520824d04a205ec0da81a51ab529ce62e805b1f4129367cf8c5b00b51d263a48f79094e11ac3d687b523921d945208a73049d1f5e1668747000600047fd87b71ff91d26001800115d21edc7c54747894e293467a41c58e8e0944126875d0ebe47043a481c503051d1e0bd817d0322071c3a381828b7b42e412a8d290b7a00f484345bd9a52095478090b9059a16148918003000216040538c4b1fbe1edc02d8fe11f2a00d467a8e750eba1d8c3eb87b116e213c41f4840d08563f7435181f90b79448e0538f80a17309542be8cee94e729cc6ac507b9a5241ea843c0a71fad41ee2be80a71fb5416e0538fa89fbb029c7ee4ff589b618ea103c28b040e063a78cc1b518a93c0612a8cd69dff116433547a78d921b2c33347a5831e27dc31c46a58322164a349c5950cd709042f34255807209542be910e84ab00e412a44698b361eda12ac2551a3d0ea62be903884ab00e41678d2f0a1211941be8d450bea399c2428b710f0e19a43d687af0f561ed4128825504b2472440287010eca00cc335824f0d4215f477f84a70d462904352803b08d20e6421e83a9082e1e943d392850e221a4c0718535016d3bfe13b8685221a17a431f8a690c313b162539324988f17a46234e678afa3cca6bacb3b029135162c0857d221534c62f4864b0c2534be2be8d29007243b2696c507220134ae28491869a53119456a4d278afa16048a14d25807200f47f74d23847e028a690c03d1a3f15f48674ad586da15f486780a700723f021b6c36d1a3e15f456a4d1f86da15f401c8ac89a3b00e48434d1b84a206448ee4d19814e3ed268bc2cd23ed344e15582909a230cec3624d0f8b02405a685c57d1d2134262be90749a0f) (q (ReplayFast.packedGroup 6 0x30ce6358272943f035406d84e7143d30c60a580d4982b045418082de97a71d743d68bd286c7129c3ae876323921ec41b14b71a3de4c842408b7098070edc59a8cfa97f70c3c9334bf397e635ac6b8825f1a952fce5f98d8b04c2353a5f9c25d04b635525f4c3c307192f3e1c6844f06d52ea62c2857f1f9d2d9628f847e968317b42488ab2966b0e34200836a9607136c2614afd9fce15fc7c14aeb956a3dea569c57d20d12b0e7fb82cd1f7d216642c88530f9e25e242ccabf10b206f43e7890e957f216c3e7892a956b16147d3495592a625540024ab3871e11ea558d1fb03052606228845d0d5520ae4bf89810af100a6014882a955f00a493f4aab805249b2554c02923e928ce0148a32954300a45754a458052291254fc02923b5016e014805a953b00a45b24a9b80522f3a3f1c0290fc5290e0148a4294c300a453044938052124a54cc0291929077601481dc94df00a45d44a5b8052300a517c02916050e3e014838e945b00a45f94a2b80522bf23a1c0290e85289e0148b408ac700a42b1436b80520daa16dc02905b50d96014836486bb00a41ae42e580520b9244dc02924dd0b8e01482e284e700a41394271805209c2060ca3f0182226a512c04f18e5288e0a58b291443035450fc2ad01dd11d623a924a93d707dc47a436399064b121adc3a7249d05862f3858e82bf065400ac015030900a652d802902be05841b1835b13d60b7250ac1950305280e13b84a115a527c61358bee93df18e42dfc5bf0b1d27b60b3924493d7029c08a48c18376164a45bc28f098522ae0dd85949103139423d486589c2139c23d484f847e0292412cea11d4e103c74f481585a21ffe1668f7c8fc30d5c1aa826a8f870ccc06b46ff8a8a1b2411785b32469176631d86c08abb19cc31445518a82198435888150d1d0ebe1c6849686a3135400686ff010d0d161a28fd71a5645fa1a2c3452316142c7ec43458a0e14147f1415587aa14943e487c30a1d040e0aa80c50205067e0cf864685070e541d741a3872a1062081c15702b2040c0aa887f11021f82085c55d06a20d142a885b30215066e97d86b282ef2c242c9415582b2056c081884d02ae28544278c92820705dc0cd8155020604ca0aac28302ee056c0ae87ff02d205544128c9282ab068c0aa830110c9068e0aa830106c2176414181a302b622ac25d885c91570a0c0cd8abe8fff066c0bb87ff1156052c09b48ab8ffe0a0c0ad815d060221944128823000921962ec828302ee21940d147ff8bb20a0c0d1815b02aa0d841808b4710b905560bb87ff0bb20a0c0cd83330346056c0aa88ab04e2214c42c8235115f08cc01047ff8bb20a0c0cd817703460d9c1af82ab157e1ffc455c105026d1ffe3ff886580d2056c42ec85310b3216442e80048fff056c0ae89ed038227c22ecc283033605dc199815506164acc1b38b3503bd0a0e0628176833f067c2ec87fe833705dc062817702b605740cd808b104a208c649419b82ee0ccc0aa819b012a0a0c138813102a50a0e0bb819b2592012c04a81a302b6032c1418b4710a62164649885d90ae06f442d485990b206f442e485390c62194002419b82ee0ccc0d1815b02aa0574618802113da12ec4f781bd259227c20bbc15702b605dc4298851252e066a415c33114dd1cfe22d840482ef20ac0bb8157027203041858a02851308ec0ef41778512006415681c702ee0c1c0bc826a82ef071c144801b003220ac06481a302ae05dc45783010e7e2ac455a8aaf037a2aa45a68ab3073e22aa457c82b02711cfe18081c702ee1cfc0ab88af182a2a6a457c1c702ee1cfc0de8c1502ae2a7454c8aa1169a0e7c54f88ab872a2fec0e88c688513066c0ab815d051120ae0cd815d02ae0a240cd82ad105622ac09881a302aa055c04a82c704e20cc446088b7037a22ba460c1570346030494b8a01037a22b2455c157115222ac94b482b833605740ab804b051320a441592968337066c0ad815d02ae04cc04589eb018205740ab882905111cfe0e981d517d1066e0cd8a770346230439f4a0586aa499a501c8a911560012500c8b5116e0012460c1bf02ae230239fc19b14ee055c93383070e7e230645488ab0fc30304002473f8fc204cc0cd809524ce0c3c1aa82ad058e013400d81a302ae1cfc0e08aaa8e7f083c0b4873f09ce0304002838d06f6125a39fc157071628045018ac311821cfa501c37b0e7d28060608ae10ae618623f0c13302ba055c53b8a011056066c0d18a67146a0d541b08a05037a280c107873f81822b820cdc15b02ba055c4f5819b069b0c2c0258136833705740ab815b13d6068c2ae8351069a0d142a88155000e28849608a27037a288c25d8331046a08541078a1f0b6205fc6328271061e0c1c5168a2502da066c39f8c33187e206c3f082d10d661de451785c5145531960ab815b1442068c1549315144a05b461f82cb18c930ee0258a38986b013409b4c3180420aac9594c1582da31ba406d2c710192cd61548b34961311849464ac39586336c61a84891a192b0e5618c31090e3392561c483090a30ea1e4c30704d50a26415800483474a8465781a3090205546178485193a493c92583c906c9068e0ad815902ae068c14480a7019603040998a14851309dc64b8ac302b6056413b8c970512094412592bf185d0a269508caf192e059c60a8cbf1612) (ReplayFast.packedGroup 6 0x4dce2298592a6e309746d053618ca24d82505c8ed105a23840b4857102ce23cc2e685b30422234c03a806314163a4a9b0c2b9057621549b5936911c2196415a88d7055e236432a816906ce0d5c9b782110d8a234c47985b926e2164c46e846126c14dc646988e102d215c422f8457077220b403a83e500c62d3c753827d1df14dbe42a815b11b200042b8835f06ae16c42f085d111da4a8c8de80d30d9e117c0a5882d05ba08bc5ea88db14da13fa9b6c00101ad4dae32c8272a6d31154228882d26cf002c46e536591be23b4416805711a201142d48d3e8bef20d44258843048e17dc41b53639306117c41e4d57801a219a64ac8ff192a2682478c95d1282091c4b9472591ae23c446f88ed11a2220c2d28cdb0e4935360b38d4d04fa355c6b94d4d82d2059c6b3825b1a994d86005882c9aaf096c13e8d56a6bf0b3c1658d86a6bb238446e839511cd4d6e004800f10714d6617981269ad3134c26b89848e4b02b43924c0182ce35a46008d6aa6af234c0b688f4a6ab2364007894ea6a724041ca8906a6a3223c44c839511254d3e05880ad11294d3642a818110b54cce0b482ab26654d2e27093498bc209ca689c1691a2530a60a28c290d614d0e367822d0ef54d062a18549139d4cf630082a10c894cc60b3826a982b0ca49764a1d8002050c1958c148eef1ddc2e6401582ce40b499e8015143a43ce1e18272943b00549a183c721c9047e13980fb8aea00049984015823e103486a8167205a47c479c8015143a43cc01880370076386475f8fb5011631540c891dd268212840a580fb1561477612d91dca68309dc5944a1d823e00dc99b8ebe802b005401b8ebe802b059c81691f11b0a065408f840d07a64cdc879803b1f6a052c00a92ef03d612845584015a3e24cdc8798167205a36140ca800102962874038842500f64d045948a1f04ee493c00a83ab21c94d060b3902d06d64cf299bc3a3096e2a7250ec14b00e21154217411fa1aa059c81691f1074243cc50e85b1081e3ce412d893919064d1c99b891f268207f44a98ebf03022c4c03a88e10562047c045924c823f3ed479c8e190266047c4495347990605a40b387e10421287601b8a1ca683059c81691f102d20ccc0628291055623840139340a67f00040b4857101aa4bbc06d85d526770ab4999c335052128768888ebf266601cc99d8a1d13064cfc0f591f1074243cc0b3902d09424d1c5588091268306546c2533b9d7e4ccc03983a121e615d42b8933b08b64d04048808f21ca361470c83ab07de20aa9a3c167205a43541d090f3268e43941e983ab1b0a4434201808b25a638629a3c167249e124c1b58ab7268b033c8f053339d7e444499f806926664cec1d0934121ca4d0e0b3858520594d062b090f302ce40b4927838d0802116470c81e3221a075c47e8395120e4a8c24884c2a6670e848798167205a260c41e9333268243941c684011c32078c88681d712014d062259111075617844d7822f0d8d4cce86a8167205a4ccc99e533f8ae2174403a846126754cf62c290e4a677059c816858521ca493c249858322294ce64ac8395129d4cde8f8891f00f207f475f53358466083a999c167249e124c55b80cf12714cc627184dd08f54cbe1d0842104e5287600081690ae2035406d92ef055a01e41488a1d1df14bbe000816901aa4bbc06d46f78016002449a858d11ad111e2238531010a1a4494286f6a65b07dc0fc8564a657113c02b5329816602c442653278ae20ff41f2931f88aa0152966d2cd11ed4c6e4f089c10c0225228ffc57502ce033c15991fea62f00044b980f514014c5627582b724054c4611c924ca60f26c41ca898c8f871f0c0a9530586060b7a981c97d0b722462980c4bf0c514bfe2c09030a5ef059c97b52fd84be40e297dcf1503aa370a97bc81525e93246648904720da122478952f582ce41045e58f8ca5c7170c36152e184c23722969c1d707e21c52965c50b25954b3648180b311094b2e1688972a593161486352c7a1a609847944b83970643742438f2aa583011c7094aad955a438a406d24b00b238ac72984891ba11f1e15087c70bf620327b2c30d1e8b059c11e81e0957b3d3c55e8f64958f3d1412d8ac69e8b3d1412e8f6c9e973d2c12e8f7685ff059c17f8d5500aa08ec0f051ed800247b221dc43b07aa105a95fc94901662702959c16904620842950c58521213c7e2c28f1ea4df07dc0ca88d2a02749bc8134c999932404a696cd2d220d4a367d585051f59202640486d09c47377471182cb1bcd377616882cd1bb949fe0b3927f03a6382c1f68e0ea4ff37bc1f68df2a3eb059c7ec8dd6a0eb387c1658e12992b059c4b589a30cc232548fa81d703aa40ba64ac16723b6325483a526f8afa407a1e4c167079149b62fc8122a46b0d4c391812aa3eb059c6fe81d31c35476e72b8e1f059a384a561cac31f59462e0b38fff1f1a074c7db517f92f625e42fc896ea0bf22541bf88909fef16148374fd99fb2075c0e88fae9fb3378c0e98dda803f007c9264fbf9206011c4ca4d8b8afa378a6b8c041008623fa6aac16703c534ae00380e29a1b14e421d815499cb16148ac4cdb82ce336c0e890f907de437a66dd04907de417a64ac1d1221d324e71585851bed320e0b3848a98e7228c2d7889098df0cb496b4c69854a191a632c22f010d30fe1b0836704dd))) (q (ReplayFast.packedGroup 6 0x1cce3998016876b0ed43a48c9d14c2310401d8ca915c2056c0ac8571109a2a640994a61a56e12dc3a48c9d06ea052c609802b006e00145f88ca90ae2298295bc3b50e9232740ad815710a22ef2570c749177a32721dacc970e9232741ba8157256e0ed426080c9197e2b840028c7f04fa22ca1dac0db02060ab407783b507454fbe0ca91dc8e17056c0ac870b016d4ade3a492b719394fb61d18c6b0df609ca95bc0c719f5281e214867e8e93056c0ae93ef17ae30bc24287490e061c0437687ab140e4fb46514a0797ae056c0ae8013074e4adc1d1478b88aa281a375c0130dd61e2a9f7cc2f090a1d2438087ab256e4fbc6518c2f090a1d2438087ab27e232fc0818581197732ec908c5e924214fc6253846aa7df30bc3a487010f5630bc242846b09421f6a3a4c4850e914fb61d58012996717a45caccbb0af632ca3f7c4a70fde0e6c09d860117294fae2cc86ab0baa08dc5a34d9d8afa16046ce456984fa15a296dc5f306f64b6a9f4c5090a1643da8d6c58123594f9e01e8ed0a7cb158421853e384620782935c14b014e4f8c13882db24d54f8e102808d00e14f866358b7904e50b5617482470e8a1dcc16a53df9e4606546484353844a0bc41a94215846a172c19c8214948b0bf452246d7815a0bcc36b8abb02554f763389242a7b7113c13953d98fb64ad40f384db0b4609ca7fac4e51fe94f5e6778b7d0152440c0d290df19de4f6492a93d6a7b3000c9ec85eb0b3a4a529ecc0a92206069486f90cf1e6633bc240910f0f0e094412d9027005a05ec0be8e130ece0ffc8e88a270ada163430a53d7a3a200b470940c186ea0f2c0608ae0a7ab0d541b0820ea7a717c423d84b104e54f4608d8115060204e2503c06d140d4f3e11981bb06ae083a9e6c2a905220d5413653cb847e02729e4c5f7050e18ea9e3c27d07214f161b0836704d90efe25b83be95572aac23e478b8f160e629e1c09100e54e4e2a09392a71715049c553c184820aac1384687815e14bc343812a82cb085c0208164a77f1adc2cc85ce834710f40d1410982b614bc05781088c93180432453bd8d920ba43329232a777152403385b918711d66905875904014b5615b81ba8d8f13ec03383230d8d480621f92d4883310fc2db84fb240210628e3c53b0642188435891c70c8d4ee629a82fb02594ede18f854702914ed62b084df074610d29d9c67f0fca106c13953b186721b026f3c25b04be3e226eecddb1bba379a7edcf810afe3f6a9d7c57f1ff54eb62bf8de2a75706549d4c27d23b94e9e26e8272a74b0ca451547ff8ffe3dea9d1c37b06f21462948c44b09ae002c14f80ad25211d4602180ad1a651be65ea875118c90d3e37c86e30e221f341a780e285730ae413853a182b214d498586328fa3133c1bf87d0a73f0f1c9274649854219229cec6c308d21b029cdc64f04e54e6633886c102c61a5a9cbc65304e54e5618c8146a727187c3584fd98c16196a5cbcfd91bae3dec0ea8f86950f017c110808694ff2e5c5438a7d0a4629fa543c5250a562a1a5cbc52f0a6614a45cb533d89a24cf29c7c157088201849c7539188ce14dc281538f8a8e11123a7c0f30a861d3a30dc2510c821204300861b06fe02cc7a84a2588b628929c6c74b0616015215dc4ed0576196a9c5c6250d61068e29f81a2a71318b46644c65889a319282bd057271243b40eb8e0ca0af415c6f881d520414e260e981d11c710e2e1f585af06fe0e2c715538783fa07e4760538385fa0cac1385377891a09ca9bac59b26d70ffc513484f88aa213a9b0c62512494d56274845104e519669b982728bef17dc15c865926e9355e9ad8d5710454d36116822512194bfe48f89af0b6a26d267ccb4f048e4c0a5afc57107d226b44788b4e90bb000442e45f78bee4daa37bc2e905ea25ea363cb5f029117de9b082b505761b1c2fb885f0dee003c419845f12691b1e15c86c719f242d6230859299f30aec15a82b90caa4ddc36382af12624d840b4836706ae33e49c282108d8f0aec15a82b90caa4ddc157893108724d8422f845d1066251411586c719f320cc49c8169122a01d40c080631a811b1e0b4836706ae46f4108805d0b621b1a32ac02108be009a2fbd3610caa15c415c82af05760d7c1ab9355269a4e0c8de9387074e117c22b845d00e6173432883c30bee06540b390b504fa33e482750b5a5fe40f22fbc16902ce17dc123816f201117de2b883e502d242d40049363106e20ec2fb82dd022242541ea8842a16b15c41f2800102d221ac429886905ba044408290b510e517de350857107ca05a49b18837107617dc16e8105216b0f5402a90b4a70f4d3415c93858bc2164a9c1d37b26994e0642d800910614dfe74185831d514d3615d82b926c20d9c1ab816904220abc9aa934d23e215c49c083a708be115c1dc807507ca4dfc9b1803510494dfe0b4800910d64dfc42d538182d215c42c983a108c211649ad807507ca21ac42d882326ff018c412535590c24d54004845f10694d369a68181001e002448d845f10614df60fc8916a6f715c42f085d0a6f3052c06953778caa059c5f9536f8ae217842e653618caa05a40b382b9056a0abc15d836706ae235c9b0865126ee4de4470936b26da4dbc52d82110d8a234c47985b926e335bc9b88d88a6f34ddc15c9375a6ea09ca9bbc2af0576137c9b6537588a2) (q (ReplayFast.packedGroup 6 0x18fc194800101aa09942768a5106c2354a528c5f704e2178c83643f382ce2942132d2430002035427682652496327424c42658aea301492185710aea19ec31f83290bee19e464b83f30002035427684951e8641b418082d904ca164c380851a84cb13b42fb858d16320992836c4ed0bee09c483682730b2648ce1e6873c87e715d460283f2995322a446686d510fd0fce1d3838d2486000406a84ed093e490c00085750c7e17dc2b8867b01aa13b465483a7071a19e430e865d08f63d0c2c987d920da0b1c9268a7d003248cc1f9899d08922892919c1672096160c8b943f386fe0fcc4e18325124541b60db873c9e873c4c2f282729e2715c416d92271b430f9428d4ca9874e490c2b885750cf618fc194800101aa13b46548d53a69232ea3d5c16711e6270c48987ab129532fe26784c9136d32ee0b493bf0d56083c659c42504e532a62f1859304664efa64ec5751809325e67e810d05fd321e18082dc974f14c429988a2944b265445d8ba71345110e98b80f701e623121f9c44306fe26dc41f88bf137a270c264815d0a861c14512881d07e629b413a4c7f808e0e2a4bfc6cf0d9a2762132c97f11fa261441c88b9111e261c4c5852f0a86131c2d4826498c31acc09285411185310619c832b0cf530be2a386c698270cb4088815296570c741908b2a980706042db8ea688330e5420c4bf186520a425ebc33b00f11f2629f92850f912f360338148974f133c3b44b99914a221c4fd88928f93057426487c8972b01e4039823527052e0e798803d1eb9177e11484490bbd0a2e1d884d9179a0382142c28b050a09c25accda903aa3a4259ec74904be09746e1466f8c5e2d12170c66f05c12cde9aa83a2961717c423f4af582d20ddc1b680048fb308cc198818904211cde13e81848b77105498781fd0e6e1f642dd4051876e0142579cd3118860c2434e4af18afa387a570d06d04be40da56dc81b0f7612b206cc0d901ae029c0a9470d8f721c3235ac6250d692a265448af505d62cda544c2f905ea0bbc5784a8195022c2c1788b3c95030be417a8af28f93112c3e4459785e60a7c2cb49fd82ba05644fe4a258a82289253eca8914fa14b42978a8094fb2a2453e853517312a2629585310a662a223a8c00b0ea12ae61bb837900d610c2556c06925e528a61948a28953305743724a618c16125251cd3df17e528963649264856b0c2415a47d182ae1f4250dc94b127222c44fd891494334d5c0b688a9122624044fdc323277527e605680af127527d64548b8d105d27ce10f800925bd1f46221852b0fa127a636492328913363c6a984891b4120265c18aad2209120e7a18f4909063cf23f2cf131ece09747a146b586421ad23d5c16d19211d266fd8ab91c411cce70787199c82074c6f9470b8d920c6c5ac929a8e0f1b242a0862524c9183633a869c856b0ad4306826c8e0b0c9c358470390124ee2380d35507c91bce22c82728de341ec6bd46ef87f609ca376c59d264247448f7845109251bae32581630b2a09040dd45a389224a02245c639076b0cbc3614165844e05921adca3d00a904062458a4481ff114422f80728173493c0b18459092502de2f4864b0c7612e413940b5883e0f92028c3a3179e0e82024c7e504e5005e05484b301d2035a009d2af00264ad40088017195d004e5eb8011195e004c00bc4911729004e0088caf0152004c25092771729004e1ad815b02ba1baa008c011076a328c3a48c9d192e004c0b38c61185e056c0ac825b0e1602d42408703174e493a009c3b5194600443a48c9d15c2029c6058c41007632a41ff802d17e100461da8ca30942129c65f8011051e004c63085831975004e02d8011985e056c63f801317ae0124630819502ba00443788707002e2b6a009c04918c2004c1da8ca3094e32fc2508749193a0dd40ad8159020630bc00b80b50e121c043b187ab192e0934927848108da13c407f8c41014e2ca406b8005182603a42b88575006e18fc5548ca88093004c1da8ca309421d2464e815b02b20574927838d0902014461781a10c5601240bd80b7072a27e400c8a18816f040c315815b02b205740ab80b713d227d44fd80bf089e2a7a05bc1030c56056c0ac8019009e116c06c8a1b00d628e2024c1c707d6056c0ac815d04a205d405c80250e0a013c379804917e101460098749193a493c1c683b5194631fc250815b02ba2f5c080805102f205f41288c8701b2168c1838c2f253e499c05b91d1080201341ca8b29086227ca2d1c15b02b205744f48a1908b608fc1ca80a300d6286a028c749193a493c1c683b5194612840ad815902ba289402889e913f20e544fd85a309ce09ca028cbb500a22ca45f8802b182504063a48c9d02ce0ed465184a7197e0dd413b828d050e325c68d81dd17e24a5c0168c40802731fc1d3801304ee040c0808bd680271d2464e83cb0025005e12d8c9680272f5c1d38c7f02b6057408080170dde004a080c15d02be3184376819102011bb60ad815d0e66061200bc719074e31fc00b8bd703220654630810182f6094461780b782b6057456d80130dda1c0a00bc3a702b62f5c0ae8017076a328c2538cbf196612841da8ca3094e32fc64b86f10e0e056c0ac81570c7630bc39e80b715b6035c2338247014e040462043b5876a029c6208749193a00b46018bf0876b1d2464e83b519f5) (ReplayFast.packedGroup 6 0x4f6c13984530216146c07882c7144a273c4be89dd0a56131c18c86cf2631042e0b4841d083e084a059d3410052059c9218265056a1874000865d02160d541b082e7061e0c0c06a84ed26aa09cc9ed83a30872115465d8071086e2c3c1d7854f12fa252c45289c3063203cc29780b31859153e163854f12de03cc44a454f8a021da42638cbf130d1406297852b1121064e4e1860b0931042e921881904c900a60b3924304ca0ad42fb85750c7e187400085710cba0e94085868307d20c0c19482dd01e2035427682730052175403c81931436055c9a082c7136a24bc5a7832300ce051459d872d0a0223cc14e854f1eca244c50c8c0f06a5153e14e89b5125e019c19185710baa059c9328c7f04ae3a4a280c5710baa0ca4138821b02ce4e949e0891324ca0bc461389fb1d25064e03c85710baa0ca413883e9074a059c46288c3119e22f44588537115a064c5a783250b72229c9d293c1047e22a4464882905e2057403186ff04a63a4a014c16900522abc03986ab0425064e45e88cf0872086c0b4857102ce175403c88ad064a16e4358881d0dc629b40c9882900c6021c74981951d4d064e1218a51176e2322085c3a502ce490c13282b50aea18fc30e800102d215c432e867502160c4c1ac83310baa01e40c98a011186233c45e88b1115a150435885b9103a29b420c88a7043e1c2c6788013184a07dc64644198b1213ec46441938ae217542fb934103264934003858d0b12499420c87051036207440f879514da1cb42a7891f130626bc22485008a9f153c492891b099210f4141454f8bba13ec4bb4419a682273c4da892f13222774033841883274d040ab85710baa059c15a819312fa26d44a588f3125e087c033854f25362cec9ca80f101e62fec452454f82ce05bc607419382ae05a40b386c90e0a207c918872d0a9e08b403385b90bba3a4c7538ecb1266236c12b819313f7094c3bd422d922a234c667822d044a24a47b288f48bbb019c2dc93951d760b2c765454f92da24e4470891f043e4a6a085c2650cea059c92182b50bee15d431f861d02d219742a7810b02ae4d042ee8c9d0d920c9c382881f24621cb40a4805d27d6084c5cc8a1b061e09c410d8ccf13f625b494d88e0999f246494d88d2993b18740b3897d136a252c45288f306320ba4187829d18fe3d945578913125e01e450c8067037a3a1263fc9b502ae05a435589dd26862cec0a4805d00ce084c49745dd8216099492185f70aea18fc32e8c7f12fa26d4452830f04e24f0411c82330d564994489892f00f2019c2ee4c7fa68215d431f861d064e1c1440f872d0292017425d8b9915b70c3c40cc64b0d3d042e0b3924304ca0ad42fb85750c7e1874000865d1402230c467887f117a22c418d8541061e1ac413892310216229c9e08239046608fc35588a900f24994456882900c617760de8eba8217086c364831b253605740858829048623222a7c0010aea18fc92180d504ca19d430e865d0a9e206463f854115b6177430e81690cba0c9c38280f3103e25b439689fb0292246402e93eb04252b6e32e861d18fe15042a7800101aa490c2ba863f058e1776500831b0d62207437188bd02d21cf42ee80070036229c4148073088208ac9f58213010e018c45648198c3a099433a92430cba153c00080d509da233c33a897d01e60c6432e82ed139e150c0a287270ee60b5c9048365134614cc017812c8a9f153c4e788cf12fa26d44c88543063203cc1ca84c9028a12b43dd87288a9f153c63f881912d22b6c45c4c7f918625c456dc0f3058d206600084c91032280445e831b072a2b6c358481989920b1c38280f3103625b43dd83950959099692185750c7e187400085710cba19ec33c832901aa13b413293db18fe321c1b2854f193a20644c789cd119a26cc264839515b61c1264ec87f1132153c9a8888f0e0a132456d4c87821a321a2a7c54b0a9d206663f924300020354276826527b6187432e853506ca20642a7c54f0a82151464e89869033490c2b885750cf618fc19480010bee0354276826527b60d9429a82fb02b231fc364861d02d2197465482c7064e1c1440c881f250a1cb4348814900ba4fac07882dd19fa0d8402e816902ce2d1c91f91c30b2627ec02f81bb003220f2654c8c3117a30a445c4c7f8ae215d433c9243000218fc33d832901aa13b413293db0c3a273c46789e5136a150c0ab86cb19520b741808c7e985313241ca843d185132a636593db136a043463fc36504e622944c884390a6a13241ca8c29999e1e0a132c5750c7e15c433d83290cf2187432e8c9704ca0d8416e80f1021a289465482c71226229436a89e4944b22ec4d182c7a6820c9c614426584ca16c42b892430bee15d433d86790c7e0ca464b800101aa13b430e81690cba0b1c522821100b23d0c789926504e64d5421c838d0c96125453e928118fe28944154c7fa55e2b1c49d8949111224d463f88f6a55f470c78a85b512193c562d485af13b52b1e0b38ac71e2a4bf483952819386268c48988a51296279405985af15793d0e7a19242a4cb4bfc836d30d0b7216dc4ee4c9d935622f464e89b49e87284c00080d50bee192c3544c9d89921da2132d2430bee000406a8265142632743544cbb8bc232ea6a9cef11b760fd476b4a5180f6115422f9363117226444fd891a84cb490c2b885750cf6)))) (q (q (ReplayFast.packedGroup 6 0x197400f850d25de03541568419052219ec189835506b217743ed8a39056a07845628ae104a6246448a82e9153203c40799267110d094e129893311ee0bac54c80f101e60b26933888884a747c4129825711f62a6407880f324ce2212129c2530d92055c178821d05921dec0fe8d7495c3059c81084a720492b169a0897d1226252c1788a9901e203cc93388a49473000406a85dd2682294451c933113860ba454c80f124cd187e497861f12552a660a291bb05ad28e65288001022628e407988a50c3e2282528c97d0c3e25e251ccfa9094e3eb23edc1690052143400080d5055a0a441ac8355062615c42ba84190cf64bbc00f80f90166055c0b3865d25b211ec4328fd914721b3430f897d125e1f6c30889c303c2499c17482a11226229410e80f3158a1dea3edc02902d2143400087da947300a4000857508f614340b480d5055a15c420c867b10ca3f641488355003e02cc4bc869f00024b640b3927724ce22840798aea903316147bd422d8032164a00fc06501f202cc9a080290aea00040b4857102ce197497780db01aa0ab420c82910cf60c4c1aa835903c22064512822d056a007c499422d944a055c128801f123223ec10e82f1045a04944f4881f053a1cb446d8b8d249a006441b422d923216c498185b512da489c4bb401f8d92055c16581450e562cec39686e314da207c3598a39045a23d4926801f00321624003891b106224a42ef8227089607540444a398b6206f42dc85b51202489c4864a2592fa24bc0de89129033206450d861f12fa06f44974a1b92f206f44954a199432096c12e8f5a94332f2478747e582ce1f94570816704b61f924e1c94b0c3e251a3edc0d5055a0a441aa85710aea106456e470b91e6187c4774065805203e4032870b0002035406d82ad083205a4148835506b21f6c253816703c220644e189fba03a278e2bf90ce9387000406a857502ce278c81c913b03a24b6423d886504e6270c70f49e3800203542ba816703a6075481b8ded25b211ec43282731387299c04b8a1e9033244c30f890e8fb715c42ba867b094e00040b384ed1fb211ec89d857f206d1f1630f862312c91da64f1862512c51c2e014800102d2059c97780db01aa0ab4148835506b2177486490330e1644a40f081d311e91c2e0b49093219215c40fc81f722563b0c2ea842b007a4492032c0290aea00040b4857100ca4bbc06d80d5124a0ab420c867b12e217748649093037a07e4483854f22551c161d184e91865019605989cf064e03e49a080290aea00040b4857102ce19740328b0f25de036c06a8925055a1064148868312e20d541ac84f10e0a0784483470585d606f416990cd0eea473c3968bcc8ceb15d4000816902ce035427384eb01d213b48ff89b7249e4c5449f86171472239a032c02925de19d44e780b3268219744928065064e05a47578e9b03f230dc09246a9a49e100a33ac02917024bbc05989cf064e4d0432e805d18461cb440f86b30b6201e403889250b6a2724121922684cb11842e640f98052000413280f8858f273c4e1846713ad03e601482c701f246840b3857f20c903e601e80f88bbb0e8c2758c32858f03e401c80350ae215d43418517005205a47d080f901664d0432e8e7f058e4e54396881f0e0a4bbc03c892f085607e480042c7858e25f207cc5710aea1a0c00080b3268200a40b4865d002a43fc28b8fb501b60354156829101f20c4c4be8705103e1cb4019814881f3005487f851701f23ed2164c25304ae27a2059c0b3117e233c36488c30a8200a42ba800102d215c432e92ef01b603544568277055a139c19284190cf61a0c5008fd909e2232c30f84cb2726206c410923b0f7612a4164909d21aa07e40de914b1152153e7b285ce859305a40b3846d0f6a1d9412582a105d2191463b825d176240640f6902c816700a42ba80010ae20b2405982650d05143600080da859300a42ba8571059219ea20cc16917e10b26000826582d2064c60a80da8327000406a40b38002230c467865d0cea280418d80b31196187c9c9881b24764cf445880d5090247fa059c8cf000219d45008575090211ec461802902d2059c2fb82b5116202cc31288b305224bbc06a835506b222b40f088a9037a1cf40c990cd204a096c7984193894e12043ed92b521b2121479640b38002036c32e88cf11861504000867514020c6c358881d14da207c0b382b5116217dc26386c9005205a414892ef01aa0d541ac88ad09da14340f0933f117a22a420c85b9037a229c50c9028805315d4000865d0c3a18fc9218265005202cc46188cf0a821b240c988bf098e0b2433a8a0106361ac440f864f0a1b4f6c13988bb087211542958a9910510b2626388cf0a8215d42b8865d0d062314181832905ba148c23380f10a1a0b243e241938052099492184e50c164f6c9aa8273071a285a059c02904ca490c30e85770002197405980d509da17742a7819327b609cc08586a91386497407882c68d53000406a85f70c161aa20c9c61d0aea18fc92182650166000419880d509da17742a785710cba1a0c585830305ba03c416381928bbb10e4139454f8aea18fc92185f701660cc40ab82650c3a15c432e854f0d060c0c16e8aaf01e20b1c4e789d713ba131c29186cf2721153e0008575090211ec92180b301aa13b49a081570052099430e865d0cea) (q (ReplayFast.packedGroup 6 0x83c1198140803f01c422a8078801b07c40808c6b0ac210e4006801f0aea00040b485710cba036c06a8335055a0a4435b862f04a611fc0aa8681054a03e43658615057e23144e9894102ae150c265879d0ffa1b94296849913710afe2b084390a4e0afc18c84cb098e0bd218cc1570a4e14dc36587cb272248ec17a879d093224ea17ac499137d0afe46588b109960bd43ce85fb1785055619a865d0ce6498c9248001023615c46248439033e01e415f846108ba3d9402b8155118a26b44c48843133624241ca8061008a36ca0aac0790682055446588bb117222f441486cd0a4a0574614415586a205543668979260e03f462642bf8682000408d8571189210e418c845f057e132c4e988cb12f224ac4d8899f13b203f41ea85b71fd10afe4bf800102360afc03c8155117622f44648829115a0f542db80631dd50c664bf80790682000408d8351057e055445d88b9117a2324456852507aa16dc67f8c2882ab055c0aa896d132603f418c8525263105560ab833f1232247407e815486a3132c264898c867f055c1918067088a284427c84f51dcd0afe46289ad13a21b1c49342a58ac210e42ba85710d0227544f080f90a6e1b342658615054a113c22c819f067d0a964668157134214949c884991381094e00f800101b605a419a80d5055a0a4431786b703e2040421c800d0ae2059c32e86710cee094c15283510a060afc08e81130a360f94085932708a6114422a81e312fe14ac466897b13421d3c488452b823a29f42958543117e22ec45c88291152010c1c5452b82b2157c9d086e7238627d42d792528a070d442b0843906ca113c22c845b033e0d044bf833f0a0622fc414852d02ba32a2281c1570bba140c4de852b135d17764c2891b130620e42968323271d140e0ab85031246247c295c52d1851140e0ab83230d8e269c41e852d00be111219fc8cd1366276c363892c857f0d4400080db01aa0ab421c82bf119a270445189e11342055c2a1852b07921b343e5894924764cf215fc3510002036c06a82ad057e0cfc2a18341119621fc45d84530792232445885a50f8d0cfe00080db01aa0ab421c8571067e03c428d926307c90f76228858e86931b2c4a3893b116224d42fc87d0867f15d4309800102ce0cfc1e4921f022601645cb8884867f0afc19f81570692232c45f88b10f3a17e45e143518996131c4df43418a8614fc45e433f8d960afc2af87cb0dca1b9c91d8811067e232c3ce88b0867f051419f831922fe1a3a15fc52d0a622652152c5610aea00040b382a50a36044c54b8498854b15842b883dd092d094e00f86770ce2000406d8169066a035415682910c5e1adc0f88101001a197423292d9161e284c12982a5057e21fc45181570a862284366843909521ee43c185312492224215fc0010aea059c54b8a1f0266285c04b840106b50a9626584c91142263422f845706b604ca129cc6b0872000412982a50a8603cc18c81450e4e1ca494287bb0952132c26489e1131a1b4450f85f5078a285a152c1590872232c46686cd099614d4281853f117a113c2298455086e22ec464882900ba1694021930884a7056445a897912f6150c36684cb0a6a140a0f8c01f000205a430e80db267603520f7c235041d0406000810101b5067e0b48211042608d403941018002322400f8335000205a414880d50c5e09cc014c4eb248d00362ba800101aa003413988650ce9003600f800101b605a419a80d5055a0a4431789cb0d6e1874014800d0282040492641418b2a11742c8410186c2249446193c1047e08e44e4884100e2241c924805f1332015c2d480451b71003621c827702d207ac10987d9042208d402e80ff00e6239c10d8841130e1034152835109aa0034588819e8137026c0b481008053007c0b4800101b60cd406a82ad05221adc0f7892500521f6c032809b0203094c74d409b82d207dc0fd909880cb17748f84029803e000406d833502d2035415682910d6e07bc492862f1396230c2ba81670cba00a404d8971020203c4079889917f627341e48a9700c904068f8832302ce040449f826b060e033c1738309113217d416b89cd06821b42080c3230d9a055c15082e905ae1dd43b8872d0ef607c40a0409b939615d40b386730202273430a8065927e17ec55b902a8053230c00f800101b60cd40b480d5055a0a4435b81ef124a0c8c31789cb02ce197404d89710ce619dc08089cd138a24fc29382f50bf614f403282a10051026e003843913961b34461815702ce0af418c82cb057e06f44838c67127e0a8440982710436026c3c088410dc62a1a409c93f139615d40008167061a0c2c4e68615022617ec6f38f0283df05a40f782108fb7024403845dda30e3aba129c1f91d9507be04d8169042608cc07f802481f30bf499840298d96055c0b4868f100e204c59d8bb1028e086c02e81ef005102ce1e681b70bca164a032c0f101ea0b741808898805309c49ea8924803f03e4059801f139e0c9c0329341005215d400085710cba4bbc06d80d5124a0ab420c867b12e20b2c0de8145120e1cb47b2881f139216d435940f98166007c4e7832701f201949a08029000205a432e91f104fa256406a82ad08320a444b8835504a624fc1748a9901e203cc933889884a705a4156829106aa4cc200fc0f900ca02cc9a080290aea00040b4857102ce) (ReplayFast.packedGroup 6 0x3c54223482982ce078c4228831109220dc413882f037a16949604813801a049c63580830d6e15d42b8868102961e52407c90d110a35c456747cd905e002c42b479596a2145c21b41278aea020c31d85f70d1a1874006833b024e116c0f880d9050623b447388df11c2237444186cf0a7e2e9c0ac8c28850705a40b3823f003206ea0f8cc6b02ce024c048808f249a078c348412798d6003419d80830d6e1f7c03a8b5101e20034635833b01061adc34687df00ea2d4496c85750c7617dc2b0843902ce1f34003880f04e20b9c32580cf09320c440f881e3007e049c38f87210f2a1b8c4098841107a20e426482829027022411782211251049e09393b9257d07c64138893113e221c03181f0901f06dc012480782ce22149a890568fbf05a41088213256608cc94486908f9b15d4041863b0bee003419d856100ea03bc06c47c982ce27344888341131d1eee2fb8361249a164a346c0830d6e003419d85610aea114c23081cb00ea1794363868d0c76036412980ee8d1b18bc062868c8d8f15d49e4469182ce239c46888e106822372346c46108ba008c268d24d0281072e0b482370421020e0068d110bc2003419d8d11010617dc1b381690ae2072c02e87de8397020c2fb81cb06be0d9c0b384d103c2243a268c0830bee072c4ec868d001a34442d884d12492267a268c0450b5215920e5c68d02ba020c2fb897f001a0cec688874506be0d9c21c800102ce1eec3f38a6d0e3a1a441f5880700ba109440781cb09964b64945867103c2015c09b8ba70f99072e041868d0f761f9c38e8691100e0174407800d1a2210941f58a6d0bee25fc19d874503960d7c1b38c6b0ac210e426886c7007e015c27e81c70f911b1e1f5815d02ce077c34f86c70a621f363e6853f120226bc02284fc901f0d7c1b38167139213f401f804503be241a268c4cb09a212644db4807801a0cec68880830bee0d9c0b485710fbf083c1ee85d08d231eec041835f06ce059c34887df03c223fa3efc5f724911a463ef9285001a0cec68887450396020c2fb835f0cba492434847cb820a1a02348c1c7133a015c34f89a10b4e0be431986911122149c640899a8f771a340068d1101061eec2d88bd50bee49244ce47bb8d1a020c006833b1a221d140e5835f06ce16c421c81690cba0fac3e581c7044e01143dd8057101e1a7c3718f15010a09d47098e0300ba07dc10789288f970d7c1b381670f9209d42d281e10d3e24423e4c35f06ce059c0f0890c8f770fac0b381c7008a015c34f8f1504ea384c6fb89db039e14c43484779921a1694488468d8106003419d8d110e8a072c1af836702ce197434681e1105d1dce15b81408d1b17dc423884506be16c421c868d0d3e2122346c1670b4e0be43bc87df250a1a342fd80cf10651d1623087ca8397020c1af800d18d615c40e5845308b211745d28f4507ca015c1c6807516a24b643688675120e26644d58925008a018c93f8db88ceb15c41f2867511fa240447a935300c63acc01e8ede8ceb0e342b883e50aea059c82b867510560e544c94675808a49fc33a46d182ce2104417883d10720d061ca90568397020c0e580010aea19c423f85f70ac216442c782b107862fba131c2630b520b4e4b5845712d1098e175822f02ba0c5412384ff0e8a29b4916877304ea098c0e982d28397020c2fb85750c2a0ac40a04083801a34442d8833b000205a432e82910bc21f2c1a385f503962d4406b805d084a0d44138833f0d2a1eec635843902d2059c22b85930376001c1a08bb502660c1c180803f0da21be404189c9135e262c37a87a303451b464208835108a212441e8837107220bc41983950b4e091c894434186821f244228827109220f441c86cf02b214d4368853f09924c2a3e4c6f9113e276c4d7898b0a6a1b4436587c88fb7209c381884883970034688833b0bc205a42b881cb089e115c2e885930466052c10741cb801a344419d85e10f96059c0e5856304e21f4618587c780aa078a2b1c23104724dec2289384839700346888347067617843e580570396041c2b1836102711eee91984628e4f25444ce896b0e4e24da0e5c00d1a220d1c2fa833b0aba072a3b8c5e10b22163c119845126f50d1e2f085610ae2196c9518591067e114411985d0839701642f092d901e200343e585b118d610e40b3865d06821b1c0e582d71122209c4428c730f8d0b5e38186d11ae2203c5ed8844839703c42f085b10ac2197410d8343068e09c416d833f06221eec32d860f14fa1a3c403880f10221dc4536872305ae1f449dc8d71039620ba3e8c89f17aa209a3e5c57108aa177403485d08abb00042ae867102311b1e0b389db1092268436389108f8f415c02286748f7725ec4b5888d0daa23ea3bac949126e23dc36a88888e9f254c4d7896d12721c9e36786e7862a0b52363c0450b52415c33ace55094e392a2eec1690ae211540f785d08abf1b8c3d48a6d010a105c1f882748a5709ec6554503832a1be221dc43b0a4a3cfa27ac0070df11116212857100ea11842e84351884a081404980748683272442089cd17aa22643ef92850da10cfe2f0816902ce16442c783cd03750c660b48167046606ec9e1820e85eb08cc10842a5854a22b40318828857f115c1f242a580ce0184418425388c2155a0f8c5b70df10556230845d004904061ca896681f3))) (q (ReplayFast.packedGroup 6 0x20c3d5845100461f1e98885928f57003400c88410666020c959816700ea054c3e382458aea15c408381050d05020e1ee800d0666006442085770aea00040b4857110b20f940418075029608441b092170cf61a0c34f860b24b9020e42c8463079a0034199815325b200640b483dd1082084c93285f7018a0a4430e8561087215d42b881670cba1634122827105b60b9c33d82b5061e1a5424c915f0f5622449a6808317e60a749c093df064a27f441f89bd0dfe269a041c93f128a150404148919416235a42cc00d066600644208c6b10b210dc574815290b300341ee85f70666031422880230ae205a414880190aea059c0a58c050b2606ec1b088c6909305a4448484182d215c42e785cd084a0cdc228820f0466164a356c45108aa0094420885487bb00642b886ad07ba1732356c019001a15d431b86ad0ed21a340ac885907ba2124932489180de084a43fc913121a16d447a485982ce41e442482bf089e11441c6858522e9212617a8590857f01d415f476982d20ccc97642bf98d605a42b88ef92222464c86081f7124a247c1ca841112360afc8d2468d8d1a1da44e547c584b6478236dc169066e4812356c575003218dc00680010b220c5406b468d8f8a273c3108958862b0ccc68942f582d20cdc17a40838db61ab200cc00d01061adc34680190c5e0c545a888490b210a2e153828a90931f640ac83dd00e92106227936926c90d060b3887110ce0d0442b4315862a0034093830f0d1a020c00c862f06761b1c138884104721642420c315001a049c187833b01061b1c13892d9003218bc2b0857502ce210404c8057080227c434f4841862a0034415cbc5024d128e0008858862b020c00c862f0d1a1adc635800d0ae20c5425192490282163c1e682ab0fb211441e1931107ca01d45a88811102618cc0238795006a384a408c001102120a69a988fc902319c43398118901f00245d147df910a23dc05688568f93378c2d7907511b5011e36a804711091e567748ed507de36e2251c31501060064317924900a90c5604180190c5e1a340acc45f0b1d0066041800d0ac215d4000863b0bee00643388673094604645a880d702b202440774159801a0cec00080190ce219cc251811901ae2d442ba847f02ce020c31d82b50bee1a3435b85610cba1e540ac92b3061a01d413884510472009407741598ae2312416a8719089e224c41e89af12da254c4d6893902b2089c36780f70dcd0b5648688f9110a23ec41788f712121b3c117831502b203dc16a471980a6000408c8167172e1b543e487190f96141c72581d31be91f2e4cd897313a216a483a47c99c1e3824708850711e11e56006833b0002006433886730946046406b8b510aea020c31d85f70d6e15840b4840d00ea08441198a4b01dd1b563ca80410da91e56413804511211de697d81d103a637423a7c835048e20da391c83d02ba1d3a251c08309460062390c60b0d3d128e2ba8adb0c75006604186b7001a0cec00c812716a2128c390808f02651c86390805702651c860b4844f00ea0844380c36124cd128e0068a77024f15d42b881070f95006634681670032064409384a303c62d8402a44a38d1a00640c884a308a2164a36ac047107518ce78a87788b5f05a40b38e031bee14de0ca8d3e8947197400680830d6e1a3400c812700b231ac2b8816707ca128c22f88130a6e209c44288931146415c02282f90e66104441545378ae20f94409805902ce011c420857107ca204c023865d0a6e1b542d78b7c8a6f15c41f2881300b21974417890d12021e542d286771c820f5448440479ae2011c41744a38d1a1a9400c41278322036622b8592803315c40938677189215d4041863b0bee1a3435b861d001a0cec635865d0032113c22b845b0fbe01d45a880f105b6086c06c8053088f08e42c940d998d610e40b381e3100e1b440ac84470d9614d406c8907120223f429f8c2881b3059c82b804101b21cca223c16703c61f244d940d980824ee439087230dc6204404286330822169c4d74019800215d423f85f718d610e40b382ff00b2006406c883b133a26644d0889113361c5436785a71ae214dc82b8e4b09464e8206cc5f700b200642b88c49000215d423f8c6b0e02036421b805d00de203c44288a3044e3c5402282f9088d203e6b8880f121a244411785a505f6111a407c169044e3c5417b8e511c26380c22381f9125903662fb8059003215c4624816708c61634470888311a223a41ea8d710e65006619d8c6b08be11540f8869101b200649e5470182ce21144248827108620bc2d280470e661b542838e4a824f15d4041863b0d1a1adc006833b18d605a42b8865d024e117c22884570e0201544098795105a0bd4414479582ce078c40788851126415c78a80450f29203e0b381e31ae2203c420c9111366415c78a8794901f059c0f18169101e01741098b5101e21b54480806311e9204e0b3805503c620ec4ce89931342224438a85a71ae2415c3cac733081e3942093c5750ae21a0434680830d6e31ac00681670cba049c227845500aa078c3ca805d00de204c420883b133a26844b58891123a1c542d38d71037a384a420c16700aa078c4148841110a297c4518045105521060b381e31ae2203c488897b1e2a41d45cb480f82ce078c6b88ba705f620ac48688fb101e169483a482b844e) (q (ReplayFast.packedGroup 6 0x2044187826a868305a419d82910c5e0d02335c16913e2020c006833b0002035c148862f1546006413985750cd6185c24986150d2a138c2018811178a09c452c858e8cd705a44f88083001a0cec00080d705221adc109862f0c3a2a8c1d292d9003209cc26281670cd6138c4038a05090e269c49189bd169e16dc4ae825d04be3c5a243c1690426121c4d8886b123e1804058895d1e6e07ec735448782ce2d3c3f28a1914162574243825d1e2d282e0b38415081e22747464a0592fe24fc4a3885f127624e44a282a702b614fc21f81091112041c4a089fd8a464e42403c3cf0b16138c0b4821302ce279c1e388068cd7000400689f101ae05a4041833b052218bc2c78001001a27c406b816901060cec14880190d6e19ac000800d13e2035c0b4808306760a44317859493e3006413989f10c9e490a4fac55513f2217a4f8c00d003209cc04189db9372270600080d70df613b492349b982d247e24dbc1690ae2173410992651e6a00d473449ab89d609ca041c083003203ac13949a19aae20b49b38854900f1224403883f17e5261e49d886d112a15541798fbf1661238e0b491f11e4625bc48181bd124520fe43688e3001220fa4aec1671ee2452412d9076900f05a44048f230f56215447788d3016218040fc8f708f5705a40b393df079e2fca244c4e302d2059c46b891512764f7c4048f2303f20f3c24446db88562a8a041c001057e020a2aec96312ba25443668d0d12a5020e00c85f70b2a020c1af800d0aea000413984e30aba049c34f86170552035a2aec35f24cd0d0613984e30b1d020e1af85f7003200342ba834126da0aa413980830db6157434f408381060d041b387ab0b86489a3d5c5f70b21169e43a88570b4e21e23b9c06b18f1157624a861681074db415483410bee00642ba80830c2e047e24a8272810700341af808325ba4db4154834102ce0d9c0f085f70526006432e869f04e613142ca83cf078e047c271855d0d23251c4448949151224ec297926c8abb0d7c34f816706ce07840b48ac70dee2fcc09193df192220240e988d0824717dc1498895138226fc29a85fb02451556994934f10d9020e1a083670bee006404192430d6e1552041c019001a17dc9b68273154603c4154834102ce0d7c1b381e106ae15d40b4865d0296083c348855d0c2a16541e783c70146295c201804701061dd2348c0190bee0d041b385710baa15562f38590892b138c2ca434180020afe15580d681072cf43a492e11bd900660008083057e00641ab835f0bee05049e080d68033020c230845d057e008c2f284590ae2114c1f2801918d6003492684950aaa3d9402b834110b21a449ad80470ceb34e42bbc03d1a79155604185e508c2117415f8023249a11642b88453003231ac006857502ce19ec33c832d190e325c02a804706821a449ad85af0afe34d224ac0830bca118422e82bf0046493422c838d0ae2114c1f280190ac215dc2ba8001092a19ec33c82db093e497224ac46108ba008c22c838d08a631ac0b38f650d3e4ac402b82e7061e0d043488047100e0a8c9ad8555142e2fcc49d42bf8106179422c845d071a1184229801918d61584006857502d21dcc15f87ab1eca1a7c02b8355061e1b4402385e1042201d406281530c7e4b6432d84950cea1a344c38999136e0dfc71847ab8106118422980190f56003215fc08308a6118400c800d057e1eae9b781f0857f1dcc04185e508c2116400c800d1eca1a5415f805710b10afe22c84611e8a011c02b857108a6175c635857502d209c419983370c7e175403a87ab0322162434682bf1c0e38fc2dd8dbe8f5715840aa80ee8ee717dc3b946db86be0d5c2ba85710cf619e408882dc87bb059c6ad41f18aea15c433d832d0f55020e00c8c6b0ac20034000816902ce0f742fb88410106117c22d84550db60e3493281f1056a164c141823f0376024404b87c325b20914530857107ca0e346838807132a0d044fc8f6b1ec24b4c6e94341868221aa4cac16712b3483c83841f1803200341ee808308aa117c2fb85750ae219ec33c8c130d4a07c2461cdd30daa4b323d5c57502d215c433d86790222304c96e807506c20842041c08308ae00641ee85f70f56230c02988df120f164c474c5750ae228ac11c867b061a09c246fc1672439230e22b844f0032003412288c300ea231e50281529187003400c884111851eae0418457001a006442087ab11870bd42c947ab801a31ac00c88410106113c22b87ab02ce078c3688075118601044038245026e0d540a948c3a4ca244c483890d120223f447a8541045e4d4c03192008f57059c0f1859305ea499471d88290dab059c4634083801a00641ee88410bee15842ba81670cba020c31f865b0f56078c42c80470daa230c463cdf91c2a074c72848c382ce31ac0f180470daa415c2ba863f087222649328451114622e44ee89c9108a262c4ce89611656227c364854102ba13249c58533173922e62d489a30b6a2472451c1691caa380c7098e1f04fa4df244cc1690ae2059c109884900ba0f94399840f107a26bc4c985a926111b562ba863f1226241c48688f90c4a396c43f85b310922402023c6d5008e23fa448c1670ef2371a42cc5750ae2091409b8695060219ea3d5c16700ae0154185824503c20d6411c823102a6164c228807481070f742fb800d018a) (ReplayFast.packedGroup 6 0x108c1fc800d018e137413984570aea07c433886150c8a041c099464582ce078c2b8835d07ca011c322924b0aaa22446e78dcb1ba20fb447f464588e249520f8c50f08460fe400684dd04e611741ae80490aea15c431c85cd03e219141b0869f0c2e11c45f783b309851a2651c8847104620f441d84d90a7210ea2b2c6750aca20f41ea883a8ceb26bc1ea899c8a1f003426e827308ae015c02a830b007e108c1fc80c7147211741ae80490aea15c40b3865d11be078410d8a110462054c2e880f1048a041c08281270d8a1c9c3918bbf097e13045f78b5f06fa14e41ea85250da6143c3e0879a884715c4006835d09ba09cc22b845d02ce108c02a80570616237c0f08a110462054c2e8854b0489108e1fc800d0ae20d7426e827308ae0f9422e857502d2059c0f1842306c219d42e681f10d3e216430580470d124994109814b25ba1a0c28d92750d1e226482b468f920224342d989128d13059c0f188c28ceb108c1b0835902ce078c2fb83f9001a031c2b8835d09ba09cc22b83e508ba197431693890a9617d42e88351079a0f0c956858d25e61a245c780f125e23f6409c80470e4a19d400487da8847059c0f185f707f20034063857106ba1374139845707ca11740b48531249a191419d93890a9609c42fa85d107861a549ea8689029604cc02387250b5e108c33a464582ce078c00684dd04e6115c22e835d0ae2173404181f100ea49943088047048a0c3c09b461182ce078c0b48dbb1c2a1b544f58e04884717dc0b3800d018e14c492681e30ae20d7426e827308ae0f9422e833b271209c41e1869508461a221fcc00d018e15c41ae84dd04e6115c1f2845d0aea05a40b383f90bee0ad43088057019e320c94f826b0c1e011c1aa82fd249619ec2a585310ba2493433a868927aa052c3e48423982e18cc211461182ce319a1fcc3f9001a15c41ae84dd04e6115c1f2845d0aea059c32285cd0676033c3088613161a4b5c968461182ce003426e827307f215c41ae845d0c8a173406786ab0aea0004308867108fa0ee42614645801a0d74322934700e919160b387e102a50fe60a5814d01e20034063857106ba1374139845707ca117421c857502d2059c32e80cf190617d41078a550ba2015c94f80470d1e2c043098a0505921b1415384d90c3a12fc260864514d2204c3fa837d0c662e9c1fc468f8ae2174440892651c2a00f4721468982ce078c42b885510d2122441145558aaa27d4444454b8c5a1b12298c4dd09570f341394489808a49fc2d74423801220ea164c8790e062132041c169066e0842024c0d10019006621183a0801b05a40068019010609cc02484ed26da0ccc32782908093003404180490cda26e400c82a1938209ca024c01904e61314041800d0aea00040b3865d13b618740248465161e4a2c23d886501f6123c24684e516f2033c31b93dd085e19dc08082a11396251c9838135943204d489642a182ce033c15089cd127e25c43ce82ef0bf61fd4942868f0a62100c4cc42a1854e059c06782a1059224d453b91e101c61c3425542c982ce17ec4c789b3072a286409ac13520650a8634487f30fea1ee494284ab095247842a5853f0dee1a3c4d9410182ce033c438887710be219c43c886b0bf60e5450c912c809300344f880490aea020c00c827313b60004544863b018a2d4430e84c505921224438887705421eac9158867000e008c035886b087a04023d5c87704a201742ba84e310da185c99e86010ff6257437187ab0fb2162c42d88750b6e21ac035882318ca13f4003803f262204cc53647ab89c621b412885750c2e1eac42a4489801a15d4041801904e6276c0008a890c76031424484ef079e020c00c8273009200344ed861d16a2000454485750c76031424484ef13f2094430b857102ce2fcc54b85550162499c0998bfb060220fc026868100d6368254bc29f098a03845d087fd0c8e09442ba8617137e23bc3d5c6030f5527e614f84c5079e49349888361047e499c2aa80e105161c3c9048217937e2284423890f0a5e085a244c27313b6000454484e30b2a480c0db8160859300344f885750106006413989db00022a2431d80c50c3a1314164848909c627e44a3885f126a0a9c56c8a77800e003c00588d7106608fc92649f9803209cc271800d0106276c0008a8919060582321c643054e2b5a244ca7712750b2600689f1009215d4041801904e6276c0008a890c76031430e848114ee251c277885f091205a40b383cf051606ec4fc8361059112260418001001a006413989db13e22a2453b833b0aea18ec06284ef0c2e180c2c881cb09112a26276862f01ad2a1e4a989170b7225921a0d3110b29012600c8273009213b40144049800200340a580190682012421a814d04e6020c0b480d70522193c33640498032012253bc57502ce033c13586950c25059644588f9129e255c41a844b015e14bc005816494db213442b80411045297e276923c9497185c34f4a3982ba056c4114a179372035a1a0c00d02960d02509c30f024d284611d823100e9282e275858e8cd715c410292bc86830064139800d068203144e04341801a27c419d8019010600040b480d705221adc33583411906179a502c9e10e062282403c1fd03f647c21a0c66b02ce033c000800d13e2035c0b4808306760a44317866b003215d40b383410c26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c425c880910ba037c387920906a209f41fbcf051ec6141c7b4435191160fdc4a642d58aca120c4814217801e01ac2b880690baa003404984dd0ac2137c582858e8127003c139845f08c2024c048821684c7152c2c741f1800209c416d8a13023103e622982d4801f003406380f9001a15d42b88167001e07c418384870bee137c13182b504e631bc33d833b0a962d441a88270890f03e401181f1088f478c915434182d236ac6d7827d1b7d07c600780f9001a15d40f8830f0682091422392f1149604ae19d84df0255111e00781f1061e1a7c006800f03e22a8418780f90c1604e4223924900ad111e7b2858e8683003c5fd81f1801e03e4011800d0aea05a42b88167024e07c426d8273068218542fb8a350cf60cec5a8854b06a206ec9c24341824e003426d8133166a127a0f8c023001a15d40b4857102ce18649338a3506c20d7c33d81bb03e1003e07c8023001a059c007805500a60b2411e845903c209cc1af84df06810b2622382c885e717dc3e340898aea059c30980ce801f059c044800f019d0b560e58074801f022407c802305aa059c00782b50b29003e006800f011231bc07c802305aa15d42b8867b0d020cec5a8859305e6184c5508b0d07f3114c22c83e485e7137c2a582730b8a11120b2c16902ce0592044c08905e603e4164c023042f05a40b3858f02cb17dc4604089801e03e400685750ae2022426d827308a611641f2838d075e2c3424f81650c2a1a5496e868316a212fc5d2807482cb00342b884db04e6116422983e5161a15d430586810cf20cb45bd854b0b8a01d2044c5550592071c044827308b2011c4484089801a0b240e38089009203e40b284df0aaa0a646b480e10e1e48240e382170aca493c0b481670a623c7c78342f3801e03e4006835902a60bcc120823700ea114c1b4c27305ef137c2ca42f3801e0d8496e800d06b2054c16480f90aea15c40b38b970b1e137c13983510a9619ec34f860b0aaa00b444842d7804648aa164cd55011203e401188fd110a1f3416b82d502ce033c16480af23d2240a164c16705910b5e0b387df059335442bf8d4a83e34e242ca4089801e03e4024816710c20b244338823089621340118a39008207c416a88551aae0a5c04442d582d2059c1588c83037507c6411884d0082089c0e388670896008c51c885f05aa355c42a81f1249a0d5c1af85f702a64b7443b805d10c61b3404286e309fd07c61b0823325ba217443182471c11003e07c8023009205a40b380f103e217dc131800f10c2208c426885f052a0bcc16b81c7044e010416a8d5710aa16240dd823310ea0d8442d86cf063a1fb41b485550e42169a16bc00f02ce0b260f18856801f03e40f88263001a008c024800f05922c0416b864b0bee008c17b8f650f8d0bde011816711fa23dc3e68bf285af003426f85f701e201240b38fd91ad2078c47c88f7110a240c14c82f30d0d0b2600684df04e610e42fb80f101f215d4000816902ce1974316833b2712152c40885f50b624cbc30c93850bc2130c98881bb0fc6124444289110436102416b4263801a137c2fb8167019e0ad4135860f16020d54978812b8c5a152c99784c2801f137c13984390bee008c51c800f126a24c4444883314ee0a64020808997a20222007c5f701e2008c007812b111e010441c412b89be09cc0e38047089e1164178829f087228e429584d70256002c020848709a23534449889f04f609f431686ff114904ae17880f1104e211441e80ad0d9e15943a78111108614a429c92390255003e178829f004605a40b382c90a560b54007800b105a209c0dd80ad0436098a16ac167090e34d412d8d3285930bc414f8169129e223c41c80ad044e098e5f185651b8a09ec3f641f181f2008c024816903e20b5417b920304820d7c15881e507f2098c4c68867129e223c41c8935008202b42b285311b89098e02480f903e20b5417b802324060ac4120835f03ca0fe41648877108e22841318947044e4a42164c04901f2008c32e80f103e20b5417b920305260ac4120835f03ca0fe42958a390d9a13542878675104629b442f82270dce218c0888873238e21ec40882c90bf621e233ac16902ce002c4138833015a159429891f11b8a0744783456582ce372478581d11e5114c613e828a8a57218441a888b126202b43a0450f89a2121c26a86cd1472108c411884d08960222268c16902ce47c46b381d11a6d121e0b38d6b1af2074469d442384fa2b621fcc02302ce243c47e87df11ee215c3e68d4b1a9e09743e742f7804628e40b388ef11b2237442a882d11061b34153800b089602240f188d0811305a417b82270082022469b852b1a750b5607c8c3c84c7059c42388a10082078c48741f18b1e03e60f8814b029a03c41fc800d018e1b4c28784230ae20d7426e827308ae0f9422e857502ce19740f1804701f21744308926510221b1430a8775097e13042438b3d09322d3c4d340f9801a137413981f102960534211816901f107c636981f10a1e003426e827308ba108c4bf83f9018e15c41ae845707ca10e41d380490aea059c32e84d125ba1a04341833b16a2017403a8c630d3e011c16a85f50c2e2e5c39987190f9612fc24886751a2216c433585650d1209c493f829312a2098c49b44d189ba09cc1b0835f0a621342369c50f0c8b20ac09941f18a1e) (ReplayFast.packedGroup 6 0x267a1fbc9e701310916122931086230e840b482e306220cb41d58e9d06a307e4758432d82d23a7c0fc8eb28623262c2db898285e7161476b42e382d2350c0fc8d40824f003409384dd09be138401182a5842e1652144c57502d215c42a98c410d763d942e6421789ba137c988858f03e30d7c7a2412782ce049c7b2830d03e24f8c10b42638b06460a10bc57102ce173c44d856303c1085674281f91d05026e75e81f91d51019604d806483e300340938f6503e20d740b3830d0b2608e40f041f1824e0c347b2800f02d2059c0398213012607c49328e931d4e3b2c46f81e1177e0d9c11c813f05223be413e883512c2140c46c41f1824e3d9400681f1042a163a0f8c12704e60c347b283cd03e200349888591042b237c2a541f182ce0d9c0f0412b996601ca092c1250d5e232c31088b2824f35540b38273024e116452c92a6824f09cc007800d02d215c446f81270246113c03985530ba249242fb854b120d049e6aa88df001a059c02a830b03c208e409381290a961642094c5750ae219e4643867a824f059c6aa8055061607842b18272824728bc00640df889e10d4052c4b504e50266179858e81270a9445e883d00be247a046c8b5106e017c48c40819dee160c74940499dae1614749400f814a003c00680810126027c22f8b09011a026428a80df001e0204006808d014a024c04c809f0ac2117c1d08515029a07bc58484c30d56031c083857108b60f941c680490aea059c58092650c72184415a8a610aaa26547b092d31ed502662b8809f08b60f94584816702a62d4458680c706aa0d5c099826b0aaa26da049c081011a003c049827308b6026402c8107118d0266040809911be054a04cc00f014a0034049827308be0e8404c808d009215d428a84c3029a048c338830d0c7217dc1384123801a024c007827308be023428a84611602037e095858e812700fc0468081001a158426284db09be138426e924f024603c4083814d012601642b3800714b60b8c2aa8127102229f409480df10d221dc426885f10da186c43341298e1e2e8490487fd0252222445086491129049e0dc88e88127048c00684db09ba493c0528aa30125048e00684dd09be15840528081001e15c4556815316a217541ac8160814b02040468c13001e00342ba857108aa09cc04f80a5155a054c5a884b3096e0d5433d9267245e10d42a78058814b0034007808108aa09cc046851702450236040800f001a029422a835d04e6137c093808d13ce163a093c00d001e02040528455013e09cc2b8804d07ce048e25b93e4811b00340078081014a115404f8095024609cc2708a5b09be136c04685750002046418182db0562292a091c00d001e02040528455013e09cc26d808d000215d423e84e109be13141ae836b02d215c432e8b010d02049c309833b042a0b6c04484b9096e155436284310b860f9c027812310123c8c55e91c303ee39943b78e6282472a04091893a813f09cc270809e814b0234007800d014a2c0419d81f104e6117c230874504c507c60078081011a0294580833b03de003406385750ae21a0425c86c50ba2279c1218a5b03720b6a052c081014a003c19d800d018e023410b89e70486296c0dc81f0842f0294040800f067607bc00685710ba234442a584b902b209ca052c571011a15d434180a504e6003c230845f042e0b6c122c5f70b1d085e230845f047e164a052c00f010215c42ba8683065a07bc00680c70ac2029404fc0a1013e08fc52d41ef82d207ba052c08d048a020400685710aea1a0c19680c709b613742b0836b0972137c26283e901e201240b4865d0baa024c2b3805907ee296c7b282e324ca15547a38f7304fa3c92049c5610805023604085750ae2054c5a8832d0d05020600680930102138426e8aef011a137c26d85750b2a111c901861706be1a7a046c00d0126137c27084dd01022bbc9158167001a024c26d857509be184c067808d09c2137410b833b096615841b584c5001e01a432e835f0526052c93382dd0aaa1a4437b812319222024241825d094502360078081011a059c0f0800d0126138426f808109ba2bbc1af922a8103059c0f1800d0126136c2ba84df014a184c10b84b309ba15841b584e1001e01ac2b881670102033c322855506220a24243867707d21cfc3bc871511fa240c48788850c3623da040c00d0126136c2ba84df014a184c25984dd0ac20dac27084c5009205a432e835101120a2424f885711f22444481890f110a23dc14c85fb1e4609f4040449f801a024c26d84dd0ac20dac259857509be029430984e106a202241448555090e059c3bc448782ce3c244048ab712750d460938136851315d43098089093d02960068093042e0cec259800f09ba15841b584e109be136c05283510512121c18783090d2a127e2aa82d48513059c186828886a30294007800d0126137410b833b09be0d44184848784e208fc2ca43f790c2056c2ae4351801e01ac2b882170ce20fa4339800d01260cec25984dd0ac20dac27084df09b601a402485750c2e19144788555102212e436285d11eca238c1fb827d12c6218449889570c021f3a052c00f001a024c26e856106d601ac2b882170ce20fa439f86730966138426f84db098a01a4024857502ce0d9c1af8293014a0a240038a5b0562185c32288e30aaa204453f82d5130e)) (q (ReplayFast.packedGroup 6 0x5a40b3823303760d5c108409b813a15d40b48571036e037c04d821081bf003404e808106ba014c06f845508a61584951800f00e20034260843715d204ca0b0d02903ee40520acc1d703a24422091c8a900be20ba06fc35d04e6137c2708023047e058204ec00d01020d7404e84df0cb10276006808106ba1652029c00d01020d740078001089e0dac029809d026610141ed93d0813b014c0068081089e09cc27084df06ba0134011922b001e05a41ab836717ee037a029c00d01020d74227827305ee0dac205800d089e09cc26f835d024e027402940df801a15d459080df07b61b145fe409d847e48da040c00f0aea15c4040819f01370d5434f8c408103049c007816700f20204078809d0246026c47a88ad123e245c4188157063e151c2208227028e1cac59d86e3010a0104443816502b2245417882950ef630ac60c825d181d059600080d28137027400780790135056618383dc824702740408aa3001e01e400680010246044c12283a1027a056404dc09b025d05661228167122e24641238915060e478c136412586a23b5a091c00f01020274078800105b2048c14985f702b204941ee80d28137160c04d4159824617dc0078079013a059c0ac8e95025e17fc4954159824617dc04e8081001e01e4093815911ea22b448f8917044a24ac9ab82f10a8e1b3415b876b10b50566032825d013504960078079024e245449c88b1126223dc4a3812f02ae0c7c2a3821d0d9a4a743958b3b0eaa1dec17c81cf129207fc33985b91295048e04e808101e2003c03c812702d20fcc16d823f0486048c092809b025e09744a289391262300c46b412f82d2059c10a8e92813705a404d8ef6824b23d4456891f122e2454469892902ae0c7c2a3829505e24d0c59d81468247059c743806526ae245204ec0811546003c03c800d012602740ac813c813b003c0f88167013a091c097409d801e07c4049808100f2049c04e88ad123e246418f81c9044a05940928293052a0fcc0914225824e23d410d822504520b6c46989290372279a0e4c00f123e024c551800d02ce105420982450742098c829416591ea059c178812f819e048a092c00f115a151c0ab800d0cba27a44978be10ce619dc3168245125a249c495891b0d96149c21e84d50f09027600781f1012602045518127001a05a4403831d013a04bc45e88a9043a04944538181216e10448578159848a0e82092c127001e22a4049865d047e0b6c14985f7056e0ac4465885102461b340ad84d905e21dec3cf9231247604944678be10ce618743ce88cc825f003c0f88093010201e40938067120204bc0b282db0bee16440dc815901450596403809302d2059c11f93c511c2048c0c0816d202904be007800113ce090c16d85f703720a242ca409d825e22d2040c00f010202745838092825f019c4b6409d801e01e40938167096a02740078079024e0d24097816511ea22b448f89170a8e091c48a81c91ce203cc934888683930c7c0ab82eb02d2059c1658e6f1cda30340a38279039247aa0b2c16902ca0b2c0fc8e6e82cb059c0b2412f82ce246409781f902cb3af42c18e84825f05a40b3937e810302740078079024e059c097816509a2127c040833d0906240448f8953037a091c8f8893903020ac447044d1801e01e40938167096b3a1c0328eaf11ea074c764449f813a04bc0b2800f00f2049c0b38369067a120c480891f117a254c0de82471ce224e4079826d060e224a241c97f090623244ec890d12c224a40ab8547063e0a6c175821d1949120e0b385b7122e091c1fbc0cf12290cf64bb89190b6e25b20b2c00f00f200340b385f727124994040412f813a003c0068093048a04bc0b285f727120cf42c9823f04e10596006800f012609142c7412f86c200340078093048a00042c7812f02c902760078079024e003404e83f709064994197854b05ba0d841808059093e1e642c7449f80b201e404980471b5a00e46d3448380f2059c51a80591612024c0238dbd0b0636a21fbc09d07ee0034241827309b61374354448388b24994197854b24910fde007800d000215c41f283e90cee05dc379926486d339f401c8eba813b02740078079001a00041a4809308b60a96139817789c2034a091c9151272019c458409d801e01e4091809d05ba0d5c0938a350002016430880d3008e0a0c0bb409d824e003c000836106020164308804716120274097c22d01a5048e093800f054a0d841808123025d0a96006800f024e0b741ac82a48693059c04042a5a4ce28bc09742898036034a097c07900b21e6404980471b75049e0068127025e091626e845f04e507c6459895300ce245a097cd55024e07c404b800d025e08ee1fb858e825f355409381f1012e08ec09785e6827b2d3c032891e825f355409381f10116091400680971eca09cc26f85950372138402584db011215542ba8617009e29f42628007007e003c46f8f4505fe23a417385c3025e24e445889371292151c1a4412f871a059c09e812f1e1a3cf412e8f50827b219c447813d130904be82f812f0e361c7c59d923b051222fc49189a712de019c2a380f327290a261bf8482848b05a410985c7051107c6152931103e20912152cd55024e0a943c58289011e0da400643f789be09ca144c1690512084a152c12707ee003c006801f04e6137c15244838c92) (q (ReplayFast.packedGroup 6 0xe47ce4161900e05a40b38160810b003c00c81eb04e6007c0938215001a059c042835d08aa113c02b838d05b2048c40386d502b241c40ea902885b307ac09782d9013a089447f879507e20fd4768422583a2075c75c4085844a003c00c81eb04e6007c0938215001a02141d3824508ae024c02b812f05b202742db890126c601144c942d99de23bac9698610810b0894007801903d609cc00f8127042a0e8416e808505aa16a416c81eb0126019c22d88ba810b003c0938215003209cc11282dd03d605a40428093100e116c4c985a9221207dc85f4085801e049c10a801904e6089416e81eb003e05a4042845b132616a47528eb903f23bc2042c215001e00640f58273003e04bc0068053024e089416e82f10446175c21c8463107a102401f80850e3a1f9c4c1857f0bbd0bc61d085d7249e4a940b18b0285bb07ac00f88a91202019c2db812f054b15fc778428987561be2112c00f003207ac139801f024e0854006816905120b74178858b08a611841c683a10126015c097822511fe24043ca8d53104a02740fc92d31d6908961528993044a20f2178c1eb003e2324486899d05e20d7422a838d00ae089442242f1935e019c09792ab05490b760f5801f1642116422b845b135e24341d0809305b30a94097428980a6049c1398019042a003c00680010fc60a2422c93db05b90a260f5801f0ae20f941ae845508a60e3402b88c9121a21144ce805f008a02746a9401980a60034000857100320a243f1827305b20fe449442d984e6175c178891f06ba106c16c42f18bae09cc2b8840d07ca0b7622b83a105b3058c2614289824e006447a8215001e09cc00f828908be116c2308455123a24a448f83a10b520b5616a82d9231a104c8c042d9882a10448ce42d582ce0a947484289803e23d40b382891642115c48f809307420a947498e8d081e3a2a152c2a51d66074c77042a5854a074c75d840f1d690a965068ef0851320c447a8057123a2fa4112c04502ce49fc6494019842a06440298127001e0034250857502d215c40b382130466037c108835506ae310413980ff00320244039840d244e042c64f93db0b1e015c7ec82b50272011c1528ab123e200f470042158322003c00685750ae20854144840d044a09cc33d826508aa114c227841d0b9e07ac8de835d024e015c0298695001a12840b48167265e163c0b18fd9056a130c9788139008e0a945588e0100763762152c16720ae4b346e64289842a4dbc1394215801e000435d86b7266609cc10a8b49162e0c6210ac27326f6003c0068273003e014c09386b726661aec000816706ba170c22a844f083a108402b84c301a60adc14482710d2a0b540238aa505b2224439982a50cee0bf410a80371b52096c6d742a5801e2a940298127001a0dcc23882a485b323e447a812306810b560298301026614541b942898002003c999828901a50a968fa82d520ea0a9431988ba85ab25a44b7897b071625aa152c0f318e641d2144c2b7036e03ba114c8f710ae02c4481408185124c6c2fc894680a70204029800f00020a9411486b72666034a114c00f01020a9400082d500a60034007808104520a9411284df02ca29ec20c42d58556034a112c57104e60994112816905a90996212826502550a96114808100a6003c00681690ae2138415b82a5163204ac9a585cf05ab0cac99a42a58102014c00786bb0d6e0a941394229801a0b5411484e10ae215d433d8001001e020416c80d31a260d5434f42d9801a137c53d805284530204029800f04e608a41aa836119760a9216bc167019e121c79442d5801a003c02980810d761adc15282730002344c0bb42a59a26000458b8346852b1b2c36689e08103003404084dd04e615c41ae845d00a6260400780ff0ba246f41a342898c0a4c6a131c02502aa02442ee42258b9e026e22985d48103003417b8053270a09ca029c00d00a6181c04082ab013609cc26e8594825324e42dc89148137020402982ab001a181c0a04081801a014c5ba80810c0e09dc09384a10aea05a42b8809b06b20d8414880c9097212fc1398263057a0b7434f81290cf213c428b84990aaa08945c180592496479c16a426380a600345ba809b06c208a62ba857115b9089e2b0828d0985026e04d85710aea014c138832915b907c62a481488137014c0068607001e15d400081690ae20d5414880c9097212fc13981f106060c3c34181130a36089404d41f182d2014c1aa8291001a12e413984bf0192181c2ba85710cf219ec16c851b03e2089622d845705ad07c60b480530522003425c82730192181c2b8809b87ca0d7422a82d6810300342ba81690ae2059c9e282a9279a29141368635061219ea029c081024e014c04d80570002003c0068455054907260b4806d0425026e00681270102014c04d81f10391085645888f71112250407a91f483e32d34023835d071a059c06781f114a615542708273042a042c49d880d126e49fc966421582ce2cf43a482611bd907c60b3804703e1072604d800d0102014c093800f0002072415241f19baa160c6e141c982ce1154229801f008e184404e88f5125224742d48ac707ed02760b488071b5607e46d6409b80a60034040835d001e027404d884f01be01c40e49203249a4e241ac83610d3e04a20e4c00d06ba0d7c2fb81370b1e2ba4229843281bf) (ReplayFast.packedGroup 6 0x1e1439f800d02863eec18291270a1225ca3c2c575000215c4555847e8eeb1afc0328213125e249c33289188ed7161434942618ef21dac2c282608a0f25b44da866113650986283873f001a050c7dc911b218e147c96541cd8ede1cfc96382d104c207323b7c00d02ce4bdc80e45078ede1de42838b81007a3e92130c2611f89141e39f800d028600040b38fbd21960b444b985070b463d040678775226d1de6006851e8eeb0984499477182ce033c0068143060a04d4499476f801a147c3b5c73f001a050c0b38f7d203a4b2c81a47598ae2175409e47498aea000443284b30e831f0c06a473f801a451c00681670afe4102399c47f161615b431485d48e4b1c943938cd91f5d1c9e16682cb1ffd1c96867914705a23f02391cb13240a2eba390c23118fa084238fc45d04e51c6e0558c0726451c6620f827283f71c640fe81fb21091c6675081f91d691c5623080748e1f166c1f2841d04e51c3600692da8e0f288406d47038fa2078223cc27309be139423c45278ece1a74184817c860b0c148648b431f510c1618286ff05a244ba182cfbb059a3f8a17dcc3f03b30c140f2412d80d6008a08bc2fb0a4e03dc0ec811702591bfe16782cb21e91bf61ae91d08dcf16745b98c1b0dcd1bce006925a8dcf10a41fd839f0da712dc13946cb878a0e32357c2d10d5d1b162be8f868d7715fc7d7446d88da472c1c346af8a122cb2356c57d236108f60bc8b2704791aae2be8b768d531b0410785d48d3f2a4c349c69305a20b347dc4693a4523e9a348c57d0af615fc8264689a1ba1a1e2be9102869300d401c8e6c844b0d246d682251d091a0e1b283a0847b49640f2823d0ba11a0613482708cf7022c9c6465b854e038a15dc65b0576137c06b42b98932493a11cc239057119e6162842b1626147233bc4a7101519d60198daa8ce702ac3f14671894e2a1232cc1951971192600686fc8c8b1384139463589be186e22d82728c1f1324383460d91aa234c002460785624e0a027c04f257105162a3814483130aac0c446058a32046a1d9d1ef23a22de41d982728c03129c60445ff805a00e46f545f9a3de13fc8e845e3805a37d22efc1a515a5177624784b108ed16a605585a91efd16be56990468b5300e480f45a78b3a2eaa2cbcf7b007a3e0a2b2c3ff16d5158e737803b1d41141e283913f0a1644c2283c5070a1244e22aec2dd004915460538fce8a9f029c7e9454b8b2a3bfc2c74531834a2b22295c6930b1d049629581251d3914ae8e281f703f6429a294c64b16720fda287c0331d6d140e2f1859089ff138c13943af9c46377470482cf1c3509d623883ae8337066c13a4189846606240dd4235846208d453344d3851e036a268c64b027e165422e83d0898f0c943ac410989a6042225ac37927390d3e0ad834e893f131c4fe428185320a02177c2ef0aa10b5e24e82d6827b10dc09e448988a61ab2241c0ad0b2d0d4e27493b4853b0a741a94469814e288a040c48101010cfe3b8833e886711044f94409807e4b4a202c37908d107c619381f087f3116420143f78bd230121fac4e51fb10fce0538c3087e3000c94a43dd885a0e821c5c3030c190da627183648023004465740138026328a1a8c1951e010d062f58bee85f3192c2f486130612310a178c0a701a90b760f18239254d007622f801d1a4502e605c838c85ab15fc9eb421b821e2ffa10ac03d1d0907562bf8ed4824f00e486d41238072420206cc3370662034a029c0230392171c2c7401985320a9c4b1400f9f7216147be400d801a003c02984df0aea136c30b86130d2a13740b391e304d5003e093800f0ae2059c00c812305f2036410a83e504e611840aa845d00ae0e841c682d520ae075410d8cdb0e6616bc20888e08437264c45d8061107507560b3857107ca086c0eb81d5006e408a16ac8a912020184417421b8ae20f940b3905724fe1ccc2088992842b1bcc06cc27304360f3417c80d9024601742b885cd0d7605a4355800f042a46f4148800124f9086e00c85928247006400682f104360b7406cc1230032049c007800d04e6036416a80ff0b250b562b883e502d2084c47a891f123a24a42d482d523e60e841dd8245068d0b7610d81230032049c00781690ae209cc230815508ba1164039838d07ca084c1a3421b84361bcc10d801901b209ca10dc019001e003410d812b05ba09142c942dd801e086c095846104e5086e13981270ae20f942d8800f02d2059c21c85e10d5617342e886bb237a4f540f7820f0522015c10d82dd069222a4480882f121a23fc47c85470abe0d0418f872b008e051c078813686932d640e881d31b710d1e02b88d311ea24742448830824715c40f582f902464d242e84123824609ca19ec26b0c2d048e00781eb05f201e40918019024e0cf422c80d8867b15c40b383e5067a015c04b845f08c20e341888048867b2fa416c42f980320034178c35d0cb10b760b38e851d6a3ae49698dac824707ac00c800f001a048c139821506ba4e1210ac5710ba21184049412382c2201c02e81eb0032049c0078273042a1154227805702460564308421583d6024c22f90b4810b05840b481f7217e42dc85781d30822240200cc01903d6085400781690ae209cc00f80851466145c16e812f06d20bc417bc57f1d710bc60fc857f1d490b760b4880705ba00cc7d842dd83ee)))) (q (q (ReplayFast.packedGroup 6 0x1c1488990fb0a163ec2382c00d028607dc73e8eeb25963bea36fc00102d215c410980d90eed18d6349809f0ae218d42ea82d08d2700340008b5101aa19863b680d28c6b003c006866123e21a4c16791011d824e1c31a46939f5639c440386348cc3003c006816905960b347f78fa31d0207e431ac413123d0b46007800d05a20b2c16690028c3705a42b8821327aa46f455785cc895f00340a1896d0ae224642ea930300ce39f47758efb25963aea213d26711190f6e4038fb085a3003c0068fb1059e444a130c00d03a64a347db41d3a7d2003469641cd801e003416582cd006a3a02096c00d0a42003c0a18169197a47c44b982cb17cd027e006857107d2027c28e40afa4ca024c6a3409f8ae20fa41f2874904e60d94521845908b604cc04f84710b26008c006816902ce4f3c2c7937b0bee49341ac8c8302a61b0c2aa809324ca39a204fc0010e81013699c8952808702bc446400f801a15c4130800f009a07ac0218065013e0f942e8845904e61d2428e409f809a010c032800f04c20034851851d0e921c3a021c00f04c200342ba80010a3a074c38c886502ce027c007800d0a3a09840e98719000215d423d848f019e1dd4851814305a204b4035835b0266010c4b5896910a620dc49987511119010e04f800f001a147413081d30e32428c1ad813302ce00042ba847b091e033c0e683af126e2224021883285a3027c0c941d3813e00042ba800f001a01340f5851d08f609842b88b3302860f9403a842706d2116c4b4896d12e209cc1ca848f0ee1027e02681eb001e0984006851d013e0f6c0e980750966186a0e9c261001e027c1ed804d001a147423881eb000215c40b380650ba2175422c864527a61b041aa835704d60134933855503a508a611481eb037a217413fc96f016224ca0e9c1691e523c740fb8e60813f0984007800d0a3a013404f84b304e5027e2b883e5016a1074032404d84c200340a1857102ce013404f827f07ca0b4426f8a4303a50b46130857104fe0f94168924904e50b46007809f001a12cc28e427f801a050c026800f013e1474238896f0aea000455984a1123209840b4840d21462f1c1ae810b12d625f44b4827327a60dfc25784df21224464890827f12f1027e0068143009a246400782610aea000404f82d102161474440827285a300340a1804d05a225f404f857112da18d42c389770b9a16cc7e1803921a1074e0f188fb03a64074941903883a7074c86781d71c11074e0e981d11c3d18d6026800d028625b44b8809f0e0a25a41ca8fbb00724322168c00f013e1c140068143009a25c448c82610aea00042b88167178e14741f2896d08f60da4272896914860e5482b82c383c623ea04fc00d0286013448c800f04c215d40008571013e2f1c4fb85c50a3a0f9423d83690b1d027e0068143009a25c42ba863714a23f1c01c90d4809b09842b8809f009a109c1f241c9939e0e544c8404d813e0134007873f001a15d4000851d08f607244978661125a0b0c30586968587027c492804d0e7e15d431b861f1f8e0b4486a41c9801a003c13080010aea147423d8775021609cc43284e501e7163c2ca85c701be0724011409f801e1dbc39f8575001a1474000847115661daa026c00f04c21cfc0068575000215c428e878b08e22acc349879907ca01349d893d30c5a4922026c2610ae2003c3c5873f0aea003428e800108e22acc349879907ca4c0403c88ad05863e9475780f30126221c22d804d013d0b0e39f8575001e003428e80010f1611c455986930f3209842b883e5145e0e84182891b07564c0403c892305a20b0c739809308b6027c31a804d0c8a24ac44386df10b51e66006851d08e2428c5e3835d0f2b2474491837f12351e2e007800d0a3a1dbc130873f0aea00042b8847b084e0f943ba838d0ed51dd622884fe884f0034007851d000215d423d93e1060a1dbc130816707b60da43ba8a43084e1c941d781e303ae4d4a3bac00d000215d423d93e1060a059c24780cf039a4782213c00d02ce290c39283af03c647620b8c91f124a0e5448d400f84c21cfc00681430f0a003c213878b0f2a25cc4e2876f0f320b4486684a721aa1dd4006857502ce275c31b866113aa1d9c15a890902e225023bac00d04c2003c2b883e900022aa43cf877501aa170c3cdc4ed14151e6600681430f2a25cc3b782610ae20fa439f81691f4a3e443cc89090ece275433089d715522f1c3ba8927085607dc7394795801a050c39f82610f0a15c41f481670f2a1e6c3ce8bc712fa197c4bd876711f600e47be81d31f811e763cd82610f0a1e542b883e90e7e00340a1816912321e74284909703f207dc89e842b1d8d1e7e19d8b5108561b0a3cec79b001a050c48c82610f0a1e540b48f9103ee07e473986791f851e6e13087850f2a15c41f4873f001a05a43b786650cc60b447c887990f362aa45e38775085639cc0fb892d0ece23d23cdc00d13ca1d9c4894799801a074c39247958e7e3e9428490cc8eeb003c00685750d7e1b0c6538335067613b40b244278ae20fa4006857502d22ccc21383a300ca084c9aa89271232329c33286bf125d003e130857118921cfc006814302d2003c3c58b3316de02943ba400f8ae209841f4835d18920dac2508785081a1cfc006814302ce003c3ca897305a2340c86647958a1200e4866478b84c2) (q (ReplayFast.packedGroup 6 0x42c06c815304e6035406984b90521017e03080410002017c04692f301aa46f4000816901b2034c148863124c502360b4805f042601042e3808d06ba08ea046c00d0082017c5e38061000202343e192ee80bf0184020800100be1d043698430811b15d421880a5166e18da02fc0610d26010422987790aea15c42e784370cfa0234030804108aa11440118779001e00340a180f504c2017c4b988731312210c005935e81eb04b4046804108a2113c1c6845308aa1de4006814301ea0fb448c81f90e0903d63bc800f001a050c165897712e603d44b5408d80c2010422a84510046114c0b4816702a60d5c1ac88c080c301040008571011a2d4497980c5018e4fb40308145086e114c2e74061811a4bcc0cd806083af246c48e81cd87021a7a030c08d16a215d402080c7018a18fc9798061001e47c47388fb503ae09f420e83db122d0236030804102ce02340e68f7b03ae1144227838d1569075e13981671ef6139c275924f15690236046804102d2084c08585c70f3609ca0e6c08d033700d40308041001e00340a181691d0239bc166891903f239f420e81c704e61e144b984e109ce39e44b8846712dd02360308041001a050c2ba800102d21de40cd83f5140225cc48c81570a7a0c8c0eb808d1cee3a040a38e6f181a141427b8b3b03f23bbc73e8b65039a05141ae8e750872115422989690f0620dc4bb83ad0df102360cd800d02860fd4046804083af00340a1804107ea066c0308e71011b075c04643f5808201840068167028a1144227838d0d3e206400683ef801e0b3469243ed801a0e3434f81d300bf1de47388261118a249c02f884283a7161497b419b80c201040b48213033607340a281d307ab003c006816917ce47c20e9c00d008211441828169042607ac206800103a6036c2508ab103224e120e9c04108a205a410984bb270907362108144833705a410985b10082171c0068bc727aa1de40a18001140225cc4be89770a7a0c9c1ea81d303ae20dc0cd865f03990f560068143008225ac227814483af11540a241d3801a16940e6c69d12f503d641b800d02d2084c48c808d024a07ec1f783ed0a164cb475640618072003c006814300c203d43bc81d312e60b3c0e4c03b22010516139843109c213ac1d140f580c2003c0068167013e03d45e5827309ce13ac92781378b0a1a7a07ac061013e071c006814312e609cc030800d02861384273897112de119c287409f801a15c428e8c4880c3010400681430aea00040b4886504e61144227838d00c2147c085841d013e25a44b589190702049204fc00f001a0b3c0198ec080c301042ba800110ca09cc227800d028615c40b38c4908fa18d4221809f00c203d434d92690566319c446888518e61c9207ac933116203f44a0409f801e00340a18167179640bc811850b12e50186007800d0286096c03082cf12e6142c7974061801a3cea020c04100c2027c007800d01ea051416582cf22023b0420884130dfe0b443bf8136828b01040a28a651f5505160e68060826f4ab413940f5801a010428f8061135a03d40e6826081eb0034020851f01ea26b4030809f001e15d4000816908fa11fc4328273026e3edc7408fa303ee247c109936f001a010428f80010aea11fc25f93b0826f003400086650cc626d44d9876d0d362554123893881eb26b40208061013e003c16580fd04c218d445e404180c2027c007800d0ae2059c1f283e90082071c1fe81e3075e1c9448081d717962e5a020c57107d2027c02081c680cf07242dc8170808315c41f483e500c200340b4816707fa116422d84570a3a078c1d783a1060a019c10993d50b9a04dc9d884bf0da24d44020882880cf019c0b381e300c215c42e888f505a21054112406782ce078c030857103d6174416884150b6e08944864061813e00340a1857102ce25b403383e507d2018448c8145038e0ff407a82c2838f00342ba80010a3a219413940f5838e0e942b883e502ce0ff422d845701ea1b420a2c1670c8a0ff422d81e3106e23ec07ac063044901862b8806707d20f94006814312da027c0b4816704264f549f188fb00c2173407a84590c890186000800d02864bcc500857502ce0ce428e81ef10ca20dc5218061044903d600092f301e9019e006851f00cd03d630d80da80cf000400681430e1e28044b6809f12e61cfc27080f504e6051448c806707ea1afc31681fb07aa49244b541fb82d207ec77543f589c24dec1394145801a46f49d883390c5a0c640a040f5801a050c4b9896d00021c3c500854702d225f42578327042646f430d85b1129a051440f872d01e90516006814312e6003c2ba800102d21acc905865f0c3a09f4310897b197a25e41fa847c81eb05a49ea8327001a050c0a280f5084d1cfe000800d02861c3c50080db0e7e186c257473f8e7e000438780db02d218bc3a88213168e12ec2814751813e00340a1896d12e200042ba847f12e60e941a2839512d213ac130812d0ae224640fc87050e3e174239fc09f00021c3c06d82ad001a050c500816925de0a4419a84ae8e1f00340a1877912e6027c31a826116a225f44b68575018e03141d289710c7e25341a286250e7e1c3c66591aa8e7f39fc2088fec8e1f4b2c284919a8c6b15d400080c708fd027e006814302d215c404f86930dbe175431a896d12324c0c3bc89732176) (ReplayFast.packedGroup 6 0x450080430082246403c8071003e10ac2e1889b0ef22d143608977098a25cc1ab8359044614f40068143129a246419180430b62010402e800f0002059c0a487290e561c443aa820104f2060446d828324a234ac429404f800200340a18a01008616c4020805d0ae21a842a48327009e03840f887290e561cb43888755103e1acc0a2891900f2007c2e7842b0ef209cc4b9865f12f63d9447d821d0402066c4b880d509da29420cdc043008209cc262800d028610ac3bc8973085a25340008167094203241ae84df0966214c1b5897920de0d1415380e3072242f20a2c001001a050c500804100ba05a402780e1129a07c439487110e5a0c9c36481570086059c19892ef040a0a4468980c906be17dc15488db10a625e449984d90cb60a74374800911f6223441b804b03bd038600681430d42010c02085710c4a18844b8897909be0994139404f800200340a18a01064e152402185b10082017461c404380820004021804f01c2023406d40e1801a050c07086bf12fa010c4b8814514a218942fb89b912990516070800d0d7e013c0a1896d008205440a29001007244420a2c97d260616cc0e5897681c318740068143009e25b4021804100ba15d4000808712fa18fc31b808d0666031442980e1155a1f640e58837039e236a070c00d02860104027808712fa010c4b8896d0a7e017448c807526060c94905881d0f52068c4b4845f09d209ca043c00d0d8627dc5eb404f808601040068575010e038431f8bc70d860cec00f804f04e503860068143008625c4043894d0d7e25f431285410d9208e40cd804100ba4d544b484c904da1c641398779028a10e422a8453089e25cc48c883712ee25ac070815d045e14945b6426d8086000427680d68473003418983210d8625f20cdc00d0286021c4bc819b10c6010c4b8894d0c460a6c2658041001e000406d806f00d6246441b815d0472051411081ed0e32095c4994145808600340a1857500021de45b2812d028a25ca12bc4e723fd08e60b48167203241e40fc902c83db1b3412e82571961066e021800101ba035a043c00d0286010c4b88041001e00040b48167033601bc0358333123220dc36180c5044225f442986c9064a021c1488d130bee0aa446d802112f2294449980090712095c6b94087801a050c02189710002066c0628853099a0104037891906661b0c4be83250a8201ac41b822100ba15d430e8ca726aa25a4225800b010e1bd41a792310f721ac4254846509e614744b9419b84ee00340a1804312e2010402e800f0aea0004500854303361b0c4be832703e21cb440f81c70c3a329c90580d509da1c643bc8b65025a25cc59f8260838f00040b48c8e833700340a1804312e200045008543008201742ba831306aa0d5c19a8331029225f448c801f00e22cec396881f033603540e3828308fe25cc0f684eb09da16520f6c041001a1c6454e812d04c20d140a281f9094e31847f9850b2331066e4be86c912e2150c0ab800d0aea059c30e8ca7241616d44bb858907ee236c1368699043e24cc37b9298811b01e4198819e808700340a180431232010404682730336118422f809101be164a0cdc00d0286066c4b68043123227dc4be804100ba0004039883702a20bd406381cb11b6214c0e7c977001216cc37c419b811a09cc0068143008624644fb897d00820174000845508a6113c424883712ee280407084fd0dea2cec0f840e192d605a40b380450e4223ea046c00d028600042708853008624644fb897d011a2534190810a811b00340a1804312320cc4068819b033d010e020805d001a050c000857103d602343b680d112fa01e400f80711402027c1ae84c509c2136c26f885312de25e4153819b06aa4cdc25981f1085e147439483e70e2230d402180e08337137c1ae84b902a7344c2ca408d83d601040068143011a218c27080c7013f007c139408d801a050c4a6831d03d6010400785750002059c06e815b0532034c0a886c312fa1b240858273011a027c28f827d030225cc46d853b028a12fc31c826120de07e40f6920b10422ec417381cf047223ea0a2c00d022e00540fc91b70a16400208bd0ff03f24692085c00f001a050c0b484c5096e12e425984db09be137428e838f12f225a44b986210216051408b8fd322fa14248b341459fc246542849188822f0a641d5842282170a0485583ab2161029667990aa813f00340a1897d03d601040b4808d0a3e25cc85d93030b6a25b42298976811b15c405a841f08b601d2030c00f001a2b0c16582cf220d017e2248a08809f15d4327863a8083018400087410082017c1ae937300be01040308001009e034c0a9835906ae0d74139877309be029202fc04100c2000402780d302a60d641ab835506ba0234349805f07a6003c00681430aea059c9288023179e11542ed827304d6499c01f874909b6137c30b85550a3a163c34c848711e23d1451284a30a764c6c040917f022e2252027c04106ba017c030804f08aa114c04f8023097e164c155924d06b2344a027c04106ba02341398749096e12e426f804f05561652027c05f0ae20104006851d07ce09cc26f84db06ba0dac13b84a100c210340a1857502d2059c148835506b202940278c79032209ac30b877111c603d68fd8184814b01840b48167004622aa046c05f00c201040008169237a))) (q (ReplayFast.packedGroup 6 0x358a0aec0410216013c0ae815e83030c542ca415f84e600a40068575194e000406b89b906ce179a0aec043008210340858273009e00342b884a109ba0dac25c84b709661a7c182842f00c22a1409d86dd090a165402182d102b6003c0c88cb90e6e3ce20adc043001e47c416583d4825b0104085804f00f201c4070827309c2000409680d282af07e4130412d8082042c0278079081a01c40708043001a09cc26e851d0942090c2b88277266e0c14096842b247e0f9a096c12d187a03d2070c00d0aea03842e18ca70d7d03862ba863704e6000428681c706ae035427582830b2901a60af92f6809f01a402780e10081042e229871481c317dc000815101c209cc26f84ed01f3193c50b40e188c203e2034c041003e09cc02fc00100bd013e2c4804100021114027827300bf137c27680d4809f01042228043001a15c413984e509da13a4013924f0d3e013c2ea806b13421614600404f89be00340008a890c51010e020800d0aea0004021804f00be038435e8069088a09cc25c8a890bb101a6007800d0286017c4a680430082081402780e10d7a15d408585d90bee09c417381810b8a25dc367815702b601a441b815d00ba16c40cd88db052e1e0413d91f102ce2f543f387e90e3a067427e803f03a20b0a0cdc4f52499060600681430082055c0348837009e010c070857500be1af408585d900022a24139815b0b9625b44b8853f0b8a25dc21f85b100ba1ea42af81a305a5055e0068143008603842e5896d021625c429f804f0aea017c35e85d9129a16c4020805d0002280418f81490e561ea40d1896909d2051e07f8272821700340a1804301c2172c4b685c512ee10fc367804f00be253430e85b100820174000862d12f20a6c0858a0100e6055c2a3831f048a25a42ac84d50fe61ff43d18b3b0dca105c0a383d309f2147c4b9410b801a050c02780e10c5a25e402185cb12da17144bb843f0c3a16c4000815b018e282442940e1801a050c02f894d009e187402185b1008215d4000857112fa18fc31c86c901c20c842fb8919040a083413882e7021601a4063806f106e214c4b685cd241a162446d8a39053220841158bb0821700340a1897d01c2246402f8575009e18e431f84df129a0c8430e80430b62010402e8001140204ac2a4806d241625b440f872d276d017e027861d008616c4020805d001a050c000805f0686042c4bc81810eda03444be8a010a9230e2085c04f001a050c317810b12f9060602f804f008600340a185750c8218dc0c08bc70b8624641118976830300340a1896d009e010c2ba86410c6e25c4265805f0c3a16c4020805d0002077c4b4818102b6035407f89aa830315c448c85d1043e162c46d415b8086010400681430b8a01a44bb822f106d017e027861d008616c40068143000206044be876d0c5e25c44bc819b018a214c14381cf054e056c36684cb009e010c35e861d0b62010402e800d02862464222827300be25b4335853f04e20b9c0ef896901f6138c28e867912de25cc096846704c212a40fa8bb10f7d077e29f839503461ef4256405f82b61b34027861d008616c4020800d028610ac2e1806b0ef225dc41b8973089a017c24f896909c625ba0cdc00d0286013c0c0897d0c5e25e43b68971099601040218001033603540ef807900e2170c141859083bf013c30e80430b62010400681430b9617144b6807312ee0a0c21f88db134a31a20cdc001001a050c500804f030225f431789790d9a1db44b8861d008616c4020805d001e0a4c15682a910a624cc0cd83231232073e2e585c512da25dc21f8a088337150c0ab81490e522cec388877b04b20dc20c0c04f0c3a010c2d8804100ba00340a1857500021a84085863701a228042a48180821709dc0278631021506061938c3882171a840218041001a15d40008571021611fc23d851f09ca1c641f2814584e611642e6410b8082010c54a800d028625c407086a102d215c428e8973058a0d1465e81870e72475c0858273084a0994420896d08ba0e544b4410b809e003c006814309ca19344b784670fca0922070c6a1009e187402185b1008200340a1857103d60c9422285d508561de413989730a76482c40d923b0c9e00340a18273009e18742ba800112f218dc27083b110a5013e0218041001e00340a18575000215c40b3804f0c5225f40708919088a17541928273085601ac2628779106e25cc0ae82210216253406889b912e22d9414985f7055241bc4bc8a5103da24ca085c00d0286013c314897d008615c407085d5008210ac3bc89730a7624642228273098a0c942e785b1001e042c13e82790302482c46d881b0b1248ec3238978821700340a1804f0c5225f4021857101c21754020842b0ef225cc29d891900d620dc11084450b62017400084c7025a188423c897881c300340a1804f008201bc4b68069106e110402e800101c21da44dc831510a617dc46d89790456203a070c00d0286013c020806f12da18a44be80430b620174000894d01c209cc37d8969021625c435a92f90345042e0068143009e18a44be83210002031c085885281c300340a1804f0c5225f4190804100de25b40348837088205742a280430ae2173436485b100ba117422c896907ca25ac3bc89730a4a10ec30784d712e2031c431404f801a050c027897d276200340a1804f12fa) (q (ReplayFast.packedGroup 6 0xb7a008d26104e5003e0088041005201bc20681eb02b6010c0068001001e0e9c1ae80db01aa09dc2758b5b153a0c12007c041002200a4036840d001e07ac0ad8043001a4cdc182805f09422ac40c88195004a013a02fc041002200a4036806f001a2f1c2ba800101b60354977863709da09cc09587d926e5003e021800f001a059c5e587ff25e9013e021800f001a4d7c89a8d5c805300440208029041a07ac0ad8043001e00340b3804f0322017c139936f255a1b0418281830e761e44030862f0b1a192c316804d048e4d12030c5e1001a15d419f858f05560e9c93d85d880bf013c008804100520834021800f001a000402f83a1060a01842e2858900d2344c03a804d048e478412b80d680eb003402187250ac20dac03a40698aea12e431b4061801a15c42e6858f0c9e1b0202fc00d0aea15c40b384e90b160f3c26e85cd03121762027c043001a013c2fb81410b2a03ac139404f8052010c006804f00be09cc2f0915f00f5017e0088041041a00040b4805f0b2a137c32784ed0522035a02fc575000213a437d84dd0b2226e42e28636809f00440208029041a00040b4807300be09cc02782910972193c06a84eb0b29017e22f9384809f004403084df0c9e4bba014c011008200a411b81cb01060d5c198807308c209cc02f804f00c31654122850c809f00040274029802201040008061011a067c03983570052013e14180d2805301a4020808700860b44027802880d30034021801100c20104039806901be022c01783ae80d301042c8859300be051a030c041010e010c1688011001e003419b82f525661a3c014804f05960b348c5404f82b6010c007800d01fa06542c8859309d209cc1e6935f1ab900a647688f30b662382008c043008215c401480110ba20b4404392648023010c020800d0ae201a4008804f0a3a249c130806116660c12030c04100d2013c008800d0a3a249c1308719098a03f40218061081a00a40ad800f013e24945888ab109c2137c13c819510b6108c495409f88ce248c27184e50b1d013e021800d25ee01a42b8851d009e00bc1f383af07fe04da027c00d07de010a008c04300d2018420680110082017400683170446027c2d8842d08560c1428e804f03fe09843ab87531a061cb43ee84a5029223140358bd51085027e021806900c20044014815b001a15d416885b503f2027c28e80f708a24d541398ca709c61afc16340f781fa003402180f7026d03f6021800f001a059c0af40f7871a113c92783a3001a00040b38273085e124c27380cf033603543cf894a813f010c006835d013e2f3c34f409f801a14741ae809f089e08ea04fc57107ce09844c48381133501a60088043008200342ba800100d21de45b2847d06ba136c139809f084a113c98082d1071a1a7c07b85b513460e044c840f7808600341c681d680d3010c006801100821c643c280fb21460e3434f806912360e0448e40698086010421582d10e32056c2ba80010b6a07e403484b308f501a6020842b0f0a1c64006857502ce11c424784e5019e066c65386bf12950046014815b008601040068167125204a400880690e321e1421580fb21460b444c5899d071a07e434f837f137a123c067819b128901a6021800d02520044014857500021de45b2847d06ba136c4c58273089e26741c681cc802304a4014892902b6010c020800d0ae200441828b33085a1de4168815713a100460ad80291252010c030804f025201a416881f30216004418b8041001e00342ba85710a3a2744130871907ce03dc4ee86c30f3e1afc1aa833500e2232461a8ff512c203f444f924f137a09e462282ed0a5e48d4242869e81ef010c006866525ea3edc07b8585113e1a7c8e88132825300a402180410ae217444d782d1010e41b2085c0291252010c030804f001e00342ba835d1392129c0348129059e042c88b412986ba00342ba8fb502174d54653406980820034215851d04c22742027c1c3008500a60218041001e00342ba857102ce042c0278273005201e40a88129074a0c1403485d50bb2031409684ef034619e40ae869f092606720d1c043001a0e94182800f02ce123c0cec0cf23c2066c16582cd25ee379c7a5419b8086003c0068167156e057e5e58f7a82bb04b40348043001a00a409483a5060a010403c80010ef21ccc0ae8261131227141ca89ac825b0104085812d04e50576021800d03a504b6021800d01d70f1c03dc72500eb15f434f406982b6010c00680290252010403a807b00f2042c139804f001e15d4000816705a2021c31b80eb0b2a180c1d386fb09d6138c07d83cf04ee26e41af82a924ce185c070855517e601a424340eb80020c5406b80eb050504a6020802900ea090c021807902a2042c139804f001e00342b884dd09b612e406886290baa0b445438595048e0384158827101130c2404440e18252252a014c041021609cc027802900e204b425980e0805310340218041021609cc027800d02ce0544971815d085610b41828029094213741b584b30d3e01847fb8d028053010c0068305008201ac2068575000218dc5b280610052056c021800f001a15d40008a3901ae09dc4dc831506be0aa4010815f13420e9c2718b5b072e185c41f83170f1e1e4c933869923ae1b742aa82950102092c0c282e906a1057e021800f001a4d7c6af8d650432) (ReplayFast.packedGroup 6 0x13c42e87df0c86286a00cc575000203ec2588865091e13ba00ac089013a007c008800f0aea039407c86390216047c1c7827309ba13840a586df0032005476d803521c900562ba801f01f218e40088571023e039413984e1001e022408584dd02961b7c2ea809d0032059c00a858520f100562ba801f01f218e408f80e502160e3c008827309ba003c04484e1029615c436f85d5013a006403280a507ca1e5408b81f9002902960088571023e039413984e1001e007c26e814b0dbe17542a5406582d2059c0524019802215c42ea800d02d20264032801901ee09f48f882cd2186201c7564019802200344a9886112c625944ab894f087a0064366854502121fdc445411f81f20a82085c0f900022a8454f40f981ca022400f810b0556047c07c410b8aea05a414880d10c6d03e6006857506be0aa430b86988163003400080b1001d03de4bc862112f903960068001001e0224058c09d0fee044a04ec00d26090266497892b0c42245a044c00d06aa1a72035c00d0d39014e830803d2051012e9e38ed6803f4e5c00bc00d0d2d00460068017002209cc04c8696802301ac025801f00a600440b38017056a17dc0068169089e11540448023008e1a5c34e860b06c215540dd89a11a650266008800102d2137c3268656802f005c035c04b003e00442fb800f0002059c0f1806b0113014c227931e802f005c025801f002201b62fb800f000201ae13984df01f20bc200bc0530096007c00885f7001e0004229844f08aa015c011804700c21a947098489002e493417880d306b218c4689405380d6012c00f80530022137c13984550046114c3dd406b8096007c029801109be09cc22a8023089e114c09c809900ad014e025801f002217dc00780010ae20bc406b81071372014c624939a80a700442fb804b003e003c178800101ae26e431783f3074610c421b84531081012e9aa8010803f012c063800f0002007c08a8113002213b4139844f08aa0bfc1c5804704e6113c22a805508a62f3c021401f802213b4025827308aa113c22980c7001e15d4000801f0236014c098830b061e0c1c03082750c3201ac563804480a70044276827308aa113c2fb81670272015c2ae80ee803f0044276804b04e6114c0638bcf0bee003c00685750ae20c04086933105be28cc50e832f0b9e007c21b87d3097a3324534869d0c31012e00884ed04e6012c00884ed0bee003c0068575000205a40b38453089e11541c6802500a61fdc16e8057253e04e40308355060201ac0228ac70c32311c24b829108fe041c06d4045906623dc022893680d700340b38df71c3e476c6e8825b1265014e227845500aa0e342298011001e003400081690ae2059c0f1804700861a7434b83550606182c089811905f2052c062939927aa173c30888a3013a21fc45c89288087059c0f1804280971cf4008404380c2324a00bc14b006a36e2008c0f700da01ac01381b9002201ac1df806d004e03940218243001e00342ba800100a6012c0a6814b25c609c49f28ac10262474408580d7002e136c04485550c2e0b5c34b812901030204058893a825305a455f8e6b03ee3c9a085c57501a218dc18a404b808601b4035802702ce014c0c88011077e1034007857500020bc406984a1179e136c25c84b304ee344c20c835502264cc430b81390096238c08880f5026901ae02180e500da00044f3806b01a6165407ec2ab2405010e008806d001a15d40b380fd179e138426d84b30046042c021920323c60d7c01486170d32085c0888bf30162002c04682290945044649d8933122a23dc0de8808821701b42ca40fd81ca00442b0806d001e15d400083a301ee0fcc17880d7086a170c31b818081ef0044036924681cb01b42c7401180da004206fc35906c20b7a04fc35905bd01b6228827306ba003c078800d0aea000427584e301f61bec1f982f1029a037c04f82ab1a26007430e863714724b8c03689cb10ee26fc07b8b1d0222041c02a85010216228491286d7128d01b6007835d09d60fcc04f89ff27ca0bc400086fb05560534689861d001a15d431b92e301be03940368111079e138c275924d262203f4641886d0aaa0a2a072c97f09c613ac0078571020a041c1f3862b021626f44b7892310da240c111831705d60392085c3cf01fb03ec27184eb001a15d492683c706c2320c30b86991012020402f84a281ef25fc4e589bf13b2274c423844d093d027e00086fb09c6059c04f82a901e7022413540eb801a0bf416f409f86ba000437d800f09d60fcc178814d01be00342ba809f0052106431b92e30b21037e006857502d22f1c8de86370521027e27185750c2e003c1ae84eb05e2053400086fb07e600342c892e30c6e26e41af869900ea02c404f808700f61c2c47340b181024c6c2fd89be810f15d431b8617011a027c03d80870c3e249204fc5750c6e185c4b88a5110c609fc7ba408d82ce3cdc869825b2055021e0b48087213607dc7664087801a059c166816f20f901ee006914d23720b3488a4075927e24cc49d89151386252c4a48081062e14b4177406d88a2003c006800102d2059c08c91ed00520d840dd83cf04e501a616e805680c318cc92f405f8452217449180b11229002e48d885b001620c2027c85d0e2e286c487404382d2059c11980f30bee06ea020d05711e900a6006835706be))))) (q (q (q (ReplayFast.packedGroup 6 0xf94021846108ba03242f080110ae20f94039838d074212840068169042604f435f80930032012c008857107ca0e840b48213027a0e34543804d123e1e54412827d1db5013600883a102d207ec02682e300ca0492021c00d262600542b0800f0002019a01fc041002a003c000807b007e0fec200804327a100fe02f8169007e084c0208011002a01ec22d80930ac21a0c22b800f0002059c040811b0086290c0f1822511ea23f4417890d062201341448124810305a40b3801f25aa164a03dc041002a1584008800f000215c41f2804300cf046c01480ee8087017c0b4803f0426011c2508041002200342ba80010a3249d423884bf027a2acc35f92650086024c00c804b9d4e351c771804b1df1010e00a845f0b1e17dc021403f80820054008800f16262ebc0cf803f011e0d54608405f808e010400a8011001e003400085710b9a174419c86c1097e019c5d7845b07ca146402f4067802215c42e6800d0ba20ce400a86c10c5a46f419f4065881e0eac4c1404d865a3b8a023c001008200542b0870680870a0c2c94041802a1584020804306ce03ba021c011018e003c0a680c502960054006857502d2083c021863f26f61b0a021c00f029a052c0b4820f0082059c96a8011018e0e940628015001a18a40328043008e3aac7538ead1d3e1a8c93289b508ba019a023c00f02960314063804102d2059c96a814d041e003431480650086011c03d40438086011c0268081230e07dc0b0827d1b06065446c4081925e4d8448b404d82ce368c888926f20f1011e00883a5002a15c49328a87100e117422c892f123e24940b883e5082618948c2404380220e9400a857100864994543845d08b20f943ac827d1dca3afc0fc81708087059c6a38ef91d263b2c0ca827d11b1010600880c7074a003c0a680c5029600542ba816901ce010c31f8047041e019413880410d1a094c1e692650b26064403d80811dc63b2c13e804c810300441d28167010241647ac93a922550206008804d02e209f48c3407b82d247c401a8ea6808300441d2801502d201ec93285d708ba055423084590322283c3708081100e01040b890b08103059c0f180110ae20f941d28ee505b205c2020c16703c6201c2dd804080f73be401a9110808f02cc00a404380220054006857502d215c42ec86c304a61d142e893d5041e154c119826308ae0f1402b81390d3a011c021406b854a3a4a00ac01500d601d6074827280db089416c88f480d700544d5801514be09ca032c011001e00340b48571029a1aa202fca1d0235013e0a78078807f007c008832b0106067a00fc00d01bd00560368014803300440b38e93025e3a34745840f123d005e01e8f10802b007c13b805f002a004400785750ae2052c06883a500ca0a1c00b861301ca020401f806b0aaa041c08283e9003201d40068169009d01d6035801100ea01ec12d93ef127235246c984111b3101ee0b38e95006a40aa03ad137006e3b3201fc017003e017c13980d1079e13ba00bc05f003e034403282870c3a09cc2628011002a0a540b384e3002e033c1e485f5088e001c08180750c8621c4435886710f200fc4264075852a00444d888a1139626344f0803f8a7e14d46144017803e019430e800f00be09cc262801101a20e940a58333002a15d40b386150202005c0f784bb004626845f98074802f004400f805f01a20e9400a85750c2a04040068333001e019431b86c304e613140a5857102ce174401f8027002e279c1518d5701c62fcc3898939122a20cc3718432807f004400f805f01a20e9400a85750c2a0404032861d001e09cc262814b066603c40b380fd278209040038023014200fc0988075026a0a7c9a880e3015a2aec9ac40758022478449c8947126a0a9c21e896680cb003c02f8273003e03440a5801500220034314831513721b7c01482a9092a15d430a80110ae2175400080750102021c4ae88e111e616e4306401f80be0054008800f001a15d400081690ae2059c0a580d704e6136c25c84b70c2618a406786df010217540328107020a0fa43ac806b003201ec04c801f218a4e1c8da406b9e6e00d4735406582ce15d430980cf010215540948f3680bf003c006800100be045408d830105be0ca4069405f802a0044007800d0aea15c40b384f103262a841c793a704e6184c067808102ca01942aa810d097212cc28c83e50c56017c198815280bf059c067811100be0232032c2770942003479b8f771e9220042598f66803f007c0b380cf04fa0b340468930803f05a400f91f0809f47c4862801f859a426a00cc27f10c5005e0b380cf00220e9446b935d02690056006869d001a00442b88089002a000404e800f014a046400f82730d82019408980b100d6052c00b80190a320f943b385f50d360df430e84c502d2059c1b093d50816295c003804f18b901ae00f8089002a09cc00686c10aea12e4363806b01cb059c07940b18aea1384062863a814b00343fb4065801a022404e800f000201943fb811880cb029400680650a31029600f8089002a09cc00686c100321a5a032c0890162003c0a5806480d7185c34b406580d60c241b0800d00221d9c04480150d862dbc007801f04e61b0405881070c3a131404e857502d2059c10784b90c76031434b85f50c2e13fc249859501fa001c0278f2b21b2431c3e2901e809f) (q (ReplayFast.packedGroup 6 0x3a120add01d02b300bc6f641578b0a054a0aac59d0e32290c1f241538afe45820a4c585028f15fc88e414184b632b433840a38ace1c04051413d827a16749b585850072047a09ec039005a04e62bf8e12826f160c8b241338afe440a097c57f1d9104b62bf8e1e8253024c718400b87f61444005411f8afe437a08bc57f1b71044e21486e70e860e7a05ac3ff016a17e2088c3ff26420f9c172838c821b160c2bf918e821700b4084c57f1c71040e2c28102820f15fc89441058afe3b82081c57f22a104062bf8eec81fb0f0486c40fb815201aa07cc1fd162903de018803d1bb503ce2f4864b0f4903ae101921881cb0f742e9858b1781038e8e48a7481c30dd403e40dfa7b20edc00c40b389222bca058c64b0bd202c42f4803f0d4e13042e483f68163130465340af84b6092a000c001096902960008bac814300042d3409d8002486a04cc0010809024e000922081230004571408d80023082044c0012429021e0008a30810b0004939408380022eaa040c00113bd01f600087b680f7000494b406d80024912035c001177900160008004803709dc00d40678af63e1a030c59700c20042032c583275d018e2bf8ff080c315fc5aa405f8fd64ba400d404d8d8a3dfa008cafd00b60042025c64b0bd201348ea81a9034e012c24982f8809b19fc0c590a917d5012e14282711492063a024c4a71481011e35e8015851a18e2008cfe7008e005400880b9078e43ca023c57b1fd5006600083750bd2192c3db86eb0b2a0d5c15582b10c7227bc62382e10d85005600c8fed1f2e004457e8fbd008a00547eb404596ba1d1c62f92c4808710540fe8ab0807f00043be4029800215e200fc2f904d6310a00dd1c923820e646298184803300047f2837b08e500460088fca802b00440288fca802315f47f3400f851e28fa006c0010709002e2f9840b080e1244246859d15522ff2004c2cd0e69000600a80010bc200442b88015000211641f2800f08c22ebc00c845d00460e340b481670426002400589a1001a17943818346801b201c171400b801200440078015000211845d7857108b20f9422e83a102d2084c09e801b0032008c120924d05560ac40148a8701c2091c67c896c801300440078015000211845d7857108b20f9422e83a102d2084c09e801b0032008c1c6800d0aea059c005805700121624120924d05560ac41af80290c221a7464a80450c2a354c3a7807d26e10026008800f002a00042308baf02d2084c2b8845907ca006422e8023074226846a38d911b2e0024208883c80170054000846108b2059c3e88f4500030064000801b001600442b8801508b60f9422f816902ce164c2c7823f0bee06ec0488097042649946aa8611003e3bc474984091dd5007e0068167003e018415a87f70d2e182c2aa80351e69007e01a91088017000400d8019002a10e4008800f001a05a42b88a39175e084c932800b0592115c1dc83c3079a0f9409e801f007e024c004814d107a20b4418884b1046211427d821f0a8a0c9415187dd240e48c417386b305be0b0441b403f82ce0122004c0110012247c46993811b2210446cb4009802205a4031886b11c200246bb81f71b05007e00a801900160b2422b816705b9002e008800102d2003c5d782130036499400c803f001605a4109800d02ce010c011858f1a8e35dc6c48d831b4a17dc0fb82cd0376007c48c4043802a00442b88457079a0f946a380371b2d006e00686c30676006a005c169000200440078baf04264994005816700d5002e008800102d2003c5d7821324ca059c01f8007003200542b0800d0016010c34192490bee06ec1b0801f008e0ff434e8085222643bc87d84110a0d011e005816102d2084c308815900fa20ba021c161002a00442b883e508c60ee404280418afe4422005c16904260054005883108ae01f402b8610807f00040b48011001e2ebc1098019002a00340b3803f1342010422b8057044a024c0a686c324ca1b540ac807d02c220c201fc019002a195400081690022003c5d78213007e053400d80ae807f05a41098011001a059c36192651a8e35dc6b78d891b06369416681f712324d5c07589148003006400a8011001e003400081690ae217342e893b10672006c0a5820f046600fc06b862d0281010642b882f0012234201fc015001a19bc0a0401b8032003c00680010cc20bc200cc015002215c4020803f01ce006c22b845908b6009400c85cd0ba20ce418c40198022010400a801b08b601cc2b0845902d2059c10980930032290c0f18225120222a447a8c2f1219006600a801b08b60104008807302d2084c04980190ac21a0c22c804c8033005400d8457007e116c0128011008201cc2b0868308b2003c00680010ae2059c92783fb0802078c9e8851908e24a9406d80cf097617440498019044a227447b401b807e00543658041007e010c008857107ca00540b4804701fe006c1dd804b0426024c026c019009a4994179404d8082003c00680010d7e1b0c1da828d0236036c25f851880970044007800d000205a42b885cd0ba24f5419c82df0aa6044c02b8138808f004400a822d08c5010e008857107ca00540b4816708ba0554230838d00e6178410982dd0126015c036403f808200542b08011001e00340008571008e00fc22c83e5008612fc28c8066808700442b8801508b2) (ReplayFast.packedGroup 6 0x19740178de907fe4a3c8088c0b0942129c80c8c750a5102de03381f1016e0194017832f1bf902de0f88067067e0b340fc81ed062e0ffc8e891ef251e0e9c1e1848106421b6413b80b6868700e46eb433f805e37b4197d1d123de0c761e1849280cf07c418e81ed00cd0c760f680391f11019e01c806683e3409c2bd902b065e07b47bd831d03e2006401683c31bd6124c8f7432f892247bc196cdeb06260c9e05585130b450c96813857b20550c8e81f84a70d461abc541800c86430c7c3008310863f00e47c2431da00e3dec816902500ca129c8178b850f5a472401692c51bd60e9c8e842b9805e37a20f8c3cb0dc207c42a5864f05710c6e325848a863300bc6fc40f9882a03e218bc03903350c560178da8862700b47bd431180723e2a185c40d17fd0c169758bae860715ec83b43018f6a2c8a17ac2e905fe00f417a42ff807a409217ac2e902650bce0178df285e30ddc174836d00090bbe0188dea85db1d945a542eb8b02161483142e9815201b2173c14b143d09be2c6826e83f700c470b40f781ee07ec00842e58592389c01790da859300f416442e38af63952170c57f1b3d0b7601e81ca85b31614804428b810a004212ec25d04b60a2a0d6c1ad02f10b5e01e82d380720042168d0db059300c470542c7a5924072161c5810b0a40aa160c0390213042480942b59a8a0892137c17b164e194413742a7854e16042be919e854f45642bd915a854b45742be91a0854733a485042a188364aaa14fc039203905be01a816e853b00e47bf429b80723f4214cc03500663e9a14bc25b1e410a566739044852700d4811428b84be405a12ecf0704ba3c9a144c1f703890a1613e8d1a85070a0c76a857b1db10a0e2be8cc0850315f46dc41d7806e075a13fcdb90af636f2135cd2704d509ee7a7857b1ea109e68bc857b22dd09d68b9857b22d509b62be91ac84d7447c2bd911c842b00dc10a426584ca00d480942658b0a15fc01a90de84c74394130c57d221909662be91ae826f1a4412c8137209109662c0858520e5095e0188037007a36b2129c037007a3ac2124c3d3006e158a061c0c313d9091e2be8e9c84871adc9f5422d863608b211ac5e917f1037e1b082348097012c06f400186760002120c5310aa103de01d80f6847f144c38d40a586f6029211dc5f10bb908e61198606845f115455c411f82d6047a116c53b277908ae687900a84534a84804413d806e04f2112d0e30af6437a111c57d1d4908862c2857f2149087e6849050843b473474842199c8215f47134217829e046a0f7c1ef21b5080e0538060833b44cc2be911a823f047c053819c8307060c8fe8172827f307c66b813e823f01ac08f41f5807a431a08fc1f50b0a00f408f419d80ca018401d80390339080601d806083ff15fc8c041fd80c200ec01c90f6824f00ec09341fb807200b4707401b8d6e192c00d41f580ca07ce2bf8ce4807f17ac01f41f1879602e20f7c57d21f103d60c280f50e760f643d941ed86ea01ea0efc57f03bd078e2be90c683bf160c8a141d7807a3ae42be8eb083a715fc2c1910a83a315fc7ab41cf86c64b3a0e6c57d1d71026e2cc86b701364efa0e5cd1f218d071e32583f7171618e20dec5990111067e2bf9132803719b431c84a1003506762bf90f882cb15fc2c191a882ab15fc2c18ef2827b16140ea41378b0645b2080c57d1c95019603281010fc60192005c5f30a2216742b583e9001611dc1ae924e820317cc2ce83f080cb04f409b8155020201942d7815f878e474209bc10100ca04dc09ec13d00ca04040178df4827b04040329024826f41a42ce8111255104062c2813d0a2e2a8c574815f02021b6c03281370dde0f1c92784e50a9504f609e859d02ca14442b583e9033a067c2c293db0d1600bc6ef419d82ca04f40ce856a833f05942ce8511189215ac09e85851f4e4ddc9cf86ee82cb04f40328062820304f408081650fc615ac055819d87fe2ea20b2c065027a04040b28ae907fe055a0b2c5850b3a04447e6410180ca05945518ae90a2e057c080806502ca00d40ce4137833e04da0cec51715462ba40af813282cb04f40ce8165006a067609e8e71027a00ac6ed415f815628b2032c06502270de403d41098b0a047a032c10902be16740328113033a02d47bf4113821216740888065022506760af80650d89020e2428efc80cb057c2ce819d010601920cec15f175104e67e48b6f1fa104261bc807b02be042409c819b805e375a09cc37900f604e20a0c4a107e504e6084815f1ef504b60178df08227057c2ce83791efe16043798f88821304e40ce819b15461b6c0848113081a16740178169025a15fc72a8e5103f20482089c109033a16740b4857f219e44340a08f328213067409c8113037a00bc08441bd8272067408981bb8afe43b20cdc15f0336069e01793ac833b04e40ce85170296029c9e841a382964f420cfc59d06f21bca0cec15f033a00bc0af8ab4833b16146ef419b82be1aea09cc19b027200d408b419b805e00ac17b418f831e00d40178db0832700d4767418f9d6200ac7054165805e369a0afc18f02be05942ce80b4831f00e409e90128317312c8214189a4463a420c0c5ef0b3a02220b8ce8b16de3a4a0b7d02116de40a20b4c5ef0111059e3d88791094e0dba0b2c13d0bfd05860168dea82bf04f40aec0330072))) (q (ReplayFast.packedGroup 6 0xe410d419f807a067a10dc041040603020d3c57f14f1056e0798349008203cc01e82f281e701041b580c100820d44597827702b6080c079901d0582316c3d040f381e20b5c020c0f3021203cc020832301820b548f740f38646030407980a7034a062a079c1a700820c8c06082f5053e086c07980391f7503ce2bf8fc10e4a45042848ec5228a160c14780f32285086e8e891ef09c6086c24c429f818201040d3829f0645086e8e891ef09c6124c38c821b01fd0a7e01c82cd0afe47448f784e3090229e412d871916a613c45ff41a781820c8c053829e80830c8c0d389e30646069c0dd832301820bd40d38349068601040608323034e0d3a020c0410afe3ebc175910c834f0d0c0d3832286a700e46f1434f8b0615fc9eb80eb22150d262bf910e8687029c060432381820d4417ac20b165e10ac065807882b7056c8174207a1d243ec17590fe8353019c82a40eb840e03ac0d482f904e10bce2bf91a283e300f40f840c180da03020f8c02f1b9d062e2bf80391f9d03060c580c12042161403590d8834715fc8c8418b947603041b0803d0b0a01ac8a740c19476062c03080c1034600ec87b40c1831628ec060806103460b040e4c1c90076142479790cb059e096c5b38b5303e243f2160cc7100cd030606081a302664092060c18b1476068c160806105e600ec2c280c121b50bce51d818b0346018401d82f2815f129c40b87b50eca09dc05787a113c502be79d80af21ad0bce87f9101002235f42538b850f5a4724035804921b50b060d18a3b03160b0c7bd41a394760b5c0c5c14b1476146459281a3022a04c40c542a19c2600b47d741a78072069a14fc57f00723ffa14ac57f07c23fc2115c02f1ca5087e0178e5683e312040f8418b94520b7a0aec03d05e5005e2d8801705d2019c10f815c8107167405a800a802f0a7c0418017053e0852025d2552495005e10f818b002e012c14a859d00ca00fc115404b8316087c14f8017052a012c551832305422a6c1a983bd0a550a7e0c58017043e04241ce803d0529087e028818b8316019c697418b80ce408400b80670316019c1b0859d016a04b20aec21f2085005e00b82e900ce0574821801700ce087e1748c4a82bb005c026806705d20d3a026c0ab00d5005e00b8343009705741a48f7a802f0d0c00b829f1ef9005e00b83430582013200bc351002e0bd4503905c802f0d0c10f8351140e41bc02580171e11012e03082cf16ce33ec01d84a120c64c940259064843f0d44817803d20ce10a433f821e86d740841b0c03d20a50d460338343069f315c7c0432395ea0c8c7444347807a4082041c08320390d0e1a180a700da019c0c5434381e2019c035805122450c161828b12867f0dec0548004865b10045f44327875612146044323805637ba18fc0e909720fca18cc07d026d0c5e01d905c85d714241678ec4858700ec8114067801e019c16185a9021200e405586c48587003c2ef8067001e06ac01c806715ce003a0f8c1a9003d06ae80f81a5204903e6401855b01f1003e007818d86f60012007c00f062d020e01a8e86801f003c812800d03e1003e007808300ce06ac0c6803b1ef5063680f840f1e1212140c6813b205a128416185e90c9600dc31d8e85050e0fcc00f80e9092d0636253818c835700f4007418d88d6495c3d6400f831a003c00682d682431284604400f863e020c00690350242419401a802f1d1a37cc0a5807b011615cc0398071081a07ac007900f05d6192c0e38bed06720842090c4a7006a00bc7468df30296022c18c807300e20e9c20681eb18aa04840d5900e863f019c00690448107020c18bc06712b1020e041818d80ce0422041c03d062e019c16b831f053a020c01c8d588107020c25084a7031a00e47bc8f7d1f1601940fc8f8d102a160436c8f8904ee48420c6c083094e128401c8f8b051e063406b8581056e321400f8f8881070eac1cc878f00721d84041846a862f044c01a8e8d00ce044c8228d6d0756417418b8d6d07560c6218bc14b0942129c18b8b2920ca403c13b828d03f22d6c206872286330e643c7876108d6121478843178942129c2699064862700d418a4311a5ca2ca217fc03d20690ae617f905c80cf0ae40339023007607b47bd430386ea01ec16b42b980ce00f4035803915c907c601e905c82b700f4833406780ce056c814907103e20c0c24891ef063107c6181802f1bf207c4835415b86260cbc0ad41f187fe334c1ba8c0b0942129c15c807b0621056e033815b06260c5c191802f018200d46d48343072649e405381f0862f124419391ef062d0c4e0ad8313065a00bc6fb815fa3de057c24c431382b6019c19680351d2200bc1898df6865b056c196815f21e64742196c57b005e37ea189c3ff147611d41c691ef17fe138c38c415ba04e056c1ba831307fe15ec81586ed251e47448f7902f204a120403d8f7b02860b3c28486690b4216ac2d68b6919ae2be2189d0271bd615ec815832d06460c4c0168c4e8627019c0608deb072649e40158e8503e20c4a191c561078e0c86329852a83e303bc0a58469116e034a0add01d2072019c0ad83ff0af640f4669928f208240dc19180b7851e03ca033c1f100ce02dc80a806506320ffc8e891ef251e0e9c240906b0c02302483c84a1057317a429440b780ce07c405b832120361bb415c43218bea) (q (ReplayFast.packedGroup 6 0x2de2be8188813f02dc04f80bd010a047205ec02f016f0bdc04f857d005a02147d7409f813e02dc0d28100816f027c0d28686813f027c0b280bc813f02f4080809f017a02dc0f8c57d040d02de18a8485016e09a205ec687013e41ec17b857d017a062601890f8817b0eac1bc859d1e6612142c08601016e00b405e40b787562a8c574840d07d629d43c48386813f027c08080b6829b310c7fa8c1c813f027c08a80b6813f027c13480b6813f02dc04f8113029a00bc2bb414d875607c42428581181215f40178e57094218041be817f059a00d401e814d1b6a391460e83f309ce310a0b2c02f200905362508dbf029611a41f98b29143e0ab4275829106522d8a05bc687016e099a05ec14d1f6502de17b8e67090a027c05e81fb016e00c46be40b78bea0eac60486010942059401882e7016d02f62be802b013e360473384850756302430084a106fa3ae46a2910d183a0fcc04c84eb0311027e04f80bd04d300bc08ec0391b1502f604f80bd020300bc08040bd813e02f408ac02f15e102f618a8485005e0a0405e82bd059a160460882691cbd02f6128824d16a61d8c2788709017a047408c811505fa053c16f4321806a3702140c03505010c56017857d1ba1027e04f826685eb38440168fac84cf15f4150414d80fa3ed204fc2f51a8a09a41338c11013e09c40a6931d148a4b9a0fdc58103f50c4e75b8eaf04ca3afa17ac2f505ef15f470942f58afa00ac75c42f382f22c9c3a6802085df144c16240778baa00a42e886290bfa01da175c03d005e389a014c37b00510b568bd857b22e10b0e208841322a5014e029806c8583069400642b984ca3b6a14fc5810d5907ee0fd90fc853b431c8708eb10ad2439214ad15716de458a0e6c0370399090e0ee817882e305c40b2404985da1e4c0248d9c831b08340a88070813717ac0bf86b70c96063431c81eb0486026c218423f847e33aa149c23f22a909662c08258851f00d4141426585da19c212bd2c322c108fe2c0857b22a108ae03d8fa8837701440dd90ec843b16749b5421b808a3eb210ad0f7008a43fa105ceb7008a3afa104c2d70585081e017803d1c81059612b81651d69080e1668a4c837715ec87841898ac20c820aac155031105c601a81ba80a70ba456a403380a600ca0aec2e906d901060208032822f045c742811702ba3a3c0b885ed05d23a2c033837b007a086c746415d822e087408b815d1d16019c7428171042a3a342cd80991d2e129c5b8831482e3045c0c4415d822e3a141c9801702e205720b7c59d007d045e08b8d290406045c01b801702de4182101cb6f0411071e13e91df259d045e01b8116831b17ac35b864b038e18e42068242822f0994149811700cd04ee13e87ee805317c40144117831a04ea088c57f0b063db2019c2030066082c10180331a16080c0198e89022e019c742859b02220c4a101c2650406081c0198208840f045c019818d00cd080e019813b806a3f7205bd0fd188643fa026c0ab001900ce02680330afe16140f68ed4809b00d405b80330afe161402690de816f00d401b857f220604242bf80b721f2166c088802b1c2502de10382030afe045c87c91090276129c05b910c8277105409d802b090247bc70942038afe080c87c420782aa00d40e940a3814628f42b340338066081c019803905ed086e2cd8028806700cc01a86ba840f15fc73d4117822e081c104820b82ba3a12104c0370525081e08b8207002e05ba103c01702e106362cd8110822f045c0c6810483ab12448f7418d822e15fc01a90ec83170ffc289823f0dfa2ffa08bc18b031a045c028858527cd06ee01e8ce2822f062c0c681170b0a0ecc0ea4117805e045a0c6c0350317014408441658056383a0aec03d1d19049e2bf85851b1904368df83991b060eac87040eb8afa395a05ac03d05dd014e02080a9031a0106029858501d602d4020839d021a437c01e9158821b15fc02940eb80a202d2072c0172075014e02080b5073a039400b8052816b057405a80eb021a01046808164821b0bd415c40eb816a06a4099818b024d02d60ae8041016a03ac680810d196a4072086cd0105ea077c17f40eb82ba010405a80eb05ea340408690530076448a075c041165e09dc0758d01000619240e9902b205a129c5cf8f0881d70bd4060c0a705ad02d605a815d0182081c0dd857f03a64f5c88490f901d6103c8868b5719dd081e05a80410182080e66981d28183019c81040b5816a05741a880390afe29ca05ac04106a203042ce80b519a615fc2c1822a83ff00ec0d541fd807a3cb20e4c1bb2041057651d815d03560d1c0dd8a3b02ba00f40d5c1ff20a505760ae806b0211057601e8a3b02ba01ac0f9415d82ba019c0209027013b15ec815809d0211057651d82d7008228ec033815d04164a1c104926a83170104669816482b7129c3fc40c199a604da020c0c10082062c0ad8157206e0db4823418b80a2056e020834303fa0d0c02080c105ea0a540d44127807a2eca081c01720950106060834300820694081818b0211040e0d2829d03550106028804081e7049c03040af8206410a020c041018202bc14f90e90076416a057c15b01e60104060829f040633140608203165e09dc05787a1094e00ec63890fe815f2cbc880828f015e445a0adc15b01e6010414f821b198a072401d8206853f) (ReplayFast.packedGroup 6 0xe9c2b6800d27ae15ec094910521e204840a6408f80920ad4048804b011e00c203bc0490122012c08780308093012c03b804906fa0bc411f40498122028c2ce807706fa012c0188379006a0a0c049816504b2012401c811d0ce6126a051c0770096024405182c10d55028e01a837d053e0a0c1668a4d007209b4177849a80ef012c018809100ee028c10e859d051e2ccc14940a3867e01dc02580310122057c0758b6f052501de048804b00620de419f80770b3a087408e8265012609e203bc33f009600c40488077014603ae07b82cd149a09d2051c3ff23a2028c513878f0f2615b48eb86dd00721f5c00680eb181612840a682550af633b20a6c26f194d03ae565857b1591028e1ff91d1144e0e9c075830b072d01de19f804b006202449ba80f7059a0a240e2828303d619e2025c26b00ee02441ff804b00ee09ac048808f87fe47bc0c5808f065a1b84051408f83160ffc9bb808f06b501de03b826a81770dec0a6409181220ad4048837500f602ea0b3c0811fa905960da8a37164e15345474091860602420a6c0a919bd04763558256820312142be8d8102024432087d375056904061d5860081ef0a7c16a40ef99aa09ea075c3df0097012c1c640dd806a3b4a061c509002102ee5cd857b16fe3eca048c03d054d020e13881dd035900c6005803f0142020c018833f012102de0da813f03410246048800d034a0bd2050c08301ed02460c48e0a8107044c00581b503422c9c92c874d17ba05c2018c03100ef002c01fc1b503420f2c593874d004900c600580c300ee00c40058a3704a200fc0178e2d03f2071c718808d05d500fe0058077006200fc043837905d500c60178077001600c404180910201020e01c81b5164e020c1bc800d034a01ec6f04083807a390c07b8171149a0af46084031801606d45938a37034205fc2cc870d007e00c40d9808706f20764179874d047a0d6428184ed004a0a441e684c308622ca407b4077805e020c017807701d6002c1668a4d007215f405080851bc9028601f80a5040d01de0178077010738cc1668a4d051207147168db103d60bac01c800d058a10ac6ef810f00f101de0178077007a020c72782c11c91020e0058a3704a200f41668a4d049a1d748e4857d1c96069404f80830062394204fc3830e8d020e0068e4680ef38dc0d2800d007a38d2018c031007f068417d8a36806306d40d0864b164e140c0f2400b801600c464d80ef001701dc0058031007e020c11283930375020e028811d016d01de005803f00ee0144168407780a20baa005c0310016037464d400b806201dc01f80bb013e020c005859d014206040b3802b04cd02860c08035005e05346d94083807e00c403b80bb013e020c2ce80a102d2059c016816482cf383470880451c3105960418375045604ee03d821b1f6904a68789115008a4412050c0830b3a0dd4017809302520b8c13e80a1177615ec3b18e3902ce392a094ce3d1c9a011472e409f807e00c403b809f01770b940c781291c16062405380ba825305942ce83790ce62a8c206825f005e3894714813b0251097e0178e2e828301ec7814077806201dc64d807701df00c406ec02f2426388203bc03100ee0a0406e837900f615ec15040dd84fe385a05dd0e31e56097c042880921ba03bc3b187090f6202ec23580dd028103be0a5824b049a4b3c13b82bd21ca2ca40698c1109720d7c077428180ee00fc04f82d084ff0de403d802d1f6501de018802f00ee0a04166827e850307140fc8e590af6394203bc02f050201dc13fce5f0af6395a03bc02f006a09fc21582cd038a07ac2cd80770cf10a06017803d1c8a15ec10340a18af63742018c0a1006200fc14080511c16063c164802d21b63f7c7d3428180a2047601c802f031e0bac7ef8dde8063028401f8031023a0144863411d807e02840188377023900c614080511c1600b47d3803121b6063c21492ab06090a0602882eb016f2dbc0178e331c5a0b3401a81f923ee36c465b8e308143028405b83750502382401682df80f63e92140c0a1016e0dd408ec07b1599028605b811d0142027a133c3131d6507ee7fe80991ff1047605b81fb023a17b4248928f249e09a427486ee823b07ec08e80b704ce383470880451c3217a404c864b017209a460584a1194d099e0f6802d1f523eb402282670bd2192c05c83e304d2124c92542698a4e2ee43094267805a3ed210cc251046907ee05b809f86ea027a0f8c0a91681047605b830306ea00e4017811d00f60ebc5268de4829b36fc0228db6823b166c51383fb0dde124c9cf40b7816e00fc0a6811c831300b47d3411d823a0b420b2c02f0072377a0a6c2eb023b0de468240b7807e02dc05ece1d005e431a05bc03f016e02f4705802d010a3e9a052c59b014902f601c802f010a377a05bc03f016e382c018802d21b6044c7d340b7807e02dc0178e331c520b3417580bd149a38b42cd809902ce38c205ec2cd0ec649041268cf504ee094471885e9029902de0178e24813f01ec07b403f816e02f404f81f1005e160401a859d166600fc6de409f813e00bc85c40bd813e02dc08e8af1217202f40c48165064106265b782cd006a05946dd81f923ee36fc2c080b11b79059621483a1077215f41828352823b00bc05bc2f7016e00b42be837900f63eba080c08501ed02f61be803d0431)))) (q (q (ReplayFast.packedGroup 6 0xcbc02a801500f315f4881808f1e6501de05d804700020124008800b065e00dc02ac011002a437486c90e504fa099425382ed0b3a166c3f890e703d24382000c0490022002c00d83790bd2026403e80b70c9601fc042859d046a05d40004047802a0124008800b219e0cbc0f14037802a0982018c1a519bd00560088015007200340d2857d1591005600a80110176011c018803700aa16740c9801100ee099406e4077806a3b6a02ac047002a02ec0188037032600440bf803f024a07dc949859b057100c6024801106f2011405d80490022002c1978015003600c4008837900f61a7c526829a808f02ec02480110132002c03f837900fa167411a8175016e17a400d8359008e00a452b87f71a620a34025cff5092d011e02480110132002c03f837900fa167411a81750036192c2f48085016e0054000c32f1a3609dc31d8639000212e403c8c9f083e0f42022c59d0de500fe0e282cd006a3b7201bc00b00220cbc0244031841a19e2014c3ff23a2007402b4015809200440058379065e01ec01c8fb8802716742888a330a2208ea005c031001600fc05e8d1f001600fc08a80bc8023004c0088f5f0096014400880131ebe012c1ba80490142006c00880131eaa3d0400a8f5d008a3d8c03e8029008e167a014c64b0bd20dd400d80870d7a08d457983f70c7209442408a02802b004c00880551e5d004e0088cd10026004401e857d1e55004e02880150026004401481fd0092006c1ba8037008a01dc0438047007a3ce2023c049008e064403f4077808a012401e811d1e7100de01e8f30805307c402440158062004e008803d1e5100460088015002607bc53582d2802b005400882f100a200f401d80811f4d005616e801380a20046009801123020054009801121d200e401b40158afa453a008c0490142006c0d98013002a00a403b8089012609f401c8011006a026c04891571da20bb43a3814f0f6a1fc424084a70f2611bc31380a700f60e6c27886410ae6103408d8b950c2d0246049802900ee004c2be80908137004c00a802900ee022401c81ed0021024e009801500ee00a404483030549022600990f721fe08543a3848521b501de009804900ee43e42be81f121b501de0098039051501560248b4101560b4a014c0132266432c2be911b06ea004c01c8aff19bd0056009801521d2004c00a9181007200442be81ed229d005602480a10036005403f819100520154023c0490c9617a435c80a3008e18e41d382270a5501560098015009202dc050807f00ee00a40ce85e90036192c1ac82350b3e05d404483f11a3609dc31d863909420cec30280110072436c6be832721ed00a600a80a1005201542cf40858662292202ac04900fe064400d83550c96011c1d381630a56152c2308055010a499a044c5e9148a0c6a03bc0490142005403f8191003617a404480b9074e167c023c64b0bd21ae40518c6d0c7100de843806a802b01242f480a10036192c0234013807a005407e80a100ee0124009801b007a00540648093006e28dc12880bb04c609f4125875d239247040c381eb0136027c343409b8076094c04d8fa6806f028403b80490026006c01e8015019206cc04980370076038c344810121ca129c17687930219038e232837b01c615f45688cde81c70d647588fa70a2a02ac16d8216819301242f5864b016e1ae40518639094209dc03f8191030a1cec3c8810d01f901fe09f8178802b01240508077007a006c0498375065a005403f8375019200ec09d40c98d1609ca00ac5eb0c961ae400a40a38d720fda04dc08b17b9006e0d981dd048605f40d786808027012403b85eb037a00f407e8049014201dc01e85eb037a1c340d980930026028c04d81cd21ba3ac48728b5d0ced004e02480a100ee00f400985eb037a1c340498689003615f42428d810e8e0eac071910c803701242f581bd0b3206cc6bd803b1f4e006c872827d05da0a143da87f103b60b6c0ad401b8092021c2d885eb0c961adc00d83f70c721d743d684a104ee032412780f508de092c5e98199032e08b443e40eb83ba06b410840e38c9617ac53d86b70cda134431c84a10322314200dc0490bd6006a03bc0e300ee00f407e40e380ee0dd401e807f807608aa03bc07703ae038c03f80a080ef012405080e300ee022c05d81a1036a077462a815100e20f2c1e6832b0a32100c5928aa681c7024c05080bb01d6043c01e812102522f7c01b8eb1090a038a090c03d024104a601b8ec08243012401b811d0415043e04980bb01d600f4087837d0afa1a24242910f01c70eac282927108da1eb41eb80e2821f00f408790e700760dd403d8fb6821f02ec049803d0092043c86e803b1f4e04a409090e48253129c1768300824301ec32582351712094409087b50eca093415e93a31649048693884810d3a34c2087c0a1012602ec01e804906ea00ec0878045023a3464035411d865a03da087c07b1f5903de2498af281d700f46bf86f11b0e01241ba80451b0a08d4579807b04a212043c38d5c8127348404981f4814706840ee808b031901fe37081a1036a0f2c03f409386ea2e0401e82de8123465c047c4850e8d01de0d892ba809715f47a6404980920244025803100ee0ecc15a407780920244025803100ee087415a407780920ad40478091009600c403b804907fe47bc8e88a270902) (q (ReplayFast.packedGroup 6 0x154c995843080f30ddc1bc807900fb025c045843080f30ddc1bc8079170e10c4012844f00d101e600b8425040a0834095807d04e2000c076807901a500fe65e804c802f0ddc1bc8017086e021c1ba837b009200fa043c37706f210dc045842f089e2f745534017801e0dec0248017010e023e1bd80490116474c039833704222ebc06f40878b0a084c1bb8379086e00741ba90a1024a0b0c490407b86f60de42908cbd00f5019614b9094809b0dec1ba8f23093a26ea025c02706f60dd4025849d09c60d02025c021012e003c1bd804906ea15cc30b8f23009624f4472816d1209011e073836706ae003c1bd804900060dd41bb80d70986137c26d8a5b14de0ac47918043809a24f2007c00f00220dd4163400f810e0dec024837506ee0194021808f00ca021c1bd83790a32011c0308143012600ec03b8975001e330a049c08700ca011c1bc8061012616141bd837506f200ec8ab4047863e011a049c37506f616ba047c08f023e01940438377063e011c1a8408f86f2018408f820880cb021c045837b00920ddc1bc809101ce03a404780930296130c04c809b023e01948299065094e09f44ad409b81360dec1bc8cdd01360de4030809d1ec6469c6669064813b0de41bd852106ee09f44ad895f094e0d1204dc37b06ea0ddc1bc9045229e455c8ae811f094e148485e89c68133052c1bc820081270dec00183770986036a048c08b06f601240018a8f15de2e4406b8089011f00ac148407f8ae601fc19e408d86f60dd424b40898006039c15f4087822e0dd41bc813d03e502061bd837506f2311c60e830f148d01fe2b986170612184a03ec37506f2100c33d407b928623ac0b6890a80f30ab41558a8e808b0c1c546402b86620ccc038401d80f202241118e9d00f6021c0228ea50afe045c01580811d5617a4325809900fe02e411a801d04d2298c74c805700f9020604482231d3a3a7c0408ea306960ffc046408984464ecc74e4045811236ac10e8044805707b4124802b0e5e3a82046cdab011300bc74c408782aa000402d8ea8810302040558cf71cdd020663d800d1d4101f60178daa80f715ec752407998f63a8203bc2cb059e4402036c2cb23c901968598001023e417202fc02f1f1d015615982b702f5014e0539378809f00040324017802e4052026c25d0451012e0678041151e008408b8c3b023e3c8c49e886f112e09740568f1c8093182402040478116052c0954045848e3a92014cc7b210a00d4750401f8082401a00cc001008a011c8168019204a409c084857b016640aa00cc001008e40b4022902f00ce045c0bf85050212007c6818049081a0e9c02580e102c6006401485c123a5012e0008324803f019c1e984a1003e0c94070864b0b7e0fda00fcf09205e045c00f902b16ce0f2c1e3846900c1007e1e18493003d01263c68b22808f00040848001008e03ec812404784fa0114000902f0a0a129c237805f0f590116000811f204e011404e9028808b000400b40438116010c01f8bdd23a610bc2278aa6807f022c01f8047008a052c3a58c5501fe100a022c2330089011e1188045811608441aa833703c201cc52e874a8087022c1bc800d00f600fc03891d3019a02fc0658a8f15de1634046879f0c7900fe06f821106aa29c201bc57f2159007e2f48c43003e192c548402b806e39bc0158dd8806f00b433a403180020422014c0010169006e2148b6f03ce19fc6c740118036161400d814700a2004200dc00101ca00040088b6f05fd00560008c4a802300442c2801100020ea2008c035000200440978116802700d40008105022d00460088013002a0522009c19f00230004818903300ce004c00840158afe00bc70f91d123de0c740ef40138aca0562008c00105fd003e28280c28017003c82140018002004400a80290022002c000801b00260ecc7588a6b0531004e00d801500920044000816f00262dbc02880530b7a439487090e7094209f40f482ed0fe1006e00a80010022006c014c15d0019006e02480110016000400d83b3002a05bc5b7817f024a00fa00dc015002200040288053073a00a400d81f90072345c0b38000803700c400a802904fa000400885bd0942002c0288049073a014c5b784290726006c8bb82cd0f42071409c81eb009d00c60008051002200541ce805305d20f4c14a820322d100a6000801100da014c0288049002600e42a740158022002c0008015219e0ecc0f1401580020144029806d00722bea009c08d0161000600a80290782004c00a8047005201e4000803700510006014837d008e0124008800b0026000400d835906f217a404c807d016e01fc2ce823502ea295c68d87f704ee012c6984029808e0124008800b002600a419780548053011c00a80490022002c00083790bd2026403e864b00fe16740c8823502ea00a468d90d91d62438413b8a4f0085004e024801106f20114000804d002a0f040248011002a00040268031014a004c2be8eb9221e03e488440138002013402480110016004c01b404d809200440058013006202940ea8465002a4364872829d1d62438407c84a115be2c3c8734013814a006c1ac8355016e01fc009804d046a05d49338a5680630124008800b03aa00540e54001802a0124008800b06f202ec0238001065e015403b803121d501de02380770176000402480110016) (ReplayFast.packedGroup 6 0x480f401782d6005600c810880270064110400b802e00f4009833f0016005402080368027002c00981aa8017000400c805b0015005e1e0801921b1005619f8016802700040128013004e005482183510aca04b2013c57f0b0a00648a8402580020722011c4a70f221ec4962839b27e211bc267843d0a72148c3cb401f822e0b14033400f800638ca005c00f213d0016002800a801b00140064003800a000a00cc00500d5005e020900c800f000400889fa800b00640008007000a02a400b815315d9005e00c8001198d001e0028025014e02a400b801f000e02a400280a700c5007e0038039000a02a40994007800202a40038051000a2bdc0d481170aca178a003c005014e02a4003801900020c5c0304019800a009405380a9002f34747cc4007814e05ac030803b000a02a45d94005800a01440d280a7000e000407981a5000e00040028b6f0206009c00380390061001e01281a5014e3e4c0d28122800b001400c8023004a4222002c019004a001c0218004800f00ac00c80230152007c00c802900460094003802d1bfd001e00b80250032008c0148f1b034a420410e91ef07fe423c0368481069614245b38b53211a0864003402b8032008c012907e803300a4011803f198a008c00b803f0032047c01481a50086436c03b802b0065010e01d8028803300048118019203900fe00b80010052008c0d2803f203e045c033856502c100fe02780170052008c0d280a7007e010c2bf90cf0e4a00aa021d0c721ce1a7c2848ca0807f008c02780338afe074c9eb8af3221900a601180a70052000435d8c4e8053008c0128c8a8047030400b8029034a009405380391f263e6c011857b065e3e7a011c025014e005c0118029807200a2015c36319e900a60008029034e2a2a014c0290002029c0158061022e019c2b2819a805700a400880a7023e096c2bf8583039e1c9c008825b014e00bc12682d71bc61d748e08ffb0e5e07ec32c8d60805300040d280a700723dfc013c57f0481005e00b8039004a029c0134017804a029c00b80279f2a00047ed4017834a009400b909f034a00040574017804a005c0009082802f009481080372042041c00b8027009e068a013c01703a2096c3c3848123de042a00bc1ff004a000400b40258152016c020402380be3762010c05b0065001e8458007003b00f40024007a116044c003401780760012003c0391f3d001684282d703da0a8a001c00506f20dec02480070002000c0d88055151e00a2007c57d2159000e007808b0006063400381dd010601140be4003801e023c043800f011e022c003837b0092000c03780170056036c1ae8f18802f001c1bd804901d5003e1bc837b0092001c0008028800f0dec024800306ea15cc2b78379002e01c4003801d00ba003c2ea85cd046e083c5a38337010a18fc0bb83f90b0e09cc04b8068801f0084007809700e9003e003800f050e001c0078651004a009c0108573048a18ea007c007002e1af4010809504e20094013800f019e00fc1b482f8801f001c00b86bd004202541388025004e15bc03880230ba21adc00e805d022e003c1bd804906ea0ddc1bc80430126016418683cf188e0234791893d135204d42088064808704c41a6807a804b008404a8097002e15bc03880230ba2001c35b86bd001e0dec024837506f206e42c482710a32100c01f802502620d3465e8081009900961bd80030ae60de402c8bf5004900fe6338b1e8043005c2b7807100461744021803f0041010e00b856f00e2008c2e880070d7a0dd41bc8b1b013609c450785e1080500965158024807f005c2b7807100461744275871e804b046401f4023802e001c35e801d00ba0dec024820f046608c403e8095004a015c2758364803b001c0388017001e0dec024801d01162ebc051801700e2022c039856f0b9a008c0628020804715bc00b80710b9a022c00385730aae18e2003c01700e2001c8e9820d040a15bc04880e901ce09c433d8145000e005c03891d30122039c074808b00e603145d7800f06f60124001862900860aec139820d040a09c434a867b06f60dd42b9837908ae146c24b8c5506e608e430c4007802e001c04a81b70a06009427484aa800f01e4038801706f601242b780070ba20ce41074007802e178403a80170bc201e4007837b0092000c1ba837706f2001c011809916a203c4025804701ae09c42618b030262131426f807f08063c8c0678997127a21bc44b85330905012e03c86290006008c08b837b00920a4415782a901a202240254099800601e4011811706f6012406980d505220abc154876d0372012a011c33b066a034a010c0230b16008203ec37b00920ce41078095115d01e61bd804900e2005c2b785d50b9a08dc5a3820f066e0dec001837701b2036c07484c280e301f404e807d00e202640748cb3002d010e1bd8375011a01fc79180cf008501c603e8079002e003c1bd80490ae615bc04f808b00e2028c2e780a1018e034454785890c71028e1bc806106f60dd435b8521028632f44ba869f00da0b62050c08b0ae615bc2e785570c6d027e03e809d86ee0de42188455089e0d6a04cc00301222e4c3a0407d86ee0de403e807917ba026204dc025056e008a04cc37706f210c4227845100d301a4012409386ea0de41fc407986f6012403c806f86ee0de419b822f00de))) (q (ReplayFast.packedGroup 4 0x3dbc000801d000a15fc2c2800f001a46ca007c015003a00bc00c800e801b001c0008013003a4eac17040058032000400b8025000a000c0008585002a00bc00680191c4d00160088021002a0004009802f0b0615fc01a80391bc634fc6dc8e53032a002413b800500a60acc0144021800215fc00a801d043d00460038015002600042c2802700420654015825b23ba09dc008824d038607040c1402b803a00647a94027802a001c0008013004206540048277059a160c01c801118b200ac1ba8027028100ae00a800700020b34126825118b203bc014c015000e17a4166864b188e00ac31c86850f5e1a8440286668023004c00a8001002200840ca875d0ec61d6c8e087b10e6228540df817304a200a409b802b8bd2192c6218be50c7500a60148027865a009a014c0070002096c0884027803a03da004c007002a002400940218032049c000401f80a2000400981951b190076009811f0001001e00380138042004c000401182d6000600c8000800b0c440294001800a016c00a80050002003400e4005867e00140208c98800b0cfc2d78015004e00440129045009e414416683790052002c002801f0b3613c46508319209d00a65b78102804f00346738025807a005200bc33f02ad005600a801700b6005200bc00119c2005c01080192102) (q (ReplayFast.packedGroup 3 0x14006857f006a002c001800904fa3bd2001c0150002004c00580030afe00d43ea400b800e0004009833f000600342bf800f04fa00240ca8d9b000e00540008013001a0b3400791f703f209f400481950022006c0058cf50ebe20143d387650ec615fc33880230b363452008c001002a001c19f8013001a0b340078cf50ebe20143d3876304fa00240ca80030afe00f46ca8bd9003e008c005400f802a001401e800f00324572007c001000a003c2bf858322de0cbc8d7400f8002005400280030afe00bc72a8007002a0004009800d0afe00bc13e85370011000e00080150afe00bc00c80031c550036000857f003a) (ReplayFast.packedGroup 0 0x10b0a000400a8013000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41101 : (runProg 6 (evenMask 217) (s41101,get4 s41101 0) p41101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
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
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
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
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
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
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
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
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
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
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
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
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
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
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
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
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h66 h67 h74 h75 h85 h89 h110 h111 h115 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s41101 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z3866,Z7484,(R u65 Z31 65)⟩,⟨Z1173,Z4769,Z1173,Z1173⟩,⟨Z1963,Z6074,Z1963,Z1963⟩,⟨Z2962,Z6963,Z2962,Z2962⟩⟩,⟨⟨Z359,Z4124,(R Z7568 u85 85),Z359⟩,⟨(R Z1385 u11 11),Z5163,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2136,(R Z6402 u85 85),Z2136,Z2136⟩,⟨Z3156,Z7081,Z3156,Z3156⟩⟩,⟨⟨(R Z641 u9 9),Z4338,(R Z7666 u85 85),(R Z641 u9 9)⟩,⟨(R u96 Z1548 96),Z5476,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2310,Z6616,Z2310,Z2310⟩,⟨Z3412,(R (R Z7197 u74 74) u118 118),Z3412,Z3412⟩⟩,⟨⟨Z941,Z4556,(R Z7771 u118 118),Z941⟩,⟨(R u50 Z1724 50),Z5744,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R (R Z6824 u85 85) u118 118),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3617,Z7402,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3886,(R Z7503 u85 85),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1209 32),Z4922,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2009,Z6140,Z2009,Z2009⟩,⟨Z3006,(R Z6989 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z403,Z4178,Z7589,Z403⟩,⟨(R u32 Z1426 32),Z5202,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,(R Z6456 u85 85),Z2189,Z2189⟩,⟨Z3211,Z7099,Z3211,Z3211⟩⟩,⟨⟨Z677,Z4392,(R Z7695 u89 89),Z677⟩,⟨(R u32 Z1579 32),Z5541,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2346 u110 110),(R Z6688 u118 118),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3455,(R Z7219 u74 74),Z3455,Z3455⟩⟩,⟨⟨(R Z1015 u52 52),Z4614,(R Z7810 u118 118),(R Z1015 u52 52)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5815,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u50 Z2745 50),Z6878,(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3677,Z7421,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z261,Z4026,(R Z7521 u89 89),Z261⟩,⟨(R u96 Z1245 96),Z5059,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),(R Z6301 u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3052,(R Z7011 u118 118),Z3052,Z3052⟩⟩,⟨⟨(R u75 Z541 75),Z4228,Z7628,(R u75 Z541 75)⟩,⟨Z1473,Z5260,Z1473,Z1473⟩,⟨(R u75 Z2235 75),(R Z6488 u85 85),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3260 u111 111),(R Z7117 u85 85),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z745 u11 11),Z4450,(R (R Z7723 u89 89) u118 118),(R Z745 u11 11)⟩,⟨(R u32 Z1628 32),Z5652,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2407 48),Z6735,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3512,(R (R Z7240 u74 74) u89 89),Z3512,Z3512⟩⟩,⟨⟨(R u5 Z1050 5),Z4666,(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨(R u116 Z1854 116),Z5868,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2817,Z6900,Z2817,Z2817⟩,⟨Z3733,(R (R Z7439 u89 89) u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z309,Z4074,Z7542,Z309⟩,⟨Z1327,Z5097,Z1327,Z1327⟩,⟨(R u112 Z2076 112),(R Z6353 u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3109,(R (R Z7042 u74 74) u89 89),Z3109,Z3109⟩⟩,⟨⟨(R Z588 u11 11),Z4282,(R Z7648 u85 85),(R Z588 u11 11)⟩,⟨(R Z1515 u89 89),Z5306,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2275 112),(R Z6552 u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3333,(R Z7140 u118 118),Z3333,Z3333⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4498,(R Z7749 u118 118),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),Z5707,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2481 112),(R Z6788 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3559,(R Z7268 u74 74),Z3559,Z3559⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z4722,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1911,Z6030,Z1911,Z1911⟩,⟨(R u116 Z2872 116),Z6939,(R u116 Z2872 116),(R u116 Z2872 116)⟩,⟨Z3828,Z7459,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3874,(R Z7490 u89 89),Z158⟩,⟨Z1192,Z4804,Z1192,Z1192⟩,⟨(R (R Z1975 u110 110) u118 118),Z6100,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2979,(R (R Z6971 u85 85) u89 89),Z2979,Z2979⟩⟩,⟨⟨Z379,Z4138,(R (R Z7573 u85 85) u118 118),Z379⟩,⟨(R u75 Z1403 75),Z5176,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2156,Z6424,Z2156,Z2156⟩,⟨Z3166,Z7085,Z3166,Z3166⟩⟩,⟨⟨Z650,Z4350,(R (R Z7678 u85 85) u118 118),Z650⟩,⟨(R u96 Z1558 96),Z5480,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2314,(R Z6636 u118 118),Z2314,Z2314⟩,⟨Z3418,(R (R Z7203 u74 74) u85 85),Z3418,Z3418⟩⟩,⟨⟨Z967,Z4570,Z7780,Z967⟩,⟨Z1749,Z5748,Z1749,Z1749⟩,⟨(R u116 Z2672 116),(R Z6835 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3632,Z7408,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3982,(R Z7508 u85 85),(R Z192 u67 67)⟩,⟨(R u32 Z1216 32),Z4932,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2016,Z6156,Z2016,Z2016⟩,⟨(R (R Z3025 u51 51) u57 57),Z6994,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4194,Z7594,(R u75 (R u65 Z447 65) 75)⟩,⟨(R u96 Z1440 96),Z5222,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2212 u11 11),(R Z6461 u85 85),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3226,Z7104,Z3226,Z3226⟩⟩,⟨⟨Z693,Z4406,(R (R Z7700 u89 89) u118 118),Z693⟩,⟨(R u96 Z1599 96),Z5582,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2352 48),Z6700,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3463,(R (R (R Z7227 u74 74) u85 85) u89 89),Z3463,Z3463⟩⟩,⟨⟨(R u116 Z1024 116),Z4624,(R Z7824 u118 118),(R u116 Z1024 116)⟩,⟨Z1820,Z5830,Z1820,Z1820⟩,⟨Z2750,Z6887,Z2750,Z2750⟩,⟨Z3684,(R Z7425 u85 85),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4042,(R Z7526 u118 118),(R Z273 u2 2)⟩,⟨(R (R Z1276 u17 17) u57 57),Z5063,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u48 Z2047 48),Z6310,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3078 u52 52),Z7015,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u75 Z548 75),Z4238,(R (R Z7634 u85 85) u89 89),(R u75 Z548 75)⟩,⟨Z1482,Z5264,Z1482,Z1482⟩,⟨(R u48 Z2247 48),(R Z6508 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7123 u89 89) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z749 u11 11),Z4462,(R Z7727 u89 89),(R Z749 u11 11)⟩,⟨(R u32 Z1634 32),Z5679,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2411 48),Z6745,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3521,(R (R Z7245 u74 74) u89 89),Z3521,Z3521⟩⟩,⟨⟨Z1096,Z4678,Z1096,Z1096⟩,⟨Z1859,Z5883,Z1859,Z1859⟩,⟨Z2827,(R (R Z6906 u74 74) u89 89),Z2827,Z2827⟩,⟨Z3758,Z7444,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z334,Z4086,(R Z7547 u118 118),Z334⟩,⟨Z1351,Z5122,Z1351,Z1351⟩,⟨(R (R Z2105 u9 9) u33 33),Z6365,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7049 u74 74),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u75 Z600 75),Z4294,(R Z7652 u85 85),(R u75 Z600 75)⟩,⟨(R u32 Z1520 32),Z5368,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),Z6564,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3341,(R Z7147 u118 118),Z3341,Z3341⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4514,Z7753,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1653 96),Z5721,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2485 112),(R Z6794 u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3566,(R Z7276 u74 74),Z3566,Z3566⟩⟩,⟨⟨(R Z1147 u118 118),Z4733,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1923 u69 69),Z6045,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u113 Z2921 113),Z6946,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3832,Z7464,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3878,Z7494,(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1196 u85 85),Z4900,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1990,Z6116,Z1990,Z1990⟩,⟨Z2991,(R Z6975 u85 85),Z2991,Z2991⟩⟩,⟨⟨Z386,Z4154,(R Z7578 u89 89),Z386⟩,⟨(R Z1408 u89 89),Z5185,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2170,Z6440,Z2170,Z2170⟩,⟨Z3182,(R Z7090 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z660,Z4362,(R Z7683 u85 85),Z660⟩,⟨Z1570,Z5505,Z1570,Z1570⟩,⟨Z2338,Z6648,Z2338,Z2338⟩,⟨Z3434,(R Z7207 u74 74),Z3434,Z3434⟩⟩,⟨⟨Z989,Z4586,(R Z7790 u118 118),Z989⟩,⟨(R (R Z1763 u66 66) u114 114),Z5752,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z6852,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3649,(R Z7412 u89 89),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3994,(R Z7512 u89 89),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u96 Z1229 96),Z4957,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2025 u111 111),(R Z6193 u74 74),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3035,Z6999,Z3035,Z3035⟩⟩,⟨⟨Z475,Z4202,Z7603,Z475⟩,⟨(R u96 Z1450 96),Z5237,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2218,(R Z6466 u85 85),Z2218,Z2218⟩,⟨Z3234,(R Z7108 u85 85),Z3234,Z3234⟩⟩,⟨⟨Z705,Z4422,(R Z7705 u89 89),Z705⟩,⟨(R u96 Z1603 96),Z5597,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),Z6712,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3488,(R (R Z7231 u74 74) u85 85),Z3488,Z3488⟩⟩,⟨⟨Z1029,Z4638,(R Z7847 u118 118),Z1029⟩,⟨(R Z1844 u52 52),Z5849,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2787,Z6891,Z2787,Z2787⟩,⟨Z3703,(R Z7430 u85 85),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z293,Z4054,Z7530,Z293⟩,⟨Z1307,Z5067,Z1307,Z1307⟩,⟨(R u112 Z2061 112),Z6320,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u116 Z3087 116),(R Z7027 u118 118),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u75 Z557 75),Z4254,(R (R Z7639 u85 85) u89 89),(R u75 Z557 75)⟩,⟨Z1486,Z5272,Z1486,Z1486⟩,⟨(R u48 Z2254 48),(R Z6525 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7129,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u75 Z767 75),Z4478,(R Z7736 u118 118),(R u75 Z767 75)⟩,⟨(R u32 Z1639 32),Z5692,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2460 48),(R (R Z6759 u74 74) u118 118),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3533,(R Z7254 u74 74),Z3533,Z3533⟩⟩,⟨⟨Z1101,Z4694,Z1101,Z1101⟩,⟨Z1866,Z5955,Z1866,Z1866⟩,⟨(R Z2836 u115 115),(R (R Z6912 u74 74) u118 118),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3762,Z7449,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4098,(R Z7557 u118 118),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5143,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2110,(R Z6384 u118 118),Z2110,Z2110⟩,⟨Z3134,(R Z7070 u85 85),Z3134,Z3134⟩⟩,⟨⟨Z618,Z4306,(R Z7657 u85 85),Z618⟩,⟨(R u32 Z1530 32),Z5432,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2295,Z6585,Z2295,Z2295⟩,⟨Z3355,(R Z7163 u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u50 Z901 50),Z4530,(R Z7762 u118 118),(R u50 Z901 50)⟩,⟨(R u96 Z1657 96),Z5728,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2517 113),Z6803,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3589,(R Z7287 u74 74),Z3589,Z3589⟩⟩,⟨⟨Z1154,Z4740,Z1154,Z1154⟩,⟨Z1934,(R Z6053 u85 85),Z1934,Z1934⟩,⟨(R u113 Z2933 113),Z6950,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3857,(R Z7469 u118 118),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3882,Z7499,Z184⟩,⟨(R Z1200 u85 85),Z4911,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2002,(R Z6127 u89 89),Z2002,Z2002⟩,⟨(R Z2997 u114 114),(R Z6980 u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z395,Z4166,(R Z7584 u89 89),Z395⟩,⟨(R u32 Z1419 32),Z5194,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2185 u74 74) u110 110),(R (R Z6450 u85 85) u89 89),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R Z3206 u118 118),(R Z7095 u85 85),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z669 u69 69),Z4378,(R Z7688 u89 89),(R Z669 u69 69)⟩,⟨(R u32 Z1575 32),Z5534,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6678 u118 118),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3445,(R Z7212 u74 74),Z3445,Z3445⟩⟩,⟨⟨Z997,Z4598,Z7799,Z997⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5800,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2718 113),Z6860,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3660,Z7416,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z4010,(R (R Z7517 u89 89) u118 118),(R u5 (R u1 Z211 1) 5)⟩,⟨(R u96 Z1238 96),Z5053,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2030,(R (R Z6216 u74 74) u118 118),Z2030,Z2030⟩,⟨(R Z3047 u115 115),(R Z7004 u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z482 u9 9),Z4214,Z7611,(R Z482 u9 9)⟩,⟨(R u96 Z1457 96),Z5253,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u75 Z2225 75),(R Z6480 u85 85),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3250,(R (R Z7113 u85 85) u118 118),Z3250,Z3250⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4438,(R Z7711 u89 89),(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1607 96),Z5607,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),(R Z6719 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3503,(R (R Z7236 u74 74) u85 85),Z3503,Z3503⟩⟩,⟨⟨(R u116 Z1035 116),Z4654,Z7852,(R u116 Z1035 116)⟩,⟨(R u116 Z1850 116),Z5859,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2807,(R Z6896 u118 118),Z2807,Z2807⟩,⟨Z3716,(R Z7434 u89 89),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4064,Z7535,(R (R Z298 u66 66) u69 69)⟩,⟨Z1313,Z5071,Z1313,Z1313⟩,⟨(R u112 Z2070 112),(R Z6332 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u116 Z3098 116),Z7031,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4266,(R Z7643 u85 85),(R u75 (R Z563 u67 67) 75)⟩,⟨Z1502,Z5298,Z1502,Z1502⟩,⟨(R u48 Z2261 48),Z6540,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3320,Z7134,Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4490,(R Z7743 u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),Z5700,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2466 48),Z6779,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3543,(R Z7261 u74 74),Z3543,Z3543⟩⟩,⟨⟨Z1121,Z4710,Z1121,Z1121⟩,⟨(R u5 Z1886 5),Z5997,(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨(R Z2862 u52 52),Z6933,(R Z2862 u52 52),(R Z2862 u52 52)⟩,⟨Z3821,Z7454,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4114,Z7562,(R (R Z352 u67 67) u69 69)⟩,⟨Z1362,Z5147,Z1362,Z1362⟩,⟨Z2131,Z6396,Z2131,Z2131⟩,⟨Z3152,Z7075,Z3152,Z3152⟩⟩,⟨⟨(R u5 Z632 5),Z4322,(R (R Z7662 u85 85) u118 118),(R u5 Z632 5)⟩,⟨(R u32 Z1534 32),Z5455,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2304,Z6602,Z2304,Z2304⟩,⟨Z3394,Z7168,Z3394,Z3394⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4542,Z7766,(R (R Z932 u66 66) u114 114)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5738,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R Z6818 u85 85) u89 89),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3613,Z7398,Z3613,Z3613⟩⟩,⟨⟨Z1161,Z4758,Z1161,Z1161⟩,⟨Z1950,Z6064,Z1950,Z1950⟩,⟨Z2958,Z6955,Z2958,Z2958⟩,⟨Z3861,(R Z7479 u118 118),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3868,Z7485,(R u65 Z32 65)⟩,⟨Z1180,Z4770,Z1180,Z1180⟩,⟨(R (R Z1971 u110 110) u118 118),Z6076,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u50 Z2964 50),(R Z6966 u118 118),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z375,Z4126,(R Z7569 u85 85),Z375⟩,⟨(R u75 Z1394 75),Z5164,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2144,(R Z6404 u85 85),Z2144,Z2144⟩,⟨Z3157,Z7082,Z3157,Z3157⟩⟩,⟨⟨Z645,Z4342,(R (R Z7668 u85 85) u118 118),Z645⟩,⟨(R u96 Z1549 96),Z5477,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2311,Z6620,Z2311,Z2311⟩,⟨Z3413,(R Z7199 u74 74),Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4558,Z7773,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u50 Z1726 50),Z5745,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6825 u85 85),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3618,Z7403,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3974,(R Z7504 u85 85),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1210 32),Z4923,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2010,(R Z6152 u118 118),Z2010,Z2010⟩,⟨Z3009,(R Z6991 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z404,Z4182,Z7590,Z404⟩,⟨(R u32 Z1430 32),Z5203,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2191,(R Z6457 u85 85),Z2191,Z2191⟩,⟨Z3222,Z7100,Z3222,Z3222⟩⟩,⟨⟨Z678,Z4394,(R Z7696 u89 89),Z678⟩,⟨(R u32 Z1580 32),Z5574,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2349 48),Z6692,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3456,(R Z7220 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z1018,Z4618,(R Z7811 u118 118),Z1018⟩,⟨(R (R Z1815 u67 67) u115 115),Z5816,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u50 Z2746 50),Z6879,(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3680,Z7422,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z262,Z4030,Z7522,Z262⟩,⟨(R u96 Z1247 96),Z5060,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2041 48),(R Z6302 u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3073 u52 52),Z7012,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R u75 Z542 75),Z4230,Z7629,(R u75 Z542 75)⟩,⟨Z1475,Z5261,Z1475,Z1475⟩,⟨(R Z2236 u111 111),(R Z6492 u85 85),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3261 u111 111),(R Z7119 u89 89),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z746 u11 11),Z4452,(R (R Z7724 u89 89) u118 118),(R Z746 u11 11)⟩,⟨(R u32 Z1629 32),Z5658,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),(R Z6736 u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3514,(R (R Z7241 u74 74) u89 89),Z3514,Z3514⟩⟩,⟨⟨(R u5 Z1056 5),Z4670,(R u5 Z1056 5),(R u5 Z1056 5)⟩,⟨(R u116 Z1856 116),Z5870,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2821,(R Z6903 u74 74),Z2821,Z2821⟩,⟨Z3735,(R Z7440 u89 89),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z310,Z4078,Z7543,Z310⟩,⟨Z1329,Z5100,Z1329,Z1329⟩,⟨Z2079,(R Z6356 u85 85),Z2079,Z2079⟩,⟨Z3115,(R Z7043 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R Z590 u11 11),Z4286,(R Z7649 u85 85),(R Z590 u11 11)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5309,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2279 112),Z6556,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3335,Z7141,Z3335,Z3335⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4502,Z7750,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),Z5710,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2482 112),Z6791,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3560,(R Z7270 u74 74),Z3560,Z3560⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z4726,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R Z1919 u69 69),(R Z6035 u74 74),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u116 Z2873 116),(R Z6941 u118 118),(R u116 Z2873 116),(R u116 Z2873 116)⟩,⟨Z3829,Z7460,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3875,Z7491,Z159⟩,⟨Z1193,Z4848,Z1193,Z1193⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6104 u74 74),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2984,(R Z6972 u85 85),Z2984,Z2984⟩⟩,⟨⟨Z380,Z4142,(R Z7575 u85 85),Z380⟩,⟨Z1404,Z5178,Z1404,Z1404⟩,⟨Z2162,(R Z6432 u118 118),Z2162,Z2162⟩,⟨Z3175,Z7086,Z3175,Z3175⟩⟩,⟨⟨Z651,Z4352,(R (R Z7679 u85 85) u118 118),Z651⟩,⟨(R u96 Z1559 96),Z5492,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2315,Z6640,Z2315,Z2315⟩,⟨Z3420,(R (R Z7204 u74 74) u89 89),Z3420,Z3420⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4574,Z7781,(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1759 u114 114),Z5749,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u116 Z2673 116),(R Z6836 u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3642,Z7409,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3984,(R Z7509 u85 85),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u32 Z1218 32),Z4933,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2019,Z6159,Z2019,Z2019⟩,⟨Z3028,(R Z6996 u118 118),Z3028,Z3028⟩⟩,⟨⟨(R u65 Z450 65),Z4196,Z7595,(R u65 Z450 65)⟩,⟨(R u96 Z1444 96),Z5224,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2213 u11 11),(R Z6462 u85 85),(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨Z3228,Z7105,Z3228,Z3228⟩⟩,⟨⟨Z694,Z4410,(R Z7701 u89 89),Z694⟩,⟨(R u96 Z1600 96),Z5583,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2359 48),Z6704,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3464,(R (R Z7228 u74 74) u85 85),Z3464,Z3464⟩⟩,⟨⟨(R u116 Z1025 116),Z4626,Z7832,(R u116 Z1025 116)⟩,⟨Z1822,Z5831,Z1822,Z1822⟩,⟨(R u50 Z2751 50),Z6888,(R u50 Z2751 50),(R u50 Z2751 50)⟩,⟨Z3697,(R Z7426 u85 85),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z287,Z4046,Z7527,Z287⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5064,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),Z6314,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u116 Z3080 116),(R Z7017 u118 118),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u75 Z550 75),Z4242,(R (R Z7635 u85 85) u89 89),(R u75 Z550 75)⟩,⟨Z1483,Z5265,Z1483,Z1483⟩,⟨(R u48 Z2248 48),(R (R Z6516 u89 89) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7124 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u75 Z761 75),Z4466,(R Z7728 u89 89),(R u75 Z761 75)⟩,⟨(R u32 Z1636 32),Z5681,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2456 48),(R Z6750 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3527,(R (R Z7247 u74 74) u89 89),Z3527,Z3527⟩⟩,⟨⟨Z1098,Z4682,Z1098,Z1098⟩,⟨(R u116 Z1860 116),(R Z5887 u74 74),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2833,(R Z6907 u74 74),Z2833,Z2833⟩,⟨Z3759,Z7445,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z335,Z4090,Z7548,Z335⟩,⟨(R (R Z1354 u74 74) u89 89),Z5126,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6368,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7050 u74 74),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u75 Z601 75),Z4296,(R Z7653 u85 85),(R u75 Z601 75)⟩,⟨(R u32 Z1521 32),Z5414,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),Z6568,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3351,Z7148,Z3351,Z3351⟩⟩,⟨⟨Z883,Z4518,(R Z7759 u118 118),Z883⟩,⟨(R u96 Z1654 96),Z5723,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R Z6795 u89 89),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3572,(R (R Z7283 u74 74) u118 118),Z3572,Z3572⟩⟩,⟨⟨Z1148,Z4734,Z1148,Z1148⟩,⟨Z1924,Z6046,Z1924,Z1924⟩,⟨(R u113 Z2924 113),(R Z6947 u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3852,Z7465,Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3879,(R Z7496 u118 118),(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1197 u85 85),Z4903,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1993,(R Z6121 u85 85),Z1993,Z1993⟩,⟨(R Z2993 u114 114),(R (R Z6977 u85 85) u118 118),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z389,Z4158,(R Z7579 u89 89),Z389⟩,⟨Z1413,Z5186,Z1413,Z1413⟩,⟨Z2176,Z6444,Z2176,Z2176⟩,⟨Z3184,Z7091,Z3184,Z3184⟩⟩,⟨⟨(R Z665 u69 69),Z4366,(R Z7684 u85 85),(R Z665 u69 69)⟩,⟨Z1572,Z5508,Z1572,Z1572⟩,⟨Z2339,Z6652,Z2339,Z2339⟩,⟨Z3436,(R Z7208 u74 74),Z3436,Z3436⟩⟩,⟨⟨Z990,Z4590,Z7792,Z990⟩,⟨Z1765,Z5785,Z1765,Z1765⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z6853,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3651,Z7413,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3998,(R Z7513 u89 89),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u96 Z1232 96),Z5001,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2027 u111 111),(R Z6200 u74 74),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z3037,Z7000,Z3037,Z3037⟩⟩,⟨⟨Z478,Z4206,Z7605,Z478⟩,⟨(R u96 Z1451 96),Z5239,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2219 75),(R (R Z6473 u85 85) u118 118),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3235,(R Z7109 u85 85),Z3235,Z3235⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4426,(R (R Z7707 u89 89) u118 118),(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1604 96),Z5603,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),(R Z6714 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3498,(R (R (R Z7233 u74 74) u85 85) u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u116 Z1030 116),Z4642,(R Z7848 u118 118),(R u116 Z1030 116)⟩,⟨Z1845,Z5852,Z1845,Z1845⟩,⟨Z2795,Z6892,Z2795,Z2795⟩,⟨Z3704,(R Z7431 u85 85),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4056,Z7531,(R (R Z294 u66 66) u69 69)⟩,⟨Z1309,Z5068,Z1309,Z1309⟩,⟨(R u112 Z2064 112),Z6322,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u116 Z3092 116),(R Z7028 u118 118),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z4258,(R (R Z7640 u85 85) u89 89),(R u75 (R Z559 u67 67) 75)⟩,⟨Z1488,Z5284,Z1488,Z1488⟩,⟨(R u48 Z2255 48),(R Z6528 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7130,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z774 u111 111),Z4482,Z7737,(R Z774 u111 111)⟩,⟨(R u32 Z1642 32),Z5694,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2461 48),(R Z6760 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3536,(R Z7256 u74 74),Z3536,Z3536⟩⟩,⟨⟨Z1102,Z4698,Z1102,Z1102⟩,⟨Z1871,Z5956,Z1871,Z1871⟩,⟨(R Z2838 u115 115),(R Z6913 u74 74),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3763,Z7451,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4102,(R Z7558 u118 118),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5144,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2113,Z6388,Z2113,Z2113⟩,⟨Z3135,(R Z7071 u89 89),Z3135,Z3135⟩⟩,⟨⟨Z621,Z4310,(R Z7658 u85 85),Z621⟩,⟨(R u32 Z1531 32),Z5436,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2301,Z6588,Z2301,Z2301⟩,⟨Z3375,(R Z7164 u118 118),Z3375,Z3375⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4534,Z7763,(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1658 96),Z5730,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2518 113),Z6804,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3591,(R Z7288 u74 74),Z3591,Z3591⟩⟩,⟨⟨Z1155,Z4743,Z1155,Z1155⟩,⟨Z1941,(R Z6054 u85 85),Z1941,Z1941⟩,⟨(R u113 Z2936 113),Z6951,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3858,Z7470,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3883,Z7500,Z185⟩,⟨Z1201,Z4913,Z1201,Z1201⟩,⟨Z2004,Z6130,Z2004,Z2004⟩,⟨(R Z2998 u114 114),(R Z6981 u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z398,Z4170,(R Z7585 u89 89),Z398⟩,⟨(R u32 Z1420 32),Z5197,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2186 u74 74),(R (R Z6452 u85 85) u89 89),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3207 u110 110),(R Z7096 u89 89),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z670 u69 69),Z4382,(R Z7689 u89 89),(R Z670 u69 69)⟩,⟨(R u32 Z1576 32),Z5537,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z6680 u118 118),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3451,(R (R Z7215 u74 74) u85 85),Z3451,Z3451⟩⟩,⟨⟨Z1010,Z4602,Z7801,Z1010⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5809,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2719 113),(R Z6864 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3671,(R Z7418 u118 118),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z4014,(R Z7518 u89 89),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u96 Z1241 96),Z5056,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2032 48),(R Z6221 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3049 u115 115),Z7005,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4218,Z7615,(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1458 96),Z5257,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2229,(R Z6481 u85 85),Z2229,Z2229⟩,⟨Z3252,(R Z7114 u85 85),Z3252,Z3252⟩⟩,⟨⟨Z738,Z4442,(R (R Z7713 u89 89) u118 118),Z738⟩,⟨(R u96 Z1608 96),Z5624,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2404 48),(R Z6720 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3505,(R (R Z7237 u74 74) u85 85),Z3505,Z3505⟩⟩,⟨⟨Z1036,Z4656,Z1036,Z1036⟩,⟨Z1851,Z5860,Z1851,Z1851⟩,⟨(R (R Z2810 u51 51) u53 53),Z6897,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3719,(R Z7435 u89 89),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4066,Z7536,(R Z299 u66 66)⟩,⟨Z1315,Z5072,Z1315,Z1315⟩,⟨(R u112 Z2071 112),Z6338,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3101,Z7032,Z3101,Z3101⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z4270,(R Z7644 u85 85),(R u75 (R Z564 u67 67) 75)⟩,⟨Z1508,Z5303,Z1508,Z1508⟩,⟨(R u112 Z2269 112),Z6541,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3324,Z7135,Z3324,Z3324⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4492,Z7745,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1646 96),Z5704,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2467 48),Z6780,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3553,(R Z7262 u74 74),Z3553,Z3553⟩⟩,⟨⟨Z1133,Z4714,Z1133,Z1133⟩,⟨Z1899,(R Z6012 u118 118),Z1899,Z1899⟩,⟨Z2864,(R Z6934 u85 85),Z2864,Z2864⟩,⟨Z3823,(R Z7456 u118 118),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z353,Z4118,Z7564,Z353⟩,⟨Z1371,Z5152,Z1371,Z1371⟩,⟨Z2133,Z6398,Z2133,Z2133⟩,⟨Z3153,(R Z7077 u118 118),Z3153,Z3153⟩⟩,⟨⟨(R u5 Z633 5),Z4326,(R Z7663 u85 85),(R u5 Z633 5)⟩,⟨(R u32 Z1535 32),Z5459,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2305,Z6604,Z2305,Z2305⟩,⟨Z3395,Z7169,Z3395,Z3395⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4546,Z7767,(R (R Z933 u66 66) u114 114)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5741,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z6819 u85 85),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3614,(R Z7399 u85 85),Z3614,Z3614⟩⟩,⟨⟨Z1164,Z4760,Z1164,Z1164⟩,⟨Z1951,Z6065,Z1951,Z1951⟩,⟨Z2959,Z6956,Z2959,Z2959⟩,⟨Z3862,(R Z7480 u118 118),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3869,Z7486,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1184,Z4773,Z1184,Z1184⟩,⟨(R Z1972 u110 110),(R Z6084 u118 118),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2965,Z6967,Z2965,Z2965⟩⟩,⟨⟨Z377,Z4130,(R Z7570 u85 85),Z377⟩,⟨Z1395,Z5167,Z1395,Z1395⟩,⟨Z2145,Z6412,Z2145,Z2145⟩,⟨Z3158,(R Z7083 u85 85),Z3158,Z3158⟩⟩,⟨⟨Z647,Z4344,(R Z7670 u85 85),Z647⟩,⟨(R u96 Z1556 96),Z5478,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2312,Z6624,Z2312,Z2312⟩,⟨Z3415,(R Z7200 u74 74),Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4562,Z7774,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u50 Z1729 50),Z5746,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z6827 u85 85),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3619,Z7404,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3976,(R Z7505 u85 85),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1212 32),Z4924,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2013,Z6153,Z2013,Z2013⟩,⟨Z3018,Z6992,Z3018,Z3018⟩⟩,⟨⟨Z405,Z4186,(R Z7592 u118 118),Z405⟩,⟨(R u32 Z1431 32),Z5211,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2200,(R Z6458 u85 85),Z2200,Z2200⟩,⟨Z3223,(R Z7102 u118 118),Z3223,Z3223⟩⟩,⟨⟨Z679,Z4398,(R Z7697 u89 89),Z679⟩,⟨(R u32 Z1581 32),Z5576,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2350 48),Z6696,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3460,(R Z7223 u74 74),Z3460,Z3460⟩⟩,⟨⟨(R u116 Z1019 116),Z4620,Z7813,(R u116 Z1019 116)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5825,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2748,Z6880,Z2748,Z2748⟩,⟨Z3682,(R (R Z7423 u85 85) u89 89),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z263,Z4034,Z7523,Z263⟩,⟨Z1250,Z5061,Z1250,Z1250⟩,⟨(R u48 Z2044 48),(R Z6303 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3075,Z7013,Z3075,Z3075⟩⟩,⟨⟨(R u75 Z544 75),Z4234,Z7631,(R u75 Z544 75)⟩,⟨Z1476,Z5262,Z1476,Z1476⟩,⟨Z2242,(R Z6496 u89 89),Z2242,Z2242⟩,⟨(R Z3262 u111 111),(R Z7120 u89 89),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R Z747 u11 11),Z4454,(R (R Z7725 u89 89) u118 118),(R Z747 u11 11)⟩,⟨(R u32 Z1630 32),Z5661,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2409 48),(R Z6743 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3515,(R (R (R Z7243 u74 74) u89 89) u118 118),Z3515,Z3515⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4674,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1857,Z5871,Z1857,Z1857⟩,⟨Z2822,(R Z6904 u74 74),Z2822,Z2822⟩,⟨Z3737,(R Z7441 u89 89),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u5 Z314 5),Z4080,Z7544,(R u5 Z314 5)⟩,⟨Z1333,Z5103,Z1333,Z1333⟩,⟨Z2083,(R Z6357 u89 89),Z2083,Z2083⟩,⟨Z3121,(R Z7046 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z591,Z4288,(R Z7650 u85 85),Z591⟩,⟨(R (R Z1518 u85 85) u89 89),Z5312,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),Z6557,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3337,Z7143,Z3337,Z3337⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4510,Z7751,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1651 96),Z5712,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2483 112),Z6792,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3561,(R (R Z7273 u74 74) u118 118),Z3561,Z3561⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4730,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z1920 u69 69),(R Z6036 u74 74),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u116 Z2885 116),Z6942,(R u116 Z2885 116),(R u116 Z2885 116)⟩,⟨Z3830,Z7461,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3876,Z7492,Z160⟩,⟨Z1194,Z4854,Z1194,Z1194⟩,⟨Z1977,Z6111,Z1977,Z1977⟩,⟨Z2985,(R Z6973 u85 85),Z2985,Z2985⟩⟩,⟨⟨Z382,Z4146,(R Z7576 u85 85),Z382⟩,⟨(R u75 Z1405 75),Z5183,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2164,Z6433,Z2164,Z2164⟩,⟨Z3180,Z7087,Z3180,Z3180⟩⟩,⟨⟨Z654,Z4354,(R (R Z7680 u85 85) u118 118),Z654⟩,⟨(R u96 Z1560 96),Z5501,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2318,Z6641,Z2318,Z2318⟩,⟨Z3432,(R Z7205 u74 74),Z3432,Z3432⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4578,(R Z7787 u118 118),(R (R Z986 u67 67) u115 115)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5750,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u116 Z2674 116),(R Z6843 u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3644,Z7410,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3986,(R Z7510 u85 85),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u32 Z1219 32),Z4935,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2022,(R Z6184 u74 74),Z2022,Z2022⟩,⟨Z3031,Z6997,Z3031,Z3031⟩⟩,⟨⟨Z471,Z4198,(R Z7600 u118 118),Z471⟩,⟨(R u96 Z1445 96),Z5230,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2214 u11 11),(R Z6464 u85 85),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3232,Z7106,Z3232,Z3232⟩⟩,⟨⟨Z695,Z4414,(R Z7702 u89 89),Z695⟩,⟨(R u96 Z1601 96),Z5585,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),Z6708,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3465,(R (R Z7229 u74 74) u85 85),Z3465,Z3465⟩⟩,⟨⟨Z1027,Z4630,(R Z7843 u118 118),Z1027⟩,⟨Z1827,Z5836,Z1827,Z1827⟩,⟨(R u50 Z2752 50),(R Z6889 u85 85),(R u50 Z2752 50),(R u50 Z2752 50)⟩,⟨Z3699,(R Z7427 u85 85),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z288,Z4050,Z7528,Z288⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5065,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2050 48),Z6315,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3081,Z7019,Z3081,Z3081⟩⟩,⟨⟨(R u75 Z551 75),Z4246,(R (R Z7636 u85 85) u89 89),(R u75 Z551 75)⟩,⟨Z1484,Z5266,Z1484,Z1484⟩,⟨(R u48 Z2249 48),(R Z6520 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7125 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u75 Z762 75),Z4470,(R Z7730 u89 89),(R u75 Z762 75)⟩,⟨(R u32 Z1637 32),Z5684,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2457 48),(R Z6751 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3528,(R Z7249 u74 74),Z3528,Z3528⟩⟩,⟨⟨Z1099,Z4686,Z1099,Z1099⟩,⟨(R u116 Z1863 116),(R Z5934 u118 118),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2834 u115 115),(R Z6908 u74 74),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3760,Z7446,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z336,Z4094,Z7549,Z336⟩,⟨(R Z1355 u89 89),Z5137,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6372,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3132,Z7068,Z3132,Z3132⟩⟩,⟨⟨Z611,Z4298,(R (R Z7655 u85 85) u118 118),Z611⟩,⟨(R u32 Z1522 32),Z5417,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),Z6572,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3352,(R Z7153 u118 118),Z3352,Z3352⟩⟩,⟨⟨Z894,Z4522,(R Z7760 u118 118),Z894⟩,⟨(R u96 Z1655 96),Z5724,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2515 113),Z6798,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3578,(R (R Z7284 u74 74) u118 118),Z3578,Z3578⟩⟩,⟨⟨Z1149,Z4736,Z1149,Z1149⟩,⟨Z1930,Z6048,Z1930,Z1930⟩,⟨(R u113 Z2927 113),(R Z6948 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3854,Z7466,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3880,Z7497,(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1198 u85 85),Z4904,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1996,(R Z6122 u85 85),Z1996,Z1996⟩,⟨(R Z2994 u114 114),(R Z6978 u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z391,Z4162,(R Z7580 u89 89),Z391⟩,⟨(R u32 Z1414 32),Z5189,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2183 u110 110),Z6448,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3191,Z7092,Z3191,Z3191⟩⟩,⟨⟨(R Z666 u69 69),Z4370,(R Z7685 u85 85),(R Z666 u69 69)⟩,⟨(R u32 Z1573 32),Z5526,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2340,(R Z6673 u118 118),Z2340,Z2340⟩,⟨Z3437,(R (R Z7210 u74 74) u118 118),Z3437,Z3437⟩⟩,⟨⟨Z992,Z4594,Z7796,Z992⟩,⟨Z1770,Z5788,Z1770,Z1770⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z6856,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3654,Z7414,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z4002,(R Z7514 u89 89),(R u5 (R u1 Z206 1) 5)⟩,⟨(R u96 Z1235 96),Z5007,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2028 u111 111),(R Z6205 u74 74),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3044,Z7001,Z3044,Z3044⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4210,(R Z7607 u118 118),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),Z5241,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2223,(R (R Z6474 u85 85) u118 118),Z2223,Z2223⟩,⟨Z3236,(R Z7110 u85 85),Z3236,Z3236⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4430,(R Z7708 u89 89),(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1605 96),Z5605,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),Z6717,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3500,(R (R Z7234 u74 74) u85 85),Z3500,Z3500⟩⟩,⟨⟨(R u116 Z1031 116),Z4646,Z7850,(R u116 Z1031 116)⟩,⟨Z1846,Z5855,Z1846,Z1846⟩,⟨Z2796,Z6893,Z2796,Z2796⟩,⟨Z3706,(R Z7432 u85 85),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4058,Z7532,(R (R Z295 u66 66) u69 69)⟩,⟨Z1310,Z5069,Z1310,Z1310⟩,⟨(R u112 Z2065 112),Z6324,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u116 Z3093 116),(R Z7029 u118 118),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z4260,(R (R Z7641 u85 85) u89 89),(R u75 (R Z560 u67 67) 75)⟩,⟨Z1489,Z5287,Z1489,Z1489⟩,⟨(R u48 Z2259 48),(R Z6532 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7132 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z777,Z4484,Z7738,Z777⟩,⟨(R u96 Z1643 96),Z5696,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2462 48),(R Z6761 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3540,(R Z7257 u74 74),Z3540,Z3540⟩⟩,⟨⟨Z1105,Z4702,Z1105,Z1105⟩,⟨Z1873,(R Z5964 u74 74),Z1873,Z1873⟩,⟨(R Z2839 u115 115),(R Z6914 u74 74),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3764,Z7452,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4106,(R Z7560 u118 118),(R (R Z349 u67 67) u69 69)⟩,⟨(R Z1359 u74 74),Z5145,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2116,Z6392,Z2116,Z2116⟩,⟨Z3141,Z7073,Z3141,Z3141⟩⟩,⟨⟨Z622,Z4314,(R Z7659 u85 85),Z622⟩,⟨(R u32 Z1532 32),Z5441,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2302,Z6592,Z2302,Z2302⟩,⟨Z3392,(R Z7165 u118 118),Z3392,Z3392⟩⟩,⟨⟨Z920,Z4536,Z7764,Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5731,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),Z6805,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3595,(R Z7290 u74 74),Z3595,Z3595⟩⟩,⟨⟨Z1159,Z4751,Z1159,Z1159⟩,⟨Z1943,(R Z6056 u85 85),Z1943,Z1943⟩,⟨Z2946,Z6952,Z2946,Z2946⟩,⟨Z3859,Z7471,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3884,(R (R Z7501 u85 85) u89 89),Z186⟩,⟨(R u32 Z1203 32),Z4916,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2006,Z6132,Z2006,Z2006⟩,⟨Z2999,(R Z6982 u89 89),Z2999,Z2999⟩⟩,⟨⟨Z400,Z4172,(R Z7586 u89 89),Z400⟩,⟨(R u32 Z1424 32),Z5198,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6453 u85 85),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R (R Z3208 u110 110) u118 118),Z7097,(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z671,Z4386,(R (R Z7692 u89 89) u118 118),Z671⟩,⟨(R u32 Z1577 32),Z5538,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6684 u118 118),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3452,(R (R Z7216 u74 74) u89 89),Z3452,Z3452⟩⟩,⟨⟨(R Z1011 u52 52),Z4606,(R Z7808 u118 118),(R Z1011 u52 52)⟩,⟨Z1796,Z5810,Z1796,Z1796⟩,⟨(R u113 Z2724 113),(R Z6875 u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3672,Z7419,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z4018,(R Z7519 u89 89),(R u5 (R u1 Z213 1) 5)⟩,⟨(R u96 Z1242 96),Z5057,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2035 48),(R Z6224 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3050 u115 115),Z7006,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4222,Z7617,(R (R Z484 u2 2) u9 9)⟩,⟨Z1466,Z5258,Z1466,Z1466⟩,⟨(R u75 Z2230 75),(R Z6484 u85 85),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3255,(R Z7115 u85 85),Z3255,Z3255⟩⟩,⟨⟨Z739,Z4444,(R Z7714 u89 89),Z739⟩,⟨Z1624,Z5636,Z1624,Z1624⟩,⟨(R u48 Z2405 48),Z6723,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3506,(R (R Z7238 u74 74) u89 89),Z3506,Z3506⟩⟩,⟨⟨Z1044,Z4658,Z1044,Z1044⟩,⟨(R u116 Z1852 116),Z5864,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6898,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3721,(R Z7436 u89 89),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z300,Z4068,Z7539,Z300⟩,⟨Z1316,Z5083,Z1316,Z1316⟩,⟨(R u112 Z2073 112),Z6342,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3105,Z7034,Z3105,Z3105⟩⟩,⟨⟨Z565,Z4274,(R Z7645 u85 85),Z565⟩,⟨(R (R Z1513 u85 85) u89 89),Z5304,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),Z6542,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3328,Z7136,Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4494,Z7746,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1647 96),Z5705,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2469 48),(R Z6781 u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3555,(R Z7265 u74 74),Z3555,Z3555⟩⟩,⟨⟨Z1138,Z4718,Z1138,Z1138⟩,⟨Z1900,Z6020,Z1900,Z1900⟩,⟨(R Z2865 u52 52),(R Z6935 u89 89),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3826,Z7457,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z354,Z4120,Z7565,Z354⟩,⟨Z1375,Z5158,Z1375,Z1375⟩,⟨Z2134,Z6400,Z2134,Z2134⟩,⟨Z3154,Z7078,Z3154,Z3154⟩⟩,⟨⟨Z634,Z4330,(R Z7664 u85 85),Z634⟩,⟨(R u96 Z1546 96),Z5460,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2306,(R Z6612 u118 118),Z2306,Z2306⟩,⟨Z3397,(R Z7188 u74 74),Z3397,Z3397⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4550,Z7768,(R (R Z934 u66 66) u114 114)⟩,⟨Z1712,Z5742,Z1712,Z1712⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z6821 u85 85),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3615,(R Z7400 u89 89),Z3615,Z3615⟩⟩,⟨⟨Z1167,Z4761,Z1167,Z1167⟩,⟨Z1954,Z6066,Z1954,Z1954⟩,⟨(R u50 Z2960 50),Z6958,(R u50 Z2960 50),(R u50 Z2960 50)⟩,⟨Z3863,(R Z7481 u118 118),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3873,(R Z7489 u85 85),Z141⟩,⟨Z1191,Z4779,Z1191,Z1191⟩,⟨(R (R Z1974 u110 110) u118 118),Z6094,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2978,Z6969,Z2978,Z2978⟩⟩,⟨⟨Z378,Z4134,(R Z7571 u85 85),Z378⟩,⟨(R u75 Z1396 75),Z5173,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2146,Z6420,Z2146,Z2146⟩,⟨Z3163,(R Z7084 u89 89),Z3163,Z3163⟩⟩,⟨⟨Z648,Z4346,(R Z7672 u85 85),Z648⟩,⟨(R u96 Z1557 96),Z5479,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2313,(R Z6634 u118 118),Z2313,Z2313⟩,⟨Z3417,(R Z7202 u74 74),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4566,Z7775,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5747,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u116 Z2671 116),(R Z6828 u85 85),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3620,(R Z7406 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3978,(R (R Z7507 u85 85) u118 118),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1215 32),Z4926,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2015,Z6155,Z2015,Z2015⟩,⟨(R (R Z3023 u51 51) u57 57),Z6993,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4190,Z7593,(R u75 (R u65 Z443 65) 75)⟩,⟨(R u32 Z1432 32),Z5217,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2203,(R Z6460 u85 85),Z2203,Z2203⟩,⟨Z3225,Z7103,Z3225,Z3225⟩⟩,⟨⟨Z692,Z4402,(R Z7698 u89 89),Z692⟩,⟨(R u32 Z1582 32),Z5579,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2351 48),Z6698,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3462,(R Z7224 u74 74),Z3462,Z3462⟩⟩,⟨⟨(R u116 Z1022 116),Z4622,Z7817,(R u116 Z1022 116)⟩,⟨Z1818,Z5827,Z1818,Z1818⟩,⟨Z2749,Z6886,Z2749,Z2749⟩,⟨Z3683,(R Z7424 u85 85),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z267,Z4038,Z7524,Z267⟩,⟨Z1255,Z5062,Z1255,Z1255⟩,⟨(R u48 Z2045 48),(R Z6304 u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3077 u52 52),Z7014,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u75 Z545 75),Z4236,(R (R Z7633 u85 85) u89 89),(R u75 Z545 75)⟩,⟨Z1479,Z5263,Z1479,Z1479⟩,⟨(R u48 Z2243 48),(R Z6504 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3264,(R Z7121 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z748,Z4458,(R (R Z7726 u89 89) u118 118),Z748⟩,⟨(R u32 Z1633 32),Z5678,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2410 48),Z6744,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3519,(R (R Z7244 u74 74) u89 89),Z3519,Z3519⟩⟩,⟨⟨Z1095,Z4676,Z1095,Z1095⟩,⟨(R u116 Z1858 116),Z5872,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2823,(R (R Z6905 u74 74) u85 85),Z2823,Z2823⟩,⟨Z3756,(R Z7442 u89 89),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z320,Z4082,Z7545,Z320⟩,⟨Z1348,Z5110,Z1348,Z1348⟩,⟨Z2084,Z6364,Z2084,Z2084⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7048 u74 74) u118 118),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u75 Z599 75),Z4290,(R Z7651 u85 85),(R u75 Z599 75)⟩,⟨Z1519,Z5362,Z1519,Z1519⟩,⟨(R u112 Z2281 112),Z6560,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3339,Z7145,Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4512,Z7752,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1652 96),Z5720,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2484 112),Z6793,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3564,(R Z7275 u74 74),Z3564,Z3564⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z4732,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R Z1922 u69 69),Z6042,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2890 u118 118),Z6945,(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z3831,(R Z7463 u118 118),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3877,Z7493,Z161⟩,⟨(R Z1195 u85 85),Z4875,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1989,Z6115,Z1989,Z1989⟩,⟨Z2988,(R Z6974 u85 85),Z2988,Z2988⟩⟩,⟨⟨Z383,Z4150,(R Z7577 u85 85),Z383⟩,⟨(R u75 Z1406 75),Z5184,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2165,Z6436,Z2165,Z2165⟩,⟨Z3181,Z7088,Z3181,Z3181⟩⟩,⟨⟨Z657,Z4358,(R (R Z7681 u85 85) u118 118),Z657⟩,⟨(R u96 Z1561 96),Z5502,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2319,Z6644,Z2319,Z2319⟩,⟨Z3433,(R Z7206 u74 74),Z3433,Z3433⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4582,(R Z7788 u118 118),(R (R Z988 u67 67) u115 115)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5751,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z6844,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3647,(R Z7411 u85 85),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z3990,(R Z7511 u85 85),(R u5 (R u1 Z200 1) 5)⟩,⟨(R u32 Z1221 32),Z4936,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2024 u111 111),(R (R Z6185 u74 74) u85 85),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3032,Z6998,Z3032,Z3032⟩⟩,⟨⟨Z472,Z4200,Z7601,Z472⟩,⟨(R u96 Z1446 96),Z5236,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2217,(R Z6465 u85 85),Z2217,Z2217⟩,⟨Z3233,(R (R Z7107 u85 85) u89 89),Z3233,Z3233⟩⟩,⟨⟨Z697,Z4418,(R Z7704 u89 89),Z697⟩,⟨(R u96 Z1602 96),Z5586,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2361 48),Z6710,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3467,(R (R Z7230 u74 74) u85 85),Z3467,Z3467⟩⟩,⟨⟨(R u116 Z1028 116),Z4634,(R Z7846 u118 118),(R u116 Z1028 116)⟩,⟨(R Z1843 u52 52),Z5837,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2754,(R Z6890 u89 89),Z2754,Z2754⟩,⟨Z3701,(R (R Z7429 u85 85) u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z289,Z4052,Z7529,Z289⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5066,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),Z6318,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u116 Z3086 116),Z7021,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u75 Z554 75),Z4250,(R (R (R Z7638 u85 85) u89 89) u118 118),(R u75 Z554 75)⟩,⟨Z1485,Z5267,Z1485,Z1485⟩,⟨(R u48 Z2253 48),(R Z6524 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7128,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z764,Z4474,Z7733,Z764⟩,⟨(R u32 Z1638 32),Z5686,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2458 48),(R (R Z6753 u74 74) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3531,(R (R Z7252 u74 74) u118 118),Z3531,Z3531⟩⟩,⟨⟨Z1100,Z4690,Z1100,Z1100⟩,⟨(R u116 Z1864 116),Z5951,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2835 u115 115),(R Z6909 u74 74),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3761,(R Z7448 u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z346,Z4096,Z7551,Z346⟩,⟨(R (R Z1356 u74 74) u89 89),Z5140,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6381 u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3133,Z7069,Z3133,Z3133⟩⟩,⟨⟨(R Z617 u74 74),Z4302,(R Z7656 u85 85),(R Z617 u74 74)⟩,⟨(R u32 Z1523 32),Z5422,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2292,(R Z6584 u118 118),Z2292,Z2292⟩,⟨Z3353,Z7157,Z3353,Z3353⟩⟩,⟨⟨(R u50 Z898 50),Z4526,(R Z7761 u118 118),(R u50 Z898 50)⟩,⟨(R u96 Z1656 96),Z5727,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2516 113),Z6802,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3579,(R (R Z7286 u74 74) u118 118),Z3579,Z3579⟩⟩,⟨⟨Z1151,Z4737,Z1151,Z1151⟩,⟨Z1931,Z6052,Z1931,Z1931⟩,⟨(R u113 Z2930 113),Z6949,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3855,Z7467,Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R Z166 u3 3),Z3881,Z7498,(R Z166 u3 3)⟩,⟨Z1199,Z4910,Z1199,Z1199⟩,⟨Z2001,(R Z6124 u85 85),Z2001,Z2001⟩,⟨(R Z2996 u114 114),(R Z6979 u85 85),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z392,Z4164,(R Z7581 u89 89),Z392⟩,⟨(R u32 Z1418 32),Z5192,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R Z2184 u74 74) u110 110),(R (R Z6449 u85 85) u89 89),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R (R Z3205 u110 110) u118 118),Z7093,(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨(R Z668 u69 69),Z4374,(R Z7687 u85 85),(R Z668 u69 69)⟩,⟨(R u32 Z1574 32),Z5529,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2341,(R Z6676 u118 118),Z2341,Z2341⟩,⟨Z3439,(R Z7211 u74 74),Z3439,Z3439⟩⟩,⟨⟨Z995,Z4596,(R Z7798 u118 118),Z995⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5797,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6859,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3656,Z7415,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4006,(R Z7515 u89 89),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u96 Z1236 96),Z5028,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2029 u111 111),(R (R Z6214 u74 74) u118 118),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3046 u115 115),Z7002,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4212,Z7608,(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1456 96),Z5242,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2224 75),(R (R Z6476 u85 85) u118 118),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3248,(R Z7111 u85 85),Z3248,Z3248⟩⟩,⟨⟨(R Z721 u110 110),Z4434,(R Z7709 u89 89),(R Z721 u110 110)⟩,⟨(R u96 Z1606 96),Z5606,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),Z6718,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3501,(R (R Z7235 u74 74) u85 85),Z3501,Z3501⟩⟩,⟨⟨(R u116 Z1034 116),Z4650,Z7851,(R u116 Z1034 116)⟩,⟨(R u116 Z1847 116),Z5856,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2797,Z6894,Z2797,Z2797⟩,⟨Z3708,(R Z7433 u85 85),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4062,(R Z7534 u118 118),(R (R Z296 u66 66) u69 69)⟩,⟨Z1312,Z5070,Z1312,Z1312⟩,⟨(R u112 Z2067 112),(R Z6330 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3094,(R Z7030 u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z4262,(R (R Z7642 u85 85) u89 89),(R u75 (R Z562 u67 67) 75)⟩,⟨Z1490,Z5293,Z1490,Z1490⟩,⟨(R u48 Z2260 48),Z6536,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7133,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4486,Z7741,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1644 96),Z5697,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2465 48),(R Z6762 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3542,(R (R Z7260 u74 74) u118 118),Z3542,Z3542⟩⟩,⟨⟨Z1114,Z4706,Z1114,Z1114⟩,⟨(R u5 Z1875 5),(R Z5981 u85 85),(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨Z2840,Z6932,Z2840,Z2840⟩,⟨Z3820,Z7453,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4110,Z7561,(R Z350 u69 69)⟩,⟨Z1360,Z5146,Z1360,Z1360⟩,⟨Z2130,Z6393,Z2130,Z2130⟩,⟨Z3147,Z7074,Z3147,Z3147⟩⟩,⟨⟨Z628,Z4318,(R Z7660 u85 85),Z628⟩,⟨(R u32 Z1533 32),Z5453,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2303,Z6600,Z2303,Z2303⟩,⟨Z3393,Z7167,Z3393,Z3393⟩⟩,⟨⟨(R Z931 u114 114),Z4538,Z7765,(R Z931 u114 114)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5733,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2520 113),Z6814,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3596,(R Z7291 u74 74),Z3596,Z3596⟩⟩,⟨⟨Z1160,Z4757,Z1160,Z1160⟩,⟨Z1946,Z6062,Z1946,Z1946⟩,⟨(R u50 Z2957 50),(R Z6954 u118 118),(R u50 Z2957 50),(R u50 Z2957 50)⟩,⟨Z3860,Z7473,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3885,(R Z7502 u85 85),Z187⟩,⟨(R u32 Z1206 32),Z4921,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2007,Z6136,Z2007,Z2007⟩,⟨Z3005,(R (R Z6987 u89 89) u118 118),Z3005,Z3005⟩⟩,⟨⟨Z401,Z4174,Z7588,Z401⟩,⟨(R u32 Z1425 32),Z5200,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6454 u85 85),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R (R Z3210 u110 110) u118 118),Z7098,(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z676,Z4390,(R Z7694 u89 89),Z676⟩,⟨(R u32 Z1578 32),Z5540,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6686 u118 118),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3454,(R Z7217 u74 74),Z3454,Z3454⟩⟩,⟨⟨(R Z1014 u52 52),Z4610,(R Z7809 u118 118),(R Z1014 u52 52)⟩,⟨(R Z1812 u115 115),Z5813,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z6877 u118 118),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3675,Z7420,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z247,Z4022,(R Z7520 u89 89),Z247⟩,⟨(R u96 Z1244 96),Z5058,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),Z6293,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3051 u115 115),Z7007,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u75 Z539 75),Z4226,(R Z7623 u118 118),(R u75 Z539 75)⟩,⟨Z1471,Z5259,Z1471,Z1471⟩,⟨(R u75 Z2231 75),(R Z6485 u85 85),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R Z3258 u111 111),(R Z7116 u85 85),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z740,Z4446,(R Z7717 u89 89),Z740⟩,⟨(R u32 Z1627 32),Z5649,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2406 48),(R Z6726 u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3510,(R (R Z7239 u74 74) u89 89),Z3510,Z3510⟩⟩,⟨⟨(R u5 Z1045 5),Z4662,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨Z1853,Z5865,Z1853,Z1853⟩,⟨Z2815,Z6899,Z2815,Z2815⟩,⟨Z3724,(R Z7437 u89 89),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z308,Z4070,(R Z7541 u118 118),Z308⟩,⟨Z1317,Z5091,Z1317,Z1317⟩,⟨(R u112 Z2074 112),Z6344,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3108,Z7035,Z3108,Z3108⟩⟩,⟨⟨(R Z587 u11 11),Z4278,(R (R Z7647 u85 85) u118 118),(R Z587 u11 11)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5305,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2274 112),Z6544,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3331,Z7137,Z3331,Z3331⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4496,Z7747,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),Z5706,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2471 48),Z6785,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3557,(R (R Z7267 u74 74) u118 118),Z3557,Z3557⟩⟩,⟨⟨(R Z1142 u85 85),Z4720,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1905,Z6026,Z1905,Z1905⟩,⟨(R Z2866 u52 52),Z6936,(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3827,Z7458,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z356,Z4122,(R (R Z7567 u85 85) u89 89),Z356⟩,⟨(R Z1383 u11 11),Z5160,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2135,(R Z6401 u85 85),Z2135,Z2135⟩,⟨Z3155,Z7080,Z3155,Z3155⟩⟩,⟨⟨(R u5 Z638 5),Z4334,(R Z7665 u85 85),(R u5 Z638 5)⟩,⟨(R u96 Z1547 96),Z5462,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2308,Z6613,Z2308,Z2308⟩,⟨Z3399,(R (R Z7191 u74 74) u89 89),Z3399,Z3399⟩⟩,⟨⟨Z936,Z4554,Z7769,Z936⟩,⟨Z1723,Z5743,Z1723,Z1723⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z6822 u85 85),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3616,Z7401,Z3616,Z3616⟩⟩,⟨⟨Z1172,Z4763,Z1172,Z1172⟩,⟨Z1957,Z6070,Z1957,Z1957⟩,⟨(R u50 Z2961 50),(R Z6959 u85 85),(R u50 Z2961 50),(R u50 Z2961 50)⟩,⟨Z3864,(R Z7482 u118 118),Z3864,Z3864⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41101 ok41101)
