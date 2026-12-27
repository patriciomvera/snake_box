import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s25017 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 8043483061248158040088) (lf 2113540) (lf 2113540)) (node (lf 3288719377) (lf 9298086856935755857978) (lf 3288719377) (lf 3288719377)) (node (lf 12544200349672429731860) (lf 1098953083654602760) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 114852675792889672658288700) (lf 1126008766681628722) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 43433863553039) (lf 7822239225953552613400) (lf 43433863553039) (lf 43433863553039)) (node (lf 1531963) (lf 1157515273583230988) (lf 1531963) (lf 1531963)) (node (lf 138003542139091) (lf 693632411296284686) (lf 138003542139091) (lf 138003542139091)) (lf 3424537)) (node (node (lf 1270064576834273307) (lf 6862999529118679597084) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1564849) (lf 141303753916438) (lf 1564849) (lf 1564849)) (node (lf 1827033) (lf 945866977925742612) (lf 1827033) (lf 1827033)) (lf 3195219)) (node (node (lf 1319069) (lf 8855355976573503766558) (lf 1319069) (lf 1319069)) (node (lf 59929625469003) (lf 141303619682412) (lf 59929625469003) (lf 59929625469003)) (node (lf 66528305913909) (lf 84669777723418) (lf 66528305913909) (lf 66528305913909)) (lf 6862873421732043227152))) (node (node (node (lf 13355835527) (lf 9150296712871999160344) (lf 13355835527) (lf 13355835527)) (node (lf 32439284441139) (lf 9372081006510169096264) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003799) (lf 76973061881868) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445881521099733975230) (lf 137447141654578) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 44531361898505) (lf 8043681219631762702360) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548349) (lf 738678859104550926) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 1125977980355887118) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3473695)) (node (node (lf 8043618172539944263818) (lf 8043735265026314502172) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14228750536) (lf 891802896977936420) (lf 14228750536) (lf 14228750536)) (node (lf 958573) (lf 909811792090447894) (lf 958573) (lf 958573)) (lf 3473761)) (node (node (lf 11745435783) (lf 8043618178033072422952) (lf 11745435783) (lf 11745435783)) (node (lf 61028197556239) (lf 630578721870413832) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528440148023) (lf 9224317877447106904090) (lf 66528440148023) (lf 66528440148023)) (lf 9297861653864642740240))) (node (node (node (lf 900803498022609030) (lf 9297915701458217795608) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 103366442524836) (lf 9372081028500401651824) (lf 103366442524836) (lf 103366442524836)) (node (lf 1108007568553951430) (lf 909804095509250060) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3252619) (lf 945866979670638666) (lf 3252619) (lf 3252619))) (node (node (lf 46732801155093) (lf 9372026936926361485336) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058205) (lf 84671052595220) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 137447140933652) (lf 14832804045) (lf 14832804045)) (lf 3195187)) (node (node (lf 121506572230797) (lf 6862963501421172195358) (lf 121506572230797) (lf 121506572230797)) (node (lf 117661167575174) (lf 115459526115378) (lf 117661167575174) (lf 117661167575174)) (node (lf 7584194605) (lf 108856349179926) (lf 7584194605) (lf 7584194605)) (lf 3506545)) (node (node (lf 1384585) (lf 9371864818334892130348) (lf 1384585) (lf 1384585)) (node (lf 5436448785) (lf 7305604282303086018568) (lf 5436448785) (lf 5436448785)) (node (lf 13872528070710259515448) (lf 7748524313849688014884) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 7822194185559232315408))) (node (node (node (lf 9887797121270329483268) (lf 7895990173451506008088) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8120639543) (lf 1157533965012746248) (lf 8120639543) (lf 8120639543)) (node (lf 14564368537) (lf 1098955282677858316) (lf 14564368537) (lf 14564368537)) (node (lf 3211535) (lf 1126034055449444460) (lf 3211535) (lf 3211535))) (node (node (lf 31337759285257) (lf 9150296715071022415900) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819325103) (lf 17247879188) (lf 12819325103) (lf 12819325103)) (node (lf 14967070927) (lf 1107975676205760532) (lf 14967070927) (lf 14967070927)) (lf 3547567)) (node (node (lf 86441664369572614550798350) (lf 6862999530218191224862) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 50033081294923) (lf 1126008769299300422) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974385) (lf 134148204118038) (lf 1974385) (lf 1974385)) (lf 3277179)) (node (node (lf 103915460010125) (lf 7896044232040197341236) (lf 103915460010125) (lf 103915460010125)) (node (lf 1522266157846528083) (lf 9224110701968642834440) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1702429936633724986) (lf 9224317882944665042980) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 8043744265628499492880)))) (node (node (node (node (lf 9799024774) (lf 6346391613663047041048) (lf 9799024774) (lf 9799024774)) (node (lf 7583703081) (lf 9298122885732774887482) (lf 7583703081) (lf 7583703081)) (node (lf 134704738771155) (lf 639588116256112652) (lf 134704738771155) (lf 134704738771155)) (node (lf 9445872513900345000124) (lf 1107996566926999602) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 113810124972175) (lf 9297978751853001097240) (lf 113810124972175) (lf 113810124972175)) (node (lf 8254873651) (lf 945844441829752844) (lf 8254873651) (lf 8254873651)) (node (lf 138003676356819) (lf 7305649321597894688782) (lf 138003676356819) (lf 138003676356819)) (lf 3195163)) (node (node (lf 102815008792731) (lf 9371765730346996776988) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548465) (lf 891801247240732698) (lf 1548465) (lf 1548465)) (node (lf 1810649) (lf 1126010965704917012) (lf 1810649) (lf 1810649)) (lf 3342675)) (node (node (lf 29140078338053) (lf 8043735266125826129950) (lf 29140078338053) (lf 29140078338053)) (node (lf 114912724082829) (lf 141304022384748) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104933028053) (lf 7453376403172240179226) (lf 139104933028053) (lf 139104933028053)) (lf 8043465042451602014224))) (node (node (node (lf 22541129293829) (lf 6420223625954293252120) (lf 22541129293829) (lf 22541129293829)) (node (lf 168229171806259) (lf 9372026966613175435342) (lf 168229171806259) (lf 168229171806259)) (node (lf 119311441748167) (lf 693631315676971020) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056895) (lf 909835983762571334) (lf 1056895) (lf 1056895))) (node (node (lf 82209907429036952849072140) (lf 9371846792941266337816) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107771) (lf 909815644944941070) (lf 8389107771) (lf 8389107771)) (node (lf 8389369947) (lf 9002902898769591320590) (lf 8389369947) (lf 8389369947)) (lf 3424553)) (node (node (lf 15944730714125) (lf 8855419025868775440412) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 1157540563961659428) (lf 1630279) (lf 1630279)) (node (lf 16712081577) (lf 1098962979258581014) (lf 16712081577) (lf 16712081577)) (lf 3178861)) (node (node (lf 11678318726) (lf 9298059825442386935848) (lf 11678318726) (lf 11678318726)) (node (lf 114912858267791) (lf 7305550239107557474312) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204444672215) (lf 1125984577426128922) (lf 140204444672215) (lf 140204444672215)) (lf 7526983229984559317008))) (node (node (node (lf 9597722763) (lf 7527046284777389129752) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 10805583892) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 1107962482066341900) (lf 5973401625) (lf 5973401625)) (node (lf 3318163) (lf 1107996566927278154) (lf 3318163) (lf 3318163))) (node (node (lf 30238650343447) (lf 6346391615862070296604) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091037) (lf 90168610816020) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 84669643309076) (lf 14832738461) (lf 14832738461)) (lf 3326259)) (node (node (lf 990895282853224588) (lf 8043555122140730982430) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 14027399367) (lf 17247879218) (lf 14027399367) (lf 14027399367)) (node (lf 8389501005) (lf 7382384662) (lf 8389501005) (lf 8389501005)) (lf 3277175)) (node (node (lf 3959808045) (lf 9298140892434703007788) (lf 3959808045) (lf 3959808045)) (node (lf 14027448525) (lf 693629116787933192) (lf 14027448525) (lf 14027448525)) (node (lf 16712130805) (lf 9076689887159191650340) (lf 16712130805) (lf 16712130805)) (lf 9371720687753653223440))) (node (node (node (lf 112710479093899) (lf 9371729699350954491928) (lf 112710479093899) (lf 112710479093899)) (node (lf 8120639529) (lf 88519813726216) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 738668406630416398) (lf 1794139) (lf 1794139)) (lf 3440913)) (node (node (lf 101165808427144) (lf 7379454319987958022172) (lf 101165808427144) (lf 101165808427144)) (node (lf 12819292319) (lf 141303753916436) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 115454224252948) (lf 17114587351) (lf 17114587351)) (lf 3293511)) (node (node (lf 122608365592731) (lf 7379535385880762466334) (lf 122608365592731) (lf 122608365592731)) (node (lf 120410416455883) (lf 1098989370558283850) (lf 120410416455883) (lf 120410416455883)) (node (lf 13577380161132188794928) (lf 7305649328194964455450) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3416479)) (node (node (lf 103365905588364) (lf 9372026952319524274228) (lf 103365905588364) (lf 103365905588364)) (node (lf 120410953392339) (lf 74774038855688) (lf 120410953392339) (lf 120410953392339)) (node (lf 139105067163867) (lf 1125990074984267812) (lf 139105067163867) (lf 139105067163867)) (lf 9372080975723843518480)))) (node (node (node (node (lf 1409392645) (lf 6862900447727854010392) (lf 1409392645) (lf 1409392645)) (node (lf 11879702673) (lf 9298140900131284402234) (lf 11879702673) (lf 11879702673)) (node (lf 16443482325) (lf 76969169551372) (lf 16443482325) (lf 16443482325)) (node (lf 69827243729007) (lf 1098993765584617522) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 7600770206283894702214) (lf 7896044216647034552344) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 138001394393243) (lf 88520082178060) (lf 138001394393243) (lf 138001394393243)) (node (lf 120410684874907) (lf 738668411596603406) (lf 120410684874907) (lf 120410684874907)) (lf 3375389)) (node (node (lf 102814874558603) (lf 7896044218846057807900) (lf 102814874558603) (lf 102814874558603)) (node (lf 1515681) (lf 88521021685786) (lf 1515681) (lf 1515681)) (node (lf 1777873) (lf 7382859796) (lf 1777873) (lf 1777873)) (lf 3359063)) (node (node (lf 10773132750418941878276) (lf 9298140884738121613342) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 14027432077) (lf 1108019659557224564) (lf 14027432077) (lf 14027432077)) (node (lf 1135043461982863572) (lf 9076689881661633511450) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 6715317483540607893520))) (node (node (node (lf 40133852274697) (lf 7379454317788934766616) (lf 40133852274697) (lf 40133852274697)) (node (lf 29140480991253) (lf 9298140915524447191126) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068499) (lf 7453223273088327909388) (lf 135804653068499) (lf 135804653068499)) (node (lf 2105599) (lf 9224317901636362715206) (lf 2105599) (lf 2105599))) (node (node (lf 7674566190327676371080) (lf 8043708241229526974488) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094009373) (lf 141296774512654) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 78072708431886) (lf 6241820701) (lf 6241820701)) (lf 3195179)) (node (node (lf 51129237069837) (lf 9372026939125384740892) (lf 51129237069837) (lf 51129237069837)) (node (lf 179226167279687) (lf 1157559255659610148) (lf 179226167279687) (lf 179226167279687)) (node (lf 16644964520) (lf 891802890870751254) (lf 16644964520) (lf 16644964520)) (lf 3211631)) (node (node (lf 1333096279248805896) (lf 9371765739143089799212) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 999913480378728646) (lf 891787497707831304) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 135805995245751) (lf 891802890870865956) (lf 135805995245751) (lf 135805995245751)) (lf 9297870661063897497616))) (node (node (node (lf 13624270987) (lf 9150359763266782461976) (lf 13624270987) (lf 13624270987)) (node (lf 65425170161687) (lf 1157502079175065608) (lf 65425170161687) (lf 65425170161687)) (node (lf 5973286937) (lf 891789699281633292) (lf 5973286937) (lf 5973286937)) (node (lf 3449251) (lf 1108000964973789266) (lf 3449251) (lf 3449251))) (node (node (lf 1252030385236410391) (lf 6862900449926877265948) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228341791) (lf 108862456250388) (lf 4228341791) (lf 4228341791)) (node (lf 6376087631) (lf 1125984577425457172) (lf 6376087631) (lf 6376087631)) (lf 3359035)) (node (node (lf 52228882915351) (lf 6862972508620426952734) (lf 52228882915351) (lf 52228882915351)) (node (lf 14027399367) (lf 909835987185123398) (lf 14027399367) (lf 14027399367)) (node (lf 13429788193594314162220) (lf 1126008766681628694) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3424633)) (node (node (lf 1417261) (lf 8043618181331607306286) (lf 1417261) (lf 1417261)) (node (lf 14027432137) (lf 738665109035188232) (lf 14027432137) (lf 14027432137)) (node (lf 16712114361) (lf 909817292064899108) (lf 16712114361) (lf 16712114361)) (lf 7600896307069098344464))) (node (node (node (lf 774704907479523466) (lf 7600869289869380583448) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416639129) (lf 1125988426656464904) (lf 12416639129) (lf 12416639129)) (node (lf 52232909840411) (lf 693632409685639182) (lf 52232909840411) (lf 52232909840411)) (lf 3178773)) (node (node (lf 972878685320454280) (lf 7600833263271384809500) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325151) (lf 141298250317846) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 137447141163028) (lf 17114587295) (lf 17114587295)) (lf 3195211)) (node (node (lf 8191210140627843104910) (lf 7896044219945569435678) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 120410416439435) (lf 141301337931858) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443662547) (lf 738675008666370074) (lf 16443662547) (lf 16443662547)) (lf 3539325)) (node (node (lf 7449485359) (lf 9371900852629469298742) (lf 7449485359) (lf 7449485359)) (node (lf 120410953375891) (lf 7748524298456525225992) (lf 120410953375891) (lf 120410953375891)) (node (lf 9372081034555501134010) (lf 9224471005331995918372) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 6420169582758764707864)))) (node (node (node (node (lf 9597689991) (lf 7822131139562495524888) (lf 9597689991) (lf 9597689991)) (node (lf 16174686381) (lf 9372026955618059157562) (lf 16174686381) (lf 16174686381)) (node (lf 48934106587159) (lf 76973196083212) (lf 48934106587159) (lf 48934106587159)) (node (lf 115457138711701987074490430) (lf 135247849947186) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 7600842271574514024582) (lf 9371783742546483036184) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1126004373065261210) (lf 141296773791758) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8191345281055680184474) (lf 909805195020877838) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3490077)) (node (node (lf 102815008776331) (lf 9297996768450533867548) (lf 102815008776331) (lf 102815008776331)) (node (lf 2105505) (lf 1107974029354909722) (lf 2105505) (lf 2105505)) (node (lf 1712289) (lf 137447141654548) (lf 1712289) (lf 1712289)) (lf 3318163)) (node (node (lf 11544101029) (lf 9372080983420424912926) (lf 11544101029) (lf 11544101029)) (node (lf 44535523139655) (lf 1126035157578367094) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135043461982617780) (lf 9002920919765170602010) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 7822122127965194256400))) (node (node (node (lf 92918464454791) (lf 7895963151853741735960) (lf 92918464454791) (lf 92918464454791)) (node (lf 93089501971846011145191444) (lf 9298239996915272777818) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 999917878962176198) (lf 9002749775282748817420) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3162371) (lf 1126008766681940038) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 7896161310237346398232) (lf 14161240211) (lf 14161240211)) (node (lf 12685107373) (lf 1125988427059118094) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 90162369576980) (lf 14832853205) (lf 14832853205)) (lf 3326251)) (node (node (lf 85837127663781805736280084) (lf 6862945487022662680606) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118210990497927) (lf 1125990077601628196) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250187) (lf 90167335747606) (lf 16846250187) (lf 16846250187)) (lf 3375473)) (node (node (lf 11342749833) (lf 9297996777246626889772) (lf 11342749833) (lf 11342749833)) (node (lf 5436465229) (lf 891787497707847688) (lf 5436465229) (lf 5436465229)) (node (lf 1117028513516011702) (lf 90167335862308) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 6641602564839673528336))) (node (node (node (lf 24740957921293) (lf 7379481339386699038744) (lf 24740957921293) (lf 24740957921293)) (node (lf 135252682408119) (lf 141296371138568) (lf 135252682408119) (lf 135252682408119)) (node (lf 16711885015) (lf 7748542315054057996300) (lf 16711885015) (lf 16711885015)) (node (lf 3547567) (lf 1126015363751723090) (lf 3547567) (lf 3547567))) (node (node (lf 13745439023113) (lf 7822131141761518780444) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228243487) (lf 141300800765972) (lf 4228243487) (lf 4228243487)) (node (lf 8523604047) (lf 945846087204503572) (lf 8523604047) (lf 8523604047)) (lf 3440961)) (node (node (lf 34636696838159) (lf 8855220868584682405918) (lf 34636696838159) (lf 34636696838159)) (node (lf 1777865) (lf 108862456578118) (lf 1777865) (lf 1777865)) (node (lf 69826438094895) (lf 7382859798) (lf 69826438094895) (lf 69826438094895)) (lf 3539321)) (node (node (lf 7315234829) (lf 9372026949020989390894) (lf 7315234829) (lf 7315234829)) (node (lf 14027399313) (lf 738665112927502344) (lf 14027399313) (lf 14027399313)) (node (lf 69827377979451) (lf 945846088949710884) (lf 69827377979451) (lf 69827377979451)) (lf 7600977371862391160848))) (node (node (node (lf 918828892453732493) (lf 6863008534118911098904) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622837) (lf 141296639574028) (lf 16711622837) (lf 16711622837)) (node (lf 67626072629275) (lf 945833992576483342) (lf 67626072629275) (lf 67626072629275)) (lf 3277079)) (node (node (lf 50031738724379) (lf 9371720694350722990108) (lf 50031738724379) (lf 50031738724379)) (node (lf 499761) (lf 10805411862) (lf 499761) (lf 499761)) (node (lf 1056857) (lf 108859033698324) (lf 1056857) (lf 1056857)) (lf 3342667)) (node (node (lf 270365) (lf 9297996769550045495326) (lf 270365) (lf 270365)) (node (lf 1053962173263995018) (lf 1126015366369067090) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 2007157) (lf 891797393312727066) (lf 2007157) (lf 2007157)) (lf 3506559)) (node (node (lf 11879702671) (lf 9372080996614564446262) (lf 11879702671) (lf 11879702671)) (node (lf 1089990970819895442) (lf 9224263824355973709832) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9372076526007534436538) (lf 108858899480626) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 7379400274593406222360))))) (node (node (node (node (node (lf 1138823) (lf 9297861658262689251352) (lf 1138823) (lf 1138823)) (node (lf 3288702993) (lf 9371873833230728282170) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726248130400632852) (lf 1098953083654619144) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 114852675792889672121417788) (lf 945866977925742642) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 43433863667727) (lf 7896026202248525037592) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124083) (lf 88520081686540) (lf 4094124083) (lf 4094124083)) (node (lf 138003542139083) (lf 7305604285601620901902) (lf 138003542139083) (lf 138003542139083)) (lf 3473689)) (node (node (lf 1270064576834289691) (lf 8043591149838238384156) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1564833) (lf 137449758998550) (lf 1564833) (lf 1564833)) (node (lf 1827025) (lf 111057922768916) (lf 1827025) (lf 1827025)) (lf 3227987)) (node (node (lf 1319065) (lf 7896134291938117009438) (lf 1319065) (lf 1319065)) (node (lf 59928551710733) (lf 135250735710316) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727329169461) (lf 1098962979258777626) (lf 68727329169461) (lf 68727329169461)) (lf 7526956208386795044880))) (node (node (node (lf 1630343) (lf 9297870665461944008728) (lf 1630343) (lf 1630343)) (node (lf 1378133375436881971) (lf 9372026965513663807564) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 65427317907479) (lf 6051225687487578062860) (lf 65427317907479) (lf 65427317907479)) (node (lf 1153061709118423230) (lf 1126035154961088562) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 26939175837705) (lf 8855337958876459368472) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094124085) (lf 88520215904270) (lf 4094124085) (lf 4094124085)) (node (lf 1810525) (lf 7453376396575170412558) (lf 1810525) (lf 1810525)) (lf 3490079)) (node (node (lf 8043618171440365453450) (lf 8043744272225569259548) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1671368) (lf 1157533966891794468) (lf 1671368) (lf 1671368)) (node (lf 892965) (lf 945840589646282774) (lf 892965) (lf 892965)) (lf 3490145)) (node (node (lf 12282306695) (lf 7822320299542938452008) (lf 12282306695) (lf 12282306695)) (node (lf 61029271330887) (lf 639585915219591176) (lf 61029271330887) (lf 61029271330887)) (node (lf 69826975031351) (lf 84669778198554) (lf 69826975031351) (lf 69826975031351)) (lf 9371648630159615164432))) (node (node (node (lf 900812294115631238) (lf 9371702677753190219800) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1098981675520925860) (lf 9372081032898448162936) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1777753) (lf 945832893065084940) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 9224317903835385970762) (lf 3260675) (lf 3260675))) (node (node (lf 46732801187861) (lf 9372062965723380514840) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091061) (lf 141297579147284) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 738675003700232212) (lf 16980353237) (lf 16980353237)) (lf 3227955)) (node (node (lf 990879889489084556) (lf 7527046288075924013086) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117661570228358) (lf 10805411890) (lf 117661570228358) (lf 117661570228358)) (node (lf 68727060930637) (lf 111055640870934) (lf 68727060930637) (lf 68727060930637)) (lf 3539313)) (node (node (lf 11879653541) (lf 8855364991469339918380) (lf 11879653541) (lf 11879653541)) (node (lf 7583965257) (lf 7453178234893030866952) (lf 7583965257) (lf 7583965257)) (node (lf 113643749955258445950812216) (lf 891802893421166628) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 7895981161854204739600))) (node (node (node (lf 9887797121271134789636) (lf 8043564126041450856472) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3825639449) (lf 909815644542287880) (lf 3825639449) (lf 3825639449)) (node (lf 16711885001) (lf 1107962482066817036) (lf 16711885001) (lf 16711885001)) (node (lf 3244303) (lf 1126035154961088620) (lf 3244303) (lf 3244303))) (node (node (lf 84628054252200188107210772) (lf 9297870667660967264284) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325087) (lf 134151224066068) (lf 12819325087) (lf 12819325087)) (node (lf 17114587355) (lf 1125990074983677972) (lf 17114587355) (lf 17114587355)) (lf 3211591)) (node (node (lf 86441664369572614550765582) (lf 7896017198347805163550) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 181424653697099) (lf 945866983227408458) (lf 181424653697099) (lf 181424653697099)) (node (lf 62129856946257) (lf 135247849963542) (lf 62129856946257) (lf 62129856946257)) (lf 3342715)) (node (node (lf 846773498580074636) (lf 8043618184630142189620) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 185823237144659) (lf 891787497708077064) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204713140467) (lf 90167336337444) (lf 140204713140467) (lf 140204713140467)) (lf 8855419019271705673744)))) (node (node (node (node (lf 872488965) (lf 6420178589958019465240) (lf 872488965) (lf 872488965)) (node (lf 7583703057) (lf 9371909862027747311674) (lf 7583703057) (lf 7583703057)) (node (lf 14832804051) (lf 7305550241306580729868) (lf 14832804051) (lf 14832804051)) (node (lf 1153060609606779068) (lf 1126010965704917042) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 113811198697611) (lf 9371765728147973521432) (lf 113811198697611) (lf 113811198697611)) (node (lf 67623924949019) (lf 1157540562351046668) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003676356811) (lf 7453223274187839537166) (lf 138003676356811) (lf 138003676356811)) (lf 3244315)) (node (node (lf 120407194837147) (lf 7379535384781250838556) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548449) (lf 909815645750247450) (lf 1548449) (lf 1548449)) (node (lf 1810641) (lf 115455969345556) (lf 1810641) (lf 1810641)) (lf 3391829)) (node (node (lf 3557138469) (lf 8043744273325080887326) (lf 3557138469) (lf 3557138469)) (node (lf 14832738507) (lf 141303619682414) (lf 14832738507) (lf 14832738507)) (node (lf 139104933028021) (lf 7748524308352129875994) (lf 139104933028021) (lf 139104933028021)) (lf 5829873768000938803216))) (node (node (node (lf 40133315338245) (lf 6641584554839210524696) (lf 40133315338245) (lf 40133315338245)) (node (lf 1482805) (lf 9372081009808703979598) (lf 1482805) (lf 1482805)) (node (lf 135804250415315) (lf 9224065668171392303116) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056893) (lf 9224281872839343685702) (lf 1056893) (lf 1056893))) (node (node (lf 82209907429036952849072136) (lf 7600977376260437671960) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094074925) (lf 1157536164438687758) (lf 4094074925) (lf 4094074925)) (node (lf 6241869853) (lf 909805197302775822) (lf 6241869853) (lf 6241869853)) (lf 3457321)) (node (node (lf 33537051025429) (lf 9150566931048665137180) (lf 33537051025429) (lf 33537051025429)) (node (lf 1468220762757857351) (lf 141298250907684) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16174882985) (lf 1107970178647539734) (lf 16174882985) (lf 16174882985)) (lf 3244397)) (node (node (lf 12215189638) (lf 9372026945722454507560) (lf 12215189638) (lf 12215189638)) (node (lf 122609439695047) (lf 7748272096877392019464) (lf 122609439695047) (lf 122609439695047)) (node (lf 140204444672183) (lf 1098962979259269146) (lf 140204444672183) (lf 140204444672183)) (lf 7600770206279531741200))) (node (node (node (lf 10403029131) (lf 7600833261072361553944) (lf 10403029131) (lf 10403029131)) (node (lf 31339772796951) (lf 88521021857818) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901717) (lf 1125976880844259340) (lf 8120901717) (lf 8120901717)) (node (lf 3326211) (lf 1126010965705195594) (lf 3326211) (lf 3326211))) (node (node (lf 47830836387863) (lf 6420178592157042720796) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564735) (lf 141298250317844) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 84669777526804) (lf 16980353181) (lf 16980353181)) (lf 3391797)) (node (node (lf 1302559) (lf 8855211861385427648542) (lf 1302559) (lf 1302559)) (node (lf 14564270279) (lf 134151224066098) (lf 14564270279) (lf 14564270279)) (node (lf 8389500973) (lf 134148203626518) (lf 8389500973) (lf 8389500973)) (lf 3309943)) (node (node (lf 19998818348) (lf 9372026947921477763116) (lf 19998818348) (lf 19998818348)) (node (lf 14027448521) (lf 9002704737087451774984) (lf 14027448521) (lf 14027448521)) (node (lf 136905775554777) (lf 9224263839749136498724) (lf 136905775554777) (lf 136905775554777)) (lf 7527055287578597376016))) (node (node (node (lf 112711552835723) (lf 6715425574329711493144) (lf 112711552835723) (lf 112711552835723)) (node (lf 8120639513) (lf 141296371859464) (lf 8120639513) (lf 8120639513)) (node (lf 51133398278219) (lf 78068681179150) (lf 51133398278219) (lf 51133398278219)) (lf 3457297)) (node (node (lf 118757994471560) (lf 8043537106642709839900) (lf 118757994471560) (lf 118757994471560)) (node (lf 17114325175) (lf 137449758998548) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 7248166932) (lf 14967038111) (lf 14967038111)) (lf 3342663)) (node (node (lf 855771900802187406) (lf 7527109338470707314718) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 129206509478091) (lf 1107996569813041226) (lf 129206509478091) (lf 129206509478091)) (node (lf 140753663295664) (lf 7453223280784909303834) (lf 140753663295664) (lf 140753663295664)) (lf 3441021)) (node (node (lf 103365704188044) (lf 9372080995515052818484) (lf 103365704188044) (lf 103365704188044)) (node (lf 118211795902611) (lf 74774173073416) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204578791643) (lf 1098968476817408036) (lf 140204578791643) (lf 140204578791643)) (lf 5829873772398985314328)))) (node (node (node (node (lf 2483134469) (lf 7379409281792660979736) (lf 2483134469) (lf 2483134469)) (node (lf 16174686383) (lf 9371927876426256826426) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269854716114) (lf 891789696731086860) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69826975227999) (lf 1126015363751493682) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 7600842263877932630150) (lf 8043618169236979400728) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138001528610971) (lf 1098966829160628236) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003407855771) (lf 9002749776382260445198) (lf 138003407855771) (lf 138003407855771)) (lf 3391773)) (node (node (lf 120407060603019) (lf 8043618171436002656284) (lf 120407060603019) (lf 120407060603019)) (node (lf 2105529) (lf 141297579819034) (lf 2105529) (lf 2105529)) (node (lf 2105561) (lf 134148204101652) (lf 2105561) (lf 2105561)) (lf 3359067)) (node (node (lf 99517413531813) (lf 9371927861033094037534) (lf 99517413531813) (lf 99517413531813)) (node (lf 14832738445) (lf 1157560360539963508) (lf 14832738445) (lf 14832738445)) (node (lf 1135043461982863540) (lf 9224263834251578359834) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 6862891436130552741904))) (node (node (node (lf 9740061028098951421956) (lf 7527028270378879615000) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 64324987412517) (lf 9371927891819419615318) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 7748371178268217606156) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105597) (lf 108859034009670) (lf 2105597) (lf 2105597))) (node (node (lf 7674638256168252850316) (lf 9150512885654113337368) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107757) (lf 141296774529038) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 1098956382189486094) (lf 8389369933) (lf 8389369933)) (lf 3244331)) (node (node (lf 33537050976269) (lf 9372080982320913285148) (lf 33537050976269) (lf 33537050976269)) (node (lf 179226167328839) (lf 1107975679092113444) (lf 179226167328839) (lf 179226167328839)) (node (lf 16107765928) (lf 909817289648668694) (lf 16107765928) (lf 16107765928)) (lf 3285391)) (node (node (lf 10920724719606218129416) (lf 7527109346167288709164) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8191291231262545068174) (lf 74774038609928) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140204310192311) (lf 909817289648783396) (lf 140204310192311) (lf 140204310192311)) (lf 9371657637358869921808))) (node (node (node (lf 13624369291) (lf 6641611576436974796824) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407855638) (lf 725157614459142152) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901657) (lf 891789699415851020) (lf 8120901657) (lf 8120901657)) (node (lf 3457285) (lf 1126015363751706706) (lf 3457285) (lf 3457285))) (node (node (lf 1252047977422454807) (lf 7379409283991684235292) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8523341883) (lf 108860308766740) (lf 8523341883) (lf 8523341883)) (node (lf 8523604059) (lf 90163309215764) (lf 8523604059) (lf 8523604059)) (lf 3350935)) (node (node (lf 34636696870927) (lf 7379481342685233922078) (lf 34636696870927) (lf 34636696870927)) (node (lf 14564270279) (lf 945864784204152902) (lf 14564270279) (lf 14564270279)) (node (lf 69826572574799) (lf 111057922768918) (lf 69826572574799) (lf 69826572574799)) (lf 3449251)) (node (node (lf 3020201997) (lf 8855274920576303972398) (lf 3020201997) (lf 3020201997)) (node (lf 16174948557) (lf 7305649318299359805448) (lf 16174948557) (lf 16174948557)) (node (lf 9445854497302812229816) (lf 9002920925262728740900) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 8043618164838932889616))) (node (node (node (lf 918820095555379338) (lf 7896017195049270280216) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16711622839) (lf 725157614727577612) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694859) (lf 78068681195534) (lf 67626072694859) (lf 67626072694859)) (lf 3277077)) (node (node (lf 1269787) (lf 7895981168451274506268) (lf 1269787) (lf 1269787)) (node (lf 516157) (lf 10804936726) (lf 516157) (lf 516157)) (node (lf 778329) (lf 909835981346619412) (lf 778329) (lf 778329)) (lf 3244363)) (node (node (lf 999903581619609742) (lf 8043618172535514284062) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 129206509461643) (lf 1157559258746617938) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846348531) (lf 9002749782979330211866) (lf 16846348531) (lf 16846348531)) (lf 3359103)) (node (node (lf 4228243471) (lf 9371909859828724056118) (lf 4228243471) (lf 4228243471)) (node (lf 1089990970954121427) (lf 891787500258377736) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9372081034555501002938) (lf 9224480012531250675748) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 6641530511643681980440)))) (node (node (node (node (lf 1122439) (lf 7895918115857467949080) (lf 1122439) (lf 1122439)) (node (lf 11879653521) (lf 9298276008120105762874) (lf 11879653521) (lf 11879653521)) (node (lf 52232641470487) (lf 1098955282677137420) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204578889951) (lf 137447141638194) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1187857) (lf 7600959361861928157208) (lf 1187857) (lf 1187857)) (node (lf 1126004373065261210) (lf 88520215674894) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224371956933029675162) (lf 945833992576712718) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522845)) (node (node (lf 6862900449933387776138) (lf 9371783744745506291740) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9445588753034933305504) (lf 1125988427864424474) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9445732885817342951584) (lf 738675003700232214) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3375457)) (node (node (lf 12080971941) (lf 7379508369780556333096) (lf 12080971941) (lf 12080971941)) (node (lf 44535523139599) (lf 6051162634893771505672) (lf 44535523139599) (lf 44535523139599)) (node (lf 2023543) (lf 9076707896060143026202) (lf 2023543) (lf 2023543)) (lf 7895909104260166680592))) (node (node (node (lf 110510650499207) (lf 8043537104443686584344) (lf 110510650499207) (lf 110510650499207)) (node (lf 93091568025198314593222676) (lf 9372026973210245202010) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108007568621101266) (lf 9076536751577721241612) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3195139) (lf 1098987168515080262) (lf 3195139) (lf 3195139))) (node (node (lf 14094123155) (lf 8043744270026546003992) (lf 14094123155) (lf 14094123155)) (node (lf 12685107357) (lf 10804707348) (lf 12685107357) (lf 12685107357)) (node (lf 14832853197) (lf 3355623444) (lf 14832853197) (lf 14832853197)) (lf 3391789)) (node (node (lf 85837127663781805736280076) (lf 7379454321087469649950) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393151111) (lf 1125990075454144548) (lf 118211393151111) (lf 118211393151111)) (node (lf 16779141322) (lf 1098968476816801814) (lf 16779141322) (lf 16779141322)) (lf 3408241)) (node (node (lf 1384613) (lf 9371783753541599313964) (lf 1384613) (lf 1384613)) (node (lf 5436465169) (lf 909801896485765128) (lf 5436465169) (lf 5436465169)) (node (lf 1144050661371592886) (lf 1098968476816916516) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 6862963493724590800912))) (node (node (node (lf 42333143965709) (lf 7527055291976643887128) (lf 42333143965709) (lf 42333143965709)) (node (lf 1515577) (lf 725164211529007112) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 945832894810177548) (lf 14564384921) (lf 14564384921)) (node (lf 3383707) (lf 134148204118124) (lf 3383707) (lf 3383707))) (node (node (lf 31337759301653) (lf 7895918118056491204636) (lf 31337759301653) (lf 31337759301653)) (node (lf 8523341871) (lf 115459526115348) (lf 8523341871) (lf 8523341871)) (node (lf 6375989279) (lf 90167201529876) (lf 6375989279) (lf 6375989279)) (lf 3473729)) (node (node (lf 52228882882575) (lf 9297942726354516951070) (lf 52228882882575) (lf 52228882882575)) (node (lf 1646729) (lf 141300532625478) (lf 1646729) (lf 1646729)) (node (lf 1648379043718479918) (lf 134148204101654) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3187075)) (node (node (lf 59926403915789) (lf 9372080992216517935150) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948497) (lf 738665113061720072) (lf 16174948497) (lf 16174948497)) (node (lf 68727731871803) (lf 945846089083928612) (lf 68727731871803) (lf 68727731871803)) (lf 7896125277042280857616))) (node (node (node (lf 1171471) (lf 7379517368183718068248) (lf 1171471) (lf 1171471)) (node (lf 12416524441) (lf 88520081457164) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608357357961242) (lf 78072573509646) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293463)) (node (node (lf 50031738740763) (lf 6862972507520915324956) (lf 50031738740763) (lf 50031738740763)) (node (lf 96718788214909369626001440) (lf 17247862806) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 729121) (lf 1098987168514752532) (lf 729121) (lf 729121)) (lf 3391821)) (node (node (lf 270361) (lf 9371783745845017919518) (lf 270361) (lf 270361)) (node (lf 1053962173398212746) (lf 1157562557281550418) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8389599349) (lf 909811792090644506) (lf 8389599349) (lf 8389599349)) (lf 3539327)) (node (node (lf 12819226767) (lf 8043681238323460374586) (lf 12819226767) (lf 12819226767)) (node (lf 1089990970954113170) (lf 7748542312855034740744) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2072701) (lf 108859033698354) (lf 2072701) (lf 2072701)) (lf 7526974227183351070744))))) (node (node (node (node (node (lf 1204359) (lf 9371648634557661675544) (lf 1204359) (lf 1204359)) (node (lf 7583703085) (lf 8043735281518988918842) (lf 7583703085) (lf 7583703085)) (node (lf 12544308438262711230484) (lf 1125974681821495304) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 114852675792886373586534460) (lf 111057922768946) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1216014783430656015) (lf 8043600154838469885976) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 4228341811) (lf 891801246301208588) (lf 4228341811) (lf 4228341811)) (node (lf 121510733373595) (lf 693632415188598798) (lf 121510733373595) (lf 121510733373595)) (lf 3490073)) (node (node (lf 87421711769747) (lf 6863008536317934354460) (lf 87421711769747) (lf 87421711769747)) (node (lf 2105535) (lf 738678859909857306) (lf 2105535) (lf 2105535)) (node (lf 2105567) (lf 1098989367538040852) (lf 2105567) (lf 2105567)) (lf 3277139)) (node (node (lf 1319057) (lf 8855364983772758523934) (lf 1319057) (lf 1319057)) (node (lf 12249124504285802504204) (lf 141303753916524) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104664576213) (lf 1107970178647736346) (lf 139104664576213) (lf 139104664576213)) (lf 7600743184681767469072))) (node (node (node (lf 1122313) (lf 9371657641756916432920) (lf 1122313) (lf 1122313)) (node (lf 168228903354419) (lf 9372081008709192351820) (lf 168228903354419) (lf 168228903354419)) (node (lf 65426780905495) (lf 693631311784656908) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153061708849987774) (lf 7748542346939895201862) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 44531361882121) (lf 9150485864056349065240) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094124077) (lf 891801246435426318) (lf 4094124077) (lf 4094124077)) (node (lf 6241869909) (lf 7748524301755060109326) (lf 6241869909) (lf 6241869909)) (lf 3522847)) (node (node (lf 8043618172539877081226) (lf 9298122869240100470812) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1736904) (lf 1157536165915082788) (lf 1736904) (lf 1736904)) (node (lf 958501) (lf 84669643309078) (lf 958501) (lf 958501)) (lf 3514795)) (node (node (lf 12282355847) (lf 7896107275837910876200) (lf 12282355847) (lf 12282355847)) (node (lf 61028197523471) (lf 6051171642093026263048) (lf 61028197523471) (lf 61028197523471)) (node (lf 1684412239320891446) (lf 1098962979259252762) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 6346391609265000529936))) (node (node (node (lf 900812294652502150) (lf 6420241640352802766872) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 134153036562613) (lf 88520082333708) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973401685) (lf 76973062111244) (lf 5973401685) (lf 5973401685)) (node (lf 3285391) (lf 111058057265226) (lf 3285391) (lf 3285391))) (node (node (lf 10182981059645284720644) (lf 9372080980121890029592) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12684992669) (lf 90162369667092) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 909811792090447892) (lf 14832803997) (lf 14832803997)) (lf 3277107)) (node (node (lf 990895282853224602) (lf 7600833264370896437278) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1646665) (lf 17247862834) (lf 1646665) (lf 1646665)) (node (lf 68727060930605) (lf 115454224252950) (lf 68727060930605) (lf 68727060930605)) (lf 3211639)) (node (node (lf 11342749833) (lf 9371873825534146887724) (lf 11342749833) (lf 11342749833)) (node (lf 5436416017) (lf 7748326140072920563720) (lf 5436416017) (lf 5436416017)) (node (lf 13872528070710259286072) (lf 891802893555384356) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 8043555114444149587984))) (node (node (node (lf 95117487743115) (lf 9150368770466037219352) (lf 95117487743115) (lf 95117487743115)) (node (lf 8120639541) (lf 945844441561317384) (lf 8120639541) (lf 8120639541)) (node (lf 14564270233) (lf 1125976880844734476) (lf 14564270233) (lf 14564270233)) (lf 3293455)) (node (node (lf 84628054252200188107210760) (lf 9371657643955939688476) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325179) (lf 141303619682324) (lf 17114325179) (lf 17114325179)) (node (lf 14967070879) (lf 108856349179924) (lf 14967070879) (lf 14967070879)) (lf 3227975)) (node (node (lf 105014032031887) (lf 8043591150937750011934) (lf 105014032031887) (lf 105014032031887)) (node (lf 181425459003467) (lf 141300801044554) (lf 181425459003467) (lf 181425459003467)) (node (lf 62129856946225) (lf 137447141654550) (lf 62129856946225) (lf 62129856946225)) (lf 3375485)) (node (node (lf 103365905588388) (lf 9371783757939645825076) (lf 103365905588388) (lf 103365905588388)) (node (lf 185823505580115) (lf 909801896485994504) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204713140459) (lf 1098968476817391652) (lf 140204713140459) (lf 140204713140459)) (lf 9371927853336512643088)))) (node (node (node (node (lf 1409359877) (lf 6641539518842936737816) (lf 1409359877) (lf 1409359877)) (node (lf 11879702701) (lf 8855419042361449857082) (lf 11879702701) (lf 11879702701)) (node (lf 16443416787) (lf 639588120148426764) (lf 16443416787) (lf 16443416787)) (node (lf 1153060609204125884) (lf 115455969345586) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 113810124955783) (lf 7379535382582227583000) (lf 113810124955783) (lf 113810124955783)) (node (lf 8254873627) (lf 88520082161676) (lf 8254873627) (lf 8254873627)) (node (lf 122610245001371) (lf 7748371179367729233934) (lf 122610245001371) (lf 122610245001371)) (lf 3277083)) (node (node (lf 102814874558611) (lf 7527109337371195686940) (lf 102814874558611) (lf 102814874558611)) (node (lf 2105533) (lf 945844442769276954) (lf 2105533) (lf 2105533)) (node (lf 2105565) (lf 115456103563284) (lf 2105565) (lf 2105565)) (lf 3424597)) (node (node (lf 3020201989) (lf 8855419026968287068190) (lf 3020201989) (lf 3020201989)) (node (lf 13758980237) (lf 141303753916526) (lf 13758980237) (lf 13758980237)) (node (lf 136905641074869) (lf 891797395863027738) (lf 136905641074869) (lf 136905641074869)) (lf 6346382602065745772560))) (node (node (node (lf 22541666164741) (lf 6715371531134182948888) (lf 22541666164741) (lf 22541666164741)) (node (lf 31339638579221) (lf 9372026969911710318676) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415303) (lf 738667308058443788) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056889) (lf 945864780647383110) (lf 1056889) (lf 1056889))) (node (node (lf 82209907429036952849055752) (lf 7822347312344609701912) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094074909) (lf 945844441963970574) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 945833994321805326) (lf 6241820749) (lf 6241820749)) (lf 3506473)) (node (node (lf 51129237069845) (lf 9298140883638609985564) (lf 51129237069845) (lf 51129237069845)) (node (lf 1468220762757857351) (lf 90167335747617) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16711753897) (lf 1125984577425457174) (lf 16711753897) (lf 16711753897)) (lf 3309933)) (node (node (lf 12215238790) (lf 9372080988917983051816) (lf 12215238790) (lf 12215238790)) (node (lf 113813078204559) (lf 738665108095533064) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905775308983) (lf 9076897047244492931098) (lf 136905775308983) (lf 136905775308983)) (lf 7895918111459421437968))) (node (node (node (lf 13624254603) (lf 7895981166252251250712) (lf 13624254603) (lf 13624254603)) (node (lf 65424767508503) (lf 137449759055994) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973385241) (lf 7453376395475658784780) (lf 5973385241) (lf 5973385241)) (node (lf 3350935) (lf 115456103776338) (lf 3350935) (lf 3350935))) (node (node (lf 47832447000599) (lf 6641539521041959993372) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341815) (lf 10804936724) (lf 4228341815) (lf 4228341815)) (node (lf 1826911) (lf 1098962979258581012) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 17044242358287) (lf 9297933719155262193694) (lf 17044242358287) (lf 17044242358287)) (node (lf 1646791) (lf 141303619682354) (lf 1646791) (lf 1646791)) (node (lf 7315497005) (lf 135247849472022) (lf 7315497005) (lf 7315497005)) (lf 3375481)) (node (node (lf 19998916652) (lf 9372080991117006307372) (lf 19998916652) (lf 19998916652)) (node (lf 16174948559) (lf 9076491713382424199176) (lf 16174948559) (lf 16174948559)) (node (lf 16712130745) (lf 7748542328248197529636) (lf 16712130745) (lf 16712130745)) (lf 9371765723749927010320))) (node (node (node (lf 112711552868493) (lf 6862999526919656341528) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639157) (lf 141296371875848) (lf 12416639157) (lf 12416639157)) (node (lf 52232909905995) (lf 891790796242714638) (lf 52232909905995) (lf 52232909905995)) (lf 3490065)) (node (node (lf 118759605141657) (lf 6862963500321660567580) (lf 118759605141657) (lf 118759605141657)) (node (lf 12819226783) (lf 88521021014038) (lf 12819226783) (lf 12819226783)) (node (lf 17114587343) (lf 7382384660) (lf 17114587343) (lf 17114587343)) (lf 3457353)) (node (node (lf 999887088878043278) (lf 7600896314765679738910) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 129207314784459) (lf 141301337915474) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577896691) (lf 7748371185964799000602) (lf 16577896691) (lf 16577896691)) (lf 3473789)) (node (node (lf 846773498580074636) (lf 8043618185729653817398) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120410819158163) (lf 1107960283043086344) (lf 120410819158163) (lf 120410819158163)) (node (lf 138004481663163) (lf 1125990074984284196) (lf 138004481663163) (lf 138004481663163)) (lf 6198808653873847435288)))) (node (node (node (node (lf 2483200005) (lf 7526983234382605828120) (lf 2483200005) (lf 2483200005)) (node (lf 11879686313) (lf 9150666026733141884986) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 909804095509004300) (lf 1761367) (lf 1761367)) (node (lf 115457138711704186634616894) (lf 7382859826) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7600842271574581174410) (lf 9150422813661565763608) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 104466222637210) (lf 1107974028415385612) (lf 104466222637210) (lf 104466222637210)) (node (lf 138003407790235) (lf 9224110705267177717774) (lf 138003407790235) (lf 138003407790235)) (lf 3440925)) (node (node (lf 120409073885339) (lf 8855274910680699322396) (lf 120409073885339) (lf 120409073885339)) (node (lf 1450145) (lf 88521021702170) (lf 1450145) (lf 1450145)) (node (lf 1777825) (lf 135247849947156) (lf 1777825) (lf 1777825)) (lf 3391835)) (node (node (lf 98967590600869) (lf 9298239963929923944478) (lf 98967590600869) (lf 98967590600869)) (node (lf 990906280989769868) (lf 1126034058066739316) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1117027414004367540) (lf 7748542322750639390746) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 7526974222785304559632))) (node (node (node (lf 9740205143287027277828) (lf 7600815246673852039192) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 64324987412501) (lf 9372026971011221946454) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804653068487) (lf 738667311950757900) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105593) (lf 1098987168515063878) (lf 2105593) (lf 2105593))) (node (node (lf 7674638256168252850312) (lf 9298086838244058185752) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107741) (lf 1098966829294845966) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 1125977980356362254) (lf 6241755165) (lf 6241755165)) (lf 3260715)) (node (node (lf 85835946946058649289785356) (lf 6641584558137745408030) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118211393167559) (lf 1157560355171254308) (lf 118211393167559) (lf 118211393167559)) (node (lf 16644636840) (lf 945846087204503574) (lf 16644636840) (lf 16644636840)) (lf 3309935)) (node (node (lf 11879653541) (lf 8043618180232095678508) (lf 11879653541) (lf 11879653541)) (node (lf 999913480378728590) (lf 74774172827656) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1144050661371822294) (lf 945846087204618276) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 7895963147455695224848))) (node (node (node (lf 1155085) (lf 6715398552731947221016) (lf 1155085) (lf 1155085)) (node (lf 16577405111) (lf 1157503178686709768) (lf 16577405111) (lf 16577405111)) (node (lf 14564384981) (lf 9076689873965052117004) (lf 14564384981) (lf 14564384981)) (node (lf 3482023) (lf 1098993765584846930) (lf 3482023) (lf 3482023))) (node (node (lf 1252047979033067543) (lf 7526983236581629083676) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228309023) (lf 141300532297748) (lf 4228309023) (lf 4228309023)) (node (lf 6376087583) (lf 891802890870751252) (lf 6376087583) (lf 6376087583)) (lf 3375425)) (node (node (lf 52228882915343) (lf 7600842271570151194654) (lf 52228882915343) (lf 52228882915343)) (node (lf 13490512009) (lf 108862456561734) (lf 13490512009) (lf 13490512009)) (node (lf 69826572574767) (lf 1126010965704917014) (lf 69826572574767) (lf 69826572574767)) (lf 3473785)) (node (node (lf 7315234853) (lf 9297996778346138517550) (lf 7315234853) (lf 7315234853)) (node (lf 14027432081) (lf 7453223270889304653832) (lf 14027432081) (lf 14027432081)) (node (lf 2056315) (lf 9076707901557701165092) (lf 2056315) (lf 2056315)) (lf 9297996761853464100880))) (node (node (node (lf 918828891648401546) (lf 8043591147639215128600) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416622761) (lf 88520081440780) (lf 12416622761) (lf 12416622761)) (node (lf 50033349713947) (lf 891790796242731022) (lf 50033349713947) (lf 50033349713947)) (lf 3211543)) (node (node (lf 32437673631771) (lf 8043555121041219354652) (lf 32437673631771) (lf 32437673631771)) (node (lf 516153) (lf 111061479538710) (lf 516153) (lf 516153)) (node (lf 761945) (lf 945864778902454292) (lf 761945) (lf 761945)) (lf 3260747)) (node (node (lf 1318945) (lf 8855274911780210950174) (lf 1318945) (lf 1318945)) (node (lf 981897982156300426) (lf 1108000967859552338) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16577880275) (lf 9076536759274302636058) (lf 16577880275) (lf 16577880275)) (lf 3383707)) (node (node (lf 7449600047) (lf 9372026953419035902006) (lf 7449600047) (lf 7449600047)) (node (lf 981902380739747986) (lf 891787500392595464) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9372081034554964132026) (lf 909835981346619442) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 6715317487938654404632)))) (node (node (node (node (lf 13355786375) (lf 8043492068447412797464) (lf 13355786375) (lf 13355786375)) (node (lf 16174686377) (lf 9372062984415078187066) (lf 16174686377) (lf 16174686377)) (node (lf 65426781003847) (lf 1107962482066096140) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153061709118619870) (lf 134148204118066) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 9346855575561) (lf 7822320290746845429784) (lf 9346855575561) (lf 9346855575561)) (node (lf 137451571470490) (lf 141296773808142) (lf 137451571470490) (lf 137451571470490)) (node (lf 9224371956933029609626) (lf 78072573739022) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359007)) (node (node (lf 8043492070650799079562) (lf 8043681221830785957916) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14295867593) (lf 1157562553523453978) (lf 14295867593) (lf 14295867593)) (node (lf 1990891) (lf 84665750994966) (lf 1990891) (lf 1990891)) (lf 3408225)) (node (node (lf 12081004709) (lf 7379517376979811090472) (lf 12081004709) (lf 12081004709)) (node (lf 61028197556295) (lf 630578717978099720) (lf 61028197556295) (lf 61028197556295)) (node (lf 69827109511255) (lf 945840591391571994) (lf 69827109511255) (lf 69827109511255)) (lf 8043483056850111528976))) (node (node (node (lf 110512261243017) (lf 8855193843688383250456) (lf 110512261243017) (lf 110512261243017)) (node (lf 134702591025317) (lf 9372081016405773746266) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108004270019068102) (lf 9224110704167666089996) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3219847) (lf 9224471024023693590598) (lf 3219847) (lf 3219847))) (node (node (lf 29139004497941) (lf 9150548914451132366872) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091067) (lf 17247158292) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 108856348950548) (lf 16980353243) (lf 16980353243)) (lf 3440941)) (node (node (lf 85837127663781805736230924) (lf 8043537107742221467678) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117661570236615) (lf 1157562554194542628) (lf 117661570236615) (lf 117661570236615)) (node (lf 8389533805) (lf 1107975676205760534) (lf 8389533805) (lf 8389533805)) (lf 3457393)) (node (node (lf 1450153) (lf 7600977387255553949740) (lf 1450153) (lf 1450153)) (node (lf 5436448841) (lf 6051225685288554807304) (lf 5436448841) (lf 5436448841)) (node (lf 1144050111280234678) (lf 1125990074983792676) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 7527046280379342618640))) (node (node (node (lf 42334217707533) (lf 7600842268271616311320) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825655861) (lf 738678858701897736) (lf 3825655861) (lf 3825655861)) (node (lf 14564368585) (lf 9076743917160580661260) (lf 14564368585) (lf 14564368585)) (node (lf 3211529) (lf 137447141654636) (lf 3211529) (lf 3211529))) (node (node (lf 48929945346069) (lf 8043492070646436053020) (lf 48929945346069) (lf 48929945346069)) (node (lf 8523341855) (lf 10805411860) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 90167335747604) (lf 8523603999) (lf 8523603999)) (lf 3506497)) (node (node (lf 86441664234464075638292494) (lf 9371729702649489375262) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 14027399305) (lf 1098987171535028294) (lf 14027399305) (lf 14027399305)) (node (lf 13503584177088541343790) (lf 135247849947158) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3219847)) (node (node (lf 90673421238059478307602444) (lf 7896026217641687826484) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1728595) (lf 9002749773083725561864) (lf 1728595) (lf 1728595)) (node (lf 69827243499579) (lf 9002956954059747770404) (lf 69827243499579) (lf 69827243499579)) (lf 8043699229632225706000))) (node (node (node (lf 25840603766799) (lf 7527091320773662916632) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622825) (lf 725164211797442572) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357895706) (lf 78072707727374) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326231)) (node (node (lf 1270046982769180699) (lf 7527055294175667142684) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1564861) (lf 10805428246) (lf 1564861) (lf 1564861)) (node (lf 106390194915959185433296928) (lf 1107994367903711252) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457357)) (node (node (lf 270353) (lf 8043681222930297585694) (lf 270353) (lf 270353)) (node (lf 1679437) (lf 10805428332) (lf 1679437) (lf 1679437)) (node (lf 68727597867093) (lf 945840589646479386) (lf 68727597867093) (lf 68727597867093)) (lf 5756068777307456864272)) (node (node (lf 104465417232526) (lf 8855355991966666555450) (lf 104465417232526) (lf 104465417232526)) (node (lf 1744981) (lf 909801898767892488) (lf 1744981) (lf 1744981)) (node (lf 68727732084845) (lf 1098987168514752562) (lf 68727732084845) (lf 68727732084845)) (lf 7600761203478323494936))))) (node (node (node (node (node (lf 1204363) (lf 6198817661073102192664) (lf 1204363) (lf 1204363)) (node (lf 3288670225) (lf 8043744288718243676218) (lf 3288670225) (lf 3288670225)) (node (lf 14564368595) (lf 6051171644292049518604) (lf 14564368595) (lf 14564368595)) (node (lf 139105067245757) (lf 111058056986674) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1216014783430770703) (lf 9150404799263056248856) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3959840795) (lf 909815644810723340) (lf 3959840795) (lf 3959840795)) (node (lf 122610245066955) (lf 738668407570071566) (lf 122610245066955) (lf 122610245066955)) (lf 3522841)) (node (node (lf 87421711769739) (lf 8043600157037493141532) (lf 87421711769739) (lf 87421711769739)) (node (lf 1548473) (lf 88521021210650) (lf 1548473) (lf 1548473)) (node (lf 1826977) (lf 1107996566926999572) (lf 1826977) (lf 1826977)) (lf 3293523)) (node (node (lf 1351717) (lf 9298086841542593069086) (lf 1351717) (lf 1351717)) (node (lf 14027432139) (lf 137449758998636) (lf 14027432139) (lf 14027432139)) (node (lf 134706483601589) (lf 1125984577425653786) (lf 134706483601589) (lf 134706483601589)) (lf 7895891089861657165840))) (node (node (node (lf 13745036271621) (lf 6346436649659320827928) (lf 13745036271621) (lf 13745036271621)) (node (lf 168229171789875) (lf 9298239990318203011150) (lf 168229171789875) (lf 168229171789875)) (node (lf 103367511432038939215052822) (lf 7305604284502109274124) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105473) (lf 909835983628353606) (lf 2105473) (lf 2105473))) (node (node (lf 82208726765350394861289480) (lf 9298059816646293913624) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094124061) (lf 1157533965415399438) (lf 4094124061) (lf 4094124061)) (node (lf 6241869901) (lf 891790798793261070) (lf 6241869901) (lf 6241869901)) (lf 3178789)) (node (node (lf 1286173) (lf 9371909845535072895004) (lf 1286173) (lf 1286173)) (node (lf 1736908) (lf 945846092506480676) (lf 1736908) (lf 1736908)) (node (lf 16712081609) (lf 84669777526806) (lf 16712081609) (lf 16712081609)) (lf 3539297)) (node (node (lf 12215238824) (lf 9150485872852442087464) (lf 12215238824) (lf 12215238824)) (node (lf 114912858300559) (lf 639585917232857096) (lf 114912858300559) (lf 114912858300559)) (node (lf 1684415537855774774) (lf 1107970178648211482) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 6862900443329807499280))) (node (node (node (lf 900812294652559497) (lf 7379472332187444281368) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1098981675520925860) (lf 88520216551438) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901719) (lf 76973196328972) (lf 8120901719) (lf 8120901719)) (node (lf 3293443) (lf 1098989367538319434) (lf 3293443) (lf 3293443))) (node (node (lf 10182981059645553156100) (lf 6198817663272125448220) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16980091053) (lf 90170758299668) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 945840589646282772) (lf 16980353229) (lf 16980353229)) (lf 3309875)) (node (node (lf 8117414157133615939724) (lf 7895981169550786134046) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1477229061658451976) (lf 10805428274) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 62129722466349) (lf 7248166934) (lf 62129722466349) (lf 62129722466349)) (lf 3252619)) (node (node (lf 12416524425) (lf 9371909854331165917228) (lf 12416524425) (lf 12416524425)) (node (lf 7583965201) (lf 693629116653715464) (lf 7583965201) (lf 7583965201)) (node (lf 13872528070710125068344) (lf 9002902910864219226148) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 9297933711458680799248))) (node (node (node (lf 95118293049483) (lf 9297942723055982067736) (lf 95118293049483) (lf 95118293049483)) (node (lf 3825541145) (lf 1157540562082611208) (lf 3825541145) (lf 3825541145)) (node (lf 16711884953) (lf 1098955282677874700) (lf 16711884953) (lf 16711884953)) (lf 3375377)) (node (node (lf 84628054252200188107194376) (lf 6862945485923151052828) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819292335) (lf 135250735710228) (lf 12819292335) (lf 12819292335)) (node (lf 14967038159) (lf 111055640870932) (lf 14967038159) (lf 14967038159)) (lf 3260743)) (node (node (lf 122606218076303) (lf 8043600158137004769310) (lf 122606218076303) (lf 122606218076303)) (node (lf 181425459019851) (lf 111061479833674) (lf 181425459019851) (lf 181425459019851)) (node (lf 13577380161132323012656) (lf 738675004639838234) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3391869)) (node (node (lf 96768634421388) (lf 9371864822732938641460) (lf 96768634421388) (lf 96768634421388)) (node (lf 185823505596499) (lf 945830694041829384) (lf 185823505596499) (lf 185823505596499)) (node (lf 139105067229371) (lf 1107975676206350372) (lf 139105067229371) (lf 139105067229371)) (lf 9372026932528314974224)))) (node (node (node (node (lf 2483101701) (lf 6715326495137909162008) (lf 2483101701) (lf 2483101701)) (node (lf 11879702697) (lf 9150566947541339553850) (lf 11879702697) (lf 11879702697)) (node (lf 16443449557) (lf 738667307118788620) (lf 16443449557) (lf 16443449557)) (node (lf 2089087) (lf 115456103563314) (lf 2089087) (lf 2089087))) (node (node (lf 6420178585566483398790) (lf 7600896311467144855576) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 94905178124558541550665754) (lf 141296640294924) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855819) (lf 738668411462385678) (lf 138003407855819) (lf 138003407855819)) (lf 3293467)) (node (node (lf 120407060603027) (lf 7822257242551085383708) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515697) (lf 1157540563290570778) (lf 1515697) (lf 1515697)) (node (lf 1810593) (lf 1126015363751493652) (lf 1810593) (lf 1810593)) (lf 3473749)) (node (node (lf 3557072901) (lf 9150566932148176764958) (lf 3557072901) (lf 3557072901)) (node (lf 121509793849485) (lf 141304022384750) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104664330421) (lf 9002902905366661087258) (lf 139104664330421) (lf 139104664330421)) (lf 6420169578360718196752))) (node (node (node (lf 22541666230281) (lf 6862945483724127797272) (lf 22541666230281) (lf 22541666230281)) (node (lf 64325255864371) (lf 9372081013107238862932) (lf 64325255864371) (lf 64325255864371)) (node (lf 122609976631495) (lf 7305649320498383061004) (lf 122609976631495) (lf 122609976631495)) (node (lf 1056881) (lf 945864780781600838) (lf 1056881) (lf 1056881))) (node (node (lf 79724190736521) (lf 7896134288639582126104) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107765) (lf 88520216379406) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 9076743918260092289038) (lf 8389369941) (lf 8389369941)) (lf 3162411)) (node (node (lf 33537051025421) (lf 9371927859933582409756) (lf 33537051025421) (lf 33537051025421)) (node (lf 179225630408775) (lf 141298250924068) (lf 179225630408775) (lf 179225630408775)) (node (lf 16644964552) (lf 90163309215766) (lf 16644964552) (lf 16644964552)) (lf 3342701)) (node (node (lf 1384489) (lf 7527055302971760164908) (lf 1384489) (lf 1384489)) (node (lf 122609439694991) (lf 74770146295816) (lf 122609439694991) (lf 122609439694991)) (node (lf 140204310421719) (lf 9224480007033692536858) (lf 140204310421719) (lf 140204310421719)) (lf 8043492064049366286352))) (node (node (node (lf 10403045515) (lf 8043555118842196099096) (lf 10403045515) (lf 10403045515)) (node (lf 65424633258007) (lf 725156514947497992) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901705) (lf 7748524300655548481548) (lf 8120901705) (lf 8120901705)) (node (lf 3416479) (lf 1098993765584830546) (lf 3416479) (lf 3416479))) (node (node (lf 47832447049751) (lf 6715326497336932417564) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341807) (lf 108856349040660) (lf 4228341807) (lf 4228341807)) (node (lf 6376087639) (lf 1107970178647539732) (lf 6376087639) (lf 6376087639)) (lf 3359031)) (node (node (lf 34636696870935) (lf 9371720695450234617886) (lf 34636696870935) (lf 34636696870935)) (node (lf 13490512009) (lf 141303753916466) (lf 13490512009) (lf 13490512009)) (node (lf 68726792233005) (lf 108858899480598) (lf 68726792233005) (lf 68726792233005)) (lf 3408249)) (node (node (lf 19998916654) (lf 7600896323561772761134) (lf 19998916654) (lf 19998916654)) (node (lf 14027448465) (lf 9224065665972369047560) (lf 14027448465) (lf 14027448465)) (node (lf 16712114393) (lf 909817291930681380) (lf 16712114393) (lf 16712114393)) (lf 7527109330774125920272))) (node (node (node (lf 112711552966797) (lf 7379508360984463310872) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639145) (lf 1157559253780561928) (lf 12416639145) (lf 12416639145)) (node (lf 52232909905947) (lf 945833992576466958) (lf 52232909905947) (lf 52232909905947)) (lf 3522833)) (node (node (lf 972878685320454280) (lf 7527046286976412385308) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325167) (lf 90170758299670) (lf 17114325167) (lf 17114325167)) (node (lf 14966972575) (lf 135247849472020) (lf 14966972575) (lf 14966972575)) (lf 3539273)) (node (node (lf 999903581619609754) (lf 7822257243650597011486) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 129207314800843) (lf 115459526344786) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846332147) (lf 738675008532152346) (lf 16846332147) (lf 16846332147)) (lf 3506557)) (node (node (lf 1433647) (lf 9371864823832450269238) (lf 1433647) (lf 1433647)) (node (lf 133604958691475) (lf 7453376393276635529224) (lf 133604958691475) (lf 133604958691475)) (node (lf 9372081034555501134042) (lf 9076897052742051069988) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 6346382606463792283672)))) (node (node (node (node (lf 9592469058911473827845) (lf 7600770210677578252312) (lf 9592469058911473827845) (lf 9592469058911473827845)) (node (lf 11879686289) (lf 9298239979323086733370) (lf 11879686289) (lf 11879686289)) (node (lf 48934106587207) (lf 76973061865484) (lf 48934106587207) (lf 48934106587207)) (node (lf 115457138711704186097745982) (lf 134148204101682) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 7600842271574581174406) (lf 9297996766251510611992) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 137451705696443) (lf 88520215658510) (lf 137451705696443) (lf 137451705696443)) (node (lf 9224371956933029675210) (lf 891790796242960398) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3473693)) (node (node (lf 120407194820755) (lf 9150422815860589019164) (lf 120407194820755) (lf 120407194820755)) (node (lf 2105521) (lf 1098966830100152346) (lf 2105521) (lf 2105521)) (node (lf 2105553) (lf 134148204118036) (lf 2105553) (lf 2105553)) (lf 3539291)) (node (node (lf 98967590600869) (lf 9372026940224896368670) (lf 98967590600869) (lf 98967590600869)) (node (lf 1695823) (lf 1157562559563251828) (lf 1695823) (lf 1695823)) (node (lf 1135041812513849524) (lf 909811794372542490) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 7600761199080276983824))) (node (node (node (lf 9740205152083657170948) (lf 7822176175558769311768) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 64324987297813) (lf 9372081014206750490710) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571270) (lf 738667312084975628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105585) (lf 1107994367904022598) (lf 2105585) (lf 2105585))) (node (node (lf 7674638256168252833928) (lf 9371873814539030609944) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107381) (lf 1107974028549603342) (lf 12685107381) (lf 12685107381)) (node (lf 8389369885) (lf 1098956382189502478) (lf 8389369885) (lf 8389369885)) (lf 3309867)) (node (node (lf 85837127537679366701088780) (lf 6715371534432717832222) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 113812943986823) (lf 1125990074983677985) (lf 113812943986823) (lf 113812943986823)) (node (lf 136355549610152) (lf 90167201529878) (lf 136355549610152) (lf 136355549610152)) (lf 3342703)) (node (node (lf 12416524453) (lf 8855274919476792344620) (lf 12416524453) (lf 12416524453)) (node (lf 999913480378695822) (lf 693629111150755848) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1144050661371822262) (lf 90167201644580) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 6420241635954756255760))) (node (node (node (lf 15944059559941) (lf 6862972505321892069400) (lf 15944059559941) (lf 15944059559941)) (node (lf 16577454263) (lf 88519813005320) (lf 16577454263) (lf 16577454263)) (node (lf 14564384969) (lf 9224263826554996965388) (lf 14564384969) (lf 14564384969)) (node (lf 3514795) (lf 1108000964973805650) (lf 3514795) (lf 3514795))) (node (node (lf 1252047979033116695) (lf 7600770212876601507868) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8523341879) (lf 111061479538708) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 909817289648668692) (lf 8523604055) (lf 8523604055)) (lf 3408193)) (node (node (lf 52231030431771) (lf 8043564129339985739806) (lf 52231030431771) (lf 52231030431771)) (node (lf 1712329) (lf 141300532609094) (lf 1712329) (lf 1712329)) (node (lf 62129856700463) (lf 115456103563286) (lf 62129856700463) (lf 62129856700463)) (lf 3506553)) (node (node (lf 4094009357) (lf 9371783754641110941742) (lf 4094009357) (lf 4094009357)) (node (lf 16174948553) (lf 7748371176069194350600) (lf 16174948553) (lf 16174948553)) (node (lf 69827377979483) (lf 9224281854147646013476) (lf 69827377979483) (lf 69827377979483)) (lf 9371783738148436525072))) (node (node (node (lf 918828892453707914) (lf 9150395792063801491480) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416622745) (lf 76974471151628) (lf 12416622745) (lf 12416622745)) (node (lf 67626072694811) (lf 909805195020648462) (lf 67626072694811) (lf 67626072694811)) (lf 3227927)) (node (node (lf 50029859676187) (lf 9297933718055750565916) (lf 50029859676187) (lf 50029859676187)) (node (lf 516145) (lf 115459526115350) (lf 516145) (lf 516145)) (node (lf 1056861) (lf 108858899480596) (lf 1056861) (lf 1056861)) (lf 3293515)) (node (node (lf 270367) (lf 9150422816960100646942) (lf 270367) (lf 270367)) (node (lf 1053955576194228362) (lf 1157560358258262098) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16846315731) (lf 9224110711864247484442) (lf 16846315731) (lf 16846315731)) (lf 3473791)) (node (node (lf 7449468943) (lf 9372062982216054931510) (lf 7449468943) (lf 7449468943)) (node (lf 1089988771796639890) (lf 9002902895471056437256) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9298289549712696230074) (lf 945864778902454322) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 6862891440528599253016)))) (node (node (node (node (lf 1171591) (lf 8855148807692109463576) (lf 1171591) (lf 1171591)) (node (lf 16174686353) (lf 9372026963314640552008) (lf 16174686353) (lf 16174686353)) (node (lf 47834326425623) (lf 738667307118805004) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153061709118619838) (lf 135247849963570) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 26939175854089) (lf 7896107267041817853976) (lf 26939175854089) (lf 26939175854089)) (node (lf 137451705688218) (lf 725164211931660302) (lf 137451705688218) (lf 137451705688218)) (node (lf 9224362949183415074970) (lf 78072707956750) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3408159)) (node (node (lf 8043618172539944263826) (lf 7600977378459460927516) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 14228750536) (lf 90170758414372) (lf 14228750536) (lf 14228750536)) (node (lf 1982698) (lf 891797393312530454) (lf 1982698) (lf 1982698)) (lf 3440993)) (node (node (lf 12282355881) (lf 9371765736944066543656) (lf 12282355881) (lf 12282355881)) (node (lf 43435743043599) (lf 7305541231908302716936) (lf 43435743043599) (lf 43435743043599)) (node (lf 69827109511223) (lf 9076743924857162055706) (lf 69827109511223) (lf 69827109511223)) (lf 8855139796094808195088))) (node (node (node (lf 756688309946753158) (lf 9150341748868272947224) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 134702859460773) (lf 9372063014101892137072) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568621101254) (lf 891789696731332620) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3227907) (lf 9224480031222948347974) (lf 3227907) (lf 3227907))) (node (node (lf 46731190542357) (lf 9371909843336049639448) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058221) (lf 88521021014036) (lf 12685058221) (lf 12685058221)) (node (lf 14832853149) (lf 7247937556) (lf 14832853149) (lf 14832853149)) (lf 3506477)) (node (node (lf 103914386186381) (lf 6641602572536254922782) (lf 103914386186381) (lf 103914386186381)) (node (lf 113263121064070) (lf 108862456250418) (lf 113263121064070) (lf 113263121064070)) (node (lf 7584194637) (lf 1125990074983677974) (lf 7584194637) (lf 7584194637)) (lf 3482023)) (node (node (lf 1515689) (lf 8043699245025388494892) (lf 1515689) (lf 1515689)) (node (lf 7583965261) (lf 693629112761401352) (lf 7583965261) (lf 7583965261)) (node (lf 2039929) (lf 7453376408669798318116) (lf 2039929) (lf 2039929)) (lf 7600833256674315042832))) (node (node (node (lf 42334217805837) (lf 7822203197156533583896) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825655833) (lf 891801246032773128) (lf 3825655833) (lf 3825655833)) (node (lf 16711885013) (lf 76973196804108) (lf 16711885013) (lf 16711885013)) (node (lf 3244301) (lf 1108019656671527020) (lf 3244301) (lf 3244301))) (node (node (lf 48929945346057) (lf 8855148809891132719132) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819325111) (lf 17247862804) (lf 12819325111) (lf 12819325111)) (node (lf 14967070935) (lf 1098968476816801812) (lf 14967070935) (lf 14967070935)) (lf 3522881)) (node (node (lf 86441664369572614550798358) (lf 6715425577628246376478) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1663051) (lf 1107994370789785670) (lf 1663051) (lf 1663051)) (node (lf 1648386740299874350) (lf 137447141638166) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3244411)) (node (node (lf 97318390243469) (lf 9371765743541136310324) (lf 97318390243469) (lf 97318390243469)) (node (lf 50033618231379) (lf 9076536749378697986056) (lf 50033618231379) (lf 50033618231379)) (node (lf 1702428837122097210) (lf 9076743930354720194596) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 8043708236831480463376))) (node (node (node (lf 43432789811215) (lf 7600878297068635340824) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622809) (lf 738678858970333196) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439179) (lf 1107963581577740302) (lf 121510733439179) (lf 121510733439179)) (lf 3408153)) (node (node (lf 1270064574955225115) (lf 7600842270470639566876) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1564857) (lf 134151224066070) (lf 1564857) (lf 1564857)) (node (lf 1827037) (lf 1126008766681628692) (lf 1827037) (lf 1827037)) (lf 3490125)) (node (node (lf 1319071) (lf 7600977379558972555294) (lf 1319071) (lf 1319071)) (node (lf 59928820162635) (lf 17247879276) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727597867061) (lf 84669643505690) (lf 68727597867061) (lf 68727597867061)) (lf 6346364587667236257808)) (node (node (lf 3288719405) (lf 8855364999165921312826) (lf 3288719405) (lf 3288719405)) (node (lf 64327135158293) (lf 945830695786921992) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329366077) (lf 1107994367903711282) (lf 68727329366077) (lf 68727329366077)) (lf 7895909108658213191704))))))
set_option maxRecDepth 524288 in
private def p25017 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b54788c7750ee53c3e006800f0c4e18c43198635104a208c41082af0afe099411d86cb0c9e1b5c17d82d305ae03f406886891e171d7433a4f078c4e18c43198635104a208c41082db1dfb0abc13286458afe19120b5c025004e03cc2618efb00f605fc0b5816d05da0bf427f84ef028a1a2a766c8590102226a2f3c59f0b4622f211ccde108ea375a110c2a304ba088417d85e7047124de4348081116d24d642a808110fd1fc6429808110e11a2e3f880810ff9191611d82fb0bcf1b2c3b486d6884718b4202870b0c9e1c743a784fd0846170a261c14d01e6009c014809f02fa01ec006800b001e179c2ea84c304b60bfc1838ef50c8a201c13a826f101a203c77282991dbd191618382ff04f624d414c8938898705340138029001a002c0078025126e3bec40384c31e1113de3a3868a898700940138937029a00ac005800d014200a42f38efb013e191417e84c30482026c0be814d126e3bec4038813024e064c03c8809063a0ac440c84b1027a1a4c327873b051a204417282e1104a254c31481f70a56159c40f44c3801e002c006817d013e009c01488070056204c18282fd0596175440682ad0a5a20841328ecd09ee08ec41185790b02182426188189de709947624645804a009c49b8029100e1754093809b00f6003400786451dfa3c1c15b8ef28c8b009c01588130052201c2ea809b001a003c7858f07069a33547878079071a335c23c839f051a1912787c2b91de53c1e5638acb0636085410e80791012207c1c98cdb0c163c1a785c19d03c21754079829b1de70a3440845e7829a03cc0158027005201ec006800b001e00942f38f0b05fe3bd477988071e1b06dc6074f0b8bce05340138029001a002c0078025126e3bec4038f098376303a783c54510453c1629688209e0706746074f01842a0afc0c98a81950229fc18d4ee5855a3b9259ecb39167a0c6a77fc1831da6144c18d4ef78ae6147a779c3111dc709ec776493781e601ec0bf8ef302d5179e0a680f3004e00a404f817d00f60034005800f0bce096c17f83071dea0a5476f82a7126a201c13a826f101a3b9440745e7926e05340138029013e05f403d800d0016003c0128ee3060603a4779880703760bf40798cd304820a1c4068811055a0bf4165829d05be179c407882304ba3b12779c0f31de603e477b4ee381e63bd477d8efd19a6338c2b9825919c2093c4074edd83260afc1214937829a03cc0138029013e05f403d800d0016003c76e8ee305fe0c1c77a82951dbe24d4403827504de2034407822119a524d6153825b04ee09ec1388935126e3b9611082cd09ee08e2771cedd024e0534079802b004e026c03d800d001e00946698efb050e3b8c03c807100063bfc77a8ee51026204418e82b7057a206440685971046160c66f4ee380f63b8c17e830103c93be615f8eef842a0c6a771cef51dc60ae47774edd829a03cc013802900f6009476e8ef905fe3bd40db819504ee201a77cc127013601c4001814d01e601ec77d8efd1dfe03e477b8ef89dff3bec0a680f31de6204416f82e103593bf677d80f31dea3be277dc18301d13be60dd88069def0c0c03d816d05da140427284ef1da6218c04088b09deb05fc0b54ef3860601ec0b682e305da14042778ed31de3223c04088569dc70a54771816b1ddf204407789689dbb0534079802b004e00a403d80251dba0bfc188816b036e201c776c93b1dd711940754edf927209ec4084edd83be07840a680f3004e00a403d80251dd2064c76e8edf01d2201c0b682e309ca20bc07c883a9dd306ec0cd4ee78d320bec32b86dc9dcb0a54771816b01d22042771c17f03062042770c4c70c1926a642080ef13513b7e76e816b0636201c2898ed29dbb05fc0c1880692a7254c077880a9db737c42908de89db31ccc35a4ed786fa0d9276ac00d19ad39f61b18e7d039903be0c1846501dd3b4e0c180ee8cc3021c1b186610eba1bc2768c3651d9f1bcc3814ea9883e3aa41984ecd856a3b1220dc7470cc5106620d841909f93b2e1978ec98dc618f437883628c3318a426c86189d8f18a430c4ec58c5612dc17d813d0dae3b0e3b486929d8315d41fd464582061a3432286f506cd3afe381875f8e8e1d7a3adc34d06791c463ba87108e531d6c39446cd9cfa0d9234ac04d071a01ca27bc6cb0d9a193c32886d70d2a0bec27b813c8cf31ccc33c4a278c6e18cc3188a2b0aaa289a75ec50506320c1408b816e8dd31c643744ebb8032024275cc0111d033a6c0008e810d15193632686b89d6f1adc323c0010c92191a75ac3671cfa073a759c64d0dd53ac63ae86609d5f0ff41934e679cce0cba756cea706653aae1998ea987ce3a9e371875d0e011bce3a386f29d4b0d341a04ea3871a0c9a750c317061a01341c681e500ed3a7e597852316fd3a7635386ae8ce31d6c3384e9b8252040274cc2271d1e0f92383c7190e0d3a5e1b483269d2b1ccc3824e93869a14ba748c3e704523a3e38387190d8d031e0948011018d3a360608ae48d4f1d6c3534e8b8a4a2e02744c233044d3a1e39986c49d0b0d94741c0010de63a063a3863e9cff00ec05a4e7d8d6e39ee38c86f69cf30e7473bc3671ceb0ccc73586f09ce70a1c1144e699cd22e2a738c0491cdf00640044e6d80920022735c75d0dc51ace3a386b29cd314845bf4e67868a14ba732c39d0665) (q (ReplayFast.packedGroup 6 0x1fc449a82211de1042e03d817f05fe05cc27884eb09ca13fc2668313060e05f40df87ed108620ec41c86290956100409b88370d221a4c32d864f0e261c7427e8419088e11ec41f85d50bae3ccc42040d18d7605fc0158027005201ec06882ed0496042c4188829010220d427783cb02da041408381688217092c06882f105da0ba4171830505961aec0bf802b004e027c050817d00f60034007811909de05b4082810702161984454888d10b221ec77788a10c52177426988971186146c2218c55114a167c13086150ee6196c36a874d05f6170c15285791dba211a62ac45f08b22274200889e9187134c31483cd1146155430b87398ee6196c39c8566912f131426483208cc30f2c0b4cec5076d046612580d105fa05fc08c84ff02d20512147c1bb1ae9046601386bb01a20bb4007800d02fa027c1718ef105d224d417889370c5208843f8802b1d9a092c182817f0296026c03d800b02da0414083810b051e115c231845d0bce16ec25e837d112e01bc08c834b1d4633f468381c9073e198244bc45d08ae3bc461d834b03260fd462a811918ba107c0e48860851f24dc49a809b0a5a0a3c46186d107a2167c25e46d18b7616dc2ba8009067210e225ecce1183a064c03a428f8a360504784424b81a20bc417682e905c60c1416586bb02fe05ac01580270052027c0be800d0016225c41887ed108620bc41688290c520a9c0408135106a1a4434984ef0796196c32786d10dae0bec130824b107e0a3c23185dd0bb2146c41d84bd1081225e06882fd1df2225a304c7f91152223443d8629054e04d434886930cb6193c36886d705f6098412588a5051e17542ee85d91142229c2c584bd0c113be60dd82409de714b4461c8b30102219244bc0d105e20bb417482e30d7600ac013809f02fa01ec006800b001e225c77784ef11853bbe79788a89dcb0d2c1d94ec5866e0022461c3cb069a0eda44cc34d0765225e0be89351de21a2c3f8813f84ba3b92068c6bb02fe00ac0138029013e02840be809b00f60034005800f1dea05cc27f850509ca13ac27784f101a204140838109027e0b0418d88971062210c41d8839106a18a42008081106e20a41068f0f0291225e160831b0582070c120413f82fa04fc4158843106a20bc00486290102088441481a5105904fe44b813e912b067c796413f82fa04fc10787f11de2088449a82b78346002209fc31b027e3c22068c07b02fe05cc27884eb09ca141427f84cd0d7605ac0138029014205f4006800b01a222543f68843107620e431484ab080204dc41b86910d26196c32787130e3a13f420c844708f620fc2ea85dd0bae16344178841056e182244bc6290c7a14b44544895801e002c00680d100f63bd40bf81730a0a3be404d88779e121fce02580708ceb15cc2da4119908a020442540d180f605fc0b984f109d6139426686bb02d600ac0138029013e02840be800d0016003c798863d01a220ac3f6883f107620e41568f3a81a3009c35d807b02fe05cc278800f00160034050809f005200ac0b58f310c7a13ac2728505099a3bd40be809b02323cdc06887f28c7b18a431688c281a301ec0bf817309e213ac0a58027001a003c124825901a219d42da863d0ae61b040dd8cd319c61fd614482288fe721d477782a10fe60b1c43b82211116221c3fa888905a63bca43bc7f7112a21e444c889704ca0b5c7624875800e3caa3f9c8750fe621cc43b8f3b895604d42238ee29e7319643934f37801e002c006809b00f63bd40bf81730a0a046427281231e6b012c7844f3180f605fc0b984f109d6139428284ff099a05f4798882b0fda210c41d8839055a04d431484ab0d221a4c200865b0c9e20dc389871d083211ec2ea85dd0bae20bc42082bd1e6716243044f3180f605fc0b984f109de141477a817d013604642968ecd1152067c797c6291e5b21ec4378221111904660bf81191e56085415c831a9e5701c478146bb82fe01ec01286bb05fe05cc28080ea9e531714793c6510ea13b9e09b8ee389fa1a4c3b4871c8d7705fc0744401894a1002344cee70269130e3b486ba82d700ac0138029013e02840be807b001a003c079814d098605ac17f830706223bd477187eb100e09d4137827d101a203c410862d044203f4344863d0cea034c0a28f25894612fc262881d1032100626784009e1f0c7403a4221859a0882771c311004a3b8a128c62d04761b2c32786d70e9e0bec12885c282d7130c0a680f3004e009477d816b0fd6060478782fd028a3c8e2628f2189920c9a78fc181099201bc0a34401888a0f7c27e84011e3b1c74391c7690e15195e32b872309f93c6e170881105960b9c177880f104a3c6631482209e1f05340138025001e002c050809f005203cc2618efb02d61fac0c088071e1e0b040a284c50992132c780881510462024159c2b30d7d1af631986350c6e208c410881f095e0acc2be844b0a8a10140ee870d0ea61af2780cf011e2f01bc1934f0f804a003c005800d02fa028404f8029004e00ac079814d09863bec0b58813100e1fac4068f0f1e320a8416282c91012208c35f8815063a20642c1819d1e2e337a78cc181028a0c6c26484cb042a20544118809055e1afa78bc52d0b311bfe221845708c6117440d8821103209942c084af08451afe259854f03ba0e1435f87250dfd3c5617d8ec71e27) (ReplayFast.packedGroup 6 0x33c0cf886a842b01f40c0817d00f61924429821508861404284851308ae118c22e886110ca217c31682650b0210042118863095a05b442d4215879601f40ad815902fa01ec29688650c5a099413f8861019e04641fa82150c66219c223c2af0c8908560c082150a350fd625f84c510c6100442f4215888e099431684e109da218c434859d05e2215c1fa8215108a0aac17d8f290db10bc6132862d05e109fe1e584e7066a0eda125c025001e0034050809f004e00ac06880ef01d205f4406827f03de083c78d819f101e3c14077818101a2009c04f817d001a003c31682650442092c40880870576198c18d86410c6619dc41180d3055e15fc22382508497099431681810442204415d831b0c6218cc31b88251046207c16b859f055e154c125861884ff20340c0817d00f619244a9827f0886142422b846308ba1bfc40d88211032208c31682650b0210041648423103a0514256810f02261d3440a427f901a3c1c1e581810212206c266852d104218b413f44cd8212206c407852d104218b42d08f2508cf0f2c0c0851b09da16ec0dd8ce085b73c7c40a427f84fe3c9428d427f84ca18b426684e109da2074412859d05b609fc1fa881105e30a8c2ee82f087eb060415d82df063509fe16d82650c5a085410e8809103e0aac2aa8f1482130f2c0c084e71e46146a074c18101d1041e083849881df03440b5802b004e00a404f817d001a002c077825b0212119c418893b11d209dc13f815913360fd44d3446784b609d413d827d10de204c3fc846711490426077830f05fe0344013802900f600940848689100e01f40fe88288ee718b4317883f0a4e20f2344c3111dd50426077816b001a002c00781091e1a026c3f9830f060e06dc0f2446782b20fd6156862d0d1104d6040807f101504260db8cc281df03440b5802b004e00a4050817d001a002c012810901de20c449d88e91da6056c221846108ce268c4d384b10c5a3b9a077c10901a205ac013802902fa026c03d800d0016003c01280ef100e1fb403e815902b601fc4148835026a0fd453c8c0f14ea066c0cc8897057e083408f860985c20c6a1fac00f0016003401280ef100e1fb441a81350796012c03983f506060c1417082e7023e20b427084bb019e146c22b883887eb1fcc10681fc827f15bc28f413786d20ed209acabf19862b0c560819b0332225c10682bf10760c6c25582ef05c20b9c09b8843105e20b434885dd019e196c41c877308ae139c19a843f0b361852085c20d03d10426068816b0056009c04f817d013601ec006800b001e04240858135102601f40ac8859027e29e41fa82fd0c1104fe006800f0fe604fc46186ba827f1fe4006800b001e0484420819f10de223409f887a826b04d404d810b10ee230c006800b001e3c2249ac6e30661230e17e87f30326090244cc4e10a3521de09a800f0016003404d810b024221da43ac45d0825192632486b88243085443a411f8242001c08f48978796225a43ac193057e1fc23fec4df0a351bde546852115251a2e2b98258826b042c08480d1004e027c0be807b001a002c0078135000e1a2c37b8303060a0b841738121113201fc3fe83cb09c22154193885d1269215627083050606230a37bc68b001e002c006809b0212042c09a8875042a001c0688027013e05f403d819f0dee29e453a831b0572048444c885d00fe1ff41e588548def009c04f817d013601ec006800b001e01cc1e888410242226403f86f70ff924de56e852115c51ff63fe8871111e04fc43f48998fd6203c408813f1019210610a800d001e2102345c025001e002c006809b0212042c09a8875000e0014068802b004e01ec32486b907961a2c18183051596226242ac4e110a9230e25d816d86d205b2345c3cb042a0034005868b14f229d418d82b91133048444bc4e110ba215649b816c8d170f2c10a80730d16048437bc4e106d22262345c37d03a2003414082b91cfa1a2c18d838d15b11a2e1c68ad68c93020403f8952826b042408580d102d6009c04f817d001a002c0078855026a07bc170811f023611a402580531e0630540e881cb0d6e192437b868b06cd04d6182830300f6230c001804b00a629dc09a8acb112e047a565c2df0359230e182830300f6047408d82e511860f2c76284e10766121449bce97126b117428d48c3826a18a449b485582160344006800b001e2152420c2b91081215679a8854912f13840b6885d897212ec19348558136046c79582b9042a21060dd87f195962b1c18d474d87a23b14270836907651aee17782e105ce3bba35cc81700fa2172345c07f1e362032330c6d705f5182617782e105ce182477744f18d723acc1974419819e21fa09ac2cb02fa1a2c3f882ad026a1a4c32786d705f6099477943f5841e07f2085c16b001a003c085416d87963b9428d4119901e01f442a410b8376330a084c0251df5041e1fa83f70aee1272068c16b0056009c014809f014205f403d800d0016003c0bf86bb01a2096c17f8ef502e6133427284eb09de13c40858109020a041c08c8831108620ec41c882f0c520b4c2ee816d04e609b441f882b0b3a0a8c178c61504973c4c17d416d908618a441c8401106e1774169882d0b46088430a882b0ee609e432d883f0e36111c18e84fd094e20ca08cc27504de09f431e811902d30684004411982fa))) (q (ReplayFast.packedGroup 6 0x9d418983070302033c43f886b110e0f2c11d851b110a13b4445859d05e2044c43c411584fa09bc13a830f060e096c0be880d101e208431682211dbe045440c844b0b0209441558809023306dc78b81e2822b0c1c089c4c503020514088810d02d1042613780eb00f604d408c86b9021201f4067885904fe2182084c0eb026a1ae4137811904fa09d4189830704b605f4409880d104218b41108edf02262064225858104a20aac404810908ae206c2008423103a12b408a82da82130f2c084823b1036100440e4113826a1ae41e5826f023209f41898181098a117428d810909da206c41285a308cd03ae0c0827b04e20484089899d019e269422d80ea824309ec0c08eec8227060477540e981de03440b5802b004e00a404f80a102fa026c03d800d0016003c012812101d2201c418807d02b2056c03f8829106a04dc08986270c6618d44d4883f032a0fd441b41958c6e20f418e88330a862b7a089c2c103021dcc0ca8837042a140428484571072033c200882d10760b9c30c831b041a098408981a5001109860c08107028e0dc41b48074832b0b041e58181098a117428d81450292139c0258839019e20b4173831b041a3c3a09bc82b026e189c319863513523bf441f4137905620c41e58773032a20dc10a84430a02115c2318839107e100413285811076108c25681371065085641b83cb0476085441d840110710656418845d032908561e5818109ce3c8428d419590620f2c0c084c50a36139c41c80cf105a0b9c10a831b041a0654262818119860c740a4824b809601d210ac83105420b14164882713521afc18e8832824303bc0c080d10056009c04f80a102fa0034007802501d20854409807d02b2056c03f88591136083c12582c102420c6c13082ef05c20b9c22185091152223443d80cf113e115422c889d114a167c34488a10c3219dc28482c1051f06040a241218c6e228c31988a7060a0484423854515bd0986160820f03020c6c17782e105ce22a4446887b019e227c2738261114a167c15b889d08961a24450828f04750ade0c084c50a360f24191426184c20c92147c3c9064d0986160858d0489092e107818110de1aec125831b0c4e18cc31a88a71dfa2292125c2bb0592229c3158894842b0094007800b001a028404f80270056034407780e9030205ac0be809b00f60854160828f02b2056c03f824b08861404284851308ae118c22e8261041e106418d82ef05c20b9c2dd84470596220c45f88910bce1a2445d861910aa0ada165c2ef05ce16ec31e82c1019e133444588870c3221542ce82b78596044c25e426180fa05f4324886110ca217c067862d023210044318619056d092e03f815b02b205f404d807b05ae098431386330c6a092c25f827f116622d445683f588960fd225fc19f0c6a18c42dd84bf110622fc2f38ae8897f18d431880cf1116191444344479102033c45c424b860a29e41258ac284c3083c160818106360bbc17082e70a5a18f426c827f116e223c43f88b30b3e098422388ad08961a2445884bf09be146c1e888ab095a182627e8f290e3d13661608181041e0c6c17782e105ce14b431e8419079608ec22384cd110622f445f8891117222ec22585e70d11133606788810802221216bc15b00fa05f404d807b0c9209fc430844710be111416b86270c6618d4433886507eb15f425784fd1e3a101216bc3cb0476218c200862d0a5a2192147c2c102fa026c03d84cd051e1404284845708c6117440d8821103218b4200881d0c3219dc165c181028e041c0268168851f067c407828f102e09fc40d852d104216841fa880f103620842d0862d0796083c1608181063608ec177881d0b7610043048818851f067c407828f0c4e18c431a8637104a208440f84d905ae167c2a987391d8d0a3e0cf880f041e0b040c0831b05960bbc170882510221364147852d1042167c22388190896198c344881d097e1ff2344c629094a1774320c4fd0c821852147c2c10302083c18d82ef104a18a40cf880f1036168c29685bb0c122064200881d097e18641478677822605a2331c4d90c520f441eb8815103e12b42a984fd1d8e1906788871a8c130b040c084c5028a0524025831d097913360be809b00f61924266851308ae118c22e881b1042206431684010c12207215bc2b702260dc408346198582060408781448c13060444b44cd879609fc40d852d104218b422388190802207411d83050d7a3c0440444478582060426281450292012c12081931e1d0fd631885bb15d1092e090804b1e1d08ee0c08618842b0094007800d0142027c013802b01a203bc074817d00f6092c0ac815b00fe085422384430a26115c231845d07ea10640cf820f030208ec44188bd1172097431685810442094444882a10c1108ee1078181019e221c440862d04ca08ec2c084010636108c44284ad10aa21f220cc8af033e1062223c20f099a111c1e5852d04fe067c0c08641110622f4316822111220aec170831b0c6216ec45f859f15d11906067888704761904318888b0b7619162ce8ae88c83060418d82ef05c2222c43c859d05e2221430cc4bf113108ee132862d05420b2417d88890dae15fc32786cb0475111e1078181033e21fc12e86190a5a22cc3168221111e0aec18d8633088e22d230cc2ef05c222dc78c888e899b21c413f83f590e6) (q (ReplayFast.packedGroup 6 0x114c02a862706260c1406580c9146a00f412c859b0b62170c3a7864f0d26132c49884b30096002405c8593014d132e0bd84b7017a04f2259c50d06320c340a243bb8e7e1aaa1d1c313061a085412042018c6a18cc20685710b2104660258008820b1d4c340402986260c1401482590056141418c830502e639b43188637060a141418c816f01e6166c31a8a3f022a2304135845302f601543198a410c4e041405c8931014e12dc15a8579027604642e140298c6218dc08a88c10c6a00a42db856d0aea029e31986310c6e290431a8a3f0a261434189830d048a104c0534029807a00a4015820100110ce649884b7017a04f410480e284ff1b6417d42018c6218d431b8a3f0a26141418c83050402168451a843b017205ba014c319009200a2100c6310c6e045446085130a0a09fc05c8b010876080213fc50506320c140b741058a1a0c641868105028908060668a34814f28b413f89e880770d5402040398c6e18d4749402b8056007c31a86370a2e0c6418b80b5007600e429b402b8036007c3188637022a23043f382b70a2e132c01580a70c6218dc3f38635147e0454460845302f601543198a410c4e28a40d089d9010208045598aa701520e8c1ce866b155619541c6872104c212cc27e42b7800a000c31b86310c6a141418c8305004205cc4cb83390a5e28d476280cb145201fc54e40a78c6218dc3f3800500060454460817b00aa26ac017820700360adc26c86510cd202b405383bb00f628a476284ca89b3081c01786310c6a18dc51f826b0d5206c2266c17b01ce02b419dc6810ea619a219cc6370c62145c18c83170676007419c8a29016a287c3f3803100fe2952265c6310c6e145c18b8319016a1f9c28283bb078228a4130838d076512fe14d8a18897b1dd436744af8af215fc12289e8894705e407b84d51dc604ea233c7250d09116e0288447803e002209ec2b5027905b62bf816c88871a043a9871e8847195433544198eea1a72200c5a70d820fd63ae8744877f18d431986310ada16d42db8593082a0924115837187c63a3c11242f995f62d14189830504b22e14127803c8053012c01442cb838a066a150c6370c6618c415082cb14810bc628e859085b718d431986311486168451b42d789fa171c793871e8597151c4e642a18c6e18c415042c9862e0c4c186830500363bfa15bc6370c6a14da150c5430a9e272a13fc57f1d19098631b8631144618cc512853d168a0854595863104c2279c1188ade84c30c4c186824084b70d6c19142518c6e18d40e08530844318c431b8a230c6628941868317042a07b44e0854516560c4c56f8221168908ee32c866e8443090411889e6842b18dc31a81bb0a61082634987690cfd078e32a873c82d30c4c1868579048d056e2e38113868e1d5439f86ec80df061c123403d8c6a18dc29786310c6e27d401e89ef077e18cc4fc8543096618d44fb862706260c340378055070a1bec37e864f0caa1cec3b6856905f2081410486051362267c2bc857f13be064c123406f8c6200f44f7815b004a145c18c8317016e044c3e6403d807a01bc5c0831d0c6218d431985130a0a16442b68571170a2db41a68b57086e10744f9406f8c6218d44fb863313f215f418e89f0807b18c431b89f50c6627e42a289b1007a056c012863513ee189c289850d06320c4c186831d13e215f422584af0b8e1d3c327870b080a03c444580bf00dd044e318863713ea18cc4fc8543151e016c089890882b700f410a815a807b18c431a89f70a260c64189826b007a05a20cac06b0011056e318863513ee27c4225863313f215f431b89f503c6150c4f785451362189c18b830d0b8e1d44328866906b6056c53787cd041616640ca813703d9065602a806d0f9a05f40ca403d84d209ac4cf803d11150856318863713ea18cc4fc831d13de150c0f1c35b14d506561e380ac82e3082c1e3856882db0abc302406f921201bc0a4416b8ed21d9a0b4c0f11115056e28b8319062e01b405b41598cb21a1a09bc1930a6104865cb828916990466761874e822b144c18c831301d9044e2868319061a0522088c3e70213000438287330c8503be2db8b8481d70d3419f40e9817203460278008814311cc1f2409f8c6213b428d402b8a0a0eda014c3050a0a05c2013c02b004e00a404f80a102fa01ec006800f004a0344077818101d2096c18980eb0212201c418807d02b2056c03f8829106a1dcc0888837042a110c280850908ae118c41c883f019e1004416883b04da20ac2c08423095a05b4419411187960c4c0c084c508ba146c11d84ed09ce20ec4218839019e20b4139826d107e20ac2ce82f1105e06940868110821303ac12d817d00f609d4137827d021204540ac815b00fe044c43d886f114a18b479681a1021a044444e844b0b02094415788a709960462088c4c502310436088810d00110466183828e822709f413782750626096c0898121026e09fc223888310e622f4225858104a20aac426830f060e046209bc27d04de09d4187830704b621c443f88b3115a112c2c0825105560464425412183021054067844710fe21ac443844b0b02108c31684a3095a133443e84e102d9044e13e826f04ea0c1c090813704fe220c43988bd0c5a08840898890826f09f41378275060e21c443f88b30c5a0884089888e82431174262827d04de) (ReplayFast.packedGroup 6 0x24cc05f80bd145e27ac18e8247032601e2012c35b0049044e31986310a2e14141d283b7145500963188633022a231451080250c6e18d429b81c5022618cc3188635148609ac1df80290c4e0c4c186824713d608240ad41138c6218cc08a88c50a0a0c1418c817313322884012811315e1082631986310a0a0c1418c8173133208dc55e81138c6618c431a8a43089e00a41e186270a26141413580cb146e10fc2cd81130b89068600d80230c6218cc28b8317063202d43f482090c6e18d42828537076e06843198631145600a44ed85570591082619b8208859318cc3188a2b13b6020455942098c6618c4515820905921fa418c8505060a05cc4cc807f156512ce392866c85930c6428b83171cfd082600280030c6618c401486350a2614142ab89db0592069401188c513f21b4410443378a2e141419b83b68153082c1e380a8877f094419c834d0c6618c418c83130a2603c44628201077d12be31a86310b690efe2898505087218d431882db0ada16d216dc6330c620c4c18282da867318d431b852e841310fc104415b8786113c0ad42db84b208244fc42b78ada147a157c34f06450826319863105b6082451b42a18ada0efc1fe859084c31c9434c4221869e0112104c0cd16010436086892f123603ec472410d821a25ec07b8a1282d31964352408d84c20a84046410d81f203d44c940a7851a0732046c631062e0c3454781e9007b00f43d1805f0f9100f602d805d11f100ae1a68324805318dc318850d06320c34014802b029224c2015c0290c6218dc28b8319062e0c4c1868305005600f405b8eff0fce2304104826100b6294406c8a78807b00f401485170a1a029c0bc86330c6218dc52084b7056a00940868a2d02d2023409d8029062e0c3402f81e913950826286803d0052145c1ca40a7872a0882046c6330c6218dc52084b7056a00940868a2d02d204544608635147e114c135808d014e15e405e89e906260c3412240a78d26193c3a786310c6e04544608635147e114c13580a6811b05e40464169807a18dc31885130a1a141418c8313060a03cc0b7899701ea03dc50c8a3b093a17b419c410d807a18cc318863714820ad425b8635147e189c289850d0a0a0c6418983050afa112c08680f302de265c07b8a3b093a12642ea83dd0c021dac328870d080602fc157410d8c6218d431b8a3f0c66290415a84b70a260c6418982af089605e413580bf011b039c1048138807b05a408686370c62023451d849100a600ac01e86370c62144c282831906260c140048019003a05cc21c8997146a032c157403d892218dc31885130a0a0c6418983051d7a03b44cb88c10192032c01e8a3504b210e42d8851f069e0db41914169821a18dc318808d1476014c01580290a2e0c6418b8313061a0c1405b8eff0fce23040b480051d7a265c06480cb007a28d412c85b10a3e0dbc1b681e91452024413082a102db01fc55841698c6218dc18b8305061a0c4c0158eff1182145c18c8029016e1f9c086808d1476124402985130a0a002415b8439095e28d40658996811b043402986310c6e144c2828319060a05a426884d5099e28a44cb8a3502e602341d68439017200220b4c6330c6218dc52081691432176c0b6416982d20f02257c505060a0c6400f817287830c34182829682db0434079835f0c6618c431b8a41056a12dc31a8a3f0c4e0c4c186847d0e26196c3b284af0c0105a6234802b0c6618c431b85130a0a0c6418983050a7217bc2b9857704b210ec01e8a35019a0aba086c02b0c6e18cc318850506320c4c182816f132e043451d80f7022a2304064803d02d22c7429c868b0bdd05a631986310c6e290418683050baa176c25f410d8c6218dc289831906260abc0b686310c6e0c14282802b063205bc4cb86330a26143406580c9146a00f408683c1145a0fa424d843b0a7216c42f8410d8c6218dc0b68169021a28b41e0c0bf158505b63188637060a141418c816f132e0c3407a8a19078228b408a88c1017e05b42ea829a878318c431b83050a0a0c640b7899701ea28640b4851306260ce608682af81da2302086c6310c6e0c14282802b063205bc4cb85130196032451a803d07d2043421d416d8c6618c431b8a41056a12dc31a8a3f0c4e15f422586010ed61944386840482d30c341828539053504362d8851e8057085401486370c620c5c189830d060a07b44e5802b021a0754540410d805618c431b8029061a0c5c10a81ed03b2272a015c6310c6e0854015864f0ece18cc52082b5096e18d451f862702da18140b489e8805718cc318863714820ad40bc80290c6a28fc28b8319062e19fc3a7802b13d20454460845304d603940718025017e02dc51687e7005e00c44d58a1f021a061c0c989cb00b2080c18e826107821afa086c62706260c3412385790b8d00ae33f86310c6e18d451f802b022a2302053c6270b8d00ae132817908a602f407140298c6618c431b8a410c6a28fc02a8115118205ec229826b074627a40538339014e18c431b8029132e00ac08a88c102f6143418c830d028a03cc025810d055e002450c8765021e0b4432d8a3b0d3a13540af42af8c6618c431b8a410c6a28fc1d189e90afe0abc0158627009604340048a19021e28ec25485db0c01029e31986310c6e290431a8a3f074627a42bf8029132e00ac08a88c104d6)))) (q (q (ReplayFast.packedGroup 6 0x1dce75783e28ed7008c752476986b60c923b3c00d0c7d15061b182690df215043b2c64d03951d861a4833e8beb0d3418f45f38bea14742f94719873a399437286f30e9e0d8a35cc6b90e311d760fb81ca8e630e7420e874f0e611d561d4874886570e741954753801e191a3a8c5211a751a1e34383648d471a8c17d474f86fa1c9a3a6c6b906c51c661b186f51d2a1c641924749864a0c8c22a84c10a351d1e22c85d28e8b0d1439fc3fd06491cf600886468e7702bc021468b8e0e39ec23a868a8e7306bc0d54733873e1cc673a83628e570b9c18d472786460c9c1a283fd06621c9675383e28e430364006871f81aa19e4321471d849e1bba38dc6470d8e089238cc3fd07c51c5631d87138df20d8a386c00d0c750a4e0d681a902ca09be137825885230a44149423d847a06dc0cd429385260c6a385c393064d1c1600686468dff10742108d308dfb09240d646fb88ea3b4430b46ef87fe08d41b846ed83de072a371c4750c2e0a1c3818e910d6609240e781ef03591b861cb833e80c30274005863f0cbe018236fc2870dbb089c0e6822b03a2067236dc3630da70d1435cc37d0645136626c81768cc70d3c00e80408c2f11d41f34319873e0cca0bdc3c5063102360bd808c894712ac2514135826a1ae219bc0530cc505e62268336828f18ac0a3413d82f204f22e3c62d0b8d171631685c48b8318b42e0413b82f204ea09cc1790271185631486148b8718a430b417d8c5a170a056c17d015915a6317856881cf05ec07340e382f6038a072c17b01c9180631586008c0718ac301469b8dc21a6a351c7250d4518ee369863a8d931b4c364467d8da619f2347c7190d1d19ee38c867a802f1cfc00b46d98e7e1bf236bc7690e291b563ba87128d1b1ccc34646738e6619ca368c7470e55197e3a3865e8cbb1d7432e44fd8e4e13f2367c72109f91b3638f84fc8ca71c7427e464b8e3613f217dc6dd05f518e636d82fa802f194c00b40018c72000231dc64b000105de31d800082bb05dc0ae415f82ee057a0b0c17702c102ae0be80aa82c705dc0b142c9830a0b22054c17d015105c631781708d9718cc77046c584ea3b7235fc347144d02de0c280b68163061405840b5830a02d2059c1850165050e0c0814282e705fc0b9416f82fe05ba2b5c6370ad503b60c180ec8c1b18cc30646258c6218922e9c6350ba5188e31886228c4318c4310461f8c62187a30ec6310c39182e319860a843f061410f46a98ea61aa235ec2290d32073235dc2fb09fa3ce436f46ab8daa0bea352c2fb0dc21b7a34ec229039e1a6676c86c48d27012405780748d170d941f2837d1d5d1a261b386879d9e0f9a342c41d08e63aaa340c19f0a6119fe12482288cef15dc28f46438c860002337c09d010919b623b83e48ccb1c64332466b884a0cca31fc63f0001198e248837a8cb70c741fb46598e661d2232ac7330ec1193e3278b8c8ca339ac358464f96b610745b8464988ee284a322c6370c6600a451c85d9141912be3198631095e113c50585d7141118f674183668c4f009429e80288c3311e41b344af8c6618c42578a068c0b14845b945e7872e155a2d8c1d30399168e00081cf0d6618fa2d0c41f0aad16662cf8e908b0b178475f83e68b03107c1f3457d884a155a2b3c3470c6e18c44ff85551405155e199854780021b8c3ae863a89b31d7449a44cb8c22157a25fc75d0e6112be51885d91465113e2ee85db0049110e5bf839d16ad0fbe1c181d9077d0f7e4da85d913910efe36681cc868f15642ab802886731f2c3ec80830f510cde0bc80bf04ce039a18cc0310406016426642db8b0a147a164c217016509a62ad83631cf61cd210fc3db043e02d2104c3d10976146a0d0c62f0acd05b631982790b16174a0a4c1810291051e15a8602828b10643b2411589fe140c1ca411388ae139c1e5851a821f08cc11b8ce4811b09ac22984fd0886038a034c04d06e9009601283190a2e143418b830d00d201240278051028e043c05b85170a1a0c5c18681e9072a0232087c35b01e30e541914069804a111c08983bf0c6618c431a8a430632144c189830d06722b941ad80f1118a01a45178581021d044e00286330c620c64289850d06260c3419c835b01e223140348a2f017e24cc104814880d30efc289850d08260fbc1f584af05b5009601c802480cf09a40d94025877e18cc31883190a2e144c286831706260c3401280b50fd2019c0788149118a24cc03480bd021f09144f5406994f2296404e8a9880cf18cc31883190a0a0c1403381731331019e319863100ce015428b83170632009405a87e90c6a290c01485130a0a0c4c07888c500d22884087802f135a045454c807f14560ecc10a8ea0821f009452a8a61022629b2034c453078e082c0be8031015a0d1c33786e10ddd019e0d086330c6201a4087899900ce0022087c3190a0a0c140b940698c6618c41648a210a2e0c5c18c8025016a1fa41df86330c620c64289850d0a0a0c4c18680f1028a231405c810f0062104c21c8a3d14ce28bc1ef8a3680cf18c43198517062e0c6401280b50fd200a4282804d00ce01a41d989cd144a28ac2a3816c85930684012820915322b540898ae084130efc31986310632144c2868313061a03c40a288c50096002405c8875048a28bc06089ea82b702e408c4115877e18cc3188313061a) (q (ReplayFast.packedGroup 6 0x33b20adc6b91066148435c857707320d7c2cd83eb02b603cc244820106c60d941cb84690386358412788230d39070e1af87ed081a0c941fc83f306b60d5c1ac8855000e08ac11f843f044e13fc08a84eb0d860a3c35981cd039e07440f7819900e202640e180b4840314841be854d04b61fb40e68c030d6e1c1468b415b86be0fac290815b10b215dc100840d064a0d6c1ab835910aa215c11583f90172089c5e48ccb1d0e1742419c521050e056c419485b83b200444204833850e0d7c1f5883310b338ec6d58493017203a43b98cb7082a1cca419c2870aee0804206832506b60d5c1ac885707f20fcc05c8833082a2f244048d2690af124c58a848090ab066c296859482b714841be83830fda056a1f5c0eb1d4a0d34273832506460fac20583c9072a39b41da415b98ce056c6d54853882a212e24980b90ee5211e127822881ff190c34680fe8d730e6435c8b7116de06ec38681ab05ce148472a823d03360664422c2bf041a0c6a3b3ca8b15120c6a395cb0f161a0c6a35cc767073206ec35c872b083a06640cd81d1057e072c35883f50e1a083410a81ab04920b9c13685a5063616fc28c856b0a611cae5ac8b5b03761c340cc819b0356083415f826d0e55210e2b7858f0bed210675b81ca907f066c0cc822b03a2089434c81ca84ef09dc41dc46101d920a610c856a904707bc386481f87ce066a40ac5ff09521aea409c41d06611d9e0f7870d07311d561e6833e8e1b06ec0d442c987aa0b2236fc42110111a2e345867f8d6e1b1c36f44898df2193437a8e870dbd0e661cc88150a4619fc3868521000a166c3aa853f073a008c2448dc68eab00140fb8023003e324c244c40d09111d3620688288e1b1c3429f839d074237040108c8c8e1b07dc00f8c8c8dc33a0c2a388128cff1484370870d0a46205433f853f073a0e846e3840d0e9a02e46b48d310eaa36c23a6cb231642207c3a688228ecb1d9437c467f8dc21c34291881503de20fc3b380b910760e741b186f10dea39ac743866b1a3634bc143867f035920ee41d8cd51d0e06a42e881c117a51d9e40a85230e1a1b840f7883f0a421d9c1ce83471642371c420840d0e9639ec411476786c61bc43798e6b07ea21040d481c11086103466f876717b9210e2bb83f7082a3992420c5771b8e10340d6851f07f20fdc12485e9082a16942df8590907f14841be825b035a0924193840d0ea2337c6e38bdd107b1094390481f991239b46174755850e093c34e46e1902a1d543704809849e1c823aac1ef035206b41248755069a3a9407581bd082a0e5c1b186f107ea20223aac37d10151d3637c81d90ec91c36291881507321d346e0839d0a7e07bc0d481c117ae1c341b186f11cd619ac69a470d86fa0c8c1a2832f19b2150638686ea8a7f150429f854d0ab6072c32687368e9b148c40a8399069a0cfc1cb87550e9a072c2a685408eab1dac1a6833f09ce2c9c59481f70eaa3232370c74d039615342a0834d0dc11d3635b8e7b0e99204e1ce8e6510260d9a40ac523102a207c6e28d391b723374212824f0e4214845ed8deb06b6208241dcd311ad236c441cc24f1ce520de0f781ce906b3a1c32148258aee0fe41fb8429090112262bb83f907ee122419248238aee208c4124833817233b41438cca857b17e42f782bd0c19203e13985d289131224407474d869a1d3419f46db873e1b6a418c6b3039920be0e6882d8d32089a415c36510530df4193482787e6105438e48158a46205236dc6db065d20961fc831f08d23b5a411c32707f20d642448208903f148c40f4821881a0c9240fc8150a4237ac40cc40d005520561cc8dda902711a420a877284fb09f42e9480f88ae10fa240c4810912146a3a6c3970e99202e1a683228fdb103419347738aee0fea37fc1bf03511746006864287cf08ac11243998a460e643f687730dfe0f9c00f880b0ba23222405c3a103ee15021f3c7730dfe0e641f385d1873a0d8c3788e6b1cc90f9e37f85230fda33546d88d3107ce093c6e3872117a607041ad8535008a17442e780ec8ee7148c1cc87ed06fa1bfc3b9801f064e15341fe83e30e021c0c73586b31cca072c0fb8c888ee71bfc1be825b0a461fb43b986b70a9a072c0f781ad04921c9c5e98cd50e4234c23b9c7070ee51bfe29187ed0dfd20262d285bf0a5e1fe61e6856a8fcf0d9c39dcecf07c90e6629187ed0fce1fe41cc444b84b2069a1ccc7e70a460e640ec87ed0896371461b8733192234e466e8db9049e1c845ed81c106b61cea3f6c0230d730d343b5833f082a1ae21ccc5230fce1fb41cc87f9803e1fe41be8dc50e663242403c52119251fe63f687e70a461fe23fec63b0e120f8c1fe874f8c761bac38ec3310da30d14192444b8fda1f9c291874f1b890f9e698871d19a90e663f687e70a461fe41be83990e021c0c73583f50d661bcc36881cb039a0d940f7828108d206b41248dc50b4a169c19885bf0c1e0d1429785f30ac217ec2a843998baa0f8c1f383fd08da11ac19283451b8a0cc437286e70d661bcc32c81cb039a0d8c0f782cf073206b412485a50b4e18b422585c30ef22cb432b47f98ee60c8c38083451cd60cc46e247ed8fce008c1a6833f0d730e5c35c47e78a46105420e876b1b891f362908dc68f9706f40d44141823a06040a0851a8f930ffc1f146658cca1ada3bac10907c5) (ReplayFast.packedGroup 6 0x22bc3c3807f10350c4e22a84e701dd0c362478378815f0124057869300e60b16162828e860b11541f4843a84cb13d427c84fb0bb20b4c1f3417d84ca15fc0be42c7858e182a17cc4bb09820fe214fc07700e6085c05a429d837e09540d54025804a2112148c0250e910506012814084a300944124243804a120210ac025052108260128208822700940894121804a225a077c0250a3500e6012831a80530a7417e829e804b0094014856f007221e429080398a2e0094014856f1d1500a612880250a7218cc318830d060a17bc2f884950529009601c8025005214f40778121007215b417c4121861a0c1414b8039004a00a4090853d170104864598039004a04842fe82891689048601c8025005218c418b830d02422e042a288a91375048631a8631007228742bd8024807303bc01c856d02422e04292851682430c3418282971166085409085d904a218dc18b830d0a9615244db89fd071a07a210ac53d024303bc01c82150ada1484090421584860c341828039052e08541ee82510c6e18d43198317142e15542a989d5140207f41d686810c6a18c42898505087216ea121c0ef007215b4734403984862e34189859f0b3a0f0410a83dd11660c34182829707463a442348039086d0c4e1e0831304862dfc31a8633061a0c1414b853d14350f06459824307810c4e12188b306260f061448b488627090c5c68215116618dc31a830d060a0c4c2eb8297074628542ce8598862718dc319830d060a22e2121c8b3048618445c2854b062e0c144598611170a0e8c14482430a7a0c3414b8637115226da121c8b30c2222dc5c2421581de22cc12183130ae215d41e0821516fe18445c243c1910a2e4a10ac24301de0c4c2ba88b307460a242fe821487470f045a44215842a0c3418280ef06260a5c1218575116618cc18b81e51372075444f8611165d0c4e12180ef16da0fc41d14243804a00a4121853d16d9090e01280ef116618d43188313061a0c142b882970c4e2d145c08289042a2874121857f13c90fc62b68604878318445a743a390ee2dc21b9c8a513210a8607b891881df22d445986350c621434282830d060a0dcc1e08b4505120e8c0778b1305420be42da816f07e20a3c08642a1962622cc318850d0a0a2db424d864881df2d1405c8afb05f22db456f80ef0542227422343a3916a22cc5bf83c1168a0a2428f86350c6218445c285b7049208a436186b30746073a223c6ef17010e8e12886370c66159c2aa836f142e175c322437386e622d45bf88b3061a0c145a28297051221d445a88b3168a0a241868305052e18d43198631088e16dc5c28611004a28742bd83a31701111e31b86350d010dce45a8b7f04a22d1428f8373097e07dc2238ab0917720d411444bf872e12fa265c8bb13a912fe45a88b3051218d431881cf0d3a1ac412484bf0b6e132c5c248bb93ae175c4e84137826e079245bc8b3004a184410a88b691730a5c50b48b78a462cd245ac521116a21e62918878916b18d431983a38746164a459cb89062e0c4c18683050a46085459e48b1871a096a1a3c397068d22b60ec81ca8c83137416e86409157154c2aa87648bdb17b408d48a791b603243ff48a38172124c08e48899192252407c89408dcb0fa424c46bf80fe01f43b2464f827602a421186968a2f0854595444f83de1a72128c03904a10a8631a86330541110e14681ce84a3145c28283b104a10d1e0f7876485670e747654251842a229c12884430566148c45142b384a2229c327844284a3085474f88a70c6e18d4297834504a208541598b2b14d62d5c00785468567085415986e51156148c59142b3861a0c5c0f286330c621acc379836306ce0e0c1bf846905660a0422785f311120d1c0e542b3839e07340ff86bf03aa0aca455c6370c6a399a454c21503c9229e10a8b250a462d92452ca1101ea24b2451cb25073a2c8a450c0230355227e5c281d5166916163088584913b18d43188415084216d45c240ef8c6a18c4124824f01dd226e00d80089133014c24883788ccb199404348958bae25ea43ac56710e92246026838d06ed223e0f28070911b0d14257464f842a148c59744af873e3b2a21bc5050a2610dc32784af171d153e2a781ca9117008c1a04889862e0c4c18683051712075459e4887809207a2442c6111715220e0dc81989103002c75b47658eca0d8a43fc259035521f600e834090f705ac3294879842a2cc2418c8310e0521d64e786370c6221d44eb487796ee18445bd48758aa6274a343c4730d0d21c6735832e8ca319440e5486f8016191a3bbc1e30eed21a60dc8866868f0d1c31b8631138615544e24867803606a2432c2890d79084e109856a90c7008c0d6420f83fa008c10781aa90c315dc24980b907f1151e2a3832e90bf02640488211842202da37ec1ef0df921661ce836290af0e7429f415b8732056c0dd82150e1a06ac0cc819b03de083413682e7057e14fc0fe831b03d20e5c0bf81850092024242ac19b057e042a419c41d104f0e742ab48238332066c0e8822b105d1ae627683b08cbf05940fd80988a9b108439045418ab2169a244c3a107d707dc29f43e78c0205ac33041c384920f9a0adc6b902b614841af83eb0385080675b81cc83872d240e1406380c6197c31f41c38aee2d1c6fd8e1d081a0c941ad835706b22fac24088270a82))) (q (q (ReplayFast.packedGroup 6 0x162436240e78a0e0c0c2d4862480df05fc0c082cd05a6259c167810c80cf05fc09b80f5030a1ebc15383df062205d40c0830b020a24f4017820704ce05b408688c1131a18bc1e38253059a259c167898f01ce133405680bd0cd2259479386a90b8e019c2bc806e81cf099c103802f02fe0604185831500aa0164094888901ce07b434181870776019a129c267040e00bc17d82a5096618b20b6c3df04ce06140bf80f50f5e081c01782a702ea146418a862905a60a9417d8129096602b41e3857e820b05fc09b80f5030a1ebc1ef81a102ea0604185850f04a6041417a825f04d6098c4b3898f12ca14a44c683c7059e04340b6859b0b5a262c26b86150ef2195c26581e38b1618320b6c17f030203d4167810d030a1ebc1e382a70a2a05d40b6880f099626442f98579173218043b6876f03c6195c309833a859f141c18185ab0c49041609b80f502fe041416782cd12ae067c4b3453d8a7a2e1a461c8bf0c19041609b80f5030a05fc3d78519062a0414105857f8ad62632082c13701ea094c0c2817f0f5e0a9c1ef817504fe0bec08284b30c9225f42bf852d131d1b1630089908aff04dc07a817f07be06143d7817504a60a9c13f810505f612cc324897d0a56263435287710eb20c2c287857f0c1a15e42e3457f826e0a9c07a81a102fe06042658991028e18042bf85450af2259436288888c9300c41e280e70c5b04a4056425382fe18bc316898d0a52263a09bc3df030a05fc0ba81810616143c46e879d05a2094c496860d026e162c2c4890312420a8c13180c1089a292415288eb0a5224a4105827f020a039c018852d12390a9601782070c92039a09bc18104a624b41ef892b04d6114c0c0892b0c5a143c185860d0af205fc46e82d1030a1e740ba8519062a171c2b587591252082c35282a5054623d409b8902917f141c18185e5056e1892129c17f0302237416881850f3a0f7c28c82a904a624ac45f845304d618ac0c0831102ea0c2c35287590b8e15e42bf82451205230628c83150ad522fe101820b11ea20a449442538bf60f7c12985f3034206040c2879d02fe237425e8a71006200bc48e852d11d512f625e88bd86b606140c18040897b006455c814d1605094e28383030c4a0aa4315817f0302237416881850f3a0f7c0ba8519062a166c2d589070192097c2b5892904160a1c35584bd04a5204628383030c451d0e0c2817f0f4e082c4ba46a382fe06044bb80f7122d0a860bf8181054118e60bf818103061fdc07b88108c1305d41b9457b815204a407141a18baa141c18186230341132e07a84b713210f7e0bf81810306207407a880086e718b413584530c110686287830b0baa182c0c2817f030214640868373117a1f4c26581a10406082c1ef8829141906860c089130a1e0c2c2ea860b142212dc15a817f12e6137416e8183112606143e9862902ea068435287590c7228342bd8a0f0a4e27ec1e284510d7515ee287830b0baa182c50881831126114c2bd85c68c7305d43528743030a0cec3e941a182fe25cc26e8183112606143e9862902ea099c13589a1141e14a450683c70a5a06844fd874108a2195a265c50f06161754305817f030204341b988bd1226284415a897309ba0b740c287d30c52146418a856b141a155410583c70996060c44981850fa605fc4b98175062a0c0c0fe807b02c627b40cf89a1005e099c05584230c71058e064825f0d46058a1b9c17f030217742ec8372917b05fc0c085d705430a844bc48b9961629f41c18b10916f0e3444883790c0a048419147c9883a1f22195c39d064a0c9c1a2837d1d920caa45ac4df0871156e0fb855a9167103c20880ee915f0d041e583428ccb19940e748a986f20f241bd44bb89760e5243ec34f10f90cde05c833709221dce28e83fa86270e341ba42bd8a720af217cc3c90aee0be42bb877306260fe244fc407064922761a68532912f06ec299488f830a060403948858ada16f243dc1bb03551ce61248739032121e60c2817f10ef007c0484875830a06041858315111d219e2108e90908b148457c4825830a05fc75d47e7830a05fc3a4c021075a0242377caad09222a7a372c231044d1a4e2e485928d13007c04746818272057c20c86908c93041413f4645856a180231bc397012118d60478a728c6719740bb427584ea09b40d540978972137c3724095812a000c04b435586aa007419f41eb8f5a03243c341e783ce0c240f54441873e155a19dc20b078e0682072c26b08a6039419d80aa887b1104280843c8c630e3419141e188ba11541a041df83be078401c460580a20eb41bb421f883e0f8a058c1bb0c0a087c05883d90a65189e0dd86050332087c0ef853307b202d2302c1b900361c340cd88830bfb06ac173826d004917c62f885f98bf20e841d28df48bf3381c1cf8dfa8be3327c64b839d193117be0dd8279033516ee231845f0649167e2f985f90ade1832240c4df0901167623987e6899321ec3004149899205222ccc19d04ea06622b3c023067d152e0dc854983320afc0cd451b8376066228bc4ed0c45144e27686248a1b036401b450588e61a2227dc48f0ee512fe0e088668903115c104444787420d9a21bc38b069603ba049c3970136024a1f8c1bb0a690f9e0c28183003606e401f43c1883e3aaa1d1c30b062a079218dc29702350c5e0c2817f0306) (ReplayFast.packedGroup 6 0x19c07d80f90302143c185860d11c60aa4254808d030a1e2c46088df078e082c31781830fd6141c0ba830304c60414312859b01ce1b3435d8f27059a05f446782cf11c1039e0c0817f03061fac224845311b6039c470410580ce01bc07d817f030203e4287830b0c1a238c46088df034217cc29e40f7811a0604033806f01f606140bf80f90f16230446f83c7041618bc0c187eb034205d42bc80f711c612a415486010ede195c226844908a6236446d88e10b1a039c466810d04c6099207bc579011a0604033806f01f606140bf80f90f16230446f83c70c5e060c3f5817501ee162c2c788e111b209ac22984a505ad03de287830b0c1602340c0806700de03ec0c2817f01f21e2c46088df041618bc0c187eb034205d428c831506062334151826301ee04342cf82d30a720bec35284b30ef6170c2aa88cb03fa01ec0548055072a07a446a805d111103de287830b0c1615bc072c5e50a3d0236033806f01f606040bf80f90a0e0c0c26784d308e211bc26888db021a041446b406f830a05fc28c831500de1e9c04683c70ad625d2046c519062a15ac0338639011a1a8c229817502fe060403788d1095603dc072810d09a6195c3a0875704d606143d389750b8e14840b840e580ce18e404686a302fe060403788d10956141c0ba830301ca18942cd8372820b189431185af020a14e428f41058a0e14641d8843316c50396037817f00ce13444b688c10e86133c4b88639011a1a8c229826b030a1e9c0c088d10a0e0c2c28c850f06061894311859b0b5e17143ab813712d20cd435c853901c70adc30685f6811b03dc0bf806f00ce060407180e5011a133c269897101ce043207bc17f00de06840c0830b0a1e18a43158a4d021a230c4bc40e582fe01bc0338639089a11444b7896901ca149c3a1817f01c606143d3852d127200bc13380ad0cd21aa40d840e582fe06143d3818111a2016c18e896a81c705fc0c287a7078e0f144ba852712d10236033817f030201bc46884ab030a1e9c31c81750cae194c27e876f0d5a3b0c391823b02b202344ba85290a4e24e44b4820704ce1922046c06702fe060403788d1095606143d3863903420c2c2878561041602342bc860d0542051c2a1854512d62224071896f01ca25841318649063a25a2072c17f030a1e9c188830b01ca0154056802f048e064c49c40e586160c540f68193063a14ca071c17f030a1e9c0c088d106160c5405f8583027a258402a81ed030e064c49c802f04ce06ca046c17f03022344185850f0c8a25e4306858912de02fc202406f80ce18e40c2817f02ea0604185850f01ee13543c9808d021a18a44608915078e01bc305860d0b3e15e429c80e30d4616242c5890f1202129422680c10ca62b5c39184750805038e0c0806701ee230426a817f011a0434314850f061601bc30685790c7209ac22985bf030a06043c98915078e05d429785c70eae195c25384a5121a0c74487406f830a060403380f70f26230448a83c7041605fc046810d0c5201bc26a8639034205d415085f309522e1c07186a304d6114c35d86570bfe1d5c2e340e3830a06043c984bd14e200c4017890b0a5a239a046c18100ce03dc28c8315011a15ac48a408d80de019c07b850703020c0c31286230b36038c35180e5095224642f2808c81cb019c31c8185030203dc3c983c709aa1822071c507060618940c2818101ee1e4c1e3820b0c5e135431c81750616143c16780e7120a2444064825f15f211242e4860d15fe2054150408d83020c2c28784a9094a246448782db0c1901be0c2818100ce03dc3c9863902fe0bdc16e8153029e0b6416a810d11f6241446082cf122a1a8c1e380e5005e067c473406780ce146418a81050306019c449806f141e114c135816d0302244c0c287d302fe25cc0ba830b0a1e0c5410583c7011a2294305860d025a038c15682b1025604bc4f189b5099a00bc4d0819303c904b60bf897303020b7445f810c81c705441e3820b0d760bec09681310966119c054814d01c505461058150811b082c229826b056a02340a8c15702aa054417d84b308ce15ea046c2b5096e0f1c105845304d61aec27e8153029e08ec0548129011901be0b680670306224c0c08913030a1f4c0bf89730342145418881750616143c0f1806f04ce097c13189a113da278c29482cf141a04341e384dd02f218342e9852d114a166c4fd84b708a219020bcc18311260604489817f12e605d42bc858d0b16281445284b1089a13220b6c0670a320c5431781058ad62832037c06704a6078c03781831126060448981850fa605fc4b981a102ea0c2c287831505f6198413f84b308ce04dc0b586a913f605b44d0802f02f22814082860d114a149c25b8147036628340c383c70a8a02b44da805503d905b6033825303c601bc0b6425382fe25cc0c082dd05aa043416789ec83c70604033891302fe25cc185850f055a0ad44f181e3114905b60c188930302244c0c287d302ea0bec09b852d13f504de23384b308a21922082c5790b12229425b860080df06143e98207041626842948a0c80cf06840c2817f02ea06041ef813701ea0a9c3d7806709e613e427a844d089211442298989131625f44c7806f01ce0434082816d0d4a081c105893d0a5626320b6c17f04ce14b449e41058a2a0c440bf877b0ee218542cd85d30af2)) (q (ReplayFast.packedGroup 6 0xc2c287860b1636176c3e3403b805e05fc0c0811f00de2c440c2818300ae019c585803d0006013402880a314fa2a7c52d81d900fa01fc02081cb068a00ec3588871161100f61be830b0a1e0c0c1bc83750a72182c58d8517111e2c440c2818106160c5453e81e900b6076401e88f50bae23da051c04d00a229f404e8a9e80cf0df40c2818106be22e403c81d100e601241918a9f00fa072c35886b71cd639ec0248a9f069a1b6c584405782fe060408f802f1622015c0e881d50a362c1202bc02f02fe060408f806f1622061428c850f0146015c58583950d7e015454f804900ce296c00c8825068e023a033c6bf153e06140bf806706ca1be432680f70395019e03386bf09aa148458b80a50aa212a405482d10552176c0b081450c0102a635f8a9f1cfa0e5c43c40a589aa292c188818106160c5418180a9014a199c25584a508d610643958161081a0b4448740678e5a1cbc73d864d06c6019c0e540a582ea06040c183c70152199c21184190d9e05740b080df05e60b4432787f680af06040c2830b062a015c34a81e880af05fc0c0811f005e01bc0558a7d01c202944768057040103860558a7d030223d402b80e101f62102070c18111ea015c54f807d108102ae0c281810d29029603784d505a20d7c0bf8181023e00bc5888a7d014a2a7c0b0869f0d421b5c21180e101f6072c35b86af0e52154410583c710de02aa07dc051030a05fc07bc1ef0d11038625485db08f90296017817f0302047c53e8b11013a296c29188831609028e0bf8181023e00bc0c28323069a0d1458480a314fa1a544478b0b009212bc54f40a3805e05fc0c0811f1622148458b8327157e0c0c1858311062a1034395825b14b60034191834d16120ff40378a4b02ea060c02a80a5014607a43ba88ef109226fc4d984cf082e04cc25580e105a21aea073c5c90a5d02b62e48530811b1484588408b8e4a0cca037c0ad01ce01bc287830b118501be03780f7054e039c056808b02fe060408f802f1622141c0c2851906062c5431285730bee14e458580fb020a150c0868a9f0256012443c83970d7202343b2412d83de023a095c17f061614642878315072a07a44a1410d874207dc3b241058a0e06140bf830b0a320c544c887b1129a12ac0f480550c9e01ec1d083b5130d03ee153818502fe0c541818545039207644c887b112b612ac327807b03f903de037817f12e612ac0c287a701ce02b40458181023e00bc58885070a32143c1818b150c4a038c29c85e5161625e415a85430a8a25ac73e83950742015432740e38ae60c2c28780e281cf02b4045806f005e05fc0c0811f0616143c2cf85f3162a14e4073897b0aaa03ec4a840e782fe060408f802f011602b458a830b0a1e167c29c806f030a0c5418182a701ee12ac07387b3020a07f403d864f00aa01640f4894e820b05fc185831512ba07dc0e48a9f129e007c38681e481cf2c2c58880e7162903ee58a8553161606140bf8315060607f408287ab10f2012453e88b901f5041618a8b110a1e0c2c30685610a0e05fc28c83b1069a227429781bb0b162afc58281e5160e08c40ea893e81f7016445540f796222c54585817f1326039e2aa85530a7d02b6017817f0302047c2838303163602b431180e70bb617644c940e7912a25ca056c17f0302047c0178b1b0a1e0c2c3058507060626444bc85dd0c462662033c1ef030a05fc1cb8066811700bc0bf8181023e0c2c28c850f062a022c3058b1b0ad625d44c685db1329022e0bf8181023e00bc5888303015a022c30780e703de23044c28513162a03dc2b985fb0aba17dc39a87370a7239ec3268b0b0a9e0d8a073c17f01ce23044ac40e7811602b40bf8507030a0c2c28c8315060615ac3128975130a15cc07b85fb0bee14e435c83b50042039a045c0ad005e05fc0c0811f0a0e061418585190a1e0c542cf856b162a14e44ba898507620ed4010808b12b2039e04781c9009207a44a5408b961606140c081ef011609a41be8073117102b6017817f0302047c18585190a1e0c54181839701ce03dc2cf856b162a14e44c689970ab22c2c4ac836103fa02b44c040f78a320c542b5817f0616143c461899480cf025403340e7872e00bc0bf8181023e141c28c850f062a0c0c2fd85f30ad62c54312898d0ae617dc29c8b0b06c20e844c08a9f015b0e54024887880df05fc0c08519062a01bc2b588de80df05fc0c088dd11a2047c0178b110a0e14642878303162a01bc47185db0a86151458d88d5119217cc31285730bee14e4585839500d602b41cb83a110f22a7a056c507030a05fc0c0851911ae1d9435c83b5011b07bc010808e80df05fc0c0811f005e2c4458a830b0a1e182c30688bf11ca167c2aa85530a7214fc585406781022a7a017c08d0302019c03780fb030a05fc07c878b1182237c1e3820b0c5e060c3f581a10616143c07b860d11c612a4154802f021a17cc1698b870a862354056844d08a2236418e88d2815b05fc0c181810fd614540ba864b0d763c4412f826b0c2a233c470859b101d00be0c0806700de03ec0bf80f9020a2334287830b0c1a238c15484a9011a06143c588c111be0f1c105862f03061fac0d0850702ea146418a83030c4a188c07385730bee194c367853902d6108c30185430a8a2354444839503ca01540c980ad005e231a082c06f02fe) (ReplayFast.packedGroup 6 0x1782213c711084d112623a863c85330a242d141518606143c185829902a1053e11a814e81af053406b864285ef053417b864285bf0b7c2da4437842614c206bc67901ad10b6262829e884707dc2d141a18842068442344178532005a13ac3e704e9100e00283ba87f715b41fd416982d21dea200c5391ded0fee2e4859487c317242da43df88f20d920abc6c101b2055a1e3c15301de12141ba43bb83760eec0d5819b0332152418185190622091441480ad04b109d62a588690372220c0d5819b041a0b9c13a8038878b152412243bb8e1a06ec0cd85fd03310e3e13a8024870317ec1c043898a7219da1c0c22b0b2d0dfe11a8dc686e70a041144361846a08921a3c14d050e199219dc1d5039502f605e804286270744376430d892a0de2182c1d505f307dc42042f78d1a040a0a3c0e3028d0bd606280cd07c509a6002826885e7075413542df8b720bac28b42db849e00ba16bc42d0681051e30283ad0ace051c3ad42d5873e18f2169c39f1ced0b4620f8616859f0754143826b0d323a22166cd0101723312163cd0b01723322162c63b073e1c4a15ac6f910b10ab60ec81cc8543053415042a9846e385a000c23700010a9e0f18ea7043d0a96323828704dd0a8e363822682f308d40bc42a1884a035a13fc3a503ee0534332427b892a0dea137c6b7039909ae14381cc84d306ac0d482678492113a132c2550359098e127840084bf08d40624253800a001c1b48117012108ee364876281db13fc28583b0807f03b401f42218d9617da105c41f1d5a087a103c14b012107b623a863b0e120f820f1c41f0661072620e833281db3bec0768465008506ce20a875a836306040c2807083433a3c1f1419f86020c3c0de887e82fb0bbc2db41538712054a0bdc1ad04de06a203ac2c500e905e6143822682e3006c0d5416d93ba257c065886a82d727844b080cb10d903260b58963019221ca0b5c0cf019a20320b1c47506c901160e0804482bb12e4260837882b3123c07d82f906f5055e78580d482ab11d47424153871e03ba0a8c49b002d053e14584771d31051e240837a828b107c3ba414185be096209ec04b028104e602688b6816302c40c28626826f0d2421b413388a205ea054c3c9015104c61ac889e825f01443a4412b809a0c4a082c4df060903ee29c830c81ef007411040e380a21f9a070c4c7058d037e234841507f502f6020827b01d902a61e58322814b128427f849e81471094198406f89c6188a033c41d08ea0442000c0c70ce2000202bc04d06f100f620e872680770c5418181fc805f18442d340178a32060402b8185002e0744038804d0092141c01e83b50302005c0e88057030a05fc08f802f00e20134585807906fa0d8c3788eb100922a7c01d87d10392021201ec17f0302047c0178057002e07440c2807100922a7c0268b0b07422c5200bc05700aa00ec037817f0302047c0178b11149606140ba818300ce0df4447804d00922c2c54f837f0702005c3ce87890fa60a9c16880a502761f7c3488ec309b60e7c20c86531612057c15780df14b5005e185803b0a0e06142878303002e175430586230145005e017817f0302047c02b830b062a00f40f2806706fa223c0268b0b06c22c4419383fd07020dfc0c38055007601bc5258185030602943cb8785002e1f42052c06700ae0df4447804d009201ae28385190769005e16884d5054e04ec25186910d2e112420c86d502be11ec06f80dd002e1dd2033c057007600bc0bf8181023e061403387cf0fba223c3ca804d014a2c2a033c30b007600bc0bf8181023e061428780670c162c6c03588110147028c2ed85d70fad028e3ea85dd0fd101ae017817f0302047c58d803b030a1f4c1448b0680cf019c051806b0a0e0c0c29c80e30c4901ae033803d00ae01ac0bf8181023e00bc58583650df219340e58b1503de06140bf810d0d122a7a051c03b005e05fc0c0811f030a0c2c28c850f062a167c3f2856b162a14e405e87e280cf0c2c01d817f0302047c0178b1100de061428780670f26073405180a90d5e0ad42cf87d70e52154458a8539017b22ac58540a9830a06043c9830b0a1e028c15a88c30fa9028e0c281810f2612ac0c1878109aa2c1c0e686b51d0e089c35e80bd05aa0324340406780de13542ea805700aa00ec017817f0302047c0c2818305a2019c3be84ab054e028c09d406780ae00bc0bf8181023e061403386951615019e1858315007600bc0bf8181023e0c440c2850f0606029405480670952129423587a10f321cac206860c81530a0c5834067814a01bc26a806f05a200ec017817f0302047c5888a4b0a0e06140ba8519062a0c0c03384190ad62c543cf810d1156158c2b281630f46192c3c88625089216cc3cd4067805e05fc0c0811f00ce01ba052c06f05a2135402b8055005e05fc0c0811f09560a9c09d86910832019e0338160807b015c02a803b005e05fc0c0811f00de061403c87bb0f8a1e341be82d109aa00f425582a702761754051c69108321b540b0847d00cf043458a4057807600bc0bf8181023e2c440c2830b0a32143c18a8a7d03d2076402b839511721ef202bc17f0302047c017803b062a0c2c0f48b1114fa07640c287bb0f8a00f42ea878d054e12ac03784d503061dfc188835f0a7211f438b869b027202f405f87b90f82210c122403d830a))))) (q (q (q (ReplayFast.packedGroup 6 0x17c3bf4613830a06040c185510fde01743be40fd8156190c34680fc8c1f06140c083a300f1181630786048aa306040c187fb030a060c42480590f0503fe0ec8aae81fb053407e855101fd183e0c2817f0302183c46a80590f51183e0c2817f0302017c02e878a8c1b014443c4609830a05fc31d85a30df207bc1b38397012918160c2817f0302250c464805b0f49020e04185a28bff06140c087d9137a016448f45fd8302060c3f7805b109117de5a983bf1611163e59c828d160903fe0a680fe899f133c31f457b802a044217bc2f714e509fe3a9826e827f1a3c74d410983b20a9207ac0ab150629f45488a73150a0a1c13f40ab908a2bfc055837d027e1fb457b832707fa15ec53d830b060602ec07a83e508d2005c14b830d0b1e2bd207ac0ab06fa04fc2bd8a7b01ea042209fc13f15ea02ac1be818503020e8c03c8a7b0b1f0e0c57c413f81560df44228aff0fda211457f858f027d02ae055830b062a2be40f485230a362bba1dfc0b90bed04360e981ca81eb004455d40ab81ea02ac57a40f5821a0d7c1d18185030204b40d887f300922bb454d85ff06c61be43268a9b0a0e05fc0c0851915fa0ed40fb895511fe03d40e7412d874600ec02481b0821b04b42fe810c825b17f400f8af3030a05fc302801708d20d941df86f9050e193457681cb009e04b2302c18502fe0c2c1818281052a39f402786368bfb17f453d4603852e005a300c345104117fe1d08afc8b1f05fc0c080530b1e04722fec1d915f117de0bf81810bed17ee05c84910b5517de24880530239091e1188b26846f0c440bf830b0306091c5798b4b163e2b3411b80c88be72bb42128b188bdb18cc01945e1802a295a2efc41509b116ae0bf81810b55177600981d30401176e5848ad102522a122c1c79b0f86017c3ed4339830a05fc0c085830672176c4d7805911f9176e03e808112fd171e234836506ce0e5c2c1458f892212542c745bf868a136218dc30b0606123c00b82950b7e0c6a2e2c04f0635170e118871a88fb11a43778a73152e11f455c45bf86160c0c02982948b6b295c0058a748b5f3a242d6c00f10691196232815086e7044432384690d8e0dcc00b44658802119209fc13f02a1169623481108b2b20d4113458f82a205fc0c0830b060615fc14b8053023504fe09f853908c9054628381508b0b00340088a4e8b0706140bf85830b0a163c02f87a501061eda2c7c18502fe06043c780830f1516160bf818100ba01fc02d88c88b07153c02d85828a9f06140c087bf00be1e5a1d1c5af0b1e0e8c283818503020c2c28c831506060ec42da81fd0b2a000c00281bb0b3e16942c2854f03d215ac0398531112e16b432d4595862a0c0c28385190b5e0ec42da81fd0b2916d60c2817f06160c5400f8887012116be2c785af0b6710cc3b545af87461194011830b062a07a420181188b4b15d42b9857e8b1f169400f83a306220c0c2c745ab809e04722d4c41f084a2dd22d3ca6301b22b5a2c5ca9b0b16294a2d2c303062a07f4181831104b20e8c2cfc1bb034d165638683a28b1f096443d458b8e422a5a2b2c58b16a215945ac458b873e0e945b345898196155a2c2c561063615fa2c1c17f030223fc03e88d68aff141c185850f06060a5c24b801688cb141c185850f0606119218dc17f03020c2c18180b911460c6a2b1c0070a0e143c02585628a9f147c00280030a0e05fc0c0830b0a1e0c540f4854f0bda12622bdc1850302001c0394565873a0e8455245638932153a2b0c5070a1e12742ac4465852a11922aec41f02210bde5418a7b14fa0a1c17b4559802e0c2c18182968aab141c0c2817f0a32007c2a9c3b1012115462348281002d043657e810d1535153e28a850702fe0c2c28c8303002e04f414a454b852a005a2a2c4c10825150e273843a816f086c05b453f851a0a246b3453d8096013424e447b8a7a362423d8e248a7b14f471884791b1514f623a84731b2514ae026800886430ff4190452987e615d412c44c5898a104a293c21f0e8a078a0b0c2d902c1145e00881768a270a1c416826a8a1b0a1c35b86c704d605b60c58226829f0ffc0a740c9819205b211cc2391aee35b42398d6a847308e423c84771b9913fe06c8d3e879b0f3410944fd887a10ec22b833e89f315c400284d107ed13d62b883f889e708943608e6b0145135e06c800d018913562b8840d07ed12e625c845509be03ba269c59509a61642268c4d10649134e1618240813f22a404f837a890312041c5811306f51346193848107f10d461a887550a5d133e20d866e878f012c1e344cd87ae084a13ac01b04e9132e006850c82b314e40ac404580360112186c053061909ee029827a8297021c234828102960492264c3d7105112f629c813e82e307040b8414780a2051a186c539061909ee29c827a896f070429a44b38b4a0d142df85348963066c0ce81b703bd12be12b81fb035912ae239839d0781087629a821d0ad50b4608482d0895310742c244a58ada1a4a250c56d0b9216421c0c56d1d0e195411383810bbd127e127886688fb0a2c74d447b88ee38aa238c4210221064674e819088df386c29c8e04847708ec2f0446b88d23a6a0b1c37d02c50dc6127842106e1110e0fb844288cf036406a44658932005a0b1c4750e76058a229c7070cd911460fb81ce889f0a2445d444d8ab2) (q (ReplayFast.packedGroup 6 0x25e2c280ab02ee3c2c04680d901a6020c0888b62810718ec37c808306cd00ee2c2863b0df20e8c0008017092602545b18a890076171a04ac585022102362c2811114c901e62c281850302023404a8b510c761be41b2837d074601e4542838316a9025618583030c06025456b8aeb152e0e8c04b8a75018e07bc56685850531031e2c28e830b8d025e283850f018d02561d18183030a198c000857f017202ac283850f012a2aa42d38059012e2a1c063c53d0361025e0c181850cc6298c05585a70b0a02743c381770866041432e86d10069016600085150a0e06140bf81810a32060c09e88010f12213c02c8a86812b0c2c18186030156161431d86f90746025406c857f074616140c2863b0df206041b2836706fa0e5c03c8097030a06040c187ff0f0e213418b805914e5025e21981050be902560c181850cc606041b2837d00f2293c1c18a68811b000402785550afe00847528001009e06140bf8021012202e42d58433020a0cd419240338b0a044455640318b0a044456d40018a0e0c2c28783030002105c00080330b0a06140c0830b06061a540188b9916322a5431f84f715ce0a6c00b828d08d500c6018812d0302061434a808d150a1614055863f09ee00045b08507060600cc310830b0a1e060c2ed8ad10c162d542918b2107ce297c06c8805100617642eb8e9a811b02ac0188181030a1a5400085070b0a0c2c2878303084a13641a2829b002e11a424d88210dee023418885150066141c287800106060c2c14d8017093620842e984690b0a2bac5ca8e810a4a0fc42c7408d8002143c185860b126e141c18180330002188428a812d087e16140c081291d02249c2ec8924806300040a88033025a2c242f9858509b20d14410808d162d00060188033025a2c2405580010b0a0c6c58682950c860d1474a873f043d00c60008033025a161405580310636031c5ba8b5f083e025c35b85e70302061434a8a9502fe02540f788ad1705031e019800100620c6c02880ab030a16140bf80c70b52155c1cb8876818f04b4000831b01562d4c2108b530302061434a8a850b0a025c08886b708d2005c14080bf855a2d52018c0330a2a141c096843f000206040c28695018e03e40ed80ab029a06040c2869506be16140bf81830c76109407e87090aae136406b881b072e09340188107025202fc1f18108820f05fc0c287ad0306206c1858315026607a44a340f98302061400086950066041a063c0ab000200cc28a8507025a10fc2c28aa5156e10940bb86430aae39ac74a839700622ab41f183fd0156109438e40318a7213ec247800706f50006019812d0b0a02ac000860f06fa07b411b8031154a2aa455b8aaf084a18ec26c81550dd60d1455688210a42031a018c12d0066161431d86f900622dac5af839f06c500c62c280ab025a08dc0bb8f0b0c8e1b1c07e863b0df21bac2838519076600cc28a843f00622d441b280f9108e2cfa018c0ab0b0a06140bf81830542109405181eb08820c5c1a2803114c6006c0204237825a00cc0558b1916122c2c54f84250e6507b602483a30361000609680330b0a02ac0008b1916122c2c2128557073a2c52083c585152a2adc573812901f9000609681ed0b0a02ac17b86430ce605dc73586470d8e0c4428a8033020e10342e983fd0a0e10fc18183a30002028c1a283f104b202ac41c823680032a540008b90818f02ac2128b6906322ad2000c58515ce00040638b330456067217bc10703da10341fe812d150a2d741d1812d15a2161428d8001164107b608383fd025a00cc2c280ab05ee2d7c5a98b0916a210840f642f7806602ac2d485070a1e126400b82810b0a191c0bb86430d6e39ac74a82f707c616140c2817f0aae0e5c18c8aad106e025217bc3e316c5041e01985150a0e04b421f8107041e02ac0c2818105ee2d7c5a98b0916a22a1421084750df61f8402d892285ef02ac01985850b521d3a14ac585015616a426c420f8aee0fca0edc12d0b0a2c242ed80fd1549041e01985150a0e04b421f850f020e126428c839507d904b618583030a960c0c019831104b204b4071820f10c504b628c812d0976202a096c30300660c4412c812d10c5069620f8826826b07bc2d14109862206140c0830b062a0c0c5b186950ecd03d61ce8618812f1614323403388ca15d428f8585030a0604185831506060a5400b80330d2a0db41b781e90c1a06940fe80f506722a7c5578109154500ce1858303052a005c23485850156141c0bf851903060e8c2f080970c1e06c4096804906fa000c0d483b5035e18ec0bb86f90cba0d945548a630b4e04d401941a588661d6a04bc46506160c0c14a80170aea147c2b0851909760fb42f583a30b0a141c1888323064e1fb404b82450b7a19d40ce852d069a0ec40d28003035207bc31f86b303b629f44568b1083b7161431f85a30d660a1c0e58a83163e076c5a141a58a320c2c1818295002e12ec1d184690b0a00242aa81a505ee18fc19c86b3153e2a8455782f315450fb61f683268bc3006c45e4417893a105a2c2c6290b0a21d400188bd0c5218ac2f08a5c8c5718a4188830b062a0c0c007800d0fe118a62c28181030a1a541d1851a8b6b0e841b145858b0a16d40088013158d16d62c28a7f002a29d22c2c3e70b0a16d2064c2350191189e0e980608c2f1544309805b00bf) (ReplayFast.packedGroup 6 0x191c35b805b00ba017c00080ab06160c0c14b827b0a720e5c77b866b055a2e0a02fc001077e1614018863f09ee016c00c818502fe06040c18017023611a41298495007600cc23e8a65010202743c0405d8a0e0ca428a8001077e10e40558311030a05fc185830303060f9c00d8041068a090402e8559052e11a40b5803b0066091c56d405d80020efc055827b0a720e5c77b808c8063006428c850f072a161432386b702fe0604000803108d2047c140805b017e016c0c2817f025e161432386b7039a03fc2c286470d6e168c0e681f703b22df202dc0010b0a05fc0c0805b150e01740188a8508d2038403c405d8002016c54380ab00ba2a242c285150a0e05fc0c081830652107c21c86470d8e017c24a811f15060a040a28373044e29d406188a680bf017454480ab083e16142d2855880b700641be80010b0a017c027805a80bf00042c2818502fe060402f8031150a11a408f811d050200142d180e303de18d202fc0ab00ba2a2400c837d000216140bf8181083e18ec22086f914e60d9423480970239017600083bf150e00641be85850b8a016e539863b0df20d8c1d08a90807702ac20f8094806702ac5a0841f0105006600c806b007629cc01980c104b6294a019caa50b0a02ac28a8507155a10e420f863b0df2016c06b84690065016e0c083a31552031c02f836500ba016c479403b80d600642c280ab00fe2a14066803b1512107c0648441150d00ee5428a45000216140558507030a05fc0c0851903060efc1d98a8714ea0e7c01d86470c7611a435b86f9023e0d8c14085a3039a01f43c287970196037415883bd09450336035807f150a291400c800101e616140558507030a05fc0ba81810a32060c06683bf07460ecc5438a75073e25fc4a2803b0f56235c31f82030562129c20d813b010e205c13081f301b60bea066c06b00fe2a1400c80ab0a2a141c0bf8519151210e420f80c907662a1c1cf8982819301ac54280ab083e16142d280d680ff01ac00c80010a2a141c185831501920efc06b843908d207a403f40cb8b0a02ac065863b0dd60cb203fc0310b0a02ac302805f00fe162406640c98a0e14641d183b30aca032202fc0ab0c0a017c06581850302160a071c58502fe06040008329006211a4070c11f0502038a035c0e1065200c4234817f0302000408f82810b0a01ac071c5a303ee2a42035c329006211a40bf81810002047c140858500d6168a02fc1850306154402f861280d70384194803108d2035c1d181ef0672006403540e1865200c423480d703060614331801914e6294c06380c11559035e000830d0ab1031e2c286470d8e1adc523817f03020004234811f050203cc0ba8aa9074611b430285a3039a07fc16c816103ae2a8c20c86ab044e097411440c1800202ac0c28183077e0e8c54b80d90c2d00660008585030a05fc0c0804f0032047c08e8281000a04d404740978002013c0c2817f000a02441cb85850b4202aa00cc09708d200c406080c700320a042c280d70c122a1a06bc03101820a041d181850306185c05585850c12169a066c55100ba17f2064c1810bfe153c02e805b11e1031e28380970a3211a401883290002013c0c2817f0aa503061948001009e141c0c2817f0302146408d80050aa5025e000804f0b0a02ac28a850f0bf60c3443c83970ab211a41b780310c760c9c19186eb08260d1415b808d8b520cb2040c001017202ac56d80d914c901e60c281810d2a038c5394031806201e459f85850c7600c403c870915a2025c5a886f9082a030404680c716a60ffc04040c795a20004055831102fe0c2c181818301720fdc26a857516ba091412c80c8811b00c403c8ad10b0a190c339808d082a000412f83e516ba2d4c05c84d4818300c403c8ad10b0a190c339808d07fa097c1f28b5d081a2d4a04bc03100f2000407985f707ca0ff401880790156000407985f708422d7c046858502fe060c56883ff16ba025c38d80cf103a0adc1b68326812f00c403c80ab000203cc2fb842116be0ffc5ae856d07fa02340c081830456030c118859710022c8424a819d01c20c9a046c03100f2000407985850156033459f808d0bee18ec38d870907ca0304568408d806201e40558b3f019a16145a8863b0c8e2b4438486f90d8e0d84040cb5d1dae0c9c3f683fd07ca2d4a01dc5851d0600ea03cc079082a000c75240798102105403c4081874600040c281810a32143c1a687f301e101e67528001030210540bf8005023a0d3419e8369064500ee1b38a868063000401d83bf030a02ac0c180790cc60234040809701b200c204bc5850e3e02aa041c58502222d02040c249000200ec1df807901c600cc0c181850cc602340c086950b0a02ac0888a89013a22840d7808101b217b2040c03b00020efc0184079807600041df8080807701e40008585030a05fc0c0803b009e228c31d86f901020084048839702220d9c5b140818b0a04445a9403b80f200ec01880010b0a02ac425849315a210cc00b8acd15ce0a0432380598d8e211a01dc0790b0a00ec5a88aa50c761be42b28366807700042c280ab030a060c331803b0b162a8c088824f155a2adc219884a8077060c0c286630746000402c8281002e00ec2498563036101662c2863b0df200040c2817f012e02e4249805901060d9c2d180810f5d016605585a700b1))) (q (q (ReplayFast.packedGroup 6 0x14d426680ac87b335ec6cd824f1a410f466b58395049235ec6ca840d017e06ac0df8d21049e366c1e7c2c304820fea1e4cd990a42365a1cac5251b31035e01180d6842706a410980ac856710343f6832506fa0d14159409f8aee0e5420684070a72027c15e41b1879206c21e5c01504620a242ca43c780260f0e1188594877f074c4324169831a063c0b443bd89da18721dbc1d503a631121d9c52306fd0ec623984791af90e9e2928d8287470e7431e438f8a46386a1bfc37f05120a1c6d4437f9c360a346bf43798ed603ac1b9c415072e14121b7c40f1d450da605c877311310d9e145822686c30d5c18f42fb874e0bea096c4c10259017e02f820e86ab09240b84353880e0b9a1a5c34b050e0a34700434b9af20a246c9434981ba0afe15f81e8868f04a413d4343881a15c41f943418b76094a10cc2190a6d07b622a81ec83e710bc214820903e60d2419141f3885e10a410481f3064d0ce619c8c5b03a6376219cc1d903aa30ca19bc0450c6101a6034852a866b0a24089432d863600e209ac40d0fda0c6c09a83248637102c38543198e9619ec233431786920c9213cc2790e8d094e1a6821c8157094c3f680ab104108261c5820883bb01440ee431583de12fa188c8af047e0d02185c0110026002c5d642e7890e0b9a164c1d903a6379211fc353007102760da81b7013a08fc01942af8ade181c2c942ab864a151419141ff8332066c0e8822b02d1060626a8203082a0602036c06d059107860278098831314740df85cd0b720b8429a816788ae10e2097c1bf0b9a14c40b384cd07e104860ff82ab031204ba040c3a103ee3ad2034c005000e0e347518631010201a415781e106920eb41d5842d00710206002808106de0482184c3a50a8d0c0e0038ea30c6222440aec15d08ba0bee1d7803885af102421583f2820f001416b8007067e041c03c803910ba0dd217bc1d900c10b5e1a582d685eb11d423b8e0a857307dc1a3411f8572047a178c3ff05d50bbe31d86430e361c2433982f485d7174433984d6843b087429742e788fe00e2037c5c905c616e4175806e828b118c0a240178a06005a121c4dd04850b8e2b683e0858717242b6859105860fea170c5b909d216da111c28704450b7600280d683bf0c8c0ef80e70b92140c10e40b1845202c216dc5231a05045e08b812a84230f5410842d98a42374a078c28701e2073a142c28503a6075460642d39bc6373c1ce8dc285770a1c2d142b18a462eca087c2331bfa043c6d8428f86120a3a119c2b1046208cc67d42b186fe3352154ce0d0a4636d2150c5231a8d0a6e323850c8533109c325402585c2009214bc2ef0049081610283c30ad10a5626f843f0a121272148c25704aa00ca11dc23b108d0a1660381d9191d09ee053828d01e109c612d876906b6220c16581c500da098e13b804684c3008c0d4425d891a04aa015c34d0a5e117c01540d7869a035a123c4a107f60c9c161824684a7001c00042519a7634bc11a8cb8849b03740cb4247898e182a121c2dd0c2908de02d848b022908a62818511087108562f482f084130e1c01c4203881a13d204ac051012907ce21781ed881600e208ec8610172047418641eb87960f6404841df864a039c1e9808283bb0e9c1bb40d78682035c19f41db8682150c19f41d787a601c20d8c4c1007106161d680ea830710741f1418188d20b4a0bfc01f095d05d600f83ba82d70e7c1f54169851220ba0b3c1b704aa069a0b1c6e91cf61b6a090c3430ec204820b0c4630ba5057e43e8769055e0d5422a84c109ce02a401c415987fa058a0aac41f01a900661ad80190ed105260ce8199045606bc26b8745099501663828058823b12441c683870716014c2038039023a13ac2778336823b049408e82bb0291054e3ae83a509e104de08e8137024505464298dd6829b19ac21286e70cb20b6a079c53901e50516288845911160eda09ec231046a35ca09dc5231b1904e62918da481cb178c072413785c605ca09ac3d1007104ce0998dc303b230ba099c1d503a63142097c66109860772060c023035222840cd819905ce0302096c4070071048675180b1025502fe20680be816f0f3c05b411384c6211a084c473051216741f287030d661d7c22681ce820f10d41a14105850a1374143828902be05a430a40ff8516165207ec5231ab903e60e98013108103ce241837881e31adc347810081df03bc11882a881df33ac1198d1281c7038c62582871855038e1468289184903860ea8da481bb0c24187824481b70d5c19140d789ce0c8c1e48070819b003c31d40cb84921fd2000c571081a0002064cd970a4635aa000c00107ed031e193832506fa2232000c00109a10306000838e813f000404f40bf800213e2058c001097102ae0008480813b0004258409780020f1a04ac00102b102360008152810700044594081800204e203fc00103bd01f600080b080f3000409b402580020092038c001052101ae000825080bf0004121405d8002085202dc001041101160008112807700040904039800203ba019c001007100c61a48387064500660b8804504e220ea00bc04f02ce217a000c0010302061400b869500960e8c03840178002005c029850f003214641ca40178a1e006428c8395006200041df805b0502005c2348495006600ec1448b7880b71614018863b0dd6) (ReplayFast.packedGroup 6 0x82a220c7070b0110e60c6829a886b1ba473d832e88671c1c29344318c761bac37c8407065f0e7442c86d3065d10b60278e6e8857107c3fe44278a4a306a20cc5231c4d105e2918e3688170a6c03544078a4638521f9cbb11ce2304a14ac01305290f9e29185251c2d0f7629185251cb5090e3bb824287a3148c67b43b18a46344215ac39d056a1b4c2a34387802a0b6a0c7c3450bbd06360c6818f0a250bf600782fc82b3096c0ac876886f30e646fc43778c761bac37c86da86e7148c70242d588ea0b521a8c5230a4a393a181c5230a4a32ca17ec52317f90bc62928ca8808b15dc2478539000e03ec022837a85cb0d64318409f9bba14846ec4045813e0e2c192804507e5015e29c8056857b148c6a74135826a0af2151c00d19c10a3e61b801119b9071e1858b9b001a303a079cc2f00223352046c04d0a7203cc1bb837b09160232079c04d075e0bec04680f2816b0a7c14780b48087148c7284041808601040e3883a852b005460842778a463272138c52318c507b62918c44813f15dc1c384c1091e07b4003809e84d3148c68541ed891e080c27d81ed09d20af2123c7090dd6060e40987450305090629c803a8453003c2918ba083bb0e340ee8302844314942918e34837f004c0aec52318a1015e0ae803b8c620e34448803b00ad057602686311d462244054815c8363148c71941a58a4637e209ec523194d04e62918e2c815702ac1a141358c4a0bf41728220825f06c421f805e81cb148c70640a5802a3ada038c56d00e101ae023806b014a039406b812f026a04e400c827d08e604ec255855d001e2f22038c5c900e104e66968d1f08e604e400c8bb68273003c1fc863d003e0e7c6384135803209f41448135178a1d4c36382270462331a09ac289048e04e42d78394825f035c02380e5014a04bc1e88d871af212ac6c0412f81ca02940358d7d048e0e9a072c0a500d6011c072812f00320e5400785231b1a34940d28da2825f05f413b40e580d6029412082708193017c2188134814b01ac0238d1b1ace02946bb80c91ada08e40728d69025e09a45de412f81ca35a4114812e81cb12ac6b840c99aee0a2400c8247177a330c09e87050545029668d804700d602946b680c91ad2107c38c8d70819301ac68d8d67014a35b400c817d177a330c6b9813d05e102966b780e506a101ae023806b005203246ba8d851b5e34ac0df83dd014a0a5421e8d91083e0ec214ac02307f22f34134c34f10fa0dcc2b341bf9b0a36bc6cf840705120fe42d780bf1b590326035804701920f7405281bf04d210f41bc802900320a5420e83e707630a242398a0686f300641d8426980d603240238269004600643b58379082a0f9e6968cd110122f3a134c02306f2361a0dfc3dd1ace35dc29f8239093e346a064c0d700d6102c00c841704d206fc2928d29049e032214ac3e70b5a2f02134cda11a462f14127800f089d06fe2b8840d10420a541a28419051209a429681bf09a510666c98d2d0832334220bcd7d1af234745df8425001e0e9c2df88208817359c6bb853f1a3600645de80591985101e00c8bcc87f30a241fc43b187ba361c5df83b11af2003c190c41d02210c661be832084530034661419f803e39b2096c6870da63aa2064cd8f179634a441e8ccc80d7011c035819f063204b420b80150192148c4198d8c833f0c64023806b0452008c0af819f049e105c0ad854d178d01ae023806b080e102c2068325068a08a418c812d033e105c20cc23104f1102e20582770259105e1cc8cc8881709dc6ba419f87323492035c06b008e36441cc8d8c80d7011c011840b0046067c16e80eb00d61fe4206802a8817367c0ad8d9c880f367c1cc8d9c845308a46c241f9803e07e43e5412f8c7a04bc08843f9801e0faa1fbc28907d7113c37e85a284cf05c413384be87cf347c1a58846852b0fe414a83f687c7093c38d43e1802a191a16bc56d0a3e19d430d85e50106164210ac57505ae172c10a43d18a463492123c40d048d090613b80e58ae6172420682c309420fec12080e504da16da1e6c23104490ad631d82b486330c646ba43c986fa096a1e2c41d0ff90e562918bc684fb148c6d4402b913a3a4c015827c86e30e7434243518a4235ca18cc5231b4d09de292813884e3148c6ce4261882a39e2035c31700d508a61cc8d7e825b0e646b740c98732368a023c3c9019206ec0968d9b0452362406480470376066c690822b1af609e43a28370845303240d9c1bb018101c62dc82e10452059c038417d8b9215b4011876b03660d4414e8435037a05f404182c2805f0c6401741b3804603ac13083cd113905f6148803302fa218a097c397036504b606480ad833202b42e4805b899214d2023c0471b2a04bc098805b0791011e1ca812d1b2a0b2c3b48277008d04b66bd8d9b072a035c6c48bc31a42093c2128cc508ce3c2c0dd86c1103d011e0e2825b06b609c408a812d07aa011a1cacd6b1b2a0f140978131072a016e1a188210fda0b8c271805a878b35ac6bd8d9b072a035c6c48d95104233141a282311a4209e612784f2825f0f8413c80c9037604bc1e2819a84f303241f08d9b07a2035c6c481bb03363484115827907e20d142798d7a87c303246ca83d9817e0eea1e8c3d107b235ec0dd819b0a9234841278d9b025e09121ecc3d104920f640dd859f0b92)) (q (ReplayFast.packedGroup 6 0x1bc00c832a81bf007c08c8016819715d431e80df0aad0166006842a809b01340148059019600640358287073a10d403786b70d8e0c2c13581cf03ea0acc0748ac51592337c1138521045e0482074c00d02f22f72065c059009a006405c80cb01d231a40b58cda81d30ad41a0800d02d62f62065c01f1cda071c1ce863d0aae1b8423484151d820fdc69f857d1be5016602680291a66016400c8bd50196322c15c806b1daa0f8c0a88556819702340238cd7001a17442a38e87068a05e44108dd2811b007c0744059874a322c046801f072e34cc0748047050e032c618804919ae00342e8805905763a1c6ea81ef02f205fc13280991ba606b40b784eb09ca103429440cb850e00bc6e740ab8016133a04fc41f0e31023600c8bd4809b013404f804d005202340148dcf065202aa046c2d902d6201c42b81ef073a007c0d68249086a0234363825104490136014804d1b9a0e7400c8bd719b20034037c5470da61c52026c04d00520ca40378dcf01570b4c69b808d883e082a037c0190ade147c0378399073a023419481890b92077c1e7835707fa0b5c20a808a811b2f7c670800d085634f2037c56f17aa01bc618808d06b217240ef834506ae0b5c20a872706620e4c18e86e700720fec74381c305c102365ea8dd5083a115c66b406f83b221bc00586b70d8e1d2c31d875d115a1bac64581ef003e06b40d48249037a08940ab822b1baa12943038290809b00a429d8019009a027c0268edb00de373c2558d3680df0b642558750809b0adc026806f1b9a377c1ce814d1a6901be026806f17aa0dc45ef406f80de37541ce8473054618f2037c289083a044c1b88d32809b375c6f08df317c20e7420e8557001a338a014c0291b72378c026806f1bda14e424780ab049501d600c8bda80df0a24026824b081a3a8c147404d849612f400c8ded05122f6c0178c370c620d1475183fd00de376a017c881055900a60aa804d0052006425e8de9005e103405f8ea319b6071c61a873d0d6e032a017c01917b212f46f48dd900ea30d4005886f0d6e1b1c0464029809a055400c84bd005200bc751863106ae020c03a8de117ae336400683e3191a116c12e80ba80eb18c41a28ea307fa01be153838d097a1c9c20a841d1a7a15b42e4806f05be04aa017c155009a00a41ac84bd03ce00bc00c807503b215e40e38143166e2cec6718be110de18ec42d86b70d8e1d2c37581ef03ea07dc0f882ad192a0a0c00f81ad0dfe09247698225045a1a943ac81571be617042e484ff10a1055e20e85410665050e144844e80eb2f5c4408074805f00645cd8c33097a30f41948c0f005e01c41248c1f0fea107c0ab402f981e2e6c6198c3b083a00bc60f40cb8512032c0e74029897a006420680bf08be0c5c75180290286071c0f3829f03b209bc143826b11da1adc094886f175909be6bb826f17790a7e61e8c230576032e32181ef1d0e032c0d640759866378414482ac809b055402680751bb20a7c61a8ea30c620ff41a282a71a6d0a7e6f2801917b2002c43786430d6e1b1c74a808d1bd214e477b8de70f92336a046c2890fea0f8c0e78249191e07bc00f81ac80eb01340aa801900ea14e477b829f05ca023401d429f8a4230e46ee8bdd1bde02d600583c480eb006423285210c620d1475183fd1bba0a9c69d404d82aa01346f28cdb00ea1b1c00c870517b101d611a8179044e35bc144811d1bd101360aa801907121194026838d05ca0fb418d86311d460d5c1a9832d053e04ac2738369016a01d2232c521187237c45ee826f83b20a24437826e87db0e3422d83ed06460c6c751812b08ba0bea017c24f005d0d6628883590b9e08720aacdb702aa0e343188ea3068a0ff42908dbb0fda36d41538d2e82ab00645e88cd31b6e079c61681d90a4236ec25e8dbd08ca36d428b885b1e1607bc0fb8c87003e06b41248d2f01b20552232c5d5185a334c206845f062e00a429f8d67028604a4476428f986e0a3c2274463871a3a8c20880ae88bf02e4248820288af00343fe4455851a12a212ec3af04b9113e32381d904dd07261d281c8888f0e942ad442f88ee0c82207cde3049714846f5409b8136092a1eac1d3105d0c6620a83970c761dd437c831906c505960278164875307dc07c414b888e0e840fb814b08a10e0673d850c8673075419c8e6d195908a63a9850c817b0d3c00e840f017a0f54114431187021bd2010c5b3004100ae1b98db280432064015802106220ea422780ea885307440a4416584b2059409243a980420ea2089c611022505860b0853081ff08c407f4409850e108a1f4cdb31916375c1f1c28908450f4e66080151a7d00461e9800d00222e721e9cbaf00163042195c32b175e003c669432b802a0caa114c0b3061e086c41d80f6838f071c185822887170e8415c434186822e9400a8ba28683003c0068c68867b14ec28f402b903200aa0ebcd470a42352a015c5b3069a075c1a0802b10160cf41e9844e862314242808429062107ce11883e283af07cc0eb43418a220d020c4c255031108562048214828b14040a2436989220da218bc38b064d02c61f480b083af16cc18b802b085e075a18bc0bf062d075e1a681d71015113e01582530ff20c3c2e9444d849e0efa1dac5231ab10c5e75280eb081a10bc18b83b487530ea43b0432b801a2f42105c32b07fa) (ReplayFast.packedGroup 6 0x2606b800901d2116c004801f0082005c2cd804900d611ec1a58091009a33fc6728ad3159e1434371868f1cf61c1c08081030c320f7c05084b509b60ee4222829907f2033c1df83f2809b013470082310a26074c086409199e602446fa404988b600240208017003e012467f8ce505120fe41338bb08093007c02481ad03de03dc07c812081ef007c0d581af035a07bc00a8e01046203dc086c19f18ad03de0e9819102190126124804901ee044c090c19f003e30fc1fc842d173d044e00f83bf0a4a37f4084842d17c504262e88e950166028207bc0150b863802024ce2b1bea0efc024404180120104074ccf51b8238c46fb8231051220bc0e9819f189d019e2918e388093067c626404188b60024024804119f233f46728cf30c220a24239823b19790106024845b0012005c020806b08f6013607b8091033e30fa020c45b0012005c00a8049008237d46ff847308e23502020c2310512089c36186b3106e0102024c00919fe380471f801917f21b7c6a8400988b60134037806b0012019c0248d011a1a33a41c080f48093007c00a804908f203a41d18e0e81d300541fb40499c0608c40cf80490a25013622d806f009a00a403580e9021210e40898ced095632ea089c01505a211241ce8d488213007c0848ce70a1a14943838d05016619b2084c47701ee0244076c19f188103a6076843919e210e400a80e91c4103b67058d0901230f84286404d88b601bc026806b0012019c134801f00f6005432386b70672029a033cd0f002a191c2868e128093074c62c400988b601bc6b682391bc20a3466c801f0012012475c8c32809b116c037802900ce01340358475087202447118cef01ee39c46244091883a0f2437d404d808e013417a8e091c0e11547054067812201ac076832b00ce03a470f40ed803e39b40e3829a8123011c17e829b05ea0c847044041803e06b437f8091028203b40208164820f148c72940f783a60d1a03ac4bf02e207ec03a40f39b3a383462d8bff10de1432078cda718c6345473180df8252074c23b827a81a730a462280e718c9005e00b8dc48147109425980a28187058429940bd884a119a03ac07504b102ce1fe80d28133007c32f407582e2070425f807504e60d7421b4095846232fa048c01f05260782042c05101320244108837480f3067c6174045843a11640ed4017803200a403c802100722f4c6d88017008a0214644404580f2008401480171b8601146df801f00722f4c66a83991b9234c406c81770a42197401b8dc6808b025429c81dd0089026e2448dc280f3006406b8017005236c403c802917a6322401c8085810a10246b440858c76191c0bb86f90d6e3ac43ae81d103ee02a46df83a10b6a02ac042837d013630ba054c30d071a04ca03cc0291b62007c0148dc100722f4c66a8d3101b205dc36f85d10cba372433980371b8e0ffc12f403783be0d141ab8037035e084a00ecdc90732370a00bc029002e00846d88dcb00f235a400e828b04cd01e60148017017201e40108c891b9636c414484510d6a3a1c1138001046501e600b80b9085a0072034c5211b85014e3e68dc2803b00a400b80211b62372c01c8079004200e46d8801d1b95005e06b8017005233546d88dcb1b8235a40348053191211dc22181f70d6e1ad407887071d0e0f94061836680a735a466a8dc1029e371c02981591b7d014e6e08d6908ee3354231805280d300a401c80171ad236c40348409191101a60148cd51b96370400b8d6908ee014c00f8017017639b2029cc2f02660d1a020c4e1092d005e014801700a6010406b803880a7057c66a8db11b963704239828902120ff41ff8dc7064e34c41be849f06ca0c446e4404181ae005c0148db1005237046e5828908e60204644801d803e0fda00bc029002e01a40298041003a22c407940418082008c01c40699b7e335c0af800d17a9014e00f80190083071c034803999aa00345e94017802e00e41f4401d803a00c41a78069064a0c8c02080bd01660aac10d846101ed00e601480a900a6008c018834d05ba1dac07582530756051421d8039041205f4242831f098a04da054cdb11b9601e61f18c88802f00a400b8dbf05ba01ba00bc029002e14740a38dcb00f2077409040798a3a051c6d88dc119aa10b40cf8bd301be15b46e486df1a61005e03c801f0052044c00b806904ba3a8c3188db11b8234c46e183fd02ce0a240d08dc902fe188c2de82490fea1b1c38383e508d204ac05480830f99005e00f8121075a00c40af875b002e041c27e41218032048206fcdb1021e0a24099882e80f300a40cf842d003e044c03c8485091a048400f83ad006208fc19f4079833e10b400f804f02420eb419f80df00f20dd2090cdb117a60a246e1802f185d044e0c28dca81970e7406540db8722036a074c39d0891039e23b828b0951031e1fe80c681a70a741e74093884a044a03ac17104e612da02cc28904cd01361aa8287062a1a7201ac01f083e0a742e483cf07fa087c1538701068a3c2c073821d01a60f6c1034029805201346e8805901d202e403580751a7233746dc8005000e003406c85d1057605dc74381ef0cba05e46f5840d0fda0c941be8345058a1c5401a8093192103a602c804d0002103a02cc04d1bb601d469c805919b9034620f8473025901be00f80d0809b01340148db3073a)))) (q (q (ReplayFast.packedGroup 6 0x1fb42068115064a10fc11b820e803b00ac0038021003a01046ff837900690106003801d005600a429183e70406135423482611c2900760158007006a014c00e8021082e00ac01a8399005600d4029801d06be001c020806b0a1a1a3c143819f00420884010820319ee11ac628401d800e008400e4053803200ac1af8007008201ac01482290a461494600819f040614341438ba1176611a409f4035806a001c01080531b6200840d2405380a601040158029006a148c70a805d00322fa202ec35f00d603d437c80cd0051014e014838f006b00ac1af800700a602e403584390069014e015835f000e14ec01a851f0ae2014401a82890a4603bc292819f07aa3182028c5250a463982027c0291b8900d60038021006a00a4029403580560d7c01a4041811a001a015c02b000e0084292802900d100ae01580411ba6010e2918e468083001c0108051008215dc29c848f01f60dec45483af025e142409a4041800e116c05c802100820f9c01085231cc2396c71a8e5f06fe024c6ad40418052371a015c007004200ac25e804106e6001c010802b097a020c003802b097a008402080431c92340c6a9840d064a08c41a282788087001c010802b097a148c020c0291b7d00ae0158035800e15c419e402b800e004e2b8851f00a2007c20683591d46006418b82fb00260dd4042834309d60822009c36d06c20b9a003c0d7000d0026009800f173d001e00482a9001200ac0588139006a001c200804104d100d601a8439000e010c02082cd07320b1a020c0150a46390415a8e4c801301040048df90a460172020c0490012007c01bc5230442353c67b8019002a2fcc36f80d902ee38dc32e80368013002402485230082354c65f80771ab101060208d03013e3442004c02b0012001c0248033897a0882004c007009214e477b81dd097a148c2928e5f18c20064004402b805602c41a8804f005602c40cf80790066001a027c02b0162067c02780798a460064079404f833e10b400f807b0672023c0f781cb0d6e148c5ff886f18b500ae027805d07ce013c02e845b005601e403581a5080e11d41ce83c1054101e6027800708b600ac00f80791bf2056c0198dfe80f3013c02e800708b600ac2918e1500661cc470c405d805236c2027c07308b6013c035808300ba11d400f82870a1a1b8c3478103050e067c09985130d7a08c40678cbc80bb11d46e1828707de01e2027c073000e0224019822100a500ce027801f056e05fc0fc829d0b9200cc02e82af0582048c2f580908113001c22d80730106007400f819f085a06fc099808f03de072c35786b50d4e3a1c044809599ee0e6467e408984621ce41e64083883236fa039c45b005201bc21c806a806b001c25e8350801302d4600400780120b7400480bb006a01cc00380e480ef005415a4007806a01cc0038077003e0a240b483ea80ef38c46878e43002a18fc0bb86f31cd60cbc72c400780e6002401a801f000e041c07285231a1603e462d4073816200d601a82dd0011010600a842a806b01cc02080350092007c03b8df519ca3504239801508e237fc04180150212174406c8dfd021e19cc1ff80c4810700645f140778512106423982bd093e01dc118810f19fa14ec15b4077844e3a6436383fd1cf620aa039c041006a012400f807300ee107c1b98473095615ec67640779a8635241b8839d0a4a35342ce80b31a9501ce01a80730512034416d8231044e1b043638e6b086501ce14480730a4632fa039c0150785010602480411c02354467f82310a4a38f400c8bf90dbe0bac05b8e3e808300d402480730082027c07e40739aaa35941e982b480e3004c00a8c18806b01c401a80490012007c75183fd012a001c039834b1af237e433681d5106101ce31883451d460ff429182a71a8d001e3188ea308ba0e34003825d01061314209807700e6142c2428217012e0794044811e812b002401a8ea307fa01c4024801f01a6025409d8221010709743188ea308ba001c208808305f6045c0f540959d460ff40698095051218c41a28ea307fa149415385230131034e229850c813318c4751845d07fa369465f841104620bec74c84690255025612e8631068a3a8c1fe8525054e148c6ad8357010501c60248067006a18c41a28ea307fa012415385231abd00d607b8035009201c40f685231afe037c675407181ee00d4024809500e205742918c29184211dc220850c80e30a241df85b10a4a092435b852310de00640388c00812b02540ae810d0a46034c078409585120f5411883d105120f5411883b10a46332407380f0806b026407b8009009202540ae80070a4a040420f87270a46305c63082b706d600d400c80d9174104062918c20812b02540d283bf0a4a092429180711c690256009842b05420a241ea8523012903f62918e5c81f30a241e340998012001c04c80f70092079c07e810d04e210f407c8611020104362918c5e8203271c0ea83b7066a308207ec0130202105c21580fc8203074c009843d01f2271c30883b5085611346fd40f9883a108415e4099877a026430f40f7809203dc2918c6481ef004c2918e390856357a074c2890b6102de1fe804c816300a46e0408f803e06b40bd82e9011d024602680b105c5023e027801f03c2023c05b81a8809b05fc00f81f9053a0b0c01940498052005a020c5231c95) (q (ReplayFast.packedGroup 6 0x166187830703d21662029c403000d00ee00685d102ee00ec17c404f8a92013a028c1b50499013e00f819b03fa0bfc122404d8002146c0dd819b0a920d2406e824501b615ac025c5ef0a61000600080bf077610340268016806707dc01940098246002408d40458a22174c1f84001808a0004025819b0a92091406e82ff04da07f42cf404b87b20002022c1bb0001010e1dd8000808308f404e802e807719cc32e84288073071444182cb06b61da41a482bf0b1a086201bc1c511060b2c1ad825b0ed201b413140358a4233da019c3a1015500c6321863f05123a1c35986dc805f01fc0cc402980b614c2011c5211c1900766fc85211bf9004e0098000802f0074000401580fa0002003c0070001003e0148021002d00262728172800b0e7c20e80c7011500060028029003200240008277000a00c400a800f004600ba018c0150002003c017845f06e500be000800501ca148c70a83a50b42351a00ac3e7000300540008523000a0ad4658401580020054007802f0a46117c655402f8002005400285231956148c25e8cad196a0a242ee8c0d0c623a8c1a283fd054e31ea011c0b90301000600a8023001e02e40004023800a0ddc00280150046148c01982891ca612f472040238072148c01982891cba12f4722401586061494002801506ee010a00ac00f002a1494011811d0a46398463080ef05120f5200ac30306a200140078015005e149432386c70a46398414486e51a2500be01c830d06fa189c292830d071a319a00ac525006d003e007832b001e005403583a7190212f46c083b3084500560078005002a00bc01d8c98805f003c00a802f006a18fc3598031050a029c25e8ca0806b326c31d8709097a3284146866d0bba0ff47518c08802b00bc0078005002a00d431d86f9065201042fc8e070e9a0d8a01ac015000a00bc0078031008212f401a4015800a003c00a80451c0e0b5470740458c8e1adc0fb833b00950056017800f000a191c35b84bd0a46013c00a80451c4210bc70f404f86be0adc23784431c29005600a8e0e8097381416a8e0c802b191c35b835f03ee110c1d4833b08de0052022c1771d6218ec37586470e6a1adc1d281f70612110c3ae844703920cec2af80870486081201dc2b5193d00be00783e6802b00ec621400f805e00540078394805f063400ac02f05360052017c40b05360114323802f051212f413e40458536149431f86b31b5603843ae40418c020c2201cc1771d6218ec39b86eb074a07dc21181c90b42157c0828086806f148c60040158a463212004c015001e0ac2002c009000a035c01b8db100b2372a01bc00901ae36c40028dcb191200e41f1804e8013035c0d280d7027a0064004402f8d6e1b1c113818b03990026017800901ae00142918e3919ee148c5f9800f01fe01ac05c8001044100be00c80d7001200140178037008233d429185251762003c23986470c7618f408886b70e121be41cd80a106ca111425684050e1e1b6407483848083001406b802f19fd00de7158bef001e0a24019c64704021b1c0b6402f8796019a004c009006600bc018c40d1d4500be00c800901ae0014033802f19ee2ec414481d504fd00be1c6832702720ff411880150a460bbc6a74023871a12441b4831b066e04aa004c0190046035c14485dd00120f8c629402381ae019c002c02f000a36c40108db50046057c0188db3069a1dac075832b063100be00280d70349001606b802f000a32246e2809b1b7d001606b813d005e035c0208005006e02e47178cf5002a0c14716403780d60a1c01b81b10716114465e86b70d6a08c43a98e870a46088c1aa8bf2806f38a422880a519e5001600280368083035c0208033000204e2020c019008200bc06b804500a201ac0258053002a003c5d840538c8e18fc35b841b0de6052c0d84051850e11d404081b0808b2fbc0078e29060a389a020c0d70a46314429183a91c6500ce06b8220805f035c0178041191100be06b8033048230bc00c8bd3005e01146b4402f985e0a1c0178dc2808b0c3405480448067035c019404586fa0182018c0310046008429c851f069a1dac2b98044808312f4178402b8a422fca009c0070052004c01585250a46385c1598e148057004c003802b07120dcc014402b8052010400e80070aea00ac28f80130172014462283ed0a7501460ea853b07da3044071801504010106003802b017200a4020837f0bb9010629180288057001c00e80130056067c014835f011a01ac01a8295019500d67108c47051a1772015c013005200ac22d8e0b051a1774076402b800e116c046806a8027001c00e8013071201cc05c806b005200ac14385dd017215d428f829b002a003c01a831b008234445da82cf015e345c1c8840d042a0322020c2b30a4a10d468986b705e500d600a80710566109a015c007071202e403583870535004e00e8035000e00a41f6802b051217740094035800e15d419e40138a4614940098c608057004c028401d800e008400e8017034a001c0108035003a005c0158041002a0252020c035003a00ac0038021002e025415e81f3082d007603a8029005600741958430803b00d400e80290056001c1af80b900d604c41af85250a4601040298015001e2eca029c053056a0f72029c7ed081a0e44192818f00bd01060e3804118c20b2415240418042) (ReplayFast.packedGroup 5 0x95c00d8021003e00ac006803102c61b1c33f82250456066c0ce81a300b601a4027803d198d00c60008007047a010400d8257005600341dd80010492001c0d1819b107e07fc11581f7044a1b2401884bd1a3100c60008d07048e3402015c001000e09240158019033620fc0ff822b03ee089436086c71cd61c1c0188bfb0a4e2eea018c4bd180900ae00080070492058c01840218002003c003801d047a008400dc001000e017c00d81b9005500860008007003a0024124801f0c8e0ddc38d867f0456066c0d1805d0041007e000800f000e007402082570492007c018c6c7044a08ac774401f80020024374867b0e0e01bc2938caf175602f4637401d801e00740008007008e013200ec1a30085006600081bb000d003e0008007001609b412281bb0a91002e0008ee9000d00260288001001237e4716800f18a20074713868b1b1a01246538e33006609d45f94009803a003c004801917de313400581d902ea328c17c8e288013000400f8009006205d46524031800200d413a8bf107060bda004c175003e00d413a868b0706076401880611906007c01a8383001e002c0dd83bb0a3615244118003009a042c0318281008e012c00440358002003c627868b184e0124605848918a5007e00e8df5001e30fc1c1803907762f8c00f800b0be21c52015c03f00ca220a007c01d005600645f781bb033637d4115800f19e500ae01581bb033608ac00c8d411772003c65e402b80ce006401a8ce517c600ac64b40358376066c1158067006a31b467b848919f100d600c800f17e600c65d4848917e900ae01d8dfa803b00740dd851b008e0134014c19b1d461634014401d803200740188035001a00aa018cbf7001a33ea00ec01d00b200c471e81bb0802015c0264059803a006401a8235001e00aa028c001000d013e66780691839003e0008007001a003a023c001000e06ec05640458376167c43d851b041a013a00bc01703760114028819704da030c023806b0ad5011e061806d0a6900860348046801f191c38d86b70492003a009c24f002606ec0cd822b044a1b0473583f50041013602c81990336152415f810b0602112a010c24f014500060108000801f167c189851a80030004026800e80430134009400180420004110406f98ea31e40c18c7e80db0f5c2b5404b8a36167c12b8045809606ec06184c9008a20a2035c5110ba5012e02585ef09920fc2031c1d1024e018a024c04900dd01a602481188013012400440678092067a02fc04911350176024852a80b701240ca405380920492025c1b700950126029805b0042100c024405b80b600040108221030e004a02dc187000d))) (q (q (ReplayFast.packedGroup 3 0x383a008c0011aad003e0008007001a03040048c9b18f209e40238cae801b00040028045000d0016000800702ea000400381b30002001c01b8005001e003400480110856075a008c00100463842006c0010012001c00686470c8605dc35b86730cba00445f38ce91a8a05240e8875d1c1d004621583c5008e3532006c001193610ac6394005800a003c0008007002e095412b8011037600ba002c001001e002412480070022010412b843d002a00345d38be717da001400c8be50052066200ac001000e31ac6748cbb19de2ebc20f8027048e19f406a81bb002a00b43da400f800200241248007001e08f400e80550082) (ReplayFast.packedGroup 2 0x2212001c001001e001c00581930182003411e800900fe074400281ab034e000c0f78025052e0bb4008865103c500460008067001a0024115800518fa31ec639851310ae31c463b8053071a3a8c1b788b5007a161c2de8c7e801f0004003800b03260304004822b001a019c0e8800f02a600440238e570026)) (q (ReplayFast.packedGroup 1 0x2c0018345064a16341f840038002001c0058193018200240e8800302a6003c006823d000a069c0f7829703961ac43268e6b048e078c1988d63082a) (ReplayFast.packedGroup 0 0x1000e146c00280030002001c0dd88550b3d000e0008007001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25017 : (runProg 6 (evenMask 217) (s25017,get4 s25017 0) p25017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h66 h74 h75 h83 h85 h89 h98 h116 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u115 := (R u116 (R u113 (R u83 Z2605 83) 113) 116)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s25017 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4916,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1209 32),Z5730,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2158 u34 34),(R Z6875 u118 118),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3181,(R Z7704 u89 89),Z3181,Z3181⟩⟩,⟨⟨Z310,Z4995,Z310,Z310⟩,⟨Z1466,Z6048,Z1466,Z1466⟩,⟨Z2327,(R Z7071 u89 89),Z2327,Z2327⟩,Z3434⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5116,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1645 96),(R Z6288 u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2473 112),(R Z7265 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3699⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5281,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1932,(R Z6680 u118 118),Z1932,Z1932⟩,⟨Z2962,(R (R Z7440 u89 89) u119 119),Z2962,Z2962⟩,Z4740⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4934,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1255,Z5788,Z1255,Z1255⟩,⟨Z2205,(R (R Z6927 u75 75) u118 118),Z2205,Z2205⟩,⟨Z3260,(R (R Z7729 u89 89) u119 119),Z3260,Z3260⟩⟩,⟨⟨Z360,Z5016,Z360,Z360⟩,⟨Z1519,Z6114,Z1519,Z1519⟩,⟨Z2347,(R Z7127 u89 89),Z2347,Z2347⟩,Z3464⟩,⟨⟨Z668,Z5173,Z668,Z668⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6366,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7299 u75 75),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3761⟩,⟨⟨(R u83 Z968 83),Z5368,(R u83 Z968 83),(R u83 Z968 83)⟩,⟨Z1993,(R Z6726 u118 118),Z1993,Z1993⟩,⟨Z3009,Z7473,Z3009,Z3009⟩,Z4766⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4950,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5871,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2241 u75 75),(R Z6984 u89 89),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3322,(R Z7798 u118 118),Z3322,Z3322⟩⟩,⟨⟨Z475,Z5053,Z475,Z475⟩,⟨(R u96 Z1557 96),(R Z6175 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2385 112),(R (R Z7187 u74 74) u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3555⟩,⟨⟨Z706,Z5211,Z706,Z706⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z6506 u89 89),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u50 Z2747 50),(R (R Z7344 u75 75) u89 89),(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z3831⟩,⟨⟨(R u116 (R u83 Z1025 83) 116),Z5480,(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,⟨(R u48 Z2045 48),Z6784,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3074 u52 52),Z7532,(R Z3074 u52 52),(R Z3074 u52 52)⟩,Z4806⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4973,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1420 32),Z5996,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2281 112),(R Z7028 u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3384,(R Z7847 u118 118),Z3384,Z3384⟩⟩,⟨⟨Z579,Z5070,Z579,Z579⟩,⟨(R u96 Z1600 96),(R (R Z6220 u74 74) u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2429 112),(R Z7213 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3620⟩,⟨⟨Z748,Z5236,Z748,Z748⟩,⟨Z1873,Z6598,Z1873,Z1873⟩,⟨Z2840,(R (R Z7392 u75 75) u119 119),Z2840,Z2840⟩,Z3870⟩,⟨⟨Z1138,Z5602,Z1138,Z1138⟩,⟨(R (R Z2105 u9 9) u33 33),Z6805,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7551,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4889⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4922,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u32 Z1219 32),Z5741,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2165,(R Z6890 u89 89),Z2165,Z2165⟩,⟨Z3207,(R Z7710 u89 89),Z3207,Z3207⟩⟩,⟨⟨Z335,Z5000,Z335,Z335⟩,⟨(R u21 Z1484 21),Z6074,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2333,Z7086,Z2333,Z2333⟩,Z3443⟩,⟨⟨Z647,Z5137,Z647,Z647⟩,⟨(R u96 Z1649 96),Z6314,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2477 112),(R Z7271 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3706⟩,⟨⟨Z900,Z5293,Z900,Z900⟩,⟨Z1954,(R Z6688 u118 118),Z1954,Z1954⟩,⟨Z2984,Z7453,Z2984,Z2984⟩,Z4746⟩⟩,⟨⟨⟨Z153,Z4938,Z153,Z153⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5834,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2217,(R Z6941 u118 118),Z2217,Z2217⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7772 u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z377,Z5020,Z377,Z377⟩,⟨(R u32 Z1523 32),Z6138,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2351 48),Z7142,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3510⟩,⟨⟨Z676,Z5183,Z676,Z676⟩,⟨Z1765,Z6376,Z1765,Z1765⟩,⟨(R u116 Z2672 116),(R Z7304 u75 75),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3810⟩,⟨⟨(R (R u83 (R Z985 u81 81) 83) u115 115),Z5380,(R (R u83 (R Z985 u81 81) 83) u115 115),(R (R u83 (R Z985 u81 81) 83) u115 115)⟩,⟨Z2010,Z6739,Z2010,Z2010⟩,⟨Z3031,(R Z7482 u118 118),Z3031,Z3031⟩,Z4775⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4957,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1360,(R Z5887 u74 74),Z1360,Z1360⟩,⟨(R u48 Z2249 48),(R Z6990 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3326,(R Z7810 u118 118),Z3326,Z3326⟩⟩,⟨⟨Z518,Z5058,Z518,Z518⟩,⟨(R u96 Z1561 96),(R Z6179 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2389 112),(R (R Z7197 u74 74) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3561⟩,⟨⟨(R Z723 u74 74),Z5217,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u98 Z1845 98),(R (R Z6520 u89 89) u119 119),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u50 Z2751 50),(R (R (R Z7349 u75 75) u89 89) u119 119),(R u50 Z2751 50),(R u50 Z2751 50)⟩,Z3855⟩,⟨⟨(R u21 Z1044 21),Z5501,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u112 Z2058 112),(R Z6789 u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u116 Z3080 116),Z7537,(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4812⟩⟩,⟨⟨⟨Z282,Z4978,Z282,Z282⟩,⟨(R u32 Z1431 32),(R Z6010 u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2295,(R Z7039 u74 74),Z2295,Z2295⟩,Z3394⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5078,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1604 96),(R Z6228 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2433 112),(R (R Z7241 u74 74) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3649⟩,⟨⟨Z766,Z5258,Z766,Z766⟩,⟨Z1899,Z6618,Z1899,Z1899⟩,⟨(R Z2866 u52 52),Z7402,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3875⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5649,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2110,(R (R Z6834 u89 89) u118 118),Z2110,Z2110⟩,⟨Z3139,(R Z7560 u118 118),Z3139,Z3139⟩,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4926,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z1235 96),Z5745,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u98 Z2179 98),(R (R Z6906 u74 74) u89 89),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3222,(R Z7715 u89 89),Z3222,Z3222⟩⟩,⟨⟨Z348,Z5006,Z348,Z348⟩,⟨Z1502,(R Z6086 u119 119),Z1502,Z1502⟩,⟨Z2339,(R Z7091 u119 119),Z2339,Z2339⟩,Z3451⟩,⟨⟨Z652,Z5142,Z652,Z652⟩,⟨(R u96 Z1653 96),(R Z6330 u118 118),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2481 112),(R (R (R Z7283 u74 74) u118 118) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3716⟩,⟨⟨(R Z904 u17 17),Z5305,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u98 Z1963 98),Z6702,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2993 u114 114),Z7459,(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4756⟩⟩,⟨⟨⟨Z159,Z4942,Z159,Z159⟩,⟨Z1315,Z5855,Z1315,Z1315⟩,⟨Z2227,Z6951,Z2227,Z2227⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7781,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z401,Z5031,Z401,Z401⟩,⟨(R u32 Z1533 32),(R Z6152 u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2361 48),(R (R Z7163 u118 118) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3519⟩,⟨⟨Z680,Z5189,Z680,Z680⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6392,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z7311 u75 75),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3820⟩,⟨⟨(R (R Z1014 u19 19) u52 52),Z5453,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨(R Z2024 u119 119),(R Z6755 u74 74),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3041,(R Z7513 u89 89),Z3041,Z3041⟩,Z4782⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4963,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1379,Z5956,Z1379,Z1379⟩,⟨(R u48 Z2260 48),(R Z7004 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3333,(R Z7825 u118 118),Z3333,Z3333⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5062,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1575 32),(R Z6198 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2403 48),(R Z7201 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3589⟩,⟨⟨Z737,Z5224,Z737,Z737⟩,⟨(R u116 Z1850 116),Z6570,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2758 u53 53),(R Z7369 u75 75),(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z3860⟩,⟨⟨Z1095,Z5537,Z1095,Z1095⟩,⟨(R u112 Z2067 112),(R Z6795 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u116 Z3093 116),(R Z7542 u119 119),(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z4851⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4983,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1445 96),Z6026,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2310,(R Z7053 u75 75),Z2310,Z2310⟩,Z3412⟩,⟨⟨(R Z617 u74 74),Z5094,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1608 96),(R Z6240 u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2437 112),(R (R Z7247 u74 74) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3663⟩,⟨⟨Z774,Z5262,Z774,Z774⟩,⟨Z1912,(R Z6640 u119 119),Z1912,Z1912⟩,⟨(R u113 Z2927 113),(R Z7407 u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3879⟩,⟨⟨(R u21 Z1152 21),Z5692,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2122,Z6849,Z2122,Z2122⟩,⟨Z3153,Z7565,Z3153,Z3153⟩,Z4907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4930,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 Z1242 96),Z5749,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2193,(R (R Z6913 u74 74) u119 119),Z2193,Z2193⟩,⟨Z3236,(R (R Z7725 u89 89) u118 118),Z3236,Z3236⟩⟩,⟨⟨Z352,Z5011,Z352,Z352⟩,⟨(R Z1515 u89 89),(R Z6104 u74 74),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2343,(R Z7120 u89 89),Z2343,Z2343⟩,Z3456⟩,⟨⟨Z658,Z5146,Z658,Z658⟩,⟨(R u96 Z1657 96),Z6342,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2485 112),(R (R Z7289 u74 74) u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3756⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5312,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1978,Z6710,Z1978,Z1978⟩,⟨(R Z2998 u114 114),Z7465,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4761⟩⟩,⟨⟨⟨Z173,Z4946,Z173,Z173⟩,⟨Z1328,Z5864,Z1328,Z1328⟩,⟨(R Z2237 u75 75),Z6956,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3317,(R Z7790 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z450 65),Z5036,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1547 96),Z6166,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2375 112),(R (R Z7174 u74 74) u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3525⟩,⟨⟨Z694,Z5197,Z694,Z694⟩,⟨Z1800,Z6398,Z1800,Z1800⟩,⟨(R u113 Z2724 113),(R (R Z7316 u75 75) u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3826⟩,⟨⟨(R u83 Z1018 83),Z5462,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R u48 Z2032 48),(R Z6770 u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3049 u115 115),(R (R Z7518 u89 89) u119 119),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4800⟩⟩,⟨⟨⟨Z261,Z4969,Z261,Z261⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z5964 u74 74),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2274 112),Z7009,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3339,(R Z7829 u119 119),Z3339,Z3339⟩⟩,⟨⟨Z567,Z5066,Z567,Z567⟩,⟨(R u32 Z1580 32),(R Z6204 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2409 48),(R Z7208 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3616⟩,⟨⟨Z741,Z5231,Z741,Z741⟩,⟨(R u116 (R u98 Z1858 98) 116),(R Z6586 u119 119),(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨Z2807,(R (R (R Z7388 u75 75) u118 118) u119 119),Z2807,Z2807⟩,Z3864⟩,⟨⟨(R u21 Z1105 21),Z5583,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u112 Z2074 112),(R Z6801 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3109,(R Z7547 u118 118),Z3109,Z3109⟩,Z4868⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4991,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1452 96),(R Z6036 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2315,(R Z7061 u75 75),Z2315,Z2315⟩,Z3427⟩,⟨⟨Z628,Z5101,Z628,Z628⟩,⟨(R u32 Z1633 32),(R (R Z6274 u75 75) u118 118),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2466 48),(R (R Z7261 u74 74) u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3670⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5266,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1922 u97 97),Z6650,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2946,(R Z7435 u89 89),Z2946,Z2946⟩,Z3885⟩,⟨⟨(R u83 Z1180 83),Z5707,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R Z2134 u97 97),Z6855,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3157,(R (R Z7700 u89 89) u118 118),Z3157,Z3157⟩,Z4911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4919,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 Z1215 32),Z5731,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2159,(R Z6878 u119 119),Z2159,Z2159⟩,⟨Z3182,(R Z7705 u89 89),Z3182,Z3182⟩⟩,⟨⟨Z320,Z4996,Z320,Z320⟩,⟨(R u21 Z1471 21),(R Z6058 u89 89),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2329,Z7073,Z2329,Z2329⟩,Z3436⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5122,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1646 96),(R Z6290 u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2474 112),(R (R Z7267 u74 74) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3701⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5286,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1934,(R Z6682 u118 118),Z1934,Z1934⟩,⟨Z2965,(R Z7441 u89 89),Z2965,Z2965⟩,Z4742⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z4935,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5813,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2208,Z6932,Z2208,Z2208⟩,⟨(R Z3261 u119 119),(R Z7732 u89 89),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z365,Z5017,Z365,Z365⟩,⟨(R u32 Z1520 32),(R Z6126 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2348,Z7137,Z2348,Z2348⟩,Z3465⟩,⟨⟨Z669,Z5178,Z669,Z669⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6368,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7300 u75 75),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3762⟩,⟨⟨(R u83 Z970 83),Z5375,(R u83 Z970 83),(R u83 Z970 83)⟩,⟨Z1994,(R Z6731 u74 74),Z1994,Z1994⟩,⟨Z3018,(R (R Z7479 u118 118) u119 119),Z3018,Z3018⟩,Z4767⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4951,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R Z1355 u89 89),Z5872,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2242,(R Z6985 u89 89),Z2242,Z2242⟩,⟨Z3323,Z7802,Z3323,Z3323⟩⟩,⟨⟨Z478,Z5055,Z478,Z478⟩,⟨(R u96 Z1558 96),(R Z6176 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2386 112),(R Z7188 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3557⟩,⟨⟨(R Z719 u74 74),Z5213,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R Z6514 u89 89) u118 118),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨Z2748,(R (R Z7345 u75 75) u89 89),Z2748,Z2748⟩,Z3832⟩,⟨⟨(R u116 Z1028 116),Z5484,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u48 Z2047 48),Z6785,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3075,(R Z7534 u118 118),Z3075,Z3075⟩,Z4807⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4974,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u32 Z1425 32),Z5998,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2285 112),(R Z7029 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3385,(R Z7848 u118 118),Z3385,Z3385⟩⟩,⟨⟨Z588,Z5071,Z588,Z588⟩,⟨(R u96 Z1601 96),(R Z6222 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2430 112),(R Z7214 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3644⟩,⟨⟨Z749,Z5241,Z749,Z749⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6602,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2843,(R (R Z7393 u75 75) u119 119),Z2843,Z2843⟩,Z3872⟩,⟨⟨(R Z1142 u85 85),Z5603,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6830 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3132,(R (R Z7557 u118 118) u119 119),Z3132,Z3132⟩,Z4894⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4923,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1221 32),Z5742,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u98 Z2167 98),Z6892,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3208 u118 118),(R Z7711 u89 89),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z342,Z5001,Z342,Z342⟩,⟨Z1485,Z6076,Z1485,Z1485⟩,⟨Z2335,Z7087,Z2335,Z2335⟩,Z3445⟩,⟨⟨Z648,Z5138,Z648,Z648⟩,⟨(R u96 Z1650 96),Z6318,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2478 112),(R (R Z7273 u74 74) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3708⟩,⟨⟨(R u50 Z901 50),Z5298,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u98 Z1955 98),(R Z6692 u119 119),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2985,Z7454,Z2985,Z2985⟩,Z4751⟩⟩,⟨⟨⟨Z154,Z4939,Z154,Z154⟩,⟨Z1307,Z5837,Z1307,Z1307⟩,⟨Z2218,Z6945,Z2218,Z2218⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7775,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z378,Z5021,Z378,Z378⟩,⟨(R u32 Z1530 32),Z6140,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2352 48),(R Z7147 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3512⟩,⟨⟨Z677,Z5184,Z677,Z677⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6384 u118 118),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u116 Z2673 116),(R Z7305 u75 75),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3813⟩,⟨⟨(R (R u83 (R Z986 u81 81) 83) u115 115),Z5414,(R (R u83 (R Z986 u81 81) 83) u115 115),(R (R u83 (R Z986 u81 81) 83) u115 115)⟩,⟨Z2014,Z6741,Z2014,Z2014⟩,⟨Z3032,(R Z7483 u119 119),Z3032,Z3032⟩,Z4776⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4958,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1363,Z5895,Z1363,Z1363⟩,⟨(R u48 Z2254 48),(R Z6991 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3327,(R Z7811 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z519,Z5059,Z519,Z519⟩,⟨Z1572,(R Z6180 u74 74),Z1572,Z1572⟩,⟨(R u112 Z2390 112),(R (R Z7198 u74 74) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3564⟩,⟨⟨Z724,Z5218,Z724,Z724⟩,⟨(R u98 Z1846 98),(R Z6522 u89 89),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u50 Z2752 50),(R (R Z7350 u75 75) u89 89),(R u50 Z2752 50),(R u50 Z2752 50)⟩,Z3856⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5505,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u112 Z2061 112),Z6790,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3081,Z7538,Z3081,Z3081⟩,Z4817⟩⟩,⟨⟨⟨Z283,Z4979,Z283,Z283⟩,⟨(R u32 Z1432 32),(R Z6012 u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2300,(R (R Z7042 u74 74) u89 89),Z2300,Z2300⟩,Z3395⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5083,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1605 96),(R Z6230 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7243 u74 74) u89 89) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3651⟩,⟨⟨(R Z771 u75 75),Z5259,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1900,Z6622,Z1900,Z1900⟩,⟨(R (R Z2890 u118 118) u119 119),Z7403,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3876⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5652,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2113,(R (R Z6835 u89 89) u119 119),Z2113,Z2113⟩,⟨Z3145,(R Z7561 u119 119),Z3145,Z3145⟩,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4927,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1236 96),Z5746,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2185 u74 74),(R Z6908 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3228,(R Z7717 u89 89),Z3228,Z3228⟩⟩,⟨⟨Z349,Z5007,Z349,Z349⟩,⟨Z1508,Z6090,Z1508,Z1508⟩,⟨Z2340,Z7092,Z2340,Z2340⟩,Z3452⟩,⟨⟨Z653,Z5143,Z653,Z653⟩,⟨(R u96 Z1654 96),(R Z6332 u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2482 112),(R (R Z7284 u74 74) u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3733⟩,⟨⟨Z920,Z5306,Z920,Z920⟩,⟨(R u98 Z1968 98),Z6704,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2994 u114 114),Z7460,(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4757⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4943,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1316,Z5856,Z1316,Z1316⟩,⟨Z2229,Z6952,Z2229,Z2229⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7787 u118 118) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z403,Z5033,Z403,Z403⟩,⟨(R u32 Z1534 32),(R Z6156 u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2362 48),(R Z7164 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3521⟩,⟨⟨Z688,Z5192,Z688,Z688⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6394,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7312 u75 75),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3823⟩,⟨⟨(R Z1015 u52 52),Z5455,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z2025,(R (R Z6759 u74 74) u118 118),Z2025,Z2025⟩,⟨Z3044,(R Z7514 u89 89),Z3044,Z3044⟩,Z4783⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4966,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1383,Z5958,Z1383,Z1383⟩,⟨(R u48 Z2261 48),(R Z7005 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3334,(R Z7826 u118 118),Z3334,Z3334⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5063,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1576 32),(R Z6199 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2404 48),(R (R Z7204 u74 74) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3613⟩,⟨⟨Z738,Z5225,Z738,Z738⟩,⟨(R u116 Z1852 116),Z6574,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2795,(R (R Z7372 u75 75) u118 118),Z2795,Z2795⟩,Z3861⟩,⟨⟨(R u21 Z1101 21),Z5538,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u112 Z2070 112),Z6797,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3101,Z7543,Z3101,Z3101⟩,Z4854⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4985,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1446 96),Z6030,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2312,(R (R Z7057 u75 75) u89 89),Z2312,Z2312⟩,Z3417⟩,⟨⟨Z618,Z5096,Z618,Z618⟩,⟨(R u32 Z1627 32),(R (R Z6250 u75 75) u89 89),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2457 48),(R Z7257 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3665⟩,⟨⟨(R Z775 u75 75),Z5263,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1913,Z6644,Z1913,Z1913⟩,⟨(R u113 Z2930 113),Z7408,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3880⟩,⟨⟨(R u21 Z1162 21),Z5697,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2130 u97 97),(R Z6851 u118 118),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3154,Z7566,Z3154,Z3154⟩,Z4908⟩⟩⟩,⟨⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z4931,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨(R u96 Z1244 96),Z5750,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2202,(R Z6914 u74 74),Z2202,Z2202⟩,⟨Z3249,(R (R Z7726 u89 89) u118 118),Z3249,Z3249⟩⟩,⟨⟨Z353,Z5013,Z353,Z353⟩,⟨(R Z1516 u85 85),(R Z6106 u75 75),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2344,(R Z7121 u89 89),Z2344,Z2344⟩,Z3458⟩,⟨⟨Z665,Z5147,Z665,Z665⟩,⟨(R u96 Z1658 96),Z6346,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2487 112),(R Z7293 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3758⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5342,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1981,Z6717,Z1981,Z1981⟩,⟨Z2999,Z7466,Z2999,Z2999⟩,Z4762⟩⟩,⟨⟨⟨Z174,Z4947,Z174,Z174⟩,⟨Z1333,Z5865,Z1333,Z1333⟩,⟨(R Z2238 u75 75),Z6957,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3319,(R Z7791 u119 119),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z5042,(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R u96 Z1548 96),(R (R Z6170 u74 74) u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2376 112),(R (R (R Z7177 u74 74) u75 75) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3528⟩,⟨⟨Z695,Z5198,Z695,Z695⟩,⟨Z1809,Z6399,Z1809,Z1809⟩,⟨(R (R (R Z2731 u85 85) u118 118) u119 119),(R Z7317 u75 75),(R (R (R Z2731 u85 85) u118 118) u119 119),(R (R (R Z2731 u85 85) u118 118) u119 119)⟩,Z3827⟩,⟨⟨(R u116 (R u83 Z1019 83) 116),Z5463,(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,⟨(R u48 Z2039 48),(R Z6771 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3050 u115 115),(R Z7519 u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4802⟩⟩,⟨⟨⟨Z262,Z4970,Z262,Z262⟩,⟨Z1413,Z5970,Z1413,Z1413⟩,⟨(R u112 Z2275 112),(R Z7017 u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3341,(R (R Z7843 u118 118) u119 119),Z3341,Z3341⟩⟩,⟨⟨Z568,Z5067,Z568,Z568⟩,⟨(R u32 Z1581 32),(R Z6206 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2410 48),(R (R Z7210 u74 74) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3617⟩,⟨⟨Z742,Z5233,Z742,Z742⟩,⟨(R u116 (R u98 Z1860 98) 116),(R Z6588 u119 119),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7389 u75 75) u118 118),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3866⟩,⟨⟨Z1114,Z5586,Z1114,Z1114⟩,⟨(R u112 Z2076 112),(R Z6802 u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3115,(R Z7548 u119 119),Z3115,Z3115⟩,Z4870⟩⟩,⟨⟨⟨Z300,Z4992,Z300,Z300⟩,⟨(R u96 Z1456 96),(R Z6038 u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2318,(R (R Z7063 u75 75) u118 118),Z2318,Z2318⟩,Z3428⟩,⟨⟨Z634,Z5104,Z634,Z634⟩,⟨(R u32 Z1642 32),(R (R Z6276 u75 75) u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2467 48),(R Z7262 u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3672⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5267,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1923 u97 97),Z6652,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u50 Z2957 50),(R Z7436 u89 89),(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z3886⟩,⟨⟨(R u83 Z1191 83),Z5712,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R Z2135 u97 97),Z6856,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3158,(R (R Z7701 u89 89) u119 119),Z3158,Z3158⟩,Z4912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4920,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1216 32),Z5733,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2162 u34 34),(R Z6880 u119 119),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3184,(R (R Z7707 u89 89) u118 118),Z3184,Z3184⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4997,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u21 Z1477 21),Z6066,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2330,(R Z7077 u118 118),Z2330,Z2330⟩,Z3437⟩,⟨⟨Z645,Z5127,Z645,Z645⟩,⟨(R u96 Z1647 96),Z6294,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2475 112),(R Z7269 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3703⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5288,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1950 u34 34),(R Z6684 u118 118),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2978,(R Z7442 u89 89),Z2978,Z2978⟩,Z4743⟩⟩,⟨⟨⟨Z141,Z4936,Z141,Z141⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5816,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2209,(R Z6935 u89 89),Z2209,Z2209⟩,⟨(R Z3262 u119 119),Z7769,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z366,Z5018,Z366,Z366⟩,⟨(R u32 Z1521 32),Z6134,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2349 48),Z7138,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3467⟩,⟨⟨Z670,Z5181,Z670,Z670⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6372,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7302 u75 75) u118 118),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3763⟩,⟨⟨(R u83 Z979 83),Z5376,(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1996,Z6734,Z1996,Z1996⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7480 u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4769⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4952,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5879,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2243 48),(R (R Z6987 u89 89) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3324,(R (R Z7808 u118 118) u119 119),Z3324,Z3324⟩⟩,⟨⟨(R Z483 u9 9),Z5056,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1559 96),(R Z6177 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2387 112),(R Z7194 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3559⟩,⟨⟨(R Z720 u74 74),Z5214,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1818,(R (R Z6516 u89 89) u118 118),Z1818,Z1818⟩,⟨Z2749,(R (R Z7346 u75 75) u89 89),Z2749,Z2749⟩,Z3852⟩,⟨⟨(R u116 Z1031 116),Z5487,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u48 Z2048 48),Z6786,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3077 u52 52),(R Z7535 u119 119),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4808⟩⟩,⟨⟨⟨Z276,Z4976,Z276,Z276⟩,⟨(R u32 Z1426 32),Z6002,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2286 112),(R Z7030 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3388⟩,⟨⟨Z590,Z5072,Z590,Z590⟩,⟨(R u96 Z1602 96),(R Z6224 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2431 112),(R (R Z7239 u74 74) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3645⟩,⟨⟨Z764,Z5242,Z764,Z764⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6612 u118 118),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2844,(R (R Z7394 u75 75) u119 119),Z2844,Z2844⟩,Z3873⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5607,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6831 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3133,(R Z7558 u118 118),Z3133,Z3133⟩,Z4897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4924,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1229 96),Z5743,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u98 Z2170 98),(R Z6896 u118 118),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3210 u118 118),(R (R Z7713 u89 89) u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z344,Z5002,Z344,Z344⟩,⟨(R u21 Z1486 21),(R Z6082 u118 118),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2336,Z7088,Z2336,Z2336⟩,Z3446⟩,⟨⟨Z650,Z5139,Z650,Z650⟩,⟨(R u96 Z1651 96),Z6322,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2479 112),(R (R Z7274 u74 74) u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3710⟩,⟨⟨(R u50 Z902 50),Z5303,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u98 Z1957 98),(R Z6696 u119 119),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2988,(R Z7456 u118 118),Z2988,Z2988⟩,Z4753⟩⟩,⟨⟨⟨Z155,Z4940,Z155,Z155⟩,⟨Z1310,Z5849,Z1310,Z1310⟩,⟨Z2223,(R Z6948 u89 89),Z2223,Z2223⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7777 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z379,Z5029,Z379,Z379⟩,⟨(R u32 Z1531 32),Z6142,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2359 48),(R Z7153 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3514⟩,⟨⟨Z678,Z5185,Z678,Z678⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6385 u119 119),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u116 Z2674 116),(R Z7306 u75 75),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3816⟩,⟨⟨(R (R u83 (R Z988 u81 81) 83) u115 115),Z5417,(R (R u83 (R Z988 u81 81) 83) u115 115),(R (R u83 (R Z988 u81 81) 83) u115 115)⟩,⟨Z2016,(R Z6750 u74 74),Z2016,Z2016⟩,⟨Z3035,Z7486,Z3035,Z3035⟩,Z4778⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4960,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1370,Z5951,Z1370,Z1370⟩,⟨(R u48 Z2255 48),Z7001,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3328,(R (R Z7823 u118 118) u119 119),Z3328,Z3328⟩⟩,⟨⟨Z522,Z5060,Z522,Z522⟩,⟨(R u32 Z1573 32),(R (R Z6190 u74 74) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2401,(R Z7199 u74 74),Z2401,Z2401⟩,Z3566⟩,⟨⟨Z735,Z5220,Z735,Z735⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z6524 u89 89),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u50 Z2753 50),(R (R Z7351 u75 75) u89 89),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3858⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5508,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u112 Z2064 112),Z6791,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u116 Z3087 116),Z7539,(R u116 Z3087 116),(R u116 Z3087 116)⟩,Z4848⟩⟩,⟨⟨⟨Z289,Z4980,Z289,Z289⟩,⟨(R u96 Z1440 96),(R Z6016 u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2306,(R Z7044 u74 74),Z2306,Z2306⟩,Z3397⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5091,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1606 96),(R Z6234 u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2435 112),(R (R (R Z7244 u74 74) u89 89) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3656⟩,⟨⟨(R Z772 u75 75),Z5260,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1905,(R Z6636 u118 118),Z1905,Z1905⟩,⟨(R u113 Z2921 113),Z7404,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3877⟩,⟨⟨(R Z1147 u118 118),Z5658,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2116,(R Z6837 u89 89),Z2116,Z2116⟩,⟨Z3151,(R Z7563 u119 119),Z3151,Z3151⟩,Z4905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4928,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 Z1238 96),Z5747,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2189,(R Z6909 u74 74),Z2189,Z2189⟩,⟨Z3234,(R (R (R Z7723 u89 89) u118 118) u119 119),Z3234,Z3234⟩⟩,⟨⟨Z350,Z5009,Z350,Z350⟩,⟨(R (R Z1513 u85 85) u89 89),Z6094,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2341,Z7094,Z2341,Z2341⟩,Z3454⟩,⟨⟨Z654,Z5144,Z654,Z654⟩,⟨(R u96 Z1655 96),(R Z6334 u119 119),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2483 112),(R (R Z7285 u74 74) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3735⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5308,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1974 u118 118),Z6706,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2996 u114 114),Z7461,(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4759⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4944,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1317,Z5859,Z1317,Z1317⟩,⟨Z2232,(R Z6954 u118 118),Z2232,Z2232⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7788 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z404,Z5034,Z404,Z404⟩,⟨(R u32 Z1535 32),Z6158,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2363 48),(R Z7166 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3522⟩,⟨⟨Z692,Z5195,Z692,Z692⟩,⟨Z1796,Z6396,Z1796,Z1796⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7313 u75 75),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3824⟩,⟨⟨(R u83 Z1016 83),Z5459,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R Z2027 u119 119),(R (R Z6760 u74 74) u119 119),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z3046 u115 115),(R Z7515 u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4793⟩⟩,⟨⟨⟨Z247,Z4967,Z247,Z247⟩,⟨(R u83 Z1395 83),Z5960,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u112 Z2269 112),Z7007,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3335,(R Z7827 u119 119),Z3335,Z3335⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5064,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1578 32),(R Z6200 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2405 48),(R Z7206 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3614⟩,⟨⟨Z739,Z5227,Z739,Z739⟩,⟨(R u116 Z1854 116),(R Z6582 u118 118),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2796,(R Z7376 u75 75),Z2796,Z2796⟩,Z3862⟩,⟨⟨(R u21 Z1102 21),Z5540,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u112 Z2071 112),Z6798,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3105,Z7544,Z3105,Z3105⟩,Z4857⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4986,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1450 96),(R Z6034 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2313,(R Z7059 u75 75),Z2313,Z2313⟩,Z3424⟩,⟨⟨Z621,Z5097,Z621,Z621⟩,⟨(R u32 Z1628 32),(R Z6262 u75 75),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2461 48),(R Z7258 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3666⟩,⟨⟨Z777,Z5264,Z777,Z777⟩,⟨(R Z1919 u97 97),Z6646,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u113 Z2933 113),Z7409,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3881⟩,⟨⟨(R u21 Z1163 21),Z5704,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2131 u97 97),(R Z6852 u119 119),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3155,(R Z7697 u89 89),Z3155,Z3155⟩,Z4909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4932,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 Z1245 96),Z5751,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2203,(R Z6915 u74 74),Z2203,Z2203⟩,⟨(R Z3258 u119 119),(R (R Z7727 u89 89) u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z354,Z5014,Z354,Z354⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6108 u75 75),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2345,(R (R Z7123 u89 89) u118 118),Z2345,Z2345⟩,Z3460⟩,⟨⟨Z666,Z5152,Z666,Z666⟩,⟨(R u98 Z1749 98),Z6348,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2515 113),(R (R Z7296 u75 75) u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3759⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5353,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1989,(R Z6720 u89 89),Z1989,Z1989⟩,⟨Z3005,(R Z7469 u118 118),Z3005,Z3005⟩,Z4763⟩⟩,⟨⟨⟨Z187,Z4948,Z187,Z187⟩,⟨Z1348,Z5868,Z1348,Z1348⟩,⟨(R Z2239 u75 75),Z6958,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3320,Z7795,Z3320,Z3320⟩⟩,⟨⟨Z471,Z5044,Z471,Z471⟩,⟨(R u96 Z1549 96),(R (R Z6172 u74 74) u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2377 112),(R (R Z7179 u74 74) u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3530⟩,⟨⟨Z697,Z5203,Z697,Z697⟩,⟨(R (R Z1812 u97 97) u115 115),Z6400,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u50 Z2745 50),(R Z7318 u75 75),(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z3829⟩,⟨⟨(R u116 (R u83 Z1022 83) 116),Z5473,(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,⟨(R u48 Z2041 48),Z6779,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3051 u115 115),(R Z7521 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4804⟩⟩,⟨⟨⟨Z263,Z4971,Z263,Z263⟩,⟨(R u32 Z1414 32),Z5974,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2279 112),Z7020,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3352,(R (R Z7845 u118 118) u119 119),Z3352,Z3352⟩⟩,⟨⟨Z569,Z5068,Z569,Z569⟩,⟨(R u32 Z1582 32),(R (R Z6214 u74 74) u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2411 48),(R (R Z7211 u74 74) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3618⟩,⟨⟨Z746,Z5234,Z746,Z746⟩,⟨(R u116 Z1863 116),Z6590,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2811 u53 53),(R (R Z7390 u75 75) u118 118),(R Z2811 u53 53),(R Z2811 u53 53)⟩,Z3868⟩,⟨⟨Z1121,Z5592,Z1121,Z1121⟩,⟨Z2083,Z6803,Z2083,Z2083⟩,⟨Z3121,Z7549,Z3121,Z3121⟩,Z4871⟩⟩,⟨⟨⟨Z308,Z4993,Z308,Z308⟩,⟨(R u96 Z1457 96),Z6042,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2319,(R (R Z7064 u75 75) u119 119),Z2319,Z2319⟩,Z3430⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5106,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1643 96),(R (R Z6278 u75 75) u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2471 48),(R Z7263 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3675⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5272,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1924,(R (R Z6674 u118 118) u119 119),Z1924,Z1924⟩,⟨Z2958,(R Z7437 u89 89),Z2958,Z2958⟩,Z4733⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5721,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2136,(R Z6858 u118 118),Z2136,Z2136⟩,⟨Z3163,(R Z7702 u89 89),Z3163,Z3163⟩,Z4913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4921,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1218 32),Z5738,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u98 Z2164 98),Z6887,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3191,(R (R Z7708 u89 89) u119 119),Z3191,Z3191⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4999,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u21 Z1483 21),Z6070,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2332,(R Z7084 u89 89),Z2332,Z2332⟩,Z3439⟩,⟨⟨Z646,Z5133,Z646,Z646⟩,⟨(R u96 Z1648 96),(R Z6306 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2476 112),(R Z7270 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3704⟩,⟨⟨Z883,Z5290,Z883,Z883⟩,⟨(R u98 Z1951 98),(R Z6686 u118 118),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2982,(R Z7443 u89 89),Z2982,Z2982⟩,Z4745⟩⟩,⟨⟨⟨Z152,Z4937,Z152,Z152⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5833,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2214,Z6937,Z2214,Z2214⟩,⟨Z3264,(R Z7771 u118 118),Z3264,Z3264⟩⟩,⟨⟨Z374,Z5019,Z374,Z374⟩,⟨(R u32 Z1522 32),Z6136,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2350 48),(R Z7140 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3488⟩,⟨⟨Z671,Z5182,Z671,Z671⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6374,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u116 Z2671 116),(R (R Z7303 u75 75) u119 119),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3764⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5379,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z2007,(R Z6737 u89 89),Z2007,Z2007⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7481 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4773⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4956,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1359 u74 74),Z5883,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2248 48),(R (R Z6988 u89 89) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3325,(R Z7809 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R Z484 u9 9),Z5057,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1560 96),(R Z6178 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2388 112),(R Z7195 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3560⟩,⟨⟨Z721,Z5216,Z721,Z721⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R Z6518 u89 89) u119 119),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨Z2750,(R (R (R Z7348 u75 75) u89 89) u118 118),Z2750,Z2750⟩,Z3854⟩,⟨⟨(R u116 Z1035 116),Z5498,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u48 Z2050 48),(R Z6788 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3078 u52 52),Z7536,(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4811⟩⟩,⟨⟨⟨Z281,Z4977,Z281,Z281⟩,⟨(R u32 Z1430 32),Z6004,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2287 112),(R Z7031 u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3392⟩,⟨⟨Z591,Z5077,Z591,Z591⟩,⟨(R u96 Z1603 96),(R Z6226 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2432 112),(R (R Z7240 u74 74) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3647⟩,⟨⟨Z765,Z5253,Z765,Z765⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6614 u119 119),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2865 u52 52),(R Z7400 u89 89),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3874⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5624,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6832 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3138,(R Z7559 u118 118),Z3138,Z3138⟩,Z4900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4925,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1232 96),Z5744,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u98 Z2176 98),(R Z6903 u74 74),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3211,(R (R Z7714 u89 89) u119 119),Z3211,Z3211⟩⟩,⟨⟨Z347,Z5004,Z347,Z347⟩,⟨Z1489,(R Z6084 u118 118),Z1489,Z1489⟩,⟨Z2338,(R Z7090 u118 118),Z2338,Z2338⟩,Z3447⟩,⟨⟨Z651,Z5141,Z651,Z651⟩,⟨(R u96 Z1652 96),Z6324,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2480 112),(R Z7277 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3712⟩,⟨⟨(R u50 Z903 50),Z5304,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1959,(R Z6700 u119 119),Z1959,Z1959⟩,⟨Z2991,Z7458,Z2991,Z2991⟩,Z4754⟩⟩,⟨⟨⟨Z158,Z4941,Z158,Z158⟩,⟨Z1311,Z5852,Z1311,Z1311⟩,⟨Z2226,Z6950,Z2226,Z2226⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7778 u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z380,Z5030,Z380,Z380⟩,⟨(R u32 Z1532 32),(R Z6150 u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2360 48),Z7156,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3517⟩,⟨⟨Z679,Z5186,Z679,Z679⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6388 u119 119),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z7309 u75 75) u89 89),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3817⟩,⟨⟨Z989,Z5422,Z989,Z989⟩,⟨Z2018,(R (R Z6753 u74 74) u89 89),Z2018,Z2018⟩,⟨Z3037,Z7488,Z3037,Z3037⟩,Z4779⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4961,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1376,Z5954,Z1376,Z1376⟩,⟨(R u48 Z2259 48),Z7002,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3331,(R Z7824 u118 118),Z3331,Z3331⟩⟩,⟨⟨Z531,Z5061,Z531,Z531⟩,⟨(R u32 Z1574 32),(R Z6197 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2402 48),(R Z7200 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3572⟩,⟨⟨Z736,Z5221,Z736,Z736⟩,⟨(R u98 Z1848 98),(R Z6528 u89 89),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2754,(R (R Z7365 u75 75) u118 118),Z2754,Z2754⟩,Z3859⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5534,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u112 Z2065 112),Z6792,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u116 Z3092 116),(R Z7541 u118 118),(R u116 Z3092 116),(R u116 Z3092 116)⟩,Z4850⟩⟩,⟨⟨⟨Z293,Z4981,Z293,Z293⟩,⟨(R u96 Z1444 96),Z6020,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2308,(R Z7046 u74 74),Z2308,Z2308⟩,Z3399⟩,⟨⟨(R Z616 u75 75),Z5093,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1607 96),(R Z6238 u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2436 112),(R (R Z7246 u74 74) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3660⟩,⟨⟨(R Z773 u75 75),Z5261,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1911,(R Z6638 u119 119),Z1911,Z1911⟩,⟨(R u113 Z2924 113),(R Z7406 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3878⟩,⟨⟨Z1148,Z5679,Z1148,Z1148⟩,⟨Z2119,Z6848,Z2119,Z2119⟩,⟨Z3152,Z7564,Z3152,Z3152⟩,Z4906⟩⟩⟩,⟨⟨⟨⟨(R Z61 u34 34),Z4929,(R Z61 u34 34),(R Z61 u34 34)⟩,⟨(R u96 Z1241 96),Z5748,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2191,(R (R Z6912 u74 74) u118 118),Z2191,Z2191⟩,⟨Z3235,(R (R Z7724 u89 89) u118 118),Z3235,Z3235⟩⟩,⟨⟨Z351,Z5010,Z351,Z351⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6102 u74 74),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2342,(R Z7119 u89 89),Z2342,Z2342⟩,Z3455⟩,⟨⟨Z657,Z5145,Z657,Z657⟩,⟨(R u96 Z1656 96),Z6338,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2484 112),(R (R Z7287 u74 74) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3741⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5309,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1977,Z6708,Z1977,Z1977⟩,⟨(R Z2997 u114 114),(R Z7463 u118 118),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4760⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4945,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1327,Z5862,Z1327,Z1327⟩,⟨Z2236,(R Z6955 u119 119),Z2236,Z2236⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7789 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z405,Z5035,Z405,Z405⟩,⟨(R u96 Z1546 96),Z6162,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2364 48),(R Z7167 u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3524⟩,⟨⟨Z693,Z5196,Z693,Z693⟩,⟨Z1798,Z6397,Z1798,Z1798⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R Z7315 u75 75) u118 118),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3825⟩,⟨⟨(R u83 Z1017 83),Z5460,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R Z2028 u119 119),(R Z6764 u75 75),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z3047 u115 115),(R (R Z7517 u89 89) u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4799⟩⟩,⟨⟨⟨Z258,Z4968,Z258,Z258⟩,⟨(R u83 Z1404 83),(R Z5962 u74 74),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u112 Z2273 112),Z7008,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3337,(R Z7828 u119 119),Z3337,Z3337⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5065,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),(R Z6202 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2407 48),(R Z7207 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3615⟩,⟨⟨Z740,Z5230,Z740,Z740⟩,⟨(R u116 (R u98 Z1856 98) 116),(R Z6584 u118 118),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨Z2797,(R (R Z7379 u75 75) u119 119),Z2797,Z2797⟩,Z3863⟩,⟨⟨(R u21 Z1103 21),Z5541,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u112 Z2073 112),Z6799,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3108,Z7545,Z3108,Z3108⟩,Z4858⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4988,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1451 96),(R Z6035 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2314,(R Z7060 u75 75),Z2314,Z2314⟩,Z3425⟩,⟨⟨Z622,Z5100,Z622,Z622⟩,⟨(R u32 Z1629 32),(R Z6266 u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2463 48),(R (R Z7260 u74 74) u118 118),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3668⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5265,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1920 u97 97),Z6648,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 Z2936 113),Z7410,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3884⟩,⟨⟨(R u21 Z1164 21),Z5706,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2133 u97 97),Z6853,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3156,(R Z7698 u89 89),Z3156,Z3156⟩,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z4933,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u96 Z1247 96),Z5785,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2204,(R Z6918 u75 75),Z2204,Z2204⟩,⟨(R Z3259 u119 119),(R (R Z7728 u89 89) u119 119),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z359,Z5015,Z359,Z359⟩,⟨(R (R Z1518 u85 85) u89 89),Z6110,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2346,(R (R Z7124 u89 89) u119 119),Z2346,Z2346⟩,Z3462⟩,⟨⟨Z667,Z5157,Z667,Z667⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z6358 u89 89),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R Z7298 u75 75),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,Z3760⟩,⟨⟨(R u83 Z967 83),Z5362,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1990,Z6722,Z1990,Z1990⟩,⟨Z3006,Z7472,Z3006,Z3006⟩,Z4764⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4949,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1351,Z5870,Z1351,Z1351⟩,⟨(R Z2240 u75 75),(R Z6983 u89 89),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3321,Z7796,Z3321,Z3321⟩⟩,⟨⟨Z472,Z5046,Z472,Z472⟩,⟨(R u96 Z1556 96),(R Z6174 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z7183 u74 74) u75 75) u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3533⟩,⟨⟨Z705,Z5209,Z705,Z705⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z6498 u89 89),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u50 Z2746 50),(R Z7319 u75 75),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3830⟩,⟨⟨(R u116 (R u83 Z1024 83) 116),Z5476,(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,⟨(R u48 Z2044 48),(R Z6782 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3052,Z7531,Z3052,Z3052⟩,Z4805⟩⟩,⟨⟨⟨Z267,Z4972,Z267,Z267⟩,⟨(R u32 Z1419 32),Z5994,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2280 112),(R (R Z7027 u118 118) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3375,(R Z7846 u118 118),Z3375,Z3375⟩⟩,⟨⟨Z574,Z5069,Z574,Z574⟩,⟨(R u96 Z1599 96),(R (R Z6216 u74 74) u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2428 112),(R Z7212 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3619⟩,⟨⟨Z747,Z5235,Z747,Z747⟩,⟨Z1871,Z6594,Z1871,Z1871⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7391 u75 75) u118 118),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3869⟩,⟨⟨Z1133,Z5597,Z1133,Z1133⟩,⟨Z2084,Z6804,Z2084,Z2084⟩,⟨(R (R Z3130 u53 53) u57 57),Z7550,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4878⟩⟩,⟨⟨⟨Z309,Z4994,Z309,Z309⟩,⟨(R u96 Z1458 96),Z6046,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2326,(R Z7066 u75 75),Z2326,Z2326⟩,Z3433⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5107,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1644 96),(R Z6282 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2472 112),(R Z7264 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3677⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5277,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1927,(R (R Z6676 u118 118) u119 119),Z1927,Z1927⟩,⟨Z2959,(R (R Z7439 u89 89) u118 118),Z2959,Z2959⟩,Z4736⟩,⟨⟨(R u32 Z1203 32),Z5728,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2146,(R Z6864 u118 118),Z2146,Z2146⟩,⟨Z3176,(R Z7703 u89 89),Z3176,Z3176⟩,Z4915⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25017 ok25017)
