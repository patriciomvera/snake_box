import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s15733 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9076743917160580661260) (lf 90117) (lf 90117)) (lf 8523341879) (lf 974919) (lf 6346391609265000529936)) (node (node (lf 81605370651179753903570950) (lf 115455700910118) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 120410416439435) (lf 136905775538359) (lf 8043735265026314502172)) (node (lf 1318945) (lf 12544308438262711230546) (lf 3318163) (lf 725162012505718792)) (node (lf 16174686383) (lf 6241820701) (lf 3359055) (lf 17247830054))) (node (node (node (lf 2617434119) (lf 8707773007988211138574) (lf 2617434119) (lf 2617434119)) (lf 1564833) (lf 139104127639725) (lf 8043483061248158040088)) (node (node (lf 14228553880) (lf 891820485741428804) (lf 14228553880) (lf 14228553880)) (lf 112713566560397) (lf 2056315) (lf 6862999530218191224862)) (node (lf 125356406571173) (lf 135804653068499) (lf 3522833) (lf 891801246301208588)) (node (lf 2007221) (lf 8523603999) (lf 3539297) (lf 1107994370789785670))) (node (node (node (lf 1006739467) (lf 111055640772634) (lf 1006739467) (lf 1006739467)) (lf 1459212463857246212) (lf 62129856946281) (lf 7822131141761518780444)) (node (node (lf 84628054252200188107210760) (lf 945866979402203210) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 61028197523471) (lf 68727732084845) (lf 8043699237328807100446)) (node (lf 101166882300040) (lf 16711885015) (lf 3227941) (lf 1062938032275816462)) (node (lf 12416622745) (lf 729121) (lf 3277179) (lf 5534662808028219293704))) (node (node (node (lf 42333143965709) (lf 90166933110820) (lf 42333143965709) (lf 42333143965709)) (lf 119310502125765) (lf 2007157) (lf 8043564128240474112028)) (node (node (lf 85837127663781805736280076) (lf 135247849963624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 7583965201) (lf 1153061709118423230) (lf 8043618184630142189620)) (node (lf 1062952877965025420) (lf 138003542139091) (lf 3440961) (lf 10805428250)) (node (lf 4094074909) (lf 1876163) (lf 981891931754414110) (lf 6051171644292049518604)))) (node (node (node (node (lf 1589386) (lf 1107962482066784268) (lf 1589386) (lf 1589386)) (lf 12819325111) (lf 66528037642313) (lf 6715371526736136437776)) (node (node (lf 927828394321764490) (lf 1126015363751493670) (lf 927828394321764490) (lf 927828394321764490)) (lf 1679437) (lf 140204310421719) (lf 9298140883638609985564)) (node (lf 270353) (lf 16443416787) (lf 3482023) (lf 882794046778015752)) (node (lf 12550856885) (lf 14832853205) (lf 3277139) (lf 135250735710246))) (node (node (node (lf 13745036271623) (lf 1107963581578461198) (lf 13745036271623) (lf 13745036271623)) (lf 1515697) (lf 132507057627309) (lf 7527046284777389129752)) (node (node (lf 17044108140551) (lf 107759522349124) (lf 17044108140551) (lf 17044108140551)) (lf 114912724033677) (lf 69827243499579) (lf 7379535385880762466334)) (node (lf 3691372583) (lf 135804116164759) (lf 3424537) (lf 88520082128908)) (node (lf 11437512784544570728470) (lf 14967070879) (lf 3457393) (lf 111061479833674))) (node (node (node (lf 1812062219) (lf 7382286362) (lf 1812062219) (lf 1812062219)) (lf 1026937276696404162) (lf 140753663295664) (lf 9150296715071022415900)) (node (node (lf 32437673631771) (lf 1126010965705162826) (lf 32437673631771) (lf 32437673631771)) (lf 114912858300615) (lf 114852675792889672658288700) (lf 8855419026968287068190)) (node (lf 163831125213194) (lf 16711884953) (lf 3457321) (lf 88520753217558)) (node (lf 1531963) (lf 1827033) (lf 3416479) (lf 675614713446580232))) (node (node (node (lf 95118293049483) (lf 909817291662245924) (lf 95118293049483) (lf 95118293049483)) (lf 119310502109321) (lf 139104933028053) (lf 8043600157037493141532)) (node (node (lf 990895282853224588) (lf 1126035154961088622) (lf 990895282853224588) (lf 990895282853224588)) (lf 14027448465) (lf 1056889) (lf 8043708259921224646714)) (node (lf 7449468967) (lf 9224371956933029675210) (lf 3547567) (lf 909817295487451172)) (node (lf 8389107741) (lf 15906676933) (lf 6346364587667236257808) (lf 675616916899020812)))) (node (node (node (node (lf 2483134469) (lf 891790796242862094) (lf 2483134469) (lf 2483134469)) (lf 516153) (lf 16846250187) (lf 7527055287578597376016)) (node (node (lf 82209907429036952849072140) (lf 135247849914406) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 51132458688525) (lf 1117028513516011702) (lf 8043537107742221467678)) (node (lf 1319057) (lf 9003002018649834406084) (lf 3211535) (lf 88519813693448)) (node (lf 16241868980) (lf 16980353237) (lf 3539285) (lf 107762944901188))) (node (node (node (lf 22541666230281) (lf 882787997719232534) (lf 22541666230281) (lf 22541666230281)) (lf 1614019) (lf 9298240007368016167116) (lf 6346391615862070296604)) (node (node (lf 10256777044239291965446) (lf 909835983359918150) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 8707854109071898132676) (lf 140204578791643) (lf 7896044219945569435678)) (node (lf 22542605918217) (lf 5973401685) (lf 3244315) (lf 88520215707662)) (node (lf 3825655833) (lf 17114587343) (lf 3252619) (lf 10805428328))) (node (node (node (lf 5033385995) (lf 115455700910106) (lf 5033385995) (lf 5033385995)) (lf 113263121064130) (lf 16443662547) (lf 8043537106642709839900)) (node (node (lf 50031738724379) (lf 1098993765584797778) (lf 50031738724379) (lf 50031738724379)) (lf 122609439662223) (lf 9445872513900345000124) (lf 7600842277067709333544)) (node (lf 3020201997) (lf 67626206978075) (lf 3260715) (lf 90170758299674)) (node (lf 8254873627) (lf 1810641) (lf 3383707) (lf 882780300735184904))) (node (node (node (lf 918828892453707914) (lf 107759119400998) (lf 918828892453707914) (lf 918828892453707914)) (lf 972891882211803272) (lf 139104664461525) (lf 8043618171436002656284)) (node (lf 34636696870927) (lf 185823237144659) (lf 2105593) (lf 9150566947541339553850)) (node (lf 12752126127) (lf 1126020867820241098) (lf 3342661) (lf 1098968479837356068)) (node (lf 12685058205) (lf 15369543845) (lf 5829873768000938803216) (lf 1062926485121449996)))) (node (node (node (node (lf 1543577607) (lf 882783599270068238) (lf 1543577607) (lf 1543577607)) (lf 1056825) (lf 68727060930605) (lf 5829873772398985314328)) (node (node (lf 97316511015049) (lf 134148204118054) (lf 97316511015049) (lf 97316511015049)) (lf 114912724082885) (lf 113643749955257345633878072) (lf 6715398556030482104350)) (node (lf 1315079681447600132) (lf 47834326425623) (lf 3408145) (lf 738678858970333196)) (node (lf 1515701) (lf 6376087631) (lf 3440993) (lf 909835987185123398))) (node (node (node (lf 109961364504713) (lf 1062931982680129558) (lf 109961364504713) (lf 109961364504713)) (lf 1613893) (lf 9298240007367613317292) (lf 6862900449926877265948)) (node (node (lf 117659959230615) (lf 1098987168515031110) (lf 117659959230615) (lf 117659959230615)) (lf 1695823) (lf 9372081034554964132026) (lf 9297996769550045495326)) (node (lf 828759099802157192) (lf 5973286937) (lf 3473693) (lf 891801246435426318)) (node (lf 8120639529) (lf 778321) (lf 3506553) (lf 137449758998632))) (node (node (node (lf 13624270987) (lf 134148204068890) (lf 13624270987) (lf 13624270987)) (lf 57729259987013) (lf 2023667) (lf 9297933718055750565916)) (node (node (lf 10404369013426501148682) (lf 129749754937448) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 5436465229) (lf 115457138711704186634616894) (lf 8043618180232095678508)) (node (lf 103915460010125) (lf 50033349713947) (lf 3359031) (lf 111061479538714)) (node (lf 4094124085) (lf 1712289) (lf 878288799225069596) (lf 1062924286098735112))) (node (node (node (lf 43432789811215) (lf 945866977925742630) (lf 43432789811215) (lf 43432789811215)) (lf 1486237360290619402) (lf 2023543) (lf 9371783744745506291740)) (node (lf 855771900802154638) (lf 1089990970819895490) (lf 3227907) (lf 107762945105988)) (node (lf 3288702993) (lf 8389369947) (lf 3342667) (lf 108862456250406)) (node (lf 4228341807) (lf 860199) (lf 7895909104260166680592) (lf 7453376395475658784780))))) (node (node (node (node (node (lf 90119) (lf 1062926485121990668) (lf 90119) (lf 90119)) (lf 4228243487) (lf 974887) (lf 6862900443329807499280)) (node (node (lf 81605370723245044522893318) (lf 1062964968028782630) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 8634004080183119200394) (lf 140204444672215) (lf 8043744272225569259548)) (node (lf 270367) (lf 12544308438262711230532) (lf 3326211) (lf 88519813054472)) (node (lf 11879686313) (lf 8389369933) (lf 3457359) (lf 129753177489446))) (node (node (node (lf 4764917767) (lf 1062927584633618446) (lf 4764917767) (lf 4764917767)) (lf 1548473) (lf 139104396091621) (lf 6862900447727854010392)) (node (node (lf 14228553884) (lf 909834883848290372) (lf 14228553884) (lf 14228553884)) (lf 121509793849485) (lf 69827377979483) (lf 8043591150937750011934)) (node (lf 25841275035655) (lf 122609976631447) (lf 3211543) (lf 909815644810723340)) (node (lf 12685058213) (lf 14967070935) (lf 3178861) (lf 945866983227408458))) (node (node (node (lf 1812045835) (lf 115454224154650) (lf 1812045835) (lf 1812045835)) (lf 117111747322053) (lf 111225898279995991998988336) (lf 7895918118056491204636)) (node (node (lf 10330573028833030774792) (lf 1062960569982451786) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 61029271330831) (lf 68727329366109) (lf 8043708244528061857822)) (node (lf 828759099802157192) (lf 14564384921) (lf 3309861) (lf 88520216395790)) (node (lf 16711622837) (lf 1056849) (lf 3309947) (lf 639585916427550728))) (node (node (node (lf 42334217707533) (lf 90167335764004) (lf 42334217707533) (lf 42334217707533)) (lf 110514274869385) (lf 68727597867093) (lf 6862999529118679597084)) (node (node (lf 10478164998020239958028) (lf 137447141654632) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 14027448525) (lf 1153061708849987774) (lf 8043618185729653817398)) (node (lf 8707709976289488437388) (lf 122610245066955) (lf 3473729) (lf 90170758316068)) (node (lf 8389107765) (lf 1990891) (lf 878301994170105896) (lf 8707502790911056789516)))) (node (node (node (node (lf 872488965) (lf 1107962482066833420) (lf 872488965) (lf 872488965)) (lf 12819325087) (lf 66528037642281) (lf 6420241635954756255760)) (node (node (lf 927837190414786698) (lf 129749620686886) (lf 927837190414786698) (lf 927837190414786698)) (lf 44535388921869) (lf 140204310192311) (lf 9371927859933582409756)) (node (lf 1319071) (lf 14564368581) (lf 3514795) (lf 891801246032773128)) (node (lf 16308953269) (lf 14832853197) (lf 3293523) (lf 137449758998566))) (node (node (node (lf 13745036271621) (lf 82470351716374) (lf 13745036271621) (lf 13745036271621)) (lf 1515681) (lf 139104127590605) (lf 7600842268271616311320)) (node (node (lf 30238650343447) (lf 1098986069003403332) (lf 30238650343447) (lf 30238650343447)) (lf 130306960629957) (lf 1702428837122097210) (lf 7527109338470707314718)) (node (lf 3154436103) (lf 135804653068487) (lf 3473689) (lf 1062938032141598732)) (node (lf 16577405111) (lf 14967038159) (lf 3482023) (lf 115459526295634))) (node (node (node (lf 122891) (lf 135247849373722) (lf 122891) (lf 122891)) (lf 1026937276964839618) (lf 1153054011597390000) (lf 9297870667660967264284)) (node (node (lf 50029859676187) (lf 1107996566927294538) (lf 50029859676187) (lf 50029859676187)) (lf 114912858267791) (lf 114852675792889672121417788) (lf 9150566932148176764958)) (node (lf 163831125229578) (lf 1794139) (lf 3162411) (lf 141297311350806)) (node (lf 4094124059) (lf 1827025) (lf 3506557) (lf 7305586267904576503816))) (node (node (node (lf 112711552835723) (lf 1062939679261524004) (lf 112711552835723) (lf 112711552835723)) (lf 972891882211819716) (lf 139104933028021) (lf 7379535384781250838556)) (node (lf 17044242358287) (lf 14027432137) (lf 1056881) (lf 8043735281518988918842)) (node (lf 7449468943) (lf 999920078253867210) (lf 3178821) (lf 945846092506480676)) (node (lf 12685107373) (lf 15906676901) (lf 6715299469142098378768) (lf 675616917301673996)))) (node (node (node (node (lf 4630618117) (lf 909805195020779534) (lf 4630618117) (lf 4630618117)) (lf 499769) (lf 137454793089226) (lf 7600842263873569800208)) (node (node (lf 82209907429036952849072136) (lf 137447141605414) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 59928551710733) (lf 1144050111280234678) (lf 6862963501421172195358)) (node (lf 1351717) (lf 1761367) (lf 3244303) (lf 88519813742600)) (node (lf 16241868982) (lf 14832803997) (lf 3318163) (lf 1062957275004371012))) (node (node (node (lf 40133852274697) (lf 891795196571336726) (lf 40133852274697) (lf 40133852274697)) (lf 1630403) (lf 8855504637150434525356) (lf 6420178592157042720796)) (node (node (lf 118209782210711) (lf 909835983762571334) (lf 118209782210711) (lf 118209782210711)) (lf 8117504253868195217548) (lf 140204578791611) (lf 8043618172535514284062)) (node (lf 57727112241189) (lf 5973401625) (lf 3277083) (lf 738678859104550926)) (node (lf 3825639449) (lf 14966972575) (lf 3408249) (lf 8657944680))) (node (node (node (lf 614411) (lf 1108000964973576218) (lf 614411) (lf 614411)) (lf 117661167575234) (lf 2007283) (lf 6862963500321660567580)) (node (node (lf 32437673615371) (lf 1062964968163213394) (lf 32437673615371) (lf 32437673615371)) (lf 999913480378728646) (lf 9445872513899808129212) (lf 8043618178033072422952)) (node (lf 7315234853) (lf 52232909905947) (lf 3309867) (lf 10804838426)) (node (lf 16845873339) (lf 1810593) (lf 3408255) (lf 891787499989942280))) (node (node (node (lf 918828892453732493) (lf 107759522054182) (lf 918828892453732493) (lf 918828892453732493)) (lf 1663051) (lf 139104664461493) (lf 8855274910680699322396)) (node (lf 52228882915343) (lf 185823505580115) (lf 2105585) (lf 9298140900131284402234)) (node (lf 11812593806) (lf 1126021967331868874) (lf 3162443) (lf 1107975679092113444)) (node (lf 12684992669) (lf 909417) (lf 6420169578360718196752) (lf 76973196230668)))) (node (node (node (node (lf 2617319431) (lf 891790798524825614) (lf 2617319431) (lf 2617319431)) (lf 96718788214909369626001440) (lf 1639378441399271468) (lf 6346382606463792283672)) (node (node (lf 7674638256168252850316) (lf 135247849963558) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 114912724082829) (lf 9445854497302812229816) (lf 6862972508620426952734)) (node (lf 99517413531813) (lf 119311441748167) (lf 3440913) (lf 1157515273583230988)) (node (lf 1548469) (lf 8523604059) (lf 3473761) (lf 945864784204152902))) (node (node (node (lf 109962438246537) (lf 82470754910230) (lf 109962438246537) (lf 109962438246537)) (lf 1459212463857270853) (lf 8523751535) (lf 7379409283991684235292)) (node (node (lf 963870386419859607) (lf 1107994367904038982) (lf 963870386419859607) (lf 963870386419859607)) (lf 61028197556295) (lf 9298289549712696230074) (lf 9371783745845017919518)) (node (lf 101166882300068) (lf 8120901657) (lf 3490077) (lf 909815644944941070)) (node (lf 8120639513) (lf 761945) (lf 3539321) (lf 1126029660020228204))) (node (node (node (lf 111060205011083) (lf 137447141605402) (lf 111060205011083) (lf 111060205011083)) (lf 40136939708425) (lf 16846315731) (lf 6862972507520915324956)) (node (node (lf 1286173) (lf 1099008059235991656) (lf 1286173) (lf 1286173)) (lf 5436465169) (lf 115457138711704186097745982) (lf 9298140892434703007788)) (node (lf 130303739076749) (lf 67626072694811) (lf 3350935) (lf 115459526115354)) (node (lf 4094124077) (lf 9445732885817342951584) (lf 878304192388087836) (lf 74774173515784))) (node (node (node (lf 43433863553039) (lf 111057654333478) (lf 43433863553039) (lf 43433863553039)) (lf 120410416455883) (lf 8523817079) (lf 8043681221830785957916)) (node (lf 999903581619609750) (lf 1089990970954113218) (lf 3252619) (lf 137449759055994)) (node (lf 3288670225) (lf 6241869853) (lf 3391821) (lf 111061479538726)) (node (lf 4228341791) (lf 974959) (lf 8043483056850111528976) (lf 891789699013197836))))) (node (node (node (node (node (lf 141837671120900) (lf 76973196771340) (lf 141837671120900) (lf 141837671120900)) (lf 8523341871) (lf 581671) (lf 7526983229984559317008)) (node (node (lf 113810124972175) (lf 115456103563302) (lf 113810124972175) (lf 113810124972175)) (lf 8634058123378647646346) (lf 140204444672183) (lf 8855419025868775440412)) (node (lf 270365) (lf 121510330785989) (lf 3350935) (lf 738678858701897736)) (node (lf 16174686381) (lf 6241755165) (lf 3162451) (lf 10805428262))) (node (node (node (lf 4765048839) (lf 78072708399118) (lf 4765048839) (lf 4765048839)) (lf 1548465) (lf 139104396091597) (lf 8043492068447412797464)) (node (node (lf 116560313417880) (lf 945863681269973060) (lf 116560313417880) (lf 116560313417880)) (lf 130305886871693) (lf 69827377979451) (lf 6863008537417445982238)) (node (lf 3154452519) (lf 135804116164807) (lf 3277079) (lf 945844441829752844)) (node (lf 16443154597) (lf 14967070927) (lf 3244397) (lf 111061479784522))) (node (node (node (lf 106507) (lf 6979633178) (lf 106507) (lf 106507)) (lf 954875284611965122) (lf 111225898279995991730552880) (lf 8043492070646436053020)) (node (node (lf 10268893321) (lf 111058057232458) (lf 10268893321) (lf 10268893321)) (lf 100948774286038799349235726) (lf 114852675792889672658419804) (lf 8043735266125826129950)) (node (lf 3959808045) (lf 14564368585) (lf 3326245) (lf 1107974028549603342)) (node (lf 16711622825) (lf 106390194915959185433296928) (lf 3375485) (lf 639585921259388936))) (node (node (node (lf 42334217805837) (lf 882795693897973796) (lf 42334217805837) (lf 42334217805837)) (lf 119310502125705) (lf 68727597867061) (lf 8043591149838238384156)) (node (node (lf 12684861581) (lf 1126034055449444456) (lf 12684861581) (lf 12684861581)) (lf 14027448521) (lf 1056895) (lf 8043681238323460374586)) (node (lf 1433647) (lf 138003676356819) (lf 3506497) (lf 882795697723179044)) (node (lf 4094009373) (lf 133056612303042) (lf 981891932425502760) (lf 7231799293808627335180)))) (node (node (node (node (lf 2483101701) (lf 675618011981463566) (lf 2483101701) (lf 2483101701)) (lf 17114325179) (lf 16846266603) (lf 7600833256674315042832)) (node (node (lf 927837191354318991) (lf 7382827046) (lf 927837191354318991) (lf 927837191354318991)) (lf 59928551710789) (lf 1144050661371822294) (lf 6420223629252828135454)) (node (lf 1319069) (lf 14832804037) (lf 3547567) (lf 909815644542287880)) (node (lf 12483739828) (lf 14832853149) (lf 3342675) (lf 891820489163980868))) (node (node (node (lf 22541129293829) (lf 1062931982679588886) (lf 22541129293829) (lf 22541129293829)) (lf 1450145) (lf 139104127590573) (lf 8043618169236979400728)) (node (node (lf 47830836387863) (lf 1126007667170279492) (lf 47830836387863) (lf 47830836387863)) (lf 121509793800333) (lf 140204713140467) (lf 7600896314765679738910)) (node (lf 10846928735012546469894) (lf 135804116066455) (lf 3490073) (lf 88520082178060)) (node (lf 16577454263) (lf 17114587351) (lf 3506545) (lf 115459526344786))) (node (node (node (lf 5033287691) (lf 137447141064730) (lf 5033287691) (lf 5033287691)) (lf 1630279) (lf 16577896691) (lf 9371657643955939688476)) (node (node (lf 32437539397643) (lf 1062964968028962898) (lf 32437539397643) (lf 32437539397643)) (lf 122609439695047) (lf 114852675792886373586534460) (lf 9298140884738121613342)) (node (lf 1417261) (lf 51133398278171) (lf 3195179) (lf 1062938032812687382)) (node (lf 67624059232283) (lf 1826977) (lf 3539325) (lf 74773770321928))) (node (node (node (lf 774704907479523466) (lf 90167336304676) (lf 774704907479523466) (lf 774704907479523466)) (lf 7969930299079227113608) (lf 136905641205941) (lf 7527109337371195686940)) (node (lf 34636696870935) (lf 16174948553) (lf 2105599) (lf 8043744288718243676218)) (node (lf 61026049777679) (lf 1126021967399051474) (lf 3227973) (lf 90170758856740)) (node (lf 12685107357) (lf 16443547845) (lf 7526956208386795044880) (lf 891789696731136012)))) (node (node (node (node (lf 4630814725) (lf 78072305205262) (lf 4630814725) (lf 4630814725)) (lf 499761) (lf 1941613) (lf 8043618164838932889616)) (node (node (lf 82209907429036952849055752) (lf 129749754937382) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 59928551661581) (lf 113643749955258445950812216) (lf 7527046288075924013086)) (node (lf 1315075283132653572) (lf 48934106587159) (lf 3293455) (lf 725157614727577612)) (node (lf 1482805) (lf 16980353181) (lf 3375457) (lf 107762944950340))) (node (node (node (lf 92919001391241) (lf 891795196973989910) (lf 92919001391241) (lf 92919001391241)) (lf 1663171) (lf 9298240007368015970476) (lf 6641539521041959993372)) (node (node (lf 100066162573463) (lf 1062958370959196230) (lf 100066162573463) (lf 100066162573463)) (lf 8707854109071898132620) (lf 140204578660539) (lf 8855274911780210950174)) (node (lf 57727112224777) (lf 8120901717) (lf 3391773) (lf 88520215805966)) (node (lf 8120639541) (lf 778333) (lf 3424633) (lf 17247879272))) (node (node (node (lf 9597722763) (lf 129749620686874) (lf 9597722763) (lf 9597722763)) (lf 117661570228418) (lf 16846348531) (lf 7527046286976412385308)) (node (node (lf 50031738740763) (lf 1108000964973805650) (lf 50031738740763) (lf 50031738740763)) (lf 999913480378728590) (lf 9445872510601273245884) (lf 7527055302971760164908)) (node (lf 7315234829) (lf 52232909840411) (lf 3326251) (lf 107762944606234)) (node (lf 16845889723) (lf 1777873) (lf 3506559) (lf 909801898499457032))) (node (node (node (lf 1171471) (lf 108858631045158) (lf 1171471) (lf 1171471)) (lf 1486230763086635018) (lf 139104664330421) (lf 9150422815860589019164)) (node (lf 52231030431771) (lf 185823505596499) (lf 3162371) (lf 9371927876426256826426)) (node (lf 104465417232526) (lf 6241869909) (lf 3244363) (lf 1125990077601628196)) (node (lf 16980091053) (lf 974953) (lf 6862891436130552741904) (lf 882782499758440460)))) (node (node (node (node (lf 1543626759) (lf 891790798927478798) (lf 1543626759) (lf 1543626759)) (lf 1564857) (lf 132507057873101) (lf 6862891440528599253016)) (node (node (lf 12080873624) (lf 137447141654566) (lf 12080873624) (lf 12080873624)) (lf 121509793849541) (lf 1153058410315055288) (lf 7600842271570151194654)) (node (lf 98967590600869) (lf 135804250415315) (lf 3457297) (lf 88520081588236)) (node (lf 1482917) (lf 6376087583) (lf 3490145) (lf 108862456528966))) (node (node (node (lf 109962438312073) (lf 1098960780235964438) (lf 109962438312073) (lf 109962438312073)) (lf 1459208065542299652) (lf 69826572574799) (lf 7526983236581629083676)) (node (node (lf 117659959279767) (lf 1126008766681956422) (lf 117659959279767) (lf 117659959279767)) (lf 43435743043599) (lf 9372076526007534436538) (lf 8043681222930297585694)) (node (lf 96768365985928) (lf 14564384981) (lf 3490079) (lf 945844441963970574)) (node (lf 12416639145) (lf 761937) (lf 3187075) (lf 137449758998638))) (node (node (node (lf 1155085) (lf 135247849963546) (lf 1155085) (lf 1155085)) (lf 57729259970569) (lf 2056435) (lf 7527055294175667142684)) (node (node (lf 33537051025421) (lf 1126029657402867816) (lf 33537051025421) (lf 33537051025421)) (lf 5436448785) (lf 115457138711701987074490430) (lf 7600878309163263246382)) (node (lf 846773498580074636) (lf 67626072629275) (lf 3375425) (lf 141301337702426)) (node (lf 4094124061) (lf 1925349) (lf 981891931620196380) (lf 1125974681821446152))) (node (node (node (lf 43433863667727) (lf 111058056986662) (lf 43433863667727) (lf 43433863667727)) (lf 113813212455051) (lf 69827109511255) (lf 8043699236229295472668)) (node (lf 999903581619609742) (lf 1744981) (lf 3260675) (lf 725156514947497992)) (node (lf 7583703057) (lf 6241820749) (lf 3457357) (lf 115459526115366)) (node (lf 8523341883) (lf 909383) (lf 9150287701274697891856) (lf 891789699415851020))))) (node (node (node (node (node (lf 1597579) (lf 1098955282677825548) (lf 1597579) (lf 1597579)) (lf 8523341855) (lf 8121098345) (lf 8043492064049366286352)) (node (node (lf 783713206245908618) (lf 1108000964973576230) (lf 783713206245908618) (lf 783713206245908618)) (lf 8634058124478159274122) (lf 136905775308983) (lf 9150566931048665137180)) (node (lf 270361) (lf 14295916741) (lf 3449251) (lf 88519813152776)) (node (lf 11879653521) (lf 8389369885) (lf 3227987) (lf 17247879206))) (node (node (node (lf 1122313) (lf 1098956382189453326) (lf 1122313) (lf 1122313)) (lf 1548449) (lf 139104396091565) (lf 6715371531134182948888)) (node (node (lf 1237015) (lf 1062957271447568452) (lf 1237015) (lf 1237015)) (lf 130306155323589) (lf 68727731871803) (lf 8043600158137004769310)) (node (lf 2751782919) (lf 118211661586583) (lf 3408153) (lf 1157540562351046668)) (node (lf 1499191) (lf 17114587355) (lf 3285391) (lf 1062960573539254346))) (node (node (node (lf 5033271307) (lf 129749620146202) (lf 5033271307) (lf 5033271307)) (lf 1026932878649893058) (lf 111225898279994892218925104) (lf 8855148809891132719132)) (node (node (lf 7969822190145161576584) (lf 1098989367538286666) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 100949364644900102929432590) (lf 114852675792889672658419772) (lf 8043744273325080887326)) (node (lf 163830319906826) (lf 14564368537) (lf 3211559) (lf 945844442500841494)) (node (lf 16711622809) (lf 1827037) (lf 3391869) (lf 9076437670186895654920))) (node (node (node (lf 81000834017453136196747268) (lf 891802893152731172) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 114912455598217) (lf 139104664576213) (lf 6863008536317934354460)) (node (node (lf 14832345229) (lf 1108015258624966764) (lf 14832345229) (lf 14832345229)) (lf 16174948559) (lf 1056893) (lf 8043699252721969889338)) (node (lf 3154436111) (lf 138003407855819) (lf 3522881) (lf 891802896977936420)) (node (lf 8389107757) (lf 16443613413) (lf 5756068777307456864272) (lf 7305586270103599759372)))) (node (node (node (node (lf 4630585349) (lf 8707601871202370748430) (lf 4630585349) (lf 4630585349)) (lf 12819292319) (lf 15906726091) (lf 6715398548333900709904)) (node (node (lf 9346855575561) (lf 134148204068902) (lf 9346855575561) (lf 9346855575561)) (lf 42336231399437) (lf 1144050661371822262) (lf 6862945487022662680606)) (node (lf 1319065) (lf 16443416773) (lf 3178765) (lf 945844441561317384)) (node (lf 16241836212) (lf 14832804045) (lf 3391829) (lf 909834887673495620))) (node (node (node (lf 22541666164741) (lf 82470754369558) (lf 22541666164741) (lf 22541666164741)) (lf 9445588753034933305504) (lf 139104127393965) (lf 6198817663272125448220)) (node (node (lf 10256632915856673923078) (lf 1107993268392411204) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 130305886822541) (lf 140204713140459) (lf 7822257243650597011486)) (node (lf 1384489) (lf 9076798002144061571222) (lf 3522841) (lf 1125988426924900364)) (node (lf 16577388695) (lf 14967038111) (lf 3539313) (lf 1126015366369067090))) (node (node (node (lf 221195) (lf 108858631045146) (lf 221195) (lf 221195)) (lf 118211393167559) (lf 16846332147) (lf 6862945485923151052828)) (node (node (lf 50029725442059) (lf 115456103743570) (lf 50029725442059) (lf 50029725442059)) (lf 113813078204559) (lf 139105067245805) (lf 9371927861033094037534)) (node (lf 3288702989) (lf 51133398212635) (lf 3244331) (lf 88520753266710)) (node (lf 4228341787) (lf 1810649) (lf 3359103) (lf 74774172975112))) (node (node (node (lf 918820095555379338) (lf 1098968476817358884) (lf 918820095555379338) (lf 918820095555379338)) (lf 972891882211819656) (lf 136905641074869) (lf 7822257242551085383708)) (node (lf 52228882915351) (lf 1728595) (lf 2105597) (lf 8855419042361449857082)) (node (lf 104465417232526) (lf 1126021967399051466) (lf 3293509) (lf 90170758905892)) (node (lf 16980091067) (lf 16443547813) (lf 8043465042451602014224) (lf 76972793577484)))) (node (node (node (node (lf 1006706695) (lf 78072707858446) (lf 1006706695) (lf 1006706695)) (lf 466993) (lf 68727060930637) (lf 7600977371862391160848)) (node (node (lf 79724190736521) (lf 1108015258624950310) (lf 79724190736521) (lf 79724190736521)) (lf 100344827939109294114947084) (lf 113643749955258445145505848) (lf 8043555122140730982430)) (node (lf 1315079681179164676) (lf 52232641470487) (lf 3375377) (lf 88520081489932)) (node (lf 1387172460931514421) (lf 6376087639) (lf 3408225) (lf 1126007669787672644))) (node (node (node (lf 92369178460297) (lf 909809595080851478) (lf 92369178460297) (lf 92369178460297)) (lf 1728707) (lf 9298226494919463764140) (lf 6715326497336932417564)) (node (node (lf 117658348617879) (lf 108859033976902) (lf 117658348617879) (lf 117658348617879)) (lf 8707854109071898083468) (lf 9372081034555501002938) (lf 9150422816960100646942)) (node (lf 89464347826477860678565896) (lf 5973385241) (lf 3440925) (lf 882794047180668942)) (node (lf 3825541145) (lf 778329) (lf 3449251) (lf 135250735710312))) (node (node (node (lf 13624254603) (lf 7382827034) (lf 13624254603) (lf 13624254603)) (lf 1646665) (lf 16577880275) (lf 8043555121041219354652)) (node (node (lf 10404368998033204142090) (lf 1126015363751723090) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 999913480378695822) (lf 115457138711704186634747966) (lf 7527109346167288709164)) (node (lf 97318390243469) (lf 67626072694859) (lf 3391797) (lf 108862456250394)) (node (lf 137451705696443) (lf 1777825) (lf 3539327) (lf 909801898902110216))) (node (node (node (lf 25840603766799) (lf 108859033698342) (lf 25840603766799) (lf 25840603766799)) (lf 1486237360156401674) (lf 9298262528114529304756) (lf 9297996768450533867548)) (node (lf 86441664369572614550765582) (lf 1089988771796639938) (lf 3195139) (lf 88520082333708)) (node (lf 12752117902) (lf 6241869901) (lf 3293515) (lf 107762944606246)) (node (lf 4228341815) (lf 860231) (lf 7600761199080276983824) (lf 9076680866765797359628)))) (node (node (node (node (lf 2617368583) (lf 909805197034340366) (lf 2617368583) (lf 2617368583)) (lf 1564849) (lf 132507057873069) (lf 7526974227183351070744)) (node (node (lf 14228357272) (lf 891820485338775620) (lf 14228357272) (lf 14228357272)) (lf 130305886871749) (lf 1153058410180837560) (lf 8043564129339985739806)) (node (lf 125356406538405) (lf 135804250415303) (lf 3490065) (lf 882794047046451212)) (node (lf 16443154597) (lf 8523604055) (lf 3514795) (lf 108862456578118))) (node (node (node (lf 1138699) (lf 1107967979624923158) (lf 1138699) (lf 1138699)) (lf 1459212463588810756) (lf 69826572574767) (lf 7600770212876601507868)) (node (node (lf 10330573028833030774806) (lf 9076897071433748742214) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 61028197556239) (lf 2072701) (lf 7600977379558972555294)) (node (lf 101166412497032) (lf 14564384969) (lf 3178789) (lf 88520216346638)) (node (lf 16711622839) (lf 1056857) (lf 3219847) (lf 630578721601978376))) (node (node (node (lf 24740957921293) (lf 945846087204519972) (lf 24740957921293) (lf 24740957921293)) (lf 114912455614661) (lf 1990867) (lf 7600842270470639566876)) (node (node (lf 51129237069837) (lf 134148204118120) (lf 51129237069837) (lf 51129237069837)) (lf 5436416017) (lf 9445881521099733975230) (lf 8043618181331607306286)) (node (lf 1062952877965025444) (lf 121510733439179) (lf 3408193) (lf 10805379098)) (node (lf 8389107771) (lf 1990885) (lf 878304192522305566) (lf 1107960283043577864))) (node (node (node (lf 81604190059559036492267526) (lf 1126010965704917030) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 120410282221707) (lf 140204444672243) (lf 8043708243428550230044)) (node (lf 8191210140627843072142) (lf 64327135158341) (lf 3293443) (lf 725157614459142152)) (node (lf 11879702697) (lf 8389369941) (lf 3539277) (lf 10805379110)) (node (lf 4228309023) (lf 909351) (lf 6198817656675055681552) (lf 909804097522712588))))))
set_option maxRecDepth 524288 in
private def p15733 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd2c47f4999830a112a2dfc5bf09b5265e2ba8276932b067c0c7499385e2264612b831304a525fe4bf8578931f116c17c82f706360d924c6c1bf0935262e1318252931325cc120498788b60c1c17b82f9048a0c6c12f8364927f24fc13a436586c20d941ed498592e608f24c1c27912260bca28ac5150aa526060a38907123525fe282814692fb098c496497b8376159a25cc25f04a112de25c83e3096d259e098896692f3004408c494d801a25324bbc53d043525d64838146807b031401e49738ad600124b8c1a7032525be0b3814692db12b41f2496b839205224b3c00d0229259613c895f8626257615c825492b70d64128825305720c4c13c89130b91254e27c800511de14fc0a481190cb3072432c494d803213fa49fc25712670ae4128491b80220452487c50b0ba924060aa829308351a2e14982748cb306540c845c986b20bd22d8c3f5111516ae21a85968b3b04142ce45a785be2592124c23104911476083851c8b4b041434545a1820a243a2cfc33712a5166e19b89668ab7139c4ae449989d2126224bc4e9092d038608280e089b3139426c44db89ca136a26bc4e509ad12562748494898f139c263409582120252048c1090121030e08380c2817f041c05f40c1820e0302264c4e70991133627384cc898b139c26244cb89ce132a221c4eb088514f62cf853c8a07156c28145838b56160a2bec5ab0af915ee2e4857a8a67169c29945998b6216921e2c5a10789165e2cd83c48b2b16641e245658b2e0f122b1c5950789086e2b2821a89eb158c10d400589ea0012281c503000913de27b80048b9f08c447940938212024a07bc10301ed15a611b895e89e708c44ad44f182122532277c4eb127d09b61a2826c89db043432c42eb85d624ca123c231048d026e088809a81d304340744283846a0a0a07fc10b01fd03ee08580fa889313cc224424584620912125c23104950bde11b82f684a708cc12942518466094217cc23705f10bee11b82fa850f08d41434285846a0a1226ac4ef09a9127e278849e89c713b4271449d89e2127224dc4f1093503f608580fc89c313b427044df89da137a269c4ef09a5134627784d08acf086c1e285cf0acd15762ae821a82ef086c2b4856682e705cc10f81768b27012448044fd89fa001228ac5930a2917062d385c08db7014c48d46178db2129436d46118c22185c03e860492d30674051490181d60074289c083000a24042894967820a06dc0614965806605e402f85d088cf119c23883e492c70bac1c583da888b13ac222496189de070c235849a92bf116417d495d83d2132a4adc3e9048d038e0848061070a038a4acc10503ca017c071495788a208dc18482f88a3b06ec19d83c50a3a02fa283c10903760cec28380928493091412483e90569149e293823e8373015c16a4137837204da150c2a112ab015c0374953870210e228fc59f0a3d25360be82e101211a2e1c3894d0d16133237ac327016d1a2e2e5853b8b3e14ea33cc44d07c9193637a868b0cf2035432646f592a61aec06586f49217090c15b44479216111a4a9c0d101921b3a4a8c1d10291250613180388b6f041407145498b56152221cc107087114a62db85288ac3158410d45d1820e250228dc5290b6e146a2acc5d10ab114b62cf852c929f0164004494d83d2038a4a5c3c50a3b14a42db85988a13142428e494984620fa41254439818610e4071494785aa09524a2c0c5017116a611885a892770fbc08f45a9861e2512290c93b022d14362868520834b0fbc0d281208a6b08f4293c93b022910e629a85c90a4d10d628485a887bb10e41ee8434928b0fb4125494380ae00224a0c0950a0f146c2838529018524fe0be82e1088d171e2e485c686030c042c785b2927b005412085710a8a046249dc5430adf164c2b7452f8a1a14ba49cc2f50b1300142c485a709f924de27683b107b519661c680e883cf079c0ef81db0cb1079e32981e70ced09b6175826c8b3b16740714935889e0f92136c24304d924ce121838f0565112e279844a9263059c096455f8abe086a497c3f90fe924b611882488b7f16fc10d492b88b206422e7c50d0b4116d628385b48b3b0f1429a85c90b2d163e2e4858e8a17142c2ce83c48b7f15742c3c5d10b9d148e2df85228aaf17242ab453185e603642c385b10a6124a620684368e371c6c38c822e924f090c18849258236050a491c24304e124861198008921308c4484491f8a66169c2a8491d833a027248dc27511fb23f40a4491987d20f9248bc45d07c9031e08780c681f3042c10580f8922b09dc489c5750b0d24462d8851289bb139426e490f89ce0e1c10d80e30abe24362e485349217086c2d485ab0ac5242618382f88b7b11641f245818ba2160212ac23304a9168e2de85a28a4b169c2924903920609e227cc4f90009155602581670295141628285548a03154c27fc0050a0213fa288c5bf0a2115d62d885748a9f005408c44fb8a9e045427d85408a8b14142a249078a7e152a2c2c56b0b0923d600288f50231162e2c9858a8a7f16f429f450f8b7a143a482c277120700142ba89018b6213e247fc05304ed23ee47d823c91fb154c2bbc5930aed23ee2b9856b8b7a15aa47cc11711ef001447ac53f0b7a13d2479c055001123c6027814a91df16c42a745478b7e151a476c04f02d2052a475c24f04d5) (q (ReplayFast.packedGroup 6 0x118408081770b76101c24c4497821a04442fd822d07b2185c34381bb08961a140be84e9021619140fd8331020219341d081cb02ee175c19ac47b09b106a6085810d0c8a07ec30b81df03521a1c25f81bb06760cd425b84e7021a04442fd83cd02020f64116822108961a140be81770b76130c24b847909c5130e086822d07b2112c2038684866b139c08681110bf6042c3228331079a04041ec822d04421eec19a84df0c9a0e84261844b0d0a05f422085be8987042c08686450742139c08885fb02022804342817d05c205dc2b385bb0986126219ac47906621eec273810d022217ec1eb810b02020f641e9822d08961ee4342844102fa102420b81770cf619f42eb85bb09ae125419a864d08c21a04121831108b2064c24585688353077c27384bf0216043432281fb022217ec30b833107ae08ac08083d9045a06a425b864d0f76112c24e849f0f721a1423c8461088205f426b85d30bae171c0bb84c903660dfc332855988de1a020d4c3cd0442138c0ef84e70216043432281fb022217ec30b810107b208b423c84850cd202ac0d8844b0d0a05f42ae855903510cc61e682210942138419846d78222042c301817d0d6919d6085810d0d6e032c33a46238216043436b461d82160434087861d0196188a376c68701921b2a312c0c9070e1b3230bc10b021a043c31280c90c41137627481bb067626e424b433187a6089c25084d30222042c08683d90c9a27f4251861513fe0cc40bc817d0c2e26643774331821a19c41e982270942134c379838703d2042c35983a1040e139408083d9045a0cc40bb85d709ba11e4376890f88961bba376c101021e18b4088861507ae08ac170856706761274378433182161acc1d08207021e18b4088861509ca0f5c1158101036206ec0d986e30de21b8450086ef05c212740e18479090e1bac26e86ed0662243a500c3d9045a112a4ffc10b021a19341e982270942134c4fe84a307b208b4225843b0ddd25de05581b112ee03da4fec10b021a12a425289be8947042c08684a30daf1b5c35c49b5845a089c086811113690bc6128825504ae0c4c17849fb82a204524b7c3ff080a0fe445b4463809625ba19ac33508c612520e1c1c308de127a4fcc04f0a0527de12982e504a925fe4838118889b11344bf49f588aa103425e493b881a113c26784ba91fb01140aa829311f91ede17e80a281ff082409080ff12751e263c483f90f6d27ce0b8808693df0ff439649d78222043403747a18f4201044f747a18e2a010c398440188021e842018778880310142008788800300044eb49f187fe1e7a4f7c0490e2d27b6088810f006d0226088810b059e02224f5c12f006d1e363c683fd0f2927a63cf83ff0ef1279e098853484f7278c088810b021a00fc02589e7009e011438b806f04f602224f3c04f0e611cee4f3873b00921d624f3c051009a1cc24f2c3ff0e851bd6085810f0de9278e029804f0eb10f3e1e7871c93c31e6c1fe87ac93bf14a42b049dd83d21322380c0ab0e01146e38e83ff0e5912ce17e81950149111625984e0879f1014390425984ba096438543cb800e061c0bf808a879305f41708444875306ec19d80c10a36024a191c23104660f3c1e8826a841f08c411983cb079209aa105c1bd02fe050207cc1bb092902ce22f80b3032603e410580fd06460ea2059c45f041e02cc07e83a987520bea19ec345067a094a0abc15702b208ba178c2f10b0b161411f428380b20b3c14149db87e2047a4ebc2ff13ad276625b84bd089e13524d2c25104aa244e1d18912930f1e1c264496385da11220d1c1a3130d02e619680b889030d5c2404913867e258a240c27905eb244c17a41bf837e269424f848112fd0ebe14e826107b503fe0de81ea8167083c05983af01fd07ae0c181eb045d2476086810f1239275e120858505e52756086810f013d0b9e22f82f683030b9c0c0844893a70d9c14249d188ba0642293c0150a4d273e22e818e939b01642088284934706fc24f498d890e26321e0c3bb077e0f0425281fd1345272e194845705ed07160e2849e81c30e1c2e3890d0996074407041b5836a119424a498781ca02721a4c349093d257e1b3845b05f10e2e1c5838f05f1020e00e85110a46020c4af80b08f031e044c3498f8f02263a1b2c78106c9258e3c0896287b71e041ed422f8f0208ba4dfc9c50d991b5e06586768a430054290823e8cfb19f436080c90dcd195636b865501921a5236dc9bf0ca91a5e0aa86da8d2718c434b80d10d25272604b8038936309e415c89b104a9271e0e8814a938b1bcc06486889387054c4a949c1864e0bea4dfc0cb0d29168e2d18572937b0d6417949bb80a209e211ec015047926e62da859491fb23f447f46bb89461aea4dbc049130926d60af806c84eb05ac13a495b80a2256a4d9c47909b126c618982f4935f046c0af49ad802a090229ac0150a6926ae16a825084eb014c13a48fb802a23ea4bfc3e707c909d64bf8274935314040a545c181d6020a2a8c5c10aa11ed61f583e48f0f171c2b247818f0e1e043da478787e60fe43c3478187fe1e0248dc1510a7e246a4d3c045028d26960df849c83e303a40f880a083db0e4c0f680e88e9711740ce81908e931d2c3a4822e934713244d0c5c70abd267e2808148933b13f429980d68e4f1c9c392822e8ebb1d743ad822e9337) (ReplayFast.packedGroup 6 0xe6c1aa83530732190c326863f09c6138424481e308220f9425d84d508e211cc05240bb8222042c1ec822d0176180c22083d9045a112c066861d035219d419d81010216043405d863906f60804180864d0736142c2d681110c061ad41a7843b07910d3e08580bb019a06a433a84070d690c06066861d035219d4085810d017618e41bd83cd02020f6411682210602112c27186b508f2101c26e43398a5e030a180c0cd035219d4085810d017618e41bd861d072e0d541a983990d621ab419d810b0bbe0f3411383d30442138c27084790912078c20884bb07ca1354230847101f20c0435741e3879a0f6416983250f4506a6100810b01760334086849503c606a41cb839b0d62058c3264201821602ec1ec822d09d60d3a0f1c10b0176043431c80cd0c3a0f5c115833706660ce435786b10d52058c3268a010dae137c24e849f0386121c23486a10d4a188c0f181b30402168226fc10b0222180c086863907b20f4c02e806112161aaa24ac10b0222180c1ec822d08830b841a741a9819a042c08680bb0c720dec080850b0aca0f142e5890d0b1e14bc0d4434f88961ad20d4c0cd0216043405d8639019e0dec30e833107ae08ac0d48461093d06a608581110c06043431c822707a6277435c84d508d211ac35786a1036607842dd85be81770334086822707a6043c0d484d50176135c33a40bb821a03340658a010ce60e7408580bb0c9a139408885f505c20f4c11381a909aa118426989d9082218740dd833b080e04043d28499069e26e20d4c10d019a032c500867301760cc409bc4b70f761ef422087b88177043406680cb07b208b405d844b0ce502ee06680cb079a043411084e309c211e405d8675026e0de433b84af035104de066861d067606ec088810d019617d4170817d09d604dc1ce8101044e0f4c11684dd0ace142c20585b90c9e125423084d50c46079c0f189af0cc502ee110810d01961874115810b044e08b408781f902c6199c05d80ab0e9a1d3c2208748835304342ed822707a60de41ba86770cde119c26a4137821a03340658203092e196a066c0cd07b208b4487810f019a18b409b86f1067606ec0d4810d0ce2044430a810b0d660404113822d02fa0b8426f80f503c2079406e86e10db2174401889af0da5137e087862d0222185408586b301e203b410181ff07521b7c371820b804e00c410586d281eb03d4170817d0ace086c06f851f0a5a13c407580be81eb05f407a44c382fa0cec0dd81e9098603d607a80ef043614b405f44c383d20e1c170817d067606ec2b380ed0a3904de0d480cd021e18b408681110c2a042c359833107ae137c09b81b7036206cc36986e30dc228040fc86ef0c9a0b841d081c5021e18b4086867102161acc080846108de11ac37589c507020cdc4c341a9819a0f6411684eb121d04de066852b09be04dc087862d021a19c4088861502161acc19883d70456040410d855f0a5a171c26186d30062166c37581a9093d130e066852b09be04dc08886150662280426182e10ddd14ae08586b3021a081c0ff864d03f21b8a26fc10d019a19c408586b3044e0f4c0f081e90dc2137c4e244c3821e18b4086867102161acc1eb81010436157c29685c7038a06a43758381066e159c07780be890714b419c85ba8353118423489c5070e132209bc1110c2a05f450086ee819b0cc4088810b0202043430b81a90192077430380cd076e0efc1dd833706660cec36286c70d9604dc0b1864d02f611940bb817d0ab911961eb810b036e06cc34886a308de07120bdc3d70456042c2eb85cd09b211e424d846108d211920b1c3cd0442120c2714137821604340fb81fd0d4e07e432640cd821606a406481110c0e077430b8101021a0334348803102f606dc2b4864d14021b2427582e1098607dc35381f90d96102c2e881b702f600c4085810d044e08b402e805f0d26030c0b1852b0226152409b44c3836e130a2b4c617036e044408580c90c0e077408084e503fa130a066c10b0352032408886070c2e0cc4080810d044e0f4c2b480cd042206c40dd81b30d4e1b2c3518a010d920b840fc864d090a11e424386c7073e13642ea850b0c4a137e23584d4890b0f5c115849c83f30f34110848509c503360d480c9021603340fc869f092f08b41108170819b06a406481110216181c1ec822d019a05f426f40cd835203242b4810b03ba0cc41eb810102ee173424b86a3019a1b2c0e2846108d61894232c4c90d9903360d480c90216125c35186170222181c080856903ba1584294821b0b762804364853b02ee16442e680cd044e0f4c23284d508c211d436283810b7d125e08081a9019215a40ee85610a52185c24b80c28b7f030c0718303005200ac4c2446583520774064833102160434113822d0c4a1b342ad84c908ca106435189af0d2516ee01980c28ad3042c275855d94021b2224bc10b035203241ec822d092e13ac26fc44b0d91125e0d4810b0192185c088860700661af4013819503ba0f5c080810d07b2086c29d80e30cfa125c49186c4892f043408782fd014906a6086822707a6043c0d4868909aa125c26bc46b08d20292261c03102f6277c061449787a6089c08681a90d12134c26a844f021619140fd85dd0c2e0f64116868708961a1424b84af09860764332847307c9130e08681110bf605f419d81bb09d2))) (q (ReplayFast.packedGroup 6 0x33405f80c90c2e025420a810d018606c40dd81b30d4e0f2435181f90c9a037420b862513fa156c2e2858701be0e7c36384870909037e26c84790909037604a83d7044e0f4c4b0846b13ea1342061c1110216033405f80c90c0e077430b83d7020204341ec84f50abe086c2be84350a5a120c35e80df01ba03842b38385070219f406181e10d89038606680bf0192042c35e8095082a0f6411680e10886112421540e1876a01d408580cd017e03242f081110c0e025420a83cd021a0f6411082c30d860b5416b8273081e093c363839f0c9a1384271845509760e643608061052d037608080bf03ba157c06f81770b9a13d42848111021603340648607012a10541e6810d0442037404883b500be0184349867d085e105c26584a1026d037e088810b019a02fc064860703ba025420a810d05ba0b8433e842b084a10a420b869300be038206ec4f50ace142406f8090817f043c31680bf07920cec27481c301ba044430a810b0d66033408084190dde05f417080f501e203b410181ff07521b7c10583c0817f0f5c115849f019a14ac0e180bf01ba044430a810f0c5a042c3598095082a0404086893b03ee193427284190dde05f407a817707760cdc2e686eb099a11a437941c3817e03740888615021e18b408586b3019a025420a8101021a08640d881bb03660f041e486e103f219341d081c308d611bc20b86eb070e0cdc26685a50b96017c030850b0db219f417084290ddd070e087862d03760f240d883c107ae268a05fc10f0c5a0f5c23080bf036206ec1e089a3079102fe088861503861b640bc80dd021e18b40668101017e0efc1dd833b12b20f2429d852b043502fe088861503861b6402f8179021e18b406683d7021604341ec85a70dca02fc1de83850702174433e86eb03c3009c49140bf82221854087862d03861b6402f817908c2037408586b3019a0f5c0808959087214dc29d80310a521b4c05f81c501da0f24274821a8387118406e81110c2a043c316810b0d66033404a83d70456078420b84e7070e070c10b817d0dde127c21483c90dce0cec16e80610b6e167429b80ef0a5202fa0e1c1e1082e0e1c088861502161acc04a8415079a0f6410986ef08521b9c16e806108ea14242be8091052e01d403c81c288eb044430a809503c2105c10986ef08521b9c06e853901c5084e27381110c2a043c316810b0d6603341eb822b0202130c24f83c883c303740888615012a109c21786ef0dce01841c281e10a7216da0f0c1110c2a0b840be8095082a0f341ec85090afa10d42788297088601d415f81c384e60b5437440dd819a0254109821503ca03740f081e90db21b8437984270dde11d4088861505c2043c31683d70ba20cdc19d86eb03860f2223ac6d90dc2044430a810f0c5a08ac1168027006224943694473899a0b743c3444782fa0b842234471884a128a233c2e10b5613ba225c2dd00c215942bd82968883033422580951276118420a810b021a043c0fb864d09ae042c0868639040e0e741eb822b0c46128c1bc84410989112e04a893b08c2033420a83d70456042c08680d101aa07dc32684a9073607f421d864b03be131c220c5c50b0e10fe26c8479093910ee087810d09ad065e085810d019a025449d81f70c9a19140fd861708c204040e689fd08d619940d9855f0aae065a215c10b021a1a1406486c888330f641168448879303341e486f0882f0334085810d137d0f26085810d0dd90f06066810b021a1b8c35280cb0ccd0e66206842b12d90d4e22b832505f50d3e19d897a866308dc1f2430187b20f4c11a823105610bd63af83f70ead0ad605d814684eb14044d3420180b2044408580ba83ef0f3411084e083c71c0c12e875e836b0bd413b41a9857e09d209bc4e10237046c25384a50d9d046e35d86b2812b0254066c75f07e61d8205dc165010d025608680cd0176035408580d11402191c198822707a6078c26a8137021a033405d80d5021603440da863507a6089c26a864b03be0de40d481110be2280432382e102fa13ac087861906620f3408083d9045a088427184e10602115425d85650b2e10442e385090996105c20c863d0d260ad40af805d02360254018862e836b02ec08580cd01aa034408683d3044e135432581df06f206a408885f11402191c170817d09d6043c30c83cd020208840d9820109c611e418085950ace16d40fb81b50c6e07e43244301821a042c087861906660cec32181630c91080606680bb01aa042c08680d107a6089c26a8a010c8e0cc432684b708761ef20f1c1a9021a033405d80d50222042c06885f11402191c170817d09d6043c30c8331020211840f1864b06f2077c26485cb0a160cdc199833b0c82190c324846f02c618d432681b30781078e0d4810d019a02ec06a8111021603442f88a010c8e0b840be84eb0bb2043c30c8101044e0f4c269844f03c611ac23a84730c9219041f281bb06760dd4257850b0c9a07f40e5821a83c70f4c11384d30352043406680bb01aa044408580d10be22804323817d09d6043c30c833102020f6411682210c6a07640d981e30c9a27640fe8411043605dc28f85d709b610fc319817500ea13c402e82b502c218f4031869283c7043408583d3044e134c2ec810f095e119c05241a9819a02ec06a810d021603442ec810f079a089c1e98221072e) (q (ReplayFast.packedGroup 6 0x19cc103809305ba0374238866c818305f41708092814f033404a8033127602441a8834d12ae1eba019c10d0122033406080cb0c3a038c1bb83750cde00cc06680910182032c08681110bea106433980bf0c3a03c403a8077014e196a019c10d006619b2078c111021a17d4170817d0a0d00ce088810d0bea0f5c1ec80270066248c33540e38222043404880cd0182032c2fa84190ce60e7405f861d067613a404a84150202101c23340ab845608b40138140812702ac1e2850d01250376088810d0bea105408083bd05ba19b4214842503ce188c0bb85cd0995030e214869303ca017c21c40c18216030434780bf0122033404a861d02160444301803103760cec20a83390b5e030c20c86b48187102c27740c187b208b406180910216043431c837b0222180c05f80cd0c3a06ec2748095082a0404060864d01c6037416e82e105b61aac35a86ad085210940c086930c461a6c0f284cb040a268206ec0cd0122042c086864d01c60e6c31c837b017e187419d84e9012a1054080822707a6142c2e5855b0c46037426840e3844e0f4c25084d10945037e01982df01a70ce41e240c18122042c086863906f602fc066861d03760cec27480950182042c2ef81110c060f6411680d308921ad2069c3cd04560404116822105c20f1419c84e309c2009c206845501c5030608585df012202541e6822b045a08841cb86b109c61384244840d0f6a04ea05fc091019a0f5c115810b017e032c06886b7093e024406680bf019603441ec822d0182030e22486d68183118405f80cd01220344065810b0d6e10ec31181e906f6025420a84cd0b8a161c086893b03ee1934251839b07ae08ac0608211087d030623080bf019a024406880cb02161adc21d862303d20dec04a8415099a1734086893b03ee1934272810b020208b41108177040a05c434d40bf812203341eb822b017e110424f40bf8216043433a80d50c91024605f8091019a043433881110bf605f420c842a815703ac079894b01810246085810d017e03c404840a7845a08840ba40918122043405f8671019a042c32281fb021e1884080822707a6029c25081cd09a211840fb864d09ca065c1e4833b037615842da80c2814f043405f8671019a072c087810d017e188404881110bf6029c018865101560f240dd84e90ce2042c322802703f6177404a822b020208b42b085b501a6103406f84ad01c71ed40a140df812a0376206845d0979034e087810d017e188432880ab079206ec19d822707a6134423080c381f20fd424c40ab821e04341eb84d70389029e04880df021a02fc338810b0c8a07ec08885fb012a0f5c11581010126147c06980a70792126c06189611276199437d81d90435029e0868111017e17ec06f80930a3e0244338810b0c8a07ec0878621012a0f5c1e6810109d206ec1d4821b014e02ac05681db03b219a434186570cca0cbc210842d03160cc2069c10d022202fc2fd80df0126145c2c3851f0ce2042c32281fb021e1884066847901a60f241d480ab015a03bc334868309b2122c32640d38122043405f8671021619140fd85dd012a040406180d30436076c0ec86570cca108421680dd08fe0f92069c10d017e19c42ee80cd012a042c27584e50df610ac326840d095a108c1f240c3821e043405f8621036206cc334866503f20372048c0df021a02fc33880cd0216191406981fb022217ec20b80e3076a0e0c1bf867d0d02030c048864d096e03d408d80930a2e03dc2c389b28237043c0868621022217ec019802b005219ec4c282430f2d03de061810d017e19c420b81df09ce042c32281fb021e188404a841507ae08ac08085190a3e171c10d84c70376118424d83c881eb042c08680bf01e3191408880f10bf50246086810b017e191408885fb012203c603b84970cc1024605f810d012219fc20b80e306fe1a0408580cd070619f41da867103be139c06f864503f6043c31081110bf604044bb866903f20f240dd84f50436142429e809301ee009c01980ad0cf61a0c127826c8123043405f841701c60dfc340810b019a0e0c33e83b50ce2077c27380df0c8a07ec0878621022217ec080807912ee19a40fc83c9037613d4284858301260244013803300ba19ec175826d04e6093416240e3882e038c061c4a1079a0884085810d019a105c05f80c30ce1038e08680bf0ce2077c27380df021619140fd810f0c42033404a841507ae08ac08084cb0b8a172c2e6858702ee06c40dd81b30cd20f2433281f90c9a0e8426c850b08f20cdc2ac849a81bf043405f8671021619140fd810f0c4204442fd85dd019a025420a83d702020f0c1de82dd05c219f42158429083a109420b81e701be132c2e68177036206ec33481bf0791037e06683cd0216043411084a101871294270864c817f033405f80df01c6073c06140e38222042c06680bf0192181c04a810d09d6139c21586cd084a109c360807300c21bda06fc1110216033405f80c90c0e02541e6810d044205e40be86930856107c21380df09c2138c070c4550975037e088810b019a02fc064860702fa10ac04a810d02f21a4c21486c1084e189420b81dd082a046c2ad85cb0a76038a061c10b019a02fc06481dd0c2e0404086822707a6030c1db83bb06660cdc19d86c70d8a0f240b184650c9a05dc0bd84a113fa11a426840c38216) (ReplayFast.packedGroup 6 0x233a1bdc3fb110d0de6208891686ef100c424437587fe0fec4254339857e0ce21b9c04f11da008428042d7803e0b5a1b8c86707de22e21aac3ff1069077e00f81de86a30f7c1968490869f0fe441b429b87f20a6a1a6c00f06990b7e16f888a869b097400c898485d70bac447434991a60fcc466434187f2230219dc153028d0b1614482c4867305ac2c9433787fe22da19ac82307ce209a199c8b507ce22e2168c32b05a20952151c3f905450cc61fc884e865f0ffc18dc3f9119d0c0e44083f311090bce12b895a85d70fcc44c41c5838a0902170c3ff07f2236216fc3f3112906ce1ac858d0af2172418981b281e30e1407842dd87fe0fe446242db87f222c20efc4ff03bd0b5e14a804113110b3e1ff87fc858b00744db42c38a660362151c3ff10ad0a6e1ff886c852f0a5c1f983f910f90a5e43d824d87fe23120edc1db12de0932143c3f307f21fca141c7ef04db0ffc402424d849a21d207bc08901ed09962c685710381090e132824310d909961f983f910c5094e0ed824d87e60fe443b424387fe2182114c22907e60fe4424423d863e094a114c85707fe21120d8c31f036103de14182cf01ed05f6028817c84370a3410241dd83ba0fb41f488da8427084c1f583e710dd086643483ef118d085e41c83e71079085644583e7111d084e43583ef11b5084646183eb10d1082e46683e711a1081e46183e7118d08160288359122a080e17f89bc83ff05540a441fd802201140a888f483f70f9c40340fb876603ea0fcc85907ce21520fbc13301b907a614a80431311079e0218502839f073c1f583f1114d07960a9888283c30b040b6859283bf154c23141dd91560f9c45341db880a0ff40ecc3f71119073e43283e910d5073601c803704ae04bc29a40f386b2014407941c782d2051a053c0a7003225ca0e2c9970ad9070e2b78577127e08f20e0c993047d06fe0a9804f11e906ee0e08343018d01b6086811100d9039e26084aa80e3039c03841b392ba26ea07fc29b01fd065e1ef819683630994129419786360cf417b418b821e043404e418185d20b5a0bec35904ed058e010816282f705ec1ff83fd102105ee40b8405103905de0bb817987fe0fe44124177902e0fcc40a416380a2140a09fc3e1001104f61c483da826f0fe4413411b90260fe440f41098aea266c069410786b201444824101851226b207fc2a307b503e62cc856c81ef269414340f58512095c4c240f38b120bca078c1090895038e083834e81c30fbc07f40df84be0eba06ec01113f5034e22f82fa81a304fc114813c819f10444e94033841a00ca044c0590111030e0e3834881830d044c640bf88be064a055c45f0321029e007825d047d02561b983c706e1024e22c81af031d024640d88250576207a019c4b5074e1382014c3cd021604341108095019a024c326802909c2138c20680e08053042c08680cd01261934048802901aa034404a80a700660d541dc83b5017e043c30c81bb022217c42ec84e9082a04040fb840d095a0e641f2863d085a1a4c03182970afe073c05540a7894207da019c0cd0052073c085810d019a024c32680bf012200a4068810f01aa186419d85d909d202541e68221014e030434981db00660de41bb864b0c7a0e6427040338b9a10540858101021a0f1426580330c9503060868111021617c408080c1078a0b74170863d0852191a060c10b021a0302053c0bf019a024401480d10216043c08680d50c3206ec08885f109d2025408080ab0d26029c060c37906ee192c217863c814f0334086810b012200a406a8101017e13a406881110be2043c30c81bb01561a4c049864d0bb202541e68221014e192c210842d12da1382055c1db02f205da053c0bf019a024401480d10216043c08680d50c3206ec19d81110be213a404a84150202077c26581770b9605f40bc850b0c8e1a4c16e84290c79024e05f80cd012200a4068810b021e043406a861903760cec08885f109d2025420a810109520e6c0fe80930c960de40ef84cb0b961734285817705ba0b840bc863d0c8e10a43494093805207f4048839b095202fc06680d10216043c08680d50c3206ec08885f109d2025420a83d702020f64049837706ea18f43208425085e191c349817d03b6111c0bb84090bae18ec26d84d9048610f423e826b0c7e093c3214093812a0334048802901a2035401981fd073612a405f810b021e043430c833b09d204042b18587066900ce0868111021617c416e82e10c7a10943234029817e13a404880cd012a04440858101021a187419d81bb006624ec04980cb06f6180c0fb864d0736037c048810b021a033404a80331276024c06581f70c9a0e6c088860306f6118405f861d067613a4080802905ba142c2dc80a68053024406680930196042c0868095006624ec0fb864d0736044430180cf06f6118405f861d03760cec27486ab0052030c08581110c06040435a82e101a500a608586ab0d520444301833b07ae0f64013802b0052261405582710b66090c2c783030d5d02ae19d80a788f603e2049c10d022217d406680910c3a024c01880ab0c9d024e085810d019a0254019893b03ee19340488639073a04442fa8461017e18740dd833b09d2105408080a7018219cc049821502f2194c21484270cda11cc3114093821a040430e81110bea042c31c839d0182)))) (q (q (ReplayFast.packedGroup 6 0xf3412e83d30356056a037c3cd022204341e9801508f209740d5806e88f3247438c44718502007402583bb022204342218073029a267a221c04b0502007427f8553029605ac39643bb83920eec238891d08f211ec00a80ab07a60f34014836f08d206542218281004211f438b873102a225fc231447d83a207f4397447b8eaa07443cb44438112110a23cc77503a21d4207fc3d9045a03fa23ac2810042008c3bc4473803a03ac4ce44718ea607443c543bb80520f341dd446f815213fa234c111021a2552220c9550e3d021e02c808688671124219443d82a2051a003c00700d910062068231123105b6180806c80ef0f5c1e98926805700ac03b816d0e250a06016822b044e08b4110874f07e61d2213fc78507e61dfa05ec0470d1501ee1e683d3046a08dc1b5402f8e4200443b3402d805a00a4085810f016a06240c5402d8222042c1168221017a11a4017802c80ef04440858440805b02f411a8943045a02f4113802d02ba05841f5840f087900b6116822102de02f411a80770e6a1c740168281001100b611a802d04fe002203bc4030f1100b6088810b021a00b430880770daa017c32e407780ee01ec35f40bd879a0f4c1b5810b017a1bd4200446b87d210da0adc111021a01b40ad806e88d301644f9446780d601ca223c10d021e0c1c04f407d853e13ca03cc79107e61e52017c10b021e119a016c111021600b4017807900ca180403e860a80f30444085810d0be601f42f8402f82160434031807900c218c2016c02d00c2111a016c111021a183403285f680570444087802d0c1200ac313402d8222043c017802d0bd5119e0d780b48577119c3cc82bb0f3d119e15e82c10f510ad6085810f0c561a7415a870088cb279439a44478216043432f80770c7d01ae48e806a825b15342a3812c88831b7430780790d31057e20687b480d7089c116815f00d608c41f48440856b0444087862b0c2600c4368406b80d608b4113815d02be044408682b500de001c220c44b081a08e41f242bb85760afc39c42b580d608b4113815d02220434037814d045a089c0ae805508ca119c15a873f088e150447784630efd0ad6086810f056a0bf404f42b5829a0ad4116822702ba0154232846708d20f341ec89ab088111a61eb811107b2043c12b827113d6149a220c3d702220f64087826b0072096429381350881119e39981df0ec51196116822702ba01540af83e7056a0f5c1e68111021a0f641e9810f001e0054382876d0072027c1358311128e118619283f50ee50ad6035822d044e05740a689d700aa0ad439b4447888e046215ac76504560444116810f08c2003415a870888c3077c3bb444b879a0f4c1b7825c80d70c04116822702be0574157806b0e1208ac088822d021e0ad609d803680d70c04116822702ba057c157878f00a61d94035814d0222042c00687770036077c27f87370aa60ad220ac01b0829111e0ca818a888710144f8444187ee1c2a21ec235079a0f4c3da837908be0db2180c15b06010da6088810f00710c061168227035324740ae415b835201ac0ad83010011097601482270442075a12dc77d0f5a1d1c1b9875a84b30964388825b0f3906a60d48289044e08b40af82a504b908e61e6822707a6088422e845f06d207360eb802883530f4c1ec823904e60acc03582b102b60a24088810b045a08840b88087029a06a40e6843c83531dbc0d48732887b09cc39d843d03521c4c3c2843f92ce241c231443d8e861bfc39a816912ea259a0e6c14d039909760a6876904ba0736088810f0399097638687690ef6279c12e87a48877162c2bb89b088730c2c18683da87bb11640c74183830605021c9c45313290d0e1a1834705ed074e19f88ea8357015c1b7419f83a6274207fc44907b9035e1ac80d681c3114c0cf80e080e3015c03683db01fe01c20ccc1ab0332063a074c09d01420e4c074443588a6064206cc04901b10e7e1cf888910860d7443c439f873e0d6c1ab8840873f0e7c42640fb88be0be205fc0eb105902f619481af0179025605f819308ba0252045c08701f6022a1cac45903250e461ca80e881c303840c841f5886610c40fa839109a110b6216892c885f011c1478276885b092c48982f888570d6c161442982a2077a1bcc23506f1109e20283c8884b0ffc3e24423846623ca210c3f90f7d107e1fc87d2883b0fcc1fa889a88330f9c49a441787fe23a220ac8f712cd102e11a894e81ef016407b4409899e24a2203c3ff1179079e00981e687df013c4a843c987fe100c45d43c785fe0bc21e2c40307890f0e20183f907850f161ff88e6810703ac04143c387fe23821e0c5b1112d0efe1ff87d6877b0ffc47143bb87a60db206cc0eb01b10ee61fc87fe876f22741f98892873b0d641d742f1873a0bc2132c2ff04c90ed61ab83af8a0624e42bc896483830bfc0e043ad905e0fcc41543a987fe235a179c05304f1080e1798202874f0fe41ff883a874314140d9420385fe1614101439f86b221fa1cec3570572260a091c1150246051a1cdc16902a6013c0a34399809e271a1cbc3ad09c10e1e1ff840311950dee1bb840307fe23521bbc37b11090dd61ba837710b902c6024801d01d602c427e438587e622420efc04b03bd0e0e25f84aa8587012400e80eb058613f2058c52501610e061f987ee83d3004c0f4437f87fe) (q (ReplayFast.packedGroup 6 0x8c04480610e7e00740028043054a1ca400984f9122203ac1eb83d904e21c44047805e80c3001c011808900c2095c1b48059050201e4002828900620d340038043054a1bf4009898905fa2752030c0070046022414080610042007439a4061800e001402182a5006201e414489850026146a02ec111021e0174381803900f2001c0028043054a1c5c009828100460224398801d006203d202fc9330101017603c8281000a0a24018834d0ebd010e03c800707a60f6400282b707ae0c041e680708047001c002807906020f641e98023056e015c036402393d200c40038005054a01e4011801313dd008e1408023000a01e4144898500f20f641eb826b06d20962018c0070062010c3d0808905e9010e01f800502da01e2018c03f000a01e4180806d0086001c0d587a0800f0f4c1ec8005056601e4180844b047200c400382b100ba0054007815f0e09017601883d307b20014159807902b6015402c810f021a027c17e803f0512262202cc44d050100c61ec83d7022200140878079007209ac01b812f04ae0a24086891d0316027c0ca81a105fa01dc29087690eda08ec23081090ad90016088810d000a01642208031044e08b402e81a88063001402c8755050200c407580ff0e6d0166002828102220434087806b00e600c438f80590152017c03f806100ca17a202cc07b06960014088810d00de016439b806b00e61c7c0ba82810eaa00c407680ef0f1e014437c810b04ba27e427f81c9039603242bc8553012a01fc47f8279015a0a4c145829105721e4c046833902ca051c0a7806301c617e406085fc80f70014088810d00b21cdc03580730e3e05d4018878f0eaa01441408029039201ec065807f015213fc2a9814902a2052a03fc111021a043c02f861b00c6179a03dc02903920a04088810d021e0974054805f0c4201842f74059800a1d5414080eb00d600c60028111021a01cc052871e800b001400980310a360106088810d08cd00c60028013022204344aa83ce800b01ec018822d044e001402e8281008203ac052815d02c20fac1bc806e808300c4002806f00f601644af82fd00820a0400e85030ae20444087823f04ae00e40f14059800a0174086810f017500c6002806f00f60a041158227045a088403f873100b202244e68045019e1d5c1a5875d063200c203fc00500ba01bc03d810d021e01fc02c80b10177027c1eb822707a6043c18881a101d102c61b3802903920a04057c73506e61d0a03fc06f00f6033c03f873d0112278203fc07b00fe0224232407f850201fc18c89e880ff01ec0378411050a0d2c002804308ea24e2018c02312710016037807b01760eec018800508f100c601481c90885001638b804f0502007427b85230a22001429f80eb0dee09cc1158227045a08841a58367006211cc161872708ba07240e589d1032606540d381bf022e23d405880af036e051418a83170b3e01fc078898880631c5c0278281003a13dc2918511000a14fc075834b058611740e489d1032606540d3811711ea02bc0a2803100fd02ee234807b8222043403d80bb08ce1c5a05dc07b01760a0403580a5034a017c054850309f215e4477875911fe0d2c01481c9029224740a88750834b01ec14787588177011c3ac40a5814a080202fc10d021e017c30f40a7839226a202fc111021e18a402f85ec814b0444085810d014a18f402f8604814b0444085810d00ca018c2f8407b817601ec037806b014a0ce40d281e70af2042c08680a7051e10bc1a583590db6255c0a8876a814f043408787a70ed207a425981fc814b02ec03d81e70af2010c086810f04f602940ca891d03fa1da4053877105fe1dac07d8769069610ba13dc0bb00f6010c03783d707a60bf418881e9046e116c13d840982a2254a13dc989051e1da40af87a6814f0a3c4c4407b81760a04088810d00f601ac0398723014e09ec38a40a793c61c8c281857104ba0d2c1ac872501f60bf411f872904ae0a04088810f014e00e437e433987ce102213dc3390e5901ee05d81c9005209ec281857900de0f341e9836b00f60d2c088810d00d601cc39188ff051a1cac0e480ab032a116c38e843302be1c62219c1c9005209ec002853f022e04cc39440bb80de0a041e68111021a0f4c010806b00e610cc05d81c900520dac38e81c9021604341478655005201ec0a8815508b60a04010876302be1e0a219c28100421dea05dc111021a01bc03580730502008400183d9045a1c7414780bb02a205543b18783081a0fac219444d8032007437f43cf802a11e21ddc715035702241e7406f8222043403781ab0e3e01cc234806a835706ac225425d8222042c28189a90af2059413c82b901190806088810b021a1a5431880610c0106ae140806f077603fc39b801d02ea01144d4816b0f2905d6008814b923a1d9207fc0890f1901be037844a81770a04085810f029218a434a846f0aa501be0378013008a0eec140814b035601bc05d814b046a017411383d3045a08840ba874307f61d1422c8201081e11343da84d102ba03fa100c05d044e08b40b0874102aa0a5436a41ab803a26a20a5c0bb029605ac0b4873482971d0c0b38784817701bc1dd81110216016405d8089002601140a5855308ea13fa037c3bb050201bc23881ab0e2a09743908023089608044d4804f0e2d0976044844a8357) (ReplayFast.packedGroup 6 0x39e2a880e683170fb433c4063861e018c0c4c2af129103861e8836e819b116400381af01c102a619681af019a02a2019c3290065061e20283308277241c0e340d3851e011c0e140cf85fa0d2c07d40b5881a1062047c459019e02da01ec32d011e02a201cc039007a061c09d406b816a01ac01c40338066034a056c45f064e02b44e040af88ae02ba0b0c26902c1002e11b800b064a0d4c0d885bd09620612048c0910312231415e88b683130b0415f88b0827706f409d4185891a268c2494181881e11aa04ac457012a0d8c17c417585da01f20b8c40f03e9017e040898b059a0b24127805f048905be1a2833f05cd01fe1af807e82d70c1c0b5416d9192230c26088c682d7098c0b2897d048a09241ef838a821f0c14087416584be091417184b881df0cac077416184ce00a206cc1d10732247c06c415d801a10520adc1d10855040e1b1810282af0fe43e8414f9236152a055c241127a15b40ca88ef12d602aa0a5c1a10869051e20183ff101504fe201880081870a1c141409f818a027a05cc2830172030a047c1af011d030e1f9880a81730fd414140a18fea02761fa87f6811f02e4061835080c70684047404d88062022012c3df033a02840c881ed0139002e192800a800708540a38003066a009400f8214804b0854078820700060cd4026821303ba00541ef81f90a0613dc0b389a90392064c0d38083042e06cc0314003842a03c410381dd04260f8409f8003004a0ccc479814b051e070c0a7413f87c223cc0a5813f029f154c2a180f1040e084c06e812501fd04fe078820707c223cc0a580470426077400a84fe80c7018c10540f1842a04fc0a580f108160cd2078c21302a203c40ee413f80ae04fa0a5c1fb1005051e2028332828b0aa4122410187ce11dc21b82fd0201050e43383eb116904f602780450fd904b60b380db0a2a012400e85c0802f005c010812c802f005c406801b0f81005e00f801d002d04e6130823c802f005c3e4412d803a00643e1411184c6256a087c2ad048904361ff88de82170ffc452410987fe20c2082c3a107dd028e1ff88a8810b0214051410386be00a202cc19100b20f7203cc04500f102ee00f80ba8113098c04440cb80a2032a07fc0470879023e187808e80570fa401540fd85ca074a07bc053120503d6118800881db03b40a881530fc503c600a81de81df0c7c0144061860e117c0304033835e001c194803308be124a054c233035e116400380a907c9021604282f681db1f840aa880e8107012404140e9851e0002045c055012e022a06dc04b067500e6062803880cf143c2b580670482036c3db40e38e96067402c89ce81c31244247820d072d037e0cd819e81af0a3447d8276819f0fc40ce8059031d010e14e8299059a010c11e8028819b0f7c248846d031d02d606280b48197041408180d68113262c04482508193075c0c640c18a06099205dc167025a155205bc19d125502c60ce8092815f0c9417d80ad85ee09544fb83a507120cf401440a987c6095424983b1041a111202cc2090242047c0de8058814b0a540aa841a813708d44a140898756022204ac45705f20bdc1af831d0051023e22983ed08ee10d405181ef072102360b489a68113091c49682e300bd021e0f8809e810b06ec04f400b87be002c17d402d84aa27dc016408184c6094203fc30504960c141ef82f8800b00141c9407b88a20c2417b407982a2004413a4077830a1122038c3810fe501a6062809d00d207cc074406f818a02da036c4fb029101ae1d9808505d203f410f809b037224840c04065882203da030c06105ed018e1ef89c1064e002a002c00501c10186002842c80bf001421c405d800a055a02cc00503d5010e00280de808300143c04031800a263a017c00506c900b60028936805300141ed4023800a08ba000c00105fe0712005c00504aa0e944fb82f7032e04f2003c1af072900160028447019a001c01683cd07a600c4005836b0052072412d400b8062008c002828104560444085822d021e09cc01787ab00162504044870f06f21cf41f880eb011e1dac0a181350bfd002e01887ad0502001c11682210f361df40b881e100161cf2018c04f00620444085822d044205c4043802300620de4002810d02220a84115822d07e204ec4f6800507e2001c02c84ff0a8609fc1ff872d0f6207dc3b74031879a0f4c1b589e300520724003828100621ea41b9877a806300a40e48007000a0a041e6811107b2043c1ac803105a60b544a0825d0042006438340318222042c1168221006205c40464031850200a40e4800706b20b0c057402f800a08ac088810d044e08b411087a305421c9a015c29f081e10c2011c221044e073400283cd07a6111c1b6400b8222042c0434007800a111c1e683d3000a04340888007054208b4020891d06d600a4110802300ea05bc016822b07b2043c0c5809f0342062403b803902720b54005816700560ad412882ba804724740038005021a04441508041055e119402a89b480170a04085877b0ea61e1415f80eb02d61a72003c91d000a0444087800b0022003439480070df9002e002822b0222089c1168221021e1c6c3b6800b0e0a001e4a083f7005d001602e8007000a010c1528023011201e403087290e7e004c018805f04ae0da202fc28100f20b140024031806201e4140805d000e))) (q (q (ReplayFast.packedGroup 6 0xc4c15c806709020a5a01cc03905360fe4490803f045201ac0a9807680d705743ee81050fa900e61978423053602cc131803905c2094411482b912b60fe408d812d106d00e6131803900d60202059c423053602e406080b3002e0fe446e88c30fb200341da40c18536054c0608053026d03060a983f9023610fc3ea40b981ea00f401f83c502a608a40ae83bf020a0102059c05300962082044c35711fd00de01b808f084d00de1f8808907e206744ed8037037a087411180c8815f101420340ad8486023c1e140a987d202a2055c0e70aa902a6155830d049500be07c8240805700ac0ba802e81430a4c34b409d801615ca04cc1d10319025e0e8835b0319015e02b80f4805304e401440498092030203bc151100500be01780770055022e022808a81270114204409186b60362046c04503fd01be008806e811705440a44075814601d2041c01301d101fe057806c80f70d740e888fc80eb21cc1f9887080db01b41e1841d111901b61ff83fb0709019e1fc83bc80b30fe4456404786ba011a02ac4ed0446031a026c7cf07e61f32023c16701b10106201841680770d7406c4037823e060c090403388b20162018c01305ad00be14f818080470a7403f402188b20662001c1130005002e0098066800f0b2c25c4003880a0fe4011800b0006001c11b8229005e0084008800d006223cc3fd816b0f7d0086027845d00420ffc4e184ff006602cc4028423116a0fa444f403380c222a2017c04f07fe23140488036800f001c1bf4023880a0ffc0118083015a00cc1aa402387fe0c6c003c00700460fe4005823111e600441364007800e000c1fc824d080a008402984ff07fe0fe4005802f006f201421188b6805f014c0594023800e0fe42028023001600c401782288063005408a8423113d00be1ac8051004201d40b184fd0af214cc06583ff01ee23fc16c80f312720df418b8315058e16043d985628047000c1264007880a001c011800b0846004409d803d0171008e01180070022002c2e782ce8047001c00880150016008c018803d08461f92011c00b002a00441e48423013a0452003c023006e002c001802f000e00f42e7813b035a00f41fc8151107620e404682930aa615dc0be8228800f000c005802f06aa014c22a800b0b9e001c0d7822903920cdc099807b00da05a40a887fc805f00bc2e787f9027a024c45940378046033c1fc800b0b9e0104026402f807a0d3a013c3590451008e0118027034a00f40844027804600bc00583c9084601040504023808e00bc00580410046009c09883f901a200dc211803d0fd100de22a800b0ff620cc02a8009035e08a403d81290bc5008e020800b0046108c01e813a8047010422a819901be03b401182ef0016000c1148359006e1f9c3e588330116025c479813302fe00ec2f28323041e0daa01bc04108aa066406f80ed004606bc1fc87d30ff60264062894500aa00244e4803701fa0f2a023c02f015208a4147804706b205442178107015615e2054c00b0792108c05c403d815200f2067c003070d01be022806e8083011c020806f89fe150c03740b38aa6150c0cd40ab8a8a141409140918156033c21785730af214fc282819a81070fe441d4079880a0b6a037c079024a0372020c12b024e053c07f400b801608a2018c01507fe1014450400b82f21014037800d00160444041841f060e010401882a901b5020e00a800d02ad01ee4e78193032a072408b890711e101be088800b0006034403d83ff026201bc05983f9012202b441d817302ce03ac346407b80160ffc080406f8092007c27f8543077e04c408b8195003e13dc2a389cf034e24c2017c00305b9002e202800b005e0444037830702c901be00a80a2805f002c0088015022206941fc87fb005e0f22019c0330791002e06a81110166116c1fc806f0106002c192807a8107012400f84f708b603c40b389a9039225c404140f1880620fa037c32700dd035600182db01230fe4048801f0092059c07889a901aa240a088c32f0356000c16e83ff001a06c44b783f902221f6a0d8c01507f222a20d5c405065e05e400181b1000606ac16e41b18092007c16d83590a0615e417983f9012106ae02481aa835b115420041ab803e0e720cfc3f91145000e14d8003054504ee1ff87ea826f0ffc0ae810187f21f6a078c04b003e059c28940ed88ba06b40ea81928007101400140db8022003421040a387f2028a032c3ff080622ba001c09b12de019400180150022003406d80ed0841000e4b78065000603c400d801f084903c64b78065009e13fc2a983ff07f205dc23181511009000e4b7806501da000c00f817881db08d41318251001209f402f400392de019400180db87f20402001c19f12de019402784ff0aa627e42b8858d0382000c09b80db06f1000e4b78065082208d422783e501b603b409980030736209206dc16701b60fe40784115802a00443fa41018fea06a440c40ed802a013c27f850311f2150c2b88195022a053407684cf0201024e09d819507f2024c41941a9802210a20d2c3f9113d067e1ff819e827700440a8813b0231067e1fc88b7119e0d9c1a9840311c1066e0088151029204640e4819513a102ae029801502a20a3c055416582ca00c20a2c3e9011100be22a830705ee2424190831d06c200bc0b08144832f05444bc418d8292) (ReplayFast.packedGroup 5 0x21d2000c3c30016008c000896f007a0fe41ff800302ee019c41d80071152215c00a815a804700044b7823311e60fe41ff80231009007e069801e8003000414d4023808a01bc093812b02a2260200fc5530a86054404586590a9d006e1ab8082801f08d420787b4801700841974009811a01140aa829500610006010800700ea0cbc000801f0016102c007800902ee019c1d3822902ce0242007c40b07fe0fe40ce801b002e05dc1e187db0096059c495800f014d006e1fc840307fe008c20580b1003620a43ef800f00920dd2011c00511bd002e202840307f2067400f81130016102c0bb83c3015e00cc4958143039202ac1ad8186801700140898371006e22fa004c19d0012026c06280250241002611a806900110006002801f000e000400583df033a063c0c8820903ae0894111815901ca068c08e8969068e05041888035071e01ca005c037078500060058023005200ac06183eb003e00041d483f9069201ec4284001802600bc1ab800107f20432017c01f07f22394102885a80530ee41a0801307d6007c08983f9043208440b682ff052a00bc0524023800e002c011810b000e24bc00f8113000e01641fc88ab039e0a4c26080890b462402005c037005200ec01c813f00a60674090814d006e0a3c01f800b0a960fbc2018852807700ec01b8146807700e40298029033a04840a6828f007600dc01fc01f008100ee04e8088807300dc1c34029806e00a2018c00b0a95007e00f802180fe25ba00fc32f003e25bc119845d000a057c010840b00710086002823308ba057c0ce818f034e1d2c0ea81c907fe0fe40bb83c305c2237c05d802105fe04bc018811d00ba201201cc3ff07f20a5c11482e10436237a01bc19d006500ae14780c28053001c0324023800e067a00fc0a3000f001c00180ac8037007c00d87c6800f08c401488f30046001c03083e900fe08a41fc8405015e01e445a807b0ff500a60118007060e0b9c07d83a300fe00a4015816f006e03841374037800e0c1c07d82e7004600a401583a300fe05841c683f9080a02bc03c817b030e027c023883280570e8c087836e805300dc011c057000e01fc011830701f6117c0438343020600a4015403780b603d2015c42700460c1c22b89cb012a242404283d501360154043402984ce0a641224007806e00e403180a907d2001c14f807d129205c40158963044a1342003c039053600ec01f80a9078625bc00382d1005100ee2e7803903120c2c03183c30042127c0bb816707f20ffc14b80670452033401d883a807300dc4b7803908160a6c04d803f87f20ffc0bb81a9100900e6197803904c6248401f898b04a2)) (q (ReplayFast.packedGroup 4 0xe0368003052e06740038459016e003c16f81c90011000e001800505d60674003800b07d6008c01983b700360dda005c003000e004c00282eb033a076c005874b039200244418203108d002e001800505d6067400383b70036220c00481c9016e0dea003c07500220034005800700da076c0388263028a0b7c12882b9002e0a5c05e85730a7e02840e480351255005e021805e801b0034008c03904850036036800b000e01340068071002e011422c801110560064204401783b60fcc09a80dd008a150c4a6803d105d002e001800701360a5c11481db0016098c4ad8302801700e40ed8423048601b4003822901360a5c028800b035a115416f803d002e013400689c28017000c01c81db00da026c00383b7073e00a415784130056002c17540298006026c0038039073e0edc0ed806d0b520bac0158189061600a405480ef005a11640c2402b848608a414b805105be00ec0a9802a8077000c44180990006079442f4039811e01b201ac195032d005600a82428063000c181402f88b201b2015c04f012d00460d7801080530fa412f82a7048d008614681b51322035a001c07f0042000a012c47703920e0a008c459002205441ee8193032a072408c89070115007600e817680470fac071400b8466062a001c00303b221da001c25307fa) (ReplayFast.packedGroup 3 0x40018243000a0a5c0298031000e000c00a81db0012117422983b7078e0baa004c1db000e000c0188005001e002414b8053002a0034010843b0b86004400583b705e20f1c17e82eb0342052c1f380248023076c3f88423003a20b401e83c0801f009c14b400d852e001c00a83af03b5002e14b8233016a08a410182ea8013001c0188005052e002400181db003e090a004c45d08a60edc00d82ea800b000c121802f013601c403681db000e000c00a840b007a024c00e83ac800700c403680b7039200dc1f581db007a000c00282eb000e0bfc114804f00e2108c0bb809b052e0d6410d80bf0a61)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15733 : (runProg 6 (evenMask 217) (s15733,get4 s15733 0) p15733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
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
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6659 := (m.poolC false [51, 54] [63] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h57 h66 h67 h74 h77 h83 h85 h89 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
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
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s15733 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z7020,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u32 Z1579 32),(R u51 (R u49 Z2589 49) 51),Z4769⟩,⟨⟨Z322,(R (R Z7612 u83 83) u116 116),Z322,Z322⟩,Z1912,Z3029,Z5173⟩,⟨Z777,(R Z2159 u10 10),Z3326,Z5966⟩,⟨(R u96 Z1236 96),(R u48 Z2361 48),Z3680,(R (R Z6428 u83 83) u116 116)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z7147,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u96 Z1646 96),Z2769,Z4916⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z7737 u119 119),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,Z1957,Z3105,Z5236⟩,⟨(R (R Z934 u66 66) u81 81),Z2227,Z3399,Z6066⟩,⟨(R u89 (R u74 Z1343 74) 89),(R u48 Z2411 48),Z3764,Z6594⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7415 u77 77) u83 83),(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1737 u33 33) u50 50),Z2841,Z5066⟩,⟨⟨Z590,(R Z7797 u116 116),Z590,Z590⟩,Z1996,Z3163,Z5280⟩,⟨(R (R Z1040 u83 83) u116 116),(R u112 Z2274 112),Z3491,Z6150⟩,⟨(R u96 Z1451 96),(R u48 Z2467 48),Z3870,Z6732⟩⟩,⟨⟨⟨Z262,(R (R Z7495 u83 83) u116 116),Z262,Z262⟩,Z1846,Z2946,Z5110⟩,⟨⟨Z695,(R (R Z7838 u116 116) u119 119),Z695,Z695⟩,(R u48 Z2050 48),(R Z3261 u119 119),Z5603⟩,⟨(R Z1145 u85 85),Z2327,Z3616,(R (R Z6334 u77 77) u119 119)⟩,⟨(R u32 Z1531 32),(R u113 Z2509 113),Z4236,Z6887⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R Z7025 u116 116),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,(R u96 Z1599 96),Z2645,Z4787⟩,⟨⟨(R Z348 u67 67),(R Z7617 u83 83),(R Z348 u67 67),(R Z348 u67 67)⟩,Z1924,Z3037,Z5185⟩,⟨(R u48 (R u32 Z797 32) 48),(R u74 Z2172 74),Z3335,Z5990⟩,⟨(R u89 Z1281 89),(R u112 Z2375 112),Z3703,(R Z6442 u83 83)⟩⟩,⟨⟨⟨Z146,(R Z7168 u119 119),Z146,Z146⟩,(R u96 Z1652 96),Z2776,Z4957⟩,⟨⟨Z517,(R (R Z7755 u116 116) u119 119),Z517,Z517⟩,Z1963,Z3121,Z5258⟩,⟨(R u51 Z954 51),Z2231,Z3434,(R Z6078 u116 116)⟩,⟨(R Z1383 u25 25),(R u112 Z2431 112),Z3829,(R Z6614 u119 119)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R (R Z7419 u77 77) u83 83) u119 119),(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1762 u66 66),(R (R Z2891 u116 116) u119 119),Z5070⟩,⟨⟨Z621,(R Z7807 u116 116),Z621,Z621⟩,Z2004,Z3181,Z5303⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R u112 Z2287 112),Z3512,(R Z6270 u116 116)⟩,⟨Z1466,(R u112 Z2473 112),Z3875,(R Z6766 u83 83)⟩⟩,⟨⟨⟨Z281,(R Z7540 u116 116),Z281,Z281⟩,Z1859,Z2984,Z5133⟩,⟨⟨(R Z721 u77 77),(R Z7851 u119 119),(R Z721 u77 77),(R Z721 u77 77)⟩,(R u112 Z2065 112),(R u48 (R u32 Z3283 32) 48),Z5727⟩,⟨(R u21 Z1161 21),Z2342,Z3620,Z6370⟩,⟨(R u32 Z1535 32),(R u113 Z2554 113),Z4736,(R Z6926 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7098 u83 83),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u32 Z1628 32),(R u113 Z2724 113),Z4817⟩,⟨⟨Z377,(R (R Z7621 u83 83) u116 116),Z377,Z377⟩,Z1933,(R Z3049 u115 115),Z5203⟩,⟨(R u112 (R u96 Z823 96) 112),Z2183,Z3384,(R Z6006 u116 116)⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u112 Z2386 112),Z3715,(R Z6546 u116 116)⟩⟩,⟨⟨⟨Z158,(R Z7358 u119 119),Z158,Z158⟩,(R u113 (R u65 Z1695 65) 113),Z2781,Z5058⟩,⟨⟨(R Z538 u9 9),(R Z7770 u116 116),(R Z538 u9 9),(R Z538 u9 9)⟩,Z1971,Z3145,Z5262⟩,⟨Z992,(R u48 Z2243 48),Z3445,(R Z6110 u77 77)⟩,⟨(R u32 Z1419 32),(R u112 Z2435 112),Z3854,(R (R Z6658 u116 116) u119 119)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z7468 u77 77) u116 116),(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1814 u67 67) u115 115),(R u113 Z2927 113),Z5083⟩,⟨⟨Z628,(R Z7820 u116 116),Z628,Z628⟩,Z2021,Z3207,Z5332⟩,⟨(R u21 Z1101 21),Z2305,Z3522,(R Z6294 u77 77)⟩,⟨(R u21 Z1486 21),(R u112 Z2478 112),Z3881,(R Z6842 u116 116)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z7591 u83 83) u116 116),(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1870 u116 116),Z2989,Z5143⟩,⟨Z738,(R (R (R Z2107 u9 9) u33 33) u57 57),(R u112 (R u96 Z3309 96) 112),Z5744⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R Z2346 u77 77),Z3641,Z6390⟩,⟨(R u96 Z1557 96),(R u113 Z2558 113),Z4751,(R Z6966 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z7131 u116 116),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1638 32),Z2749,Z4904⟩,⟨⟨Z385,(R (R Z7627 u83 83) u119 119),Z385,Z385⟩,Z1951,Z3078,Z5223⟩,⟨(R (R Z908 u17 17) u50 50),Z2204,Z3393,Z6046⟩,⟨(R u89 (R u74 Z1336 74) 89),(R u48 Z2403 48),Z3760,Z6570⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z7383 u116 116),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1712,Z2786,Z5062⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z7784 u116 116),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z1977,Z3155,Z5266⟩,⟨(R Z1036 u83 83),(R u48 Z2260 48),Z3455,Z6134⟩,⟨(R u32 Z1431 32),(R u48 Z2458 48),Z3863,(R Z6670 u116 116)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7476 u77 77) u116 116),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1821,(R u113 (R u89 Z2934 89) 113),Z5100⟩,⟨⟨(R Z644 u9 9),(R (R Z7833 u116 116) u119 119),(R Z644 u9 9),(R Z644 u9 9)⟩,(R u48 Z2032 48),Z3234,Z5459⟩,⟨Z1138,Z2313,Z3572,(R Z6318 u77 77)⟩,⟨(R u32 Z1520 32),(R u112 Z2485 112),Z4124,(R Z6869 u116 116)⟩⟩,⟨⟨⟨Z309,(R Z7605 u83 83),Z309,Z309⟩,(R (R Z1897 u33 33) u53 53),Z2999,Z5147⟩,⟨(R Z771 u77 77),(R Z2134 u73 73),Z3321,Z5915⟩,⟨(R u32 Z1215 32),(R u48 Z2351 48),Z3670,(R Z6414 u83 83)⟩,⟨(R u32 Z1574 32),(R u51 (R u49 Z2579 49) 51),Z4762,Z7001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z7022 u116 116),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u32 Z1580 32),(R u51 (R u49 Z2590 49) 51),Z4773⟩,⟨⟨Z326,(R Z7613 u83 83),Z326,Z326⟩,Z1920,Z3031,Z5178⟩,⟨(R u48 (R u32 Z787 32) 48),(R Z2162 u10 10),Z3327,(R Z5970 u77 77)⟩,⟨(R u96 Z1238 96),(R u48 Z2362 48),Z3684,(R Z6430 u83 83)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z7158 u116 116),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1648 96),Z2771,Z4926⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R Z7742 u116 116),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,Z1959,Z3108,Z5242⟩,⟨Z942,Z2228,Z3424,Z6070⟩,⟨(R u74 Z1350 74),(R u112 Z2428 112),Z3810,Z6602⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z7416 u77 77) u83 83),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1749,Z2864,Z5067⟩,⟨⟨(R Z591 u10 10),(R Z7803 u116 116),(R Z591 u10 10),(R Z591 u10 10)⟩,Z1997,Z3175,Z5287⟩,⟨(R Z1041 u116 116),(R u112 Z2275 112),Z3495,(R Z6154 u119 119)⟩,⟨(R u96 Z1452 96),(R u48 Z2468 48),Z3871,(R Z6735 u83 83)⟩⟩,⟨⟨⟨Z263,(R (R Z7497 u83 83) u119 119),Z263,Z263⟩,Z1848,Z2958,Z5116⟩,⟨⟨(R Z697 u10 10),(R (R Z7839 u116 116) u119 119),(R Z697 u10 10),(R Z697 u10 10)⟩,(R u112 Z2058 112),(R Z3262 u119 119),Z5658⟩,⟨Z1147,Z2332,Z3617,(R Z6350 u83 83)⟩,⟨(R u32 Z1532 32),(R u113 Z2515 113),Z4268,Z6896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7032 u119 119),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u96 Z1601 96),Z2646,Z4799⟩,⟨⟨(R Z349 u67 67),(R (R Z7618 u83 83) u116 116),(R Z349 u67 67),(R Z349 u67 67)⟩,Z1928,Z3044,Z5186⟩,⟨(R u112 (R u96 Z813 96) 112),(R u74 Z2177 74),Z3337,Z5994⟩,⟨(R u89 Z1284 89),(R u112 Z2376 112),Z3704,(R Z6446 u83 83)⟩⟩,⟨⟨⟨Z152,(R (R Z7326 u83 83) u116 116),Z152,Z152⟩,(R u96 Z1653 96),Z2777,Z4971⟩,⟨⟨Z518,(R Z7756 u116 116),Z518,Z518⟩,Z1967,(R (R Z3130 u53 53) u57 57),Z5259⟩,⟨(R u51 Z955 51),Z2232,Z3436,Z6082⟩,⟨(R u89 Z1390 89),(R u112 Z2432 112),Z3830,(R Z6630 u116 116)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R (R Z7421 u77 77) u83 83),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,(R Z1763 u66 66),(R Z2892 u116 116),Z5071⟩,⟨⟨Z622,(R Z7813 u119 119),Z622,Z622⟩,Z2010,Z3182,Z5304⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z2295,Z3517,(R Z6272 u116 116)⟩,⟨(R u21 Z1474 21),(R u112 Z2474 112),Z3878,Z6770⟩⟩,⟨⟨⟨Z283,(R Z7552 u116 116),Z283,Z283⟩,(R Z1865 u116 116),Z2985,Z5138⟩,⟨Z735,(R u112 Z2067 112),(R u48 (R u32 Z3284 32) 48),Z5733⟩,⟨(R u21 Z1164 21),(R Z2343 u77 77),Z3632,Z6374⟩,⟨(R u96 Z1547 96),(R u113 Z2555 113),Z4739,(R Z6928 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z7099 u83 83),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u32 Z1632 32),(R (R Z2731 u85 85) u119 119),Z4818⟩,⟨⟨Z378,(R (R Z7622 u83 83) u116 116),Z378,Z378⟩,Z1934,(R Z3051 u115 115),Z5211⟩,⟨Z883,Z2189,Z3385,(R Z6014 u119 119)⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u112 Z2387 112),Z3756,Z6550⟩⟩,⟨⟨⟨Z159,(R Z7364 u116 116),Z159,Z159⟩,(R u113 (R u65 Z1701 65) 113),Z2783,Z5059⟩,⟨⟨Z557,(R Z7772 u119 119),Z557,Z557⟩,Z1972,Z3146,Z5263⟩,⟨Z993,(R u48 Z2249 48),Z3446,Z6114⟩,⟨(R u32 Z1425 32),(R u112 Z2436 112),Z3859,(R (R Z6659 u116 116) u119 119)⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),(R Z7472 u77 77),(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,(R (R Z1815 u67 67) u115 115),(R u113 (R u89 Z2928 89) 113),Z5091⟩,⟨⟨Z632,(R Z7823 u119 119),Z632,Z632⟩,(R Z2024 u119 119),Z3208,Z5368⟩,⟨(R u21 Z1102 21),Z2308,Z3524,(R (R Z6298 u77 77) u83 83)⟩,⟨(R u89 Z1499 89),(R u112 Z2480 112),Z3882,(R Z6850 u116 116)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z7593 u83 83) u119 119),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1871,Z2990,Z5144⟩,⟨Z739,(R (R (R Z2108 u9 9) u33 33) u57 57),(R u112 (R u96 Z3310 96) 112),Z5745⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R Z2347 u77 77),Z3661,Z6394⟩,⟨(R u96 Z1559 96),(R u51 (R u49 Z2576 49) 51),Z4754,(R (R Z6967 u83 83) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z7139 u116 116),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1642 32),(R (R Z2759 u50 50) u53 53),Z4906⟩,⟨⟨Z403,(R (R Z7628 u83 83) u119 119),Z403,Z403⟩,Z1954,Z3101,Z5224⟩,⟨Z920,Z2217,Z3394,Z6048⟩,⟨(R u89 (R u74 Z1339 74) 89),(R u48 Z2404 48),Z3761,Z6574⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z7384 u116 116) u119 119),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R Z1733 u33 33) u50 50),(R u51 Z2792 51),Z5063⟩,⟨⟨(R Z563 u67 67),(R Z7792 u119 119),(R Z563 u67 67),(R Z563 u67 67)⟩,Z1989,Z3156,Z5267⟩,⟨(R (R Z1037 u83 83) u116 116),(R u48 Z2261 48),Z3456,Z6138⟩,⟨(R u32 Z1432 32),(R u48 Z2461 48),Z3864,Z6686⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),(R (R Z7478 u77 77) u116 116),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,Z1822,(R u113 Z2936 113),Z5104⟩,⟨⟨Z671,(R Z7834 u116 116),Z671,Z671⟩,(R u48 Z2039 48),Z3235,Z5501⟩,⟨Z1140,Z2314,Z3613,(R Z6322 u77 77)⟩,⟨(R u32 Z1521 32),(R u112 Z2487 112),Z4148,(R (R Z6870 u116 116) u119 119)⟩⟩,⟨⟨⟨Z310,(R (R Z7606 u83 83) u116 116),Z310,Z310⟩,Z1899,(R u51 Z3004 51),Z5152⟩,⟨(R Z773 u77 77),(R Z2135 u73 73),Z3322,Z5951⟩,⟨(R u32 Z1218 32),(R u48 Z2352 48),Z3672,(R Z6418 u83 83)⟩,⟨(R u32 Z1575 32),(R u51 (R u49 Z2586 49) 51),Z4763,(R Z7003 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R Z7023 u116 116) u119 119),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,(R u32 Z1581 32),(R u51 (R u49 Z2591 49) 51),Z4775⟩,⟨⟨Z335,(R (R Z7614 u83 83) u119 119),Z335,Z335⟩,Z1922,Z3032,Z5183⟩,⟨(R u48 (R u32 Z793 32) 48),Z2167,Z3328,Z5974⟩,⟨(R u96 Z1242 96),(R u48 Z2363 48),Z3697,(R (R Z6434 u83 83) u119 119)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7159 u116 116) u119 119),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1649 96),Z2774,Z4932⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z7750 u119 119),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,Z1960,Z3109,Z5247⟩,⟨(R u51 Z943 51),Z2229,Z3427,Z6074⟩,⟨(R u74 Z1353 74),(R u112 Z2429 112),Z3813,(R Z6606 u116 116)⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R (R (R Z7417 u77 77) u83 83) u116 116),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,(R Z1760 u66 66),Z2865,Z5068⟩,⟨⟨(R u74 Z593 74),(R (R Z7804 u116 116) u119 119),(R u74 Z593 74),(R u74 Z593 74)⟩,Z1999,Z3179,Z5293⟩,⟨(R u21 Z1044 21),(R u112 Z2279 112),Z3496,Z6162⟩,⟨(R u96 Z1457 96),(R u48 Z2471 48),Z3873,(R Z6744 u119 119)⟩⟩,⟨⟨⟨Z267,(R Z7525 u116 116),Z267,Z267⟩,Z1853,Z2959,Z5122⟩,⟨⟨(R u74 Z714 74),(R Z7841 u116 116),(R u74 Z714 74),(R u74 Z714 74)⟩,(R u112 Z2061 112),(R u48 (R u32 Z3274 32) 48),Z5712⟩,⟨Z1148,Z2333,Z3618,Z6362⟩,⟨(R u32 Z1533 32),(R (R u113 (R Z2521 u81 81) 113) u115 115),Z4296,Z6922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7055 u83 83),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u96 Z1602 96),(R u113 Z2712 113),Z4805⟩,⟨⟨(R Z351 u67 67),(R (R (R Z7619 u83 83) u116 116) u119 119),(R Z351 u67 67),(R Z351 u67 67)⟩,Z1930,(R Z3046 u115 115),Z5194⟩,⟨(R u112 (R u96 Z819 96) 112),(R u74 Z2180 74),Z3339,Z5998⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u112 Z2378 112),Z3706,Z6534⟩⟩,⟨⟨⟨Z153,(R Z7327 u83 83),Z153,Z153⟩,(R u96 Z1655 96),Z2778,Z5007⟩,⟨⟨Z519,(R Z7758 u116 116),Z519,Z519⟩,Z1968,Z3132,Z5260⟩,⟨(R Z957 u17 17),Z2235,Z3437,(R Z6086 u119 119)⟩,⟨(R u89 Z1399 89),(R u112 Z2433 112),Z3831,(R Z6638 u119 119)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z7422 u77 77) u83 83),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1765,(R u113 Z2921 113),Z5072⟩,⟨⟨Z626,(R Z7818 u116 116),Z626,Z626⟩,Z2014,Z3184,Z5305⟩,⟨Z1095,Z2302,Z3519,Z6274⟩,⟨Z1476,(R u112 Z2476 112),Z3879,(R (R Z6812 u83 83) u116 116)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z7553 u116 116) u119 119),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1866,Z2987,Z5139⟩,⟨Z736,(R u112 Z2073 112),(R u112 (R u96 Z3300 96) 112),Z5738⟩,⟨Z1167,(R Z2344 u77 77),Z3635,(R Z6378 u116 116)⟩,⟨(R u96 Z1548 96),(R u113 Z2556 113),Z4742,(R Z6937 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z7101 u83 83) u116 116),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1633 32),Z2734,Z4854⟩,⟨⟨Z379,(R (R Z7623 u83 83) u119 119),Z379,Z379⟩,Z1943,Z3075,Z5213⟩,⟨(R (R Z906 u17 17) u50 50),Z2193,Z3388,Z6030⟩,⟨Z1307,(R u112 Z2390 112),Z3758,(R Z6554 u119 119)⟩⟩,⟨⟨⟨Z184,(R Z7366 u119 119),Z184,Z184⟩,(R u113 (R u65 Z1704 65) 113),Z2784,Z5060⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z7782 u116 116),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z1974,Z3147,Z5264⟩,⟨Z1005,(R u48 Z2254 48),Z3452,(R Z6118 u83 83)⟩,⟨(R u32 Z1426 32),(R u48 Z2456 48),Z3860,(R (R Z6660 u116 116) u119 119)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7474 u77 77) u116 116),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1817 u67 67) u115 115),(R u113 Z2930 113),Z5093⟩,⟨⟨Z634,(R Z7828 u119 119),Z634,Z634⟩,(R Z2027 u119 119),Z3210,Z5422⟩,⟨(R u21 Z1105 21),Z2310,Z3525,(R Z6310 u77 77)⟩,⟨(R u89 Z1505 89),(R u112 Z2481 112),Z3885,(R Z6857 u116 116)⟩⟩,⟨⟨⟨Z300,(R (R Z7599 u83 83) u116 116),Z300,Z300⟩,(R (R Z1894 u33 33) u53 53),Z2991,Z5145⟩,⟨Z740,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3317,Z5746⟩,⟨(R (R Z1198 u85 85) u119 119),(R u48 Z2349 48),Z3665,Z6398⟩,⟨(R u96 Z1560 96),(R u51 (R u49 Z2577 49) 51),Z4757,(R Z6995 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z7141 u119 119),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u96 Z1644 96),Z2763,Z4910⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R Z7629 u83 83) u119 119),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,Z1955,(R Z3103 u116 116),Z5227⟩,⟨(R (R Z930 u66 66) u81 81),Z2218,Z3395,(R Z6050 u83 83)⟩,⟨(R u89 (R u74 Z1341 74) 89),(R u48 Z2405 48),Z3762,(R Z6578 u116 116)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z7385 u116 116),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R Z1735 u33 33) u50 50),Z2795,Z5064⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z7793 u119 119),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,Z1990,Z3157,Z5272⟩,⟨(R (R Z1038 u83 83) u116 116),(R u112 Z2269 112),Z3465,Z6142⟩,⟨(R u96 Z1444 96),(R u48 Z2462 48),Z3866,(R Z6698 u119 119)⟩⟩,⟨⟨⟨Z247,(R (R Z7484 u77 77) u119 119),Z247,Z247⟩,Z1834,(R u113 (R u89 Z2937 89) 113),Z5106⟩,⟨⟨Z679,(R Z7836 u116 116),Z679,Z679⟩,(R u48 Z2045 48),Z3236,Z5524⟩,⟨(R Z1142 u85 85),Z2315,Z3614,(R Z6324 u77 77)⟩,⟨(R u32 Z1522 32),(R u113 Z2507 113),Z4172,(R Z6873 u116 116)⟩⟩,⟨⟨⟨Z320,(R (R Z7608 u83 83) u119 119),Z320,Z320⟩,Z1901,Z3005,Z5160⟩,⟨(R Z774 u77 77),Z2136,Z3323,Z5954⟩,⟨(R u32 Z1221 32),(R u48 Z2359 48),Z3675,(R Z6422 u83 83)⟩,⟨(R u32 Z1576 32),(R u51 (R u49 Z2587 49) 51),Z4765,(R Z7005 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R Z7024 u116 116),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u32 Z1582 32),(R u51 Z2633 51),Z4779⟩,⟨⟨(R Z347 u67 67),(R Z7616 u83 83),(R Z347 u67 67),(R Z347 u67 67)⟩,Z1923,Z3035,Z5184⟩,⟨(R u48 (R u32 Z796 32) 48),(R u74 Z2171 74),Z3333,(R Z5978 u83 83)⟩,⟨(R u96 Z1244 96),(R u48 Z2364 48),Z3701,(R (R Z6436 u83 83) u119 119)⟩⟩,⟨⟨⟨Z141,(R Z7160 u116 116),Z141,Z141⟩,(R u96 Z1650 96),Z2775,Z4940⟩,⟨⟨Z512,(R Z7754 u116 116),Z512,Z512⟩,Z1962,Z3115,Z5253⟩,⟨(R u51 Z946 51),Z2230,Z3433,Z6076⟩,⟨Z1360,(R u112 Z2430 112),Z3823,Z6610⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z7418 u77 77) u83 83),(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z1761 u66 66),Z2866,Z5069⟩,⟨⟨Z616,(R Z7805 u116 116),Z616,Z616⟩,Z2002,Z3180,Z5298⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R u112 Z2281 112),Z3500,Z6266⟩,⟨(R u96 Z1458 96),(R u112 Z2472 112),Z3874,Z6746⟩⟩,⟨⟨⟨Z272,(R Z7533 u116 116),Z272,Z272⟩,Z1857,Z2978,Z5127⟩,⟨⟨(R u74 Z715 74),(R Z7844 u119 119),(R u74 Z715 74),(R u74 Z715 74)⟩,(R u112 Z2064 112),(R u48 (R u32 Z3280 32) 48),Z5720⟩,⟨(R u21 Z1160 21),Z2338,Z3619,Z6366⟩,⟨(R u32 Z1534 32),(R u113 Z2553 113),Z4733,Z6923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z7090,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u96 Z1604 96),(R u113 Z2713 113),Z4814⟩,⟨⟨Z354,(R (R Z7620 u83 83) u116 116),Z354,Z354⟩,Z1931,(R Z3047 u115 115),Z5197⟩,⟨(R u112 (R u96 Z822 96) 112),(R u74 Z2182 74),Z3372,Z6002⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u112 Z2385 112),Z3708,Z6538⟩⟩,⟨⟨⟨Z155,(R (R Z7328 u83 83) u119 119),Z155,Z155⟩,(R u96 Z1658 96),Z2780,Z5057⟩,⟨⟨(R Z533 u9 9),(R Z7764 u119 119),(R Z533 u9 9),(R Z533 u9 9)⟩,Z1969,Z3133,Z5261⟩,⟨Z989,Z2238,Z3439,Z6098⟩,⟨(R u89 Z1402 89),(R u112 Z2434 112),Z3832,Z6650⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R (R Z7455 u77 77) u116 116),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,Z1796,(R u113 Z2924 113),Z5077⟩,⟨⟨Z627,(R (R Z7819 u116 116) u119 119),Z627,Z627⟩,Z2016,Z3189,Z5306⟩,⟨(R u21 Z1098 21),Z2304,Z3521,(R Z6278 u119 119)⟩,⟨(R u21 Z1480 21),(R u112 Z2477 112),Z3880,(R (R Z6814 u83 83) u119 119)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z7554 u116 116),(R Z295 u66 66),(R Z295 u66 66)⟩,(R Z1869 u116 116),Z2988,Z5141⟩,⟨Z737,Z2083,(R u112 (R u96 Z3306 96) 112),Z5743⟩,⟨(R (R Z1195 u83 83) u85 85),(R Z2345 u77 77),Z3639,(R Z6386 u119 119)⟩,⟨(R u96 Z1549 96),(R u113 Z2557 113),Z4746,(R (R Z6965 u83 83) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z7103 u83 83) u119 119),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u32 Z1636 32),Z2748,Z4868⟩,⟨⟨Z380,(R Z7625 u83 83),Z380,Z380⟩,Z1948,Z3077,Z5217⟩,⟨(R (R Z907 u17 17) u50 50),Z2202,Z3392,(R Z6042 u77 77)⟩,⟨(R (R Z1330 u10 10) u25 25),(R u48 Z2402 48),Z3759,Z6566⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z7371 u116 116),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u113 (R u65 Z1705 65) 113),Z2785,Z5061⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z7783 u116 116) u119 119),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,Z1976,Z3154,Z5265⟩,⟨Z1015,(R u48 Z2255 48),Z3454,Z6130⟩,⟨(R u32 Z1430 32),(R u48 Z2457 48),Z3861,(R Z6666 u116 116)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z7475 u77 77) u116 116) u119 119),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1818,(R u113 Z2933 113),Z5097⟩,⟨⟨(R Z640 u9 9),(R Z7829 u119 119),(R Z640 u9 9),(R Z640 u9 9)⟩,(R Z2028 u119 119),Z3233,Z5455⟩,⟨Z1133,Z2312,Z3564,(R Z6314 u77 77)⟩,⟨(R (R Z1516 u77 77) u85 85),(R u112 Z2483 112),Z3886,(R Z6859 u119 119)⟩⟩,⟨⟨⟨Z308,(R (R Z7601 u83 83) u119 119),Z308,Z308⟩,(R (R Z1896 u33 33) u53 53),Z2997,Z5146⟩,⟨Z749,(R Z2133 u73 73),Z3319,Z5879⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R u48 Z2350 48),Z3668,(R Z6410 u83 83)⟩,⟨(R u32 Z1573 32),(R u51 (R u49 Z2578 49) 51),Z4760,Z6999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z7146 u116 116),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u96 Z1645 96),Z2764,Z4912⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z7735 u116 116),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,Z1956,(R Z3104 u116 116),Z5230⟩,⟨(R (R Z933 u66 66) u81 81),Z2223,Z3397,Z6062⟩,⟨(R u89 Z1342 89),(R u48 Z2407 48),Z3763,(R Z6586 u119 119)⟩⟩,⟨⟨⟨Z194,(R Z7386 u116 116),Z194,Z194⟩,(R (R Z1736 u33 33) u50 50),Z2796,Z5065⟩,⟨⟨(R Z588 u10 10),Z7794,(R Z588 u10 10),(R Z588 u10 10)⟩,Z1993,Z3158,Z5277⟩,⟨(R (R Z1039 u83 83) u116 116),(R u112 Z2273 112),Z3488,(R Z6146 u116 116)⟩,⟨(R u96 Z1446 96),(R u48 Z2466 48),Z3868,(R Z6725 u116 116)⟩⟩,⟨⟨⟨Z261,(R Z7494 u83 83),Z261,Z261⟩,Z1845,(R u113 (R u89 Z2939 89) 113),Z5107⟩,⟨⟨Z680,(R (R Z7837 u116 116) u119 119),Z680,Z680⟩,(R u48 Z2048 48),Z3260,Z5537⟩,⟨(R Z1143 u85 85),Z2326,Z3615,(R (R Z6326 u77 77) u116 116)⟩,⟨(R u32 Z1523 32),(R u113 Z2508 113),Z4212,(R Z6879 u119 119)⟩⟩,⟨⟨⟨Z321,(R Z7611 u83 83),Z321,Z321⟩,Z1906,Z3026,Z5167⟩,⟨Z775,Z2144,Z3325,Z5958⟩,⟨(R u96 Z1232 96),(R u48 Z2360 48),Z3679,(R (R Z6426 u83 83) u116 116)⟩,⟨(R u32 Z1578 32),(R u51 (R u49 Z2588 49) 51),Z4768,(R Z7010 u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15733 ok15733)
