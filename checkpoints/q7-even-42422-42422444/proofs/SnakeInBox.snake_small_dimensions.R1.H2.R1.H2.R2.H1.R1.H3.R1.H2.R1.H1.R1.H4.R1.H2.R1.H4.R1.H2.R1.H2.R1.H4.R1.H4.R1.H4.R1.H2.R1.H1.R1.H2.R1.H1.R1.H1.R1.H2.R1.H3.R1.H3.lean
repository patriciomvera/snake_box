import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s15585 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 107761669881924) (lf 1204357) (lf 1204357)) (lf 16980091053) (lf 16846266603) (lf 6346391615862070296604)) (node (node (lf 118209782210711) (lf 1098969576329035814) (lf 118209782210711) (lf 118209782210711)) (lf 119310502125765) (lf 140204444672215) (lf 7822257243650597011486)) (node (node (lf 6789194545579406164104) (lf 135247849963624) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5704933445) (lf 2105585) (lf 88520753512470)) (node (lf 16308953235) (lf 16980353229) (lf 3449251) (lf 134153975898228))) (node (node (node (lf 92918464454789) (lf 1126015365093998674) (lf 92918464454789) (lf 92918464454789)) (lf 12819226783) (lf 139104396091597) (lf 6862963500321660567580)) (node (node (lf 1286173) (lf 129755929460844) (lf 1286173) (lf 1286173)) (lf 114912724082885) (lf 1153058410315055288) (lf 9371927861033094037534)) (node (lf 97318390292621) (lf 65426781003799) (lf 3326229) (lf 11409825934)) (node (lf 11437512784544570728470) (lf 14966972575) (lf 878288799225069596) (lf 7305658325498614562824))) (node (node (node (lf 95668115996815) (lf 9224263832052555104278) (lf 95668115996815) (lf 95668115996815)) (lf 1450145) (lf 1153054011597390000) (lf 9371783744745506291740)) (node (node (lf 1319057) (lf 1126007667170328644) (lf 1319057) (lf 1319057)) (lf 113813078204559) (lf 9298289549712696230074) (lf 9150548929844295155764)) (node (lf 8707709976289488486540) (lf 14564384969) (lf 3408193) (lf 88520753266710)) (node (lf 12416639145) (lf 1712289) (lf 8043618164838932889616) (lf 135249460822134))) (node (node (node (lf 1237139) (lf 93469629333542) (lf 1237139) (lf 1237139)) (lf 7822338331541218279556) (lf 139104664576213) (lf 6715398556030482104350)) (node (node (lf 1324087980348211239) (lf 115462277808210) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 16174948553) (lf 9445872510601273245884) (lf 9371927876426256826426)) (node (lf 11879702701) (lf 1126021967331868874) (lf 3375457) (lf 108863060975686)) (node (lf 4094124077) (lf 860231) (lf 9371657641756916432920) (lf 891802895702868004)))) (node (node (node (node (lf 9463472261) (lf 108861181509702) (lf 9463472261) (lf 9463472261)) (lf 8523341883) (lf 16846250155) (lf 7379409283991684235292)) (node (node (lf 1253401) (lf 107763548880964) (lf 1253401) (lf 1253401)) (lf 972891882211819716) (lf 140204310192311) (lf 9150422816960100646942)) (node (lf 828759099802173576) (lf 121510330785989) (lf 3482023) (lf 11409825932)) (node (lf 133053390684306) (lf 8523604059) (lf 3219847) (lf 17247879272))) (node (node (node (lf 900803498022609028) (lf 135249460641896) (lf 900803498022609028) (lf 900803498022609028)) (lf 516145) (lf 139104127590573) (lf 7379508363183486566428)) (node (node (lf 120958896832669) (lf 115460130275410) (lf 120958896832669) (lf 120958896832669)) (lf 112713566560397) (lf 69827377979451) (lf 8043618178033072422952)) (node (lf 130303739125925) (lf 135804116164807) (lf 3260709) (lf 13557309582)) (node (lf 12282290327) (lf 1056857) (lf 981891931754414110) (lf 93467616018440))) (node (node (node (lf 113261375897743) (lf 1107978977828323364) (lf 113261375897743) (lf 113261375897743)) (lf 1663171) (lf 2007283) (lf 8043735265026314502172)) (node (node (lf 160532187676709) (lf 1107996572296069190) (lf 160532187676709) (lf 160532187676709)) (lf 8191291231262545068174) (lf 68727329366109) (lf 7896161326730020814902)) (node (lf 97318524510351) (lf 16711885013) (lf 3547567) (lf 90170758856740)) (node (lf 12416524441) (lf 1876163) (lf 5829873772398985314328) (lf 111061815623718))) (node (node (node (lf 5704491033) (lf 891803992664358950) (lf 5704491033) (lf 5704491033)) (lf 1630279) (lf 136905641074869) (lf 6862999530218191224862)) (node (node (lf 12215238823) (lf 135253487173736) (lf 12215238823) (lf 12215238823)) (lf 185823237144659) (lf 115457138711701987074490430) (lf 88520216608776)) (node (lf 11879686313) (lf 6241869853) (lf 3490145) (lf 129753781903468)) (node (lf 8389107765) (lf 909351) (lf 7895963151853741735960) (lf 1107975677817045028)))) (node (node (node (node (lf 13221601413) (lf 129755929231468) (lf 13221601413) (lf 13221601413)) (lf 8523341855) (lf 68727060930637) (lf 7895918118056491204636)) (node (node (lf 253981) (lf 111063963353158) (lf 253981) (lf 253981)) (lf 129207314800843) (lf 1144050111280234678) (lf 7896161313535881281566)) (node (lf 129205167055019) (lf 990910679573217476) (lf 3211529) (lf 10805674088)) (node (lf 16443187381) (lf 14967070935) (lf 3473789) (lf 1126029660020228204))) (node (node (node (lf 112709673787525) (lf 137448483930222) (lf 112709673787525) (lf 112709673787525)) (lf 1564857) (lf 8523751535) (lf 8043600157037493141532)) (node (node (lf 999903581619609750) (lf 135251339690088) (lf 999903581619609750) (lf 999903581619609750)) (lf 130306960629901) (lf 140204713140459) (lf 7896026214343152943150)) (node (lf 130304007577765) (lf 9076770979996205891734) (lf 3309863) (lf 135250735906934)) (node (lf 9076653869361651826838) (lf 1827033) (lf 6862891436130552741904) (lf 111059802112008))) (node (node (node (lf 79724190736521) (lf 891802893555384356) (lf 79724190736521) (lf 79724190736521)) (lf 178126521434181) (lf 16846315731) (lf 9371927859933582409756)) (node (node (lf 125906229469349) (lf 108859033976902) (lf 125906229469349) (lf 125906229469349)) (lf 5436416017) (lf 114852675792889672121417788) (lf 8043681238323460374586)) (node (lf 105015105904783) (lf 121510733439179) (lf 3342661) (lf 111061815795750)) (node (lf 12685107371) (lf 15906676933) (lf 8043483061248158040088) (lf 11409653870))) (node (node (node (lf 151738242203672) (lf 111061815328806) (lf 151738242203672) (lf 151738242203672)) (lf 117661167575234) (lf 9298276040563618513076) (lf 7822239229252087496734)) (node (node (lf 57727112241161) (lf 135253487173742) (lf 57727112241161) (lf 57727112241161)) (lf 118211795902611) (lf 1153061708849987774) (lf 93469294002184)) (node (lf 16174686377) (lf 8389369885) (lf 3457393) (lf 107762944950340)) (node (lf 12685107381) (lf 8121098345) (lf 8855256894083166552088) (lf 91268995465254)))) (node (node (node (node (lf 22541666230281) (lf 1062964970310697042) (lf 22541666230281) (lf 22541666230281)) (lf 17114325179) (lf 132507057873069) (lf 9297870667660967264284)) (node (node (lf 6107389981) (lf 1098987172139008070) (lf 6107389981) (lf 6107389981)) (lf 1053962173263995074) (lf 113643749955257345633878072) (lf 9371909846634584522782)) (node (lf 128655344124075) (lf 1098999269854716100) (lf 3490065) (lf 137449759146106)) (node (lf 134702859460773) (lf 14967038159) (lf 3383707) (lf 747674513084563464))) (node (node (node (lf 918828891648401540) (lf 882798995519864854) (lf 918828891648401540) (lf 918828891648401540)) (lf 1548465) (lf 111225898279995991730552880) (lf 8043618171436002656284)) (node (node (lf 270353) (lf 111063828643908) (lf 270353) (lf 270353)) (lf 114912858300615) (lf 9372081034555501134042) (lf 7822320306140008218676)) (node (lf 130303739076749) (lf 8120901717) (lf 3359031) (lf 945844442500841494)) (node (lf 3825541145) (lf 1810641) (lf 7379409277394614468624) (lf 13557153932))) (node (node (node (lf 114910844559503) (lf 945846089083928612) (lf 114910844559503) (lf 114910844559503)) (lf 125908377215173) (lf 68727597867093) (lf 7895963155152276619294)) (node (node (lf 1026915284316102788) (lf 1098987168515080262) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 16174948559) (lf 139104664527037) (lf 8043744288718243676218)) (node (lf 855780697969049742) (lf 999920078253867210) (lf 3277139) (lf 91270270533670)) (node (lf 16845889723) (lf 15369543845) (lf 7379409281792660979736) (lf 135249326424174))) (node (node (node (lf 47830836387863) (lf 945847188192903206) (lf 47830836387863) (lf 47830836387863)) (lf 40136939708425) (lf 2023543) (lf 9371765731446508404766)) (node (node (lf 101716168335525) (lf 1108000964973756498) (lf 101716168335525) (lf 101716168335525)) (lf 8929206032956583854226) (lf 1056881) (lf 945844441561317384)) (node (lf 12550840467) (lf 14832853149) (lf 3178869) (lf 1107994370789785670)) (node (lf 12685058221) (lf 7047028777) (lf 8043735262827291246616) (lf 129753781747820))))) (node (node (node (node (node (lf 1597573) (lf 111063963123782) (lf 1597573) (lf 1597573)) (lf 4228341815) (lf 15906726091) (lf 6641539521041959993372)) (node (node (lf 819742003801809042) (lf 1107976775717994534) (lf 819742003801809042) (lf 819742003801809042)) (lf 110514274869385) (lf 140204444672183) (lf 7896044219945569435678)) (node (lf 828759099802173604) (lf 7852433491) (lf 3318163) (lf 90170759151652)) (node (lf 16308986003) (lf 14832738461) (lf 3506553) (lf 115459526295634))) (node (node (node (lf 110510650499205) (lf 129751902421096) (lf 110510650499205) (lf 110510650499205)) (lf 17114325167) (lf 139104396091565) (lf 9297933718055750565916)) (node (node (lf 499741) (lf 13557383278) (lf 499741) (lf 499741)) (lf 130306155323595) (lf 1153058410180837560) (lf 7379508369780556333096)) (node (lf 130304007577771) (lf 119311441748167) (lf 3211543) (lf 107762945212484)) (node (lf 12416639143) (lf 17114587295) (lf 878304192388087836) (lf 9076545756577952743432))) (node (node (node (lf 113260302041231) (lf 111060741586966) (lf 113260302041231) (lf 113260302041231)) (lf 9445588753034933305504) (lf 16577896691) (lf 8043681221830785957916)) (node (node (lf 1351717) (lf 9224480030123436720196) (lf 1351717) (lf 1351717)) (lf 122609439694991) (lf 9372076526007534436538) (lf 9298140896832749518900)) (node (lf 8707709976289488437388) (lf 16711885015) (lf 3473729) (lf 747687708901818404)) (node (lf 16711622839) (lf 9445732885817342951584) (lf 7822320286348798918672) (lf 747687707492532260))) (node (node (node (lf 14161207443) (lf 882796793409601574) (lf 14161207443) (lf 14161207443)) (lf 8412634141899923931268) (lf 134706483601589) (lf 6862972508620426952734)) (node (node (lf 100617059377319) (lf 129755928952936) (lf 100617059377319) (lf 100617059377319)) (lf 14027399313) (lf 115457138711704186634747966) (lf 9371909876321398472788)) (node (lf 11879702697) (lf 6241869909) (lf 3408225) (lf 13557383329)) (node (lf 4094124061) (lf 860199) (lf 6641584554839210524696) (lf 111061681422372)))) (node (node (node (node (lf 11074084997) (lf 1107994369514717254) (lf 11074084997) (lf 11074084997)) (lf 4228309023) (lf 15772246187) (lf 7526983236581629083676)) (node (node (lf 1677910025) (lf 107763548930116) (lf 1677910025) (lf 1677910025)) (lf 7969930299079227113608) (lf 1144050661371822294) (lf 9297996769550045495326)) (node (lf 828759099802157192) (lf 134705007206611) (lf 3514795) (lf 107762945196100)) (node (lf 133053390700690) (lf 6376087583) (lf 3375485) (lf 135250735710312))) (node (node (node (lf 900812294115631236) (lf 129751902437484) (lf 900812294115631236) (lf 900812294115631236)) (lf 499761) (lf 139104127393965) (lf 8043591149838238384156)) (node (node (lf 4228112407) (lf 115460130324562) (lf 4228112407) (lf 4228112407)) (lf 121509793849485) (lf 68727731871803) (lf 7822320299542938452008)) (node (lf 103915460059277) (lf 118211661586583) (lf 3309861) (lf 115459526606930)) (node (lf 16577388711) (lf 729121) (lf 981891933633462330) (lf 93467616067592))) (node (node (node (lf 1225005489071464456) (lf 882795693897973796) (lf 1225005489071464456) (lf 1225005489071464456)) (lf 1728707) (lf 16846348531) (lf 8855419025868775440412)) (node (node (lf 99517413531813) (lf 945864780378947654) (lf 99517413531813) (lf 99517413531813)) (lf 999913480378728590) (lf 114852675792889672658419804) (lf 8855401025763917086774)) (node (lf 97318524477583) (lf 1794139) (lf 3178821) (lf 90170758905892)) (node (lf 16711622825) (lf 1990891) (lf 6198808653873847435288) (lf 91268861198374))) (node (node (node (lf 5704687641) (lf 891803993067012134) (lf 5704687641) (lf 5704687641)) (lf 118211393167559) (lf 139104664461525) (lf 7822230222052832739358)) (node (node (lf 1384489) (lf 129755928969324) (lf 1384489) (lf 1384489)) (lf 185823505580115) (lf 1153061709118619838) (lf 725162012505718792)) (node (lf 11879686289) (lf 8389369941) (lf 3514795) (lf 11409825902)) (node (lf 4094009373) (lf 974919) (lf 7895990173451506008088) (lf 93469629595686)))) (node (node (node (node (lf 13221798021) (lf 13557153902) (lf 13221798021) (lf 13221798021)) (lf 12819325111) (lf 68727060930605) (lf 8043492070646436053020)) (node (node (lf 3959676957) (lf 945864784808132678) (lf 3959676957) (lf 3959676957)) (lf 8634058124478226456770) (lf 66528440393833) (lf 8043735266125826129950)) (node (lf 102266259734699) (lf 1098999269854716114) (lf 3326217) (lf 10805674094)) (node (lf 12685058213) (lf 14967070927) (lf 3506557) (lf 135250735710318))) (node (node (node (lf 112711552835717) (lf 1108019658282156148) (lf 112711552835717) (lf 112711552835717)) (lf 1564849) (lf 69826572574799) (lf 7379535384781250838556)) (node (node (lf 8191210140627843072142) (lf 134151828045934) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 8707854109071898132676) (lf 139105067032763) (lf 8043618181331607306286)) (node (lf 130304007577741) (lf 9076798001593970114710) (lf 3424553) (lf 738678859641421846)) (node (lf 3825655833) (lf 1827025) (lf 7379400270195359711248) (lf 1107996568135319560))) (node (node (node (lf 97316511015053) (lf 111061681111076) (lf 97316511015053) (lf 97316511015053)) (lf 178126521466949) (lf 2056435) (lf 6715371534432717832222)) (node (node (lf 99517413499013) (lf 1098987168515031110) (lf 99517413499013) (lf 99517413499013)) (lf 7583965201) (lf 114852675792886373586534460) (lf 8043699252721969889338)) (node (lf 105015105872015) (lf 138003542139091) (lf 3490125) (lf 945847192018108454)) (node (lf 16845873339) (lf 15906676901) (lf 6198817661073102192664) (lf 135251339870326))) (node (node (node (lf 151738242203676) (lf 1062960573874798630) (lf 151738242203676) (lf 151738242203676)) (lf 117661570228418) (lf 9298276040563618382004) (lf 8043600158137004769310)) (node (node (lf 57727112224777) (lf 137452510462062) (lf 57727112224777) (lf 57727112224777)) (lf 8929206034056162730178) (lf 1056895) (lf 882794046778015752)) (node (lf 8855234388183685070992) (lf 14832853205) (lf 3482023) (lf 111063963279430)) (node (lf 12685107373) (lf 7584161865) (lf 9150404799263056248856) (lf 1098969578073915430)))) (node (node (node (node (lf 40133852274697) (lf 115458251276370) (lf 40133852274697) (lf 40133852274697)) (lf 12819292335) (lf 139104127639725) (lf 9371657643955939688476)) (node (node (lf 483359) (lf 1107994371393765446) (lf 483359) (lf 483359)) (lf 1053962173398212802) (lf 136905775554777) (lf 8855419026968287068190)) (node (lf 1417261) (lf 1761367) (lf 3522833) (lf 88520753528854)) (node (lf 1098981675520925860) (lf 17114587351) (lf 3408255) (lf 93468018933768))) (node (node (node (lf 918828892453732493) (lf 1107978976888799254) (lf 918828892453732493) (lf 918828892453732493)) (lf 1548449) (lf 111225898279994892218925104) (lf 8855274910680699322396)) (node (node (lf 1319071) (lf 1107996572161851460) (lf 1319071) (lf 1319071)) (lf 114912858300559) (lf 9372081034555501134010) (lf 8855392017465150701620)) (node (lf 130304812884109) (lf 5973385241) (lf 3359035) (lf 88520753217558)) (node (lf 8120639529) (lf 1810593) (lf 8043492064049366286352) (lf 9530605672))) (node (node (node (lf 7674638256168252850316) (lf 90167336304676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 125907571875973) (lf 68727597867061) (lf 8043537107742221467678)) (node (node (lf 1026919682362613892) (lf 1107994367904038982) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 14027448465) (lf 9445872513900345131196) (lf 8855419042361449857082)) (node (lf 3288702993) (lf 1126021967399051474) (lf 3293523) (lf 141298385141798)) (node (lf 16845856939) (lf 1099008066820014244) (lf 7822131139562495524888) (lf 82472902393878))) (node (node (node (lf 47832447000599) (lf 945847188595556390) (lf 47832447000599) (lf 47832447000599)) (lf 57729259986953) (lf 8523817079) (lf 7379535385880762466334)) (node (node (lf 92919941079177) (lf 1098993765584846930) (lf 92919941079177) (lf 92919941079177)) (lf 8929206034056095482002) (lf 2105599) (lf 88519813693448)) (node (lf 16308936851) (lf 14832804045) (lf 3277173) (lf 115462278226002)) (node (lf 12685058205) (lf 66528037642313) (lf 8855401009271242670104) (lf 11409670254))))) (node (node (node (node (node (lf 1597587) (lf 945864782929084486) (lf 1597587) (lf 1597587)) (lf 4228341807) (lf 15906726059) (lf 6715326497336932417564)) (node (node (lf 963857191877664914) (lf 891820489767960644) (lf 963857191877664914) (lf 963857191877664914)) (lf 114912455614601) (lf 136905775308983) (lf 8043618172535514284062)) (node (lf 792726454291169416) (lf 7852433477) (lf 3350935) (lf 141298251169828)) (node (lf 133053390700724) (lf 6376087639) (lf 3539321) (lf 115459526344786))) (node (node (node (lf 110512261177481) (lf 9530359912) (lf 110512261177481) (lf 110512261177481)) (lf 17114325151) (lf 132507057627309) (lf 6862972507520915324956)) (node (node (lf 761885) (lf 134153975971956) (lf 761885) (lf 761885)) (lf 114912724082829) (lf 2056315) (lf 7896026211044618059816)) (node (lf 103915460059301) (lf 135804250415303) (lf 3424537) (lf 141300398669892)) (node (lf 135802102669479) (lf 778329) (lf 981891931620196380) (lf 882798994580340744))) (node (node (node (lf 113261375783055) (lf 111060741636118) (lf 113261375783055) (lf 113261375783055)) (lf 1614019) (lf 16846332147) (lf 8043699236229295472668)) (node (node (lf 160531650773029) (lf 111063962812486) (lf 160531650773029) (lf 160531650773029)) (lf 122609439662223) (lf 2072701) (lf 9298239976024551850036)) (node (lf 1433647) (lf 14564384921) (lf 3506497) (lf 111061681578020)) (node (lf 12416622761) (lf 1925349) (lf 7896107262643771342864) (lf 93469495361572))) (node (node (node (lf 1728659) (lf 882796793812254758) (lf 1728659) (lf 1728659)) (lf 8412670170696942895236) (lf 139104933028053) (lf 7895990176750040891422)) (node (node (lf 11678318759) (lf 13556891752) (lf 11678318759) (lf 11678318759)) (lf 16174948497) (lf 115457138711704186634616894) (lf 10805674113)) (node (lf 11879702673) (lf 6241869901) (lf 3440993) (lf 115460130742354)) (node (lf 8389107771) (lf 974959) (lf 6715371531134182948888) (lf 90169483788324)))) (node (node (node (node (lf 13221568645) (lf 115462278070354) (lf 13221568645) (lf 13221568645)) (lf 4228243487) (lf 1126029664986939562) (lf 7600770212876601507868)) (node (node (lf 84628054252200188107210760) (lf 1098986072627380292) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 972891882211803272) (lf 1144050661371822262) (lf 9371783745845017919518)) (node (lf 102816082665643) (lf 134704470319301) (lf 3547567) (lf 108862456823878)) (node (lf 1482805) (lf 8523604055) (lf 3391869) (lf 141303753916520))) (node (node (node (lf 900812294652502148) (lf 134149948997742) (lf 900812294652502148) (lf 900812294652502148)) (lf 96718788214909369626001440) (lf 9298240007368015970476) (lf 6863008536317934354460)) (node (node (lf 6375858207) (lf 11409408104) (lf 6375858207) (lf 6375858207)) (lf 130305886871693) (lf 69827243499579) (lf 8043618180232095678508)) (node (lf 130303739125901) (lf 135804653068487) (lf 3326245) (lf 10805690472)) (node (lf 16577388695) (lf 106390194915959185433296928) (lf 7379382255796850196496) (lf 1107978975949275144))) (node (node (node (lf 1225023082331373585) (lf 882795694300626980) (lf 1225023082331373585) (lf 1225023082331373585)) (lf 1613893) (lf 16577880275) (lf 9150566931048665137180)) (node (node (lf 125905692598437) (lf 945864780781600838) (lf 125905692598437) (lf 125905692598437)) (lf 5436465169) (lf 114852675792889672658419772) (lf 9150548930943806783542)) (node (lf 105015105904807) (lf 6376087635) (lf 3260741) (lf 882796797234806822)) (node (lf 8254906427) (lf 133056612303042) (lf 6862891440528599253016) (lf 108863060803654))) (node (node (node (lf 5704687645) (lf 9076689888258703278118) (lf 5704687645) (lf 5704687645)) (lf 963883583378350274) (lf 139104664461493) (lf 8043591150937750011934)) (node (node (lf 22542605918217) (lf 1108015264262176876) (lf 22542605918217) (lf 22542605918217)) (lf 185823505596499) (lf 9445881521099733975230) (lf 738678858701897736)) (node (lf 16174686381) (lf 6241820701) (lf 3539297) (lf 891820489163980868)) (node (lf 8389107757) (lf 974887) (lf 7822230218754297856024) (lf 945847190743040038)))) (node (node (node (node (lf 882795696314450053) (lf 134153975742580) (lf 882795696314450053) (lf 882795696314450053)) (lf 12819325103) (lf 68726792233005) (lf 8855148809891132719132)) (node (node (lf 6107160605) (lf 108863060508742) (lf 6107160605) (lf 6107160605)) (lf 981897982156300482) (lf 113643749955258445950812216) (lf 8043744273325080887326)) (node (lf 128654538801323) (lf 1098997070630109380) (lf 3440913) (lf 134151224262772)) (node (lf 16443220149) (lf 17114587355) (lf 3539325) (lf 141303753916526))) (node (node (node (lf 774704907479523460) (lf 7305649325995941199894) (lf 774704907479523460) (lf 774704907479523460)) (lf 1564833) (lf 69826572574767) (lf 7527109337371195686940)) (node (node (lf 1318945) (lf 135251339690094) (lf 1318945) (lf 1318945)) (lf 8117504253868195217548) (lf 140204578791611) (lf 7822239241346715402292)) (node (lf 103915460010125) (lf 5973401685) (lf 3391789) (lf 93469294116886)) (node (lf 3825639449) (lf 1826977) (lf 8043483056850111528976) (lf 90169484083236))) (node (node (node (lf 114908697059469) (lf 111061681160228) (lf 114908697059469) (lf 114908697059469)) (lf 117111747322053) (lf 1990867) (lf 6862945487022662680606)) (node (node (lf 810742502202318980) (lf 1107994367903989830) (lf 810742502202318980) (lf 810742502202318980)) (lf 14027448525) (lf 139105067245805) (lf 7896161328929044070458)) (node (lf 855780697969082534) (lf 122610245066955) (lf 3162451) (lf 91270270484518)) (node (lf 138001394393259) (lf 16443547845) (lf 6420178589958019465240) (lf 13557137512))) (node (node (node (lf 1237015) (lf 111061815377958) (lf 1237015) (lf 1237015)) (lf 1646665) (lf 9298262528114529304756) (lf 8855256897381701435422)) (node (node (lf 89464347826477860678565896) (lf 1108019662308687988) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8043744303020015894674) (lf 1056893) (lf 891801246032773128)) (node (lf 12550856885) (lf 14832853197) (lf 3506545) (lf 108862456528966)) (node (lf 12685107357) (lf 8121032777) (lf 9371765728147973521432) (lf 115460130586706)))) (node (node (node (node (lf 40134926082057) (lf 1098993767329726546) (lf 40134926082057) (lf 40134926082057)) (lf 12819292319) (lf 139104396091621) (lf 6862945485923151052828)) (node (node (lf 745503) (lf 115462278299730) (lf 745503) (lf 745503)) (lf 1679437) (lf 1153058410315284664) (lf 9150566932148176764958)) (node (lf 1351139265865973805) (lf 65426781003847) (lf 3178773) (lf 90170759168036)) (node (lf 1499191) (lf 14967038111) (lf 3506559) (lf 78074453229576))) (node (node (node (lf 918828892453707908) (lf 891795196571336726) (lf 918828892453707908) (lf 918828892453707908)) (lf 1515697) (lf 140753663525072) (lf 9150422815860589019164)) (node (node (lf 1319069) (lf 107759522349124) (lf 1319069) (lf 1319069)) (lf 114912858267791) (lf 9372081034555501002938) (lf 9150539922645040398388)) (node (lf 6936768500368374268044) (lf 8120901657) (lf 3350935) (lf 141297311350806)) (node (lf 8120639513) (lf 1777873) (lf 7379508356586416799760) (lf 129751902683244))) (node (node (node (lf 7674638256168252850312) (lf 1107975676206317604) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 125908377247941) (lf 1675405039931916340) (lf 6862963501421172195358)) (node (node (lf 1026919682631049348) (lf 115462277759058) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 14027432137) (lf 9445872513900345000124) (lf 9150566947541339553850)) (node (lf 3288670225) (lf 1126021967399051466) (lf 3342675) (lf 1107976778603741222)) (node (lf 1126004373065261226) (lf 909417) (lf 8043492068447412797464) (lf 82472902443030))) (node (node (node (lf 47832447049751) (lf 91266847932454) (lf 47832447049751) (lf 47832447049751)) (lf 57729259970569) (lf 69827109511255) (lf 7527109338470707314718)) (node (node (lf 97318121824393) (lf 1108000964973805650) (lf 97318121824393) (lf 97318121824393)) (lf 1744981) (lf 2105597) (lf 88519813742600)) (node (lf 12550856851) (lf 16980353237) (lf 3309941) (lf 13557309544)) (node (lf 16980091061) (lf 66528037642281) (lf 9371909843336049639448) (lf 135251339886710))))) (node (node (node (node (node (lf 13020315780) (lf 108861181460550) (lf 13020315780) (lf 13020315780)) (lf 4228341791) (lf 16846250187) (lf 6862900449926877265948)) (node (node (lf 963870386419859607) (lf 945863685296504900) (lf 963870386419859607) (lf 963870386419859607)) (lf 119310502125705) (lf 140204310421719) (lf 8855274911780210950174)) (node (lf 828755251310133384) (lf 119311307530437) (lf 3449251) (lf 91270270779430)) (node (lf 133053122248850) (lf 6376087631) (lf 3187075) (lf 10805428328))) (node (node (node (lf 756688309946753156) (lf 134149948997736) (lf 756688309946753156) (lf 756688309946753156)) (lf 516153) (lf 139104127590605) (lf 6862999529118679597084)) (node (node (lf 103364831715468) (lf 135253487599734) (lf 103364831715468) (lf 103364831715468)) (lf 121509793849541) (lf 69827377979483) (lf 7379535391378320605224)) (node (lf 95119232770189) (lf 122609976631495) (lf 3178789) (lf 108862456840262)) (node (lf 12819292327) (lf 761945) (lf 878304192522305566) (lf 111062084026376))) (node (node (node (lf 927837191354318991) (lf 1107996569074843670) (lf 927837191354318991) (lf 927837191354318991)) (lf 1630403) (lf 16443662547) (lf 7896161312436369653788)) (node (node (lf 160532187643941) (lf 111063962861638) (lf 160532187643941) (lf 160532187643941)) (lf 999913480378728646) (lf 68727732084845) (lf 8043618185729653817398)) (node (lf 97318524510375) (lf 14564368585) (lf 3522881) (lf 945846092506480676)) (node (lf 16711622837) (lf 1990885) (lf 8043681215233716191248) (lf 93469629579302))) (node (node (node (lf 3557007385) (lf 909835987520634918) (lf 3557007385) (lf 3557007385)) (lf 8412670172895966150788) (lf 139104933028021) (lf 8043564129339985739806)) (node (node (lf 12215189671) (lf 134153975529576) (lf 12215189671) (lf 12215189671)) (lf 1728595) (lf 115457138711704186097745982) (lf 88520082391048)) (node (lf 16174686383) (lf 8389369947) (lf 3473761) (lf 11409825896)) (node (lf 4094074909) (lf 909383) (lf 7379454317788934766616) (lf 90169483837476)))) (node (node (node (node (lf 11074117765) (lf 13557153896) (lf 11074117765) (lf 11074117765)) (lf 8523341871) (lf 1941613) (lf 7822131141761518780444)) (node (node (lf 972878685320454294) (lf 1107993271882137668) (lf 972878685320454294) (lf 972878685320454294)) (lf 120410416455883) (lf 1117028513516011702) (lf 8043699237328807100446)) (node (lf 129205167038635) (lf 9003002018649834406084) (lf 3178761) (lf 13557309580)) (node (lf 7852171301) (lf 8523603999) (lf 3416479) (lf 137449758998632))) (node (node (node (lf 900812294652559497) (lf 135249460641902) (lf 900812294652559497) (lf 900812294652559497)) (lf 1564861) (lf 9298240007367613317292) (lf 7379517370382741323804)) (node (node (lf 855771900802154638) (lf 134151828045928) (lf 855771900802154638) (lf 855771900802154638)) (lf 130305886822541) (lf 140204713140467) (lf 9298140892434703007788)) (node (lf 97318390243469) (lf 9076798002144061571222) (lf 3162407) (lf 10805690478)) (node (lf 135802505322663) (lf 1827037) (lf 5829873768000938803216) (lf 111059802062856))) (node (node (node (lf 10035389090458612408328) (lf 891802893152731172) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 178125984563269) (lf 2023667) (lf 9298140883638609985564)) (node (node (lf 99517145063557) (lf 1062958370959196230) (lf 99517145063557) (lf 99517145063557)) (lf 5436448785) (lf 114852675792889672658288700) (lf 9371909859828724056118)) (node (lf 96218744414351) (lf 8255135827) (lf 3293509) (lf 891803996489564198)) (node (lf 1414197357364871227) (lf 16443613413) (lf 7379400274593406222360) (lf 13557383308))) (node (node (node (lf 151738242007064) (lf 945866983562952742) (lf 151738242007064) (lf 151738242007064)) (lf 113263121064130) (lf 9298276040563618513108) (lf 6863008537417445982238)) (node (node (lf 57727112241189) (lf 134153975529582) (lf 57727112241189) (lf 57727112241189)) (lf 120410953392339) (lf 1153061709118423230) (lf 747686057956655112)) (node (lf 11879653521) (lf 8389369933) (lf 3285391) (lf 107762944901188)) (node (lf 8389107741) (lf 581671) (lf 7896026202248525037592) (lf 91268995416102)))) (node (node (node (node (lf 1122313) (lf 115458251227218) (lf 1122313) (lf 1122313)) (lf 12819325087) (lf 132507057873101) (lf 9150296715071022415900)) (node (node (lf 745501) (lf 108863060557894) (lf 745501) (lf 745501)) (lf 1053955576194228418) (lf 113643749955258445145505848) (lf 8855401012569777553438)) (node (lf 128655344107691) (lf 1098999269653364932) (lf 3457297) (lf 135250735890550)) (node (lf 16443154597) (lf 14967070879) (lf 3359103) (lf 137449758998638))) (node (node (node (lf 918820095555379332) (lf 7305658333195195957270) (lf 918820095555379332) (lf 918820095555379332)) (lf 1548473) (lf 62129856946281) (lf 7822257242551085383708)) (node (node (lf 270361) (lf 1108019660161204340) (lf 270361) (lf 270361)) (lf 8707854109071898083468) (lf 140204578660539) (lf 8043618184630142189620)) (node (lf 130304812884133) (lf 5973401625) (lf 3506477) (lf 882794047717539862)) (node (lf 8120639541) (lf 1810649) (lf 6862900443329807499280) (lf 91268995711014))) (node (node (node (lf 114908697059465) (lf 945846088681275428) (lf 114908697059465) (lf 114908697059465)) (lf 125907840344261) (lf 2007157) (lf 7379454321087469649950)) (node (node (lf 1026919682631073957) (lf 1062958371093446726) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 14027448521) (lf 139105067049149) (lf 8043735281518988918842)) (node (lf 855780697969082510) (lf 138003407855819) (lf 3195219) (lf 141298385092646)) (node (lf 12819325099) (lf 16443547813) (lf 6862900447727854010392) (lf 13557137518))) (node (node (node (lf 30238650343447) (lf 1107996570148585510) (lf 30238650343447) (lf 30238650343447)) (lf 57729259987013) (lf 9298276040562678857908) (lf 9150404802561591132190)) (node (node (lf 97318121824421) (lf 115456103743570) (lf 97318121824421) (lf 97318121824421)) (lf 8929188018558074372242) (lf 1056889) (lf 111061480046600)) (node (lf 12282405011) (lf 16980353243) (lf 3539313) (lf 108862456578118)) (node (lf 16980091067) (lf 8121032745) (lf 8043618169236979400728) (lf 11409670248)))) (node (node (node (node (lf 1188989886728962057) (lf 1108000966584483922) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 17114325175) (lf 132507057823917) (lf 7379454319987958022172)) (node (node (lf 6107389983) (lf 13557383272) (lf 6107389983) (lf 6107389983)) (lf 12249124504285802504260) (lf 9445854497302812229816) (lf 9298140884738121613342)) (node (lf 11068532865974057410596) (lf 47834326425623) (lf 3293461) (lf 91270270795814)) (node (lf 65424633159703) (lf 17114587343) (lf 3539327) (lf 78074453278728))) (node (node (node (lf 113811198713999) (lf 891795196973989910) (lf 113811198713999) (lf 113811198713999)) (lf 1515681) (lf 140753663295664) (lf 9297996768450533867548)) (node (node (lf 1319065) (lf 1107993268392362052) (lf 1319065) (lf 1319065)) (lf 122609439695047) (lf 9372081034554964132026) (lf 9371900851529957670964)) (node (lf 8707709976289488486564) (lf 14564384981) (lf 3375425) (lf 1062938032812687382)) (node (lf 12416639157) (lf 1777825) (lf 7822230214356251344912) (lf 134149949194356))) (node (node (node (lf 7674638256168252833928) (lf 93469629284390) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8412670172896167502018) (lf 1675407238955171892) (lf 8043555122140730982430)) (node (node (lf 1368103) (lf 1062964974337228882) (lf 1368103) (lf 1368103)) (lf 14027432081) (lf 9445872513899808129212) (lf 9298140900131284402234)) (node (lf 7583703057) (lf 1126020867820241098) (lf 3318163) (lf 107763549347908)) (node (lf 4094124085) (lf 974953) (lf 8855148807692109463576) (lf 93469495377956))) (node (node (node (lf 1252047979033067543) (lf 1107976775717945382) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 114912455614661) (lf 8523800631) (lf 7600896314765679738910)) (node (node (lf 101716168335497) (lf 1126015363751723090) (lf 101716168335497) (lf 101716168335497)) (lf 64327135158341) (lf 2105593) (lf 10805690508)) (node (lf 16308986039) (lf 14832803997) (lf 3424633) (lf 13557309550)) (node (lf 12684992669) (lf 66527500509225) (lf 6198817663272125448220) (lf 107761669832772))))))
set_option maxRecDepth 524288 in
private def p15585 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x26860238081873a020410e80b0933f087c24484ec933b11240ca818492cf0dd41bd82f882d700f401b816b00b914e629c8966833314e40cc493b8a7224ea164c53905910f0e29c83c2848714e41214123887e10f40b381230229266e4c8869e93331afc21886ba932f025431f45718ae20942347c2c10535197e22889128cbb112c48946458c8a1a3c04986d28c03180432f80990cb9265600980d88ca7194c35280790bc9264e2a7825093231b7c049864e931f0cac17d498d8352020a4a3c009128d262e28385628d1b129c34649898062017a4c3c2a9052d260e0058982930b032c09f498381f603624c0c18f018d259609682b48eaf0f3c1e6467581d6259229cc6750a721d5a4bfc0eb12fb046c0624795880a04b408a478d80ca0bea3c4c3d30799034e00080d303111d6e2c685608ad7154c2b585808eaf1d6c3ab87888eb70f741f1875a8ceb1e541f283dd0f1917c62f880790ce91d5e1f4875692f7042c072497981f603924bbc403055a0a5a4bac1c3094125ce1b9835c8e4b1c8c39283c292e30124021873d82ca017a06ac17701a91cee39e873b048525be267896d8b1a15024b5c0f90346039a4b4c0b10091259e0fc8161048524c62298193126105b60b6844092cb063406d496385b209ba29ac535099925860cb818692bf0d041ce832e92bb003c003495b85d209d418d827092b30f7c46844bb898212ec10f84fa92af01940c4495587be23da4a9c28304e124fe1f6893e92a3099c17c494f85ee099e0008266929b114417d494b86060ba24a4c00d0506099225fc27f04dd12f625f83cb097924fe1f583e510d5151e1f28546927b063406e4937833a24d607580e68a03124c22e41998a0203ec0cc80e501ce086c121493183a60622497c4af0799194607b80e48b1324142954587840213822adc3010ab515ee0d480e88af3091422286408adf0dbc2ce455f802603722adc2e9120e094a29ec4450ab510be217856489cf003432844e5801a24c21a2c4f50689126627b8498892f13dc24b44e389e61392266c4f309cd02e627984e2809702e4025449589ee125221dc4f50999013605c804c816f13e421d408d816e0232267c4f5099d134e27a84d2899713d426544d189ea1342290c53d0a41144e29e85128a3f157c28f456d8ade15ea288c5890a21159e2c38578875b15b41d645658ace0eb22b1c565075915862b183ac8a8b15841d6422d8a8a08b22a1c5430459013e05c804e89f713ec49e492d818224fa485c0111269163e1258936811f02fc047456983e615a22c0c0b9125d154e27c858e8a03002c49644ff848a154a27ec00f1215017e060805e80bb030402e4263848a098a02dc0c100b5029e05e80a6852f092414b40b3817602ca058c0bb016110fe280843e887b140421e4261848a0982133c24504cd0bde12582f685eb092c17a42f384960bca12fc24504bd09c6123827084df091c13742f984960be217dc24b05f50a4e12482928537092414d429584920a5214cc2490531138627e84e0894713fc25144f189f613c2250c4ff0941127e27f849e893b13fc24e44ef89f613ba276c4fb09d913ae27d84ea89bf13f426f44dd89fa137226dc4fd09b514ce2c085328a8f0f7c43e450b845a0eb428585468a7f14fc1164549845a15242a3494780a200e24a2c405025a045a4a1c14f01d11e563c483df0f2925060a783cd02fe03a2357c6ad09521aba230c46108d60f3249fc16b00b524f61ca84f092770b741ba83c2887313e421c493989fa071c233849e8ad304342b44937889e019417d434583de1342047c345011d06ee0a7811881eb06ec07a4935855200da2b5c5750a3315ac28c492f82be0b4c02646e1848e003414182628ca30a0c016464187aa0f3230dc6e10ca2190404f861a8dc324bc34680950dc124ce12383cc8ae715cc21d4931850600aa497c09901261a82494c2830051166617783108a7313fc27d81ab1251149629285810a29145e2cc85388a13142428b492d81f624ae1eb80da8c47094c2b8c623018d146e0a780e48a1b143428d447780ca001a127c24f0c460312217c5090ae110b621783c5085911ce23b83c708e524a6227848c924f002400349258016001a491c0c30335248601980068b1f057c169843a8b1b163c2c646238a56153e2af854e8c43111c1e6450f8a5e161c287457f831e03220f6c1ed03ca078431141ed8c4207b431f40a9817a02a22b4c16102810b2612282d70726154c16483c3051e0d1c13344418a0211022a9c37306ea099a2a0c54104590b2616b82c90785099612282648a6b248411642c985020b22285c50d0ad9141e283857e882b163c29a436f8a1615a41d6429f83da0dbc20a811f053e14dc2b58552924314fc2cbc5990b2d148e2c48522923f07640d3845303151c1638287030485247622583cc815f02ec057491b84aa0a322e9c0bb017e174a48cc2570799245e22983cc922b02ec10b80ae922710241e6491188160f32487c24908160a6a486c409121914ee2cc853a921b076c08c426d848e09b2274c4f309d115ce11685710ae6150a485c1270069156e1eb83cc8a5b113c1e64273848e09ca281c2eb0ab6117c281857c8a0b14142964909849200441548266920f152c2aa451d8b0e1472482c55f0ab515662b785588a4f161c293454b8b0e152a481c0650315) (q (ReplayFast.packedGroup 6 0x1cba0a2c0bb017e1b2c34b80770bf5033e05d80bf0d9e1a6403b85fc810b0c4406785710109033e0a286fe810b051404280c101761bfc4de80ce805f0efc06083c1017e009c017800d051115c606080bb09670b04021414586220924259800908ee0512298c3ef0e3d12ce2598145828a1caa22fc4c7060a063c22f44b38a6212cc0a28311018202f448583bf07821cbc1f28731065227da298c1450622030405e890b077e0ed41e083bb0e4912ce0a28727077e0c4406080bd12160f04145808509fa1c74374827900da00dc01a829d0236093c079872c828b0c4404280c1081602ec4dc814f0966030405e890b077e0f0401b896300120a2c03681450a5f1db4292c3e70ee105160a282790a1f1ddc1f4874e828b051437740858e420c441df80c1017a08ec1e082410e12242c3af850f0a4a04fc1568403006e258c004828b010a01b2292c0c1017602f4259803a8a1f1c2406080bd0176003c01b84b3851e010a188c729033b1d8c4df875107d21dfa067c9930e0d02163b082790de101b606080bb017a02fc00085d900da003c00480cf0b6616b42dc80690b86021428780950b8d021606080bb0b7202fc2d680bd0b6608fc11d8241046a02142e280790e661bac39b853101e61cea0bac1ef099d033e05d80bd017e033c29285ce81c303c43a440cf80da002400785d9000202ec05f80cf0de6022c00c8737010a2634379808b0e6e0efc11f80bd077609043a6810107de187c3b6806906560c4435540cf80da00040078009019e00640ba80e10ddd05d6000806d001e00240678019028b0fa437e40e18176030437489bd0de1033e067823f017602f412080bf0a62182430f810101c2038c041862f00ee1c6c4a1873481c302ec06080410dd2022c4c6871a819f08fc06080bb017a090405f86ed011600643998083019e038430f40cf817e02ec376808b0e66020c00c823f0182090403380cf0d46038608080e300821c72067c0bf0176020c11f8241131a05d408086a70126195a036c0c1017a01b40a285b280db15c42ec870b047e08ec1208235019e1664259870700da280c314819d0dce0384005852f0b7a1c12259c5710b321764385823f018208ec1208235017e12cc37389c1005e1c1429889c301c6280a259c0df0ae2000425945bd8a96149c128806b018d166606080bf01d6006401786e68ae302f405f85cf028b01b40a286fe8a6301a40338570828b030405d89bd0e11033e06080bb028901b606080bf00da00bc3738707019e179c07887108a1f0efc1dd8598819f01b406080bf005e1b9c38385d9002a00041df80bb077601a4033808b0e02021406780190d560fbc188832b0e19033e1df80c10776170c2de8197063101b63838001047e02ec12080bf00da06740418701033e1c5c2278187019e040a036c0eb018202ec502806d028b051437a406d8bb21c2c11f823b048208d428786e700161c1407085310a5e153c293825100da031a287c01f0a1e0382502c0eb0bb21c2c00083bf047e02ec11d83bb048208d405f806900ce15c4382800b019e1b9c35c808b06221c04042832b13270fbc3864629802e1764385823f018202f412080bf0b66173c00c861f13860514501819d01c6040438380cf01c218a4298806b1325280e05f80bd0b9e02ec3048001010618bc03b8700938702ec06086f48bb3000411f80c1017602f412080bf0026003400886e70bb216cc2e7808b00321c0430f80830202038c37ac0410dfd176600680110dce17640458001017e02ec00887010106270c0d683ed0e2d176605d80bf0a4b02442ec44b38116270a13bc27d04ee1bd221cc2ad085a12cc14c41c5838a06fc07342ed869e0bb2016c02d004e0d0417183c28667057c1698438811b06f419e808d0a4a013a198c33307620cc2500c1c102c6038c08443a3837a1252059c3a3016527fe1a782ea93fb0d1c19f827082f70c9c1394137878e05ec06e4135875e0ee41654131826e04c4121412f825e04d4121490785d2241c128496385820a5a170c2e112c610fa172c26f04e60d04146416782ce26d4170826e80570b8421f82e5005510f616c843c93f7049c08b49f989b613841d7837709e2130a4fbc28d04e127d61bb84de93e7053412149f1824e04a415b49ef8816088c10c811893db102c10d82130231275e11189d693d712f4261844509c127a60fb811693cf102c14b890f13cb09bc139893b872224ea3adc75b099d278e20589c5022a08540b1824285c30b8421f49e1801603ec4ee49df86f60f0a4eec0d903f2036a4edc48d09220d0c251439f873e13ba4ecc5130aa1275e1cf84f093ab022c00f49cb939606ea4e9c3571299267e25b899e92770d0449d49d1880a0f320eac1d5022d273e15382810785273608c89cb81ca045410989c9838205a24e3c11902d204524e2c40b022d05a60b481f30485270606080bf1381270e383898d0e01270600589c0931b02ec05f898c938303ec01349bf818202ec4de49bb9376094a4dec14f008126ee48382ea9373030405d8040936f115417b49b585b2059c21f49b385c210f24d8c33f07320f0a4d7c357053126b622981889357114c0c349a9880e0a624d3c1c3094526961a184a092df07e40f98957065d0eae1d383a9075612a4104896e9347072c2514415882a04720dbc1b708b612524cfc39b133d) (ReplayFast.packedGroup 6 0xcec3ad422781720f0412084f90d9503d605c83a903ce03d405f85f7017a18e405d868502da0efc11f80b50a82163403486d7044e128a1d4c0bb0d0a02f4108820b0c36120c36341e7817a02e431c80bb0d0a08ec1dd81e703de1adc2648990874b01a436b43398a321222113c45708ca26441b884ce81eb03042e0815f0d561b6a05cc16d018202ec05a80bd09d202e404981e30b7603d41d283a9074e0cec19b833d0d261a5434e81cf040e186c11384110a92057c19c4411877e02ec0dc81b50cb619b423489a2844f0efc11f80bb0b3e16542718479093e115c2328496840f0ed411a848109e1073e05d80bd0406082433984830c3503d605d80b9012603042dd81e309d208fc05a80bd0476073c32d801902ba06e4103861b0d561a6c27c82d3044e080c33984830d3a0ff402780670a2a19b42838533093203d422b8922844f06e40ae8019045a1464027420789d206e406080bb012616ec0ae801903c602d41e0824109e608241168519009e0b4c10341cf817602e404980c10b7613a40b680b5017a08ec1dd8411039e089c0d981bd036a19cc34e866d0d561a6c16984830c36131423c84850d2a0e34271859d06de15bc264c46709c113161df823f0941120e1da8235090613c20e7c0b9012602ec2d480bd039e081410182090cce19cc30d836b81c60dac1da8241046a13121b5c0e3047e08ec1dd824109be1384258836a898b13c427781550896102426041cf8172024c06080bb0b760f0412081cf02be081a24bc4cf0d3d073e05c8093016a10440f1853f0a7602e40f1816d039d122600d82d1009d104605d84f906731aac34d420788821a6a05cc4e9017a08ec1dd80b90c9e1384103846708ca18ac0358648840f0eec11d80bd0172193c26f84e1088a02ec30982070b4a13a41e082410c9a11043258339096210440ef862b08da0f32208c0bd018216d40af833d037a13dc22b80b50a9216141f8849886d714f40814339817a09041e080b90c9e110432583bb0476137c2708445098610240d0430f88f6138a0d0c76b0ece10dc3b440b9817602f4309820709d207940d0864d098a06f419e80b9097a13d405e80c10b6a0ed405a83c1048208d4220864b02be15242c2830f092e11e4278430f817a09041e0844107e2192a05cc4f5017a03042da80bb0c2605b41da80b50782090411a8791017213b430d838f061e1104325815f086e14d2187c0bb017a184c1c784f5018216d405a86ab0c96057c16985490a1616142648498817311e40b6879109ea02f406085b5077e02ec05a83c107760904220878f0c9610dc0af83fb0822152432186450b3e161405c84950672186c22b864904aa0c3c2278065031612242c741a183ca13d426280bb017a184c10380c10b6a13a40b683bf047e02d41e08241034212f430d879108821284251878f0c9611e422b843702be02e42cd859f0b1a152426781b506d618ac234864883430ed411a84f103ca13d405d80bd0c26081c06085b509d202d41e0824108f2120c318807703661104325815f0a7e145c0d0416d876a08d425284ef02d91a6606080bb0b6e057c343463d817602f434480950c79177605d80bd0d31173605d80bd017e173404a85d68ba31934049869c8adf024c1b8869e89d302ec05e80bf0bba024c2e8433589ee06f419e898b092d05b61dd823b094a137c06080bb017a0f0430d86a3094e1704353833502b6057c357816d0db50cd605e8639077608ec25284df0dbe0dc40f780bb0d0a0e3c10884f3016a0f0412083350a92167c27484790ade1b2e22086da8adf02d405f85f7018217041df823f05a6142c19e84a10db90cd605d8685071e084405f85f70182170427983bf047e02d40d981bd036a1b1c36e86b70d561b6c16984a10b8e11e424286d709d21b6419a856e8d570f0412084408d4f02ec05e861b077608ec25284df0d46129c1e08241088210c436d46a3817602f425684a91335129e05d80bd094e1a664cb868a8d2f0aa400889870532258c16482628caf06fc0d8462f93fa0f0a314c3e107ce216a30fc26f04e609d418d8906843b01841d080b1045e08c410e82170bfb066c0c245fb83a2045a2f3c3e907de0f8c46845d98b8a27da19cc33908b212522e7c40b052d171e0e384690945171613882d704e5110e22187568b87112c20084c289ab100422284d50981140617f85008b7b0aa414a45b9842603744e4892a8b670b54228896708a225344d882f8851f0c04175408587760ed404282e7051e0d62292c75d07c61e2a287c0c1017a08ec1e083bb04820acc01d85b9027d0a3e06080bd051e242c2e1850e851f16cc147850f0b8a149413483bf0782170c004828b0b7a01b22e2c0c1017a00dc2e1c3e70e2516f613c83e70df916e606080bd001e00da287c50f0b721bfc06080bb0ae226f43b045b98b660a3c2de85710b721dd22dec50f0b660a3c05e80c1006e0024007823f048225ec1da85b3051e02f40608037001e000401d829104920214173823f04760eec120823502ae04341ad8453135a062c1e6819b08da06ac25d450f8b660a3c148850f12c61c7c2d9828f0522258c1f4872e8b730efc06080bd07821c34485803705121db4004827700d916ce06080bb00860c422d6c3bb07820ed41df872500120a34374827d00d9166606080bf001200a2188c72d07ba))) (q (q (ReplayFast.packedGroup 6 0x6e408f80a30182170405f85f701761a14035840f016a02f426a80b90c3613cc14586db02be02942a483a70676165436b84d308ca1b7a0dcc0bf0bee06f40da82070d6e06e423483a4837302fc2fb81bd040e06cc0f783bf134d047e035823b0776115c08f86df09ba100405f85f70b560efc03486d706320c4c1e881a188a20f3208fc335040e116436b845b0d6e02fc2fb81b9018217040d086ad02b6115c051806b081e0efc11f823b0776066c18c80c304aa047c36883390a6d0cd622b829f877e08fc25141b988ae0efc11f86d3066e03042e082cf03421ab40ad8457077e08fc11d83bb08b6116435b86d703360c64061824d053d068622b806b066a089c0dc86db0832107c05f85f7077e0eec03486d7062611540d041b989ea03042e080bf0bee02ec34283bf047e02d40dc83378946081a19ac06b04760eec20d84dd085216ac48b421182be0b4c2b941ed85a610bc2a9417582ea173403584d508ae103c05d80bd0172186c0f680bb017a181c108838b077e08fc2ee84a706ce0cd4265417580d6135422b840f077e08fc05d80bd0132027c05c861b095a0e2410481750c32079421d83358b16165c2718479094105d605d80bf017a1724232846702e90cce05d80bd0c96024c34d428b8782090421f4207840e1b72113c0bb017a266a103c0bb017a17420f7c0bb017a1b1c33780950c59079e2008427125d077e226832905f506de11f823b089e06ac0c2818b000a110c3c4819a8343092c1e6416d88060ab414c40f5851601b205cc3b5046a13ba043c087095612a435040878d1a1a12035c0bd0172021c04f80bb01321aac30a816d04760eec03584e101ea02f405c8087013e02ec04c81a10c060eec11d84e10c3207941b381ef018216bc355861505a6057c27c80bf0b9205b41da80b5048208d427884ef03be112c26085610aca10242c6850909a2104c300813f0196013c00c85fe8343021c05d80b9013e026405e83bb0476138430c81e506ce07bc06085af0d561854169815f09f202fc2e483b5016a08d40da81a109e211e40ef85630a16141c10181b70c0a120c30b41df817a02ec05f85c9066e0cf430882070c2d068605c8087013e02ec05e8099077608ec27086ab0c2a05b430d84bd08621e5a035c1ef017a02e4043809f018202ec04c85af0d561854169815f09f202fc2e4816d016a115c035861906ce0794267859306de0cec19b833d0c1e184430b8469040e180c30d81b5075501ae05e80b9010e027c05d80990d5618542d0823b0776137c222806b08da244c0d0406b817a02e4043809f018202ec04c85af0d5618540af84f9017e172405a860303be06d4035861b0412079a035c0bd0176180c1dd823b09be168405f85c909621184035860e83df02e4043809f017a02ec04c85a1017e17241da823b077608d41c28389069a0e1c308861b0c1a13c427784870452101c1e684c109c211ac23681758c1e01ac3014087818202ec1e08241010e16dc11383c10482110405c85cd02ea18f419e80b5017602f4043860706d207bc19a861b07120dbc2ba80c10b6e1a1c1b5843106650dae05d8087017205d431e83f10d0d0cd605c85cd02ea18f405d80bd010e181c1b483b5016a0f04120823506d61104278868708f20fc419a436d8a1a013a1b5c0b90176021c2e68385069a0e1c341867f017602f430385a7076a08ec1dd823509e213bc2438229080e13041e684e108da08b2114c3b507820b1c194877a82eb07bc05d8087017202f4114836b02ea0e141c48683040e186a0f7c0bb010e0f0412084f903dd0dae05d8087017a181c05c85cd077e0cec34085c7045b019c3344229817603042db83c10482089e16981ee82eb02e405d80bd010e181c1b480b506de164c0ba41ef88821a1a0bac0b9017602f4043860706d217340b683bf047e05d422b84a282eb02ec05e860704760eec0ba868b09c211940f4c0690d01021e05c85cd017a08ec1dd809503d21384043863d03db1194233863700d6189a043c0bd01720254355863b010e0eec11d81e909be27ac20383f10ef907a605e80b9012a1aac31d808702da03d625e87910f2e10dc3c74087817a02e404a83c10482021c220863a810f02e404a83b5017a08d427884ef08f2112c043863d01ea0d9c31f84b103dd03d605c85cd067a06f406080bd012a16c4169815f09f203d41c580b504760eec12083350a160dbc1fe85830c3a125422b84e10bba13040f681e9081226143134087846a02f404a85cd047e02ec11d8241017e120c103862d010e01dc39f8741086e1cea0f7c0bd0b4608ec1dd836706c618fc31b846109c103d606080bd017202542d885a30b9a02ec114821101560834105861b0c4a18b435584830c7618f4169808d00320dac30e40b981720f0412086cb017e02e42fb80f50dba0cf40de8227017a18e406085c101761a1405a815f05a607bc05180a483df02fc2fb80c10b8202ec34280ab041a082c04686b30d8e02b600b801914021aa2052c0ad05a6057c052850a815b057c05641b982be06f40f781b9015b02b40f3c22d0a3216020dcc37105a60cf41d6850d0b0103d611380b9017e17dc05e80c10b8202ec342816d077e079c07a81b9036606d435486c70d6e1aac24186db0c360b4c1c789a3017e17dc05e863901761a1405a845708d2119c36b899106da) (ReplayFast.packedGroup 6 0xc1440e401b847207cc0fa83c9078a0a5c00d803a82b70d2c0ad415f852e05764f2829a82b70a7414c408787a6021a09bc0110b59047e2008438823b0f5c2dc410784fe273a082c9cd01d1013e16a804e81f3053407240b9828e194205bc4550f1902d6083823d020902ce000813680c7018c4c740ad880e26ba055c0611319029620582988033086400c40a3844a02ca04fc065136d026e205811881331154481409588aa255a046c2491221021e202812901ae0374000800b022a28040c3406b84fa0942034c0e701d203e407b89f280cf07440c9818480bb10240ea404d835201740e2804c80bb06a4030804d031607c40cd404f87720ef416b826304c20f54189404d80c2061a025c361075e0d7a00dc2db00ba249c02d4019896e0e542774017876a02ec05e823500d6006430d801709de13c420080a4802f02ec05e80190c36012c00b809f013201ac06085a10172100425781e7079a10a401d870f138a1c2200cc09b0096005c04c80bb017e02f404f85c9037a0cf406085af09ee01ac20780b5095a0e2410480190c320d9c0f284d10b2616541b78549059e0b4c0ad860b0c2a10943004019802e08240258389095a026c04c80bb017e02f404f85c9037a03042d784f700d6103c1df80b5078200641b283630c16183c210842b0c2a18040af81e1042215241fd859f0c1213342718255086611f4144860d04d6184200cc06b0096005c04c809f003208241c484ad013602ec05f80bd0b920cf427b80b50a8a165c1874019817a030405d85af059e0b4c30584210c29005e04d84f7009601ac20780c1017602d405e85cd067a006422b84d5009e02541b485b70172186c1c4801700360b44055808706de08ac0ad859309a6180421185dc802f012c05d80bd00d6006426a804f012a02e430d8389018216dc1b484570136173419e84f7016a005c167836f0b06013200bc04b009e025405d80bd00d600641e784d50b4e02e430d838906d2026c2e6833d09ee19f400b8087082e019c3348069079a118c3404087817603042db80b50d0e1a64169808c802f02ec33e867b077e0f0400b828d04aa07a2027c04b017602f404e8606809b11ec1d14019817a012c00c80950b9a01341b283630c6e021c035804b009a006404a80bd06ca18d41b18637051618ec04d840f009d021e05e80870c69013e06080bd0b620b4c0af83bf0776013c28c85750aa60fec18c82550c65021e06080bd0b620efc1e080170036246c319404d818202f40258019012a16c4145863b0716026c2e6833d09ee01ac20780b507e207b200cc04b0b9a01ac1df80c1017602f41dd85b70c0e006430d804d015a0b3c169867d0d0e108425e871900d20abc18c8680803302ec0438655018216dc04d804b00d60ed411a8019059e0b4c33e868709e213bc20b8421014900662e680bb018216dc00c815d081e0db42bb80a305161a1a051c3fd0aa5021e1e082410146012c05d80bd0c0e0da406085b7013617340de84f700d6103c05a80870c3602b402682cf05a60b3433e86870cfe109421089b50c02177433181eb09a2083c4b6404d809602ec05e861b015a0e2430383690136173419e84f700d6103c05a823b07760dbc2c983450bba013426e40ad84760eec25284dd094d02ae00d82d1011b0db41d64087809602ec05e860706d2026c2e6833d09ee01ac04680bb0b4e03042db83c10482021c21f8686810f0ed411f80b5048208d416983ad06da13c427780170802112c043408d8176169c025806b076a08d41a68387070a19fc34184f109de08a42438401011a1302051c43f0d31026e025809b012a02ec04c8689017e175c05180690d0211a411640a38096026c04c80bb012a0a7c344409b80960efc11f809b02ea128a04dc0bb017a18f404f8616811b079c2008298810f1e24085404d8802114c261404b817a012c31c80bb0136184a025c06b081e030405d808d012616ec04380ab0146073402682270ade0d142c885090096023404980bb018216ec27480870156028c10286670406047c339404d811a13a404980870156028c0e78207017602f4104861b040a199c1018673018216ec0f1806b081e02b419982d3023a180421480b70aea146402640b7818202ec2dd82d30b520ed41208235016e0ff432d84ef09e2038c32e8154823b0b4c08e85370a32013c08fc0170032280432d40ad817616a406083b5017a08d4210841d084600ec27784f10cba1c22055c0c101760234049806b017a13e427a83330d3e1084211803b0dc9021e06080bb011a024c2dd806b076a02f411a815b02be180419984190846021c27784f1014b112c2604087818202ec04680930b76057c199806b017a056c3008423044e107c20c85a909d208fc11d84bd010e1c6409c8067079a19b4224819a814702ec046809309d201ac20780bd014606cc0de81b50ce6081c33684830c360294113856f0d460d142c5859701560e3434a8485098902ae27184790989029603583bf04760eec49c84670b861372051c0b5011a078c2a080a5018202ec04980a30b75029606080bb011a024c2dd81e300d6103c05e82cf05a619141998425082a1802051c5430a120132046c0bf0bee047c103833d09ee06e405180c10b8202ec34280b505161b6c0af82d3014a02ac106820b011a1acc05681ee823f0efc11f84a30752)) (q (ReplayFast.packedGroup 6 0xb9c0d983a9007a0f140ad8311079e047c1c287bf0afa14ac1f181e100b90e161d487ba83670bfc1d482e706ca0f3c0d94365807a0cf61d4831190460f744154205919e0f7446b403d807a081444f803d040a0e22147c0c51025081601e8205074508e61f483e311c9081619a8365018b0f74407406790ce0f8c462403d80ce00f41d4838307ba1fda033c03d04d20bf201ec20507520f1c01e80ad03c606ac033831100d1017622b801b051e1f0419e87b6807b103c12683db040a0c041d4826904a2141405681e30356039c075805d07ba1f9401e80c480bb03ac1e2805d0e5e1f9c11c80c50f3e046c07f85fb13c508161348205055609a42f38868840b037c102838487530f141c743a7804a09ba1d2c3e910b50e8e1d183dd07c621d21d1c87107430fa44724387870e23121cfc39507ba0f8c4304395915a0fa442f438f8ae205721c6c2c10ae2279a128c55d0aa209420adc54f120a056a1c5c3dd10a90e261ee88a2870f0f7446343718fce1d2c1b84383878a1dac0ae87fa85570f741f1886a840b09a419a820480bb0e0c468403d878a0cd43968105028e05344f382bf05720f1c08d87bb007a0f0c192849b0556123c1cf81a500b90e161348869066a201a1c1c8250f0e0dc616089e686db0f141b6436f864a09c21b6c1e50c5d05764b182c102b90dae030884306d30f7442242eb86060baa10bc217016109a613481ec86cf23ac1e788ee86cb0cd4409436391c60f4c429436191c60f3c473435f91ba0d361ee88e086970f8444f4345874202c2147c7c50f6a0cd43e1416d8fca0f643ff415b851e056c129412d8356039a08fc3c512ee05b409689450f2a0e4c4da803d023e0d6a155c3c70936122a01ec00105560a641bc803c867b06ac49a8980867703a40e080e4867306940744337811201c219ac9bf06670f1418bc14f1396250a18ac0e501d207040854313898e10dc362420b90fe0f7444140298052009c13a80eb049d07b60f6820a807f076c08b4035800204b44a2879503a200fc01a430f875e0ee416342db87ca23e20f6c1ed05b60bf644a83dd112d0b6e16d83df05b6179c1ee886b05a6236a16dc8d10bce0f9443488d505a706ac4a1425587ba20fa11cc301045b03cc00fc08b04fa01ac4ec801e844306ac24741ef87ba23620f6c3e107d60f9c1f7890110fa06ac4a188ac80bb017412141cf844202c20bac6290277213c1ee885081530a6c14b834b053a26ea01cc9f9097500d601a8039070602a200dc01b03c6071409d806502ea0f14169819a827707b40f781c5027605d60e7819b045e08e4085822c827707cc0f68175000207140c6819b02ee07ec09d825483df07141e483c5044e07bc09b800683df07bc4a2425192b6094216cc3c7078a075c0c5821b02310b4e0e881f9022d0b46277848c859f07a43f642cd838e128a158c0bd018200d2113c3c502f2071408b81f9033507be0eb82268193086c29c401b8036032410541b3904e0f740f740c982ea0bf41e381b305ee0ca41588305019106ce18081b285630c14419417b857e05ea0bac30102e90abe109829e854b0f1c19189fd05ed04de09b872c853f08540744255807a039c14e80eb0c4508a61d783b1063108961dc83bd063104d62f680790cd503261ef8826815b0074015c3e507be209200ec82907ba20ba00dc1ed03c60074112829f04aa093400d802b013e27f4056402b878e01940c381a3093a0254152824d064600ac14e82b10c460c64167402b878e01940c38323064e068c24e82a5081e0934015855104a209d41378135063208a435e83c307ea1cb2015c323078e01940c381a3093a025415285050192031c08d80eb01ca0abc16682cf06320ee41bf837d05ca00ec216800902ca00aa167c6bd05f20fdc4cf882908f61afa166c26b136a1ae4216837d06310abe1fc882907ca2092152c2a507be063c41342a5831e20ca14fc3c703e902b604f80b706e60c6200dc24d078e019404a81870346084c00d82a512ce02b404f89fd063102b6126832706460c641e1808505f1006e03283c5052e02b400d82bf03ba0a7c1df8226853f0a6415c835107861cc41f2872e851320b41f2883284ab1fa41f287e6844b078c00e83c703ea089211ec22309dd08b60ab80e4844f0744113814704850896112880b07be201a115c3e1105108a61de82d705b60b6418c86bb0d7216fc1f9856a826704ec0998242844f074408a8121048508961f383eb105d07d603281f4803b078c105801d0407206c026c3dd102d0076108824d03e604ac1e3804d003a15442a685050ab215b4101818f037a1f6a101c3c705d20c840c7898108ba080c1fb8828803b094c128829d04ea09c418d82e90aaa1474293801c842320b4107c3dd104d0836293854b0ace031c12883ff08b9082e103820987ce0f844124207900e08161ee8808803b063c4c0857f00e601c41fc811b0142007401e80090f39080e0d581850d6a245403e866a83eb06ac0c341f38fce0f743f241b983721fca0f7c82d05fe206a0f6c24d07b507ae032818683c7079c0f141e987d2206a0f3c3e907c620920f2c37306f60a620f1c7f107ba1fba0f0c18f0a0107560ed8094839f0f2449341cd86ae02b42d9829a837b031c1fb845c83730f8c413412b862e0edc18a405d825601720dac3bb06b6005a0d9c06502eb) (ReplayFast.packedGroup 6 0x4ac06d834f07ce23ca033c06f015202cc40182d300cd036e34986d701261922054c1b500df02cc037840b01522324063c3e711e102a6037840b016602a2037c06f0036031c0598005079a06044a1822b101501be059806f01530fac1f288c680df0fac06d80a90602031c17380b300c2006c42089ff0aaa149c2a58253053a02941c981e100de20d206dc0c706420fac18082e70166156c174855501520a7405283930a4e006c00283cd03c201bc0c089430fc1031e063840b0366036a063c0c7025206ce1f680b307de2322094c0c701b721dc059893e818f02cc06380db07de0fa446d40db87da031e05980c710da0f9c44140c780c202a4173801b000a0f340c1811913ae0934224812b03020c040598331018e0fac41b40c786421b2423f86e2816709f400d80c7016604a4205808d0892060c08b811b03d214141c680db0afe0a2206dc38d01b60dc2094c005003609f405980c7036610141e684490306045c08d81e90a0a04a43f1857f102904a613e80c70366101416d40b3803609f40598129081602341c6818313f6007c3de4129803609f405980c7036502ce0028405025202cc1e641b3803e06cc47642db841a0872063c27d018e0014202801b0a59031e00d827d003e113c04688eb018e06ac4a1881084fb09f400f801b000a0b6c17f840305820f343fd844f07ca1ff217fc27d113e0e2416083dd0ff50b6e45082c10ff10b3e171828c81530c040544287850e09b2162c3b5077e0cbc2ec41f3857e09ca0dcc3ed07c60fa448041b387ca23aa0c6c3bb06b5031e1f48872809b13c425c401f80ca007c02680c7031a0e34167418d831a22aa00fc1e90a0a013413e82c1018e007c00d81b3011a11240c189c5023615fc0dc41b3809a09f416080c703660fa43f541b3809a09f416087fa818f001400d804d062e007c06381b303c202341c68529089e11242b681f307ca207a0d9c0c7036622ac063c04d003e09f40f482c10a0a07843fd83e5018e1ff2026c3a300ca01340f4835e84a30e6c277404d809a007c282828f1286146c0a7817d01d625f4089421d843a0fa41f688f0843b087443a420587be22b2101c20312aa23f2101c3dd05b507ce47d845f11fd078600d808d0302060c073897f138906d600d844f0119031e22781ab01ce03a4075816302ae031c15781e0831b0f740afc3e910f10226044887a82b70b0413940fb87d223c2050c0df07c60e5200fc0fb00360284046844f003e056c1ee825082b703ec050801f06e1036e1f287e8814307cc00f80fb04fa0b043ef401f81f607cc00f827d0582078a038c37f02d5007e000801b024e0b9c126806100e2028415c82bf00de07a406d801f0fb5036e15c81e9003e080a037c005062e01ba050c26f05ca0ee41d983c105ba057c14a840706b501c62b8815a80df023410281830369007e00f87a90a42144c180801b0002022c038806f031a028406d80eb13aa09d4138831b0ab60a740b587ba803f148418083dd0f56006c000801e82bb15c40ab415b8582057413782e5080e05061dc83b305ba0d6c14a40fb83e6056c17f80fb06d5049e4e082c481f703ec09388e50602006c000877f058a07a43d88521003f022c00f867500e1049e43a80fb8602103c00d8001049a0e8c093814101d603ec199412787ba0c0400d80010efa07a416285210f5e022c038818d01ba049c3ea4333913e007c3d342ff90aa0f74429427d8602187a0adc1f302b60bfc180801b07d2187c16087fb07da023422780b3024e1f62035c27d01e201ac4ec89d485ff056c0f98333067a0bfc1f4801b1146000447987d7069e131c093893d0a050cf61f4840f0036001400088ef0892065c1e680dd081a049c3eb433387d2006c0028311114507ce03281f311ee07cc032833307d2006c46e878310f20814454433380ca07cc42b4317880e245a188c45312250b164f0897901f6260c07380db02c2086c0e2824284a30f9442e421d87ca21da108c3dd07c621ea0a0c0db01b2277407380e5038a05840a0821b0a1e04ba106c9bf062d071e23a846f038e26920f9c1f300ca006c1ee83e310b21e1443d88ab040b01a404641f380ca0d32034c1810166049403441a1880e06820ccc98312f205840cc401b8036018413481f3107a09a400d806104aa07ce030801b03e6210c1d487da83e7006c0f983a904070f743ee41f380360da20f6c3dd115d07a6180825082b70f8c1d240c390aa0ea43f3404d8712227a00dc1ed0036013403280c307c62372061c065075207a2026c01b00ca07b4026889d00ca056a026c06501860134406877b066621ba026c065075201320f0c18d030906f645581b387ba22a20adc3a9040504d616282bd0785047e19682c504e5030e40d833510f502261f188f680bb21e41ee887a807b0e74021403587ba220200dc01b018600f401a836307a60f744754035806a0f4c1b2403584d20f4c01e8204803707b401e805d00360e2c1b1401b83da017401e82e7049a0f1c00d815b079e04ac180861f04a208742908035023e227c0c7820d00e2155404482e9026a01ec03c81770ce100d6180861f02b60cd401a87d507c61f220adc03d11d60f74471401b90220f3c00d87b8823f0d841ee836680bb0ea40f9805d075200f41e2830102b614ac2be833d079e084408f818f0379047e1d487f680bb)))) (q (q (ReplayFast.packedGroup 6 0x11c0cd83d90a59011e2bc8002806700bc01d809d018202ec120823503ea07540aa80470065027604683b507820b1a046c35706be26a4001825d051100ee00180c1017a00ec48586ff027e1c2201dc02f076a0eec1ac801703b61d8a017c02f047608d4042801703ba005c0018245089e14b4046811113721ca2017c003077e08fc1ea84a3089e0ed411a803b002e00bc0be82d0805f00bc036c003048a00441588921014900be001823f07b2113c1ea823b0336061c0d580c1017e00bc1158003047e0f64120810307aa08ec0cd827b017e01b2017c00307b208ec120823f089e0f540cd81870356040c13d80bf005e01b638887070e061c54373818f01de022c2f1403b80060f641ea83c5076a08fc06080bd04760eec11a835d06b6242c0668065033602540fa81dd03020454006825b00da09dc4c980ec804f093c3bb4003807606b4013809d056204dc0d68003013a03c401d8027056215c407a409d8272000e0a180850dee06b41dd83bf0006115c18c827b017602fc182808b0bf202742ed400387761d8c0ce83c100760ad40d6802700060acc0db8780833b11243c0414387820eec01d82b501e206b2086c66500ee17aa01dc03b0e4600ec146803b033a1c8a052c0c1017a00da01dc0a50076101c0428298814b1d8c09f86ff027e04dc0a140418946122a01dc3b5018202ec05e83bb014a1d8c1ae80170e1e00ec08680410e5104e637f857104f1029609c8085014904e6042813883d30ed411d83bb046a06341ad81e8851b15c4297427d83ba063213bc241046a15c40ac40f584ee03d2126c085002d063600b83b5031907a605281dc836f0f3c4e84143818202f40db40f18012050c078400380060ac20dbc0370287009c15840d18be601e436640cd818202f411d824107a2242c0a1403f921a04fc120823502b2091c188823d03b6114c204823b077600fc06681ab06ce12ea066c18b030a039c0688226807f091c188823d007e10241df823b078209040f483d70af2050c14680f1004e06b201fc247027e102404183bf076a08ec1e08241053a09c413780cd03b608f400b82cb06ae0cbc0db81ab01ce0ab40a189c107b200fa066c083077e0ed432e824c807f08fc120810b081209f4066803e84fb091c041865d04fa0b12156c23f018202f412084fd0b32042a14ec13f048208d40ac890c84f7020c11f823b048208d43a083dd0e75093613e832e827f030405d89bd027e1d641ee8754827f0f8c1f487868157114c0ed818a8107018405d80bf010609ec0558061027e09343ae40f5877e0f0400880f4849b0f943ac40f1818202f4004803681c30384078875481db1d3c12686ee81c303b4070427b87da02ac292424d84f61d520d6c76f07ba1dc209fc0bb017e020a08dc5f30bde11f42fa4083835a020a048c07b00fa1752019c5310e4d00a61da83bb06ba04e2013c29d07820eec126803313e204fc030811b004e00a4120823f0202019c05e80bf00ca1be43a387530e72022c07685d30122172a014c067018202ec4de80650e55009e00080c1017602fc0138029055a26f438e42ad847e0904081413f80660ab4124813f010a005c08680c10176001c00486f4827f04fc156c033049a0f041dd8965056504fe1248921006609341e083bb13e204fa078c0f301e21d0a13cc71107c21c3209fc24d002a0602019c0330e1104e600b823b046a0772019c24d027e04e428780330302019c032876484ef09dc37d82790ee9093e1ee8774827f00cc14e823b048204fc156811b0e8a00a43a2824f048e001c03380650ef5093e37b877304f2093c079877c8053030405f8028872b113c0c3438b843207720e4c44912c1023e0e4808e871306ac1c2437d89b613841a9837d06bd0e1e25089a506920bda1c2c0e702c603a21bfc0fd029603921b8c4db13ea0c5c26f434d89e213ec1cd80b6859b113c246834d06860b321b5c16f00bd0cfe19f837d07850da60e989ac86cf10a4270436581ca06c20b2c16502290476224819702390c5e185831686c7052c32840c9837e08f4064890c80d70c1403540b1834e06a405841bb881609240dd83351281046620581d7029a04621b0c00101b90d7e22a806505f1035e0cb83d701ad0d3622781ab09210d1604c865701290cf603080b0824b04940c98117078a0f2c06e800103110ce60208345008907ae22a81ea8667113c22984ea823b04740c44317888e0be217fc447061a0bda17ec373067e0e441e142e9837e070c23842db84ca098c19f89de85570aa4131414185ae05020ccc3d70331068612481a08513092418b41cd880e073213ec24b0cbd094e1f082aa83eb11340fa423d881200fa115c00d125107ee1ee83df11690086010831483d3111420083cf126507861ee88f0836b0f741ef88828367053c4df83390a36053c09489c68303092400340938daa191c049869082a70fac095c3e1116102ce4ac88da81530f940544067816604ac033840708120d2a059c0670256101c05983868257019c00d8005122d04a60d7815301d1036e074848d091e0e6c11e40a987ba2352033c0a900ce02be1f383e1115902a603380b305f901be44d83e5112d019e0338301000a006c037844f015201841e680af07de0f9c43a40af85ce012c227824d03560b4c0748111028e053400b8185015e0714121819503f6) (q (ReplayFast.packedGroup 6 0x22c20a1c9b3087a09ba04bc143012d05161ef888e8287051400d833502ae050a0aac8c107ca230a0a2c143028a006c0aa415787ba222a0aac3dd10c9025e0a1801b07ba2002039c18f130214ac28f890506060bac04b8072828b0f8c0a1c01b1112006c45e814300361ffa0a1c01b066a0fa4431413f87d222f209bc137109904e64f784ee826f0f74425407984de0f14139829b00f20a5a01ec273007a011209ac351006504ce2388475069225d2053c0a7031504560a5811500f9030600689530506013c060826e809f013c25f4039838200e2093c1ab05990066118801880470b74011410788a2041a092c0110555046e0e88124820b002c09340a3891e0e6c246408b82ce0392026c453020a0132021c0010092010c045811b0e79022e051897080ff022c288852313aa24dc03f413187c60f7c3d083250f4504be1a082e3006504761f0890082370b7c131409983ea06ac04c4115835e069401741098322065401740f7880e0d5c14940458086073c022402380462622078c2a10065038e0f58099814e026206cc2b9097d029e0f882af070a029a06ac327061200ca069c303031e140a053c1c5005d028e16b82e30085024e15d829680fb04a41c2802e800701940014039836203dc01740198466069c084400f80fa088c199896b001e13bc12884eb076206ac11084a307ae065c1b081c8801f003c00c8223022a12d401c838913ae0a6a01cc039001e076c1118115071213c44eb839b04e6224201cc00f044604540a583e71025005e40083dd0ffd003e111896b066601f40698193032e00bc0b180b90296005c06a818b035606a427884eb13ae0d3401c80a3073608a41448273001e222c1ee8888801f00e406c800f1122029c04987f481ab05dc1c240d3830a062407180d481270c04049831d01e101f6111896b02c200bc100807b00fa15a4020833301a606140d580e309f613ac4ee83c5098104560e981db005e25ac0aa4039878a0f4c01c40d58002035205dc273097e02ea087c2fb021b0bdc13985c507260dcc4fe803280db085403640c18732030204dc189031606fc04d89c513da0102083c35705f104160ec84c3043e062a081c4db040227a201bc309020200dc135810512a20f2c0814105861200dc080826b078a040e14c830e8203098412f8001078e0be201bc2f305ea0f1c133400380060722004c009128e07fc01b40ff83e2085401740fd853e01b205dc909017616f207ac32d04e503c618f883a81db0e5c1ce80b681c3102427740d181fa03fc01740cf8732098c16a80c0805b027401683a700850336203838e8193062c0c382af03e200ba001c0030239030600182da817f000c19f40bd8006032205dc00305f901a60018068814b000c0cc409d800604d2048c00306d9023600181cc810b000c099408380061a5a03ec003025d01ee0018130805b000c0164079800624ea03bc003138d01b6001816880b7000c083404780060412020c0030a7100fe00182c88067000c1e1402f8006090a014c05b125a059200bc3d91329000e0178003002e1de41f38792804f00340c0401787d6009c001c24d002e000c1ec8245007e0f34019855f002600a201fc0170006004c122845308aa06340c18006806708ec11a810f0066077201dc245000d00ce1448762805305e40034017817e000c060822b005e020c1df83b5047e0904014832f002e04040208033007609ea00bc017076a020c1df802f00520cbc05f8003018208ac122823f01760f0412089bd04e209cc08580e70596102c01f818d03d205fc48c4041876a020c1df832f017e000c060822b047e090411a81b102020104019c0e10df61bb407786ee802f0ed404183bf005e00a419780bf00060304115823f0482005c0808032808309ec05d80bf0ca500ee01d807d00f6174a01dc27b017602fc2f480770cb100ce11f8235010606c41da824109e20554145803b00da011c0208435006501b61df823f094208d41da84f104f601b406786b10d9a1a9421a83fd0f0d01b61df823f094208d41da84f1017601b433086790cee10d423e879280db0efc11f84a104f602fc03c80d1023617941fe878a807709ec05d80bf007617c40a2403384f602ec05f80330219010613d80410eb1011e13d80bb017e033c03e807b0bc101060cf8792807709ec05d80bf028a01f403d85de806709ec05d80bf0121005e1da8029017e000c060822b0776090411a83150066005c0ae8358806700bc1da8083077e00a419780bf000603041158241047e042c07382710076114c122817d006624cc12d8006807708ec11a827c805302fc00180c1045600bc041823b048208d401d804103ba00a41a2857102ae0c52020c0410076000c05f80c1045600bc04183b5047e08ec1dd8241046a102c1ae801706be0444186819b03d6042c1b2404188aa000c122823f04760104320819a808300ec03280c1005e020c11f80bb047608d404a81eb03ba06c44de806d0dfd00ee22a8003017e0304115802f010608fc11d83bb048208d4042801706be076c186819b03d606c40198933062a0f4412c84e104de275c25c4033880e1d8a017c003077e08fc11d844f005e00ec0328033065202dc17f80470336025425b8040808f000c122808d07b20c443b14033807600cc017808d08121d8a019c02f0006091411f823b0066) (ReplayFast.packedGroup 6 0x3c2042c01d02f60b0407882e5077203fa038c3e504090166088805900e1017e201805e8107019422a801d01e2038c1bf82e101060c8c19381a3034e0ee4042409d80ca115400e809d01060b041a88967052902760328455003a091c07880e306fe020c0d181a7077202fc017809d021a0d4c05d409d82120c2c04b405790ca0f74431403b803a00ec160840b12c61a3c0778355056e015c022405f803a0b0402f403b8076006c04e40d387ca034a04ec01d050600ec4a48309060e0bc404e40d3836a21f202fc2970d1e25dc151835501a6017c19182868183111c00e82c1071e056c1e2832701fe0d4418582950702071a041c083021d0296201838e81070c9c191801d01e6030203dc3e5114d000e0058002803325ac090806501060294206801900f5016e0f088e8806f04b4015c0d5006e09c413982bf00b500760158117003904b61f283df11c9041645c83e51175030e061810481db03b410981b1046e0772062c06508aa0312076c18701da066c11881dc807302dc01c809e824b019422a81c9032e0f5c04a8213036208dc1b882e8821b0f6c0864121817200bc0c981d10129043620683cc81470f2c051404782c6011a021c01b008502fe1d780be820f092c23b40838496020a07bc01b05b102260ab88ac810b02144b380bf085902164b78085027a058404440bf86ee02fc1af40d7857a12fa067c2cf064e0112053c145111100fe45583e711250046008803f0249014e029812102e5024e1f1813e806b0aa40498034809b068400d89d3064e0d5c0ef8107080e09240268461014e02fc21382b901ed02f628d8335029e003418a857b008d02ae28d8943057a0dac04089bc80f3026403c402188a602aa003c9bd029e146c0b78021000d01661938323006604040a580591341015602a8044815702f4055400d801a254c14180cf04dd02f60ed80bd03110306086827080f725ac03d80d680f306ac227824500f2039c1c480c10a5a042c11b81c50396028c0c24071923e01c208cc0790a59038622781ab0121028e051848d043212d4070838a821b0404137409d813a09b2031c06508aa0cac0868062822f0ca40784039845225ca00cc19707ae11240e48133003206a401c81f7031104461a9831682030c8c04e40f3850a00ca06cc15b05820bbc14a403781b200da078c45500ca043a06cc307050203cc152825e806f03c406c811101a60afc01b40f181aa0f141e5894f060e0c24138827f03e600ca04dc45500ca026a01dc00d0075035608b8327064603c415c826b01aa034c0804117897e0c9c19180f101a60a52088c0d901a60a4a081c04b0022060207fc045025e09ba07ac119005d03ce000801b04c9017e022805f0e7a08cc4b440f1854e03c201bc037006503be4b183750d1d03b60c581f1030d034e1aa813481a30f8c45f400980a20022046c065011901d622a8065048e01d4074818b02220f32020c14902a2010407f8116819303b410b40c58312062c1a281bf045e066a061c01b07922492038c10900e102ee11781d3069a12f2053c06506fa07f41b4409780ca115417b81eb08e6070c24283868123029c0c340478466011a044c0d101c9020e1eb862080f306ac03ac38500360f1c06481c5030d01c61b489ab034600ba025c01b00020aa4484812500960a5437089fd04fe0b0415f80710065012e00d8083052202ea01ac01b121204944c381e5068e0b0c0194029818a006c000826f01ea016c01984ff0529006e03a804b0752012c014801b006a0f740b640758052025c1ec885300960f7401a404b812e0f641348029027500d6014809707b2030a014c035009609a4014806104a9012e01a8029012e0f5413481ef005209a4025807500ca233203ac04b031e01d401a8029012e0f5413482e700e603ac03c80e7034606ac0bb849d0662236c24983210d8101e603980ef0052013e134886a80970f7401ac029012e0f5413488d300ca232c03980eb006a0f9446a804b025a21a2025c0290bcd00d613488d10053019401481bd012e00a41ea80350096229201ac3a9012e013c01483d503da00d4039879b01e61fda027c029070600a404b83d51166012e01a80730f4e03cc44f403592a60c6c01a404782de0ce201ac303031e252c01a855501d6147419b84e68053034c1f18028806b26042c4894a8053011c014887507ba034a014c0d3008e025c1ea8035008e0ea4025809701120b9c000804f00e6022403c82bf0752034c023809704d20f1407580f30122095c15482a704e200a401984e50261024603c82bf01220ea41738097078a000414c826106b60de4141816481a7011c0ae83a10752011c0f14089808e0194044815f00ca011c10840c585020dba025c09707aa0f641e3890d047a076c0b08159045e08c410d85fc808f025c1e883d5078a0f1c1ec8227008e051c0a6816702060cd40328143009605a440c881b102e20840c783128097025c1e883d5078a0f1c1ec8227008e051c0a6816702060194000804f066a012c03c82bf012204e404b83d102860f54062820f031e0c0c4cc40c5812e0f541e8882d1062034c415404b812e0f541e8804b018a20b4418882b031e131c1a786c281a7131c1a780d282d3025c1ea881c82cf08f40ed8185034606ac25d802f09ae161a0b2c16b0f310576134886910e20ea43f7415787ca))) (q (q (ReplayFast.packedGroup 5 0x4a401381ab089e13bc20680e7091a12440e589db025206ac07381cb005e0d0c030808f01d2047c19e844f00360004084899d09b20084085806d085a11d41bd802c803b008c0338007014d003600380090046019c05282c102b609bc18d834104ea0504030803d003a0cbc1d78391052a0adc028815505da155c41c807f0f49001e00480bd004600240068079000d003606b82c102b6003413780290049002602082d30062002402082d3007101060048891069600260dd802300ce0024442806707ce222a004c0230082010c01a82a90796002403740438f9a01060118043006a0aa41e580090081010e1f387d080830fac0204009871206ac06d80e7039601f4004810a808304ac44d403b825a016a01bc15300dd008e01180198032053c4a1851b0676069c0238077005e0f2c0e8818903f2044a011c037004603840034039825a031a01bc0e1006700ac018c0a9016500ae1f383eb0239009e1238118804b01844af401d858209bc03c81ab01ce009400e400d858200340818042804703840c0838f02b60b041e5826f01220d040d48081065e02ec259839100460a52010c08b02e20b82006c00d0036009a00ec26f02820b9200cc1a912850056204820c80270f94456400b8126015a001c0630005001e03d88a28007045c001802b0016041c009821d000e03c2005c0030056229c01b80038372000c01880f100be002c0248876801703c4003820a8007000c02f8065048e00544ae800b00320344010808d003900863d988e9108e01ac47a4019802a002c032824712ba000c00c8075003b00ec01c4019802a0074032805f009a011443b400b802a002c083401580320054001805f11621eb441d88b710920c141164019800601c403a808d00a9005602f888e8007115400e8003010603c40838019000e005405a803307720c2c05f81c7012e0f1407b81910212048c02080528033019404180210182021c0cb809500ca072410980590031000e060805f0006020c078800701f621da041c0c100eb017c45340718106027202fc3ed00e2017c07880d300930c9c00e8065048e24944ae814f00ea02ac058804880bf017c042403b803a0b0401d826e810b0194123807112ba02143e7405f80e2030c2a34039803a02dc04f803906a20364112805f056d021e22a8197010e0492022c93112d6247c1b1802e807709ac0674031803a041c16085cf121e017c04d835501920114024803105be00ec39e407187da03c403880d3000f019400e824700ea0204003405580ca115407680c48067007419183270202015401940cf803a0c8c06740bb8296011c072405980ca115400e809100b2) (ReplayFast.packedGroup 4 0x1f4a00bc0210142005a010c02101421f1a010c01f00ce002c02583a2803f0284007c00f00ca0172007c065000a080c000c0010356003a00ec2470a5900562f380168007000c00a8016800325ac22781ab072a039c0c28001003603f406e400f832e049c00780e8801302e408d896b01e9001e00481b3000d005e027825307ce21a200ac0030bcd003601a800c80230f8c0da4007800e0022002c0050013004404c802b002202640044011802a203400a881b00220f9c4024011802a004400b881f004e0384201801f1031005e00a847904050056008806701c202b2008c209040e005c03c80ac801b006c4c382a900220a62004c0030061001e002800300650016002800700121004013800c8013001c0028015019a008400e800901c2237c00f888680130094002801d0252001c2258021002a091c011801b00ce24741c481ab0012039c0c280eb021201cc44640258042008c03381368047038400e4021800a01e400ec005000e0036066803a800b001c00a803f001a006c00280af02ea001c229889707ca226c0948389035614b400480e7030a03ac08480731131003605780e1006100260d580e901ce074c05181cb0229001e003800905a6080a004c1bd000f008c0338009000e00341c682d3020900360048023001a018405d801d023e)) (q (ReplayFast.packedGroup 3 0x217a001c0010472000c1c681e70001000e2f3800180060004003400380060a3a003c003074500060008018800b00040704003800a001c02e8003000f102c0048006800b002c17380090009002e00a838d03c5000600d800f0002019c00b800a8003005c008801b00020e8c205800d0f95006e00d80170745006e000840b002e006c00e81b88023007c00b8010803f005c000801f08160e8a00fc01b002e007600e8014802f00040328005017225ac034811b005e075c0d3814d01f2061406581128003005c03280050002007c03380a7002e019400280010112005c0328005000200dc00b8065000a00041ef88a70096) (ReplayFast.packedGroup 1 0x1839f01be00041ef80df000a001a000c0130001001e0fd80018002001445840018002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15585 : (runProg 6 (evenMask 217) (s15585,get4 s15585 0) p15585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h2 h5 h9 h10 h13 h50 h51 h57 h67 h74 h77 h89 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u6 := (R u13 (R u5 (R u1 Z199 1) 5) 13)
  have u7 := (R u13 (R u5 (R u1 Z205 1) 5) 13)
  have u21 := (R u13 (R u5 (R u1 Z211 1) 5) 13)
  have u37 := (R u13 (R u5 (R u1 Z212 1) 5) 13)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u51 Z2575 51)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s15585 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7133 u7 7) u119 119),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 Z1560 96),(R u113 Z2712 113),Z5058⟩,⟨⟨Z557,(R Z7627 u119 119),Z557,Z557⟩,Z1846,Z3031,Z5261⟩,⟨⟨Z1036,(R (R Z7838 u116 116) u119 119),Z1036,Z1036⟩,(R u10 Z2145 10),(R u112 (R u96 Z3310 96) 112),(R Z6038 u6 6)⟩,⟨(R u89 Z1296 89),(R u112 Z2388 112),Z3861,(R Z6618 u37 37)⟩⟩,⟨⟨⟨Z179,(R Z7157 u7 7),Z179,Z179⟩,(R u96 Z1606 96),Z2774,Z5091⟩,⟨⟨Z671,(R (R Z7662 u21 21) u37 37),Z671,Z671⟩,Z1951,(R Z3103 u116 116),Z5306⟩,⟨Z1124,Z2205,Z3420,(R (R Z6122 u7 7) u21 21)⟩,⟨(R Z1383 u25 25),(R u112 Z2436 112),Z4124,Z6809⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z7369,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u96 Z1655 96),(R Z2892 u116 116),Z5147⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7765 u119 119),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2016,Z3156,Z5640⟩,⟨Z1145,(R u112 Z2273 112),Z3615,(R Z6278 u119 119)⟩,⟨(R u96 Z1444 96),(R u112 Z2485 112),Z4854,(R (R Z6899 u6 6) u7 7)⟩⟩,⟨⟨⟨(R u89 (R u65 Z446 65) 89),(R (R Z7574 u21 21) u119 119),(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,Z1760,Z2978,Z5223⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R Z7799 u37 37) u119 119),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,(R u112 Z2073 112),Z3210,Z5746⟩,⟨(R u96 Z1229 96),(R Z2347 u77 77),Z3758,(R Z6458 u21 21)⟩,⟨(R u32 Z1521 32),(R u51 (R u49 Z2578 49) 51),Z4936,(R Z7086 u7 7)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z7141 u7 7) u119 119),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z1576 32),(R u113 Z2725 113),Z5063⟩,⟨⟨Z565,(R (R Z7646 u21 21) u116 116),Z565,Z565⟩,(R Z1865 u116 116),Z3044,Z5265⟩,⟨(R Z1040 u116 116),Z2167,Z3335,(R (R Z6054 u6 6) u21 21)⟩,⟨(R u89 (R Z1305 u81 81) 89),(R u48 Z2404 48),Z3868,(R (R Z6660 u116 116) u119 119)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z7161 u7 7) u116 116),(R Z189 u67 67),(R Z189 u67 67)⟩,(R u32 Z1629 32),Z2778,Z5117⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R (R Z7667 u21 21) u116 116),(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,Z1957,Z3109,Z5368⟩,⟨Z1128,Z2229,Z3493,(R (R Z6138 u7 7) u37 37)⟩,⟨(R u89 Z1400 89),(R u48 Z2466 48),Z4236,(R (R Z6823 u21 21) u116 116)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z7510 u21 21),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u113 (R u65 Z1704 65) 113),(R u113 (R u89 Z2928 89) 113),Z5173⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7774 u37 37),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z2025,Z3175,Z5687⟩,⟨Z1177,(R u112 Z2280 112),Z3620,(R Z6378 u116 116)⟩,⟨(R u96 Z1456 96),(R u113 Z2509 113),Z4904,(R (R Z6963 u6 6) u37 37)⟩⟩,⟨⟨⟨(R u10 Z472 10),(R Z7599 u116 116),(R u10 Z472 10),(R u10 Z472 10)⟩,Z1765,Z2988,Z5236⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z7806 u37 37) u116 116),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3236,(R Z5958 u7 7)⟩,⟨(R u96 Z1238 96),(R u48 Z2352 48),Z3762,(R Z6474 u21 21)⟩,⟨(R u32 Z1532 32),(R u51 (R u49 Z2588 49) 51),Z4946,(R Z7093 u7 7)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R Z7147 u7 7) u37 37),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u32 Z1582 32),Z2748,Z5067⟩,⟨⟨(R u13 (R u5 Z620 5) 13),(R (R Z7652 u21 21) u37 37),(R u13 (R u5 Z620 5) 13),(R u13 (R u5 Z620 5) 13)⟩,Z1911,(R Z3051 u115 115),Z5292⟩,⟨Z1083,(R Z2184 u74 74),Z3352,(R (R Z6078 u6 6) u116 116)⟩,⟨(R u89 Z1337 89),(R u112 Z2428 112),Z3877,Z6686⟩⟩,⟨⟨⟨Z286,(R (R Z7169 u7 7) u119 119),Z286,Z286⟩,(R u96 Z1644 96),(R u51 Z2792 51),Z5133⟩,⟨⟨(R Z773 u77 77),(R (R Z7676 u21 21) u116 116),(R Z773 u77 77),(R Z773 u77 77)⟩,Z1970,Z3133,Z5526⟩,⟨Z1134,Z2239,Z3505,(R Z6162 u7 7)⟩,⟨Z1411,(R u112 Z2473 112),Z4757,(R (R Z6859 u37 37) u119 119)⟩⟩,⟨⟨⟨Z380,(R Z7535 u119 119),Z380,Z380⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u113 Z2936 113),Z5186⟩,⟨⟨Z924,(R (R Z7783 u116 116) u119 119),Z924,Z924⟩,(R u48 Z2048 48),Z3182,Z5712⟩,⟨Z1188,Z2326,Z3641,(R Z6418 u37 37)⟩,⟨(R u89 Z1497 89),(R u113 Z2554 113),Z4916,(R (R (R Z6978 u6 6) u21 21) u119 119)⟩⟩,⟨⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),(R (R Z7606 u37 37) u116 116),(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,(R (R Z1815 u67 67) u115 115),Z2994,Z5251⟩,⟨⟨Z999,(R (R Z7813 u37 37) u119 119),Z999,Z999⟩,Z2113,(R Z3262 u119 119),(R Z5982 u21 21)⟩,⟨(R u96 Z1245 96),(R u48 Z2364 48),Z3829,(R Z6554 u119 119)⟩,⟨(R u96 Z1546 96),(R u51 Z2633 51),Z4998,(R (R Z7103 u7 7) u119 119)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z7153 u7 7),Z158,Z158⟩,(R u96 Z1602 96),Z2764,Z5071⟩,⟨⟨(R u13 Z628 13),(R Z7657 u21 21),(R u13 Z628 13),(R u13 Z628 13)⟩,(R Z1922 u69 69),Z3078,Z5302⟩,⟨(R (R Z1094 u69 69) u81 81),(R Z2188 u74 74),Z3397,(R Z6098 u6 6)⟩,⟨Z1351,(R u112 Z2432 112),Z3881,(R Z6718 u6 6)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z7333 u21 21),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1649 96),Z2865,Z5143⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7744 u37 37) u119 119),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2004,Z3152,Z5610⟩,⟨Z1140,(R u48 Z2254 48),Z3572,Z6266⟩,⟨(R u32 Z1430 32),(R u112 Z2478 112),Z4774,(R (R (R Z6893 u6 6) u7 7) u37 37)⟩⟩,⟨⟨⟨Z389,(R Z7548 u119 119),Z389,Z389⟩,Z1752,Z2958,Z5202⟩,⟨⟨(R Z932 u81 81),(R Z7791 u119 119),(R Z932 u81 81),(R Z932 u81 81)⟩,(R u112 Z2064 112),Z3202,Z5738⟩,⟨(R Z1199 u119 119),(R Z2343 u77 77),Z3703,(R Z6434 u119 119)⟩,⟨(R u89 Z1505 89),(R u113 Z2558 113),Z4927,(R (R Z7032 u6 6) u119 119)⟩⟩,⟨⟨⟨Z519,(R Z7612 u116 116),Z519,Z519⟩,Z1822,Z2999,Z5257⟩,⟨⟨Z1017,(R Z7821 u116 116),Z1017,Z1017⟩,Z2134,(R u48 (R u32 Z3284 32) 48),Z6002⟩,⟨(R u89 Z1286 89),(R u112 Z2378 112),Z3842,Z6594⟩,⟨(R u96 Z1556 96),(R u51 Z2638 51),Z5037,(R (R Z7113 u7 7) u21 21)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7137 u7 7) u37 37),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1573 32),(R u113 Z2713 113),Z5060⟩,⟨⟨(R Z559 u67 67),(R Z7628 u119 119),(R Z559 u67 67),(R Z559 u67 67)⟩,Z1848,Z3032,Z5262⟩,⟨(R Z1037 u116 116),(R u10 Z2146 10),Z3326,(R Z6046 u6 6)⟩,⟨(R u89 Z1299 89),(R u112 Z2389 112),Z3863,(R Z6630 u116 116)⟩⟩,⟨⟨⟨Z180,(R (R Z7158 u7 7) u116 116),Z180,Z180⟩,(R u96 Z1607 96),Z2775,Z5100⟩,⟨⟨(R u13 (R u10 Z677 10) 13),(R (R (R Z7663 u21 21) u37 37) u119 119),(R u13 (R u10 Z677 10) 13),(R u13 (R u10 Z677 10) 13)⟩,Z1953,(R Z3104 u116 116),Z5342⟩,⟨Z1125,Z2217,Z3424,(R Z6130 u7 7)⟩,⟨(R u89 Z1388 89),(R u112 Z2437 112),Z4148,Z6816⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z7371 u37 37) u116 116),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u96 Z1658 96),(R u113 Z2921 113),Z5152⟩,⟨⟨Z883,Z7768,Z883,Z883⟩,Z2018,Z3157,Z5645⟩,⟨Z1147,(R u112 Z2274 112),Z3617,Z6350⟩,⟨(R u96 Z1446 96),(R u112 Z2487 112),Z4861,(R Z6946 u6 6)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z7591 u116 116),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1761,Z2982,Z5224⟩,⟨⟨Z967,(R (R Z7803 u37 37) u116 116),Z967,Z967⟩,(R u112 Z2074 112),Z3233,Z5842⟩,⟨(R u96 Z1232 96),(R u48 Z2349 48),Z3759,(R (R Z6462 u21 21) u37 37)⟩,⟨(R u32 Z1522 32),(R u51 (R u49 Z2579 49) 51),Z4939,(R (R Z7087 u7 7) u37 37)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z7143 u7 7),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1578 32),(R u113 Z2726 113),Z5064⟩,⟨⟨(R u10 Z567 10),(R (R Z7648 u21 21) u119 119),(R u10 Z567 10),(R u10 Z567 10)⟩,Z1866,(R Z3046 u115 115),Z5266⟩,⟨(R Z1041 u116 116),Z2168,Z3337,(R Z6062 u6 6)⟩,⟨(R u89 (R Z1306 u81 81) 89),(R u48 Z2405 48),Z3873,(R Z6666 u116 116)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z7163 u7 7) u119 119),(R Z190 u67 67),(R Z190 u67 67)⟩,(R u32 Z1633 32),Z2780,Z5122⟩,⟨⟨(R u13 Z736 13),(R (R Z7669 u21 21) u119 119),(R u13 Z736 13),(R u13 Z736 13)⟩,Z1959,Z3115,Z5375⟩,⟨Z1129,Z2230,Z3495,(R Z6142 u7 7)⟩,⟨(R u89 Z1401 89),(R u48 Z2467 48),Z4536,(R (R Z6825 u21 21) u119 119)⟩⟩,⟨⟨⟨(R (R Z374 u6 6) u7 7),(R Z7525 u116 116),(R (R Z374 u6 6) u7 7),(R (R Z374 u6 6) u7 7)⟩,(R u113 (R u65 Z1705 65) 113),(R u113 Z2930 113),Z5183⟩,⟨⟨Z920,(R Z7776 u116 116),Z920,Z920⟩,(R Z2027 u119 119),Z3179,Z5694⟩,⟨Z1180,Z2295,Z3632,(R Z6386 u119 119)⟩,⟨(R u96 Z1457 96),(R u113 Z2515 113),Z4905,(R (R Z6965 u6 6) u116 116)⟩⟩,⟨⟨⟨(R u10 Z475 10),(R Z7601 u119 119),(R u10 Z475 10),(R u10 Z475 10)⟩,Z1796,Z2989,Z5240⟩,⟨⟨Z989,(R (R Z7808 u37 37) u119 119),Z989,Z989⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z3259 u119 119),Z5966⟩,⟨(R u96 Z1241 96),(R u48 Z2360 48),Z3763,(R (R Z6478 u21 21) u119 119)⟩,⟨(R u32 Z1533 32),(R u51 (R u49 Z2589 49) 51),Z4973,(R (R Z7095 u7 7) u21 21)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R (R (R Z7148 u7 7) u37 37) u119 119),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1599 96),Z2749,Z5068⟩,⟨⟨(R u13 Z621 13),(R Z7653 u21 21),(R u13 Z621 13),(R u13 Z621 13)⟩,Z1918,Z3054,Z5293⟩,⟨(R (R Z1089 u69 69) u81 81),(R Z2185 u74 74),Z3359,(R (R Z6086 u6 6) u119 119)⟩,⟨(R u89 Z1338 89),(R u112 Z2429 112),Z3878,(R Z6694 u119 119)⟩⟩,⟨⟨⟨Z292,(R Z7170 u7 7),Z292,Z292⟩,(R u96 Z1645 96),Z2795,Z5138⟩,⟨⟨Z775,(R (R Z7682 u21 21) u119 119),Z775,Z775⟩,Z1971,Z3141,Z5537⟩,⟨Z1137,Z2241,Z3510,Z6238⟩,⟨(R u32 Z1419 32),(R u112 Z2474 112),Z4758,(R Z6861 u37 37)⟩⟩,⟨⟨⟨Z382,(R (R Z7540 u37 37) u116 116),Z382,Z382⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R u113 (R u89 Z2937 89) 113),Z5196⟩,⟨⟨Z926,(R Z7784 u116 116),Z926,Z926⟩,(R u48 Z2050 48),Z3184,Z5720⟩,⟨Z1191,Z2327,Z3677,Z6422⟩,⟨(R u89 Z1499 89),(R u113 Z2555 113),Z4921,(R (R Z6980 u6 6) u21 21)⟩⟩,⟨⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),(R Z7607 u37 37),(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,(R (R Z1817 u67 67) u115 115),Z2995,Z5253⟩,⟨⟨Z1005,(R (R Z7814 u37 37) u119 119),Z1005,Z1005⟩,Z2130,(R u48 (R u32 Z3274 32) 48),Z5990⟩,⟨Z1250,(R u112 Z2375 112),Z3830,(R Z6570 u37 37)⟩,⟨(R u96 Z1547 96),(R u51 Z2634 51),Z4999,(R Z7104 u7 7)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z7154 u7 7) u119 119),Z159,Z159⟩,(R u96 Z1603 96),Z2769,Z5072⟩,⟨⟨(R u13 (R u5 Z632 5) 13),(R Z7658 u21 21),(R u13 (R u5 Z632 5) 13),(R u13 (R u5 Z632 5) 13)⟩,(R Z1923 u69 69),Z3081,Z5303⟩,⟨Z1095,Z2189,Z3399,(R Z6106 u7 7)⟩,⟨(R Z1359 u74 74),(R u112 Z2433 112),Z3882,(R (R Z6736 u7 7) u21 21)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z7341 u21 21),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u96 Z1650 96),Z2866,Z5144⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7746 u37 37),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2007,Z3153,Z5634⟩,⟨Z1141,(R u48 Z2255 48),Z3589,(R Z6270 u116 116)⟩,⟨(R u32 Z1431 32),(R u112 Z2480 112),Z4779,(R (R (R Z6895 u6 6) u7 7) u116 116)⟩⟩,⟨⟨⟨Z403,(R (R Z7553 u116 116) u119 119),Z403,Z403⟩,Z1754,Z2959,Z5203⟩,⟨⟨(R Z933 u81 81),(R Z7792 u119 119),(R Z933 u81 81),(R Z933 u81 81)⟩,(R u112 Z2065 112),Z3206,Z5743⟩,⟨(R u32 Z1215 32),(R Z2344 u77 77),Z3704,(R Z6436 u119 119)⟩,⟨(R u89 Z1510 89),(R Z2574 u116 116),Z4930,(R (R Z7062 u7 7) u116 116)⟩⟩,⟨⟨⟨Z522,(R Z7614 u119 119),Z522,Z522⟩,Z1828,(R u51 Z3004 51),Z5258⟩,⟨⟨Z1018,(R Z7827 u119 119),Z1018,Z1018⟩,Z2135,(R u112 (R u96 Z3300 96) 112),(R Z6006 u116 116)⟩,⟨(R u89 Z1290 89),(R u112 Z2385 112),Z3847,(R Z6602 u37 37)⟩,⟨(R u96 Z1557 96),Z2645,Z5043,(R (R (R Z7114 u7 7) u21 21) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z7138 u7 7),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1574 32),(R u113 Z2714 113),Z5061⟩,⟨⟨(R Z560 u67 67),(R Z7643 u21 21),(R Z560 u67 67),(R Z560 u67 67)⟩,Z1851,Z3035,Z5263⟩,⟨(R Z1038 u116 116),(R u10 Z2156 10),Z3328,(R Z6048 u6 6)⟩,⟨(R u89 (R Z1302 u81 81) 89),(R u48 Z2402 48),Z3864,(R Z6638 u119 119)⟩⟩,⟨⟨⟨Z186,(R (R (R Z7159 u7 7) u116 116) u119 119),Z186,Z186⟩,(R u96 Z1608 96),Z2776,Z5104⟩,⟨⟨(R u13 (R u10 Z678 10) 13),(R (R Z7664 u21 21) u37 37),(R u13 (R u10 Z678 10) 13),(R u13 (R u10 Z678 10) 13)⟩,Z1954,Z3105,Z5357⟩,⟨Z1126,Z2223,Z3434,(R Z6132 u7 7)⟩,⟨Z1395,(R u48 Z2457 48),Z4172,(R Z6819 u21 21)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z7373 u37 37) u119 119),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2924 113),Z5160⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z7770 u37 37) u116 116),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z2021,Z3158,Z5648⟩,⟨Z1148,(R u112 Z2275 112),Z3618,(R Z6370 u37 37)⟩,⟨(R u96 Z1450 96),(R u113 Z2507 113),Z4862,(R (R Z6947 u6 6) u21 21)⟩⟩,⟨⟨⟨(R u89 (R u65 Z452 65) 89),(R Z7593 u119 119),(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,Z1762,Z2984,Z5229⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z7804 u37 37) u116 116) u119 119),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R u112 Z2076 112),Z3234,(R Z5879 u6 6)⟩,⟨(R u96 Z1235 96),(R u48 Z2350 48),Z3760,(R Z6466 u21 21)⟩,⟨(R u32 Z1523 32),(R u51 (R u49 Z2586 49) 51),Z4940,(R (R Z7089 u7 7) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z7145 u7 7) u37 37),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1580 32),(R Z2731 u119 119),Z5065⟩,⟨⟨Z590,(R Z7649 u21 21),Z590,Z590⟩,(R Z1870 u116 116),(R Z3047 u115 115),Z5267⟩,⟨Z1070,Z2170,Z3339,(R Z6066 u6 6)⟩,⟨Z1307,(R u48 Z2407 48),Z3874,(R Z6668 u116 116)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R Z7167 u7 7) u119 119),(R Z191 u67 67),(R Z191 u67 67)⟩,(R u32 Z1642 32),Z2784,Z5127⟩,⟨⟨(R u13 Z740 13),(R (R (R Z7674 u21 21) u116 116) u119 119),(R u13 Z740 13),(R u13 Z740 13)⟩,Z1960,Z3121,Z5459⟩,⟨Z1131,Z2232,Z3496,(R (R Z6146 u7 7) u116 116)⟩,⟨(R u89 Z1402 89),(R u48 Z2471 48),Z4741,(R Z6827 u21 21)⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u7 7),(R Z7527 u119 119),(R (R Z377 u6 6) u7 7),(R (R Z377 u6 6) u7 7)⟩,Z1712,(R u113 Z2933 113),Z5184⟩,⟨⟨Z922,(R Z7778 u119 119),Z922,Z922⟩,(R u48 Z2039 48),Z3180,Z5695⟩,⟨Z1185,(R u13 Z2308 13),Z3637,Z6410⟩,⟨(R u13 Z1482 13),(R (R u113 (R Z2521 u81 81) 113) u115 115),Z4910,(R (R Z6973 u6 6) u21 21)⟩⟩,⟨⟨⟨(R u10 Z478 10),Z7603,(R u10 Z478 10),(R u10 Z478 10)⟩,(R Z1812 u115 115),Z2990,Z5242⟩,⟨⟨Z992,(R Z7810 u37 37),Z992,Z992⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3260,Z5974⟩,⟨(R u96 Z1242 96),(R u48 Z2361 48),Z3764,Z6534⟩,⟨(R u32 Z1534 32),(R u51 (R u49 Z2590 49) 51),Z4984,(R Z7100 u7 7)⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),(R (R Z7149 u7 7) u37 37),(R Z87 u74 74),(R Z87 u74 74)⟩,(R u96 Z1600 96),Z2754,Z5069⟩,⟨⟨(R u13 Z622 13),(R (R Z7654 u21 21) u116 116),(R u13 Z622 13),(R u13 Z622 13)⟩,(R Z1919 u69 69),Z3075,Z5298⟩,⟨(R (R Z1091 u69 69) u81 81),(R Z2186 u74 74),Z3394,(R Z6090 u6 6)⟩,⟨(R u89 Z1340 89),(R u112 Z2430 112),Z3879,(R Z6696 u119 119)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z7311,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u96 Z1646 96),Z2796,Z5139⟩,⟨⟨Z777,(R (R Z7683 u21 21) u119 119),Z777,Z777⟩,Z1972,Z3146,Z5591⟩,⟨Z1138,(R u48 Z2243 48),Z3528,(R Z6246 u21 21)⟩,⟨(R u32 Z1425 32),(R u112 Z2476 112),Z4763,(R (R Z6887 u6 6) u7 7)⟩⟩,⟨⟨⟨Z383,(R (R Z7542 u37 37) u119 119),Z383,Z383⟩,Z1749,(R u113 (R u89 Z2939 89) 113),Z5197⟩,⟨⟨(R Z930 u81 81),(R Z7785 u116 116),(R Z930 u81 81),(R Z930 u81 81)⟩,(R u112 Z2058 112),Z3189,Z5732⟩,⟨(R Z1196 u119 119),Z2332,Z3697,(R Z6426 u116 116)⟩,⟨Z1501,(R u113 Z2556 113),Z4923,(R (R (R Z7010 u6 6) u37 37) u116 116)⟩⟩,⟨⟨⟨Z512,(R (R Z7608 u37 37) u119 119),Z512,Z512⟩,Z1818,Z2997,Z5254⟩,⟨⟨Z1015,(R Z7815 u37 37),Z1015,Z1015⟩,Z2131,(R u48 (R u32 Z3280 32) 48),Z5994⟩,⟨(R u89 Z1281 89),(R u112 Z2376 112),Z3831,(R Z6578 u116 116)⟩,⟨(R u96 Z1548 96),(R u51 Z2636 51),Z5001,(R (R Z7111 u7 7) u21 21)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z7155 u7 7),Z161,Z161⟩,(R u96 Z1604 96),Z2771,Z5077⟩,⟨⟨(R u13 (R u5 Z633 5) 13),(R (R Z7660 u21 21) u37 37),(R u13 (R u5 Z633 5) 13),(R u13 (R u5 Z633 5) 13)⟩,Z1924,(R Z3100 u116 116),Z5304⟩,⟨(R (R Z1119 u6 6) u21 21),Z2203,Z3412,(R Z6114 u7 7)⟩,⟨Z1360,(R u112 Z2434 112),Z3885,(R (R Z6742 u7 7) u116 116)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z7364 u116 116),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1652 96),(R (R Z2887 u116 116) u119 119),Z5145⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7755 u116 116) u119 119),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2010,Z3154,Z5635⟩,⟨Z1142,(R u48 Z2261 48),Z3613,(R Z6272 u116 116)⟩,⟨(R u32 Z1432 32),(R u112 Z2481 112),Z4828,(R (R Z6896 u6 6) u7 7)⟩⟩,⟨⟨⟨Z404,(R Z7555 u116 116),Z404,Z404⟩,Z1755,(R (R Z2970 u50 50) u57 57),Z5211⟩,⟨⟨(R Z934 u81 81),(R (R Z7797 u37 37) u116 116),(R Z934 u81 81),(R Z934 u81 81)⟩,(R u112 Z2067 112),Z3207,Z5744⟩,⟨(R u32 Z1218 32),(R Z2345 u77 77),Z3706,Z6442⟩,⟨(R Z1516 u77 77),(R u51 (R u49 Z2576 49) 51),Z4932,(R (R Z7064 u7 7) u119 119)⟩⟩,⟨⟨⟨Z531,(R (R Z7619 u116 116) u119 119),Z531,Z531⟩,Z1834,Z3005,Z5259⟩,⟨⟨Z1021,(R Z7828 u119 119),Z1021,Z1021⟩,Z2136,(R u112 (R u96 Z3306 96) 112),(R Z6014 u119 119)⟩,⟨(R u89 Z1292 89),(R u112 Z2386 112),Z3848,(R (R Z6606 u37 37) u116 116)⟩,⟨(R u96 Z1558 96),Z2646,Z5046,(R (R Z7116 u7 7) u21 21)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R Z7139 u7 7) u116 116),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,(R u32 Z1575 32),(R u113 Z2724 113),Z5062⟩,⟨⟨(R Z563 u67 67),(R Z7645 u21 21),(R Z563 u67 67),(R Z563 u67 67)⟩,Z1853,Z3037,Z5264⟩,⟨(R Z1039 u116 116),Z2164,Z3333,(R Z6050 u6 6)⟩,⟨(R u89 (R Z1304 u81 81) 89),(R u48 Z2403 48),Z3866,(R (R Z6658 u116 116) u119 119)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z7160 u7 7) u116 116),(R Z188 u67 67),(R Z188 u67 67)⟩,(R u32 Z1628 32),Z2777,Z5116⟩,⟨⟨(R (R Z718 u74 74) u77 77),(R (R Z7665 u21 21) u37 37),(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,Z1955,Z3108,Z5363⟩,⟨Z1127,Z2226,Z3488,(R Z6134 u7 7)⟩,⟨(R u89 Z1397 89),(R u48 Z2461 48),Z4212,(R (R Z6821 u21 21) u37 37)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z7375 u37 37),(R Z351 u67 67),(R Z351 u67 67)⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2927 113),Z5172⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z7772 u37 37) u119 119),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R Z2024 u119 119),Z3163,Z5658⟩,⟨Z1175,(R u112 Z2279 112),Z3619,Z6374⟩,⟨(R u96 Z1452 96),(R u113 Z2508 113),Z4863,(R (R Z6959 u6 6) u21 21)⟩⟩,⟨⟨⟨(R u10 Z471 10),(R Z7597 u37 37),(R u10 Z471 10),(R u10 Z471 10)⟩,Z1763,Z2985,Z5230⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z7805 u37 37) u116 116),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z2083,Z3235,(R Z5954 u6 6)⟩,⟨(R u96 Z1236 96),(R u48 Z2351 48),Z3761,(R (R Z6470 u21 21) u116 116)⟩,⟨(R u32 Z1531 32),(R u51 (R u49 Z2587 49) 51),Z4942,(R (R Z7091 u7 7) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R (R Z7146 u7 7) u37 37) u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z1581 32),Z2734,Z5066⟩,⟨⟨(R Z614 u74 74),(R Z7650 u21 21),(R Z614 u74 74),(R Z614 u74 74)⟩,Z1899,(R Z3049 u115 115),Z5280⟩,⟨Z1077,Z2183,Z3351,(R (R Z6070 u6 6) u37 37)⟩,⟨(R u10 Z1327 10),(R u48 Z2411 48),Z3875,(R Z6670 u116 116)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z7168 u7 7) u119 119),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u96 Z1643 96),Z2786,Z5128⟩,⟨⟨(R Z771 u77 77),(R (R Z7675 u21 21) u116 116),(R Z771 u77 77),(R Z771 u77 77)⟩,Z1969,Z3132,Z5501⟩,⟨Z1133,Z2238,Z3498,(R (R Z6154 u7 7) u119 119)⟩,⟨Z1404,(R u112 Z2472 112),Z4751,(R (R Z6857 u37 37) u116 116)⟩⟩,⟨⟨⟨(R Z378 u7 7),(R Z7533 u116 116),(R Z378 u7 7),(R Z378 u7 7)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u113 (R u89 Z2934 89) 113),Z5185⟩,⟨⟨Z923,(R Z7782 u116 116),Z923,Z923⟩,(R u48 Z2045 48),Z3181,Z5697⟩,⟨Z1186,(R u13 Z2314 13),Z3639,Z6414⟩,⟨(R (R Z1488 u21 21) u25 25),(R u113 Z2553 113),Z4911,(R (R (R Z6974 u6 6) u21 21) u37 37)⟩⟩,⟨⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),(R Z7605 u37 37),(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,(R (R Z1814 u67 67) u115 115),Z2993,Z5247⟩,⟨⟨Z993,(R (R Z7812 u37 37) u119 119),Z993,Z993⟩,Z2110,(R Z3261 u119 119),Z5978⟩,⟨(R u96 Z1244 96),(R u48 Z2362 48),Z3823,(R Z6546 u116 116)⟩,⟨(R u32 Z1535 32),(R u51 (R u49 Z2591 49) 51),Z4996,(R (R Z7101 u7 7) u116 116)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z7152 u7 7) u116 116),Z141,Z141⟩,(R u96 Z1601 96),Z2763,Z5070⟩,⟨⟨(R u13 (R u5 Z627 5) 13),(R (R Z7656 u21 21) u119 119),(R u13 (R u5 Z627 5) 13),(R u13 (R u5 Z627 5) 13)⟩,(R Z1920 u69 69),Z3077,Z5299⟩,⟨(R (R Z1093 u69 69) u81 81),(R Z2187 u74 74),Z3395,(R Z6094 u6 6)⟩,⟨(R u89 Z1342 89),(R u112 Z2431 112),Z3880,(R Z6698 u119 119)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z7323,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u96 Z1648 96),Z2841,Z5141⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7685 u21 21),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1976,Z3147,Z5603⟩,⟨Z1139,(R u48 Z2249 48),Z3533,Z6254⟩,⟨(R u32 Z1426 32),(R u112 Z2477 112),Z4773,(R (R Z6888 u6 6) u7 7)⟩⟩,⟨⟨⟨Z386,(R Z7546 u116 116),Z386,Z386⟩,Z1750,Z2946,Z5198⟩,⟨⟨(R Z931 u81 81),(R Z7787 u119 119),(R Z931 u81 81),(R Z931 u81 81)⟩,(R u112 Z2061 112),Z3194,Z5733⟩,⟨(R Z1198 u119 119),Z2338,Z3699,(R Z6428 u116 116)⟩,⟨(R u89 Z1503 89),(R u113 Z2557 113),Z4926,(R (R (R Z7012 u6 6) u37 37) u119 119)⟩⟩,⟨⟨⟨Z518,(R Z7610 u37 37),Z518,Z518⟩,Z1821,Z2998,Z5255⟩,⟨⟨Z1016,(R (R Z7819 u116 116) u119 119),Z1016,Z1016⟩,Z2133,(R u48 (R u32 Z3283 32) 48),(R Z5998 u37 37)⟩,⟨(R u89 Z1283 89),(R u112 Z2377 112),Z3832,(R Z6586 u119 119)⟩,⟨(R u96 Z1549 96),(R u51 Z2637 51),Z5007,(R (R (R Z7112 u7 7) u21 21) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z7156 u7 7),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u96 Z1605 96),Z2773,Z5078⟩,⟨⟨(R u13 Z634 13),(R (R (R Z7661 u21 21) u37 37) u116 116),(R u13 Z634 13),(R u13 Z634 13)⟩,(R Z1950 u6 6),Z3101,Z5305⟩,⟨(R Z1121 u6 6),Z2204,Z3418,(R Z6118 u7 7)⟩,⟨Z1380,(R u112 Z2435 112),Z3886,(R (R Z6744 u7 7) u119 119)⟩⟩,⟨⟨⟨Z336,(R Z7366 u119 119),Z336,Z336⟩,(R u96 Z1653 96),(R (R Z2891 u116 116) u119 119),Z5146⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7757 u116 116),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2014,Z3155,Z5637⟩,⟨Z1143,(R u112 Z2269 112),Z3614,Z6274⟩,⟨(R u96 Z1440 96),(R u112 Z2483 112),Z4831,(R (R Z6898 u6 6) u7 7)⟩⟩,⟨⟨⟨Z405,(R (R Z7572 u21 21) u116 116),Z405,Z405⟩,Z1759,(R (R Z2971 u50 50) u57 57),Z5217⟩,⟨⟨Z936,(R Z7798 u37 37),Z936,Z936⟩,(R u112 Z2071 112),Z3208,Z5745⟩,⟨(R u32 Z1221 32),(R Z2346 u77 77),Z3756,(R Z6454 u21 21)⟩,⟨(R u32 Z1520 32),(R u51 (R u49 Z2577 49) 51),Z4933,(R (R Z7083 u7 7) u21 21)⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),(R Z7621 u116 116),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z1845,(R u51 Z3017 51),Z5260⟩,⟨⟨Z1023,(R Z7829 u119 119),Z1023,Z1023⟩,Z2144,(R u112 (R u96 Z3309 96) 112),(R (R Z6030 u6 6) u7 7)⟩,⟨(R u89 Z1293 89),(R u112 Z2387 112),Z3860,(R (R Z6614 u37 37) u119 119)⟩,⟨(R u96 Z1559 96),Z2648,Z5057,(R (R Z7131 u7 7) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15585 ok15585)
