import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s29253 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 7379409283991684235292) (lf 9003083054849314373668) (lf 2113540)) (node (lf 64324987412517) (lf 1107974028415385612) (lf 64324987412517) (lf 64324987412517)) (node (lf 122609976631447) (lf 1125974681820758024) (lf 122609976631447) (lf 122609976631447)) (node (lf 114852675792889672658288700) (lf 9224480000436622770190) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13892722831) (lf 6863008537417445982238) (lf 134148203773994) (lf 13892722831)) (node (lf 137451705688218) (lf 88521021210650) (lf 137451705688218) (lf 137451705688218)) (node (lf 6241869909) (lf 9224317867551502254088) (lf 6241869909) (lf 6241869909)) (node (lf 3211543) (lf 1126010965704917012) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 7896044228741662457902) (lf 1071965570347876420) (lf 15944730714125)) (node (lf 179226167328839) (lf 141304022384682) (lf 179226167328839) (lf 179226167328839)) (node (lf 16712081609) (lf 9076536751577721241612) (lf 16712081609) (lf 16712081609)) (node (lf 3359055) (lf 9002902903167637831702) (lf 3359055) (lf 3359055))) (node (node (lf 101716168319113) (lf 9372026955618059157562) (lf 9224480056511715786868) (lf 101716168319113)) (node (lf 8781650092566125297862) (lf 141301337915474) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905641320629) (lf 9224065669270903930894) (lf 136905641320629) (lf 136905641320629)) (node (lf 3506557) (lf 1107970178648211482) (lf 3506557) (lf 3506557)))) (node (node (node (lf 40133852274697) (lf 6715398554930970476572) (lf 130849266090022) (lf 40133852274697)) (node (lf 65424633258007) (lf 88520216051726) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901717) (lf 738665108498317320) (lf 8120901717) (lf 8120901717)) (node (lf 140204578889919) (lf 891802890870751252) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 7674638256168252850312) (lf 9298077834343338311710) (lf 1071972167417741354) (lf 7674638256168252850312)) (node (lf 4228341791) (lf 90168610930724) (lf 4228341791) (lf 4228341791)) (node (lf 8523604059) (lf 7305550241306580729868) (lf 8523604059) (lf 8523604059)) (node (lf 3309861) (lf 693636810550755350) (lf 3309861) (lf 3309861))) (node (node (lf 52231030431771) (lf 9298239972726016966702) (lf 134148204101700) (lf 52231030431771)) (node (lf 972891882211819656) (lf 141303216980018) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 68727060930605) (lf 945832893065084940) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490139) (lf 9224480004834669281302) (lf 3490139) (lf 3490139))) (node (node (lf 59926403915789) (lf 9298239990318203011150) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448465) (lf 141304022384748) (lf 14027448465) (lf 14027448465)) (node (lf 1684415537923153974) (lf 78072573640718) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 7526983229984559317008) (lf 1098968476816818212) (lf 7526983229984559317008) (lf 7526983229984559317008)))) (node (node (node (lf 1663117) (lf 8043618171436002656284) (lf 1107994367903711270) (lf 1663117)) (node (lf 3825541145) (lf 17247322132) (lf 3825541145) (lf 3825541145)) (node (lf 51133398278219) (lf 1107960283042988040) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105585) (lf 137447141064724) (lf 2105585) (lf 2105585))) (node (node (lf 1252047979033067543) (lf 9372080988917983051816) (lf 115454224400434) (lf 1252047979033067543)) (node (lf 466993) (lf 8657600550) (lf 466993) (lf 466993)) (node (lf 17114587295) (lf 909804095509004300) (lf 17114587295) (lf 17114587295)) (node (lf 3506477) (lf 82466727837718) (lf 3506477) (lf 3506477))) (node (node (lf 1319071) (lf 8855355989767643299894) (lf 1107994367904022598) (lf 1319071)) (node (lf 59928551710789) (lf 17247862852) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192090799) (lf 9224263826554996965388) (lf 132507192090799) (lf 132507192090799)) (node (lf 3285391) (lf 1107970178647638042) (lf 3285391) (lf 3285391))) (node (node (lf 61026049777679) (lf 88519813005320) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 630578717978099720) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445950812216) (lf 78072573739022) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 8043618164838932889616) (lf 945846087204618276) (lf 8043618164838932889616) (lf 8043618164838932889616)))) (node (node (node (lf 13758603405) (lf 9372026939125384740892) (lf 1108019656671526950) (lf 13758603405)) (node (lf 34638576115755) (lf 141297310842902) (lf 34638576115755) (lf 34638576115755)) (node (lf 138003542139091) (lf 891787497708224520) (lf 138003542139091) (lf 138003542139091)) (node (lf 3547567) (lf 130849266090004) (lf 3547567) (lf 3547567))) (node (node (lf 972878685320454280) (lf 8855364991469339918380) (lf 1071972167417741362) (lf 972878685320454280)) (node (lf 2105505) (lf 8657600554) (lf 2105505) (lf 2105505)) (node (lf 1810593) (lf 693631310979350540) (lf 1810593) (lf 1810593)) (node (lf 3522881) (lf 1125982378402332694) (lf 3522881) (lf 3522881))) (node (node (lf 12080971941) (lf 8043681238323460374586) (lf 1098993765584830546) (lf 12080971941)) (node (lf 52232104534087) (lf 1157555959406379078) (lf 52232104534087) (lf 52232104534087)) (node (lf 16175194289) (lf 9224479999337111142412) (lf 16175194289) (lf 16175194289)) (node (lf 3424633) (lf 1107970178647736346) (lf 3424633) (lf 3424633))) (node (node (lf 7583703057) (lf 88520081588236) (lf 7583703057) (lf 7583703057)) (node (lf 48934106587159) (lf 7748272096877392019464) (lf 48934106587159) (lf 48934106587159)) (node (lf 1702429936633724986) (lf 9002902898769591320590) (lf 1702429936633724986) (lf 1702429936633724986)) (node (lf 6863008534118911098904) (lf 891802893421166628) (lf 6863008534118911098904) (lf 6863008534118911098904))))) (node (node (node (node (lf 4630585349) (lf 7895918118056491204636) (lf 3355787302) (lf 4630585349)) (node (lf 93091568025198314593222676) (lf 1157562552583929868) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804653068487) (lf 7453160220494521352200) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067245757) (lf 1107967979624251412) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1187857) (lf 7527109338470707314718) (lf 945864778902454314) (lf 1187857)) (node (lf 8389107771) (lf 1157536165243994138) (lf 8389107771) (lf 8389107771)) (node (lf 6241820749) (lf 1125974681821478920) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 130849266565140) (lf 3424537) (lf 3424537))) (node (node (lf 51129237069837) (lf 9371783754641110941742) (lf 945866977925742660) (lf 51129237069837)) (node (lf 14362935495) (lf 17247535154) (lf 14362935495) (lf 14362935495)) (node (lf 16644964552) (lf 76970377658380) (lf 16644964552) (lf 16644964552)) (node (lf 3227987) (lf 9002920917566147346454) (lf 3227987) (lf 3227987))) (node (node (lf 828759099802157192) (lf 9298086866831360507980) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 8781650092566125265038) (lf 1157560358258262098) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104933028021) (lf 738668408778031118) (lf 139104933028021) (lf 139104933028021)) (node (lf 3441023) (lf 9224443978236673507354) (lf 3441023) (lf 3441023)))) (node (node (node (lf 9740205152083120300036) (lf 8043564128240474112028) (lf 108856349327398) (lf 9740205152083120300036)) (node (lf 104465954168982) (lf 945844441963970574) (lf 104465954168982) (lf 104465954168982)) (node (lf 8120901657) (lf 7748371176069194350600) (lf 8120901657) (lf 8120901657)) (node (lf 9445881521099734106334) (lf 1107975676205760532) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 46731190542357) (lf 9371873817837565493278) (lf 130849266565162) (lf 46731190542357)) (node (lf 4228243487) (lf 1157533966891794468) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 8781289767206029213708) (lf 6376054815) (lf 6376054815)) (node (lf 3309863) (lf 9224065673668950442006) (lf 3309863) (lf 3309863))) (node (node (lf 87421577519247) (lf 9372080992216517935150) (lf 1108016358136594500) (lf 87421577519247)) (node (lf 181425459003467) (lf 141303619682354) (lf 181425459003467) (lf 181425459003467)) (node (lf 7315497005) (lf 1107962482066341900) (lf 7315497005) (lf 7315497005)) (node (lf 3408225) (lf 7453223280784909303834) (lf 3408225) (lf 3408225))) (node (node (lf 103365905588388) (lf 9371927890719907987540) (lf 103365905588388) (lf 103365905588388)) (node (lf 1728595) (lf 1126030759531855982) (lf 1728595) (lf 1728595)) (node (lf 140204444672215) (lf 1125977980355788814) (lf 140204444672215) (lf 140204444672215)) (node (lf 6862963493724590800912) (lf 90164517224484) (lf 6862963493724590800912) (lf 6862963493724590800912)))) (node (node (node (lf 1155085) (lf 9371783744745506291740) (lf 1098989367538040870) (lf 1155085)) (node (lf 12416639129) (lf 108862456250388) (lf 12416639129) (lf 12416639129)) (node (lf 52232909905995) (lf 909801896485928968) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227907) (lf 111055640805396) (lf 3227907) (lf 3227907))) (node (node (lf 117659959230615) (lf 9297942734051098345516) (lf 135247849619506) (lf 117659959230615)) (node (lf 1564849) (lf 111061479538726) (lf 1564849) (lf 1564849)) (node (lf 761937) (lf 1098955282677137420) (lf 761937) (lf 761937)) (node (lf 3277107) (lf 1071939182068547606) (lf 3277107) (lf 3277107))) (node (node (lf 1351717) (lf 7896134305132256542774) (lf 9224471024023693590598) (lf 1351717)) (node (lf 51132458639373) (lf 141303619682372) (lf 51132458639373) (lf 51132458639373)) (node (lf 140203773485263) (lf 945832894810177548) (lf 140203773485263) (lf 140203773485263)) (node (lf 3408241) (lf 891797393312661530) (lf 3408241) (lf 3408241))) (node (node (lf 130853696299150) (lf 141296371531784) (lf 130853696299150) (lf 130853696299150)) (node (lf 46734814781461) (lf 630578721870413832) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130777) (lf 1125977980355887118) (lf 16712130777) (lf 16712130777)) (node (lf 9372026932528314974224) (lf 1107975676205875236) (lf 9372026932528314974224) (lf 9372026932528314974224)))) (node (node (node (lf 112711552868493) (lf 6862963501421172195358) (lf 108856349179946) (lf 112711552868493)) (node (lf 67624193450011) (lf 141297311055894) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003676356819) (lf 1071931485487398920) (lf 138003676356819) (lf 138003676356819)) (node (lf 3244301) (lf 108856349327380) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 9371927868729675431980) (lf 130849266565170) (lf 50031738724379)) (node (lf 5704851525) (lf 111061479538730) (lf 5704851525) (lf 5704851525)) (node (lf 2105553) (lf 7305604284502109274124) (lf 2105553) (lf 2105553)) (node (lf 3211591) (lf 1071939182068645910) (lf 3211591) (lf 3211591))) (node (node (lf 1324087980348211239) (lf 9371864826031473524794) (lf 9076870056433054236754) (lf 1324087980348211239)) (node (lf 61028197523471) (lf 945866983227408458) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662547) (lf 78069889138702) (lf 16443662547) (lf 16443662547)) (node (lf 3539321) (lf 945840589646626842) (lf 3539321) (lf 3539321))) (node (node (lf 16174686381) (lf 76970377617420) (lf 16174686381) (lf 16174686381)) (node (lf 65426781003799) (lf 9224011622776840503304) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372081034555501134042) (lf 9076707889463073259534) (lf 9372081034555501134042) (lf 9372081034555501134042)) (node (lf 7896044216647034552344) (lf 9224263839749136498724) (lf 7896044216647034552344) (lf 7896044216647034552344))))) (node (node (node (node (lf 2483200005) (lf 9297870667660967264284) (lf 7248101414) (lf 2483200005)) (node (lf 1098981675520925860) (lf 693632410155433998) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9076798002144061571222) (lf 6051225685288554807304) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827243729007) (lf 84665750994964) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 44533509398537) (lf 8043618172535514284062) (lf 1126008766681628714) (lf 44533509398537)) (node (lf 8389107757) (lf 1157555956453589018) (lf 8389107757) (lf 8389107757)) (node (lf 14832853205) (lf 9224470989938833129480) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 1108016358136594452) (lf 3244315) (lf 3244315))) (node (node (lf 8117414157133615939724) (lf 8855364992568851546158) (lf 1107996566926999620) (lf 8117414157133615939724)) (node (lf 44535120437257) (lf 115454224252961) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846282987) (lf 76969169731596) (lf 16846282987) (lf 16846282987)) (node (lf 3375445) (lf 8781596017478249103382) (lf 3375445) (lf 3375445))) (node (node (lf 163831125213227) (lf 9150666036628746534988) (lf 163831125213227) (lf 163831125213227)) (node (lf 7583965263) (lf 130850541650028) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982863540) (lf 738668411462385678) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 5829873768000938803216) (lf 90162772361252) (lf 5829873768000938803216) (lf 5829873768000938803216)))) (node (node (node (lf 110512261243017) (lf 6863008536317934354460) (lf 130849266237478) (lf 110512261243017)) (node (lf 1107989974287310998) (lf 1157555955648282638) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14564384921) (lf 9224110701968642834440) (lf 14564384921) (lf 14564384921)) (node (lf 2105473) (lf 4563714068) (lf 2105473) (lf 2105473))) (node (node (lf 10182981046451145187332) (lf 9150566932148176764958) (lf 1099009158747635754) (lf 10182981046451145187332)) (node (lf 17114325179) (lf 141298250907684) (lf 17114325179) (lf 17114325179)) (node (lf 14967070935) (lf 675616911396077580) (lf 14967070935) (lf 14967070935)) (node (lf 3506473) (lf 738672806824542230) (lf 3506473) (lf 3506473))) (node (node (lf 8191210140627843104918) (lf 9371864822732938641460) (lf 1126035154961088580) (lf 8191210140627843104918)) (node (lf 13893214411) (lf 141300532297796) (lf 13893214411) (lf 13893214411)) (node (lf 69826572574799) (lf 945832893065232396) (lf 69826572574799) (lf 69826572574799)) (node (lf 3514795) (lf 9076536759274302636058) (lf 3514795) (lf 3514795))) (node (node (lf 846773498580074636) (lf 9372026973210245202010) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 185823505580115) (lf 1157560360539963508) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204310192311) (lf 909805195020812302) (lf 140204310192311) (lf 140204310192311)) (node (lf 7527055287578597376016) (lf 90167201579044) (lf 7527055287578597376016) (lf 7527055287578597376016)))) (node (node (node (lf 24740957888517) (lf 9371864809538799108124) (lf 1098993765584617510) (lf 24740957888517)) (node (lf 16711622837) (lf 134151224066068) (lf 16711622837) (lf 16711622837)) (node (lf 67626341195803) (lf 1098953083654062088) (lf 67626341195803) (lf 67626341195803)) (node (lf 3318163) (lf 134148203560980) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 7527109346167288709164) (lf 108858899480626) (lf 13745439023113)) (node (lf 1548465) (lf 141303216980006) (lf 1548465) (lf 1548465)) (node (lf 106390194915959185433296928) (lf 675616914483101708) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359031) (lf 82466727870486) (lf 3359031) (lf 3359031))) (node (node (lf 2751766533) (lf 9371900852629469298742) (lf 1107996566927278154) (lf 2751766533)) (node (lf 121509793849485) (lf 137449758998596) (lf 121509793849485) (lf 121509793849485)) (node (lf 1144046262788374702) (lf 1071933684510982156) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3506545) (lf 1098962979258712090) (lf 3506545) (lf 3506545))) (node (node (lf 3288719405) (lf 1157503178955145228) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400518164) (lf 639585915219591176) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827377979483) (lf 78072573886478) (lf 69827377979483) (lf 69827377979483)) (node (lf 6862891440528599253016) (lf 945846087204765732) (lf 6862891440528599253016) (lf 6862891440528599253016)))) (node (node (node (lf 25840603766799) (lf 6715398556030482104350) (lf 130849266090026) (lf 25840603766799)) (node (lf 67623924883483) (lf 1071945232067444758) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003407855771) (lf 891787500258377736) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293455) (lf 130849266237460) (lf 3293455) (lf 3293455))) (node (node (lf 1270064576834273307) (lf 9372080991117006307372) (lf 1099009158747635762) (lf 1270064576834273307)) (node (lf 46734412128261) (lf 10805411882) (lf 46734412128261) (lf 46734412128261)) (node (lf 1982698) (lf 738667307253137420) (lf 1982698) (lf 1982698)) (node (lf 3342663) (lf 945838390623371286) (lf 3342663) (lf 3342663))) (node (node (lf 1384489) (lf 9371873833230728282170) (lf 1099009158747635820) (lf 1384489)) (node (lf 114912858267791) (lf 1071967772794011722) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007157) (lf 6051207674188580175886) (lf 2007157) (lf 2007157)) (node (lf 3277179) (lf 1107970178647883802) (lf 3277179) (lf 3277179))) (node (node (lf 1378133375436881971) (lf 945832893064945676) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 103367511432038389123694614) (lf 74770146295816) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9298289549712696230074) (lf 1071934784022609934) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 9298275989428408090648) (lf 9076707901557701165092) (lf 9298275989428408090648) (lf 9298275989428408090648))))) (node (node (node (node (lf 1122313) (lf 6862963500321660567580) (lf 137447141097510) (lf 1122313)) (node (lf 31339772796967) (lf 141296773939214) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401685) (lf 8781343808202534502408) (lf 5973401685) (lf 5973401685)) (node (lf 115457138711704186634616894) (lf 90162503909396) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 82209907429036952849055752) (lf 9371783745845017919518) (lf 1098989367538040874) (lf 82209907429036952849055752)) (node (lf 16980091061) (lf 1157562553523453978) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 6051171644292049518604) (lf 16980353229) (lf 16980353229)) (node (lf 3391773) (lf 1126035154961088532) (lf 3391773) (lf 3391773))) (node (node (lf 34636696870935) (lf 9150548926545760272430) (lf 1098993765584617540) (lf 34636696870935)) (node (lf 114912455614601) (lf 7248166945) (lf 114912455614601) (lf 114912455614601)) (node (lf 8389533805) (lf 1107962482066276364) (lf 8389533805) (lf 8389533805)) (node (lf 3424599) (lf 1125982378402873366) (lf 3424599) (lf 3424599))) (node (node (lf 24741897609229) (lf 9372081008709192351820) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416017) (lf 135247849947169) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511255) (lf 78068681326606) (lf 69827109511255) (lf 69827109511255)) (node (lf 8043483056850111528976) (lf 909817289648685092) (lf 8043483056850111528976) (lf 8043483056850111528976)))) (node (node (node (lf 109962438312073) (lf 7527109337371195686940) (lf 909835981346619430) (lf 109962438312073)) (node (lf 3825655833) (lf 1157562552718147598) (lf 3825655833) (lf 3825655833)) (node (lf 16711885001) (lf 909801896485896200) (lf 16711885001) (lf 16711885001)) (node (lf 1056881) (lf 7248068628) (lf 1056881) (lf 1056881))) (node (node (lf 30238650343447) (lf 9298275992726942973982) (lf 1126034055449444394) (lf 30238650343447)) (node (lf 17114325167) (lf 10804936742) (lf 17114325167) (lf 17114325167)) (node (lf 14967038159) (lf 76968632680460) (lf 14967038159) (lf 14967038159)) (node (lf 3260715) (lf 9002749780780306956310) (lf 3260715) (lf 3260715))) (node (node (lf 270367) (lf 8855274924974350483510) (lf 9224281872839343685702) (lf 270367)) (node (lf 1053962173398221003) (lf 141301337702468) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1648386740367253550) (lf 1107962482066489356) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3539301) (lf 84666959052826) (lf 3539301) (lf 3539301))) (node (node (lf 25841409253391) (lf 88520216551438) (lf 25841409253391) (lf 25841409253391)) (node (lf 119861130461395) (lf 5534653800828964536328) (lf 119861130461395) (lf 119861130461395)) (node (lf 1144050111280234678) (lf 1107963581577904142) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 6863008529720864587792) (lf 1125990074983727140) (lf 6863008529720864587792) (lf 6863008529720864587792)))) (node (node (node (lf 9887797121271134789636) (lf 8855419025868775440412) (lf 137447141638182) (lf 9887797121271134789636)) (node (lf 1531963) (lf 137447611514900) (lf 1531963) (lf 1531963)) (node (lf 67626072629275) (lf 945830694041829384) (lf 67626072629275) (lf 67626072629275)) (node (lf 3449251) (lf 108856349179924) (lf 3449251) (lf 3449251))) (node (node (lf 84628054252200188107194376) (lf 8855355984270085161004) (lf 1098989367538040882) (lf 84628054252200188107194376)) (node (lf 1515681) (lf 141304022384678) (lf 1515681) (lf 1515681)) (node (lf 2105567) (lf 8781325796003048243212) (lf 2105567) (lf 2105567)) (node (lf 3408193) (lf 945838390623158294) (lf 3408193) (lf 3408193))) (node (node (lf 10773132750418941878276) (lf 9298276005921082507318) (lf 9076897073632771997770) (lf 10773132750418941878276)) (node (lf 120960239378572) (lf 1157540566243360838) (lf 120960239378572) (lf 120960239378572)) (node (lf 1974385) (lf 9003083041655174840332) (lf 1974385) (lf 1974385)) (node (lf 3277175) (lf 891797393312727066) (lf 3277175) (lf 3277175))) (node (node (lf 3288702993) (lf 1157507577001721868) (lf 3288702993) (lf 3288702993)) (node (lf 120960776315090) (lf 639585916695986184) (lf 120960776315090) (lf 120960776315090)) (node (lf 1702429936701104218) (lf 1125977980356034574) (lf 1702429936701104218) (lf 1702429936701104218)) (node (lf 6862963498122637312024) (lf 1107975676206022692) (lf 6862963498122637312024) (lf 6862963498122637312024)))) (node (node (node (lf 1215997190170869775) (lf 8855220868584682405918) (lf 111055641018410) (lf 1215997190170869775)) (node (lf 137451705696443) (lf 1157560354231730198) (lf 137451705696443) (lf 137451705696443)) (node (lf 9224371956933029675162) (lf 9002920909869565952008) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490065) (lf 909835981346619412) (lf 3490065) (lf 3490065))) (node (node (lf 12550643867) (lf 8855256906177794457646) (lf 1126035154961088562) (lf 12550643867)) (node (lf 1630279) (lf 134151224066090) (lf 1630279) (lf 1630279)) (node (lf 958533) (lf 7305649320498383061004) (lf 958533) (lf 958533)) (node (lf 3260747) (lf 1107967979624628246) (lf 3260747) (lf 3260747))) (node (node (lf 10920724719606218145828) (lf 9150566947541339553850) (lf 1126034055449444460) (lf 10920724719606218145828)) (node (lf 131405532717199) (lf 1157560357721391178) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121131093) (lf 9224047654872394416142) (lf 8121131093) (lf 8121131093)) (node (lf 3391869) (lf 909811794372542490) (lf 3391869) (lf 3391869))) (node (node (lf 1482805) (lf 88520082161676) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 74774038609928) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732019293) (lf 9003083042754686468110) (lf 68727732019293) (lf 68727732019293)) (node (lf 6420178592157042720796) (lf 1071946878650515492) (lf 6420178592157042720796) (lf 6420178592157042720796)))))) (node (node (node (node (node (lf 872488965) (lf 7526983236581629083676) (lf 9076870031144286797860) (lf 872488965)) (node (lf 64324987412501) (lf 1157560353560641548) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164807) (lf 675614713715015688) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 82466727706644) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13892837519) (lf 8043600158137004769310) (lf 135247849619498) (lf 13892837519)) (node (lf 4094124085) (lf 88521021358106) (lf 4094124085) (lf 4094124085)) (node (lf 6241869901) (lf 1071931485487726600) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 115455969345556) (lf 3277079) (lf 3277079))) (node (node (lf 33537051025429) (lf 8043618181331607306286) (lf 1098987168514752580) (lf 33537051025429)) (node (lf 118211393167559) (lf 4563812385) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712081577) (lf 9224110704167666089996) (lf 16712081577) (lf 16712081577)) (node (lf 3457359) (lf 9224263832052555104278) (lf 3457359) (lf 3457359))) (node (node (lf 12416524453) (lf 9372062984415078187066) (lf 12416524453) (lf 12416524453)) (node (lf 8191291231262545068174) (lf 1157555960211685458) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664576213) (lf 738668406764765198) (lf 139104664576213) (lf 139104664576213)) (node (lf 3539325) (lf 1125984577426128922) (lf 3539325) (lf 3539325)))) (node (node (node (lf 40134926082057) (lf 6862972507520915324956) (lf 134148203626534) (lf 40134926082057)) (node (lf 65424633159703) (lf 891801246435426318) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385241) (lf 738665109035188232) (lf 5973385241) (lf 5973385241)) (node (lf 140204578824415) (lf 909817289648668692) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 7674638256168252833928) (lf 9371864810638310735902) (lf 1098993765584617514) (lf 7674638256168252833928)) (node (lf 8523341883) (lf 90164517175329) (lf 8523341883) (lf 8523341883)) (node (lf 6376087583) (lf 7453124193896525578252) (lf 6376087583) (lf 6376087583)) (node (lf 3211559) (lf 693636813235109910) (lf 3211559) (lf 3211559))) (node (node (lf 34636696838159) (lf 9372026949020989390894) (lf 135247849947204) (lf 34636696838159)) (node (lf 1663051) (lf 134148203626529) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 76973062111244) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539291) (lf 738675004102967322) (lf 3539291) (lf 3539291))) (node (node (lf 90673421238059478307602444) (lf 9372062995410194464846) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027432137) (lf 1099009161767583854) (lf 14027432137) (lf 14027432137)) (node (lf 1684412239320891446) (lf 1071934784022036494) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 8043492064049366286352) (lf 1107975676205776932) (lf 8043492064049366286352) (lf 8043492064049366286352)))) (node (node (node (lf 1269903) (lf 8855274910680699322396) (lf 1126008766681628710) (lf 1269903)) (node (lf 8120639529) (lf 10804936724) (lf 8120639529) (lf 8120639529)) (node (lf 67626206978131) (lf 1125974681820905480) (lf 67626206978131) (lf 67626206978131)) (node (lf 3162371) (lf 3355787284) (lf 3162371) (lf 3162371))) (node (node (lf 1252047979033116695) (lf 7527055302971760164908) (lf 7248314418) (lf 1252047979033116695)) (node (lf 96718788214909369626001440) (lf 17247535142) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778329) (lf 945832893064839180) (lf 778329) (lf 778329)) (node (lf 3522863) (lf 82467935797270) (lf 3522863) (lf 3522863))) (node (node (lf 1319069) (lf 9150503894947532996662) (lf 1126008766681940038) (lf 1319069)) (node (lf 42336231399437) (lf 141303216980036) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735759) (lf 909804097791148044) (lf 140203907735759) (lf 140203907735759)) (node (lf 3309935) (lf 1125984577425555482) (lf 3309935) (lf 3309935))) (node (node (lf 91277957943850287122137102) (lf 141296371138568) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933972369429) (lf 630578719186059272) (lf 48933972369429) (lf 48933972369429)) (node (lf 13872528070710259286072) (lf 1071934784022134798) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 7600977371862391160848) (lf 90167201644580) (lf 7600977371862391160848) (lf 7600977371862391160848)))) (node (node (node (lf 13758734477) (lf 9372080982320913285148) (lf 1126034055449444390) (lf 13758734477)) (node (lf 67624193450035) (lf 88520752775190) (lf 67624193450035) (lf 67624193450035)) (node (lf 121510733439131) (lf 909801896486141960) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178761) (lf 134148203626516) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 9371873825534146887724) (lf 1098993765584617522) (lf 1269787)) (node (lf 9445588753034933305504) (lf 17247535146) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777873) (lf 693631311247785996) (lf 1777873) (lf 1777873)) (node (lf 3547567) (lf 82467935895574) (lf 3547567) (lf 3547567))) (node (node (lf 12081004709) (lf 8043699252721969889338) (lf 1108000964973789266) (lf 12081004709)) (node (lf 61028197556295) (lf 1107994368642302022) (lf 61028197556295) (lf 61028197556295)) (node (lf 1153054011731607728) (lf 738668406630416398) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3449251) (lf 1125984577425653786) (lf 3449251) (lf 3449251))) (node (node (lf 11879702701) (lf 88520081621004) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470535) (lf 639585921125171208) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204713140459) (lf 9224263827654508593166) (lf 140204713140459) (lf 140204713140459)) (node (lf 9371765728147973521432) (lf 8781541981979301953572) (lf 9371765728147973521432) (lf 9371765728147973521432))))) (node (node (node (node (lf 1409392645) (lf 8043492070646436053020) (lf 4563746854) (lf 1409392645)) (node (lf 134702591025317) (lf 88520215658510) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 675614718144200712) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609606779068) (lf 738675003700232212) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 9346855575561) (lf 7600896314765679738910) (lf 108858899480618) (lf 9346855575561)) (node (lf 4094074909) (lf 88521021685786) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 9003083039456151584776) (lf 6241820701) (lf 6241820701)) (node (lf 3473689) (lf 134148204101652) (lf 3473689) (lf 3473689))) (node (node (lf 85837127663781805736280076) (lf 7600977388355065577518) (lf 111057922768964) (lf 85837127663781805736280076)) (node (lf 14362984647) (lf 108862456250418) (lf 14362984647) (lf 14362984647)) (node (lf 16644964520) (lf 76973062012940) (lf 16644964520) (lf 16644964520)) (node (lf 3277139) (lf 9076707893861119770646) (lf 3277139) (lf 3277139))) (node (node (lf 32438747504683) (lf 8855419052257054507084) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092016033906830) (lf 1157562557281550418) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641074869) (lf 7305649321597894688782) (lf 136905641074869) (lf 136905641074869)) (node (lf 3473791) (lf 9076897047244492931098) (lf 3473791) (lf 3473791)))) (node (node (node (lf 9740205152083657170948) (lf 9371729701549977747484) (lf 111055641018406) (lf 9740205152083657170948)) (node (lf 135252682408119) (lf 88520216379406) (lf 135252682408119) (lf 135252682408119)) (node (lf 14564384981) (lf 738665112927502344) (lf 14564384981) (lf 14564384981)) (node (lf 9445881521099733975230) (lf 1125990074983677972) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 46732801155093) (lf 8043735266125826129950) (lf 134148204101674) (lf 46732801155093)) (node (lf 8523341871) (lf 909817289648668705) (lf 8523341871) (lf 8523341871)) (node (lf 8523604047) (lf 9002650696090946486284) (lf 8523604047) (lf 8523604047)) (node (lf 3326247) (lf 738672804811276310) (lf 3326247) (lf 3326247))) (node (node (lf 122606218043535) (lf 7822257255745224917044) (lf 1126030756914511940) (lf 122606218043535)) (node (lf 181425459019851) (lf 141303753916466) (lf 181425459019851) (lf 181425459019851)) (node (lf 68726792233005) (lf 1125976880844259340) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440993) (lf 7748371185964799000602) (lf 3440993) (lf 3440993))) (node (node (lf 96768634421388) (lf 9372081013107238862932) (lf 96768634421388) (lf 96768634421388)) (node (lf 50033618231379) (lf 1157562559160598638) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204444672183) (lf 78068681359374) (lf 140204444672183) (lf 140204444672183)) (node (lf 7527046280379342618640) (lf 891802890870800420) (lf 7527046280379342618640) (lf 7527046280379342618640)))) (node (node (node (lf 24740957921293) (lf 8043681221830785957916) (lf 1107996566926999590) (lf 24740957921293)) (node (lf 16711622839) (lf 111061479538708) (lf 16711622839) (lf 16711622839)) (node (lf 67626341195859) (lf 945830694041763848) (lf 67626341195859) (lf 67626341195859)) (node (lf 3260675) (lf 115454224187412) (lf 3260675) (lf 3260675))) (node (node (lf 963870386419859607) (lf 9371729710346070769708) (lf 137447141310514) (lf 963870386419859607)) (node (lf 1564833) (lf 141301337702438) (lf 1564833) (lf 1564833)) (node (lf 729169) (lf 1107962482066096140) (lf 729169) (lf 729169)) (node (lf 3309875) (lf 1098960780235423766) (lf 3309875) (lf 3309875))) (node (node (lf 29140078370853) (lf 9150512902146787754038) (lf 945866979670638666) (lf 29140078370853)) (node (lf 59928551661581) (lf 135247849619489) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407411798191) (lf 8781596011980690964492) (lf 131407411798191) (lf 131407411798191)) (node (lf 3441009) (lf 945840589646413850) (lf 3441009) (lf 3441009))) (node (node (lf 1071961176731410574) (lf 141296371859464) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 64327135158293) (lf 8781280757807751200776) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130745) (lf 891790796243107854) (lf 16712130745) (lf 16712130745)) (node (lf 9298275985030361579536) (lf 1125990074983792676) (lf 9298275985030361579536) (lf 9298275985030361579536)))) (node (node (node (lf 112711552966797) (lf 7527046288075924013086) (lf 111055640870954) (lf 112711552966797)) (node (lf 32439015923739) (lf 909815645481811990) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066907) (lf 1107960283043233800) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293453) (lf 111055641018388) (lf 3293453) (lf 3293453))) (node (node (lf 50031738740763) (lf 9150666019036560490540) (lf 134148204101682) (lf 50031738740763)) (node (lf 46734143692805) (lf 115457378631722) (lf 46734143692805) (lf 46734143692805)) (node (lf 1712289) (lf 693631315676971020) (lf 1712289) (lf 1712289)) (node (lf 3227975) (lf 1125982378402398230) (lf 3227975) (lf 3227975))) (node (node (lf 161631296618535) (lf 8043708259921224646714) (lf 9224444009022999085138) (lf 161631296618535)) (node (lf 100949364644900102929465358) (lf 111061479817290) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846348531) (lf 891790796242714638) (lf 16846348531) (lf 16846348531)) (node (lf 3187075) (lf 84669643653146) (lf 3187075) (lf 3187075))) (node (node (lf 16174686377) (lf 88520081833996) (lf 16174686377) (lf 16174686377)) (node (lf 65426780905495) (lf 675614712372822024) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372081034555501134010) (lf 945833994321805326) (lf 9372081034555501134010) (lf 9372081034555501134010)) (node (lf 8043618169236979400728) (lf 7748542328248197529636) (lf 8043618169236979400728) (lf 8043618169236979400728))))) (node (node (node (node (lf 4630683653) (lf 9371657643955939688476) (lf 130849266024486) (lf 4630683653)) (node (lf 134153036562613) (lf 725164211931660302) (lf 134153036562613) (lf 134153036562613)) (node (lf 9076770979996205891734) (lf 693629111956094984) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827243728991) (lf 84666958954516) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 82209907356971112272592904) (lf 8855274911780210950174) (lf 945866977925742634) (lf 82209907356971112272592904)) (node (lf 8389107741) (lf 1098966830100152346) (lf 8389107741) (lf 8389107741)) (node (lf 14832853197) (lf 9224479997138087886856) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 1126030756914511892) (lf 3277083) (lf 3277083))) (node (node (lf 990895282853224588) (lf 9150512897748741242926) (lf 1126010965704917060) (lf 990895282853224588)) (node (lf 48933166948361) (lf 115459526115378) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943819) (lf 76970377691148) (lf 16040943819) (lf 16040943819)) (node (lf 3391829) (lf 1071939182069121046) (lf 3391829) (lf 3391829))) (node (node (lf 163831125229611) (lf 9372026965513663807564) (lf 163831125229611) (lf 163831125229611)) (node (lf 5436465169) (lf 141303216980076) (lf 5436465169) (lf 5436465169)) (node (lf 1117027414004367540) (lf 8781388847497343172622) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 6420169578360718196752) (lf 90163309232164) (lf 6420169578360718196752) (lf 6420169578360718196752)))) (node (node (node (lf 92369178460297) (lf 8043600157037493141532) (lf 134148203773990) (lf 92369178460297)) (node (lf 135252682399894) (lf 1098966829294845966) (lf 135252682399894) (lf 135252682399894)) (node (lf 14564368585) (lf 74769609572360) (lf 14564368585) (lf 14564368585)) (node (lf 1056895) (lf 108856349081620) (lf 1056895) (lf 1056895))) (node (node (lf 10182981059645284720644) (lf 9298140884738121613342) (lf 1108016358136594474) (lf 10182981059645284720644)) (node (lf 12819292335) (lf 1125990074983677985) (lf 12819292335) (lf 12819292335)) (node (lf 14967070927) (lf 693631310173995020) (lf 14967070927) (lf 14967070927)) (node (lf 3522857) (lf 7453223278585886048278) (lf 3522857) (lf 3522857))) (node (node (lf 8191210140627843104910) (lf 9372080995515052818484) (lf 7748542346939895201862) (lf 8191210140627843104910)) (node (lf 14698520779) (lf 111061479538756) (lf 14698520779) (lf 14698520779)) (node (lf 69826572574767) (lf 76973062258700) (lf 69826572574767) (lf 69826572574767)) (node (lf 3539297) (lf 9224110711864247484442) (lf 3539297) (lf 3539297))) (node (node (lf 1433647) (lf 9298276037806919712880) (lf 1433647) (lf 1433647)) (node (lf 185823505596499) (lf 1126035157578367094) (lf 185823505596499) (lf 185823505596499)) (node (lf 1144050661371822294) (lf 945833992576647182) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 7600842263873569800208) (lf 1071946878649974820) (lf 7600842263873569800208) (lf 7600842263873569800208)))) (node (node (node (lf 42334217805837) (lf 8043708243428550230044) (lf 130849266565158) (lf 42334217805837)) (node (lf 12416524441) (lf 141303619682324) (lf 12416524441) (lf 12416524441)) (node (lf 67626072694859) (lf 1125974681820938248) (lf 67626072694859) (lf 67626072694859)) (node (lf 3326211) (lf 135247849406484) (lf 3326211) (lf 3326211))) (node (node (lf 84626873552489231146975240) (lf 8043618180232095678508) (lf 1126008766681628722) (lf 84626873552489231146975240)) (node (lf 1548449) (lf 141303619682342) (lf 1548449) (lf 1548449)) (node (lf 1827037) (lf 7453160222693544607756) (lf 1827037) (lf 1827037)) (node (lf 3522871) (lf 82467935830038) (lf 3522871) (lf 3522871))) (node (node (lf 3557138469) (lf 9150566945342316298294) (lf 1126010965705195594) (lf 3557138469)) (node (lf 120960239378634) (lf 141304022384708) (lf 120960239378634) (lf 120960239378634)) (node (lf 1080995317913600174) (lf 1098955282677858316) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3539313) (lf 1107970178647670810) (lf 3539313) (lf 3539313))) (node (node (lf 3288719377) (lf 88520081440780) (lf 3288719377) (lf 3288719377)) (node (lf 134704738771155) (lf 5682236760618164142088) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827377979451) (lf 1071934784022282254) (lf 69827377979451) (lf 69827377979451)) (node (lf 8043483061248158040088) (lf 90167201792036) (lf 8043483061248158040088) (lf 8043483061248158040088)))) (node (node (node (lf 43432789811215) (lf 6862972508620426952734) (lf 135247849472042) (lf 43432789811215)) (node (lf 138001394393243) (lf 1157555956185153558) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003407790235) (lf 9076689871766028861448) (lf 138003407790235) (lf 138003407790235)) (node (lf 3408145) (lf 134148203773972) (lf 3408145) (lf 3408145))) (node (node (lf 1270064576834289691) (lf 6863008546213539004462) (lf 1108016358136594482) (lf 1270064576834289691)) (node (lf 5167947781) (lf 17247862826) (lf 5167947781) (lf 5167947781)) (node (lf 958573) (lf 738667307521572876) (lf 958573) (lf 958573)) (node (lf 3457353) (lf 82470620397590) (lf 3457353) (lf 3457353))) (node (node (lf 22542605918217) (lf 8043735281518988918842) (lf 1108016358136594540) (lf 22542605918217)) (node (lf 122609439695047) (lf 1157555959674814538) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389599349) (lf 675618011981463566) (lf 8389599349) (lf 8389599349)) (node (lf 3309947) (lf 1125984577425801242) (lf 3309947) (lf 3309947))) (node (node (lf 168228903354419) (lf 945844441829752844) (lf 168228903354419) (lf 168228903354419)) (node (lf 119311441748167) (lf 74771354255368) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372076526007534436538) (lf 1098956382189486094) (lf 9372076526007534436538) (lf 9372076526007534436538)) (node (lf 9372080980121890029592) (lf 9224281854147646013476) (lf 9372080980121890029592) (lf 9372080980121890029592))))) (node (node (node (node (lf 13745036271621) (lf 7527046286976412385308) (lf 4563812390) (lf 13745036271621)) (node (lf 34638307680295) (lf 88520215838734) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401673) (lf 9076491713382424199176) (lf 5973401673) (lf 5973401673)) (node (lf 115457138711704186097745982) (lf 90162772344852) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 79724190736521) (lf 8043681222930297585694) (lf 1107996566926999594) (lf 79724190736521)) (node (lf 16980091053) (lf 141298250334244) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 639588115719241740) (lf 14832738461) (lf 14832738461)) (node (lf 3359007) (lf 693636808537489430) (lf 3359007) (lf 3359007))) (node (node (lf 52228882915351) (lf 9371909855430677545006) (lf 1108000964973576260) (lf 52228882915351)) (node (lf 14564270279) (lf 10805411890) (lf 14564270279) (lf 14564270279)) (node (lf 7584194637) (lf 1125976880844193804) (lf 7584194637) (lf 7584194637)) (node (lf 3473751) (lf 9003083047152732979222) (lf 3473751) (lf 3473751))) (node (node (lf 59926403964965) (lf 9150548944137946316878) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583965201) (lf 135248588226668) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511223) (lf 78069889286158) (lf 69827109511223) (lf 69827109511223)) (node (lf 9371648630159615164432) (lf 945846087204519972) (lf 9371648630159615164432) (lf 9371648630159615164432)))) (node (node (node (lf 900812294652559497) (lf 7600896313666168111132) (lf 108858899480614) (lf 900812294652559497)) (node (lf 3825639465) (lf 88521021014036) (lf 3825639465) (lf 3825639465)) (node (lf 14564270233) (lf 74774038757384) (lf 14564270233) (lf 14564270233)) (node (lf 2105599) (lf 130849265991700) (lf 2105599) (lf 2105599))) (node (node (lf 47830836387863) (lf 9372080983420424912926) (lf 1126035154961088554) (lf 47830836387863)) (node (lf 17114325151) (lf 17247387686) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 76969169551372) (lf 17114587351) (lf 17114587351)) (node (lf 3309867) (lf 9076536757075279380502) (lf 3309867) (lf 3309867))) (node (node (lf 270365) (lf 9297996782744185028662) (lf 945864780647383110) (lf 270365)) (node (lf 1679437) (lf 7248314401) (lf 1679437) (lf 1679437)) (node (lf 1648379043718479918) (lf 1125976880844406796) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3342701) (lf 84669643407386) (lf 3342701) (lf 3342701))) (node (node (lf 61026049810471) (lf 10805583892) (lf 61026049810471) (lf 61026049810471)) (node (lf 133055269994707) (lf 5682227753418909384712) (lf 133055269994707) (lf 133055269994707)) (node (lf 2039929) (lf 1125977980355821582) (lf 2039929) (lf 2039929)) (node (lf 9371765723749927010320) (lf 90164517290020) (lf 9371765723749927010320) (lf 9371765723749927010320)))) (node (node (node (lf 11611021453) (lf 9150566931048665137180) (lf 1099009158747635750) (lf 11611021453)) (node (lf 33539064487979) (lf 88520752676886) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608357357961242) (lf 74774038855688) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3482023) (lf 111055640870932) (lf 3482023) (lf 3482023))) (node (node (lf 119307280507017) (lf 9150503889449974857772) (lf 1107996566926999602) (lf 119307280507017)) (node (lf 2105529) (lf 10804936746) (lf 2105529) (lf 2105529)) (node (lf 1826977) (lf 9076473701182937939980) (lf 1826977) (lf 1826977)) (node (lf 3440961) (lf 82470620184598) (lf 3440961) (lf 3440961))) (node (node (lf 99517413531813) (lf 9372062982216054931510) (lf 9224471026222716846154) (lf 99517413531813)) (node (lf 1695823) (lf 108862456561734) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242032) (lf 9224443970540092112908) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3309943) (lf 945840589646479386) (lf 3309943) (lf 3309943))) (node (node (lf 7583703085) (lf 725164211797442572) (lf 7583703085) (lf 7583703085)) (node (lf 134155184308437) (lf 639585917232857096) (lf 134155184308437) (lf 134155184308437)) (node (lf 1702429936701104186) (lf 7453376396575170412558) (lf 1702429936701104186) (lf 1702429936701104186)) (node (lf 7527046284777389129752) (lf 1125990074983940132) (lf 7527046284777389129752) (lf 7527046284777389129752)))) (node (node (node (lf 1216014782356914191) (lf 9297942726354516951070) (lf 115454224400426) (lf 1216014782356914191)) (node (lf 1126004373065261210) (lf 1125988427595989014) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224371956933029609626) (lf 9224281838754483224584) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522833) (lf 108858899480596) (lf 3522833) (lf 3522833))) (node (node (lf 14698127515) (lf 9150404811357684154414) (lf 909835981346619460) (lf 14698127515)) (node (lf 47834058006599) (lf 141303619682346) (lf 47834058006599) (lf 47834058006599)) (node (lf 958501) (lf 7453223273088327909388) (lf 958501) (lf 958501)) (node (lf 3293515) (lf 1125982378402545686) (lf 3293515) (lf 3293515))) (node (node (lf 10920724719606218129416) (lf 9298140900131284402234) (lf 1126035154961088620) (lf 10920724719606218129416)) (node (lf 131406606491847) (lf 1126010968322555978) (lf 131406606491847) (lf 131406606491847)) (node (lf 66528305913909) (lf 6051225688587089690638) (lf 66528305913909) (lf 66528305913909)) (node (lf 3416479) (lf 945840591391571994) (lf 3416479) (lf 3416479))) (node (node (lf 31339638579221) (lf 141296640294924) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415255) (lf 1071931485487005704) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727732019261) (lf 9076870019049658892302) (lf 68727732019261) (lf 68727732019261)) (node (lf 6641539521041959993372) (lf 1098968476817391652) (lf 6641539521041959993372) (lf 6641539521041959993372)))))) (node (node (node (node (node (lf 1409359877) (lf 7600770212876601507868) (lf 9224443983734231646244) (lf 1409359877)) (node (lf 64324987297813) (lf 1125988426924900364) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 675614714251886600) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792886373586534460) (lf 82467935666196) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 13892968591) (lf 9371765731446508404766) (lf 137447141310506) (lf 13892968591)) (node (lf 4094124077) (lf 1157533966220705818) (lf 4094124077) (lf 4094124077)) (node (lf 8389369947) (lf 1098953083654602760) (lf 8389369947) (lf 8389369947)) (node (lf 3326231) (lf 1108000964973576212) (lf 3326231) (lf 3326231))) (node (node (lf 51129237069845) (lf 8855274920576303972398) (lf 1107994367903711300) (lf 51129237069845)) (node (lf 117661570236615) (lf 10805084210) (lf 117661570236615) (lf 117661570236615)) (node (lf 16174882985) (lf 76968632827916) (lf 16174882985) (lf 16174882985)) (node (lf 3539279) (lf 909809595349286934) (lf 3539279) (lf 3539279))) (node (node (lf 11342749833) (lf 9372081006510169096264) (lf 11342749833) (lf 11342749833)) (node (lf 8781587041621250719886) (lf 1098993768604794962) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 139104664576181) (lf 738668407033200654) (lf 139104664576181) (lf 139104664576181)) (node (lf 3359103) (lf 9003083049351756234778) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9740061028098951421956) (lf 7527055294175667142684) (lf 135247849472038) (lf 9740061028098951421956)) (node (lf 93696104730989123407855638) (lf 1157533965415399438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901705) (lf 738665110243147784) (lf 8120901705) (lf 8120901705)) (node (lf 140204578824383) (lf 945846087204503572) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 15944596496389) (lf 8043708244528061857822) (lf 1108000964973576234) (lf 15944596496389)) (node (lf 4228309023) (lf 90168611078180) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 7748272099076415275020) (lf 6376054863) (lf 6376054863)) (node (lf 3227943) (lf 8781343815899115896854) (lf 3227943) (lf 3227943))) (node (node (lf 86441664369572614550798358) (lf 9298276001523035996206) (lf 137447141638212) (lf 86441664369572614550798358)) (node (lf 50033081294923) (lf 134151224066098) (lf 50033081294923) (lf 50033081294923)) (node (lf 8389501005) (lf 1071933684510507020) (lf 8389501005) (lf 8389501005)) (node (lf 3318163) (lf 738675004639838234) (lf 3318163) (lf 3318163))) (node (node (lf 97318390243469) (lf 9372081009808703979598) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948553) (lf 1157559260625666158) (lf 16174948553) (lf 16174948553)) (node (lf 1684415537855774774) (lf 1098956382188912654) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 6346436645261274316816) (lf 1125990074983694372) (lf 6346436645261274316816) (lf 6346436645261274316816)))) (node (node (node (lf 1663119) (lf 9150422815860589019164) (lf 111057922768934) (lf 1663119)) (node (lf 8120639513) (lf 10805084180) (lf 8120639513) (lf 8120639513)) (node (lf 67626206978123) (lf 74770146476040) (lf 67626206978123) (lf 67626206978123)) (node (lf 3195139) (lf 4563746836) (lf 3195139) (lf 3195139))) (node (node (lf 100066162573463) (lf 7600842279266732589100) (lf 130849266237490) (lf 100066162573463)) (node (lf 1564861) (lf 108862456250406) (lf 1564861) (lf 1564861)) (node (lf 778321) (lf 76973061865484) (lf 778321) (lf 778321)) (node (lf 3195187) (lf 909809593067290646) (lf 3195187) (lf 3195187))) (node (node (lf 1319065) (lf 9298077847537477845046) (lf 9224444002425929318470) (lf 1319065)) (node (lf 59928551710733) (lf 134148203773985) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203907735727) (lf 8781559983183671934988) (lf 140203907735727) (lf 140203907735727)) (node (lf 3342703) (lf 84665751126042) (lf 3342703) (lf 3342703))) (node (node (lf 104465417232526) (lf 725162012505718792) (lf 104465417232526) (lf 104465417232526)) (node (lf 51132995624981) (lf 7453115184498247565320) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710125068344) (lf 1098956382189010958) (lf 13872528070710125068344) (lf 13872528070710125068344)) (node (lf 9371864802941729341456) (lf 1071946878650040356) (lf 9371864802941729341456) (lf 9371864802941729341456)))) (node (node (node (lf 95118293082253) (lf 6862945487022662680606) (lf 1126035154961088550) (lf 95118293082253)) (node (lf 34638576050203) (lf 141297310908438) (lf 34638576050203) (lf 34638576050203)) (node (lf 138003542139083) (lf 945830694041976840) (lf 138003542139083) (lf 138003542139083)) (node (lf 3211529) (lf 135247849472020) (lf 3211529) (lf 3211529))) (node (node (lf 32437673631771) (lf 8855419034664868462636) (lf 1108000964973576242) (lf 32437673631771)) (node (lf 5167980613) (lf 108862456250410) (lf 5167980613) (lf 5167980613)) (node (lf 2105561) (lf 693631311784656908) (lf 2105561) (lf 2105561)) (node (lf 3260741) (lf 909809593067388950) (lf 3260741) (lf 3260741))) (node (node (lf 30239724216359) (lf 8855355991966666555450) (lf 1126015363751706706) (lf 30239724216359)) (node (lf 43435743043599) (lf 1157560357452955718) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 78068144308238) (lf 16577896691) (lf 16577896691)) (node (lf 3473785) (lf 891797393312874522) (lf 3473785) (lf 3473785))) (node (node (lf 16174686383) (lf 141296639754252) (lf 16174686383) (lf 16174686383)) (node (lf 65426781003847) (lf 8781289765007005958152) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204578791643) (lf 909805197302775822) (lf 140204578791643) (lf 140204578791643)) (node (lf 7527109335172172431384) (lf 9002902910864219226148) (lf 7527109335172172431384) (lf 7527109335172172431384))))) (node (node (node (node (lf 2483134469) (lf 8855148809891132719132) (lf 108856349114406) (lf 2483134469)) (node (lf 134702859460773) (lf 141296773791758) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061571270) (lf 8781325793804024987656) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153060609204125884) (lf 84664945688596) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 26939175854089) (lf 7822257243650597011486) (lf 1098987168514752554) (lf 26939175854089)) (node (lf 8389107765) (lf 141297579819034) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 9076870015751124008968) (lf 8389369933) (lf 8389369933)) (node (lf 3490073) (lf 135247849947156) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736230924) (lf 8855355985369596788782) (lf 1071967769371164740) (lf 85837127663781805736230924)) (node (lf 1646665) (lf 141300532297778) (lf 1646665) (lf 1646665)) (node (lf 16107765928) (lf 1071933684510408716) (lf 16107765928) (lf 16107765928)) (node (lf 3293523) (lf 9224281846451064619030) (lf 3293523) (lf 3293523))) (node (node (lf 1342104577880981547) (lf 9298140910026889052236) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 5436465229) (lf 130849266565153) (lf 5436465229) (lf 5436465229)) (node (lf 139104664330421) (lf 7453223274187839537166) (lf 139104664330421) (lf 139104664330421)) (node (lf 3506559) (lf 9224470999834437779482) (lf 3506559) (lf 3506559)))) (node (node (node (lf 110511187435657) (lf 6862999529118679597084) (lf 115454224400422) (lf 110511187435657)) (node (lf 1107989974287310998) (lf 141296774512654) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14564384969) (lf 9002749773083725561864) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099197104318) (lf 2818883604) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 46732801187861) (lf 8043744273325080887326) (lf 135247849947178) (lf 46732801187861)) (node (lf 8523341855) (lf 909817293339967524) (lf 8523341855) (lf 8523341855)) (node (lf 6375989279) (lf 9076437672385918910476) (lf 6375989279) (lf 6375989279)) (node (lf 3424553) (lf 738672805079711766) (lf 3424553) (lf 3424553))) (node (node (lf 7010483411371519295630) (lf 8043618184630142189620) (lf 1108019656671526980) (lf 7010483411371519295630)) (node (lf 120410416455883) (lf 137449758998578) (lf 120410416455883) (lf 120410416455883)) (node (lf 13429788193594314162220) (lf 891789696731480076) (lf 13429788193594314162220) (lf 13429788193594314162220)) (node (lf 3473761) (lf 738675008532152346) (lf 3473761) (lf 3473761))) (node (node (lf 103365905588364) (lf 9372081014206750490710) (lf 103365905588364) (lf 103365905588364)) (node (lf 1522266157846528083) (lf 1108019656671526945) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905775308983) (lf 78069889318926) (lf 136905775308983) (lf 136905775308983)) (node (lf 7600833256674315042832) (lf 909817289648717860) (lf 7600833256674315042832) (lf 7600833256674315042832)))) (node (node (node (lf 42333143965709) (lf 8855355975473992138780) (lf 1126010965704917030) (lf 42333143965709)) (node (lf 12416622761) (lf 10805411860) (lf 12416622761) (lf 12416622761)) (node (lf 52232909905947) (lf 74774038790152) (lf 52232909905947) (lf 52232909905947)) (node (lf 3285391) (lf 7248101396) (lf 3285391) (lf 3285391))) (node (node (lf 117659959279767) (lf 7527091331768779194412) (lf 909835981346619442) (lf 117659959279767)) (node (lf 2105535) (lf 17247862822) (lf 2105535) (lf 2105535)) (node (lf 1056857) (lf 1125976880844013580) (lf 1056857) (lf 1056857)) (node (lf 3326259) (lf 1107967979624382486) (lf 3326259) (lf 3326259))) (node (node (lf 3020234789) (lf 9371873831031705026614) (lf 1071967769371443274) (lf 3020234789)) (node (lf 100344827939109294114897932) (lf 135248588226628) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773255855) (lf 9076743917160580661260) (lf 140203773255855) (lf 140203773255855)) (node (lf 3457393) (lf 84669643440154) (lf 3457393) (lf 3457393))) (node (node (lf 1071961176731410574) (lf 1125988426656464904) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 64327135043605) (lf 9076428662987640897544) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445854497302812229816) (lf 909805195021025294) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 9372080975723843518480) (lf 891802890871013412) (lf 9372080975723843518480) (lf 9372080975723843518480)))) (node (node (node (lf 918828892453732493) (lf 8043555122140730982430) (lf 115454224252970) (lf 918828892453732493)) (node (lf 67623924949035) (lf 88520753250326) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407855819) (lf 1125974681821151240) (lf 138003407855819) (lf 138003407855819)) (node (lf 3211535) (lf 115454224400404) (lf 3211535) (lf 3211535))) (node (node (lf 1270046982769180699) (lf 9372026947921477763116) (lf 135247849947186) (lf 1270046982769180699)) (node (lf 4899512325) (lf 141301337702442) (lf 4899512325) (lf 4899512325)) (node (lf 9445732885817342951584) (lf 8781343810401557757964) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3260743) (lf 891795194289618966) (lf 3260743) (lf 3260743))) (node (node (lf 161631833489447) (lf 8855364999165921312826) (lf 9076897078030818508882) (lf 161631833489447)) (node (lf 100949364644900102929432590) (lf 111059332333642) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880275) (lf 78072573493262) (lf 16577880275) (lf 16577880275)) (node (lf 3219847) (lf 1071941381092048922) (lf 3219847) (lf 3219847))) (node (node (lf 16174686353) (lf 141296639967244) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151126) (lf 693629111150739464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372081034555501002938) (lf 9002956941965119864846) (lf 9372081034555501002938) (lf 9372081034555501002938)) (node (lf 9371864807339775852568) (lf 909817291930681380) (lf 9371864807339775852568) (lf 9371864807339775852568))))) (node (node (node (node (lf 4630814725) (lf 6862945485923151052828) (lf 134148203560998) (lf 4630814725)) (node (lf 1098981675520925860) (lf 693632416597884942) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9076798002144061472918) (lf 693629113969360904) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975227999) (lf 84669643309076) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 82209907429036952849072140) (lf 9150422816960100646942) (lf 111057922768938) (lf 82209907429036952849072140)) (node (lf 12685107373) (lf 1157560354500165658) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 639588114242846732) (lf 14832804045) (lf 14832804045)) (node (lf 3293467) (lf 1108019656671526932) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 9298086850338686091310) (lf 115455969345604) (lf 1302559)) (node (lf 12101460473106039078920) (lf 115457378631730) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16846250187) (lf 76973062045708) (lf 16846250187) (lf 16846250187)) (node (lf 3424597) (lf 1098960780235997206) (lf 3424597) (lf 3424597))) (node (node (lf 1417261) (lf 9298276018015710412876) (lf 1417261) (lf 1417261)) (node (lf 5436448841) (lf 134151224066156) (lf 5436448841) (lf 5436448841)) (node (lf 1135043461982617780) (lf 9076536752677232869390) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 6862891436130552741904) (lf 90164517191716) (lf 6862891436130552741904) (lf 6862891436130552741904)))) (node (node (node (lf 109961364504713) (lf 9371765730346996776988) (lf 135247849619494) (lf 109961364504713)) (node (lf 3825655861) (lf 1107974028549603342) (lf 3825655861) (lf 3825655861)) (node (lf 16711885013) (lf 74770146443272) (lf 16711885013) (lf 16711885013)) (node (lf 1056893) (lf 111055640772628) (lf 1056893) (lf 1056893))) (node (node (lf 10182981059645553156100) (lf 9371927861033094037534) (lf 1126030756914511914) (lf 10182981059645553156100)) (node (lf 12819292319) (lf 10804871206) (lf 12819292319) (lf 12819292319)) (node (lf 17114587355) (lf 738667307118788620) (lf 17114587355) (lf 17114587355)) (node (lf 3195179) (lf 738672809508896790) (lf 3195179) (lf 3195179))) (node (node (lf 8191210140627843072142) (lf 7600896327959819272246) (lf 909835983628353606) (lf 8191210140627843072142)) (node (lf 15772262603) (lf 141300800766020) (lf 15772262603) (lf 15772262603)) (node (lf 62129856700463) (lf 1071933684510654476) (lf 62129856700463) (lf 62129856700463)) (node (lf 3424613) (lf 84665214222362) (lf 3424613) (lf 3424613))) (node (node (lf 26941189349415) (lf 9372081028500401651824) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410953392339) (lf 5239505895649074839560) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144050661371822262) (lf 78072573673486) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 8855220860888101011472) (lf 1098968476816850980) (lf 8855220860888101011472) (lf 8855220860888101011472)))) (node (node (node (lf 9887652997286160605188) (lf 8043735265026314502172) (lf 134148204101670) (lf 9887652997286160605188)) (node (lf 16711622825) (lf 137447141023764) (lf 16711622825) (lf 16711622825)) (node (lf 50033349713947) (lf 74771354501128) (lf 50033349713947) (lf 50033349713947)) (node (lf 3350935) (lf 137447141097492) (lf 3350935) (lf 3350935))) (node (node (lf 84628054252200188107210772) (lf 7600977387255553949740) (lf 111057922768946) (lf 84628054252200188107210772)) (node (lf 2105533) (lf 141303753916454) (lf 2105533) (lf 2105533)) (node (lf 1827033) (lf 7748308127873434304524) (lf 1827033) (lf 1827033)) (node (lf 3350935) (lf 891795194289405974) (lf 3350935) (lf 3350935))) (node (node (lf 3020201989) (lf 9298140897932261146678) (lf 9003083075740035301450) (lf 3020201989)) (node (lf 990906280989769868) (lf 909835987185123398) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1144046262788145326) (lf 1107962482066817036) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3211639) (lf 1125984577425588250) (lf 3211639) (lf 3211639))) (node (node (lf 7583703087) (lf 141296639574028) (lf 7583703087) (lf 7583703087)) (node (lf 134705007206611) (lf 6051171642093026263048) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727731871803) (lf 1098956382189158414) (lf 68727731871803) (lf 68727731871803)) (node (lf 6862900447727854010392) (lf 1071946878650187812) (lf 6862900447727854010392) (lf 6862900447727854010392)))) (node (node (node (lf 43433863553039) (lf 7600842271570151194654) (lf 137447141163050) (lf 43433863553039)) (node (lf 138001528610971) (lf 1098966829831716886) (lf 138001528610971) (lf 138001528610971)) (node (lf 9224371956933029675210) (lf 909801898767892488) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440913) (lf 135247849619476) (lf 3440913) (lf 3440913))) (node (node (lf 102815008792731) (lf 7600878309163263246382) (lf 1126030756914511922) (lf 102815008792731)) (node (lf 5704818693) (lf 130852689133610) (lf 5704818693) (lf 5704818693)) (node (lf 892997) (lf 738667308058443788) (lf 892997) (lf 892997)) (node (lf 3195211) (lf 1071939182068793366) (lf 3195211) (lf 3195211))) (node (node (lf 26940786663433) (lf 8043744288718243676218) (lf 1126030756914511980) (lf 26940786663433)) (node (lf 131405532717255) (lf 1098989370558283850) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867093) (lf 675618013994729486) (lf 68727597867093) (lf 68727597867093)) (node (lf 3342715) (lf 8781541976481743814682) (lf 3342715) (lf 3342715))) (node (node (lf 168229171789875) (lf 945832896219463692) (lf 168229171789875) (lf 168229171789875)) (node (lf 119311441748119) (lf 909801896485748744) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 1107963581578444814) (lf 2072701) (lf 2072701)) (node (lf 6198817663272125448220) (lf 945846088949710884) (lf 6198817663272125448220) (lf 6198817663272125448220))))) (node (node (node (node (lf 40133315338245) (lf 8043555121041219354652) (lf 111055640870950) (lf 40133315338245)) (node (lf 30239992635415) (lf 141296773971982) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401625) (lf 9224065665972369047560) (lf 5973401625) (lf 5973401625)) (node (lf 115457138711701987074490430) (lf 90163309215764) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 97316511015049) (lf 7600977379558972555294) (lf 1126010965704917034) (lf 97316511015049)) (node (lf 4228341815) (lf 141298250367012) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 639588116256112652) (lf 6376087639) (lf 6376087639)) (node (lf 3490079) (lf 693636808805924886) (lf 3490079) (lf 3490079))) (node (node (lf 34636696870927) (lf 9298140893534214635566) (lf 1126015363751493700) (lf 34636696870927)) (node (lf 13490512009) (lf 17247862834) (lf 13490512009) (lf 13490512009)) (node (lf 7584194605) (lf 76970377756684) (lf 7584194605) (lf 7584194605)) (node (lf 3539287) (lf 9224443976037650251798) (lf 3539287) (lf 3539287))) (node (node (lf 33538124898317) (lf 9371909873022863589454) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027448521) (lf 141303753916524) (lf 14027448521) (lf 14027448521)) (node (lf 66528440148023) (lf 891790796242862094) (lf 66528440148023) (lf 66528440148023)) (node (lf 6346391609265000529936) (lf 90167201546276) (lf 6346391609265000529936) (lf 6346391609265000529936)))) (node (node (node (lf 1171597) (lf 7822257242551085383708) (lf 1071965570347876390) (lf 1171597)) (node (lf 3825639449) (lf 10804838420) (lf 3825639449) (lf 3825639449)) (node (lf 16711884953) (lf 1071931485487153160) (lf 16711884953) (lf 16711884953)) (node (lf 2105597) (lf 134148203528212) (lf 2105597) (lf 2105597))) (node (node (lf 47832447000599) (lf 9371765736944066543656) (lf 108856349327410) (lf 47832447000599)) (node (lf 516153) (lf 4563714081) (lf 516153) (lf 516153)) (node (lf 14967038111) (lf 76970377510924) (lf 14967038111) (lf 14967038111)) (node (lf 3326251) (lf 9224110709665224228886) (lf 3326251) (lf 3326251))) (node (node (lf 270361) (lf 9371783759039157452854) (lf 9002956972751445442630) (lf 270361)) (node (lf 44535388921869) (lf 10805411908) (lf 44535388921869) (lf 44535388921869)) (node (lf 1648386740299874350) (lf 7748524300655548481548) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3211631) (lf 1071941381091803162) (lf 3211631) (lf 3211631))) (node (node (lf 61027123585067) (lf 137449759055994) (lf 61027123585067) (lf 61027123585067)) (node (lf 133055538430163) (lf 6051162634893771505672) (lf 133055538430163) (lf 133055538430163)) (node (lf 66528440393817) (lf 78069889384462) (lf 66528440393817) (lf 66528440393817)) (node (lf 7527109330774125920272) (lf 891802890870865956) (lf 7527109330774125920272) (lf 7527109330774125920272)))) (node (node (node (lf 13758505101) (lf 9298140883638609985564) (lf 1108016358136594470) (lf 13758505101)) (node (lf 33539064422427) (lf 141297310810134) (lf 33539064422427) (lf 33539064422427)) (node (lf 104576584825608357357895706) (lf 1071931485487251464) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3514795) (lf 115454224252948) (lf 3514795) (lf 3514795))) (node (node (lf 972878685320454294) (lf 9298077842039919706156) (lf 1126010965704917042) (lf 972878685320454294)) (node (lf 1450145) (lf 4563746849) (lf 1450145) (lf 1450145)) (node (lf 1810649) (lf 9224047653772882788364) (lf 1810649) (lf 1810649)) (node (lf 3473729) (lf 1071939182068580374) (lf 3473729) (lf 3473729))) (node (node (lf 98967590600869) (lf 9372080996614564446262) (lf 9224480033421971603530) (lf 98967590600869)) (node (lf 44535523139655) (lf 141300532609094) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323012656) (lf 9076897039547911536652) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3375481) (lf 84669643505690) (lf 3375481) (lf 3375481))) (node (node (lf 3288670225) (lf 1157509776025010188) (lf 3288670225) (lf 3288670225)) (node (lf 1761367) (lf 639585918440816648) (lf 1761367) (lf 1761367)) (node (lf 13946306041455445753914) (lf 891790798793261070) (lf 13946306041455445753914) (lf 13946306041455445753914)) (node (lf 6862972505321892069400) (lf 7453376408669798318116) (lf 6862972505321892069400) (lf 6862972505321892069400)))) (node (node (node (lf 1216014783430656015) (lf 6862999530218191224862) (lf 7248314410) (lf 1216014783430656015)) (node (lf 1126004373065261210) (lf 88521021145114) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224362949183415074970) (lf 945830695786921992) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178773) (lf 1126008766681628692) (lf 3178773) (lf 3178773))) (node (node (lf 981886983952629915) (lf 9371765740242601426990) (lf 945864778902454340) (lf 981886983952629915)) (node (lf 179225630408775) (lf 141303753916458) (lf 179225630408775) (lf 179225630408775)) (node (lf 565285) (lf 7748371178268217606156) (lf 565285) (lf 565285)) (node (lf 3342667) (lf 7453376400973216923670) (lf 3342667) (lf 3342667))) (node (node (lf 97318121808009) (lf 9371927876426256826426) (lf 9224471046013926146158) (lf 97318121808009)) (node (lf 122609439662223) (lf 1126010966175072330) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389566517) (lf 693632412504244238) (lf 8389566517) (lf 8389566517)) (node (lf 3441021) (lf 1071941381092376602) (lf 3441021) (lf 3441021))) (node (node (lf 33538661834773) (lf 1157555955514064908) (lf 33538661834773) (lf 33538661834773)) (node (lf 122609976631495) (lf 1098953083653881864) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727329366109) (lf 9224443971639603740686) (lf 68727329366109) (lf 68727329366109)) (node (lf 6715326497336932417564) (lf 1107975676206350372) (lf 6715326497336932417564) (lf 6715326497336932417564)))))) (node (node (node (node (node (lf 2483101701) (lf 7822131141761518780444) (lf 9224480012531250675748) (lf 2483101701)) (node (lf 93091568025198314593337380) (lf 1125976881314611212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116164759) (lf 675614715459846152) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067245789) (lf 1071939182068416532) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 927837191354318991) (lf 7379535385880762466334) (lf 909835981346619434) (lf 927837191354318991)) (node (lf 4094124061) (lf 909815645750247450) (lf 4094124061) (lf 4094124061)) (node (lf 6241869853) (lf 1107960283043561480) (lf 6241869853) (lf 6241869853)) (node (lf 3408153) (lf 1126015363751493652) (lf 3408153) (lf 3408153))) (node (node (lf 33537051025421) (lf 9297996778346138517550) (lf 1126008766681628740) (lf 33537051025421)) (node (lf 13826064583) (lf 8657600562) (lf 13826064583) (lf 13826064583)) (node (lf 16711753897) (lf 76969169698828) (lf 16711753897) (lf 16711753897)) (node (lf 3195219) (lf 8781559988681230073878) (lf 3195219) (lf 3195219))) (node (node (lf 11879653513) (lf 8855365009061525962828) (lf 11879653513) (lf 11879653513)) (node (lf 8781650092566125297806) (lf 1157559258746617938) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104933028053) (lf 738668407570071566) (lf 139104933028053) (lf 139104933028053)) (node (lf 3383707) (lf 9076870025646728658970) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205143287027277828) (lf 7600842270470639566876) (lf 137447141163046) (lf 9740205143287027277828)) (node (lf 135802505322647) (lf 909815644944941070) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973286937) (lf 7453223270889304653832) (lf 5973286937) (lf 5973286937)) (node (lf 140204310388927) (lf 90167201529876) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 29139004497941) (lf 8855364983772758523934) (lf 1126015363751493674) (lf 29139004497941)) (node (lf 8523341879) (lf 141298250580004) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 639588120148426764) (lf 8523604055) (lf 8523604055)) (node (lf 3260711) (lf 9076491721079005593622) (lf 3260711) (lf 3260711))) (node (node (lf 86441664369572614550765582) (lf 9372062977818008420398) (lf 1099009158747635780) (lf 86441664369572614550765582)) (node (lf 181424653697099) (lf 134149076582450) (lf 181424653697099) (lf 181424653697099)) (node (lf 8389500973) (lf 1098955282677383180) (lf 8389500973) (lf 8389500973)) (node (lf 3375457) (lf 738675005847797786) (lf 3375457) (lf 3375457))) (node (node (lf 103915460010125) (lf 9298140914424935563348) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948497) (lf 1157560360137310318) (lf 16174948497) (lf 16174948497)) (node (lf 136905775538391) (lf 1107963581577871374) (lf 136905775538391) (lf 136905775538391)) (node (lf 6420241635954756255760) (lf 90163309264932) (lf 6420241635954756255760) (lf 6420241635954756255760)))) (node (node (node (lf 1663131) (lf 9297996768450533867548) (lf 1071967769371164710) (lf 1663131)) (node (lf 12416639157) (lf 17247535124) (lf 12416639157) (lf 12416639157)) (node (lf 67626206978075) (lf 74771354435592) (lf 67626206978075) (lf 67626206978075)) (node (lf 3219847) (lf 108856349114388) (lf 3219847) (lf 3219847))) (node (node (lf 117658348617879) (lf 8855220876281263800364) (lf 134148203774002) (lf 117658348617879)) (node (lf 1564857) (lf 141300532297766) (lf 1564857) (lf 1564857)) (node (lf 761945) (lf 1071933684510261260) (lf 761945) (lf 761945)) (node (lf 3227955) (lf 82470620151830) (lf 3227955) (lf 3227955))) (node (node (lf 1319057) (lf 9371864823832450269238) (lf 9076897071433748742214) (lf 1319057)) (node (lf 44535388872717) (lf 134151224066116) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507191861423) (lf 9002920912068589207564) (lf 132507191861423) (lf 132507191861423)) (node (lf 3375473) (lf 84666959085594) (lf 3375473) (lf 3375473))) (node (node (lf 130854635831471) (lf 88519813251080) (lf 130854635831471) (lf 130854635831471)) (node (lf 64327135158341) (lf 7748263089678137262088) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130805) (lf 1107963581577969678) (lf 16712130805) (lf 16712130805)) (node (lf 8855364976076177129488) (lf 1098968476816916516) (lf 8855364976076177129488) (lf 8855364976076177129488)))) (node (node (node (lf 112710479126669) (lf 8043537107742221467678) (lf 4563812394) (lf 112710479126669)) (node (lf 67624193450027) (lf 88520752922646) (lf 67624193450027) (lf 67624193450027)) (node (lf 122610245066955) (lf 74774039003144) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 137447141163028) (lf 3178765) (lf 3178765))) (node (node (lf 50029859676187) (lf 9298140892434703007788) (lf 1126015363751493682) (lf 50029859676187)) (node (lf 42336097181701) (lf 141300532297770) (lf 42336097181701) (lf 42336097181701)) (node (lf 1777825) (lf 693631312992616460) (lf 1777825) (lf 1777825)) (node (lf 3342661) (lf 82470620250134) (lf 3342661) (lf 3342661))) (node (node (lf 1324087980348211239) (lf 9298077849736501100602) (lf 9003083080138081812562) (lf 1324087980348211239)) (node (lf 61028197556239) (lf 1157562556476244038) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846332147) (lf 78068681179150) (lf 16846332147) (lf 16846332147)) (node (lf 3506553) (lf 909811792090791962) (lf 3506553) (lf 3506553))) (node (node (lf 11879686289) (lf 88520081686540) (lf 11879686289) (lf 11879686289)) (node (lf 47834326425623) (lf 9002650693891923230728) (lf 47834326425623) (lf 47834326425623)) (node (lf 138004481663163) (lf 9002920913168100835342) (lf 138004481663163) (lf 138004481663163)) (node (lf 7822257240352062128152) (lf 9076689887159191650340) (lf 7822257240352062128152) (lf 7822257240352062128152))))) (node (node (node (node (lf 4630618117) (lf 9150296715071022415900) (lf 111055640805414) (lf 4630618117)) (node (lf 103366442524836) (lf 1157507577135939598) (lf 103366442524836) (lf 103366442524836)) (node (lf 8191327264458147414166) (lf 9076473698983914684424) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089087) (lf 84665214124052) (lf 2089087) (lf 2089087))) (node (node (lf 44531361898505) (lf 7896044219945569435678) (lf 1107994367903711274) (lf 44531361898505)) (node (lf 4094009373) (lf 1071945232335880218) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 9076897037348888281096) (lf 8389369885) (lf 8389369885)) (node (lf 3522841) (lf 137447141638164) (lf 3522841) (lf 3522841))) (node (node (lf 990895282853224602) (lf 8043708253324154880046) (lf 1098989367538040900) (lf 990895282853224602)) (node (lf 40136939708425) (lf 111061479538738) (lf 40136939708425) (lf 40136939708425)) (node (lf 16644636840) (lf 1107962482066243596) (lf 16644636840) (lf 16644636840)) (node (lf 3342675) (lf 945838392368316438) (lf 3342675) (lf 3342675))) (node (node (lf 163830319906859) (lf 9371927886321861476428) (lf 163830319906859) (lf 163830319906859)) (node (lf 5436465225) (lf 130852689133676) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982863572) (lf 7748371179367729233934) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3539327) (lf 9224480007033692536858) (lf 3539327) (lf 3539327)))) (node (node (node (lf 110512261177481) (lf 8043591149838238384156) (lf 7248314406) (lf 110512261177481)) (node (lf 135252279746710) (lf 1071945231530573838) (lf 135252279746710) (lf 135252279746710)) (node (lf 16711885015) (lf 9076536749378697986056) (lf 16711885015) (lf 16711885015)) (node (lf 9445881518900173848766) (lf 3355754516) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 46732801122309) (lf 8855419026968287068190) (lf 137447141638186) (lf 46732801122309)) (node (lf 12819325111) (lf 90170758889508) (lf 12819325111) (lf 12819325111)) (node (lf 8523603999) (lf 9224011624975863758860) (lf 8523603999) (lf 8523603999)) (node (lf 3457321) (lf 738672805616582678) (lf 3457321) (lf 3457321))) (node (node (lf 8191075032088930599054) (lf 9150422829054728552500) (lf 1126034055449444420) (lf 8191075032088930599054)) (node (lf 129206509478091) (lf 108862456250436) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 909804095509397516) (lf 1957999) (lf 1957999)) (node (lf 3490145) (lf 9002749782979330211866) (lf 3490145) (lf 3490145))) (node (node (lf 103365704188044) (lf 9298239996915272777818) (lf 103365704188044) (lf 103365704188044)) (node (lf 185823237144659) (lf 1108019657409740916) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204310421719) (lf 891790796242894862) (lf 140204310421719) (lf 140204310421719)) (node (lf 9371720687753653223440) (lf 945846087204552740) (lf 9371720687753653223440) (lf 9371720687753653223440)))) (node (node (node (lf 42334217707533) (lf 9298077833243826683932) (lf 115455969345574) (lf 42334217707533)) (node (lf 12416622745) (lf 17247862804) (lf 12416622745) (lf 12416622745)) (node (lf 52232909840411) (lf 1071931485487185928) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293443) (lf 130849266024468) (lf 3293443) (lf 3293443))) (node (node (lf 1253401) (lf 9371765739143089799212) (lf 945864778902454322) (lf 1253401)) (node (lf 1548473) (lf 130852689133606) (lf 1548473) (lf 1548473)) (node (lf 729121) (lf 675616912738271244) (lf 729121) (lf 729121)) (node (lf 3391797) (lf 1125982378402299926) (lf 3391797) (lf 3391797))) (node (node (lf 3557105701) (lf 9150539923744552026166) (lf 1098989367538319434) (lf 3557105701)) (node (lf 114912724082829) (lf 141303753916484) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144046262788374734) (lf 9224317869750525509644) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3482023) (lf 1071941381091835930) (lf 3482023) (lf 3482023))) (node (node (lf 130854635823246) (lf 725157614727577612) (lf 130854635823246) (lf 130854635823246)) (node (lf 102762974726248130400632852) (lf 9224002615577585745928) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056315) (lf 945833992576860174) (lf 2056315) (lf 2056315)) (node (lf 5829873772398985314328) (lf 909817289648930852) (lf 5829873772398985314328) (lf 5829873772398985314328)))) (node (node (node (lf 1171471) (lf 9371720695450234617886) (lf 7248166954) (lf 1171471)) (node (lf 67623924949019) (lf 141297311383574) (lf 67623924949019) (lf 67623924949019)) (node (lf 120410684874907) (lf 7453376393276635529224) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 7248314388) (lf 3244303) (lf 3244303))) (node (node (lf 1270064574955225115) (lf 9298276000423524368428) (lf 137447141638194) (lf 1270064574955225115)) (node (lf 5704884293) (lf 7248101409) (lf 5704884293) (lf 5704884293)) (node (lf 1990891) (lf 9224065668171392303116) (lf 1990891) (lf 1990891)) (node (lf 3293511) (lf 909809593067536406) (lf 3293511) (lf 3293511))) (node (node (lf 161631833538599) (lf 9298086856935755857978) (lf 9224480037820018114642) (lf 161631833538599)) (node (lf 131405666967751) (lf 141300801044554) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315731) (lf 1125977980355641358) (lf 16846315731) (lf 16846315731)) (node (lf 3244411) (lf 1098962979258925082) (lf 3244411) (lf 3244411))) (node (node (lf 32439284441139) (lf 909815644810723340) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215052822) (lf 738665108095533064) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9372081034554964132026) (lf 9224317870850037137422) (lf 9372081034554964132026) (lf 9372081034554964132026)) (node (lf 9150666008041444212760) (lf 8781559996377811468324) (lf 9150666008041444212760) (lf 9150666008041444212760))))) (node (node (node (node (lf 78582687194285503361908741) (lf 8043537106642709839900) (lf 135247849406502) (lf 78582687194285503361908741)) (node (lf 1499191) (lf 88520215805966) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 693629116653715464) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138711704186634747966) (lf 1125984577425457172) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 82209907429036952849072136) (lf 9297996769550045495326) (lf 1071967769371164714) (lf 82209907429036952849072136)) (node (lf 12685058221) (lf 1125988427864424474) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 5682236762817187397644) (lf 16980353237) (lf 16980353237)) (node (lf 3326235) (lf 1126034055449444372) (lf 3326235) (lf 3326235))) (node (node (lf 17044242358287) (lf 9371873826633658515502) (lf 1071972167417741380) (lf 17044242358287)) (node (lf 14027399367) (lf 141301337702450) (lf 14027399367) (lf 14027399367)) (node (lf 137454927306954) (lf 1098955282677317644) (lf 137454927306954) (lf 137454927306954)) (node (lf 3359063) (lf 1107967979624955926) (lf 3359063) (lf 3359063))) (node (node (lf 26941055131661) (lf 9372062994310682837068) (lf 26941055131661) (lf 26941055131661)) (node (lf 7583965261) (lf 141303619682412) (lf 7583965261) (lf 7583965261)) (node (lf 2023543) (lf 9224110705267177717774) (lf 2023543) (lf 2023543)) (node (lf 7600761199080276983824) (lf 891802890870767652) (lf 7600761199080276983824) (lf 7600761199080276983824)))) (node (node (node (lf 109962438246537) (lf 7379535384781250838556) (lf 137447141310502) (lf 109962438246537)) (node (lf 3825655849) (lf 1125988427059118094) (lf 3825655849) (lf 3825655849)) (node (lf 14564368537) (lf 74771354402824) (lf 14564368537) (lf 14564368537)) (node (lf 1056889) (lf 115454224154644) (lf 1056889) (lf 1056889))) (node (node (lf 1237015) (lf 9372026940224896368670) (lf 1108019656671526954) (lf 1237015)) (node (lf 17114325175) (lf 17247322150) (lf 17114325175) (lf 17114325175)) (node (lf 14967070879) (lf 76968364245004) (lf 14967070879) (lf 14967070879)) (node (lf 3244331) (lf 8781388851895389683734) (lf 3244331) (lf 3244331))) (node (node (lf 1318945) (lf 8043618185729653817398) (lf 8781560015069509140550) (lf 1318945)) (node (lf 129207314800843) (lf 115459526115396) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826438094895) (lf 1098955282677530636) (lf 69826438094895) (lf 69826438094895)) (node (lf 3506533) (lf 84665751093274) (lf 3506533) (lf 3506533))) (node (node (lf 34637770743847) (lf 9372081032898448162936) (lf 34637770743847) (lf 34637770743847)) (node (lf 1089990970954121427) (lf 630578715964833800) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1117028513516011702) (lf 1098956382188945422) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 9371729694952907980816) (lf 1107975676205809700) (lf 9371729694952907980816) (lf 9371729694952907980816)))) (node (node (node (lf 9887797121270329483268) (lf 8043744272225569259548) (lf 135247849947174) (lf 9887797121270329483268)) (node (lf 16711622809) (lf 137449758998548) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694811) (lf 909801896485994504) (lf 67626072694811) (lf 67626072694811)) (node (lf 3416479) (lf 4563812372) (lf 3416479) (lf 3416479))) (node (node (lf 84628054252200188107210760) (lf 8043699245025388494892) (lf 1071967769371164722) (lf 84628054252200188107210760)) (node (lf 1515697) (lf 137449758998566) (lf 1515697) (lf 1515697)) (node (lf 1827025) (lf 675616917167456268) (lf 1827025) (lf 1827025)) (node (lf 3375425) (lf 909809593067323414) (lf 3375425) (lf 3375425))) (node (node (lf 3557072901) (lf 9372026953419035902006) (lf 9224444004624952574026) (lf 3557072901)) (node (lf 990906280989769868) (lf 1157536168196784198) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1144045712696787118) (lf 1125976880844734476) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3252619) (lf 84666959151130) (lf 3252619) (lf 3252619))) (node (node (lf 3288703017) (lf 725162012774154252) (lf 3288703017) (lf 3288703017)) (node (lf 1098999269854716114) (lf 639585916427550728) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827243499579) (lf 1107963581578117134) (lf 69827243499579) (lf 69827243499579)) (node (lf 8043492068447412797464) (lf 1098968476817063972) (lf 8043492068447412797464) (lf 8043492068447412797464)))) (node (node (node (lf 43433863667727) (lf 8043564129339985739806) (lf 108856349327402) (lf 43433863667727)) (node (lf 104466222637210) (lf 1107974029086474262) (lf 104466222637210) (lf 104466222637210)) (node (lf 8191345281055680184474) (lf 8781559980984648679432) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3457297) (lf 137447141310484) (lf 3457297) (lf 3457297))) (node (node (lf 120407194837147) (lf 7896026214343152943150) (lf 1108019656671526962) (lf 120407194837147)) (node (lf 11953868503918762827780) (lf 141303216980010) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 892965) (lf 738667309266403340) (lf 892965) (lf 892965)) (node (lf 3244363) (lf 1098960780235669526) (lf 3244363) (lf 3244363))) (node (node (lf 31338833174537) (lf 8855419042361449857082) (lf 1108019656671527020) (lf 31338833174537)) (node (lf 113813078204559) (lf 1107996569813041226) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867061) (lf 675618016679084046) (lf 68727597867061) (lf 68727597867061)) (node (lf 3375485) (lf 9224263834251578359834) (lf 3375485) (lf 3375485))) (node (node (lf 168229171806259) (lf 1157540562351046668) (lf 168229171806259) (lf 168229171806259)) (node (lf 135804250415303) (lf 945830694041583624) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732084845) (lf 1125977980356362254) (lf 68727732084845) (lf 68727732084845)) (node (lf 6346391615862070296604) (lf 9224317882944665042980) (lf 6346391615862070296604) (lf 6346391615862070296604))))) (node (node (node (node (lf 22541666230281) (lf 9371720694350722990108) (lf 7248166950) (lf 22541666230281)) (node (lf 65424633258023) (lf 88520215904270) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385289) (lf 738665108229881864) (lf 5973385289) (lf 5973385289)) (node (lf 140204578889967) (lf 90164517175316) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 7674638256168252850316) (lf 8855355976573503766558) (lf 115455969345578) (lf 7674638256168252850316)) (node (lf 4228341807) (lf 90170758414372) (lf 4228341807) (lf 4228341807)) (node (lf 6376087631) (lf 639588117464072204) (lf 6376087631) (lf 6376087631)) (node (lf 3522847) (lf 693636809342795798) (lf 3522847) (lf 3522847))) (node (node (lf 52228882915343) (lf 9150666020136072118318) (lf 130849266565188) (lf 52228882915343)) (node (lf 14027399305) (lf 130852689133618) (lf 14027399305) (lf 14027399305)) (node (lf 68727060930637) (lf 909804095509250060) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391835) (lf 9224470997635414523926) (lf 3391835) (lf 3391835))) (node (node (lf 59926403964941) (lf 9150666037728258162766) (lf 59926403964941) (lf 59926403964941)) (node (lf 16174948559) (lf 137449758998636) (lf 16174948559) (lf 16174948559)) (node (lf 69826975031351) (lf 909805195020779534) (lf 69826975031351) (lf 69826975031351)) (node (lf 6862900443329807499280) (lf 1071946878649942052) (lf 6862900443329807499280) (lf 6862900443329807499280)))) (node (node (node (lf 1269901) (lf 7896044218846057807900) (lf 1098987168514752550) (lf 1269901)) (node (lf 8120639541) (lf 10804871188) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 1098953083654029320) (lf 1794139) (lf 1794139)) (node (lf 2105593) (lf 135247849373716) (lf 2105593) (lf 2105593))) (node (node (lf 47832447049751) (lf 8043618178033072422952) (lf 111055641018418) (lf 47832447049751)) (node (lf 516145) (lf 10805084198) (lf 516145) (lf 516145)) (node (lf 17114587343) (lf 891789696731086860) (lf 17114587343) (lf 17114587343)) (node (lf 3391789) (lf 82466190966806) (lf 3391789) (lf 3391789))) (node (node (lf 270353) (lf 7527172402059630149686) (lf 1071965570348187718) (lf 270353)) (node (lf 51132458688581) (lf 8657928260) (lf 51132458688581) (lf 51132458688581)) (node (lf 140203907735787) (lf 891789699281633292) (lf 140203907735787) (lf 140203907735787)) (node (lf 3244399) (lf 1098962979258679322) (lf 3244399) (lf 3244399))) (node (node (lf 61026049810447) (lf 725157614459142152) (lf 61026049810447) (lf 61026049810447)) (node (lf 133055538446547) (lf 630578717441228808) (lf 133055538446547) (lf 133055538446547)) (node (lf 66528440393785) (lf 891790796242960398) (lf 66528440393785) (lf 66528440393785)) (node (lf 7896044212248988041232) (lf 909817289648783396) (lf 7896044212248988041232) (lf 7896044212248988041232)))) (node (node (node (lf 11611119757) (lf 9371927859933582409756) (lf 1126030756914511910) (lf 11611119757)) (node (lf 67624059232283) (lf 88520752709654) (lf 67624059232283) (lf 67624059232283)) (node (lf 121510733439179) (lf 1125974681821003784) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522821) (lf 7248166932) (lf 3522821) (lf 3522821))) (node (node (lf 7969822190145161576584) (lf 9371864818334892130348) (lf 115455969345586) (lf 7969822190145161576584)) (node (lf 2105521) (lf 10805084202) (lf 2105521) (lf 2105521)) (node (lf 2105565) (lf 6051225687487578062860) (lf 2105565) (lf 2105565)) (node (lf 3506497) (lf 1107967979624415254) (lf 3506497) (lf 3506497))) (node (node (lf 11544101029) (lf 7822320309438543102010) (lf 1071972167417954386) (lf 11544101029)) (node (lf 61028331806735) (lf 1071965573770756166) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577380161132188794928) (lf 9224470992137856385036) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3408249) (lf 1071941381091901466) (lf 3408249) (lf 3408249))) (node (node (lf 7583703081) (lf 1157515273583230988) (lf 7583703081) (lf 7583703081)) (node (lf 48934106587207) (lf 7453124191697502322696) (lf 48934106587207) (lf 48934106587207)) (node (lf 1702428837122097210) (lf 8781541969884674048014) (lf 1702428837122097210) (lf 1702428837122097210)) (node (lf 7600842268271616311320) (lf 7748524313849688014884) (lf 7600842268271616311320) (lf 7600842268271616311320)))) (node (node (node (lf 1216014783430770703) (lf 8043591150937750011934) (lf 130849266237482) (lf 1216014783430770703)) (node (lf 137451571470490) (lf 141297579278362) (lf 137451571470490) (lf 137451571470490)) (node (lf 9224371956382669815962) (lf 8781596009781667708936) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277077) (lf 111057922768916) (lf 3277077) (lf 3277077))) (node (node (lf 1286173) (lf 7600896323561772761134) (lf 108858899480644) (lf 1286173)) (node (lf 179226167279687) (lf 137449758998570) (lf 179226167279687) (lf 179226167279687)) (node (lf 1603345246266621988) (lf 738667311950757900) (lf 1603345246266621988) (lf 1603345246266621988)) (node (lf 3490125) (lf 891795196839772182) (lf 3490125) (lf 3490125))) (node (node (lf 11879653541) (lf 9298239979323086733370) (lf 9224480053213180903534) (lf 11879653541)) (node (lf 131405532684431) (lf 1157562556744679498) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727329169461) (lf 693632415188598798) (lf 68727329169461) (lf 68727329169461)) (node (lf 3473789) (lf 1098962979259252762) (lf 3473789) (lf 3473789))) (node (node (lf 29140480991253) (lf 1098966829160628236) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068499) (lf 1107960283042840584) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727329366077) (lf 9076897040647423164430) (lf 68727329366077) (lf 68727329366077)) (node (lf 6862900449926877265948) (lf 1125990074984267812) (lf 6862900449926877265948) (lf 6862900449926877265948)))))))
set_option maxRecDepth 524288 in
private def p29253 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22f401887e2a4fb272c18e863b0c82255c93d855b0e9619643b0863f12b618c427284df0b8a25362b883da8ab718ec32089570c6213a426f84d90abe156c1cb8391073614bc4a3894d0f760d6404d8388a4f7077c0f088bd005e1eea93cc1e10736026293bc1e10736157a93ac77b0ef149ce07087e2a4e313a417082df00d2028a347c6610d1d49be0ef855ea4db056c285526b95e627ec0cc8ab0a4d3137c17082d50225499e16a82cd0afe09ea932caf3172606ec566526384da47923b5c0030e170ecc355c0010e161d0432546638ed6198a351c6ab0d460bfa930c21d23ad497e202830aa4bb114c1d8525b8c7612fc276525987460c8292bc2cd09b204ca92ac143021d1cbe268872f0e55494e26886190f0a1c9a925d24b08ed49462b384f083c7078c0d6524f8dd20bfa683c2210446341a4f6c9eb13da0b8a926c6d905851af635e86a305f9492e1dc83bb0ade11ea91fd23f058549262b285b4a48f15ac2d9524584da07da921c6610e651cbe2e187138cb21d8237fc77b0d7d19763bd87128c9b197439784d0891b1164326434d8522123429581a3069a1b0439886fea48308d42cf82c30c3a48fe36b87858f0e1e12340c76d0d0148f67fb84551fe548ee3bd86cea4730ec407992378e121a463ab8690a46b09bc8335233800a000c65b52318ad613c2108c15b052e0842096c141025948be1b282fca45b2ad455b82e2a457001473552298e821ae2520ca3f14820b8a06fc14501bd19b6336876d0de9489e19492258dee1c22911c7250ee548868c486f4a43f01fc352921d8eae19ba323c2fd0dd2191c37a8326a437144427852198c3e16e230ec6330c39485e3bd8698a42b18e42ae82c30e9a1d3c36e464d81e61a4c32686f90655484e3bd8748a4231c243b7c7570edd1c5e3c387168e031e1c38051a7a34e0ca28d5c1b92356063a907c5c70ad616da906c6a70d071d04341520b8c8218f431d89a50a662682904c2df059a144c0e351db8ada476a377c7250ddd481e0dc8192a40b002c901d1f7000247ee8de86908cab195435e46518d76193e00086510c9d479e1958b59a34e064a586c6550d55253e35583010d471954378457f8afe1444320863f0c7a18ec26f84d90d4615ac2f485eb23b6153c2d985b5087e096423b835b07ba085c1ba894f03ee47943628b590c8e1ba4180494f962e253c58651dd8eda19b28ebd1d702dd464620280cc8d4715fc28886410c76153c166857f0a2218f431d82d50d4609dc2f74b65843e474c9004a858c8218fc284850b061a05c417e816b0dde1c9435446a386b647742bf86410c7e10fc8f3846d06ea1a8c5b28b892322191c3748a84a32318fc31e870707620f045a783c71762159c2c74b658a22190431f863b043e15440d9816f0d5219443778a85a3220bf2351c6410c7e2d94542821f23f6480436286470a161a8c8f851fb84d62b9a8f3c2cd0afe144431e863b09be136416a91e708ed47762bf851123b9479e2b791e6a3d714448d1c6410c76153a8c9c3e5129f0c041d988f98dd21db438346f78eae1bda2bfc63d0c7623e42bf85ef0bd2159c2b5856f23f6137c27283d7059a0b6c11582592326468c8f5863f0c76480410f86cb0ca21c34279894f1681480610f81f6929f0f1c1d7894f0b3225422bfc57f11f247768ee856723f547fe1ec858ea3f747ec59451fd8202002c02c51fb89e62c728fcc4e509be0f6233ec76b0cf947de08080f0a3eb087c1f291e4a3e715dc2ba91ed83ea478c1d851e98e4a1c328efc7410e1515fe8ef91e90ace15ac8c9857f23472e5c27a8b488aff47b416682db045610fc320863f0afe193435391a2a3e305c40b651ef8376063a2bfc63f0c7a1b2438581f30afe0ec28f6c21f176247ae2798b9ca3d323e48eec63d0c7647728f3c2770bd547961d981f723c71c3439286caa3c307040b751df91f218f431d856f23bb46a42f551db8c7e18ec16d82cd0b6616d4203822892b3040400580b48aff15ec2bf8958a3b305b48ebc6a30c8e1b140fb51d589ca137c1ed51d382de462436251d183e61b1432386a302d9473e10e8a78a39b27ec1a18b40a39713a426f8352a39308040fa51c7840607d2333c76b0ccd47165a18b92a3871d0436451c1865246fe00086f7237b1d5c32451bb8b3e249a8d7c59d134546b6320863d235e46b28d3c6bb23431c9437d4ae386820ca247cc63d0c7613bc28a91a90bda2cd426f84d908ee10fc16682df038e13bc5718a8d15e62e4c0dd88f906561bec32886bb234e09ac58e48f98c8218ec16d82cd06b60d8c5ae91b306162e742028a6f0462088c47c853111f92b8e8d08ae2a3730d8c8dbc32b236b0c048cf86f495c713d457151a1966a0b3416f81c723422d0e27a8b42a36718fc31d84030b6546c613581f6a34310fc0dd91b10c8e1a8c320863f234205aa8d8c6b50dea063c19491af8c8218f4291852b12412cd65b784f5166946b6464851f118d465e8cb8ba4a3571ad432386a302d546a616a82cd04ed469e579918517252a9e27b8aa6a34b1aec0c951a382da46860b8850aa33f1db437446b78eae1ada8ceca9116e611545c1519b89de466620283bea32f13cc5c951958a4614ac4d75193970e13cc5c05191861a14228c7c1bb230a46360b7918b8d6a46263b686a2a30f0d8c18051858376064a8c1c1bb02dd) (ReplayFast.packedGroup 6 0x2a6219ac6610d3d0cce199804509d2137c1ab80f5052247345b7433389be0b541708861022213a416f82cd013e264c3cd87af06660cc419a91a303961edc26f82d505c204443e4863d0c7620ac4318521103d20ae170925709d20b7c04f87c90c7a18ec41585210f9a24a44d2804b00ea2742415c7c90c76238c465886f11d214d40738a908f6f0b7c16681cb09d20b8404f863b15e627ec5168b93037e1edc415804b11951ebe07a82910f5d1e6e27482df05c2027c26f82d5022218ec1ab80f50522265c4fd88ed0f35265e54689fb0202293a45ac0e901ca22d24c9c6410c7e142c4c9815b01fd264e16f82d50361255e138819090c313a426f82e105be0b544ab8043013e044c43080f50f5f18ec16f82d513f606b4476879b00a61eba476c04d009e207a430c4df008e264a3e4c6410c76137c17082d50f9223b40898860932713a41ab498f95120d144ee498180e628b24b4c2d5059a09e2476c7c909d2137c1ac80f511da03d43e482df05aa25a44fd48ed8f92190431d82df05aa014c0d688ec92d306b4148495789d2137c16f82d5008e06b41ab829101e9043609e848f014e0432357c74f0d5d1a6609e8698929b18fc31d92488d131d8c34449238db60b0a45bc2e1007a1b623e4c6410c760b8416f82cd007a00fc4ab81c524ae248c45b80710f92017402d80f505222bcc4a68acc92b70b6c16a821492af18f431d8641136a137c26c82d5059a00f401f8041143215fc13e847b147226042ea89b092a30c74284494d8c8218ec16f82cd00de06e40e28922928f04f406c809912631a243b186748da719843694787837e2b42368c7870da1048e26f82e105aa048a46fc76711471cc43464885958e2b9c0dd8b60821b0a4c08648518d361c9a33bc6890ec61caa32dc65b0ced20d633087228e8f1d1c34dc7870d3515e631e863b172e18fc4db857913551a6606c869902191fb62d286c50eab1db43aa47c58c7e18f431d85650b6616d42c883dd042e07e43bcc3af23c607ca35fc63f0c761afa36cc03f24ad1b3e31f863b05b60b34114822b0aca1afe20585b28caf1a9c8e181f28523190431e863b0522195c4da4687963a2e7416d82cd106919ee5a7834116f119ce31f863d0c7626dc2ce89ac8cb313442e287130e55195e29188f08523190431d82908b2b2cac8e78ad48523147c29588ec840f190431f84e909ca0c8428440f58c8218ec4c9863d1332146407a82071561098e330867a840f13f45a040f5917a18fc32080f50a1103fe31f863d09ca137c2c885950ad20f6207bd2130d7d03d607f8049029218ec31e89990c82264c07b8019005e1f1409f81e10736026433986570d7e03d4498815b11be148414881a281eb18ec07b80310fda00bc3e2863f132e18f44cc857701e903de31d863f132e18f44cc82db05aa03dc2b88577042624c207bc0ff0c7613a417082df01ee1f1401e80a081ef03fc26f82e105aa022407b815b00da048e01f810e81ef18ec27282e105b624c444280f58c7e18ec4cb823f0c7a266414686411326078409f81490c62137c17082d50852048c0538851021e1a1c32b86cf0ef2081c07a82c30db619643b085c481eb18ec31e89990c621b6445180f501ee25a44c78263090a180236cc63b054203e44b446878c7e18ec4cb823f0c621d7c2e241238c7e18ec4cb8429047e18f44cc828d0c82264c1cd81e1027e03fc02481490c62136417082cd04121b3c32b86730d0e1b6404a80d5058601bc05b8123026a228a467c4e905c20b7c01780a281ff18ec26f82e105aa22f407f811310a122f6320863f0a15221607087ec81ff18ec44289310c7a2664320899309d20b8416f815b030a237c05180ff0f89221631f863b132e18f44cc82db059a07e42bb8885172e164458e8565173a20d641a8acc910b18ec31e89990c8214644c948358456087c03546998d321dec34347e38cb61d3207fc0ff032a1484025806d13f51eee320863f0a1600c428446f38e9e1bca359c1490429156e33086b280d701ac085c6410c7e1422035c63b0c82255c31e895d00d6251c28f810b12a20bbc5a0410b8ab6006427284e9064218ec32089570c7a257403589470a3e137c17082db149e03841ec87e301a229bc20280c880d701ac0858b970f7618ec31f863d12a2163c2b48b8116820f2452747bb80d6042c5cb855b003218ec27484e509be0b8416d925906a6293c07083d90fc615a406884f114de0cbc92f410b8c7618fc4ad863d12ba139426f85710aea0f6c4a8406b8ab6006431d864112ae18f44ae84e909ca137c29088bd119e49c43dd8359009201ac41a888512a249cc4a6810aa4e7156c00c863b0c7e256c27282e105b610a4939410b8c7a18ec4ae8293091e19044ab839b03c204fc31f895b0c620b8408548858c7a18ec4ae8293091e19044ab839b03c204fc31f895b0c620b842ba8421021717143af87610cae196434c86750e56042c04a84d101c6047c03792571109156e31d864112ae18f44ae84e909be156c28f894706a649ee0208358917b18ec31f895b09ca0b8416d824524fe49ca2adc63b0c7e256c32089570c7a257431889cb063a49ec2ad874b0cb21d8493f88bd12a215d421085c4917b18ec31f895b139649fc18e864112ae49ec2ad874b0cb21ab45a0927d08521f8c01888bd09fa05ea93fc243048a)) (q (ReplayFast.packedGroup 6 0x191242fc76d249d1c36392870d076521462ca821f04462992424c9050ba6248241ac63d0c76245c48a882b8ba617448f3459d8c2214f21cbc63f0c760e5c2ce859b0b3223da2cec63b0c7e0e5c035859d12351cf63b6873c903f0d6c1954819929e05ba3f9cacb043e2c5a3e6c3dd06011f1e5668b9d043e2c723e1c63d00d624dc2e8893a8f6b175c2ea802c8f6318f407a89670ba2258a3d4c5310f6a01cc43c4699918e14c4462468d903201343d446618c76238c274832309be0d5c32088d511c22314299874a85c30b7c03782cd03960c8c26f84d905aa09f423d866105c223fc4b581bf0d310b8619184df09b211ec170806f24ae0d9c34c889100ee240a330c32309be136423d82e100de495c31e863b0d1a06fc1b38673122e245448785d30cc11dde1a2819f0d3d1d8610b816e8e9b27f40cf8b928e9727f41a28b928db3234c2e988e68d4728241a28ba08d3f469c0c8469b8a6e14d43e44699952211645d5468d952209c45d546798f621f0c03b87a08cef01cc03a88768ce7190431d88a9114e14cc43a466f931a262c29088d68b0703d4320863d130e14c446a85211311017645b86410c7a244445389a100e21f1c02e805b130e14ac470457b822e15e603f8001237a19ba2aec13b0152090406c44cb8b0613c2264c63924dd124e29d832723421d0a1cbc8fb23762462199d18b03190a461d1849309d9079e31c855c83bf18f412885890b9907360f381ac82470a4c30141138d361dda087c139071a01dc085c4d110a2049a06ec12508b620d434f40a1800247ec076409d848a10a4268867701a901a621880dc80cf02740be8036805b019c01e802c80cf18f431d926910c6043c31e863b09ca137c16d82d507b626ac03480ad00cd01a631e863b021e139426f83db135618fc4db82db05aa01a4529405f8d4605b2016c05f005a042c18e810f0c7a18ec17084e509be0b6c16a821501c20ccc1ed89330fe6294c05589aa80c3090c0bd405f805a18f431d863f0c820b8427482df00be1f344a880a080bf00b402f831d00be02240c2803680bf043c31e863b0c7e26dc27284df05b60b54030805f14a60f6c4d580698af6019e109893280cb15b48d9405f8c7a18ec17082db09ca03843f9810f09be048c02f40618c7618f417082db09ca03843f9810f09be0b54089806500bf1d2c431402d80be18ec31e84e905be0b8401680a10f9a137c16a811300c2218a032c9d51386022c506405f8c7a18ec02f886309d20b7c170802d01421f34030c63b0c7a0b8416d84e501c21fcc08784e909be0c841ed89851356008405489c280bf18f431d806100be22ea030c2e10db1017e31d863d09d20b7c170802d01421f343e484d90082017c030838311e226644d28523130100b631e863b0c7e26dc085882b0216077c1cb863b0c7a00b43e6813f003201943988679012e0264034874d0e9e1d9431f89b70c62019c4608031030a1fcc21483330b8901a602487c90c7a18ec31884e909be15742af867310922cc2033c1711179019631d863d005a1f34085839703be1f2431887510aba14bc0e6402d8216077c00c810f0c7a18ec31f89b705c213a416f809f005e00b402488c10fe6090c09e842900ce01a44d5829111e2019443180a909920364145868d12661cc44ad86b1029205ea148c63b0c7a266408787c90a4615e2034c10f23a9019e31e863b0c7e26dc2148049021e139426f806900ce23c4431828f05221326054848b0d310e5e00c810f0c7a18ec31f89b70f920b8427484e509be0b7c26584c907360e5c3e68999013e00bc016806900ce012446087f311e2218c121828f0d321d2e054829083bf1f2431e863b03be0784460802f0f9919ce31e863b09d213642978369071226920e6c4e909b20b7c16681cc8667043c31e863b0c7e26dc27284df05b60b5410a83db126615ec4d5429187b626aa0e6c389039a18f431d89a50f9224a429a863d0c76269432089290aaa01d4518420f8ea2081e398867883b707841cd8094821f15c431e863b0c7e26dc320863105c2137c16a810f0216081c0898863041e1fcc12284290b8a1d843b1867503b6233c28541db827600643e4863d0c760b7c16a87cd006607841cd818503b5083e3dd810e840f043c31e863b040e1eec3f942078092043c00c85710c7a18ec31f89b70f9218c409e8245085217143b087630cea081c93c87cc840f18fc087810b0c8200bc28541db8132012c0d888f0821f15c431e863b0c7e26dc31882e109d2139416d80e10fe6042c0ed80b7103e0c84199863b0c7a1fcc17084e509be0b5401f810f10c602a44d583d9080a22dc06341db821618f431d863f136e15c417082db09ca03843f982450c6210a42e287610ec61d2c10388bd0ce60c0c4d287c9072203fc31e863b0c6213a427284df09b20b6c16a82cd041e056c11488f1129a076c208855f0aba15a4148853509e22664494920906a519ce31d863d05c20b6c27280e10fe618fc33985650b6519ce31e863b05b60b34339484986960d644cc482b8486091446080310fe519ce116867312b91ede20280c68ce718f431d86730f6e26b23e2c5650f8a0f042c7481f827a091421480d511be1712409c56509e11ede05e8a788f5f1ebc42f884901d6204a3d7c8b51132039c4be479b8ad24662199c2df05aa06b4199466181d6) (ReplayFast.packedGroup 6 0x13dc90484f51f2a06ec249835b24be0c1c1858eb1063a0f741118b731849490e0048c1e8927124c28d85290a76063c32a8744a4830d8c8c386f30655473e202925f06120e748e75229801219228e7c30923760c6c8e75227a386192a5f7cbef0012001470f4bef984a004c5f752238ade0ef41dd83f3239d484e1358f6c956f092c2e6436f86de0c5c1834a898322109636481f4848705bc0b681b70b4a168c212861b04862ada119c4f509ee2a22117c233058e08ba908c26b2401482e0098e1c884346240b781b30841482627a84f715123f548fdc56f243547562b783170636473c8dd83bd07fa0f5427640dd89460372544ca891fa11bce21f83dd23750c5618a86f30e4d473e230846909d946f60088e30a37715bc1df51b5800a192a8d9c1f903e546be1b183270dea469e8cf9186a31b0e7c2b1499b9336168a5d5c32b16f348941d84b5796ae0c9a5b7cf6f0796384a565c3cb075d261622a89848ce319c435d4abb8d560eba544cacb14de13dc28e81bb15122dbc27a849306ce2aea5b9c9b11c3d2dbe0dd83dd07ca13d47e6830b06b6124a544ca6f159613dc28e81bb16de14a428d818f0d6a1aec39e91e9151214ea5b7c1bb0a52146c0c78b6f0d69147627a8fd489270c9c24986fd0a3a17be32a818e8bdb17bc27785ec96df462439e816f0b3e14e25abcb570df12d860df818e96af477c1d74b17800e193a56ac22302dd2b4610f895a87170e2c1944acb89ee144427a84f324a23f5a563c4f51f752aee6c4898100863c9a4cbc4f51b1110868cf8755132e0c0211dc21f05fe017c37691c323be1d640f983af076616942d1823b0892186c2108ab78b8a1c4c3c44ab1837205ba546d18d031d2a2619283b28e071c0c393499b8b76266a12ac50d0a120954217c42f0b9929e627b8f9694df13dc532c4f51f29297622a8f3894a700540038c36945b002c3274a0d8372063a04dc09b006d27ee1ee830b06b60cac1938455068a0d047b6803f1a6927560b8815e84e709cc30449c386ca46d419349b785fe26d647c83ae9363034400289af81821a0c32549ad8c9e1b2c0f949ab8ca6269637e832693430014329427384e62682304c5670a2217cc2f886250c120b8a4d1c1f301560eba4d0c27505c51d7e3af92750c01267e002864e933b022c02b499b875e07cc4ccc3c103f2164a4cbc35b0b4a183c2ab49938656262e1ee898986b60c2a4c3c455060e0c241ad83dd130b0cac912872c93031154913872c92fb19ac35d49718796080c3bc485f8366063a3d4c08b0006192433480568ef709ac4b1476d84d61d8e0fa81910eaf07e40ca81628e9f1444928410f8552043a3a0c64d0f191ce642f86448e0b1c141b64737868a0c9a39ac45504d60cac399c1f70d9a1bf2398c557087e207a396c45507651c961b283008dc70a9c92040dd8272037236ac5370f51027609e809c8abb108c2ae41238c6a048a2e2c6370b89170e31b85c28c3318cc30c461b8c66186a30bc6330c2d024e09f80928b8318dc2e04099827e026204ac13f0129157e31c855e81b304f406c40d5827a0352069c13d01a5035e09e80d68c0318d430046058c6a1812301c6350c05005e37180168d871b8c361469d8e621a72329c6d50ca51b3636a86cc8d2f1b5434b46858daa1a1234ac7250d2919ae392866a8e071d3c38147298ec61ca238cc7630e311c563b187148e3f1dec38f46938e821a4a33fc7410cfd19a63ab86688ccb1db433244ff8e7213fa395c73709fd1ca639a84fe89a31ccc26847278e5a134236fc72b09a11b7639484d08cbf1c9c26842c38dbe0b0a321c6dd0585005e32f80168003190c00046538ca60002322c6450001049609c8124812f04fc04b41278272049a034c14500d1076e09f81da849b18e493b4211849a08424b6c69b2415028e0a380a2813f051c04f41118286044209ac141026904c60a081308ac719042b140e1828a0382306c63d0c1918be31d862e8b9b18fc2e6412f828204ba099c141026518b631d862c8c5718ec31546298c7618a2305c63d0c151b6e16186db0d5b1d8c356496383ee1b240c846e18586134492186e08daf1b5c161495d85861b8c370495b83ee064c364d2290d9125561bf830a872f0cac1c5d22507650e160e081bf2019073e1c584d7070907260e482c9039d01ae035869b072d25462b484f09293252456848a78ade13c2035c06b0c7e18ec45346fb8bc2488c37d464b8c9600024a5c25923c92526590821f174d24ce045807c9253115c1d8491b842e0f7440c46718e4a19c248cc3eb060123de22b83b280d718fc31d88f7235e01aa47bc5990b3e252a324c64900011d663a087588ee31d043b848a7914e2672478c8f711e22d8248bc6410c7a244429089148f0f1e1c0dc81c115ed1e1e3c38ab692270c0447dd19f0d6923de1b3836916ad23c61b28b728f871f0c3da863d00d61f0c2e9895491db190431e87c9135e174c4bb47218e421cc43c648bd917a1baa39fc7570e7d23a622988dfa37e0caa46ac02d119f14643e448c789fa2b0a462c459065523062798b86917b1d5c39f853c917705bc45ac64f0d5122a64d189130a66267a453c9490b36266a428c00103261adc324459590a229742ca8221157522662f09211076521be09480cc90c71a6c320863b12da14cc4b8486186021ba600086e90eda))) (q (q (ReplayFast.packedGroup 6 0xd6c2f7882b235a2e82967c40b04554b364bd80e510b94b26136895aa39b116413891e6931b4b244c847b18c7a03d44c685d30f6119be320863d0cdd27b616f82db05aa0b348e6834513da0d048e652cb89d2136416f82cd070e072c34c52c98c7e18f44ca852111b54b1e22a83b0a58b147c2f752c38f92147c01646718ce201fa4fec88f110202f43ea48ff90c623fa330c5230a42259a2c1c4e909be0b7c16a81ad06ae198448b858313fa06fc4f24583868a067c2c18af68e9b0b7c16a81ad06ce2bdc3a687ab00ea230a5d3cba700ca2e0a960c5ff0dc1191e1b286468f0f1e1c518526b8c8218ec288854f0c8218ec16f82cd06fe14440e28550953b00f40d649dfa4d64b0454e819f13bd4b060cd81a113c9152e26f82d5007a010c088408589d213642a58085070d2dfe5bf834116a54afe3088ba4a577087c40c4b5996b20c9a94fc0030ca12cc65988a85158546964cf91a4a533137c26c83b508e949be36691c8884305c421045ef8bde0c9a512ca2515ed0de6320863b05be0b340e381c506f2153a925c1c102d52e2e8d083289093190431e884891c718f4476853311c6240a5b3c4e905be00fc04f4905a4ea1b72471c533120922a647186410c7e18ec454491d96a618445a749058ba6247247fc8ff0c8218ec482890895fb16543e14a5d971218445c54a259602184457e49058a6224121c5c4530715266e45a816c924f23c4493488586ce0d8c512483585be0b6c16a82cd110a20d450e922d124f1e1c5424835923e20d45428ad8923f06fc0dd8a18910b2b9c442883516cd0b8658082e1147123ee47d818e8d33190431d8698921b000c327478b8fc61e2a471c69b0c8218fc31d891f0a62249a470c53112191a6647086991195238634d86410c76238429988e2930b09b44b142c1827e1c9c36f865b0d12025c16080d89143137426a84370862492a427c49108f5094e45080e5109d00c6018825301c12606219842b06091c362b7847107791ba637482fc8a1b0c342864067815e14bc11984f5255a14a48168dcf0376124c1b190fd00ce31948608e6d043e001445d4529815e4ab427a898509260d8c29490291b96010c7b28ad1217914a6057898509260d6c27984f504660c2c18383dd063a1c342948981133630547b7856714ba1c3c1d783c1253207e47ab8e13253e4a5252ec9a11c25266e057898509260d6c18583dd0e1a4ab427984f5008637542b38dbd043e05bc35486a723d2470c3ac899a8e1b02bc24992ad09ea366c95f85298a520c940c7870d0d75261605781bb14ba13d4814836307ca261479c92ad0086366a52ec0af255a13d40dd8d9b257629741ad830b07ba49bc95fc981257b010c79c52bb815e06ec27a8233255a366c2978067186e1bf44d08e308113022402b4a5d864e446401f84f514ba0caa95cc363064d4ade0dd8ad0a56b06ec959c36309254ac60af8161032a07e45444ad184d62b42957c4bf07014ab61b392ab837e124a954c601254f49d492651b3842e46ca121c73f0dee1adc1b381bf249e063a11dc259254902be057823b04854a963288190a547002c08080590cd21922910d221064d4a760c2831d2412057c18381e9231908ee11980af09ea4a74818821f254608ec7b652a38086374c950c1b923ad4a7e8e191b4a53b13d413590311eda010c01f8dd31a6a39c40dc929b833e002c948529982c2141c2c940afa3f602ba94bc47123754a4e11081f693ab06544ea49f786b6497a4f9c64b0d2603ba364c9f713e60b8a057c0af0d924a0411984f5252605c40c28c6902d6462494b8e70a5274a4c8625297800a191293ec5670b1a17c2364c0af24fa08cc3a784f509e6431c10f81698d9205c40b45295843e07ca0b4c1690d4a1a9c35b91c3031e1d5c0f95293843e1b22490c52512414a46328818ea51f13cc69b528d881a031a945c3450682347271ec3c71c7944661a283411a111b260b0815f03f206540f986c9031d02be057911893f707a42b1442183f2058211dc21f242209ac3628963231206544ea816c815f27ec0578421250206dc11d824389ea431211dc3e50466173c10f84f509e6449c11d856704861c1c9454243a33e46243aa830106c2090a945c21f07ca0ebc1d983c108924a2c0fc81f30d8a46243aa8242a51705842c981710b7605b42d187118eb21a9a210c4f5220102be2e782330a2213d4279928b24fa06dc0579251218d02be1f2821f0476108436287070c8a07cc1d783b303f202bc240841f089205841e881710e2205b43c286a70c361d642d245618ac2142a945c4f309ea14444fd925122054a262ff84850dc14a160ca815ea4ff0f9417f49fb93f6446688c84f5222d44663a784f509e644624fdc23324fe4a040dc84f51ba64a140338c69251227ec4c080431ed94a2637e89a11ce1019e18e920900ce158c943c39f060d4a161a2803d1a694a0e0c2831d01354a0627a9030a4ff1d3c93e81b909ea13cc6ea90c706fe010c10f830b1ede0f7422a826b23c949f63a784f509e640ca93cd23f0c3549de0c1927384160582938c6bb0d961db2937c3450682342401e8d9aa4d31bf432a86f923861db292cc19f00ad48260c2831d0a1908ce27b9209046613d47e68363092606ec7ca5257a37e1ba492045ef8bde1bf2927c3270a4614ea924c30b16e70f742d242338466) (ReplayFast.packedGroup 6 0x2cd427484d905be0b34032803d141e0e1c0e58367037e242a032c59901ea136416680f90262190431f84df05be0b540d6811100ca263207cc05d14c2166459a84e909be136416f82d5059a00fc021835713b206b409a8b67141e0d143dd405d80ba139431f863d0a5622e4017859b05be0b542cc80f90c8226cc29188ef035a49ac166803d00b615fc0e587cb146201c4492452b8c7a18fc02e84e505be0b542cc80f90c8226cc29188ef116e06b2272c59901f2017401786410c7e0b7c16a851f0a5623ac0d49209016e017407c8599166a0d0427282db01be160c4e480d101f2166459a8341148d198625782ad24a5166e3e280f88b07190431f863d0fde147c3f840f989d2137c1a980f88aff14bc02e84e909b20b7c1668387039622a207fc5310a6617ba07cc05d0c8218fc4c885990c7a14644ca4085842e0f744b8405d805e02dc33d878701f20174042806500862d9c07f926b04fb0b7c16a81ad0b3213a426c82cd070e072c13e89d114624b2c0cf8a1c84fb13a426f83570b322cd43a6858281ff0b7c16a81ad09d2137c1ab8599005e2cd426c82cd068a274493583870396160c41a874a80cb0b7c16a81ad09d2137c1ab85990c7a18ec26c91a90bda11dc03280ff04a7190431e822d04a619844b242538c8218f41298521113e0394426422d91a2206c072886a80cb00bc03282df05aa06b427484df06ae166416d82cd14fe2a544c789dd0b36067c11688cc81ff27b459a40858f8603fc5048b350d46137c26c847b153213a41ab859905be0b5416681ad160209f41eb819f0d3603ac468405d81f21e1c07f86410c760b7c166803f007a01741708969153228e408b857f010a07142aa408581fe0b8458084df09b211ec54c8599166a190431e835b010a19cc0ca8ad9037221ec96288788ce7166433986990d371fdc43680e910d11a66320863d0316224c29088968ce7166459a86410c7a20ac43d852110f115fe59a859901fe190431d8551234606cc1ad807f23ba1bd45bf832685c349ac01740638ade03ea02ec03d007e2cd42cc802f00c60b8402e87f285c3018c26c863d0c76137c16a82cd075203ee23b82770bd9018e27484d9070e03fc1708b3480bb00fc2bf803d05be0b340e584e909b20e1c01f87870cf6166459a80fb032a018c34c86731432045c02e8a7f0a66232a34cc5990c8218f434d853112421f6a07dc2df059a072c27484d9070e166426f869901f60d4c41a40fb85be0b340e584e909b20e1c2cc89170a4e25b207cc4df05aa1f1c07c80fb24a920d634d91ad0fb503e631e863b09be0b542f680f924a91fce5d380af15ed1f6e320869b11c11f1e2cc80ff0d9d1f162cc80ff16fd1f0e2cc80ff166a13a426f82df05aa00fc0218b01035a0d5c04f86a3141228e43ddc19f10d61eac3d8c07300e217ba3c3c0b709b20b3409a804302611b3e27a8b528cf723542ccc67b01fe2e84017859917022bcc935863d0c762b34932857f08e217b458e87c704b2256a2ccc3a901fe2e8431f863d09ca137c2cc8b970ace47fa2ccc6cf0cf62e7407f8ba1166a18fc27484df05b60b34566822b0f8e1a1c2bf8599007e0d5c4f689428d9f2c7433d87c712e2293a33dc0ff174200bc31f863b05b60b342b586bf045216d2337cb9709f22d022cac4f5169d03d696180f487af190431e83d711ae239c28f88e487af0654320863d232a19ba07fc0ff07ae165455340ff87ae03fc318c4f509e62d222cac4f507ad03fe1eb802f0d9e253427484df06a6190431f8509063a0b6c28585cf166a18f427284d905aa0b34318856901fe163c070815b04f219ec23d9299019200fc2ca89ed1282251429088cc8cf71b3c4a6879b15f918c601786cf129a13a426f83530b9e2cd431e84d908ea19ec2298631171203d43f985d1128919ee01786cf129a13a426f8353166a1e1c3d887c3068219ec561821f16111e1e2e7896887af173c0178b350c7e137c26c87bb08ea2e0422983d7163a1b3c3c38b9d0f8e1a1c4a987c30b32252a1ebcb351702114c26f85cf09b211d45a0863d0c7613945cb83d7078e26a44d385d312d225ca3ddc02f0c8218fc284831d139601945a0800909f22e5c07f81f9163a1f1c4d647878c7e18f43e2463197020d0459c41898ede1adc0c8852b0bbd00be0c48a9b005d083e1388192831323244638b350c8218ec27484d905be0b341c181c50aaa22143c3883515ed00be16a82df03522cd4320863f09d2137c16d806f0c62142c017818900320d4c01e89ed13be230c3d580f511b20754299839b03ce083c04b4631918e06cc3188a85155213f459846319192231c26f84d90086499c23d82d505be06a459a86410c7e18f431884e909be0b6c285802f03121eec1a9803d13da277c3d587db11ae03d446888db11ba236409f839303c210a4122849f090a0a8c14486e09193232446380430afd00be320863f05be0b6c2858509005e0622464c8c7166a13a426c838323d622143c38ae7124e28723c3c2df059a0714320863d0f0e2a14488891516ba14844644885966a22144788a309537190431f84e909ca142c54d8508918f190431f84e909ca142c28488c71537061419048c7918e2a6a968c3dd042e017a48fc21d03e5232e320863d122a23262f7851f12211e1e48f8786905718ec465863d119219042a885550a22)) (q (ReplayFast.packedGroup 6 0x173c3058147028204dc0a184eb028a1ebc319818d0ba222443e0897b10821fac257848f0c8615cc0ec81e103ba074c36c8977117e03fc4fd85030a0a151c4bc896112d610a4010839900e61c9c160865b0202024a2b9c1431082138416985cf0c1625ec24782930282224425782ad028a1fac0a387c10c6604dc3e1895d0ed21f144bb857312f214044b08399084e1b822b9c4e105a6173c305897b028a1fac21485730b891f1609b895d0ea6051c2c287c08f87050444884af028a1fac0a387c10c6604dc1208245117e25e428189770736141c0f389610ea2109c326464389c20b4c2e7860b0282050c3d7818d0ba213ac16e852f0ac625dc29980ff0ba70b7416581c6812f025c32d8642831b05040a185d70ba606322e8c1410286174409ac135112d1eee1378459118a184437d413f834e018a02ac13b027e0152127c24f0f6f10dc07047b5837e14ea3c5c62b0e9e18ba3c3c41b094a134226cc367038213623a6c309073a0c2a338c67103251d2e325867f238602d407481f48d9f0d9c46f44c1898218aa35fc3c907611a8e27a89f88d330b640a082cb028a031496780c68d2f187c2a7468787d24792342cb2509f22c1233dc30d02e2143a339c6ef05f919be5c284f9166d19b6541864189ea2a2a31fc4f515e118f60a081450f6d18ee2e385908c631a244914609852618022f5c4fd09ea2aba2f3c5c70a1d170605381f08b37101c11545998cca19122c0c31d060d094628582510b02084a0d7cac9044629aa0d5c1ab05a206ba2cac36510c116160f0839b03cd105e122842901ae24c404b4413882e135420941a7886610ac18441a5834a069c02e458387ce0eba2bfc2bb098204ca2bec5ed0be6159c3064065896201922adc4531755152e4828600830306040b045418d2e1bf2295c15f052e0582291c40b0191146e22983b289df12fc31644ed81a200aa274c453072d139623691ba80cb10b403244df86ce0caa26cc32b0cda01fa267c2d305ba06a225ecb0509fa2a7a1ebc4bd025d0de606183010d0a1bc219bc61f0b650cbe1a0832685c708744cd42e1898e133426785d305464aa216fc4070ada0eea0bcc55b12ba086c0bc423f847e15dc2e042db8a82158a16ac563059b182c2888299a4a21832148c40b06150a060ae818501c109fe2c2829909e21444305402d805a475213ec02d239d09ce016827284a700b43044131805a488a032c02d0521018e01684ec80bb00b4171402f84fe0b14140402d805a00bc2b3832e805f00bc01685150c7a18ec16a82cd0bd217ac2398276805b00bc03284ef0c8218ec0988063005a1f2428c806500ba018c2b2868680bb0b54166827900c600b43e4805d0a322e5a02ec05d00c600b413e82530bee2bcc1368b1c84fb0de45c9425380c618ec16f82cd04a62bec0e38ad303762422129c63f0c76018c4c185730059018e02e86410c7a0b7c16a82cd04f209f41708af3163a09b419b82e115e601740328063163a09b41298565172e0b5416682790c7e0b6c2e891f30afa084c49742e180ca0b84031432da3d20ec213ec06500c615948cb4063a38a289402e802f0c820b541668611173a09e413e826d07ae174428c88ed00c6218c196852512c9018e16f82cd00ba18445ce83d70a320b5413c81c700c50f5e512805d04fa09b416a82cd04f2190431e82df066f25fc29981c7120d094e032805d07ae094c2b4856d09b20cdc5c986111739136695f8bb0866f0f5c03282530ada289402e827d04da17dc19b427d84fa2c8219bc2d5059a019412982790ada0f5c320863d05be0b6c4bf81c70456241c49d85331291094e1eb806517020cdc12943d780ca017401683d70aca15b45c385f717010f5e46a868686f317dc5d243378aca2302197c6310cdd0b862b2863084fb1844595425394ba2e0a0c6d2cd116504d6073884680cb00bc320863b00ca144c098c3790aa103ee4ea818c80cb03ec0328b9315e6017416f82d5059a2c7413c826d038e23fa07dc06500ba2bcc16a82cd163a09e413680fa8223489c0fb40ff920e24242e8890281f72e4c017863d0c760b7c16681c724ca242448385d109e20cdc471406580ca13c207ad26d03510196032802f0a262d0a035c78b03cd0196278805d00ca01ac2e888ce80d700b402e80650f6a00bc320863d05aa0b3413c897f0a6225bc197851b12cd0196279805d0c7e18ec03285b30b2a18ec31f85b30a5e00bc16f82db059a184407a822b038e01ac041c32f09e1019603284f5123a2352032c3dd00ba18fc31d85b5042e019457d8b2924c6476c5c340658c7e18f42c791db23f1018e42487c880bb1b3c5d0402f8f8e2cd4032803d13da00bc032804300c613c417082df05aa00f40d6854b0b32472c07a805d166a190407d925f2336020c2f3825313ba2a4453f819f01fd03ee02e802f00ca010c03186bf05c20b7c16a803d035a16648e580f5166a190426f84d908ee0f5c8ce811101fe067c07d40ff81fe2362088caed08aa29fa031c63d0c76137c26c82d5059a018a032c02f24d6019207dcb350b3227940338a0281f3067c0c7406580ca0b7c16681cb0b322cd416a803f16ce06b413e8345235a1d2c4f281bf13a10196017805d09d213641c3925f059a18f431d84df05aa03ea02ec05d2396019202ec05d0b322cd41a08a6880cb01741708a7314c2) (ReplayFast.packedGroup 6 0x51c3e081dd03c222fc2818976812702440a38141026e050c160809301ca0a1c3d18097098613342638423083a109c21488ab115a226c45880a701ea1ebc0ef821112ba07740f088670a0a22ba108c1410482141c43341df89ce0b640a0878f0f0618642cb85cd0ae2161c25440f589ce136c16c82cb0b5203663c585cc814f05040a1829d0546220c2a287ae812f050404980e5028e1e8c14382c101220b6409b814305a603d4433801f03ba09040ef87af012e22bc31c839b04220a744418545116203644a38099014e19d443f87130d5a171403085710d65036612081dd003e05040a182d305ba012402581010d3603640d8868b02921abc03042118482077400f82c307da081c1504097828e05043d1813709d60b742b1854305b622940438877072619dc14f89b9012d077e1608241028e050407287a303ba007c143813709d60b7431982a307da257416181010f1e081c04c84c50736186c457852f0ac503d60a0809301ca051c3d182c1012204dc0a182d309c203d410882bd0472091411e8883116221fc28188af073615143d781df0b2e16b445684a70c321e3432685730b57162430641df8282050c07285450f5e051c3d1839b050e139c09b81df156e15cc45985ed0ae22ecc300877f0f021f8c32686150b09151627384db059616ac3c58ab68423024c07281410122050c108829f053a0a8c43b88830f5e0b6c45785451166174c2e885d585b20b2c11545d18c3e146628c8b9e8a8b0b4c270860b0957076430642db89d60b742a285628423024c07280f5028e05043d18091026e050c16984eb09c20b7410881d303c221dc45782db0ac6141429785470a8a226c45287af0afa0e64255860b0c3615cc3a042118126039407a814702821e8c14382c1026e248c1618689040e114444d82110a0e22c2254c6011165084604980e502820b040a387a3026e03d414389230d120b0c103845111361414457895d0f061da416984e1042218342b885c48423024c14380e5012205040a185731166048c30085770a4215c443f82110d3511460108399088f0364150c101013103d60a086390c6e22bc28188b081270b040a38141026e050c16984e110161e64150809310ba183407a85890b0e20bc42a8283047a02ac21189bb07da205c281885903c2248c34480d90042141c42543ed803e077431880d881eb050c049885d0582216c12284290286216c31b84e105a6182c30685710282202c15081470f3204dc27582dd0e9e17142b1876910b207844ae82850506207407a882e83b3136c16585e310261e2a049c1410286202c15081470f320b0427585f50512024c42d824508520fb42f6844703b2074c0f0881d105221642a289fa888f10a4122863502860b6409b82d312ba1da42e285710aee084c41743ed8286050404884db05962e7c1f6862b0f5e05040a1880b095e18d40a38799026e111c42c81e10736257437087690bfa1712223c1410286202c2578635028e1e6409b84eb05ba158c297861b0f121e343c7871312ba17140e985fd105219342a3839310a50fb631a8143028e1e640488141026e13ac2cb85c30eba1da43c2895d03b2074c0f0881d105221644fd85450a5e185c3d740938bea0b0404985ed0122050c0a3879901fe2734010801f1096141c40b40ff828e051407f8507006503fe0a38145006902f601d801f1399024e2fa84e709b60b6416580930c5e18ac2e685110ace17c2049c2890c6a05040a1880b0542051c3cc82c1012204dc27582dd028a165c2d585a91066032c05c823914f6187c2b1885914be078413586d70da20892048c4db0282050c16581450b9e024c31580ff0b5616a4065809107da09c416080bd01ca215c41980bf14bd02f60a081450196220c45680bd14bd0fb60a081450196138416985cf0c1622444bd8975126e02fc53685f70b8e29d2048c5cf09b60b2c31585970c5a1384169860b028204dc0a2844708ae114425485b1026a18d404880e70ba227f4447841d01af1b7c38c83ec812318d40a081450196051c09b81430ffe1e54418883f017208e4152841d07da29b438e87170bf61a3c36b865f0122035a254c1410286175207fc09309c20b4c2e7860b0282050c07f84a90bab03ac07485d5102112a62e784db059618ac2cb862d028e050c2fc84a90ba2039c3ca839b0726210c2a1883a895312a42d84643828e05043cf81e1112517e60a08143112a039c42241358282050c09a45d1828e05043cf839b0726224c2a1888a8b6305040a181450fa2039c3ea44a988a2111c134c1370319097e0ed810101a903fe2e784db0596024c31585970c5a1384169860b0282050c07f826f04be09a42e884a910b6039445844a98582165c0a38137028618dc12284290b861d743b287690da21f8c4ae85f9031a190c07284ad0952046c3cc885310ae08940e9854d0b622082321c52f028e05043d1858503a622bc2a288768bf314bc0a381410bf203943d18585072622bc2a188a48bf314bc0a381430f3216141c988590a86214a2e8c27109c20b4c2e7860b0282050c2b9885d0bf22bc22b9c0e5091e22ca160c141028605143eb80e50fa5063631b824508521cba07fc52f028e050409b8143028a22443e0897b10821fac4bc8635091e091421485c30eca1d9c3f1858512ee150c4b584ad07261932049c4e105a6)))) (q (q (q (ReplayFast.packedGroup 6 0x1ffc2438137014e134413181470f3e041c445810505b621cc0e98075017a0252082c141012e14bc07f80930b6202742fc842902861ffc2438137014e19343a88104820f14bc07f80930b6202742fc84290282050c04b87ff090e04dc053864d0ea202a4082c8930c86079a081c68f04c6111a072c5af09e10366317862d0b5e036428a84f081b3136c275838108062da2053c0970282024c24f888b0152190c24e888f0b6202742fc8429048a051c3cf81430ffe136c16984eb09c20b2c053862f0c5a165c2d785c30ece03944438303255e1454409860d0be1029e04b86430282224c04985b1013a17e4214824502861ffc24381470f3e024429780d50b0a04d43a887490526081c93a8103024615c42bb851f0a4221f444480a70d3502a627582dd0a86158a04ec0ff0282025c04981430152036404e849d0942223c07a87ae81ff050404b809102860b4c27086330c6a26f43d784ab112d03660a080970286024c2d8841d084e223c44380f50f5e02f428086430282224c05481470f3e0b74165850710ca007c04c82070ea2079c2978533038e21ca05ec141028e1e7c0a187ff09d61384024804d06b22222054c141028e1e7c1cd839911261404443409d812605040a180970ffe121c0a3879f0b6204dc32686dd09a21e0490b865d04c61a3c04e88930a061404432888703ba0904228409d812605040a180970ffe121c0a3879f0b62024416984eb09c2078404e85710c1a04d4091851f0a42222434d80a710fa04340248358814f05040a3879f05b20b4c05380490132007c10a815b10c9029e27584e106b102760a081430ffe0b4c2708609112e18342c3888d01520f4427a8a4c812f024c2d88147028204dc0a182d309c2039c2518795013a1ebc31980a710860e6c04b860b0c1a15f42b88515017a17e42c38589107a20b4240842301561b74525865d08aa0f3a05ec1430126039c05384a3028202743d7863309c20b4c04b860d0ae2182c2be85150b620914214814702861e54421839b026e13ac27085c50ece193424183531071025e0a381430126039c3ca80a710860e6c0f08141013a1ebc3198097094616c40488137026a17b42428b9f017a17e412284290dc219342ff87670b8902f60a381430f2a03fc4e68021003e20dc283881480d701ac30d40a78282050c04e87af0c66025c0a3809301ce1e5425185b1012213ac16e81450ac614bc06a861b026a17b43c4878d0f1e12145cf8713014e17e42818501017a2052053c14702861e5409b82450852171432685ff0726257441d81d30a8e208a04ec097028e050c04980e70f2a128c04884e705b2050409b84eb05ba0274421856305b6150c29f80d5104620ec04380a7026a074c0388393145628dc31a861f0e9e28d42e68a330bf216f42df92c0813b050c04980e70b62024427384db05b205041658145020a02742fc854501ea20c406580b914f6187c06c409d8a5e051c0a180e70f2a0e6c0f08639094616c409b8429013a050c24280d5108d041604980e70286025c26d82cb0c5e18b42cb81050bf2041c24288470bc6029a083c0930b62051c0a180e70f2a0e6c2518268820b136c165862f028e050c07387950736078431c84a30b62050409b82d309c205142a280f51062032c41f80b9047229b420e85c70c1a29d49448134814f050c16984e1090a1204423883d0996183204ec64d0ea2079a04bc1470286024c07387950b6202440a082bf055a047408c82a9054a1ebc411883105b6151442185f90736105c00f801b0c9e1aa40b385d315ae187c2ea40938282050c0498891013a25dc04b82ad05521ebc16d8902812f050c04988410282224427582dd013a25dc2b180d5259a0a4c247852f028a1fac04b89790852091405381470f82024409b81050f5e12bc30d878d0f1e19344ae839303a625ac2a38902820b13ac16e8563028e1f040a08891026e0b6c2a1890312d6074c25683930dc1040e3af85c481ab0b4c27082cc813b051404987eb012e25e42148245014e050c42081470f820504448813705a6138416e81e107360274966860b0c1a041406a828b051e040c083892d11a6251c00f88bf02b606a2082c1411122050c15681d90f5d0356090839b03c21b8416181050212081c45181db022e0352090c1e1024102760f08429048a0a4c04e81218242047c08d82c3040e228c12f409d8526123c1cd81e10852091437084d1023a046413181db0202027204bc0a7012605143f581431082051c3e081411122024427382d9026e0b4c2708211012e090411c823d117e24dc49685030a8a25dc3d7839b095e06c430685cd0a0e4b342cb8961091e109c33041b1828a1fac0a188410282224409b85710b1616244b992cd0916108c2a540a781260504448809102860b4c27086330c6a26f43d792cd0bc60a6204bc093050e084404b81450fd6050c42081470f8205044488091026e0b4c27082dd0586493449182071146039493a86ad12c2077c45f801f0aba25cc053860d259a1404247812302f625dc0a4839b0a42026446980490361077e04982870422025c0ef4287828222440a182ad054a1ebc2a289368423050c04988410282224416984e105160a4c49685ab2599077e0a287eb028621040a387c1026e0b0c072850712c103964518207084e1142053c5710b0e4b342478600812f) (ReplayFast.packedGroup 6 0x160a251d01103423412247c3c71ca101ee8ee807a891703cc34a86ca8533080c14c437987d608841bc44879f76004472b4485802a482a23fc01500263862211c5c9084511f61b481bf022e19c2228c6bb0321113e35d8a0c889b487403f4447a10a3dcc13590ca8853183c29e442784d60642211c3fb0241107606780b2882f05c401943ed861e0bf21e8c2210fd90e6610180b287271b343ba43578ca61d2c38783b086a30f9c39c434f879a458219bc45503b10b86003801117e50b6e0dd929085ab0f9c17f42cd87ca0c02160c42b07b10afe26984dd081d0af6259884e855b101418442a587ba0912150d1e3075d0a7e15c85b483cf0d3c0f3429b86e60ff4185429984d607d2147c4d309aa0f6a145c61f0bd10a2625b812e850f0eec1df849107b509fe1f9831b061109a630785b484c71154194425f84e24612129c31b07f20c22126c201123d091618e8308848311548e0423f8dfa0ca211ec40b061108e613592272391085610b85b6842309bc22b91e483cf0d4403141e188f2007a0efc26f08ae47b20eec3750b01076e1f38aba83b31aac1d84179846e05e20eac6330dc5074e1c787868397007c12940f583aa03d20d8c003133906a62889230831b123c30441358a221a5a091c56b243104862b5833682330aec2604031887600c2086c43f07ba0efa084c29b092e182a083c36903822062082c2c905ae08a2081c47f09a611f207fc3eb05fd03f609e823d249903d629a81e681d30acc0e240d9896a18b206ac48f0c0902f638a83d08153115438540a792b219f4000409d8ada100c1df40998c22169204bc04b1071024e0c28032812306140af401f8282050c07e801f0cd9020e2e3850880d7171c2854061936a0c0201dc3e52575007e0a3814102860244049809701d603a43c8803b101a07841cd8061003e14bc04187af054601aa041c01f0a5e01840a18093012e03ac0a3814101d21e4401d880d073618e409b82d309c202a42c287510c9a12142408811100e182c30685e30995007e03081430126025c0758147028203a43c8803b101a0e6c0f08639028a1f3c04884e705b20b4c27584e1013a183440884850512007c3d785ed05462e7c5d4851f0a62200c4028099083a10a4404880f0b9a169c0418352813305040a281430f9e139c09b865f0dc21e1411c82450c321ff44078597156d007e0a18093012e03ac0a080e9014e1fec27082d30c1a2044144848500c2051c3c8803b101a0e6c0f08639028a1f3c04884db026e13ac16e82cb0c5e18b4054856b0be21b74393851524ea196c301851f0a42200c34d8357035201240ad8099003e1fd2053c0970282024c07580e902861384169860d10220a242428061028e1e4401d880d0736078431c81450f9e136c09b82cb047a029c317859701521b7c3708713053a08fc3fe8545101d02a60a18141028a1f3c20e8429101203d440740a78126025c0758141028603a427082d30c1a204401d880d012217b428c409d80c2050c049809701d6051c0a080e90f2200ec406839b03c218e40a287cf012204dc2b8809d1022121414486010f021934211841d0852201c404880f0b1603d43fd87af047a0b8204ec57100c2050c049809701d6051c0a080e90f2200ec406839b0c7205143e78137013a16242c6880f100e091421484810cb1027627082d30c1601840a18093012e03ac0a3814101d21e4401d880d03c218e40a287cf012204dc27582dd05961fec141823d013a1ebc2be82a30a2a0b0c4ae82070f1e186c29987f9039601bc0ed804906ae06b4401804f0d35027627082d30c16159c2f184f080c3024c04b80eb0286050407484db05961274250844f089a127c40487af100a03640a18093012e03a4075814105a613840308289050620443fd827f0c19018604b809301d603a40a0814309421ebc24f88050a9a1fe414f852f028a1f3c24e880901ea203c12281470f2200ec406839b03c204dc90a403b8126025c07480eb0282050c27582dd0ac600ec250849f0f5e150c402403b8126025c07580e9014e02740a0814309d60b742b180d510220a242428635028e1e440a287cf0122139c16c81370c9a1e0435886010ae2018440080210152203c28185cd0076273430f85ec815315c40a0814309ce13842ba83db100d01862b88141028613ac16e856301aa20440a38791028a1f3c16c82d30a02141440787f50aee007c0ee80610d661fea053c141028a050c3e7842708522004280880e813b025c0a0809301d603a40a184eb05ba158c06a8811051218d429781470f2205143e78091026e13141c98399100a200405485470a021ebc3fc880f0546074c1229278812f024c0488147028204dc0a182d309d6138416e85b1012e1ffc3cf80ff013a17e412280a7098a0e6c1c988931116158c054854705aa14bc3d78873026a0aac0e9829324f1029e04985b1013a17e4214824501fe05040a180970ffe121c0a3879f012204dc27582dd014e1ebc250864d09a21e34131868f017a158c297861b057e11440818887003e141443240bd812616c404e85f9085204dc0a08143012e1ffc24380ff014e1ebc250864d0ea21d9c12281470f3e224c2e284f30499029e04985b1013a17e40a08143012e1ffc24384db026e0b2c05380bd0c5e165c0c640bd81fe024c2d8809d0bf210a40a08143012e)) (q (ReplayFast.packedGroup 6 0x233e05b8866919b0cdc46683c91d2d233622a826f022216242c28c3e872709a41e083929197159422a83370782164c0fc85bd20860e4e137839291933e6461c81a92539231e135821d0ba207dc36591e9075e0f7412281a918ed230682490990ba206a48aa48bf830a058245dc21d210e09ac410800910ee31ba45cc5c7024122de7da8fa10ba24002459cfe5002a219a458c0131d0122be1ba83af07ba0c2a456d063192242e42eec009104109a62e3856504de115c49481df0e121c3c0fc876f0d9a18ec0fb85f5042e09a42ee457784de115c2bb43938aca164c2c781f90bea07d41c985de91570ddc1854807900e1432454c21f1561229e10581808f8313d43e048a5819e032a451c4f51fc1227e94a813d240114368cf918905fa14340b544cd89ea422a1a8c4cd07ce0d4455d489b84462ac23f7c4f5228119de10e87ef04d60a840fb8fe718e61b1c0c286b70cee057a3f7c7ef0fb63eaa3f7d231211d168e2d1830d0b76143a199c1b50dc102c609d80b0827b07e40f787ee816304f405840fb866607e40fa86c50d8e462435b80fb02d50cce0b0816302e20654199816a912b10ac2db48938c6618d42ed4643843a190a448c50f03d6158a266c2f505da1332446c4f5215d222e27a9058911313d48a148878a26204a442c4f51f8518ee2b2863a910713d4726487f801e194a43ec4f909ea42aa43dc4f9202921e627a905490ef258c436c1852509163e2b285c70b1d219e8468f01104240fa432c4f521a11a1e110868690c7144c2b1435185d20d4242ec45708aa44e242dc6a92495160e1f4858290b30f2419b485589ea215242bc4f91f8d215627c90ea90a743bc28a90d4909b1154195484b8b923e62424c6530b4d2116004861a908713d472f4841897618a2277c5650b8e13ba2c1c2230b0520fe27a906e9077114c35f48398366083a41bc195254920d61c985e0906726242ce482fa44e4802415d227242114360b8850c905307e40b891d0904709bc088482184d60442196c2ef0659207627c8fa0902f13d46c8481587d20884325870b0d06470c06180eb2525204627e880f89ea3ffa406c4fd09ea13e47fd480b89ea3ff2404c1bf041d201e2ac853a900313d47ce47fd8e1e1afa3fdc8b523c11fe691b91f68feb045c0e088708fe7087c8f047f18026194a3f7d1f102c11fb628a92508fd713d482b47db87d20ebc34dc21d0d35160e22980990b060eca3ebc0d101811f561a18d0a8fa713d478247cf89ea41123e6c32505ed1f2e22a826b0e6a262c8f247c989ea38e234bc64f0d521b2c34b47c788ee007a1ecc56507b11e5627a87948c0709b430147c589ea3fb23e1c4f921311f0627e8fb08f5f13f47ce47a3843a06ec45d479f8012193a3ccc11701e51e5627e8ff484c711545bc82628f1b09ac3ca85c918761e3482c479584d645d43c68c8282230874088478d88ae16223c5c26f215d1626914864b0e161a448e185888f1306fc0c9478788a6194c38586fd13251e1610e85728f0709b408845378a6e17822b9c26d0ae51e061ee870a8e2f114c13691e687df1c5c1f7477f89f245823b6c1bb23991da635589288ecf13e46f9474b89ea1d2a3b2c4f922b51d7e22a88de8ebb114c3a8c6ab0d7d1d2e27c8f7e8e9306ec8f345c384da170a3a0c4f509f23c52397c4f91e3d1cb60dd872784da214238cc3c908a60ec438ac9a10e1d1c4e32a85a68dc713d479d46d989ea3b1a13dc4f91d95078616584e105a609ec0f046d78686335a368c37705211ace138920687b3171c2c98591092e0f62344c1170d12192a358d0b50ace42c2357c19b0ef51ab622b826f0b0f045c2c3864a8a9b15342d9469b8e0e1c3c8c486cd0d2f05b421092948d17003c32746898d06030a33bc195084d19d60df885085430fa415092928cdb15942c94661866a1e3a30dc1bb0c9e1aa435d861a8cbb145491845938b8e164a32dc35b0521196649485d58e121754387464382da10840f946318376186e0c789d502d5185e2e385b28c2b06e4964460d84e21722305c4590651182610f80988c07267c300c6bb0d961d8a084c5c702c6164c08485908bff0dfc2c045fd84da3d0a2fdc3770b0117e6111816c89df16dc2d984ef06150ac6158862e8bdb08340b145d58d6e1b343b645d38a2a229a2e8c26b043a463a2e6c21d117515ee1b3857a8b9319448c245c5881625522e1c651240d16fe12c81f68b7b08744d6407f838201fa2d8c00f19f916be10181f28b5b045c13586708b570f34725457b837e15ea2d4c8b524950df61be837100c5122e24581f68b4f115438786fd13261cb2227c64f089d16360cd858b837e4a422c4c0f3017e07da2c3c69301e5161618e89868b0747a43ad457d84d646122bbc117247115d610e91e08ae706ec8eb455d8336109a2a6c5b709df0adc277454b86360fdc184454783421ea22a2c45515c5150e1e583b08a6b0d948db453384da064a1e7c715079d14c637e92b88a4300540078cfa8a3f137467b4205801e081228cc19f00b1142e0cf81908a070d6c3e645018c3e17ca26ec00d0016387a214c4290b7108160098cb4814f081405344cd85aa23e42c144cb8c9e09ac22844c799e6003c7d444c5801e002c72244c38986003c0058e76898734ec0098ccc891f0f2424744c187920f1c74544ab87920f1c66444a98796) (ReplayFast.packedGroup 6 0xb4c16e8a9d032a06bc50d8a170463282c0dd818f0d6a462435d8147028a267c4598417137d06be26d84eb0a5e01bc1c381af05a60b741858403035a136c270803f08ed06be275852f0d3227ec16584db0a5e18bc36a84eb00de0e1c16e81c705b205040a28231035e1f7c43a88f5017229dc52d821f14c51b5616c82d305ba0b2c47341af85b20b2c118814702820d9c36a8b77035e23f2473c1bf038248b246ec36306ce288a46ac47b09b613842b7847788ee232a23dc4db09c211ec46a47c784ee1f1a29ac53516150d4e27584e106a50a2e2b5828a91b7278c4f389d713b609ac2c348d98026003c4e948d78026113a46ac01f05a60b2c13c48d38ca2255a467c00900262702466c43f04b2007a465c2d30596007c01f8276876747a48d08993076510c62188437077523266cf8da306c63672463c27104da3c92460c51123191c7e01f804108f51b7615a80c9025d0e9e19284830dba1c7c22e436d85f60db2077c45501dd027e1d3809e91772bbc27a8adc87ab0f5442e48b780161912212c26b084a109a459c1bb02d522c613586bb0d96109c0a9c15303e91a76001844e858712b4161869d024912d624884b500c50e261c48f331e56114c7944389a47a116422b8fea827f04fc1c448ada0be3cf422c904690ef1cf42ce486790ce40b481983cb1c61219e4338e3d1c6d219e1e683c920a1104e2098411085a0c1a431c3dd0a691b0e361878e813f07b404f485d8ad20ef2068c0d1000a02ca145c511051510ae248842b0962018a414c4f5202117661a183288497114c2ec4247848e092c2c8481589fa402a3edc317250e14223e5d07f0382402a2d5c3c70b551f060dc81c120e11e3690e89328d3713d464445938b26003c01c80130d351dee27a8d3e8d37010434d46cd89ea2fe2356c4f518991a6e0238cb28d0f13d45e4416782ce06540b8815c8b2718e42c9467789ea44fa31cc2e3084216f2087c4ad021d075625381d489db001427644dd801e137207ac39101e9164e27e87c1008a13d42e681b91b21162627a8fb08aef18e43198538872707042e6420787ba0c341824095840e0252198c1b90b990a860dd8df8852b058c414815e84d313d46154211837249820efc29504ed06061ba830682070dd4185403986a213f427a84f90072077c00982f505e6098c73c914f0302040c1f482a1075e09ac807869b1f59060627e84f509f200e40ef800905ea0bcc131914f002639e40c088c9118e42520c0c1811161077e0ef826904210bae19b82ef048109a60ef803909ea09a4175904510424252175c2eb016e2352175c1810b8e159401c84fd11b2164c175833118a620846214331830a0c7428742eb9f4a20847dc426983be00e427e80b704d20bac46a88bb20710bae05b88d51fb909a6465885d072644e20efc03909f2077c40a88da83bf00e427c81df04d2234c4604269807213e427a88cd229d077e27c88ce80d30f74470403986a200e427c84f509fa01a40ef800f0026002417a8c85185639ec08185770fb60baa0efc06909f208443e54069807213e427a806900120bd464282690cba3222034c03909ea01a432e88130a261e34857818188ae0e4a034c03909f202dc433865d115a115c13786ad0b121a1a01cc4fd09ea060427c80b70d9a06140b0815f03f20654034801305ea0bb417981df066249cc01c91410fb638ca198c0b7045e006445b85150cee0cc474a46778cee40fa034c1f9030a02dc2de87cb24e61dec01cc245063a01a401c477b91ba4034110877a8f97205446b46cd830202dc11784fd003213e445986cd05ea0bb417987cb02060cc611083308f971f2c43b46cd89fa13e400c88b303020846366881504211b3640a88dc830313f427a84f903020bd4366818502c219740af81f9032a077c43188b691cb0e944fd48b7a0c642e410e877a8d9b13f427a84f903020bd436683af07ba09147f046cd8e1e1b347ce8fb1043a46c2459c0b7116e22ca0c0c0b711ca0f7412288670aca171c2db85b3056e08a412381811fc1239600c88e5030a058432e815f03f216f447388638b8e204c035850f074a07a443148e7816e219c83186ad0d0d239600c88e50aca171c7ce85bd13322aea472c0b7116e219a470c4570e151f2e150826b1f550bae3f68e408207004c05b822f1c7e00240098015043a0bac3e58e5304d61744081874f0a8b4a74646410381c60ea40178103126e115c22a915c85d70874004801311c20bc4175833117fd0846108901704d6151482584550b121614620454584d6151422b87ed20c915162c385891b4e17ec62042119042084484d86530dfa15148564211904208443f690ba8423208410e845704de08442c383dd115636e2471c15f00b600da3e5cff10f963eda470c21d1ca609ac2e881f70d9647a445783af054a323243bd0411fce423c639821d04d621da46ed0411042423a198c581063a0cc449f48b7985a077445b48dba2b20cdc1e48e948d0f1a1c4108c3f0bf63692343cc510bf636da2bbc45704de15dc49486870e1e1b340fb821d1b4e3e8c68792831881236682688212139235e8308821216d164e2e3879f01520cdc36583dd078216dc8d9859291ab171c2b580a9066e0f741e092470b6e164c31082470451234e22a80a90ca60f7437e82450a8a234c2c4826b2155234e61f882118a1))) (q (q (ReplayFast.packedGroup 6 0x214213cc19f167905161a189aa817f0c3c37440b9865e27e204bc11713e5017e3c686488067139c16c814305a6138416e82cb04f202fc1c0821307b6025c019805f028a2bfc53e8a4115f209bc05c41458286051425e84f915262944080883d0fa202ac41640b982020f3441e405f82862d1c56f8a83148a080c25e8101105900ce04b847b05e2025c23d82d30702017c16582790172011401940b9828e050c51d89d314ae28fc036826d032a02e2019c47b05a60b2c13c801f087e004c020803311b6273a04bc0bf09ce13841ed82d305b2084c1c0805f059609e400f84db008e010c38f809713a627fc4f58a0506aa278a04bc599012d0e0605f868486ab09b41e68203125502fe05f805e83ab09b495240bf85a60b2c13c801f087e136c27080bf008e010c38f84cf0b32025c5828137161d025e00b801f087e025c56f813715d1025e00f843f012e2d445bd81378686470204bc147028609b409b8a21144e0d0c46880970f7904de1368477003e10fc26d813709d6193c32486bb0d961dcc37b81910326491494981f50bc2065c0ce81b3037e07541aa807307022ddc20183828b33003c29ac00b1489133e4f389eb140a278c46c826d08ee04444f040bf85a60b2c13c847b099e14d405f804113c502fe25e80bf0082276a05fc0bf05e301044f540bf817e010450240bf88ee007c21f8147028602e40ca806d017e1b2c3b9929303ea177c50081f90bea18ea05fc43f08ee1a543cc8045139d02e623b801f087e05144ab89630d761a5407980b9017e193c3f287e905e20ed43f3453588f601044f344cf85a60b2c13c801f087e133c5828b2d15b62a0400782712406290a267c47b003e10fc23b84cf15be2bfc53e800f04de161c0228a1a899f12f426785351505158e32787728a6b003c41b85351515133e25e801f087e158c5a88599099d0146028864e8b3306544ab86bb148a1a548fb4563897a007c21f800f00920b4c16e81ad0a6a480c52645358696067c46844cf88ee05040a28b3d033e258c43480b90fb111f6135847c897b09ac1368a9688ef00cc53684f514cd11d6101811a88e71664014446f842e266a20bc3c915750c8645a816a812700340cc92a48067024c01984bc8127051c0a2809306410eb6002861a86430eb4190801f0066136c0a382d309d60b741658adb04ee2c3c4658ab90d32271c02189e707062c2c50f81c506ca06e404587b2875b0c8404243858ca2083a1c0c1470282240444780710f7d01ce0a38141028601cc33c83811186012c412438180e201d444e4355887e0ca4195835b00e508c61189206864300cc190838106aa2c121c0c46f08e6017a1aac033064200fc4f3843f02820514587834306521be48ef8043018e287c1ee835507ba00cc31e853486ab2c4c52183c907590c861908417008200cc4f38b05001e0c84589843f028205143c080c686430b4c165827700662a0456d832113ce0e0400b8b0f13ce05040a184eb09c22c141aa8343045a067c58d438180662a042368b2d04e22a0421f920514850c86019863d161610fc0a08145008200f40638b0f10c6287a180c46d010b021400f41c783722b4201ac01700d900ce0a281410066031c16582d90069021616982cb008e09da01ac59b018900ce01a80330cdd020e0039226806b0c0404180850282051406280c7042e0f7451e8035038e233c52241c78e16193c21f86cb0b7e007a041c05f060200cc04182f90cba2dd426d8147028213ac16e82cb03522be45ca8ba30702071c95680871465020e18082f9070900ce18082f9070a017c1808141028a031406383dd042e13ac16e81a90ac6020c17c84e7028e13ac0a28321006600d40c285eb157d0e1627384db0282051494643018d322d6c27a8b2e83c309ac0cf8962810b05040a280c5010a031a0d7c43f04ee007a08dd22703e9017e02f804708e9017e26d81e0806b051c0a28033006a05c4186805e8177100c1434073828e050405d80730236014c3ce80770f4d046e0a3814102861e4c03b879080e705040a1804f00e601343fb40bb8176013408d40bb828e050c3d680530f2d02961b381bf0b3900860028598802f005c16982dd035a00fc23d88d52435005e00b8195035e05040a28021018e11dc1ee8ac9156a2b3c56287250daa23ea010c1470282136c275838105ba0b2c0e38087035e170426780a5004206e40df8ace8043051c0a08145031e1f7c3d988750d6a467c17e8301061a008405d80351389029616e82cb038e050c0a28b5f070a292441387df014a162a2e0c5c116aa23745af45c186ca0da45b844cf85ba0b2c0e384db09d60e040a08143028a2ba457a8ae514be28fc1b286d5104e1f7c43a80a50176218223bc141028a0314063821707ba0e6c57a810715c90e6e5068231a3162ac20d7c1470282136c275838105ba0b2c0e38087142e28bc1188a1a823705040a1882700e2201200dc30d0dd1005e23b847b082e15bc90d82d9059611dc20b863d04520b4c13b801f087e0b740d68049035e0be42678149032a051c0a0814309d605145b88af5159e2c7c5478a710ac62e3c213826b043a1aec35c87b90fc21a7c44088311272468432791c30736006c1a081170236170419580170e0911de16982dd007e06b223ac4db05a61384165827908ea007a20bc4db05a6138416587c6835f) (ReplayFast.packedGroup 6 0xf3e24083ce8363067c0d847df88060c12367c4550d9d1f6641a9292873b32640cf8d9086e7100c1b9839d06111f463c481bf10ee1ad23e3c56d077d1efe22b87f912511ef618783630dd11ee636c8ec28f6713f4761427b84f63b0a23fc47f237a3e523d3c1e900d519be10f816c820f0fac11181068a1f13d4691446b8b5619bc85143c79cba398c1e38e56881f135c271840e885f1ab462342d98a2a0ce216bc33905b20c2a09fc40b0ada04fc16f41eb85ae10bc12a81eb0a1d0dee2fb87a6827f1d3492f82bd2332040c455829b08be04fa09dc46b06f503be09d813901dd080610089ac83cb0f941d741358a5606b2074c511026a155c0f280e88f6313d427c8c848f5b102c081448d822e12323d5c2f305ea098a3d3c117112d1e8627a8c7c8f3b0d94955479984da2a221fdc00900261b32070c3fb01c11e5e3cb8013001e00245db47978f2e2fcc0018cbc8f2f002c0028bc28f2713e48b8479189ea3a8a3c6cdf109ea374a03dc08b00f619123c0c11507ba03323bec2171359164620184b3877e069e1dd830b0e9a12cc24881a700c502ee2b680ba85a3171c2b2866d092e1642089c4351129035608980d4858b08cc63341c5858a0b440e24143933e050a3a4cb6106d21af2382c36706860c9a36bc3410dad1b562a982b90a9d0b2e185874d05950ef623683bc8d87000c32544a78aae0c2c3078b7287ff129c1ff436d8c3e14442a842a9871e0db2141c6330506175c93c41c38c3a1b0c0e140f581ea01dc15487048c5712cc1c342b9857218aa2cdcce30b3633ba2c3c173043e1b5225bc21f13590a4e216806283b3003c0ec40d58526035221ed10704da41da099c4b70265095e2c38cdf1e46067c79640df84ae10f406f4747892a0e8c03143ff8b3e18621b6c4a506d902f605e877c86f715b41ff83be84ff0dbc13f806307fa0dec185471f86c61d2229bc009001e2ef21e8c3d1252510e6229826d0ab60ec438486b70ede14dc0c9439d88720e7403147058e8e049a342c6851f8d198609480c4895f0984257826b04da049433086188def09ac1368f8e8dbb09bc08d46d583fe4742364c1ff1ca51a8e0b9800706411a660cc800d25211a3636e81328d0b13e47dd467989fa419a2d5c5ab20f60f2c722466f891e4202320c6bb09831a54078434f8cde1904260834e8cdf445489083cb1cdd190673784c11d050dae1c6832506d518fe18e823c8c7b0664685463b89fa406a317c4fd1c6117d62cc8fb08bd729947ce45c1a1860d0c86a45bf8b3634ac1358cee8b3709c41368ce48b3313d47d445878b0e06840cc8f4c8b0f33ac0cd8ce2879f12741d58419079e1b7a1d3c49f071a0e9a29ac4fd2215140627a8cf689d742541a1907c89cf0b4416b821289c312cc18544db95aa045c90f40978016040404b41af818e033421b81ae899f04a406342bda4be4664202827d04a612cc15e874d08c6018a25ec16f241a030a25ac6c50e0e268a23bc56b0a22140215ec3bb057a0efa02dc091030a016c215c31d006d0ede27b8f2686fb0c04791435389ea3fd2197c1b90ce10c0627e8f4685e30d9427442dd887e0ee200bc01709690b6600b842a827f005c09f42d3802e0df20f3c01703cd069600b81a480cb005c032402d802e00b213ec01704f909ce00b82728263005c09842cb802e496a031c01700c5017600b805c84f30d94374427787ca270a11dc12910de08b606381af849203820a3c64f02871b2c949414188064a5a05cc6530dfa0cbc195408588a61c2a039c365064d01c62b783b680db06cc428404d86c62312025c453065100d61b38326802f00d400b84eb09c249ea01ac353002d007e0b891aa802f007c00b82f1003e012c5108017008e00d4541404b808a005a01ac535009a012a00bc017006901360808a44809711dc3258693035d00d600f803513d62c140a3814102860b4c1658adf009a012c541827704d61a34116404b803e2ccc01a89eb009a012c56f8147167a0d143d587b100862882026c01f04f22b7a019c05301e1007e00f803311b200d60a38143006900ce00f800f0082136a00fc47705a60b7402680490066007c08b81ad0095007e00f80470c8100ce00f80470066011450940338066007c23b8045060228a401c8a1e809b00cc00f804d05b20b4c16e82cb0ca61c3c042843f08da1b2435f89d2809b010400fc01f028e050c00b806d0d45007e25e80b9028e050400f86530c921bf435b804314fa2a1c193835b1516133c043404b8096013200fc23b002e192435b80010cce007c5748b6b033e063c92c80710099007e00b86530dfa13d4578832706520d6c21f8073003e06cc12c8850899f067c42f423b944e286c32986fd065210fc515801f033e08ea0d7c11701da233404b404b828e05040a181af1006012c3d041af828e05040a18053009e1e4205cc0b9002e050c31f81af14962dac080834b033e206a0d7c87f0dfa038c16982cb035e176205cc1470286139c00b84cf00da27bc32486b7032606cc32986fd028e050c03681410b0e273c043835b0171161e071847705a60b2c0d7858689cf096400f86530dfa10fc0a38143002e01b44f78329068227e226dc01313a5133e0a38143006a278a25ec34306962daa23dc45323810e0622c91c086ab11642c3404d828e05040a1886b0fee01343ce432f80ee)) (q (ReplayFast.packedGroup 6 0x40c01c83dd085a1c2c27c8457012e42e2216c00f001216045df4413807201441459085008e3d1c22b83750b02010408183dd08210ede1db8f6a8823311c3b58d12874735a40028bdc8073010401c435989ea45ea19cc4f51f0100e6028851306ea0a2c01c8411008e040c1ee8339060e0e8c19d83a9008a0d642698413110e10b420784339ede13cc7b5442d9a763764892819f0f521604636441186ea1604081805107ba10fc3cb870a83bb003c0048bb48073011c0ee805102060f7438583750a2610fc19c803906ea144c02883a902060c1c1d1835909a6104c409874a83bb00e4007800903ba2eea207c457081d00e6028828b0072115c27c8433012f0dd428980510752040c183843f06720e8c21688130822134c468403986ea0a2c289805102060f74022840f012e35e401c8dc8812f01441d4828b06ea144c04b8339060e040c1d184f906b2134c2098813086713d48bc409780a20ea4145809708f212c4081409780a20ea414583750a26134c081841309f2204c78f8d5f012e3a5a207c27111ee2264384860f0d6e20e42ab40e589ea37da028c05106ea0c1c020851301ca14141d2c15f0a56232a072c10306ea144c2a780e501d90ae600a85b083cf3c3c8b28deb209e437c108909e80cb13d43bf405180a201943ca418189ea437a076c28b06ea144c2a9854f081e0ae2032c06506ea0c2c18383f3030206c2032c065008e21743a58065008a217404e885509f213d48bb90ab1be6071c82a40e7833e109a028c05101da01941ba80e7060e060626b828b06ea144c1d285530a9e0c2c20182b881cf0604073831b0361039e1ba925f0a26011c750828b1df601141dc833910ba0ff41f983d7005e0dec77b80631de617dc24d8499112e211c073897a8363119c2cd40ed86ea144c0768339051610fc0238041222a4474698907b1ed2067c13881910d761a548fb8e6c81db0cec1458375008a0104023907b222a373c88e8d311ed2067c13881910d7619ac0d8858118c901961ba8513060e040c1fe83b508660ce2028c0ed05160dd4289805106720104233845f060e040c216840311a20e9436a405182060dd418383fd07e6079c20180b7008a011c1eb833b05160e8c032843306b2217424d849900a20dee223837b04e209b47ab437ba46a3d1a028c0511a764494232908480a300bc1bd8dd11ed6448c699907d2186045c11092930ffe258c02886ca86f70dec64f84651b590dee01785a506f611960cf846486f742041bd8f468b4b339c1bd8d3688cb064435d86b90cd6470c23285a51eae47f468e45a583ea4a4c101912c88cb39d49498e5681db0a2c02291150082011c7b48dcf223a41ec698811704e2067c0c886bb0d2a03b40808e6c842309b4108434f84462b5438885a485af088c344428b8a2649441ba8041008e160416b83bd05160d3c2329115224239bc7b58c6711b2430a232c04105ae0ef4145834f0a260dd40818307085a0dbc468846506720cec2c08797061a0bdc37386e523be22bc3f88e82851701142898375008e010408182d7077a0c1c216836f11a2119419c8499051616041ee88db09ea219c7b4911b1b9e43040e3902c90cf1e5c55d886716de239c1e5849f1cea071c6b448e79a6e375446ec19f089d236e1ba804700820b5c1de858108d613d4840907b1c8a3d1c623906711b3080c1ab48d589ea13cc27b8fd691a3018c1ac84b10671233e83d88cd89ea427a24ac495001a000c612449599ee001c5e1439da0ce36f40dc901a83430e7464d81a11b090b5e1ba851306de0b5c24a8358881f144c20781029197078c0d681e90aa50836106805c9187057c0b0819503f21e6225ec117037212f2458cfbf1e523fac01c8eb2863f0f7427242cb859616ca00bc56d07760efc409853701b2171c1e9853f002e0c7c284489d86d2244c3c44895800a0f941e58aba8c2b087c30a41c5838a078a448cdf722860d948a9432183720c82447c367037e479a28cc3450202002c28c4877861a0d6c182487587ca26da435c3690dd1202e27a8eb486a70d4c7e844b590163f62060c4b5018121a613887d090c70d140cf87a890bf08741108fa286af00141ab483d86b614f22d6c1bf0b5920c622a85428853085c214481b843a20c23e5c43f08ed03468da867f01a1185e44885088b7f16fc40d8d9a8b7f1f2c0dc81bf2061166e22f806281b3171c29b85b7056e0362155c5bf0b3634441378d1a83870aac0e1449f8ae2127a03dc00300f5103626b840c8a6f159430b43bd8ade0ef21ffc0150a6d0a9e15383fe8e8f0dfc183443388661d1a053c00b014d07c613581f0906f06e41b2922102d520d681784f71f2920c61109034905b13dc6e8464189ee39ba23dc34508f5064e135864103250e761ce81990336329a25dc4b90976155a0d0c199034236d2413c26b10a1147e00880130a3d103e25c84bb0a9d0e7e1cf8556881b138c20782270819206e40d8dd2904b39c40dd8e44903706ec6d6480589fa374a381c3f700c5127e1e383cb079a43021b5c49f06d5147628e8ff8871f12941c7436b86d6120c381480389fa43f23d9c7b31d551fe686f84f71f811fde77187e989ea3b9a3f3c4f71dcd1f9632788b08fc3004473a44ad89fa40d21c7c41b05f60e3c1f7c3ef0cbd120627d912681eb12b407a42b189760ac21c8c3910abd) (ReplayFast.packedGroup 6 0x187c3988476928313dc3a784fb21d5135e27d84d6927f3b6c27a8ed2927713dc27d90aa926f029c21649339b7a24c627a8dc0925f0d8c42647b7802235a2163c74f1ba504ce2b79199080a11a41dd8411035e1edc1638132925b35d427a8d7687f315bc8cc840508d20fe4143492b89ea36d2493d0c5124b13d4874492389ea42a2271c4f518b502ee201809d01760eec271862b13010e7e288861f073e0db2490c4fb1ded17de3229189043e17dc337491f83fe16f248ed1fb2219246e43290bc922f20fc833491582aa055c2124379822e0de2489c5c70a6e246c2da491182aa05448d5490b89ea457a090c1210bc716d41ee85e28f03085c3c0456b86d207042b5490789fa20b2482c35b0e6d240e27d912091ff0d1412048fb89ee442a47cc4f51a9123c61b4886091df48c464340a78082029a476cf4900723d3a475cf5900723d7a473c19f23dd029e02380a6860313e480040a78602029c28a8f2709f2494479748dd89ee422a180c047014e2374053830109fa066400686490d6e47bc27d8f6d0e9e3dba470d2311ee1237627e8ce68603029c18048d984461fea2bcc1b90af122be4518fcc865f4adc75d40a7808a029a0d0c369113a1e0419740a7808222bc053851511b2068421381c72462236a213cd89001e32620d0c8af11b209ac32786bb240e068421348db9fb2003c68048d9814e17d2468cd8b0072364a460cfab00723eca45ec26b0b9122be0538fbb014e221244cc3c91c35225e0098d6290cf06a47fc485d99f2002c710485b89fa211e27b9114907313f4408c4f71de51dfe27e84f72185029e02080a68d5f004472242e1802a0b82065c1150195123e27e84f72245029e02280a6859b48c473a40a78a2a029c1669231091e3274656821f0d5e329a247c515014e0b340069231091e1d3c3bf882b047237fa3bfc4f71b810b366d58c9b001a48c43278db90d96087c0f981ff1ac9029e28a9231014e0b343bf81c709ee35523bfc4f71a450b363d280a789fa029c38882cd0efe41ec83f8369063e2182166c6530efe14541668807a462420a3ffc4fd09ee41f23ecd1fb20fd1eb600684f7194d1dfe3a784fb21010b3637882cd06d241fa247c64f0d76123c41582db1b85123e6e3857d1bf50fe61fc80db81b61042053c0410ef2011405380390a2a494427e848e8b5713f427d8dd4891f16fc27d86991a6d029e3888779008a00e405384fd188e41fc3bf8dac814f029c3bc82450a2a494432591df07ba0ea424790810b560eba247c3dd091e0eba3d2c00d0f491c2600687088f4b0664227414d889e0534190478b843a3bb23bcc4fd09ee43fa3b5c4cd20ed1c2627e8d2c814f1c242e980a6879b087c3fd40a7808a145432e925100821de405384fb1bd9029e3b586a90fe635348b6911b1d0a0f34053477f82e62c5c42d47799a42438c24f80a71cb91dae3278015001a34c2388c015001a344a384c51524a2174c384803909f6459a384c51524a213ec89e470387ca1c2a0f5c1eb11811bee27a8d7e8de7218437988de8dcb08844d646d58f3e1b2a351d1fb1ed91a5e11087828d1b1bec195450380c60c5c16944ef880613ba091d189233e187c288816d02d6085c0d981230a06155a33dc1bb0d4515362e385650cf6153216dc64505b646240a688b28497183c125467b8aca13c4148840b0a9214da2a6c29108161532335c6ab24b90bd617a82788a63194c298462983760d8c2b545e3842e166a00bc407002e0efa2b5c73d100d091e91885c70ad609f420185370b6e18842f18247045115661f2851a8a13156428445fd8d522b522d2c1730b4917de0a789ac810b09141ee80848bcb101418342d385a60c22209c4131e4d0ede1db84fd0825069e20281a7233116c627a8f5c8b4b22d4459442b87ce08743bc409f844e16da040c21f0d2d016e0c2858100b648242158081013d005e00b88130bca14da2cdd19f23120bfc33d816c8b2316447b343078ad2069c3cd42d385a60c1a2c8c4f51ef1154e2b685908a9f461c1b188bc8a8f0f7427743b588c20f52160c3b505810ee620283b88a0b0d948f344e7a4de1c3a26bc4fd218d0a4e258829289a72f24633834318e912f678b84f51df10b4e1f982d2893713d42004499880213d41bd4479897e18a2233c94f02d9119613585fc888f13f485e442d89fa42fa208c68d018d103e27b90ee88031004204878b1e991026136826b1f05100683790ef04e23d721cad22524b908b62ce898b013107b620280cc81af0e5406b412b84de07d2051c401025606ba043c087007a07b42c080a2819b08b4066437d8c221f621bac4e7052f0a5c0d6428f877e0ee42b4828e86e715b41b9854c8517010c7b24257a0564adc83c41ab88121c0a081c223097903b686586112189014610890788073011428983750516014401c83070f5a0c2c020804701da0f742828581074a040c1ff81ab04ae23846298fb91a3636ec857834b0a8d095e20788108357144c1ba803900820c1c3d680ed0a0a0a2c1d2804704ae16040228051013e040c0d5837d0822104e27a8f2c8823104464b8ce1177605cc8d5441189ea35fc60b8f3b011605cc3d2437d808e0df2081c3b70b02125418583dd0206103c22b8410820734ec6ec9085224a237481b409789ea3b6a01cc041008e00e420984f51e9a104c1ba828b00a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c36481310726361c04186c902620e4c40e827d1ae12076041881d0d9204c41c98d930f4636121c9c083103a1b24098856f0726100c13e88571d6e10a6329836703821fec3a2842890af05041db8131022e192490e807f1f8a215c7ea407f86ce01fa42bc131043a215a1c9c0830d9204c41c98fbb1fb2020c10f86c9103a0e4c09887fb1fa90e4e04186c902620e4c2b78323057a202a1c9c083103a0e4c36447b38b9a1fec3d943938262216c7e483932005216e111885789ea1fec7fc481da3f61b22247c48f0969206684184f521591f9e32a92068d931b2434483230f7b100c16e85368d931b243bf82468d931b2448380b88d931a2436480830bca1ef43f38ebd1007185475647e7810617340dc85f48f7b3aec80382111f6d1b2634480830bee17943648f21066242ea364c5e50b863b7c36485bc8f6706e47d947a78ec613f449047639d7213e4758471189ea36f216ec56d080613c4185874d05b91c163fd89268d13235434489031fa51a2627c84fd1ff5180639b834501f201d492c4549a1da13d486444bfa25213d48b9438784421a2216ec4bf0a920e1a100c3c105b9020e1008083203515ee27c905a840313d480f8083810647ec1008d9b205e402c2df90310c9e194c2c583670e861bf4927420184fa47ec414865309ea1bf47638da120a608043828f3b098f00fc68544b3a4be0d6c4624083810612cc26384e18c9619248e186b7206e09b43b144c7a01612ce41484f501064164256c26d0923193c300440f8686182a123cac71f8508e63ff85f48107020c3424201a0a615ec6d04083810609f43d985eb0d22020c10083b7092208e4123840f096108e6135864904721adc82d87891b4908063488083028208043a784ad081f08cc20744ada0ae369c2c6905c840312b4110823304024152258c7eb2069125627a8d9a892347ec041437380720dca1b5c38d06d503a630f80e882730a8c09c41098aca042217ac2e905e90ffe38884c6802f15b400b43a387f60e8a1f9c4b109c1081600a820485831244160428387fe1252098c149026104e62508282821704e408542db80121ef213fc56904fe12cc1f982da8e6720747ca470384de1ccc46246a190f240ca041c0830d2320a4805463b8c763e4a342d01b0d0713d480f467983fe38c21bec45906f918be27b91248c574204279907c8abb13f426bc4f7205d103e27e902e87ab13e478d4355901e3f6a05cc9971b2102967ea87d11fb1020e05c80a5060e020c2f54307911640da041c405048a09b431781ff09ee07d40418c3a817710143a6925f0c560a3c1c340b9814a02ec1db826b0172360c7d283551d5502e613586490d220c1c7678d7308b202e407943078c9e1aec2ae90590d06368205dc5eb014a0c1c297832301760f521fec51712a10f563dc83d51b52163482c43d584da19d43c182211b4d0c1e0528307096615a4207430788060c1c1fe83f306de018c23183d5081f13f427d9032860f3b2482f869720b909fe23183d4814b0294202827f060e1a1213fc0a5080a0c1c26b40a5881e361c7578fcb0d063c942a98fc904fe02947e2427f9f7609fc23183d510ad103e33c83b7081e3724329845904e2192437e860b03123702207c7e7081e1a0e13883548cf30c8c33c852f0d0602ee201856d013a036405d4683a04a366481380a5814a193c3a146798cf209fc23183d509ad00ce01981908be306cc2f840c18dda467c34180c08c830fa410e85bd135e02ac55d441d880e0b7c06483c1083907c691381f08be3096423b45e99a8613d469745a593e227d49264503922a1f9224fc1990849125e83b85ff188d12064a5907888c3435427a90be878f179c472806a86e30f1c24f83c921c50c764a690e085b70ff428142d383522ffa098c64102610b163a790c48563087432285bd2312053c0b6425586c606ec40c41318f4e04c412a84fd09ee00fc699425584aa193c27b86a90d7613f483e819902b206440a781ef02d9095627e90670332194c32786990dfa1aec0d981bb0322431412c8477129e43220acc1990c9e26b4350869902ca0562098c9450262005400681eb802200f465e413189fa095409880a7128a07ac92b84f723f6447a0f5d079007a193c35d8d2f033247bc48e4173821a0caa098c94503d60954016856f0966100c09887a709fa0ac40b9864f0d520b1445991fb09010b1648b866f21050ac662382c518d500b61da802d05a5095616d885a83d704c40f584fd18c241dc2d291fb220107ae16d880282631e9c16d894509fa1de42ff8581063a091401e835b0e060dc42b782d3080604c423083d5092e0ac40f58254856317a415885f08e0741ec88b8d31033206ec2f7834522290b6e32083b70f4e115416d80a90e0613dc1ee895309fa240c45c912292a7194c37e892f128313dc27e911e85b71e9c16d83b7128213dc4a9874f09fa240a4a9c4f709fa43fc2d386550afa447a4a0c7a7076e212446e41218c3e171c090453589ee14d216dc2db128a003400a8940929f08cc8614941807a347233cc4fd21890b6e33c894109fa0b6c862494d8792398247dcc670a5231aa3d3c4fd014e23ea0c3c1870f4d252e27a90949293210c72b494782ca063a4a2c82d0c83004400a86408e6306e410f8730928722d4454482d89fa20b40a687fe8e63055454644778a22) (ReplayFast.packedGroup 6 0x1484697800d1f9d1ece6e684f51bc916363e98eee857b154c2e9856f057a018c2e98933129e163480e89371f7d16364a9858d1fe23e6411087b28b1b254c4169047201e163482249539b3e20b46c6494f9d6620b4762493380c6174c4998131129b3f3c4a2c0131c4524ce7cc8015205504ce1fd8132903f13cc81744db9c1a004c79c44d9a0fe004c72743f99c76004c81843b5903e1602031c55300c504ce738800518d1040e081800500162f02081cbf1000632ea03bcbe517ae2f4c2e88bd880c701dc2b7806302660ed426d8013001e359c7328cbb007e390c7178e110206380c1fc91990e9e10fc26c8e608207359c0dc810289b70ed403b80631b7a395c864800b1a3a00fc833839d20363d5c081827d1dc5040e081898b09b50ed60998063076a016c28f49279a72002c73a49159c62002c68443b58266016c1da47e18fc200540098e28876b018c01f8077076e11fc0988915076a362248ac927002638a40e38914924f1f840e3891c8fc31f847ec47f5a1923d5c862901b04461fd244bcdd71afa36b42df8ad11b3521c60dc80fa8737087c1cd47ad9036045c43847319b0e00546de45ad86ce16b21d1cf95001a3422099c07700c61e5c1d188570e6200fc099473187f6225c40d880f07f60b84398839b8f5a0e6a491c0111ced01de2a98076912f0fec60380051c091cc63988c46901f0fec61b80051c610b861708bee8f6f258c3d6c195052901de49180768bf30ed43db8d88876b005444b40778f5a0ed402d8076896706e413680fa872733346658615197101de031839309661e5c01f85f906f601dc7ab839d20ce432c4fb91cc80ef1c143389083210a087c03b47059ee63dc430a8f468caf1c140018d1289670ed40318393101e195c243803f124e002479c84b32015249e6098c33096749c48d084b2890f0fec2438c36876b248c1da4671837209ac4ad8217232204544fb86708a3f137428f82051979248e1c98921880a091248ec9151c8a00447d44915802a004c70d43b580c60a0c01f83b7076a2454213c427002a00246114915922a24740e38fd9000e31aa48ecc47000e3ea248ac015001230bc0e38c20884f3eec0038c54876b294c1da4393922a0e4c21380631ae200546ba4427884e245602d83930f5b0e8c03145079b7a00245ed41dd83ba327c0018bdc884f0e4c0318427007e0edc28387ad1b12361c6cb8d9504de480417986cb11cb468430547ad802a375c2348dbc8a0f360c00a8d9a884f1eb4213439380c60e4c28388e500b630140028e0291cb0e4c02d88e480ef116490091d709161b2c03b91a111892396283839300c6239448a8ef90012303a48ac21f052a06541cd8ed30012300a472c7b90a0f0e4c02d850690f343240078d288a0f141c031885787f631540028e56901f30d4004901a8a0f0e4c02d80630a0e203c34d8c6c901f00140048e769007200c636800f179d200e00180091a75141e283806304221d9e217876180121cc60028e448e0b2efc0078c468d5f1abc5e6800b17fd1abe00180051995141e1c9850700b6195e03183fb206d141e1c9805b00c6141c32b83fb18d5195e0318005001239d2283c2210742141c03183fb186d17e61fd80628a0f018c00480050a0e162601f8e128a0f48cc0314487800634221c9c0630726121c75780111c05121e24385071d7a200c75d45078022382426fc21f02a2055c32b866e890f3aac00880151c0911a610e815102ae195c2fc4421802638aa1dad2431f290e4e0318393076a121c2108fdb04223ea2210c6af04221cc489843b58726018c00a80131c3a00542c48211101d0e8608b816784de059a1c9c47f00c5059e22c848a80ff087c14a406382ce0c8c210806300fe24b218cc6a90d7618c2182c56d08060b7418485070b65059e0318083810637442798dd4810713d43b3407f81060e4c31c893300c7059c03184030ade020c214816700c601fc8fd827d1e2613d426f407f80c6100c0b3856f010610a40b391fb124e020c32786a902ce47ec10e85cd1562248c2df406381061d8403183050ca612fc37e807f006a3c5c1a08ef8860b018c3b080830c9e1aa425f857510ae4322031c76102ce15bc04188790e0a23942029199252e0eec1da843f08d204cc1e984d900c60c64182835b07420cac01b86f502e24624337892691cb193c35487f70fe622a476e47058ec20e4c041822301021c1243cc8e502ce09f43a0c74110f1239604182230ec22392481c4f51ead239632786cb0ff61c143c988e48ec347ec0b344df8ada069c77a44d98382137c26c86f5022a46243b0919080ff192490e87fb00fe085c08a919091cb44a4893821f0b5e39c2210c5690579059e2a98167084223942f287f691cb108446ac8550dc910860b380830842179432788d50d523be44548ed291ab193c27a86a91e2e22a476d485b9cde13cc739442181060e4c42d864f0d52108445cd12d09e6448a210c4b7084219ba43ccef709e63bca42dc4f509f245e48bb86152155215e27a8705044643b23c9c4f50f25207622786c993aa0c820b3c55301060e4c36481672192419c45a889a8dcb431c27990c282cf193c354821d0b7a07e40b3808121051b262a980830d92152432786a9113620fa364c0830c9e1aa41c984f50d9242b4108917a8d931b9421085f882cf06e40b3844e8727)) (q (ReplayFast.packedGroup 6 0x47c19c821f0c2a3e2408e8cee823f3d4c7a7812f19c5047600787fa822f3d047a18f35126e3cf206fc1191d4e3aa474f8e9d0c2a3a6a069c0bb027e018c0238f390e0a3d5a05dc0630072072404e813f07520be4071802f017604b42cb84030ada069c08b80d31d823b447748eeb0f82097c138890110e608c435a811f023a46241f8924b0e3a08dc369822481a715b40d380e30806045c2cb80630072072415e83a905f2050413587b90372256c413890110e6085c10c80130012047c2db83f10e3a1a3c06987dd00b6037a0a0c59700720be475f8edd1dc2070413791d7120221cc10b811f0b720fc4307871b0fc6050432985a90e8a13d429e853906be13220a0c00f0082333a096c0bb027e018c01c8041028220fc096902521f221e43e08384825b04fc05d812d028220fc03180410072051c3e0821310d2083c69286bb145a3982109c0630072050409f812d017620fc0a38063057a0104695800f0072186c87a4147a04221a48134141825a018c02080bb027e00e40a081470ce2417468781bf001e209a0a3c1c7111621a403180390bca15ea0a0c12d0176050427c85e5216d05060968063008202ec09f80390282051c4178013001e0e4a0a3c5e510f50506071826f0556406485a812f801e0f32096c0bb027e038c01780630072027415e822f0fd20724096826b025e21c4766412f838e1ee2096cebf1dbe3b74770821f038209bc47940bb81c6027409f806300720af42df837b017615b40d38ec31da603ec77140bb81c60dec05d812d218a419c49990ca825b04b40978671206904be0e3903710d240c2096d00b16ca420a05dcec31da63be40e38ee2813b04fc03180bb0ada100c04e83730775045e2bf812d056a16e205dc119027e018c01c80bb022e3d047c38f531f1e1e147b04117827e02ec08b8063007204bc8799073204a43e413885c9008221e2097c063007204bc32786a90282208c2ba917e828341744a79016825f0464031800f025e087416b82ab25423462097c0411a1d045e84190352192084489840bb85f20af40318039027e02dc08c80bb045e072408b812f02823cdc46c88ea828300bc1108141028e126c4794147838206e447641419e861a5c79a412f801e010416e4117827e018c01c81170c9e1aa409781410f822b520a0d009204219e4813412f844225840a3826b07fe406208bc11702820af40318039027e046405d800f016e08bc08c82d7042604bc144828e85af01040314141827e018c01c8841016e04641eb83dd05f20af405d822f0392010416b81411ec63cdc47582230f82184447e4141816e046403182bd008200e409f822f01760f741eb82d705ba003c0a042dd99c23394677821119c50b5e08b8213001e1a2c1c382d70d7640248108809204d084e01782ab1a0e220208cc04700c502ee2df80b7045e072401780bb06f604641eb890911e6167c48041418936051a09fc5d300c502ee0e485bf0b2e1fd43d68f3907363d1a031c0630f660c1416e80630176050409f88d08283018c1098f0a81770c1416e80bb12de050403185cb09f21d9477285e521b11d963e986152131172e18282dd0ec90c1616e80631dde17944b942dd92de0af4031805b0282259c3ef4213857a100c2b687bd05ba0c142d981610a56172c109496792ce25b4108894a92cf427463d90dd037200242e647df92de050403180508ecb05040318f0d0bca1d923e1c4f909ea453a05dc7df00c605044b7896701763b942f2896a8177018c4b781410fbe259c3e189690c2a02ec78584ef09f23c224b4c06301763c323e1ced70bca1f0a4b3ceef12ce04fc88847df80c60af402d814112de01444a587df001225a486b88d921b613bc4b5c4f921b125a610887a322ad1f7e63d821118ad0506031827d0b1a25bc15e805b23f6018c3ef81410b2225ac4b4906b18ae211486b4969843a25a4354879f18ee17446244973a21613cc88747df80c61f7c4b8d11111a313d48a847df92de0af48fd805b00c6088c4b486a90fbe234462b899f1cb5234603188d112951f7e3ef90be92df018c3e7c7cf205525b627a90d492d742fc88685d120f125a68f08ab1212d1f4e2b885e50fa6185476b4967a17e444c30a907880a342fc028911292cb004c0078cc091a30e6c15e47df873641e222fcfdb001e340a1ffc7fb21690dce22f83730fbe26041ff48c189f241223e9c0391e1a17948ad42bd857a00e43e94805807e148233cc1bf070918be27e862e857b0af412382bd0efd0ffe18b81b0857b1f4c15e82f907fe19e446890051f3e154c8018615118119e633c8d83008e154c6c28d7b256e365233cc679100a07044b280470aa63c8c30a8f3092cb09bc8eb821f0082154c46d85c31f6d2016400880490d327dc434496184de051a402cf95008e154c7d48f27038e3f6233ccfa5008e154c7dc8f33038e401a1ffc7d307fe201427e8679008e3db233cd0310aa641fc0e3912887ff1f4c1ff80470aa613f444b43ff89fa1f4c02389610fa60af41ff855306f625943c486b92386170c33c81f492cb420c2fb900a87ff01041d1891107fd25863e982bd09fa40dc0238553210a3dcc0e3913092673b8c1bd90c91266497a4acc19912c5254e27a9174929f09ac33a4937a4be09b4499c35b0fa120b613686748fa7018c3e280630a691f163e28fce8a43) (ReplayFast.packedGroup 6 0x16c7d641479f5a15f47f74143828200b48848141005a13f402d8fea8283161402d8116825f196c7874117805a045c093c02d0f29045e4238fd081eb1eac17540c7843a0e8201ad02d02623f42018c341006900b60168405006222ac0a180c70b22045c063812701ea25ac85f40f5806200b42a9840512aa031c08b812701ea03b427c915922aa4adc84c40f5818e049c460902a818f050408b80c70646049c42a40c7806200b42a980f50646050408b8127025e050c202895509f2031c7c28f8b1f1a087c2b98f50818f050427c8323022e049c07a8031005a154c01e80c70d5e051c8c040c7825e087c0a084f9006200b407a8323022e049c0a1840512aa031c08a816722fa4adc85c41a78026003c65941418282045c19181270dc9031e0168405018e07b40d788a107710506097814301ea00c40168553080a25540a08f711ee63db410f85731e8d050608b8031005a00f407a8553028244c4357814788b227dc46f4141825e050c07a8031005a10144aa925f06b60dec90086cb2342231489592b7210904be191812f022e049c07a8031005a154c202895509f2418c811906120b6094c92f835b04761eec79f413f84da471a097c11701ea00c40168553080a255481b9031206a406c129925f06b608ec3dd8f38824f03d40168405006215a43cd83bb07e6047e4278129035d046610b886e822f248401640f584fa00b2078c015001e33c2076d11104ae443206ad1190fa900b62a9802c81a7003c0058e56818711641388776813b13f46844099a51e34ca017c5351f3100b60168549005a00bc3fb407792ba1d4c1c8402f805a01dc018802f0bfe25541ee8099044613d462d89b11cbd02661118c551362395a017c077005a00bc08c809d0186026486e90d7037613e456a90d90d4a045c35b825f0b210266016802f00ee02740618925013a00c4016802f00ee030c11181bb15aa1aa435286a723421cfc3ac8099045a01dc04e81bb15aa1aa4016802f01861e7c62f4099848a16041ee835b01320c9c1a1803d1a55030e07690cb218a06ec56a834f0d4a0f7439f8832813b00b448b4077805a1a12017c685122e47ec098802f00ee13d48748c5b03761e7c2fe407780b62212017d0c51f7606ec02d8ad518aa1aa44cf8e56805b00bc25e8031008600c401685ff005e01dc10e91fb103202741fd878306b102761bd8c6b0222001473a402f8232030c2c68031005a01dc06191fb127e08bc0d8821f005e034c06a84f51e32027475140d584da09ac75440d3805e0dec7508efb013b116404e40c380ee00b41b791fb01a6087c01880c300861262061c95507ba0dfc949895b07a21b140d9860f0d0215540618115010d034e8fd80310bfe0be40a180d509ea42bc7a680d31899035624b837b0ec2044203bc4b100ee1ee204ec36f06fe256c49a848b036603d408a8087127101de018802d12aa0f742ff8119044201dc8fd809d209a30e492286c50d021f5c71a409d806217fc021846525261b2c36391a1013a1e7c6218c13028230ea04ecf39206e40bc22c81890c1501de01885ff201630cc8fd901901a63cd408b887a805b00b425e802d00ee00c440c809d0086047c7c391291042005400485452005027640c8031097e010c09885d1027e1e8c7b8805b0012306a016c077043e00b404e81a701aa045c07881bb07aa3bd2078d2c90e5e3bea06ac03100ee00b404e81a7028e046410f822f00de00bc09781c11d4a3c74135921115a213d427c893d0d961b1c0db86130d2a1dbc06a84591e0d0356245812701e203542ef41c1843e4adc754826d0c2224f20d3c1a70363045c3a041a78232069c78392b70b21069e09781a7015e3c4a0d3d2b70f2104be77a92b71d41027649f802d8062010c04e8077005a04bc27e81b10382016c0d384f91f0a177464541c1827e0c020d8c119005a0ff2097c21f06f6475c08881bb08d204ba016c09d00ee04c410f802d034e1e4c09741a7843e06ec0b4813e813b01dc08c809d0287010c018409d828602741fe81a709f23d4485c80d318a1069e02d80ba813b027483f4143828621f4016c02d0061050e0988fa900b61d9c040407789621ee401880430d2201dc0a38221023208bc232802f127a06c40d381428363411c308904c834f119494986cb23421e7c0d3861109fa310c02d8fa4834f0c8c61e88ad0769050e8188611206d01de01880430ba601dc0a1902a80ef13d403b817d80b61eba0a1cf39205e38c413582330286016c61b4147908211e418541418682182a09fc3b70ba20cba03bcf3b187601dc71c412f9faa3db4096c26b0f6d027604e8f46823f17443c28f8e823b05f40af4119808a00c208bc27f0061037e2ec887f0df902ee27c84fd1f690276071837b210a419c1be907880ef09ac0a1406390fa18aa018c07700c6011c20282bd00b6094c3a682ad053606c420883b9049e00c40b04077813a018c03b865d007213bc041407780ee027408c86fb1af901de04e806300720af403b8dc31b3204fc6e4805b0a0e18346d54077813a018c01c878d013a02ec49682bd00b60274031803901c6225c03b80d31b4e1e146dc40d384de1b5494940bb813a018c05d85d31b5217446dd40bb827e35e204ec09d0176034c2b681a702321e4475040d38176027409f806301a6037c02385b100c6011c0208039022e))) (q (q (ReplayFast.packedGroup 6 0x97424280ef828e09ac07791ba84bb018400e9257014903760df85cf06c60ea4071929707ba22748dc91af230e153c151833f01b908b62e7836307523eec6c481bf028e46ec1ee889d237246bc8c3854f054609ac24180dd8dd603742264147887e11c4447826b076d029600e817b00c20d8c052814704ae10fc19586f5233e0bf417682a4828f0a940098485028e38aa052cfbb1fb6362413680a504ba223a0a3c26d028d05ee00e806102f608b401e851f24ad08b601e82890a3e0a92110c03d050505ee156801d00c200f4116817b19ea003c92b417b807a010c1db806f06c609ac15e82d504ae10fc195871f0df205ec349822085ab3e8c46d88bc857b4adc400422d80c20af401e82ad003a0d8c02183b7045a3f2c3b68f92845b0edc1b1822d05aa473427c81bb1f42005c7d142d588be08da116d2b7045a3e9215ec2ad003a018415e82e124ad0af61b182bd00860edc463804d08b21c7c37a919f07da307a15ec2db18610ab615682b9807a147a116c61108b208b2156c01d00c20d8c3798fbb1fb63e5413685730e3e087c14dc43f04ae3f6213ecd711b2e1cc43c28d8284ef09c42b185e084ab20b413e42379f4a22f479941479c52358c1b487d081df0f7444e40618a3a0d4c11c8061028e03ba0bdcd83007a33c20a3c351101503be7588fbb1f2a0f9c10e878504aa3f6c0538fce80c301847e880ef1fd60d8c7128013051d03be0308fc11fa23ebc02082b91f36029c0dd87271fed01860a3836301de3ea47c880611e461eac3af40619f520d8c48e8e1b079205ec0308fb707ba02ec2b28429008636120bdc3e502f503be0a3836304ee0edc49784550dea1be437e91890e7a1a4c32a80ef046e09ac39a8397050b1e040794277828e09dc152803f040909de7ca81bb25663f4a0ebc2f304ed05ee1d791a70e0d051e11c801d828e075c7e78fbf128a05ec00e41d783ae221400e81d700820ab4007804519be326413583690535075e0208fbb1e4e33dc26e804119ee09ac32486b70a163f4a0a3c147003a075c00980471c45075e15e8fbf02f72aac55680190c92191435b91891f3206ec8c188b323de214414e821903ae05ec14286da857b2214156c0190c92191435b873f2312200405381bb23de460c459857710a20a1414e821903ae09b40bd8ab30db50a9e32986f107ca49fc1748aba828f011c7e7401d8a3a08e400e814705c20a961b1828f8dd205f617289aa828f00747ca82e10c52191200ec17d003a3f3c61383b70012193c35d8f99028e3efa00ec045003a0a3c6118bd5182209ac1b4894f05371e2417686bc851f0024147401d984a36247938fbb037e0da44a7826b0f121ad48cf91dd00390a3e32486b7051e3c947c980a704be3f2a147c6490d6e200405381bb0afa3ccc463885082fb011c7e78c2700120c3c435817c85133ac47dd8fdb0f0a3e5213fc009017d09f66c1872d1b2d09967dd8fdb105a362212ec43f04ad00ce22a80030d86243412086930d7600ca12bc4070f8d093e2b6824591be0434430423786c62a847c981bb0e3e460c459825f23de46e429e825d04ca08dc0eb923f054d08b6138868c844b1c54254401d803a0bf2111c26d0c221a3202fc00300bd08868fb8e188427084c618401d803a01f2109c0051c55083e94f850a83db09b428541c1833e09b44868450824f09bc09340c1843a0b541f380c0828300f467c412788ae4812042c25307ba08ea028c4df0bed00be02d802f006a3efc01a802f085900d602d802f006a0144122858107ba0d6c042848509fa105c70e40859f7604c427490ca80a300b43fc403580b618ec017c05b006a02140288591005e049c402803f19f605040bec0431b1905060dc864f0d7603e47f64127806a3eb4042c0350a6900be017803580b6049c01a808502820d0c27e81ec828302140288035024e083c0a0801309fa1aac0be4141848a16041ee835b09d23332042c051028200d4093820f026207041a182450b020f741ad83270df2477c1d784f50109070609881c0841f00fc1db41ed83da0a941c541ed9c560f24122858107ba0d6c5ab41c189ea33fa0beccb51076340a0b3c4530bb1049e02d8127006902161e48e26806b016c0a08167006a05f401f81ed04da083c28f81c1010a170c0218dd7193e087c4ac420f805a3f446988245001a066408881911de21ae420591c32402446a0f6cfdb1a761e940e3c0431bb105f602d817c8383147c0e08085048a16041ee840b06b613a473b891f1df507060168fd11cda09140ff8011081616f47784085810a3f6a0bec17d09ee3ea20bec02d006a4454122858107ba0d6c2749124806b05040be805b026216041ad803503523f540dd84931fa500d6016803502623f642948fd2836308740b4417d8282016c0988fa88283050427a817c82cf014402d83b68283016c41a40518282014485f84fd00b63efa0a1c3c901db09bc3df405182820144076814302ce07040d8805b0282038c016863f1161070695b81c700b63fbc2ff8d8c8363016c7f841678282059a0a1c0510282016c7e740ed80a2050402d8f9880a313f40d8813102860504071911306f609141ee805111ee139c8874051828206c4098814900a237340e085ff0a9a03b20e0d0791dde208401e852080a341e40988051038e3bbc2a69110836313f40a0902a82cf) (ReplayFast.packedGroup 6 0xd44180874a86a30c04219403ba0fe0da401d434f961a1954318403ba0f6420c2df803a86831b2434e430184d621c2144cf4506323d7a134d2c712524272117c6a90d96190a0e7c00308f5007e0ca801e81b3159406c40f1845e117a05cc0f107450216384885c806b0c8c01a40698aca244a014c0b9010a0d4c0e780691f3e00a43a787328053073c0148f9700d23e7c01c8f991c323e942298f9508fe1d420e7c029115e097c344874f005209a401c8fad1fe63efc0e785c284d309a41db8289123a0d5438986b28513193c35d83550ed21acc1444269807200bc01f828304d10a2644c8fa884d300e4017864f0ca6192435d86fd0cd20c04134832908a63ee47ff88631a0509a613482891f510cfe1b381b90cea1e8c32789430af21d0c257853c8673087c8e99294863f2684387854284d30a24134430198422ef43008c2a80530214014835285e7191c179827883af06e429940298bd600a4180831f06ca0ce41f2886103ae3eea19ccfd90fc2037218fc365096a00ec0dc823885db0bcc1768646860300a4180801d0d1208e40dc824686030c047e580a51f750c061b2830109ea02947ff43019fb63ea40dc8716814b0d9405240298d12007401480a71f5a06e47e782470602029c4a642478ace187c2e389130b6a0d6c07440298052091c18f82388197221c00e4029867e0072013c36500bd00961ee82170002198c324921d0116009417d8029004e059406780cb00f1009610b80030002198c045805f00f6059408a88a50049035e1b282790b2a194c46f849d08361bf422280d700e50cbe2b684f0810b08e4042802d115e0cbc0d4832f06720cfe34488870f890ce6197856d06ca17ac0dc824706aa1a24278853312261ad429f850c865f47ec2f58247063f123c30a8354806709ac01943058ada0b72180c0dd054e3fc212ec20304b90bfe83d919321050be61b2873685eb060486042eb92ae43d2083c365020d0ba61b288e885c30c7c39c42c5858a432a16ec51309e10b5e289895085ab0da41f640bf86ca02fa161c365049d0a1634991c305090af613681538c9e4a943658152855b09b40cd92a4850b477c137845711ee0a140fb42a389ea372a144c343051109a667b86011fa50996045805f031e01e40cb82c280e30f04038425f80d2147212ec3cb06ad09561a092b8848713d468e4237a30e0bfc627830f20fd08be00a800d1a7508b627a8d568427067c4c241c9805a1de20c9c01d1fc505ee27a9164826f0f941f38cda825713dc6ab411786860e2a07bc4fd003903b646e8faa81770054491408f84e2083a046c3eb0b4603fa03ec459026d01a6297817d00fa00bc076806880fb091c08b80bb04720b8405c817b037e0d9c327805f10a2191435d874304b647745b0807d011e02341b392ad0f6a068c07b855e822f01a43e280ed8a2a029c92887328177091c021817d00d2045c05d8f23045a3e4405388491f5902ee0be8117008602ec1db85a70caa15f42f540bb808a1f12056c459015901a600e8069005a22ba056c5d90a8247da042c02d02f901a604280691c3a3f2c7c98fa71e4a3f0422b825f0d7647a405d406982fa01a4017812b032607240568e251b1e3ebc7e88f9b0026170a056c2130082147c0568e1b1ac6170c70c40ad879203b467980ad1931084e70f8d89015a3ea20e4c0851c563ee411b80131fb5064e0be80690bf600ba034c08500d23f0470e8fcb084e3c9422b86530e1e02ee35f8fba80d301a404280bb1c4a30a46c78f2b000a253c7d7412b810a104a05dc069010a02ec095845705c2064c329870f0d7e09947d441939c36253c6b1412b9e4635ec6088e0b118e06fc8d240bb84263ccc6cb894f1f7101a60be808506aa02ec7e08e1d084e3c940348fbf10b23eea034cfc100d23c9205dc17d022e0d540428193076e09bc1c482e1003a04ac1178e1b184202ec7d4419386a605f41708355010a104c034c069115504ae0e7884b1f5902b622b8809037e1aec35c819323d2470c1d880ad025505ee1348c24810b00740e4817b05c20212116ce1b000a30820bdc323006a38847de8fe91fbe3eac21c83c91f9902160e4817b045a05ec0e480851f8238747e58c230e323eea05dc9a10ff9021608b808508a608bc70d8c211f223ea435f87070d021d5405d82431d5a160c10e8fb70a8e1f5a121c2530a9a08ec7db83dd0c1108be21c872d1c320f247ca4085822e3ee47ed8e2b1f4a0f243d18abb010a3af2116c1170f0e3ee46cb8c3106ce06fc02f803f1a0505ee00e817b1fd1072600e81c9008e073e7ee8e23005e001461341c98086091c1aa8255047105f600e88ae82f73ef47d5872d1f2d01368df804c828f10d42d9410d85ca4ae2083c595021a237a077c0a3109d03761b2817d04f1029617a855a80c31bc41f6401d8a3a08e4116817b014a0be400e8323039e0d8c030825d037e090c06e81c924ae041c2cb8485037e173c1b183a9028e03bc8dd890f07ba22744e1854f04c20cfc25086190e42116a083c22f11ea217c7c981071f910a261a08cfe81bb3abc06e80ef076d09f617989c284873eec0a391bb07ba1c9437582431fa509762fc9256845b05ec052801d05120a9413e8485037e0a241b1822d04da0bcc5ac422d88420a2205bc2e50d6a467c91740a580c200740bd80b7014a08b440b80dd076e)) (q (ReplayFast.packedGroup 6 0x7e02787a1009e007c03286870d9a0f241fd887f09ea2aec3738c7509a608fa032c3fb09ea0a9c28a88ee809f013c00f80a1018213d4032410f8686452a032d14b00ca0b6c3a7890a818306041fd84f5008e14547bd882b2462458a050c3fb003e013c0d7830f014203041e484f910ea26dc1ee81291a3e349c69482db0a6e187c69240c1861e32ec72d887f09ea0d0c39c86fd0dce085417b40a1861e0fec12483c909ea02844d0827f0e1e1b9c35f82f7064a350a050c30f079226dc1ef80c10b9e21fc325827f0e1e1b9c33f86bf05ee02c4192834916da0e9c13588270202043c050424987fa0c3c43f84f504fe1ce438786fd0dce08541d882f7064a39fa10ac3ab05de0ca473f41af835e01140ecc4f5080906be2e781af008e13d40ec81db99d6193c93841d9861e0f244db83df10fe193c13f870f0dce011435f82f7103a49c450a8a11074d06be27a82a70a2a48c4746404f919a007c35683eb061e0fec27a804f1c9a0f244d08402809f0c3c72683c90d8621fc8ef827f0dce1afc1ad82f7087e0cec16c401f803e060400f81d907f606bc3d0804f11f100ae136802b0235044e10b80ab8cda044c1ec404f861e21fc20884f50dce4594015c64f0d9622dc332826d248a21449528165005611cc055804f05ed06be1fd814919862fdc74380e3861e21fc27c877501f9007e07181d907ae0fec42183c9003e104c43f870f02521afc62f845318ad04a627a83c9061e21fc37385c105ed007e1e484e3061e21d4022801f108a0e8c1e588871b8d038e07181d907ae0fec2048129079207f40fd81db0ca6192c387867f0d7e02c40d782090cd624a42c84209983a03d463d41af95760f8c1ef864f0d76194c3ba86e7061e09fc17b8325071a16440d7826b0b922df4903836a83b704a41fd8593041208545e78bbb03b62ee210ac4f5182e050c644420987920c3c4db83df09ea08241558ceb104e194c2e4864b04fe1b9c38781b90cfe0bdc35f89290162281c1b5420987920c3c4db83df10fe193c13f870f0dce011435f82f7003e0d449388a1514220daa094c3fb02521b320edc2850c9504a6187821481c707641eb804707f6038c09483c903b62f143358bce83b70f2443f864f03b62aec37386cb07ba082463d8343047f0a3c115c2fb05ed08262e1866b248a2f7c08c8c0882532fd460083d1176d038e1fd830f04120f2427c80c1136e13d40718d5707ba21d41fd826d0b8619ac0948ca31a8e334c1ec84cf086e19b2071c30f079226dc1f183df01c621fc1ff864b04fe1c3c373877503fa07ec33f86bf05ee02c41a18347035e2df41d3420984123304666866b08a6194c177823e84130c3c0a4887f09f209fc39c86fd0dce1dd407e8e8114b229541a1835d06520f3c17b40fd8c8a199432786cb04da4914449811b10a24a9410d8219036a05940ce8209005648ec07e41af8c9e1b2c136924508862144449821b066504de0218be282530f7409b8cad025208ec267886f035e092421d822b055e257a10ac4f9054e193c39c84f51d163a3436583dd1d1e15942e382152489076646681d911060f2427a83f283b30fac44183c9008e105c62981d91891105e27a83fb061e194c201c6e709d60bda1ebc1f907ae100c204c3fb081210448738d2118b23d6c138820f21bd10261fd84090ca6192c27a870f0cfe210c1e480b51eba04044948d2a88130fec27a84090235104608d84f504da4592201c3d707f6100c20844139a3e19ac695441189ea010c202c81d1b81100e0fc83fb07ff13d408d804304da20746fb43fd89ea33121f8cc950b8633321ebc1f907f60f5c1f883fc84d30f2435f82690b22114c7aa43fda14e41b436e8f4a87e30fc47219075188a34447a283c91252477c36143f187f613d41f883c907e710047a68d150f7e42ba1f8ce0f0dba39521f6c3c903b3114c0ec43d780860f5a04bc593012d0f5e0fc83d709ea393484f906f1db60f2421543d787f60f5c36584f51c9a427c8378c4d1a2a36d41e481f3061e00944db43d787ae0fae27a8d1487af13d45168e4c86b318a435a43419de63bbc77d8c07039e3342196d12f09e64492146c21d23b107560ea8e0083bb0a340ee84ad1bb10a36438826d1a76200c1a08c6c8323114c13681910d3e0cb435d40bd88a609b40c88a890d3e1aec35c91e90ee20ec428d85df09121064292828d017a18121a6c35924e211541778b8a8657114c13681f515121b2c36391a10d6e1dbc025832b0a66177c1c681b506990f5685c90a32132345c1e8c34308a6003c8e043b5a17e0ed483343cda25a06a489343cb803e370a1dcc31906c619ca150c1b905410ed618c86ef234249021d9d07906c641fa1d1c00909f220746e243a1a17e00e4862401f82c2007c0b14397a4a20192018d09f1b6600c48504393905616421c8d251191d0e0e27a8c4d070642b21c5c455076649c21c4cc6918d64adc60a43878cae344c83e88ff1e8d0e0e004808086fb06940af4373a16e1ac41e68db686df250c6f0436da23622a46e7435fa1fe44044738d2c838b05840af8297038a07a41b643598baa4b1a123d12922224ad489140e98a22159c30f85c7048e14dc2da81b3097603a41cf8382807700ec6d643578a22232c2ab862503490d56041839b117104361b183190dde468408682fc86a3003c30d43018106) (ReplayFast.packedGroup 6 0x44d432986fd0c9e1aa42ec843f009e44fc0dd816f043e4502027c257227e1e8c77f402b803e013c015850f07f61dec0168071007201dc6618ccd07e2331c2c9826d06ee06ec658829116ca332a03bc02d00ee353c2c98cdd008a32bc27c89431abe15346b04077807201dc2c983c90b8609b4327865310a22aec365870f03760f74922892919da32a408c8cd880ef170c1368039005a32946a5837703761e1466a8b6505223532038c02d07f601c46618ccd0f0e3302038c3fb029208b401685e904da1e0c08d92a510a2086c10c84f503fa07440d186ff0eba1692015c04f003e0fec03b802b10ca00b432986fd00e2397473381671cb501c632984f50dce01c41e48abb07ba43541a189ab10ee0bda038c4f500cb00b486f4053880e0192015c3fb00f600ac32786bb09f2014c0388e931d0215f419f8e17008635ba038c26d012e0412029c4f909ea3a3c32787730292170c07e830d0e8e35b2015c0010cfa194c373864f0d761aa4016802b00e202d41e48abb07ba014c0dd9157068626244d540b5908a45aa038c02d022a0592015c0010cfa194c27a86e70c9e1aec354802b00e20f2455d83dd12aa0304029c85102d605bc0c781ef016602d4011805305ed03060dc8df680e313d401691648057194c373802d0b8601c4015830d0e8e37aa03bc3fb019a219401c84f51cbe01dc42290f480ef13d401c802d0182049458a8b1121c201dc87241258ca61c3c01c83c9125204a40dd812510a104a60238f5e818313e427a8039005a03040dd885121be0496329870f0c9e1d0c1e486bf15760f742eb883d0615030687880c1102501de32787430d761aa40dd88b323de1844428859d02ea05dc0ce853904ce01da066c3fb00f6033427a88b7231200e4016812502ca04a48b780a122d504a627a803907922aec1ee88ab22f6087c4a1812902dd059632786cb04da01c44289201037645a2092c039005a04548b286530dce1c3c32786bb0072164c1e486bf15760f744558f19024a21449038129837637f2092c26b04c20f74455849d06460a4411e835b061a0bdc1a4845d0e460cd409285791bed045632986e7005a09b401580710222214418681bb047a3c42066c0390c9e1aa4066810504da3a4c0508e98820b193c3658851240206ec74840cd89ea00e427c8e8f012f193c3b9814904da03f40888851061a06ec11e8e0680f70fec27a84ad228501c6329870f0d7e0f241d7849d000219f405886e70c9e1dcc365826d248a00ac22181f5254a224c10d821906220c4c0fe81970dc1013e1f5801f07f6013c03890751c8641ac834802d0eba41b2038c01f00e2013c00f83fb0c9e194c365875b0e1e1bf404b810500f6429c84990a506860c9c2ec821f24020d6c2eb924880f70fec32986e70dfa1c3c09483c904d20ebc1ee807b019a497485d86411dc1033676b8641213501ee1fd825306120c2c11d80cd061a0d6c08a82f700f60d0c6d841058ca61c3c04b84f907aa0594725854d020a3b641ee821d1361059632986fd0e1e04a41e483af07ba04162b2864f0d5215342e385370b6e085c08282b7135a05b411481f902e20b3c0d6815c825339540b38e48812f422472390911076421a04ac31b0475013e00f804f00e300b4266404f907e13d484f83fb09ea422c04b82531c9a0f2455d83dd11560c2c066835b022a01ec6da401f803e0fec0278071012a2efc5e08129178a0a3c1b191fb179504a62368047177620844158bb904ae2f3204ac071009e007c04a812902ca315c8fd8c5d256a316a0b2c3fb09ea06bc1a8818103b609ac410882b240a10fc8fd816483b747ec60c41af87f64a5c1ee81af24ae23c407141afa3f6320a094c4e307f613d4094418197da2fec41582d28253193c35d8047182e09ac903804517c502563568071809e007c1fd807107d602540948d1f23f60b6c6924129861e1ce427a83dd252e193c35d812905b647ec6a841298b2247ec2be8d4480e3013c00f83fb0252060427a8095061e01c486a4181812a0c3c038864f0e720f7494b92710b2104a6027801f07f60c3c04a894b00e30d0c32987390dfa1b9c1ee85d905ee10fc0384095861e0b82027c04f012a1a1c35684e307f621fc27a86fd025231d41a18c890c16305a094c87f0dfa04a41a18073026d05966068257191904a663d85c301c7010c5ef4095809e007c1fd80e302520604155850f061e05242f484f5198a0a3c179864f254a214408d835d0d9607440fe81f703460594360809508e50606287830f07f613e432987390dfa13d41ee85e905e6354c2b483bf077610fc1e9832907f6355c653826d0476044436b412987d6038e094804f003e038c18783fb10fe1ce437e86e707ba03644b640e387f613d4187887f0e721bf437383dd01b2038c015915281c705240718e808253013c00f84f5061e0fec32987390dfa1b9c1ee909501b30d0c2ec820105ed01962b480d9077d013e027806509c6011c1fd864f09ea49c460b4065809e0fec032850f008e13d40ed406587f6007c027806509ea0c3c39c83dd008e397c7ae88550ad20efc21f84012409030628990e880cb193c938830f008e21fc37384f500ca00ac7c140a1843e460a032c14901c6385a027c6ad003e0fec41f830f09ea193c39c86cb09f20f74023804f08024802027d0ab0ad20efc856888701b1)))) (q (q (q (ReplayFast.packedGroup 6 0x28469c40b1921a067c35d844f23de01141634065829234cc48686a90d7601ea019c065006602c469792b50e9e34d2058c64f0d761aa400086670ca61cec37e85cf0ae2067c10780f900aa132c22791ef04c2096c0da813d135a086402c85910086373202cc3450e6e01641ae92150a5a18d4953818c811f1d3c88640338c9e19146999115221600cc7b580810632448c88f812302e2010c0e2407b967e2cec2b884ff0e9e447c8f788b300f6460a032c64f0d76194c37e90ff1a5a39a487d835f041e4a6c12c81b308ee0204882402b803e00ac8618e571a3a419c865808f25363d5c021839c8057007c032802b003e15a43cb864f010208bc8418ed30212171c20381f90efa16da015c7970ae2193c058802b24e220740e38f7281631e5c32786cb1a7609b42e1811b022221449008c9f03f233440dd8d39008619b469a8257110e03ba015c64f0d76194c3ba814903da2cec737802b09fd019600f80651a2641f48428e4520f6073c0939079008e3d1a04ac5650c9e1b2c08d81f703f2044a032c01f0f2e02540328d331a7632f44f480b11a6102ae13686cb248a07d4900821703f234e42b280aa816309b4329864f10a24a943ba86cb036e06ec293802b2402177c2ed878f08961872032c01f0ae2243493881dd008a243435d80970f2e1dcc03280b103da010c7b940b18162442a059c0b3224a239c89540b384da07b442881bb223d02c68928b3b167e19ac474802b07860f141b0835d09a1025e88a81ed2239025687f8d2d087a083a045c64f0d761aa40dd91ef116621440ce819709fe05dc133895c80f33e3c0218e0080ef194c387925d11d20f0c1e2836106ba1b7a015c64f0d9609b49228851112600aa032c0030ca61dd438781491cda39ac73b851b11d20bec07e402b8236086c10c81b503fa2572011c40b012a08f200fc02309c600ac011801f00ca1ab403b865d0a2a0fec022925109f20e444a18be680ef1b3403b83c909ea0fec63a84d30f62098c3a78c1719060cfc09b402b8046138c01186ad003e008c032802b00ee164c27a84f9191209b46428079011606ec4ad821f190d022e01c8c8280f31534605402b803e008c032802d00f22f1c5db8bcf178a00ac27a84d280f301dc1fd84f900f230045fa8bfd04da170c08b845302222f441ee8beb061625542a6835b17f6088c5ff407989ea13e41fd808b00f2025c63d81430b86038c2c8409787920d0c0158263192630741cd804317d1022e63c83ed192101e62a68c8904da04441f68c0880ef00b43d0406589ea31c2015c3c9072a012a011c023107e008c015801f099a019427c83fb0cba00e428a85cf008a13c4928837280cb0fac1fd84f5005a425484f8e4d09d60f243298abb0dce025c4d2404f88da095a011c02b003e0fec02788650046197428a84f900ee193c32986450d521aec38791dd09f213d403280390a2a00b4022925121d23714150837116462c9c87b88b323de022c44d8ab1240e01e41d88177033a0a7407582648047013c011850e80ef49446934023803e00ac027886507f601dc000867d0ca61b9c32787430d761aa427c84f5005a43a40dd8577116647bc428816f02e205d40bb8195033a0a740ae81f901620dc486c8e6301660d0c01182f68163194c37386fd09ea01942e7925110a6397c58c85c10bb211041e4895d13560bdc0e98aba80ef13d427c874f21d5013e01583fb009e01dc32e80b10072145427c88b5020902c632e84f909ea02c42c9864523ba193c35d86a90072145402292510542209c428816b02de098412d8177043e37fc5d68baf04c902c628a802d008a494405889431bd901de1fd80770ca613d4387864f0d7602d427c80c1019904169288d5d01423562066c5e91aa20cfc2be8ca7008633aa060c74f035212ac6ae83af12860f744aa8caa816b00b447c407787f601dc05a80c10002199c27a864f0d961aa4066821f096e19bc900816f02ea05dc0c581bb00aa453432986fd0c9e1d6c1a185d9135604e41ad9248819b194c37386fd0e1e45447468b9b173245cc1a185d907921e8c4d582f708820e3c1d740c189ea193c35480c1229a1f0c0dd87a302de3c1410b840b241d030632986fd068617644d5844908820d6c14883510ca613d43738e89171a2e4478983c9043a04442de82e313620f8417b826104b607ec0ba83110dc102d61fd85110e9e06a427c864f0eb61aa405a821f128605bc0d984a706b60dfc0a28de6816b194c37391591d2a0d0c4d583c91576025e1ad820705ed01de01683fb0c9e194c35486fd09ea01dc087802d012e02c410f816f0376457a058c02d22c5025e016914b22be0c9c3d1812e80ef14440168396809f007c3bd802b003e0fec02783fb09ea01dc04b865d0fdd025e32786a9043e05bc0dd913e80ef06a41fd874f008a13e41b79146809f13d473d804f09ea025c89a86530e1e1afc1e483af093a000433e80b109ea1b9c327875b0e861aec3548149068611044d582f706220c4c05a913f00ee06ec45991ef03a605bc0ba819d02f102d62cb913f03761e8c2bb83ee812f013c27a91350a5e194c38786bf07920ebc24e80010cfa02c4373864f0eb61aa40a48343088226ac17b8311062606a403b81d30cbe1c04154844f06422ac403dc19d032e05e203bc6330c6e2d8c038c21f0b41013e27a913b23f6) (ReplayFast.packedGroup 6 0x2a344b181bb24250096001805b004a00e40018091117e06540fc803b0096015469a81bb067234e432e8d2f06b247ba02ac42500aa002c7098e71008647bc6b4856b0d69015640e864f06323db40218dd2809700ec00181850a5622fc04880250072144400f8297039a078c1d281e90ac200dc2a8835b0b760c3430782fd0dd21bb4493875900e100ee00188bf03f202440ca80391a5a39a4005881d084a0a2c6e5403980aa00e40128003009602440ca88bf03f2109401d8013034e331c086804712c900ee0488195117e07e440e84250c9e13d418c803b1ef9012e025800280ab0094007864b2386000c45f81f903ea09ac27a8351103a000c0258f7d008637c2025c74f004d00e63bd8003117e07e40078351023612dc27a826b00723dd4021881d1bbd00e600f9140804b000c012804b007208b401580028073009400180390097061445f81f91186130c73b86390c9626b425b8efb0cfe085c20e91308073003c43f864b0c9e1bf427a91c30d52227c001800f095a0d4431c88bf03f2046c1358039009645fc8ae82d7004d012e00f91748073003c00185d9103a10fc03c801f04ae3c72012c003004a00e40158d3a8073009400180390006012c25686530c9e353c666870f06320f240f28d5b003e3582025cd3d1a8232fc2e183c9194219640218ce8804b000c0128039898600ae0c288c2804b0094001864f095a1aa43658319113e44ac898801f803e009a012c351004a00ac019c027000500ae01584ad12a500ae0158003117e007c0fc8081023609b437b804722b900ae001881d069a024400f8195032200ac15381d500863e3a015cf770086378a012c003004a009e0488375117d00960408025003e45ac1368094804b45bc136886d2549007e0c280910b8e14ac2b081ac8007000c00f8c550006007c62380250006007c015802d0f2e2f0c0138c6080570094001801f0f2e2f0c632802718c200ac63180390cba011c1c4402b97e620745ee8043182a09ac938810108aa1302013cbf3116e193c8c486bb0d960c6444f8c6918d6048c0b8816102be07e40ca894713590096001801f0f2e2f0c6238c6d04da4a940cf8c668007019400180250056007c3158039005a1e5c02285bf0c9e19142e686a90d7647740b5816f02ee087c10d80590cba012c6eb836d1a7239d45a58b4d04ba1a740ce826480070094015801f004e000c0168e45210211ac10180010b7a26b425b867d1da6085c8418399019e148a013c0270f2e194c000864f0dfa199c35d803312e6020c04c8355067e18040d4911e809737544a1912c80671e5c013864f005a0c6493880431c26022c7b740278f2e012a012c02502060154015801f1a3a419c01390bf008a20746de4027a0ce42f4019839d004e36f2019d0c71cae194c45b864f0e1e00cc86091fb06324312019ce57044a20c444a8acb1dc63d5c86483dd0c5208ec21190c4804b00ac02a801f0f2e009428a80450c9e1b2c0198e45210216bc10f8806806714540238033012e080c6b489430599025e08d84b704d62382019cd371ede2434135882b0d7646141e640258f2e00cc32786cb012e41e4722908120ee344c6d682030b5e16542de80251da5025e40e808280671e5c2e780970c9e1b2c4b9885b013200cc890804305323daa019c64f0d52000433386530e761bf494d84f3033e083c0da81b703762d14881825b0065025e3cb90791c8a420410180010b7a26b425b867d1da6085c841841d08d641ec19b80431e8d022e32786cb04060a6408d84b71ed23db412c8f710f960c7a03dc81d1b85015602a80658056235202ac0550056007c315404b8c9e012a02ac7970c9e00ac00f804b8d961aec42d804b065a07b404c404ba24204fc892402b8056012c3a7801f1cae013e68e9067218a06ec94d90c2805700ac025801f009e344c001874f0c9e1aa403280450e9e344c001864f0d52019483c802d20f6010c1c3404f8e9e1e5c329864f0dfa0c6404086391a6a44a477a865d05224434482911e809700ac00f804f0096007c833404b803e15c4015804f020605248658e57160e2c0c68e864f0d76012c1d081bb01f2022a025c6530dfa1c3c5818b07005a43040e7866b11d2146c02583c3078a129402a404f809e01ea047c36700bd01ee001802d20f6344c8428e45024e3d1c83e81cf20f200e4689864f0d52010c032d07f1b5a16fc02f87f30aea0d6c84182911da5015619e864d0e55013e01687970c9e020402a879700b218e432786bb005a02cc04b81dd0682013c2e281ed2261016601c80591a7634d413685c303761e145b28c9f19a21b4469c40598ca202ca02ac0ab1a75013e8928787221500ee0218ca8806702d402c4003800a000c65c402b8056173c00f80332186395c68e9067253606ec16240338f2e00cc689907d1c8a41dc01d805520f228b4040822f2106013c76940559a260d1429887d88077015428a874f2462011401d4055a0fa344c3cb9079068a14c43a7907e8067052401980550a2a011c03280a1121a067c35d84cb23de1a8a02ac64f0d521aec058807b00aa34bc05092b50a2234d202ac64f0d5202d435d80010cce194c39d86fd0b9e15c40cf820f01f247bc02a826104b606d402c808e816b08640bb816c80f701ec69940b1a3f60d7a019c0330a2a019405880a18c9e1aa43a792311a6a)) (q (ReplayFast.packedGroup 6 0x1dc28b409985660a7a03bc033010605c403f85c70aca188423785b480d3171c2b2862100ba4b442da404b8066159401c801b009649dc03f85c70592189c2da85b3055e089c1ee8efd00d244e48fd81cb21f644cc21f80130e1501a600d8039219a421c108803d1bb5012e019801b0aca49dc03f85c70592189c2da85b3042e0abc11382b307ba166c025851123f6072c1cf8557057e0a4c1ad85e702e2119a025c6c50066085c01c810903f207cc230403980721dac00d80690066029403f8039013201dc04f8185117e07e4025801309b20ecc841821f03e61b148cf918905fa1fcc186809b1b59027e00d80690066029403f8039013201dc3b3804b8ca6020402586fd2106095485940998066159c2e380650c4201742da83dd042e020c0b8816d0d521bbc11b876a81070f1c0af405d8c4214da01cc0330036029403b803900ba024403281950132113c01e82a3010502660099101220a06ec10f8a8c80bb00e4052809f0026193c18c8676807300cc00d807f014a01dc034805d012222fc032819503f200e425b80be8073004c123821f02d200e402185be80bb017404c80b5017f193c18c84be813300cc2b385c70132188432285e3248d01fe93b81a506fa058c0bf820c80bb087c040807f032a017205ac005002631aa04cc0330b8e04cc04c8363077206ec3a2853b061a1422052c0330e9e01a2041d0ff0106377204fcc61075a440203bc91b122e01dc04f80130c9e0c64492409fa18a4ad48614077803601a403b8033007a03a4081809f218101de8fd803d00ee004c40e861b1b85027e86185292191025e0198567024101de1da90c480d302fc03480fd00ee024445f819503f2025c88380cf2121025e3cc876a80ef01a407e80970ed603341368013092101a607e801b006601dc45380bf016a01a445d8091030a069404f888d0026035c052892a813f00cc6d6908520f60d9417880e108a60bfc1ee8ed30aca171c04f4069817e00cc00d8077114e03f40488185034a230c0348013051e13d44484069806637648928365073606e43ce913100d2189c89540b5817e01dc07e801b016a04140729084820b004c06e892a81cb06140198dad06ca03847698017007e420c7a3821f0e0503861b28033045e1bbc9178919061a179c84140b5812222fc0fc8195030a230c21280e10026207405a40e19bb221c401f837a817f00f400d407781fa006c0728105000a01dc07088bb021e36ec05f9084821f001406b82e90eba36b206bcaeb1b66020431c80d681c30014256881d134237bc38786e7021e0c3c088827e80ef006c07e80e5020a0014070807709ea233c1e4866b215d01de072801b01fa0414070908501ca006c07e810501c222ec83d845315c2001401985710292268404080770e161bf43ba90830e520f7419485370a4a092a070c005095a268438786e701c20c3c13f817b02230f243e686be81c3001432291890066020425692770c72124409e89ad042e44c477d837b10de03843304105822204146298bd9189602946234105820a004c256881d17d104462178111002612b46408043041104460248033029231b4632826d08a60cac8fa81f9021231aa072c0fd00360444009803d02260c3c13c892b095a0392089c6ad095a1a6a088c03d020a001408780811b5a0b0c841410f895a20746ec410597ba31b42598c4681fb03f448d410380260762080c65501f103f607e883f01fa006c009881d007a24c207ec01b219600fc7ab837b08b200f4833839d0a0a36f207cc3650de21bf40b987248037006c012891a8037009400d40f386964a8a055c20b0155006e00d846081df0d940dc883713aa17ba00fc47104e5006e012801b075201c40778d23003e41ba077c3a900e2090c27a801f20cd006e077800300e203cc861906f06a220748748dc10036010c8778401015a3d72079c0ef00e2192433486530dfa4a2c17c853101f241c40798519120503e694580ef00e2192433480f9120614641c0906d23f641d207cc07101de194c37e82f901e7010c38840ef8486348a075ce8f03523a32071c4f51cd5018e02d8002806700cc03140d3807e3dca067c8d71bc503366308603220d030677f84f51dd902d601f8d808067235401980b5007e0c0205ac03d006502ce1fd8c6307f648aa058c45501e502ae0c1815c81430f2427a925d1f0502661a78132812f2224883408b830a238a041c0131039017602e8a8c80f30b040a383da80bb06ec099402780ba069408e401f804a246c00f80250006194c32786e706320bd403c801b8c9e1aec0c28091117e14ac0ca818f0366009c1058357039a0d6c00d803680f3431486b831d06860a3c1158aba803f009400f807181a632ec0098d1c803f009400f8071004a0bd4012881d00f2020c0228dbc81070a9c0228dc680f3000c012805911a901c640e80451b7d007e012801f1a5632ec6908d1f0cd60f2468e401f804a007c03886530e1e0bd403c90cb217e15648644079854e43e486d83ed1cc9007e01280030c9e0c6403c8083003e4312041c01f063a43d433590d680f3007c8704071a17a434c72c90cf07da433201dc185026a0242012c025007613146898013197101960c283c7012101660c28091003e0f1a02ac3c904c500ee012800300c6024445f8297030e00ea025c081215900ee04088188073) (ReplayFast.packedGroup 6 0xc1c1388459007a03ea037c08d016e005401c806f000614bc27a874f060e116471c80130fe20e0414788d3070a09dc37882e506c2074407f81c2816f02dc00a4097805a030201cc039011b0054041c02d00d3000c0864039802a000c3488015000600e404387cf06ca000c067826b011a1ee41bc848d060e06a471f8013206900e600a80030f9e00540018071203638bc009808c802b0edc01c801500d2020c01880710f9e11fc046c569020d020e281802880d300e401484fd023100560168039076e00a4223802d002a36bc80690870106031c76a4015805a01a400a878b20510056014802d002a031410e80971dfd01a61358029005a023400a80c5005a1e0c034408da05208c46e54039811a13f440083b7011a13f42fa803909ea03ac75a408d876e00b40698fcd1f763e547e78fa91d6209ac10e81131fb2038c14686c502e2467c3aa808c82273ea41358fd303523f6c0fb84590d961b1c0c488e481a70edc08c80d30226406c265819b205d034e018826b012607ac04b8ef301a600c208cd00b20ce3b4c098837b051a054415840f9805a4414084912880d304c46f1813100d203e4781411788620a1a08ac0cd1a11044e01e80b88223414c3678f3a821f00b4086c09f205104261b18244809b013492b8306820b13d48294103887e0efa080c2d70d1103f616b86a081f734249028e3080ef01ec03b40998132232207cc3310061020626a808081e71e8c01840ef905600c2075c821006103a6108803081cb1e1401840e3a42200c2070c0030f9d036e037802881af06fc1b187490bde0b9c2c540d3843a132c0f8814b05c5033e3718f38819b13d4685402182e20082062c02d013d02fe0aa8962817b06ac16540b780061ee2010c02109d901d6005800f1c61015e02b818f00ea028a05ac00309ea38c2059c6a1015f13e440f40a794f240ea047c1bf011d019e0168066814b128c0cd863c8147010c03840a1830a4ac204fc4f52075026e15d82b70189026604c903906ce40f204cc36906ca411a04bc19b099600c2043c00300e1020e034900c81030fd406d407b8006029a03bc0471e7501c624a8da080d706a47ec403b80063f340989106802b005401d406980063eac098909080cb003c0098cb680c74a048294059800608e2027c003122217e2025c03d1ad5012600188a2807700a40078140806300c427e80310006221201cc03d040900ce488814c80631dfc0018fba804f000c1db402585be101c12b80a3023d00163448003800a0104001401b914e06942f680268007009400188430006009472b4003804a018c018804f10ca00c4027883f0062000c027803300b2006c287887f06a21c3c87090f3063a0792018c00505ba000c0488185117e00ec0f4852b04a1006e00280330006024445f803b0592006c28a804708da077c93e83bc803700cc00282d7000602440ca8071009e011c00d8d1120de03cc7a2401b8c92193c35b831905d60a22002c0050036038c73f401b800a00cc00d8031007239bc024802d005e2fe41fd80811d1a0254726826d108a03ac74440499cde39ec7268049012200f40ca8d6d141a02dc0774049821a3a241fd80491d0603d406e8e15008635b2024c0330ad247ec01e8e8f1ada04040eb40398062006c002803900d613d40168e6d009200cc0258e770e9e209407d826b0b1100e600280390062006c002806900d600cc03f804909ea4ad40198e6d009639c473b85670c4a02bc73a85c700c901a6018801b000a01a4035c4f51c8901a695a84f5006639c43a780330ad239dc136803d1ad21f9c07c4065813216d404b82af0dea11da025c0330ae205241958757017900e627a8e688063009400dc949000b012c00d8005005e00e401880b3090200fc1c94039803600bc00280b3009600e484d881d007a37a201cc0050902006c01980310b8e1594025807f005a00e43a7805d0c42020c1fb85b507b2085c0ad82948073006c002802f016600cc409804b103a00c403f85650b8e026428b81090c4e14dc2da8217056a0a540ad85e700d60c5c18180870f6500c623080058066012c03f8065003600bc034874f007200144d0864f01021c3c35486bb006201dc01e83c909ea0ebc1ee805d070620746fa4077807e169c7b686311e8d00c632786bb0d521bf40168077007a13d4018881d1bd501de88b863120f500e6019874f005a01dc01c80330e9e31a46238c670376124c0d8835b180e0a4447d4077805a312c63e8c7f255a00f45f040698096019400d802f006601a4009803d00ee2684040870f09ea01ec1e48337007e028203dc02d03ce15348b14077805a00e627a803f007101a60198077000a193c040863900d21e1c0699271210901de0168c4718ca00fc1c58c1480d300b488d854d1de10196025801b005e215c03280330c9e01a42e7874f00ee00f441f884500f501de019906706320b12034c069007a13d4202906e80d300b486087872195019642b8c45103a00f45ed404b803600bc0014039989a31f460b834d18cd006e01c848100ca006c01c804b12e2087c096803f0b21019601c8460809700e40349087007201a4019804b00ca31bc002861b226d01a6019801b00fe012c041817100ee026c01985c70aca188402e80690b6a0c3420686168137012c0198517102501de019804b00ca00e4059801b065e))) (q (q (ReplayFast.packedGroup 6 0xdc00187cf000613e435082d7000d00de010800f0f5e03bc3f28ffd101a032c7f6402189ea08e40019010803f1a8400ec56905ba007a003c00700da00460038829000e00dc008804100c900460038011003a008401b803b064600fc0308070807f23c441683dd007d00ee61e80910082011c0ca806509963cf201bc0210022007400387cf00760f740228071007a019432482a50e7219a461e8d0d061a02440c28343006e0654044404584fa165201dc0070f9e00b40228071009600ec1728278809701c4008801d000e004c4078e3b0122065406b4045800e00f40328007010e0a943508d0d0ad2040c06f4021800e00b4004830f0ca61bf437386e90e720f7401087cf01320a9406c803d1a1900fe272888a8043001c00486530de2008403882d5020900861918060802313f4003c021003a004401f8045186e001c27d86a10ad240c40848060808b0044010801d008a008400e81310022012c895867b18d9012e010803f0022088415e801c807f008400e800b007e04c40258dad0b7e37641368b650b56014c6eb404b80420074008803f00660116098800b188e391427d85872102014c8414011808a004401fc021003a402c81885bf0d323424020803f0f9e0edc23f804c802301140058021003a04c42df801101020dec025856d080e014c143404ba3ae085c10f8dd72106068489440118042011400e8131007e0144023804b0a3e0042025c00b007e04c40258dd71a721e94841404b8ada0b7c12b84070276118c08b8079013618b2022c04b004200740228131007a002c021837b00a2024c27d8d3900a634da008c00b0ad2014c008404b808a008400e813100160144841805312750116010801d102a00f4010801d1a1238c40ff849f257900860018021012222fc0ca81f9008a010c79c8425201501160488195000601c480590310b161d2448a830d011500860018021201500ee3e7809913550086001814920622af45608c3700420c1c136803b007a3424243890d0382214408d92a50d96013c0e881bd033a491427f823512b900ee0018307206201c4407882c8043000c61b90310ade008403885bf06d2017c68480410f9e203c08340218ade000c01e8061090e0422008c0f92221002e008800b0042000c00a803b04721a2407289510a26250201dc07b0c5d005602280288023002c0088015064600ec0308028807700ec052804b060e016427b807680b302e4265404b807609b4049809c807720547c840158d2200ec0088021021e002c02c826d022a018c00a804b0d75018e136800f092101661918061060e01c402384e507ba01640318d0d08fa3382031c00f09ea23c482940599e7211f4818404b8c9e0284243403b8076020c005403b8022002c010803b060e011c0d4902f1a12206c0f08f38807700440058021060a40bc684881b04250056817850b1a110046020800b8022002c087401180b2002c010821d002a018c00884fd005a1e0c01d4011826200b4008804b01d239f2031c015000600f40144015804208740018059001600b4031864f01e61b2c92280150b5e09347104015800600b403981311fca00540c94073805a452400a914480c7000c016808480b3002c016900d005a000c076400b8042018c02c800b007a01cc01e80710f9e0bb480540738f9e01c41b286530de2246412790168017018c02c87cf1a0a027c183800b0ca61bf48058343081e01cc0518f348017018c02c800a813f01640318d05013e002e0058e2c813f016403187cf24ae47ec809405980b2018e03180050006005400e81310042087404f82b1016a00f407840b5802a008405a8131017502d6098814d01e637f204fc26d017e1e0a031c0630165021e27d80870039018e3e780210ad2005403187cf013e40c448a803d00e216b4056c03f1e71027e3e7800f00260fe465b803d00e216b401f84da80c704240314097800638e2043c4f30006013c183925720a5013e13684f9000611d471840218042013c2c6408389f203f2027c0830006013c3d3408384f6013e04b82d701063b0c001804e81070b5c04b86d900db000c07b4061808a1f3a027c8390039008601080030db200840018ec28043008404b832309f213f400e80151d71008604b83231022007400a8762803f1d3c0018307003e406c805802b101e12b200fc003003e004c05a8e38803f1d3c001830701c2007c021807109ea000c01690112076407c01583650ca6018461d401f81c2000c00f8087007a008434180030dc609bc05680cc804338347168cb7018638e200fc003005a027c1b288df09ea116479d401ba036402c7188d09205e3ce428c897d01cd005602780030d0a0054027806f00060084036880f122a229c00d82c9003e00ac183406d80061d3c256830680430054027806f0106000c03683070182004c1368003005613d4952811b1d8e30ec0ca81f9061e00840ae40c1809e000c3e4406d800615a4016929708e214440d4870d07a6105431184b90be6096413a806d00ea0fec009801b196d01b6288806d0aad013e00a806f011a030423f8043009d030604684fd016e030409884d68183192c8e180c109ee3bcc892821d2489030618382ad205d02de018901a811b010c014406f8472000c34840398a6a1f1200ac01500061f3c00a80030d22005400180cf00720054037874f0006) (ReplayFast.packedGroup 5 0x407080411a1201bc001819f2036001426580471e71001600180748003001c05b80070016000c000800f001224540018005007a01c2002c005000640b4056806f06ca49a4426400f800600d440740018016000c00380b3000a000c816902f001e0024000807f002601c41748595002240da009c06f0006193c93892bc80230f741f2805d20690006001800500de34240cf9119205a23fc327800113563ce435d866700ad003e007806f00061382007c06f000600d461b902f0ace1d3c81892ad00ce01c481a85c70a9600f43ed80bd0c0e0b442c78e31003607e41e0802301a23b0a003c00500de002c00184f509f21a8400387cf001e413c008888b0026024461d874f20a600540388111011e131a00ac0050016000c27a80070f9e413c71c803d01aa01540218f3a8027000c0ca801500e2000c01e80131c71005603780030e9e162c8294013800a000c82780d500aa3cec009805b0012037405140139a16065461d87a901450046001901f095a01ba007c4f50026025a003c06f0016000c27a800f002a001c0158010802b01bc002800309ea413c27c86a1203e09b471c83c90236193c9528095157607e4365819520ae0f741f481f701560f943dc82170012094c14080c8801f002c00184f90d421fb4445400b8bd600141a9800b002a00e2005c00b011a03d4013400b80de002c12f83230062036c0148aa5184a00bc00480170ca6192c322800f0dfa470c8c4802700320f741f383e51d623f6443782170f0607dc0b785f11fb500665528aa30e16218455d8739088211241ae841f0629005e15c80288017036c0148019011a009c07a8aa5001e00f4005400f80de00c4135864b01d609043af83370152209c349838d0912106425281b7021602c2005c0030505002603480a700061de40248fcc800f002461d4005800a001c48380070ffe00740198007800e00140148003003e00140148003015d0016002800b003a000c2cc800e8017003c27b801d0062002c0078003000e005c1368021033e258c08084f50072087c14d8776804300740078003007a140200bc01d001e000c00384f51fb601ec7e7823300d5003e00e8003000a00b47f0803d19fe3f4c00780431e59001600e8005003a00c400581310006001c0808021002e009200ec01d006e15747ce403794de0076003801d01650086028848e800f008400380310042001c3424021805a043c00181c902f90046001901e801f13d40078021007603bc01b8307203e47ec008403b804200dc007803b000600c445e84cb033e06647ff88671ff900ee01b83070fd613d40d48011203d00de007807d09ea00dc018901e806f)) (q (ReplayFast.packedGroup 2 0xcc4834005800a01bc000800b000e09b43cc815502a5001e0008007001204aa005c001000a01bc003800903fe002c1368ccc80170014037800102ae054a004c00900de00140008003001a054c0f7814f133500260378005000600040068158800f000c0988000800b00c4001c55d0003001c0058003205e) (ReplayFast.packedGroup 0 0xa00f4000806f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29253 : (runProg 6 (evenMask 217) (s29253,get4 s29253 0) p29253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 60] [63] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6513 := (m.poolC false [24, 53] [15] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [15] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [63] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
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
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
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
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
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
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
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
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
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
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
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
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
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
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h67 h69 h74 h83 h85 h89 h98 h115 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u32 := Z1625
  have u96 := Z1626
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
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s29253 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z5063,Z7561,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1316,Z6094,Z1316,Z1316⟩,⟨Z2228,(R Z6763 u74 74),Z2228,Z2228⟩,⟨Z3181,Z7172,Z3181,Z3181⟩⟩,⟨⟨(R u69 Z330 69),Z5247,(R (R Z7649 u85 85) u98 98),(R u69 Z330 69)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6306 u89 89),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2349 48),Z6868,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3424,(R Z7271 u74 74),Z3424,Z3424⟩⟩,⟨⟨Z676,Z5536,(R Z7737 u98 98),Z676⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6492 u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2671 116),Z6957,(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3680,Z7367,Z3680,Z3680⟩⟩,⟨⟨Z1029,Z5749,Z7852,Z1029⟩,⟨Z2024,(R Z6636 u118 118),Z2024,Z2024⟩,⟨Z2976,Z7081,Z2976,Z2976⟩,⟨Z3878,(R Z7481 u118 118),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z159,Z5103,(R (R Z7584 u83 83) u89 89),Z159⟩,⟨Z1376,(R Z6130 u98 98),Z1376,Z1376⟩,⟨(R u48 Z2254 48),(R Z6794 u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3250,(R Z7206 u74 74),Z3250,Z3250⟩⟩,⟨⟨Z404,Z5283,(R Z7669 u85 85),Z404⟩,⟨(R u32 Z1575 32),(R Z6359 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2404 48),Z6892,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3495,(R Z7297 u98 98),Z3495,Z3495⟩⟩,⟨⟨Z740,Z5582,(R (R Z7760 u98 98) u118 118),Z740⟩,⟨(R Z1866 u98 98),(R Z6520 u89 89),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2749,(R Z6985 u89 89),Z2749,Z2749⟩,⟨Z3739,Z7397,Z3739,Z3739⟩⟩,⟨⟨Z1114,Z5833,Z1114,Z1114⟩,⟨(R u112 Z2065 112),(R Z6688 u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7102 u83 83) u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z4775,(R Z7498 u83 83),Z4775,Z4775⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z5143,(R Z7603 u83 83),(R u69 (R u65 Z227 65) 69)⟩,⟨(R u32 Z1430 32),(R (R Z6188 u74 74) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2300,(R Z6816 u83 83),Z2300,Z2300⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7226 u74 74) u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5417,(R (R Z7690 u89 89) u98 98),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1636 32),(R (R Z6411 u83 83) u98 98),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2437 112),(R Z6909 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3533,(R (R Z7321 u83 83) u89 89),Z3533,Z3533⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5676,(R Z7789 u118 118),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1930,(R (R Z6552 u98 98) u118 118),Z1930,Z1930⟩,⟨Z2817,Z7008,Z2817,Z2817⟩,⟨Z3823,(R Z7421 u83 83),Z3823,Z3823⟩⟩,⟨⟨Z1167,(R Z5962 u74 74),Z1167,Z1167⟩,⟨Z2136,(R Z6720 u89 89),Z2136,Z2136⟩,⟨Z3075,(R (R Z7123 u89 89) u118 118),Z3075,Z3075⟩,⟨Z4854,(R Z7515 u89 89),Z4854,Z4854⟩⟩⟩,⟨⟨⟨(R u69 Z282 69),Z5189,(R Z7630 u83 83),(R u69 Z282 69)⟩,⟨Z1477,(R Z6248 u85 85),Z1477,Z1477⟩,⟨Z2327,(R Z6839 u98 98),Z2327,Z2327⟩,⟨Z3339,(R (R Z7244 u74 74) u89 89),Z3339,Z3339⟩⟩,⟨⟨(R Z617 u74 74),Z5484,(R Z7714 u89 89),(R Z617 u74 74)⟩,⟨(R u96 Z1657 96),(R (R Z6455 u85 85) u98 98),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2480 112),(R Z6933 u83 83),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3619,(R Z7342 u85 85),Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5712,(R Z7824 u118 118),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1988,Z6588,Z1988,Z1988⟩,⟨(R u116 Z2873 116),Z7036,(R u116 Z2873 116),(R u116 Z2873 116)⟩,⟨Z3860,(R Z7442 u89 89),Z3860,Z3860⟩⟩,⟨⟨(R u32 Z1221 32),(R Z6050 u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2193,Z6741,Z2193,Z2193⟩,⟨(R (R Z3131 u53 53) u57 57),Z7142,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,⟨Z4991,(R Z7534 u118 118),Z4991,Z4991⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5067,(R (R (R Z7567 u83 83) u85 85) u89 89),(R u1 Z39 1)⟩,⟨Z1333,Z6100,Z1333,Z1333⟩,⟨Z2232,Z6771,Z2232,Z2232⟩,⟨Z3191,(R Z7186 u74 74),Z3191,Z3191⟩⟩,⟨⟨Z353,Z5259,(R Z7653 u85 85),Z353⟩,⟨(R u32 Z1523 32),Z6320,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2359 48),(R Z6877 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3434,(R (R Z7283 u74 74) u118 118),Z3434,Z3434⟩⟩,⟨⟨Z680,Z5541,(R Z7741 u98 98),Z680⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6496 u89 89) u98 98),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z6961 u83 83) u98 98),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3701,Z7374,Z3701,Z3701⟩⟩,⟨⟨(R Z1036 u83 83),Z5794,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z2028,Z6648,Z2028,Z2028⟩,⟨Z2985,(R Z7085 u98 98),Z2985,Z2985⟩,⟨Z3883,Z7485,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5110,(R (R Z7588 u83 83) u98 98),(R Z164 u3 3)⟩,⟨(R (R Z1407 u83 83) u89 89),Z6142,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2261 48),Z6799,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3258,(R Z7213 u74 74),Z3258,Z3258⟩⟩,⟨⟨Z472,Z5291,(R (R Z7678 u85 85) u118 118),Z472⟩,⟨(R u32 Z1580 32),Z6368,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2408 48),Z6897,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3505,Z7306,Z3505,Z3505⟩⟩,⟨⟨Z761,Z5586,(R Z7764 u98 98),Z761⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6524 u89 89),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u50 Z2753 50),(R Z6990 u89 89),(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3759,Z7403,Z3759,Z3759⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5846,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2083,Z6698,Z2083,Z2083⟩,⟨Z3031,(R Z7106 u83 83),Z3031,Z3031⟩,⟨Z4802,(R (R Z7502 u85 85) u98 98),Z4802,Z4802⟩⟩⟩,⟨⟨⟨Z247,Z5147,(R Z7609 u83 83),Z247⟩,⟨(R u96 Z1445 96),(R Z6198 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2306,(R Z6821 u85 85),Z2306,Z2306⟩,⟨Z3321,(R (R Z7230 u74 74) u85 85),Z3321,Z3321⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5429,(R (R Z7695 u89 89) u98 98),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1645 96),(R Z6418 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2462 48),(R Z6914 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3559,(R Z7328 u83 83),Z3559,Z3559⟩⟩,⟨⟨Z883,Z5681,Z7795,Z883⟩,⟨Z1942,(R Z6560 u98 98),Z1942,Z1942⟩,⟨Z2827,(R Z7017 u118 118),Z2827,Z2827⟩,⟨Z3827,(R Z7425 u85 85),Z3827,Z3827⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z5992 u98 98),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2145,(R Z6726 u118 118),Z2145,Z2145⟩,⟨(R u116 Z3086 116),(R Z7127 u89 89),(R u116 Z3086 116),(R u116 Z3086 116)⟩,⟨Z4900,(R Z7520 u89 89),Z4900,Z4900⟩⟩⟩,⟨⟨⟨Z289,Z5211,(R (R Z7634 u85 85) u89 89),Z289⟩,⟨Z1482,(R Z6256 u98 98),Z1482,Z1482⟩,⟨Z2333,(R Z6844 u98 98),Z2333,Z2333⟩,⟨Z3375,(R (R Z7248 u74 74) u98 98),Z3375,Z3375⟩⟩,⟨⟨Z628,Z5502,(R (R Z7723 u89 89) u118 118),Z628⟩,⟨(R u50 Z1726 50),(R Z6462 u85 85),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u112 Z2484 112),Z6937,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3644,(R Z7349 u89 89),Z3644,Z3644⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5724,Z7828,(R (R Z958 u17 17) u51 51)⟩,⟨Z1996,Z6602,Z1996,Z1996⟩,⟨(R u113 Z2927 113),(R (R Z7043 u74 74) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3864,(R Z7446 u98 98),Z3864,Z3864⟩⟩,⟨⟨(R u96 Z1242 96),(R Z6061 u98 98),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2205,Z6747,Z2205,Z2205⟩,⟨Z3152,Z7150,Z3152,Z3152⟩,⟨Z5006,Z7538,Z5006,Z5006⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5071,(R (R (R Z7573 u83 83) u85 85) u118 118),(R u1 Z43 1)⟩,⟨(R Z1355 u89 89),Z6109,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2238,Z6779,Z2238,Z2238⟩,⟨Z3222,(R (R Z7191 u74 74) u89 89),Z3222,Z3222⟩⟩,⟨⟨Z372,Z5263,(R Z7659 u85 85),Z372⟩,⟨(R u32 Z1534 32),Z6336,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2375 112),Z6882,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3445,(R Z7288 u74 74),Z3445,Z3445⟩⟩,⟨⟨Z721,Z5562,(R Z7746 u98 98),Z721⟩,⟨Z1831,(R Z6505 u89 89),Z1831,Z1831⟩,⟨(R u113 Z2718 113),(R (R Z6971 u85 85) u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3707,Z7379,Z3707,Z3707⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5811,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2038 48),(R Z6675 u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2994 u114 114),(R Z7090 u118 118),(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z4751,(R (R Z7489 u83 83) u85 85),Z4751,Z4751⟩⟩⟩,⟨⟨⟨Z187,Z5127,(R (R Z7593 u83 83) u98 98),Z187⟩,⟨(R Z1411 u83 83),Z6156,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u112 Z2275 112),Z6805,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3264,(R (R (R Z7217 u74 74) u83 83) u98 98),Z3264,Z3264⟩⟩,⟨⟨(R Z481 u9 9),Z5304,(R Z7682 u85 85),(R Z481 u9 9)⟩,⟨(R u96 Z1602 96),(R Z6384 u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2428 112),(R Z6901 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3514,(R Z7310 u98 98),Z3514,Z3514⟩⟩,⟨⟨Z773,Z5624,(R Z7768 u98 98),Z773⟩,⟨(R u69 Z1901 69),(R Z6536 u98 98),(R u69 Z1901 69),(R u69 Z1901 69)⟩,⟨Z2795,(R Z6994 u98 98),Z2795,Z2795⟩,⟨Z3763,Z7409,Z3763,Z3763⟩⟩,⟨⟨(R Z1147 u118 118),Z5865,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6704,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3044,(R Z7110 u85 85),Z3044,Z3044⟩,⟨Z4817,(R (R Z7507 u85 85) u118 118),Z4817,Z4817⟩⟩⟩,⟨⟨⟨Z264,Z5164,(R Z7615 u83 83),Z264⟩,⟨(R u96 Z1452 96),(R Z6222 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2311,(R Z6826 u85 85),Z2311,Z2311⟩,⟨Z3326,(R (R Z7235 u74 74) u85 85),Z3326,Z3326⟩⟩,⟨⟨Z567,Z5455,(R (R Z7700 u89 89) u118 118),Z567⟩,⟨(R u96 Z1649 96),(R Z6436 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2471 48),(R Z6922 u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3572,(R (R Z7332 u85 85) u89 89),Z3572,Z3572⟩⟩,⟨⟨(R u50 Z899 50),Z5692,(R Z7810 u118 118),(R u50 Z899 50)⟩,⟨Z1959,(R Z6566 u98 98),Z1959,Z1959⟩,⟨(R Z2835 u115 115),(R Z7027 u118 118),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3831,(R Z7431 u85 85),Z3831,Z3831⟩⟩,⟨⟨(R u32 Z1203 32),Z6032,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2162,(R Z6731 u74 74),Z2162,Z2162⟩,⟨Z3108,(R (R Z7132 u98 98) u118 118),Z3108,Z3108⟩,⟨Z4910,(R Z7524 u98 98),Z4910,Z4910⟩⟩⟩,⟨⟨⟨Z308,Z5223,(R (R Z7639 u85 85) u89 89),Z308⟩,⟨Z1486,Z6278,Z1486,Z1486⟩,⟨Z2340,(R Z6851 u118 118),Z2340,Z2340⟩,⟨Z3388,(R (R Z7253 u74 74) u98 98),Z3388,Z3388⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5508,(R Z7727 u89 89),(R (R Z643 u5 5) u9 9)⟩,⟨Z1730,(R (R Z6474 u85 85) u118 118),Z1730,Z1730⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R Z6946 u83 83),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,⟨Z3651,(R Z7355 u98 98),Z3651,Z3651⟩⟩,⟨⟨Z989,Z5731,(R Z7843 u118 118),Z989⟩,⟨Z2010,Z6614,Z2010,Z2010⟩,⟨Z2946,Z7054,Z2946,Z2946⟩,⟨Z3870,(R Z7451 u98 98),Z3870,Z3870⟩⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z6073,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2215,(R (R Z6753 u74 74) u89 89),Z2215,Z2215⟩,⟨Z3156,(R Z7163 u118 118),Z3156,Z3156⟩,⟨Z5054,Z7544,Z5054,Z5054⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z5091,(R (R Z7577 u83 83) u85 85),Z141⟩,⟨Z1362,(R Z6120 u83 83),Z1362,Z1362⟩,⟨(R u48 Z2243 48),Z6789,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3234,(R (R Z7202 u74 74) u83 83),Z3234,Z3234⟩⟩,⟨⟨Z379,Z5267,(R Z7664 u85 85),Z379⟩,⟨(R u96 Z1558 96),Z6348,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2388 112),Z6887,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3452,(R Z7292 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z736,Z5574,(R Z7751 u98 98),Z736⟩,⟨Z1851,(R (R Z6513 u89 89) u118 118),Z1851,Z1851⟩,⟨(R u50 Z2745 50),(R Z6980 u85 85),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3719,(R Z7391 u118 118),Z3719,Z3719⟩⟩,⟨⟨Z1101,Z5816,Z1101,Z1101⟩,⟨(R u48 Z2048 48),(R Z6681 u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3005,(R (R Z7096 u83 83) u89 89),Z3005,Z3005⟩,⟨Z4763,(R Z7493 u83 83),Z4763,Z4763⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5139,(R Z7597 u83 83),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1419 32),Z6168,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2285 112),(R Z6810 u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7222 u74 74) u83 83) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z518,Z5310,(R Z7686 u85 85),Z518⟩,⟨(R u96 Z1607 96),(R (R Z6406 u83 83) u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2432 112),(R (R Z6905 u74 74) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3522,Z7317,Z3522,Z3522⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5659,Z7775,(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1918 u97 97),(R Z6544 u98 98),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6999 u98 98),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3783,(R (R Z7413 u83 83) u98 98),Z3783,Z3783⟩⟩,⟨⟨Z1160,Z5883,Z1160,Z1160⟩,⟨(R (R Z2131 u73 73) u97 97),Z6715,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z3051 u115 115),(R Z7116 u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z4838,(R Z7511 u85 85),Z4838,Z4838⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5183,(R (R Z7626 u83 83) u118 118),(R Z272 u5 5)⟩,⟨Z1466,(R Z6231 u74 74),Z1466,Z1466⟩,⟨Z2315,(R Z6832 u89 89),Z2315,Z2315⟩,⟨Z3333,(R (R Z7239 u74 74) u89 89),Z3333,Z3333⟩⟩,⟨⟨Z591,Z5477,(R Z7709 u89 89),Z591⟩,⟨(R u96 Z1653 96),(R Z6448 u83 83),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2475 112),Z6928,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3615,(R Z7336 u85 85),Z3615,Z3615⟩⟩,⟨⟨(R Z904 u17 17),Z5705,Z7815,(R Z904 u17 17)⟩,⟨(R (R Z1976 u98 98) u118 118),Z6576,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2840,Z7031,Z2840,Z2840⟩,⟨Z3855,(R Z7435 u89 89),Z3855,Z3855⟩⟩,⟨⟨(R u32 Z1215 32),Z6040,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z6736 u85 85),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7136 u98 98),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,⟨Z4955,(R Z7529 u98 98),Z4955,Z4955⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5231,(R (R Z7644 u85 85) u98 98),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R Z1514 u85 85) u89 89),Z6288,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2344,Z6860,Z2344,Z2344⟩,⟨Z3397,(R Z7257 u74 74),Z3397,Z3397⟩⟩,⟨⟨(R u69 Z652 69),Z5528,(R Z7732 u89 89),(R u69 Z652 69)⟩,⟨Z1765,(R Z6482 u85 85),Z1765,Z1765⟩,⟨(R u50 (R u49 Z2530 49) 50),Z6950,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3666,(R Z7360 u98 98),Z3666,Z3666⟩⟩,⟨⟨(R Z1011 u52 52),Z5744,(R Z7847 u118 118),(R Z1011 u52 52)⟩,⟨Z2019,Z6624,Z2019,Z2019⟩,⟨(R u50 Z2960 50),Z7067,(R u50 Z2960 50),(R u50 Z2960 50)⟩,⟨Z3874,(R Z7463 u118 118),Z3874,Z3874⟩⟩,⟨⟨Z1307,(R Z6082 u118 118),Z1307,Z1307⟩,⟨Z2224,(R (R Z6759 u74 74) u118 118),Z2224,Z2224⟩,⟨Z3166,Z7167,Z3166,Z3166⟩,⟨Z5059,(R Z7557 u118 118),Z5059,Z5059⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5064,Z7562,(R u1 Z36 1)⟩,⟨Z1317,Z6096,Z1317,Z1317⟩,⟨Z2229,(R Z6767 u85 85),Z2229,Z2229⟩,⟨Z3182,(R (R Z7177 u74 74) u89 89),Z3182,Z3182⟩⟩,⟨⟨(R u69 Z341 69),Z5253,(R (R Z7650 u85 85) u98 98),(R u69 Z341 69)⟩,⟨(R u32 Z1520 32),(R Z6310 u98 98),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2350 48),(R Z6874 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3427,(R (R Z7273 u74 74) u118 118),Z3427,Z3427⟩⟩,⟨⟨Z677,Z5537,(R Z7738 u98 98),Z677⟩,⟨Z1796,(R (R Z6493 u89 89) u98 98),Z1796,Z1796⟩,⟨(R u116 Z2672 116),Z6958,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3684,Z7369,Z3684,Z3684⟩⟩,⟨⟨(R u116 Z1030 116),Z5751,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2025,Z6640,Z2025,Z2025⟩,⟨Z2978,(R Z7082 u83 83),Z2978,Z2978⟩,⟨Z3879,(R Z7482 u118 118),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z161,Z5104,(R (R Z7585 u83 83) u89 89),Z161⟩,⟨Z1380,Z6134,Z1380,Z1380⟩,⟨(R u48 Z2255 48),(R Z6795 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3251,(R Z7207 u74 74),Z3251,Z3251⟩⟩,⟨⟨Z405,Z5284,(R Z7670 u85 85),Z405⟩,⟨(R u32 Z1576 32),(R Z6361 u98 98),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2405 48),Z6893,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3500,(R Z7302 u118 118),Z3500,Z3500⟩⟩,⟨⟨Z741,Z5583,(R (R Z7761 u98 98) u118 118),Z741⟩,⟨Z1871,(R Z6521 u89 89),Z1871,Z1871⟩,⟨Z2750,(R (R Z6987 u89 89) u118 118),Z2750,Z2750⟩,⟨Z3741,(R Z7399 u85 85),Z3741,Z3741⟩⟩,⟨⟨Z1121,Z5836,Z1121,Z1121⟩,⟨(R u112 Z2067 112),Z6690,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7103 u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z4779,(R Z7499 u83 83),Z4779,Z4779⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z5144,(R Z7604 u83 83),(R u69 (R u65 Z231 65) 69)⟩,⟨(R u32 Z1431 32),(R (R Z6190 u74 74) u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2301,(R Z6817 u83 83),Z2301,Z2301⟩,⟨Z3317,(R (R (R Z7227 u74 74) u85 85) u89 89),Z3317,Z3317⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5422,(R (R (R Z7692 u89 89) u98 98) u118 118),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1642 32),(R (R Z6412 u83 83) u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2457 48),(R Z6910 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3543,(R (R Z7322 u83 83) u98 98),Z3543,Z3543⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5677,(R Z7790 u118 118),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1931,(R Z6556 u98 98),Z1931,Z1931⟩,⟨Z2821,(R Z7011 u118 118),Z2821,Z2821⟩,⟨Z3824,(R Z7422 u83 83),Z3824,Z3824⟩⟩,⟨⟨Z1173,(R Z5964 u74 74),Z1173,Z1173⟩,⟨Z2140,(R Z6721 u98 98),Z2140,Z2140⟩,⟨(R Z3077 u52 52),(R Z7124 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩,⟨Z4868,(R (R Z7517 u89 89) u118 118),Z4868,Z4868⟩⟩⟩,⟨⟨⟨(R u69 Z283 69),Z5192,(R Z7631 u83 83),(R u69 Z283 69)⟩,⟨Z1479,(R Z6250 u89 89),Z1479,Z1479⟩,⟨Z2328,(R Z6840 u98 98),Z2328,Z2328⟩,⟨Z3351,(R (R Z7245 u74 74) u89 89),Z3351,Z3351⟩⟩,⟨⟨Z618,Z5487,(R Z7715 u89 89),Z618⟩,⟨(R u96 Z1658 96),(R (R Z6456 u85 85) u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2481 112),(R Z6934 u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3620,(R (R Z7343 u89 89) u98 98),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5720,(R Z7825 u118 118),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1989,Z6595,Z1989,Z1989⟩,⟨(R Z2890 u118 118),(R Z7039 u74 74),(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z3861,(R Z7443 u89 89),Z3861,Z3861⟩⟩,⟨⟨(R u96 Z1229 96),(R Z6054 u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2200,(R Z6743 u118 118),Z2200,Z2200⟩,⟨Z3133,Z7144,Z3133,Z3133⟩,⟨Z5001,Z7535,Z5001,Z5001⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5068,(R (R (R Z7568 u83 83) u85 85) u98 98),(R u1 Z40 1)⟩,⟨Z1348,(R Z6102 u74 74),Z1348,Z1348⟩,⟨Z2235,(R Z6774 u118 118),Z2235,Z2235⟩,⟨(R Z3208 u118 118),(R Z7188 u74 74),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z354,Z5260,(R (R Z7655 u85 85) u118 118),Z354⟩,⟨(R u32 Z1531 32),(R Z6330 u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2361 48),Z6878,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3436,(R (R Z7284 u74 74) u118 118),Z3436,Z3436⟩⟩,⟨⟨Z695,Z5551,(R (R Z7743 u98 98) u118 118),Z695⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6498 u89 89),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z6966 u83 83) u118 118),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3703,Z7375,Z3703,Z3703⟩⟩,⟨⟨Z1044,Z5807,Z1044,Z1044⟩,⟨Z2029,Z6652,Z2029,Z2029⟩,⟨Z2988,Z7086,Z2988,Z2988⟩,⟨Z3884,Z7486,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5114,(R (R Z7589 u83 83) u98 98),(R Z165 u3 3)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z6150 u118 118),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u112 Z2269 112),(R Z6801 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3260,(R Z7214 u74 74),Z3260,Z3260⟩⟩,⟨⟨Z475,Z5293,(R (R Z7679 u85 85) u118 118),Z475⟩,⟨(R u32 Z1581 32),Z6369,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2409 48),Z6898,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3506,(R Z7307 u83 83),Z3506,Z3506⟩⟩,⟨⟨Z768,Z5601,(R Z7765 u98 98),Z768⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6528 u89 89),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2754,(R Z6991 u89 89),Z2754,Z2754⟩,⟨Z3760,Z7404,Z3760,Z3760⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5852,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2084,Z6700,Z2084,Z2084⟩,⟨Z3032,(R (R Z7107 u85 85) u89 89),Z3032,Z3032⟩,⟨Z4804,(R Z7503 u85 85),Z4804,Z4804⟩⟩⟩,⟨⟨⟨Z261,Z5152,(R Z7610 u83 83),Z261⟩,⟨(R u96 Z1446 96),(R Z6202 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2307,(R Z6822 u85 85),Z2307,Z2307⟩,⟨Z3323,(R (R Z7231 u74 74) u85 85),Z3323,Z3323⟩⟩,⟨⟨(R Z563 u67 67),Z5430,(R (R Z7696 u89 89) u98 98),(R Z563 u67 67)⟩,⟨(R u96 Z1646 96),(R Z6424 u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2465 48),(R Z6915 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3560,(R Z7329 u83 83),Z3560,Z3560⟩⟩,⟨⟨Z894,Z5684,(R Z7798 u118 118),Z894⟩,⟨Z1943,(R Z6561 u98 98),Z1943,Z1943⟩,⟨Z2829,Z7018,Z2829,Z2829⟩,⟨Z3828,(R Z7427 u85 85),Z3828,Z3828⟩⟩,⟨⟨(R Z1198 u85 85),(R Z6012 u118 118),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2146,Z6727,Z2146,Z2146⟩,⟨(R u116 Z3087 116),(R Z7128 u98 98),(R u116 Z3087 116),(R u116 Z3087 116)⟩,⟨Z4901,(R Z7521 u89 89),Z4901,Z4901⟩⟩⟩,⟨⟨⟨Z293,Z5213,(R (R Z7635 u85 85) u89 89),Z293⟩,⟨Z1483,Z6262,Z1483,Z1483⟩,⟨Z2334,(R Z6846 u98 98),Z2334,Z2334⟩,⟨Z3378,(R (R Z7249 u74 74) u98 98),Z3378,Z3378⟩⟩,⟨⟨Z634,Z5503,(R (R Z7724 u89 89) u118 118),Z634⟩,⟨Z1727,(R Z6467 u85 85),Z1727,Z1727⟩,⟨(R u112 Z2485 112),(R Z6941 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3645,(R Z7352 u89 89),Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5727,Z7829,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2001,(R Z6610 u118 118),Z2001,Z2001⟩,⟨(R u113 Z2930 113),(R Z7044 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3866,(R (R Z7448 u98 98) u118 118),Z3866,Z3866⟩⟩,⟨⟨(R u96 Z1245 96),(R Z6062 u98 98),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2209,(R Z6748 u74 74),Z2209,Z2209⟩,⟨Z3153,(R Z7153 u118 118),Z3153,Z3153⟩,⟨Z5007,Z7539,Z5007,Z5007⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5072,(R (R Z7574 u83 83) u85 85),(R u1 Z44 1)⟩,⟨(R (R Z1356 u74 74) u89 89),Z6110,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2239,(R Z6780 u83 83),Z2239,Z2239⟩,⟨Z3223,(R (R Z7192 u74 74) u98 98),Z3223,Z3223⟩⟩,⟨⟨Z375,Z5264,(R Z7660 u85 85),Z375⟩,⟨(R u32 Z1535 32),Z6338,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2376 112),Z6883,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3446,(R Z7289 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R Z723 u74 74),Z5563,(R Z7747 u98 98),(R Z723 u74 74)⟩,⟨Z1833,(R Z6506 u89 89),Z1833,Z1833⟩,⟨(R u113 Z2719 113),(R (R Z6972 u85 85) u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3708,(R Z7388 u118 118),Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5813,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2039 48),(R Z6676 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2996 u114 114),Z7091,(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z4754,(R (R Z7490 u83 83) u89 89),Z4754,Z4754⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5133,(R (R Z7594 u83 83) u98 98),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1412 u83 83) u89 89),Z6158,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u112 Z2279 112),(R (R Z6806 u83 83) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7218 u74 74) u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z483 u9 9),Z5305,(R Z7683 u85 85),(R Z483 u9 9)⟩,⟨(R u96 Z1603 96),Z6397,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2429 112),(R Z6902 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3515,Z7312,Z3515,Z3515⟩⟩,⟨⟨Z774,Z5652,Z7769,Z774⟩,⟨(R u69 Z1906 69),(R Z6538 u98 98),(R u69 Z1906 69),(R u69 Z1906 69)⟩,⟨Z2796,(R (R Z6996 u98 98) u118 118),Z2796,Z2796⟩,⟨Z3764,Z7410,Z3764,Z3764⟩⟩,⟨⟨Z1148,Z5869,Z1148,Z1148⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6710,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3046 u115 115),(R Z7111 u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z4818,(R Z7508 u85 85),Z4818,Z4818⟩⟩⟩,⟨⟨⟨Z267,Z5167,(R (R Z7623 u83 83) u118 118),Z267⟩,⟨(R u96 Z1456 96),(R Z6224 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2312,(R Z6828 u85 85),Z2312,Z2312⟩,⟨Z3327,(R (R Z7236 u74 74) u85 85),Z3327,Z3327⟩⟩,⟨⟨Z586,Z5459,(R Z7704 u89 89),Z586⟩,⟨(R u96 Z1650 96),(R Z6440 u83 83),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2472 112),Z6924,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3579,(R (R Z7333 u85 85) u98 98),Z3579,Z3579⟩⟩,⟨⟨(R u50 Z901 50),Z5699,(R Z7811 u118 118),(R u50 Z901 50)⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z6568 u98 98),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R Z2836 u115 115),(R Z7028 u118 118),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3832,(R Z7432 u85 85),Z3832,Z3832⟩⟩,⟨⟨(R u32 Z1209 32),(R Z6034 u74 74),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2165,Z6733,Z2165,Z2165⟩,⟨Z3109,(R Z7133 u98 98),Z3109,Z3109⟩,⟨Z4916,(R (R Z7526 u98 98) u118 118),Z4916,Z4916⟩⟩⟩,⟨⟨⟨Z309,Z5224,(R (R Z7641 u85 85) u89 89),Z309⟩,⟨Z1502,Z6280,Z1502,Z1502⟩,⟨Z2341,Z6854,Z2341,Z2341⟩,⟨Z3393,(R (R Z7254 u74 74) u98 98),Z3393,Z3393⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5521,(R Z7728 u89 89),(R (R Z644 u5 5) u9 9)⟩,⟨(R u50 Z1731 50),(R (R Z6476 u85 85) u118 118),(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z6947 u85 85),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3656,(R (R Z7357 u98 98) u118 118),Z3656,Z3656⟩⟩,⟨⟨Z992,Z5733,(R Z7844 u118 118),Z992⟩,⟨Z2014,Z6616,Z2014,Z2014⟩,⟨(R u50 Z2957 50),(R Z7055 u83 83),(R u50 Z2957 50),(R u50 Z2957 50)⟩,⟨Z3871,(R Z7452 u98 98),Z3871,Z3871⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6074,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2217,(R (R Z6754 u74 74) u98 98),Z2217,Z2217⟩,⟨Z3157,(R Z7164 u118 118),Z3157,Z3157⟩,⟨Z5056,Z7545,Z5056,Z5056⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z5093,(R (R (R Z7578 u83 83) u89 89) u98 98),Z152⟩,⟨Z1371,(R Z6122 u85 85),Z1371,Z1371⟩,⟨(R u48 Z2247 48),Z6791,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3235,(R (R Z7203 u74 74) u85 85),Z3235,Z3235⟩⟩,⟨⟨Z380,Z5272,(R Z7665 u85 85),Z380⟩,⟨(R u96 Z1560 96),(R Z6352 u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2389 112),(R Z6889 u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3460,(R Z7294 u83 83),Z3460,Z3460⟩⟩,⟨⟨Z737,Z5576,(R Z7752 u98 98),Z737⟩,⟨(R u116 Z1852 116),(R (R Z6514 u89 89) u118 118),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u50 Z2746 50),(R Z6981 u85 85),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3721,Z7392,Z3721,Z3721⟩⟩,⟨⟨Z1102,Z5825,Z1102,Z1102⟩,⟨(R u48 Z2050 48),(R Z6683 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3006,(R (R Z7097 u83 83) u98 98),Z3006,Z3006⟩,⟨Z4767,(R Z7494 u83 83),Z4767,Z4767⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5140,(R (R Z7600 u83 83) u118 118),(R Z192 u67 67)⟩,⟨(R u32 Z1424 32),(R Z6174 u74 74),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2286 112),(R (R Z6813 u83 83) u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7223 u74 74) u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z519,Z5312,(R Z7687 u85 85),Z519⟩,⟨(R u96 Z1608 96),(R (R Z6408 u83 83) u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2433 112),(R (R Z6906 u74 74) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3524,Z7318,Z3524,Z3524⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5661,(R Z7777 u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1924,(R (R Z6549 u98 98) u118 118),Z1924,Z1924⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7000 u98 98),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3817,(R (R Z7418 u83 83) u118 118),Z3817,Z3817⟩⟩,⟨⟨Z1161,(R Z5887 u74 74),Z1161,Z1161⟩,⟨(R (R Z2133 u73 73) u97 97),Z6716,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3052,(R Z7117 u85 85),Z3052,Z3052⟩,⟨Z4848,(R (R Z7512 u89 89) u98 98),Z4848,Z4848⟩⟩⟩,⟨⟨⟨(R u69 Z276 69),Z5184,(R Z7627 u83 83),(R u69 Z276 69)⟩,⟨Z1471,(R Z6242 u83 83),Z1471,Z1471⟩,⟨Z2318,(R (R Z6834 u89 89) u118 118),Z2318,Z2318⟩,⟨Z3335,(R (R Z7240 u74 74) u89 89),Z3335,Z3335⟩⟩,⟨⟨Z600,Z5478,(R Z7710 u89 89),Z600⟩,⟨(R u96 Z1654 96),(R (R Z6450 u85 85) u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2476 112),Z6930,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3616,(R (R Z7338 u85 85) u118 118),Z3616,Z3616⟩⟩,⟨⟨Z920,Z5706,Z7816,Z920⟩,⟨Z1977,(R Z6582 u118 118),Z1977,Z1977⟩,⟨(R Z2862 u52 52),Z7033,(R Z2862 u52 52),(R Z2862 u52 52)⟩,⟨Z3856,(R Z7437 u89 89),Z3856,Z3856⟩⟩,⟨⟨(R u32 Z1216 32),Z6042,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z6737 u89 89),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7137,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,⟨Z4957,(R Z7530 u98 98),Z4957,Z4957⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5233,(R (R Z7645 u85 85) u98 98),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1515 u89 89),Z6290,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2345,Z6862,Z2345,Z2345⟩,⟨Z3399,(R (R Z7260 u74 74) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u69 Z653 69),Z5529,(R Z7733 u98 98),(R u69 Z653 69)⟩,⟨Z1770,(R Z6484 u85 85),Z1770,Z1770⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6951,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3668,(R Z7361 u98 98),Z3668,Z3668⟩⟩,⟨⟨(R Z1015 u52 52),Z5745,(R Z7848 u118 118),(R Z1015 u52 52)⟩,⟨Z2020,Z6626,Z2020,Z2020⟩,⟨Z2962,Z7068,Z2962,Z2962⟩,⟨Z3875,(R Z7469 u118 118),Z3875,Z3875⟩⟩,⟨⟨Z1310,(R Z6084 u118 118),Z1310,Z1310⟩,⟨Z2225,(R Z6760 u74 74),Z2225,Z2225⟩,⟨Z3167,Z7168,Z3167,Z3167⟩,⟨Z5060,(R Z7558 u118 118),Z5060,Z5060⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z5065,Z7563,(R u1 Z37 1)⟩,⟨Z1327,Z6098,Z1327,Z1327⟩,⟨Z2230,(R Z6768 u89 89),Z2230,Z2230⟩,⟨Z3184,(R (R Z7178 u74 74) u98 98),Z3184,Z3184⟩⟩,⟨⟨(R u69 Z342 69),Z5257,(R (R Z7651 u85 85) u98 98),(R u69 Z342 69)⟩,⟨(R u32 Z1521 32),Z6316,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2351 48),(R Z6875 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3430,(R Z7276 u74 74),Z3430,Z3430⟩⟩,⟨⟨Z678,Z5538,(R Z7739 u98 98),Z678⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6494 u89 89) u98 98),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u116 Z2673 116),(R (R Z6959 u83 83) u85 85),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3688,(R Z7372 u118 118),Z3688,Z3688⟩⟩,⟨⟨(R u116 Z1031 116),Z5788,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2026,Z6642,Z2026,Z2026⟩,⟨Z2979,(R Z7083 u85 85),Z2979,Z2979⟩,⟨Z3880,Z7483,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z5106,(R (R Z7586 u83 83) u89 89),(R Z162 u3 3)⟩,⟨Z1383,Z6136,Z1383,Z1383⟩,⟨(R u48 Z2259 48),(R Z6796 u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3252,(R Z7208 u74 74),Z3252,Z3252⟩⟩,⟨⟨Z470,Z5287,(R Z7671 u85 85),Z470⟩,⟨(R u32 Z1578 32),(R Z6363 u98 98),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2406 48),Z6894,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3501,Z7303,Z3501,Z3501⟩⟩,⟨⟨Z747,Z5584,(R (R Z7762 u98 98) u118 118),Z747⟩,⟨Z1873,(R Z6522 u89 89),Z1873,Z1873⟩,⟨(R u50 Z2751 50),(R Z6988 u89 89),(R u50 Z2751 50),(R u50 Z2751 50)⟩,⟨Z3756,(R Z7400 u89 89),Z3756,Z3756⟩⟩,⟨⟨Z1133,Z5837,Z1133,Z1133⟩,⟨(R u112 Z2073 112),Z6692,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7104 u83 83),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z4784,(R Z7500 u83 83),Z4784,Z4784⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z5145,(R (R Z7607 u83 83) u118 118),(R u69 (R u65 Z233 65) 69)⟩,⟨(R u32 Z1432 32),(R (R Z6194 u74 74) u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2303,(R (R Z6818 u85 85) u89 89),Z2303,Z2303⟩,⟨Z3319,(R (R (R Z7228 u74 74) u85 85) u98 98),Z3319,Z3319⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5423,(R (R Z7693 u89 89) u98 98),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1643 96),(R Z6414 u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2458 48),(R (R Z6912 u74 74) u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3555,(R Z7324 u83 83),Z3555,Z3555⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5678,Z7793,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1934,(R Z6557 u98 98),Z1934,Z1934⟩,⟨Z2822,Z7012,Z2822,Z2822⟩,⟨Z3825,(R (R Z7423 u85 85) u89 89),Z3825,Z3825⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5966,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2143,Z6723,Z2143,Z2143⟩,⟨(R Z3078 u52 52),(R Z7125 u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩,⟨Z4875,(R Z7518 u89 89),Z4875,Z4875⟩⟩⟩,⟨⟨⟨Z287,Z5197,(R Z7632 u83 83),Z287⟩,⟨Z1480,(R Z6252 u89 89),Z1480,Z1480⟩,⟨Z2329,(R Z6841 u98 98),Z2329,Z2329⟩,⟨Z3352,(R (R Z7246 u74 74) u89 89),Z3352,Z3352⟩⟩,⟨⟨Z621,Z5499,(R Z7716 u89 89),Z621⟩,⟨(R u50 Z1724 50),(R Z6458 u85 85),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u112 Z2482 112),(R Z6935 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3637,(R Z7345 u89 89),Z3637,Z3637⟩⟩,⟨⟨Z941,Z5721,(R Z7826 u118 118),Z941⟩,⟨Z1990,Z6596,Z1990,Z1990⟩,⟨(R u113 Z2921 113),(R (R Z7041 u74 74) u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3862,(R Z7444 u98 98),Z3862,Z3862⟩⟩,⟨⟨(R u96 Z1236 96),(R Z6056 u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2203,Z6744,Z2203,Z2203⟩,⟨Z3145,(R Z7147 u118 118),Z3145,Z3145⟩,⟨Z5003,Z7536,Z5003,Z5003⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5069,(R (R Z7569 u83 83) u85 85),(R u1 Z41 1)⟩,⟨Z1351,(R Z6104 u74 74),Z1351,Z1351⟩,⟨Z2236,Z6775,Z2236,Z2236⟩,⟨(R Z3210 u118 118),(R (R Z7189 u74 74) u83 83),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z359,Z5261,(R Z7657 u85 85),Z359⟩,⟨(R u32 Z1532 32),(R Z6332 u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2362 48),Z6879,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3437,(R (R Z7285 u74 74) u118 118),Z3437,Z3437⟩⟩,⟨⟨Z697,Z5555,(R Z7744 u98 98),Z697⟩,⟨Z1818,(R Z6500 u89 89),Z1818,Z1818⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z6967 u83 83),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3704,Z7376,Z3704,Z3704⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5809,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u48 Z2032 48),(R Z6673 u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2991,Z7087,Z2991,Z2991⟩,⟨Z3885,Z7487,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z185,Z5116,(R (R Z7590 u83 83) u98 98),Z185⟩,⟨(R Z1409 u89 89),(R Z6152 u118 118),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2273 112),Z6803,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3261,(R (R (R Z7215 u74 74) u83 83) u85 85),Z3261,Z3261⟩⟩,⟨⟨Z478,Z5298,(R (R Z7680 u85 85) u118 118),Z478⟩,⟨(R u32 Z1582 32),Z6371,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2410 48),Z6899,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3510,(R Z7308 u85 85),Z3510,Z3510⟩⟩,⟨⟨Z771,Z5603,(R Z7766 u98 98),Z771⟩,⟨Z1899,(R Z6530 u89 89),Z1899,Z1899⟩,⟨(R Z2758 u53 53),(R Z6992 u98 98),(R Z2758 u53 53),(R Z2758 u53 53)⟩,⟨Z3761,(R Z7406 u118 118),Z3761,Z3761⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5862,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6701,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3035,(R (R Z7108 u85 85) u98 98),Z3035,Z3035⟩,⟨Z4805,(R Z7504 u85 85),Z4805,Z4805⟩⟩⟩,⟨⟨⟨Z262,Z5161,(R Z7611 u83 83),Z262⟩,⟨(R u96 Z1450 96),(R (R Z6214 u74 74) u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2308,(R (R Z6824 u85 85) u118 118),Z2308,Z2308⟩,⟨Z3324,(R (R (R Z7233 u74 74) u85 85) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5445,(R Z7697 u89 89),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1647 96),(R (R Z6432 u83 83) u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2466 48),(R Z6916 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3561,(R Z7330 u83 83),Z3561,Z3561⟩⟩,⟨⟨(R u50 Z896 50),Z5686,(R Z7808 u118 118),(R u50 Z896 50)⟩,⟨Z1950,(R Z6563 u98 98),Z1950,Z1950⟩,⟨Z2833,Z7020,Z2833,Z2833⟩,⟨Z3829,(R (R Z7429 u85 85) u118 118),Z3829,Z3829⟩⟩,⟨⟨(R Z1199 u83 83),Z6026,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2156,Z6729,Z2156,Z2156⟩,⟨Z3101,(R Z7129 u98 98),Z3101,Z3101⟩,⟨Z4903,(R Z7522 u98 98),Z4903,Z4903⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5217,(R (R Z7636 u85 85) u89 89),(R Z299 u66 66)⟩,⟨Z1484,(R Z6274 u118 118),Z1484,Z1484⟩,⟨Z2338,(R Z6847 u98 98),Z2338,Z2338⟩,⟨Z3384,(R (R Z7250 u74 74) u98 98),Z3384,Z3384⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5505,(R (R Z7725 u89 89) u118 118),(R (R Z639 u5 5) u9 9)⟩,⟨(R u50 Z1728 50),(R Z6468 u85 85),(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R u112 Z2487 112),Z6942,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3647,(R Z7353 u98 98),Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5728,Z7830,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2002,(R Z6611 u118 118),Z2002,Z2002⟩,⟨(R u113 Z2933 113),(R (R Z7048 u74 74) u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3868,(R Z7449 u98 98),Z3868,Z3868⟩⟩,⟨⟨(R u96 Z1247 96),(R Z6064 u98 98),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2212,(R Z6749 u74 74),Z2212,Z2212⟩,⟨Z3154,Z7155,Z3154,Z3154⟩,⟨Z5028,(R Z7541 u118 118),Z5028,Z5028⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5077,(R (R Z7575 u83 83) u85 85),(R u1 Z45 1)⟩,⟨(R Z1359 u74 74),Z6111,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2240,(R Z6783 u98 98),Z2240,Z2240⟩,⟨Z3228,(R (R Z7197 u74 74) u118 118),Z3228,Z3228⟩⟩,⟨⟨Z377,Z5265,(R (R Z7662 u85 85) u118 118),Z377⟩,⟨(R u96 Z1547 96),Z6344,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2385 112),(R Z6884 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3447,(R Z7290 u74 74),Z3447,Z3447⟩⟩,⟨⟨Z724,Z5564,(R (R Z7749 u98 98) u118 118),Z724⟩,⟨(R Z1844 u52 52),(R Z6507 u89 89),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2724 113),(R (R Z6977 u85 85) u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3710,(R Z7389 u118 118),Z3710,Z3710⟩⟩,⟨⟨Z1095,Z5814,Z1095,Z1095⟩,⟨(R u48 Z2041 48),(R Z6678 u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2998 u114 114),Z7093,(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z4757,(R (R Z7491 u83 83) u98 98),Z4757,Z4757⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5137,(R (R Z7595 u83 83) u98 98),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1414 32),Z6162,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2280 112),(R (R Z6807 u83 83) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7219 u74 74) u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z484 u9 9),Z5306,(R Z7684 u85 85),(R Z484 u9 9)⟩,⟨(R u96 Z1604 96),(R (R Z6402 u83 83) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2430 112),(R Z6903 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3519,(R Z7315 u118 118),Z3519,Z3519⟩⟩,⟨⟨Z775,Z5655,(R Z7771 u118 118),Z775⟩,⟨(R u69 Z1907 69),(R Z6540 u98 98),(R u69 Z1907 69),(R u69 Z1907 69)⟩,⟨Z2797,(R Z6997 u98 98),Z2797,Z2797⟩,⟨Z3778,(R (R Z7411 u83 83) u85 85),Z3778,Z3778⟩⟩,⟨⟨Z1149,Z5871,Z1149,Z1149⟩,⟨Z2110,Z6713,Z2110,Z2110⟩,⟨(R Z3047 u115 115),(R (R Z7113 u85 85) u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z4822,(R Z7509 u85 85),Z4822,Z4822⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5173,(R (R Z7624 u83 83) u118 118),(R Z268 u5 5)⟩,⟨(R u96 Z1457 96),(R Z6229 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2313,(R (R Z6829 u89 89) u98 98),Z2313,Z2313⟩,⟨Z3328,(R (R Z7237 u74 74) u85 85),Z3328,Z3328⟩⟩,⟨⟨Z588,Z5473,(R (R Z7707 u89 89) u118 118),Z588⟩,⟨(R u96 Z1651 96),(R Z6444 u83 83),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2473 112),Z6925,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3613,(R Z7334 u85 85),Z3613,Z3613⟩⟩,⟨⟨(R u50 Z902 50),Z5700,Z7812,(R u50 Z902 50)⟩,⟨(R Z1972 u98 98),Z6570,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2838 u115 115),(R Z7029 u118 118),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3852,(R Z7433 u85 85),Z3852,Z3852⟩⟩,⟨⟨(R u32 Z1210 32),(R Z6036 u74 74),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2168,Z6734,Z2168,Z2168⟩,⟨Z3115,(R Z7134 u98 98),Z3115,Z3115⟩,⟨Z4926,(R Z7527 u98 98),Z4926,Z4926⟩⟩⟩,⟨⟨⟨Z310,Z5227,(R (R Z7642 u85 85) u89 89),Z310⟩,⟨Z1508,Z6282,Z1508,Z1508⟩,⟨Z2342,(R Z6858 u118 118),Z2342,Z2342⟩,⟨Z3394,(R (R Z7255 u74 74) u98 98),Z3394,Z3394⟩⟩,⟨⟨Z647,Z5524,(R Z7729 u89 89),Z647⟩,⟨(R u50 Z1732 50),(R Z6478 u85 85),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z6948 u89 89),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3663,(R Z7358 u98 98),Z3663,Z3663⟩⟩,⟨⟨Z995,Z5738,(R Z7845 u118 118),Z995⟩,⟨Z2015,Z6618,Z2015,Z2015⟩,⟨Z2958,(R Z7058 u98 98),Z2958,Z2958⟩,⟨Z3872,Z7457,Z3872,Z3872⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6075,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2219,(R Z6756 u74 74),Z2219,Z2219⟩,⟨Z3158,(R Z7165 u118 118),Z3158,Z3158⟩,⟨Z5057,(R Z7547 u118 118),Z5057,Z5057⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z5097,(R (R Z7580 u83 83) u89 89),Z154⟩,⟨Z1374,(R Z6124 u85 85),Z1374,Z1374⟩,⟨(R u48 Z2249 48),Z6792,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3236,(R (R Z7204 u74 74) u89 89),Z3236,Z3236⟩⟩,⟨⟨Z385,Z5277,(R Z7666 u85 85),Z385⟩,⟨(R u32 Z1573 32),(R Z6356 u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2402 48),(R Z6890 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3465,(R Z7295 u85 85),Z3465,Z3465⟩⟩,⟨⟨Z738,Z5579,(R Z7753 u98 98),Z738⟩,⟨(R u116 Z1854 116),(R (R Z6516 u89 89) u118 118),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u50 Z2747 50),(R (R Z6982 u89 89) u98 98),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3724,Z7394,Z3724,Z3724⟩⟩,⟨⟨Z1103,Z5827,Z1103,Z1103⟩,⟨(R u112 Z2061 112),(R Z6684 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3009,(R Z7098 u83 83),Z3009,Z3009⟩,⟨Z4769,(R (R Z7496 u83 83) u118 118),Z4769,Z4769⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z5141,(R Z7601 u83 83),(R u69 (R u65 Z221 65) 69)⟩,⟨(R u32 Z1425 32),(R (R Z6182 u74 74) u83 83),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2287 112),(R Z6814 u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7224 u74 74) u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z522,Z5362,(R (R Z7688 u89 89) u98 98),Z522⟩,⟨(R u32 Z1628 32),(R (R Z6409 u83 83) u98 98),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2434 112),(R (R Z6907 u74 74) u98 98),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3525,Z7319,Z3525,Z3525⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5662,Z7779,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1928,(R (R Z6550 u98 98) u118 118),Z1928,Z1928⟩,⟨(R (R Z2813 u51 51) u53 53),Z7002,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3820,(R Z7419 u83 83),Z3820,Z3820⟩⟩,⟨⟨Z1163,Z5951,Z1163,Z1163⟩,⟨(R (R Z2134 u73 73) u97 97),Z6717,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3055,(R (R Z7118 u89 89) u98 98),Z3055,Z3055⟩,⟨Z4850,(R Z7513 u89 89),Z4850,Z4850⟩⟩⟩,⟨⟨⟨(R u69 Z277 69),Z5185,(R Z7628 u83 83),(R u69 Z277 69)⟩,⟨Z1474,(R Z6244 u83 83),Z1474,Z1474⟩,⟨Z2319,(R Z6835 u89 89),Z2319,Z2319⟩,⟨Z3337,(R (R Z7241 u74 74) u89 89),Z3337,Z3337⟩⟩,⟨⟨(R Z614 u74 74),Z5479,(R Z7711 u89 89),(R Z614 u74 74)⟩,⟨(R u96 Z1655 96),(R (R Z6453 u85 85) u98 98),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2477 112),Z6931,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3617,(R Z7339 u85 85),Z3617,Z3617⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5707,Z7817,(R (R Z931 u81 81) u114 114)⟩,⟨Z1978,(R Z6584 u118 118),Z1978,Z1978⟩,⟨(R Z2865 u52 52),Z7034,(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3858,(R (R Z7439 u89 89) u118 118),Z3858,Z3858⟩⟩,⟨⟨(R u32 Z1218 32),Z6044,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2189,(R Z6738 u98 98),Z2189,Z2189⟩,⟨(R Z3128 u57 57),(R Z7140 u118 118),(R Z3128 u57 57),(R Z3128 u57 57)⟩,⟨Z4968,Z7531,Z4968,Z4968⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5236,(R (R (R Z7647 u85 85) u98 98) u118 118),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1516 u85 85),(R Z6302 u85 85),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2346,(R Z6864 u118 118),Z2346,Z2346⟩,⟨Z3412,(R Z7264 u74 74),Z3412,Z3412⟩⟩,⟨⟨(R Z667 u73 73),Z5531,(R Z7734 u98 98),(R Z667 u73 73)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6488 u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z6952,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3670,Z7362,Z3670,Z3670⟩⟩,⟨⟨Z1027,Z5746,Z7850,Z1027⟩,⟨Z2021,Z6627,Z2021,Z2021⟩,⟨(R u50 Z2964 50),(R Z7072 u98 98),(R u50 Z2964 50),(R u50 Z2964 50)⟩,⟨Z3876,(R Z7479 u118 118),Z3876,Z3876⟩⟩,⟨⟨Z1313,Z6088,Z1313,Z1313⟩,⟨Z2226,(R Z6761 u74 74),Z2226,Z2226⟩,⟨Z3175,Z7169,Z3175,Z3175⟩,⟨Z5061,(R Z7559 u118 118),Z5061,Z5061⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z5066,Z7566,(R u1 Z38 1)⟩,⟨Z1329,Z6099,Z1329,Z1329⟩,⟨Z2231,(R Z6769 u98 98),Z2231,Z2231⟩,⟨Z3190,(R Z7184 u74 74),Z3190,Z3190⟩⟩,⟨⟨(R Z351 u67 67),Z5258,(R Z7652 u85 85),(R Z351 u67 67)⟩,⟨(R u32 Z1522 32),Z6318,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2352 48),(R Z6876 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3433,(R Z7277 u74 74),Z3433,Z3433⟩⟩,⟨⟨Z679,Z5540,(R Z7740 u98 98),Z679⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6495 u89 89) u98 98),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u116 Z2674 116),(R (R Z6960 u83 83) u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3699,Z7373,Z3699,Z3699⟩⟩,⟨⟨(R u116 Z1034 116),Z5792,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z2027,Z6644,Z2027,Z2027⟩,⟨Z2984,(R Z7084 u89 89),Z2984,Z2984⟩,⟨Z3881,Z7484,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5107,(R (R Z7587 u83 83) u89 89),(R Z163 u3 3)⟩,⟨Z1405,Z6138,Z1405,Z1405⟩,⟨(R u48 Z2260 48),Z6798,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3255,(R (R Z7210 u74 74) u118 118),Z3255,Z3255⟩⟩,⟨⟨Z471,Z5288,(R Z7672 u85 85),Z471⟩,⟨(R u32 Z1579 32),(R Z6364 u98 98),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2407 48),(R Z6896 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3503,Z7305,Z3503,Z3503⟩⟩,⟨⟨Z749,Z5585,(R Z7763 u98 98),Z749⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6523 u89 89),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u50 Z2752 50),(R Z6989 u89 89),(R u50 Z2752 50),(R u50 Z2752 50)⟩,⟨Z3758,(R Z7401 u98 98),Z3758,Z3758⟩⟩,⟨⟨Z1138,Z5845,Z1138,Z1138⟩,⟨(R u112 Z2076 112),Z6696,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3028,(R Z7105 u83 83),Z3028,Z3028⟩,⟨Z4799,(R (R Z7501 u85 85) u89 89),Z4799,Z4799⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z5146,(R Z7608 u83 83),(R u69 (R u65 Z238 65) 69)⟩,⟨(R u96 Z1440 96),(R (R Z6196 u74 74) u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2305,(R (R Z6819 u85 85) u98 98),Z2305,Z2305⟩,⟨Z3320,(R (R Z7229 u74 74) u85 85),Z3320,Z3320⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5427,(R (R Z7694 u89 89) u98 98),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1644 96),(R Z6416 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2461 48),(R Z6913 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3557,(R (R Z7327 u83 83) u118 118),Z3557,Z3557⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5679,Z7794,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1937,(R Z6558 u98 98),Z1937,Z1937⟩,⟨Z2823,Z7013,Z2823,Z2823⟩,⟨Z3826,(R (R Z7424 u85 85) u98 98),Z3826,Z3826⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z5986 u89 89),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2144,Z6724,Z2144,Z2144⟩,⟨(R u116 Z3080 116),(R Z7126 u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩,⟨Z4879,(R Z7519 u89 89),Z4879,Z4879⟩⟩⟩,⟨⟨⟨Z288,Z5203,(R (R (R Z7633 u85 85) u89 89) u98 98),Z288⟩,⟨Z1481,(R Z6254 u98 98),Z1481,Z1481⟩,⟨Z2332,(R (R Z6843 u98 98) u118 118),Z2332,Z2332⟩,⟨Z3372,(R (R Z7247 u74 74) u89 89),Z3372,Z3372⟩⟩,⟨⟨Z622,Z5501,(R Z7717 u89 89),Z622⟩,⟨Z1725,(R Z6460 u85 85),Z1725,Z1725⟩,⟨(R u112 Z2483 112),(R Z6936 u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3641,(R (R Z7348 u89 89) u118 118),Z3641,Z3641⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5723,Z7827,(R (R Z957 u3 3) u17 17)⟩,⟨Z1993,Z6600,Z1993,Z1993⟩,⟨(R u113 Z2924 113),(R (R Z7042 u74 74) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3863,(R Z7445 u98 98),Z3863,Z3863⟩⟩,⟨⟨(R u96 Z1241 96),(R Z6058 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2204,Z6745,Z2204,Z2204⟩,⟨Z3151,Z7149,Z3151,Z3151⟩,⟨Z5005,Z7537,Z5005,Z5005⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5070,(R (R Z7570 u83 83) u85 85),(R u1 Z42 1)⟩,⟨(R (R Z1354 u74 74) u89 89),Z6108,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2237,Z6777,Z2237,Z2237⟩,⟨Z3211,(R (R Z7190 u74 74) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z360,Z5262,(R Z7658 u85 85),Z360⟩,⟨(R u32 Z1533 32),Z6334,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2364 48),Z6881,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3439,(R (R Z7286 u74 74) u118 118),Z3439,Z3439⟩⟩,⟨⟨(R Z720 u74 74),Z5561,(R Z7745 u98 98),(R Z720 u74 74)⟩,⟨Z1822,(R Z6502 u89 89),Z1822,Z1822⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z6969 u83 83),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3706,(R Z7378 u118 118),Z3706,Z3706⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5810,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2035 48),(R Z6674 u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2993 u114 114),Z7088,(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z3886,Z7488,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z186,Z5122,(R (R (R Z7592 u83 83) u98 98) u118 118),Z186⟩,⟨(R (R Z1410 u83 83) u89 89),Z6154,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u112 Z2274 112),Z6804,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3262,(R (R (R Z7216 u74 74) u83 83) u89 89),Z3262,Z3262⟩⟩,⟨⟨Z479,Z5303,(R (R Z7681 u85 85) u118 118),Z479⟩,⟨(R u96 Z1599 96),(R Z6382 u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2411 48),Z6900,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3512,(R Z7309 u89 89),Z3512,Z3512⟩⟩,⟨⟨Z772,Z5605,(R Z7767 u98 98),Z772⟩,⟨Z1900,(R Z6534 u98 98),Z1900,Z1900⟩,⟨Z2787,(R Z6993 u98 98),Z2787,Z2787⟩,⟨Z3762,Z7408,Z3762,Z3762⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5864,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6703,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3037,(R Z7109 u85 85),Z3037,Z3037⟩,⟨Z4812,(R Z7505 u85 85),Z4812,Z4812⟩⟩⟩,⟨⟨⟨Z263,Z5163,(R (R Z7613 u83 83) u118 118),Z263⟩,⟨(R u96 Z1451 96),(R (R Z6216 u74 74) u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2310,(R Z6825 u85 85),Z2310,Z2310⟩,⟨Z3325,(R (R Z7234 u74 74) u85 85),Z3325,Z3325⟩⟩,⟨⟨Z565,Z5453,(R Z7698 u89 89),Z565⟩,⟨(R u96 Z1648 96),(R Z6434 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2467 48),(R Z6920 u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3564,(R Z7331 u83 83),Z3564,Z3564⟩⟩,⟨⟨(R u50 Z898 50),Z5690,(R Z7809 u118 118),(R u50 Z898 50)⟩,⟨Z1954,(R Z6564 u98 98),Z1954,Z1954⟩,⟨(R Z2834 u115 115),Z7021,(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3830,(R Z7430 u85 85),Z3830,Z3830⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z6030,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2159,Z6730,Z2159,Z2159⟩,⟨Z3105,(R Z7130 u98 98),Z3105,Z3105⟩,⟨Z4904,(R Z7523 u98 98),Z4904,Z4904⟩⟩⟩,⟨⟨⟨Z300,Z5221,(R (R (R Z7638 u85 85) u89 89) u118 118),Z300⟩,⟨Z1485,(R Z6276 u118 118),Z1485,Z1485⟩,⟨Z2339,Z6848,Z2339,Z2339⟩,⟨Z3385,(R (R (R Z7252 u74 74) u98 98) u118 118),Z3385,Z3385⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5506,(R (R Z7726 u89 89) u118 118),(R (R Z640 u5 5) u9 9)⟩,⟨(R u50 Z1729 50),(R (R Z6473 u85 85) u118 118),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u113 Z2515 113),Z6945,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3649,(R Z7354 u98 98),Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5730,Z7832,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2009,(R Z6612 u118 118),Z2009,Z2009⟩,⟨(R u113 Z2936 113),(R Z7052 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3869,(R Z7450 u98 98),Z3869,Z3869⟩⟩,⟨⟨Z1255,Z6070,Z1255,Z1255⟩,⟨Z2214,(R Z6750 u74 74),Z2214,Z2214⟩,⟨Z3155,Z7157,Z3155,Z3155⟩,⟨Z5051,Z7542,Z5051,Z5051⟩⟩⟩⟩,⟨⟨⟨⟨Z61,Z5083,(R (R Z7576 u83 83) u85 85),Z61⟩,⟨Z1360,(R Z6118 u83 83),Z1360,Z1360⟩,⟨Z2241,(R Z6788 u118 118),Z2241,Z2241⟩,⟨Z3233,(R Z7201 u74 74),Z3233,Z3233⟩⟩,⟨⟨Z378,Z5266,(R Z7663 u85 85),Z378⟩,⟨(R u96 Z1556 96),Z6346,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2386 112),Z6886,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3449,(R Z7291 u74 74),Z3449,Z3449⟩⟩,⟨⟨Z735,Z5565,(R Z7750 u98 98),Z735⟩,⟨(R u116 Z1850 116),(R Z6508 u89 89),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z6979 u85 85),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3716,(R Z7390 u118 118),Z3716,Z3716⟩⟩,⟨⟨Z1098,Z5815,Z1098,Z1098⟩,⟨(R u48 Z2044 48),(R Z6680 u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2999,Z7094,Z2999,Z2999⟩,⟨Z4760,(R Z7492 u83 83),Z4760,Z4760⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5138,(R (R Z7596 u83 83) u98 98),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1418 32),Z6166,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2281 112),(R (R Z6808 u83 83) u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7220 u74 74) u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z512,Z5309,(R Z7685 u85 85),Z512⟩,⟨(R u96 Z1605 96),(R (R Z6404 u83 83) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2431 112),(R (R Z6904 u74 74) u83 83),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3521,Z7316,Z3521,Z3521⟩⟩,⟨⟨Z777,Z5658,Z7772,Z777⟩,⟨Z1911,(R Z6542 u98 98),Z1911,Z1911⟩,⟨Z2807,(R Z6998 u98 98),Z2807,Z2807⟩,⟨Z3782,(R (R Z7412 u83 83) u89 89),Z3782,Z3782⟩⟩,⟨⟨Z1159,Z5872,Z1159,Z1159⟩,⟨(R Z2130 u97 97),(R Z6714 u74 74),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3049 u115 115),(R Z7115 u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z4825,(R Z7510 u85 85),Z4825,Z4825⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5178,(R (R Z7625 u83 83) u118 118),(R Z270 u5 5)⟩,⟨(R u96 Z1458 96),(R Z6230 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2314,(R Z6831 u89 89),Z2314,Z2314⟩,⟨Z3331,(R (R (R Z7238 u74 74) u89 89) u98 98),Z3331,Z3331⟩⟩,⟨⟨Z590,Z5476,(R Z7708 u89 89),Z590⟩,⟨(R u96 Z1652 96),(R Z6446 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2474 112),(R Z6927 u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3614,(R Z7335 u85 85),Z3614,Z3614⟩⟩,⟨⟨(R u50 Z903 50),Z5704,Z7814,(R u50 Z903 50)⟩,⟨(R Z1974 u118 118),Z6572,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2839 u115 115),(R Z7030 u118 118),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3854,(R (R Z7434 u89 89) u98 98),Z3854,Z3854⟩⟩,⟨⟨(R u32 Z1212 32),Z6038,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2183 u98 98),(R Z6735 u83 83),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3121,(R Z7135 u98 98),Z3121,Z3121⟩,⟨Z4932,(R Z7528 u98 98),Z4932,Z4932⟩⟩⟩,⟨⟨⟨Z320,Z5230,(R (R Z7643 u85 85) u98 98),Z320⟩,⟨(R (R Z1513 u85 85) u89 89),Z6286,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2343,Z6859,Z2343,Z2343⟩,⟨Z3395,(R (R Z7256 u74 74) u98 98),Z3395,Z3395⟩⟩,⟨⟨Z648,Z5526,(R Z7730 u89 89),Z648⟩,⟨(R Z1734 u33 33),(R Z6480 u85 85),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z6949 u98 98),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3665,(R Z7359 u98 98),Z3665,Z3665⟩⟩,⟨⟨Z997,Z5743,(R Z7846 u118 118),Z997⟩,⟨Z2016,Z6622,Z2016,Z2016⟩,⟨Z2959,(R Z7063 u118 118),Z2959,Z2959⟩,⟨Z3873,Z7460,Z3873,Z3873⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6076,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2223,(R Z6757 u74 74),Z2223,Z2223⟩,⟨Z3163,(R Z7166 u118 118),Z3163,Z3163⟩,⟨Z5058,Z7551,Z5058,Z5058⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z5101,(R (R (R Z7583 u83 83) u89 89) u118 118),Z158⟩,⟨Z1375,(R Z6126 u89 89),Z1375,Z1375⟩,⟨(R u48 Z2253 48),(R Z6793 u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3248,(R (R Z7205 u74 74) u98 98),Z3248,Z3248⟩⟩,⟨⟨Z403,Z5281,(R (R Z7668 u85 85) u118 118),Z403⟩,⟨(R u32 Z1574 32),(R Z6358 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2403 48),(R Z6891 u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3467,(R Z7296 u89 89),Z3467,Z3467⟩⟩,⟨⟨Z739,Z5581,(R (R Z7759 u98 98) u118 118),Z739⟩,⟨(R u116 Z1863 116),(R Z6518 u89 89),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2748,(R Z6984 u89 89),Z2748,Z2748⟩,⟨Z3735,Z7396,Z3735,Z3735⟩⟩,⟨⟨Z1105,Z5832,Z1105,Z1105⟩,⟨(R u112 Z2064 112),(R Z6686 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3018,(R Z7099 u83 83),Z3018,Z3018⟩,⟨Z4773,(R Z7497 u83 83),Z4773,Z4773⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z5142,(R Z7602 u83 83),(R u69 (R u65 Z225 65) 69)⟩,⟨(R u32 Z1426 32),(R (R Z6186 u74 74) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2295,(R Z6815 u83 83),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7225 u74 74) u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z531,Z5368,(R (R Z7689 u89 89) u98 98),Z531⟩,⟨(R u32 Z1629 32),(R (R Z6410 u83 83) u98 98),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2435 112),(R Z6908 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3528,(R (R Z7320 u83 83) u85 85),Z3528,Z3528⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5663,(R Z7787 u118 118),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1929,(R (R Z6551 u98 98) u118 118),Z1929,Z1929⟩,⟨Z2815,(R Z7004 u118 118),Z2815,Z2815⟩,⟨Z3821,(R Z7420 u83 83),Z3821,Z3821⟩⟩,⟨⟨Z1164,Z5958,Z1164,Z1164⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6719 u85 85),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3056,(R Z7119 u89 89),Z3056,Z3056⟩,⟨Z4853,(R Z7514 u89 89),Z4853,Z4853⟩⟩⟩,⟨⟨⟨(R u69 Z281 69),Z5186,(R Z7629 u83 83),(R u69 Z281 69)⟩,⟨Z1476,(R Z6246 u85 85),Z1476,Z1476⟩,⟨Z2326,(R Z6838 u89 89),Z2326,Z2326⟩,⟨Z3338,(R (R (R Z7243 u74 74) u89 89) u118 118),Z3338,Z3338⟩⟩,⟨⟨Z616,Z5480,(R (R Z7713 u89 89) u118 118),Z616⟩,⟨(R u96 Z1656 96),(R (R Z6454 u85 85) u98 98),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2479 112),Z6932,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3618,(R Z7341 u85 85),Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5710,(R Z7823 u118 118),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1987,Z6586,Z1987,Z1987⟩,⟨(R Z2866 u52 52),Z7035,(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3859,(R Z7440 u89 89),Z3859,Z3859⟩⟩,⟨⟨(R u32 Z1219 32),Z6048,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2191,Z6740,Z2191,Z2191⟩,⟨(R (R Z3130 u53 53) u57 57),Z7141,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,⟨Z4971,Z7532,Z4971,Z4971⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5242,(R (R Z7648 u85 85) u98 98),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6304 u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2347,Z6865,Z2347,Z2347⟩,⟨Z3417,(R (R Z7267 u74 74) u118 118),Z3417,Z3417⟩⟩,⟨⟨Z671,Z5534,(R (R Z7736 u98 98) u118 118),Z671⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6490 u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R u50 Z2548 50) u52 52),(R Z6954 u118 118),(R (R u50 Z2548 50) u52 52),(R (R u50 Z2548 50) u52 52)⟩,⟨Z3677,(R Z7365 u118 118),Z3677,Z3677⟩⟩,⟨⟨(R u116 Z1028 116),Z5748,Z7851,(R u116 Z1028 116)⟩,⟨Z2022,Z6628,Z2022,Z2022⟩,⟨Z2965,(R Z7077 u118 118),Z2965,Z2965⟩,⟨Z3877,(R Z7480 u118 118),Z3877,Z3877⟩⟩,⟨⟨Z1315,Z6090,Z1315,Z1315⟩,⟨Z2227,(R Z6762 u74 74),Z2227,Z2227⟩,⟨Z3176,Z7170,Z3176,Z3176⟩,⟨Z5062,(R Z7560 u118 118),Z5062,Z5062⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29253 ok29253)
