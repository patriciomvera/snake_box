import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s40091 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490073) (lf 9224263857341322543172) (lf 90117)) (node (lf 1044931881915957412) (lf 8043618164838932889616) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1468220762355195970) (lf 9298276025712291807322) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1056857) (lf 9224416948942327840780) (lf 1056857) (lf 1056857))) (node (node (lf 112709673787525) (lf 3342663) (lf 9076897078030818508882) (lf 112709673787525)) (node (lf 133602945179827) (lf 8043618171436002656284) (lf 133602945179827) (lf 133602945179827)) (node (lf 990906280989720716) (lf 882794047985975322) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9150634525732254580904) (lf 9076707889463073259534) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14429659271) (lf 3187075) (lf 14429659271) (lf 14429659271)) (node (lf 12416639157) (lf 9150404808059149271080) (lf 12416639157) (lf 12416639157)) (node (lf 14832804051) (lf 1157560356110778418) (lf 14832804051) (lf 14832804051)) (node (lf 69827109511255) (lf 9076843004048964386842) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 270367) (lf 900827139132686376) (lf 270367) (lf 270367)) (node (lf 12819292335) (lf 9371900852629469298742) (lf 12819292335) (lf 12819292335)) (node (lf 121510733439179) (lf 78074720927756) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084797) (lf 8560090982201348735014) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 135253084520516) (lf 4630814725)) (node (lf 12684992677) (lf 6198817661073102192664) (lf 12684992677) (lf 12684992677)) (node (lf 114912455614661) (lf 882794047046451212) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445732885817342951584) (lf 9224065669270903930894) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 25840603766799) (lf 3293523) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973740197) (lf 9371927859933582409756) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609439662223) (lf 747687700647411745) (lf 122609439662223) (lf 122609439662223)) (node (lf 139654084542638) (lf 7231862351899992031258) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 1269787) (lf 107212047671312) (lf 1269787) (lf 1269787)) (node (lf 11585104751533025091610) (lf 8855364989270316662824) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 12618104422856315822162) (lf 1157552660871446598) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9372063017957968232630) (lf 9076545771971115532324) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10773132748219717271556) (lf 1144021519950659638) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 2105535) (lf 8043735281518988918842) (lf 2105535) (lf 2105535)) (node (lf 9224371956933029675162) (lf 7305649320498383061004) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114783967) (lf 7748542329347709157414) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 2751668229) (lf 3195187) (lf 127556637229126) (lf 2751668229)) (node (lf 1433767) (lf 6198817663272125448220) (lf 1433767) (lf 1433767)) (node (lf 58829979623499) (lf 1157562552583929868) (lf 58829979623499) (lf 58829979623499)) (node (lf 15369543845) (lf 8560036925811680657422) (lf 15369543845) (lf 15369543845))) (node (node (lf 927837191354310790) (lf 3228003) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1499191) (lf 7379535385880762466334) (lf 1499191) (lf 1499191)) (node (lf 14027448465) (lf 17248321572) (lf 14027448465) (lf 14027448465)) (node (lf 16577880243) (lf 9076545766473557393434) (lf 16577880243) (lf 16577880243))) (node (node (lf 120409073901723) (lf 927820693310300176) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094124061) (lf 7527172396562072010796) (lf 4094124061) (lf 4094124061)) (node (lf 16577716439) (lf 1107996567665557578) (lf 16577716439) (lf 16577716439)) (node (lf 9445854497302812360920) (lf 9076680879959936892964) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10846928735012546469922) (lf 1135026961187029027) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 680003) (lf 8855365006862502707272) (lf 680003) (lf 680003)) (node (lf 16980353243) (lf 7305712370893166362636) (lf 16980353243) (lf 16980353243)) (node (lf 3227907) (lf 7305793456577180106802) (lf 3227907) (lf 3227907)))) (node (node (node (lf 5033385995) (lf 3440961) (lf 9003056054142271029322) (lf 5033385995)) (node (lf 11879702697) (lf 9371702679952213475356) (lf 11879702697) (lf 11879702697)) (node (lf 42336231399437) (lf 1157540562485264398) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500509225) (lf 8560172033800502018062) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12147957893) (lf 3539313) (lf 12147957893) (lf 12147957893)) (node (lf 16577388723) (lf 8043708244528061857822) (lf 16577388723) (lf 16577388723)) (node (lf 133605361361107) (lf 1157552658723962918) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028053) (lf 9224254827052323602458) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8117414157133615939724) (lf 900827138327379996) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091053) (lf 9371765743541136310324) (lf 16980091053) (lf 16980091053)) (node (lf 16711885013) (lf 17248977012) (lf 16711885013) (lf 16711885013)) (node (lf 13946306041455445884986) (lf 115459727441956) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 2751782949) (lf 8043483056850111528976) (lf 2751782949) (lf 2751782949)) (node (lf 125907840344261) (lf 9372062994310682837068) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523604047) (lf 108861046964236) (lf 8523604047) (lf 8523604047)) (node (lf 3326217) (lf 111062620389426) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548875) (lf 3326235) (lf 9002920942854914785348) (lf 548875)) (node (lf 12550791341) (lf 7896107262643771342864) (lf 12550791341) (lf 12550791341)) (node (lf 127008023109831) (lf 9372081028500401651824) (lf 127008023109831) (lf 127008023109831)) (node (lf 1827025) (lf 9076897039547911536652) (lf 1827025) (lf 1827025))) (node (node (lf 95118293049477) (lf 3260747) (lf 135255500439656) (lf 95118293049477)) (node (lf 1089973376620331187) (lf 9371783744745506291740) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 114912858300615) (lf 1157536165243994138) (lf 114912858300615) (lf 114912858300615)) (node (lf 199019792785482) (lf 9002956941965119864846) (lf 199019792785482) (lf 199019792785482))) (node (node (lf 14429905055) (lf 3342715) (lf 14429905055) (lf 14429905055)) (node (lf 12416622761) (lf 8855274917277769089064) (lf 12416622761) (lf 12416622761)) (node (lf 134704738771141) (lf 1157540566109143108) (lf 134704738771141) (lf 134704738771141)) (node (lf 1684415537923154006) (lf 137449289236506) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1319071) (lf 810742494416699427) (lf 1319071) (lf 1319071)) (node (lf 17114325167) (lf 9298140897932261146678) (lf 17114325167) (lf 17114325167)) (node (lf 121510733373595) (lf 6051225687487578062860) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245757) (lf 7453367402570055188518) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1351813) (lf 3309863) (lf 9224480030123436720196) (lf 1351813)) (node (lf 846773498580074636) (lf 7379454317788934766616) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 128107132035269) (lf 945844441829752844) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892581) (lf 7305649321597894688782) (lf 1892581) (lf 1892581))) (node (node (lf 9961448981879765196810) (lf 3424599) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12685058227) (lf 7379454321087469649950) (lf 12685058227) (lf 12685058227)) (node (lf 1712209) (lf 801730904430362660) (lf 1712209) (lf 1712209)) (node (lf 13577380161131920359472) (lf 8560027925209495666714) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 32437539397643) (lf 684626310546522128) (lf 32437539397643) (lf 32437539397643)) (node (lf 16845873339) (lf 9150548923247225389096) (lf 16845873339) (lf 16845873339)) (node (lf 14564384979) (lf 1157560357452955718) (lf 14564384979) (lf 14564384979)) (node (lf 2039929) (lf 7453286336677250744356) (lf 2039929) (lf 2039929))) (node (node (lf 125905692598437) (lf 981894683016511560) (lf 125905692598437) (lf 125905692598437)) (node (lf 2105533) (lf 8855419042361449857082) (lf 2105533) (lf 2105533)) (node (lf 1810525) (lf 90169349013516) (lf 1810525) (lf 1810525)) (node (lf 1056895) (lf 9076707902657212792870) (lf 1056895) (lf 1056895)))) (node (node (node (lf 4899151889) (lf 3326259) (lf 134153707094086) (lf 4899151889)) (node (lf 11745419407) (lf 7379409283991684235292) (lf 11745419407) (lf 11745419407)) (node (lf 58829174300683) (lf 747686058359308302) (lf 58829174300683) (lf 58829174300683)) (node (lf 15638257863) (lf 9224119712466432475150) (lf 15638257863) (lf 15638257863))) (node (node (lf 5435957263) (lf 3178857) (lf 5435957263) (lf 5435957263)) (node (lf 65424633258023) (lf 7896044219945569435678) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948553) (lf 1157562554194542628) (lf 16174948553) (lf 16174948553)) (node (lf 9224480056519836713138) (lf 7748434236359582302234) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119859250954395) (lf 1080943082922860560) (lf 119859250954395) (lf 119859250954395)) (node (lf 8389107765) (lf 7896026214343152943150) (lf 8389107765) (lf 8389107765)) (node (lf 8120901719) (lf 1157552661676752978) (lf 8120901719) (lf 8120901719)) (node (lf 9445854496202495295672) (lf 8560181053094384680996) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1324087980348203042) (lf 1144052856904466556) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1728707) (lf 9150548940839411433544) (lf 1728707) (lf 1728707)) (node (lf 14832803997) (lf 97865930522636) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 107764085456946) (lf 3293443) (lf 3293443)))) (node (node (node (lf 42334217674763) (lf 3547567) (lf 135253487173706) (lf 42334217674763)) (node (lf 11879686289) (lf 6862972507520915324956) (lf 11879686289) (lf 11879686289)) (node (lf 12249052440094493409292) (lf 17248141326) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 128108608430249) (lf 9224254820455253835790) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14295474309) (lf 3211639) (lf 14295474309) (lf 14295474309)) (node (lf 9076653869361651925158) (lf 9150566932148176764958) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1089988771796639938) (lf 1157559255793827878) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 136905641074869) (lf 108861986488346) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10551960982613844549658) (lf 1116978477548199964) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 4228341791) (lf 8855419039062914973748) (lf 4228341791) (lf 4228341791)) (node (lf 16711884953) (lf 1157560360539963508) (lf 16711884953) (lf 16711884953)) (node (lf 139105067032763) (lf 127554355527716) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 7046766629) (lf 7895918111459421437968) (lf 7046766629) (lf 7046766629)) (node (lf 117111747289221) (lf 9372081009808703979598) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967070927) (lf 7748542315054057996300) (lf 14967070927) (lf 14967070927)) (node (lf 3293453) (lf 115460666966066) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 115461874925636) (lf 1597575)) (node (lf 1523884) (lf 9372026932528314974224) (lf 1523884) (lf 1523884)) (node (lf 8486466154191170060422) (lf 725157614727577612) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1810641) (lf 6567734522651896659982) (lf 1810641) (lf 1810641))) (node (node (lf 918820095555379332) (lf 3490125) (lf 9224480049914646020200) (lf 918820095555379332)) (node (lf 1482805) (lf 9371846795140289593372) (lf 1482805) (lf 1482805)) (node (lf 114912858267791) (lf 1157552657918656538) (lf 114912858267791) (lf 114912858267791)) (node (lf 16174932143) (lf 9076842997451894620174) (lf 16174932143) (lf 16174932143))) (node (node (lf 117659959279768) (lf 3506557) (lf 117659959279768) (lf 117659959279768)) (node (lf 16711622825) (lf 7896107275837910876200) (lf 16711622825) (lf 16711622825)) (node (lf 14832804037) (lf 17248583748) (lf 14832804037) (lf 14832804037)) (node (lf 136905775538391) (lf 6567788577942053109796) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 303139) (lf 1135001672419213347) (lf 303139) (lf 303139)) (node (lf 516153) (lf 9372062982216054931510) (lf 516153) (lf 516153)) (node (lf 138003676356811) (lf 7305604284502109274124) (lf 138003676356811) (lf 138003676356811)) (node (lf 1153060609204125884) (lf 9076680881059448520742) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 11208351879) (lf 3457325) (lf 9002920943954426413126) (lf 11208351879)) (node (lf 1360113478899384334) (lf 8043618169236979400728) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 1044949476249747652) (lf 9395511308) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1892547) (lf 90169483231246) (lf 1892547) (lf 1892547))) (node (node (lf 113809185431687) (lf 3408225) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443154611) (lf 7379481342685233922078) (lf 16443154611) (lf 16443154611)) (node (lf 7583965261) (lf 891802896977936420) (lf 7583965261) (lf 7583965261)) (node (lf 16174948529) (lf 6567788572444494970906) (lf 16174948529) (lf 16174948529))) (node (node (lf 50031738740763) (lf 774698303698001936) (lf 50031738740763) (lf 50031738740763)) (node (lf 16845889723) (lf 9150666016837537234984) (lf 16845889723) (lf 16845889723)) (node (lf 122609976631495) (lf 1157540566511796298) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445145505848) (lf 9076599815166644076580) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 125906229502117) (lf 1117004865827602467) (lf 125906229502117) (lf 125906229502117)) (node (lf 1450145) (lf 9150666026733141884986) (lf 1450145) (lf 1450145)) (node (lf 6241820749) (lf 7231871351402665394188) (lf 6241820749) (lf 6241820749)) (node (lf 2105599) (lf 9002956955159259398182) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1188989885655154692) (lf 3359031) (lf 9224471024023693590598) (lf 1188989885655154692)) (node (lf 3288719377) (lf 8043492070646436053020) (lf 3288719377) (lf 3288719377)) (node (lf 99740291233316286277107722) (lf 1157522970298957838) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1892519) (lf 7748434229762512535566) (lf 1892519) (lf 1892519))) (node (node (lf 792721505079378060) (lf 3506539) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 101717107957927) (lf 9297996769550045495326) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033618231379) (lf 1157532867514368038) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305913909) (lf 9076599809669085937690) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10478164998020239958042) (lf 756688304778575896) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12685107381) (lf 8855337970971087274030) (lf 12685107381) (lf 12685107381)) (node (lf 8120901705) (lf 1157560358258262098) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979451) (lf 9224263839749136498724) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 127004935774343) (lf 6715299469142098378768) (lf 127004935774343) (lf 127004935774343)) (node (lf 46734143692805) (lf 9150566955237920948296) (lf 46734143692805) (lf 46734143692805)) (node (lf 1826911) (lf 7748515293456293724172) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 7748524321546269409330) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42334217707533) (lf 3260741) (lf 9224480033421971603530) (lf 42334217707533)) (node (lf 16174686353) (lf 6863008536317934354460) (lf 16174686353) (lf 16174686353)) (node (lf 112713566560397) (lf 1107963582316724238) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108474212521) (lf 108861181181966) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 116558702772356) (lf 3342711) (lf 116558702772356) (lf 116558702772356)) (node (lf 3825655833) (lf 9372062969021915398174) (lf 3825655833) (lf 3825655833)) (node (lf 48933972369477) (lf 1157562554328760358) (lf 48933972369477) (lf 48933972369477)) (node (lf 134705544077493) (lf 111061009776666) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12819095707) (lf 878304192522305566) (lf 12819095707) (lf 12819095707)) (node (lf 8523341879) (lf 9297996782744185028662) (lf 8523341879) (lf 8523341879)) (node (lf 51133398278171) (lf 6051171644292049518604) (lf 51133398278171) (lf 51133398278171)) (node (lf 138005018534075) (lf 134151425392676) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 97318121824421) (lf 8043537100045640073232) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412634141899923931268) (lf 9298140915524447191126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587351) (lf 9076707888363561631756) (lf 17114587351) (lf 17114587351)) (node (lf 3375377) (lf 134152364916786) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 303109) (lf 3178789) (lf 127556503011396) (lf 303109)) (node (lf 1351112876781576228) (lf 6198808653873847435288) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 4899528773) (lf 1157515273583230988) (lf 4899528773) (lf 4899528773)) (node (lf 2105561) (lf 8559982882616152113166) (lf 2105561) (lf 2105561))) (node (node (lf 1171471) (lf 3162451) (lf 9224480056511715786868) (lf 1171471)) (node (lf 64324987412517) (lf 8043744272225569259548) (lf 64324987412517) (lf 64324987412517)) (node (lf 14966972619) (lf 1107974029354909722) (lf 14966972619) (lf 14966972619)) (node (lf 17114456239) (lf 137448483930126) (lf 17114456239) (lf 17114456239))) (node (node (lf 1261056277933719577) (lf 3408255) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 34638576115739) (lf 9371846801737359360040) (lf 34638576115739) (lf 34638576115739)) (node (lf 48934106587207) (lf 1157562556342026308) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310192311) (lf 7748380198661611896868) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 29140078370853) (lf 981883680853491747) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564861) (lf 8855337977568157040698) (lf 1564861) (lf 1564861)) (node (lf 138003407855771) (lf 9002704739286475030540) (lf 138003407855771) (lf 138003407855771)) (node (lf 14093889002893308837950) (lf 8560181054193896308774) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 13356032135) (lf 3440943) (lf 115462009143366) (lf 13356032135)) (node (lf 11879702671) (lf 9371864807339775852568) (lf 11879702671) (lf 11879702671)) (node (lf 1663051) (lf 1157559254048997388) (lf 1663051) (lf 1663051)) (node (lf 15638241477) (lf 7231871352502177021966) (lf 15638241477) (lf 15638241477))) (node (node (lf 783713206245908614) (lf 3514795) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12685058213) (lf 6863008537417445982238) (lf 12685058213) (lf 12685058213)) (node (lf 7583965201) (lf 1157540563961659428) (lf 7583965201) (lf 7583965201)) (node (lf 16443662547) (lf 7748380193164053757978) (lf 16443662547) (lf 16443662547))) (node (node (lf 10404369013426501148682) (lf 837748700024881168) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16845856923) (lf 9372062974519473537064) (lf 16845856923) (lf 16845856923)) (node (lf 14430134471) (lf 13557309514) (lf 14430134471) (lf 14430134471)) (node (lf 136905775554745) (lf 7748515306650433257508) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1026919682362613892) (lf 981902372551442467) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1597507) (lf 8855355999663247949896) (lf 1597507) (lf 1597507)) (node (lf 6241755165) (lf 91268860657676) (lf 6241755165) (lf 6241755165)) (node (lf 3162371) (lf 9224416963235979001894) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1812045835) (lf 3522875) (lf 9002956974950468698186) (lf 1812045835)) (node (lf 3288670225) (lf 9371657643955939688476) (lf 3288670225) (lf 3288670225)) (node (lf 113263389532354) (lf 1157533965415399438) (lf 113263389532354) (lf 113263389532354)) (node (lf 1908841) (lf 9076599803072016171022) (lf 1908841) (lf 1908841))) (node (node (lf 936845490254913676) (lf 3441009) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16577405111) (lf 8043681222930297585694) (lf 16577405111) (lf 16577405111)) (node (lf 1522266157712302146) (lf 909818394999078950) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1675407238955171892) (lf 7748515301152875118618) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 12684861595) (lf 774704900767768604) (lf 12684861595) (lf 12684861595)) (node (lf 12685058221) (lf 9371909855430677545006) (lf 12685058221) (lf 12685058221)) (node (lf 14564384969) (lf 1157559260223012968) (lf 14564384969) (lf 14564384969)) (node (lf 69827243630683) (lf 9002920925262728740900) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1035927981128999046) (lf 5829873768000938803216) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 11953832472922519257092) (lf 9372062992111659581512) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6376087583) (lf 9076680866765797359628) (lf 6376087583) (lf 6376087583)) (node (lf 3547567) (lf 9076689894855773044786) (lf 3547567) (lf 3547567)))) (node (node (node (lf 81000834017446539126980612) (lf 3211591) (lf 9224416987425234813010) (lf 81000834017446539126980612)) (node (lf 1378131176279400482) (lf 7379535384781250838556) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 8117504253868195217548) (lf 738678859909857306) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835670185) (lf 7748542316153569624078) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10671562887) (lf 3449251) (lf 10671562887) (lf 10671562887)) (node (lf 8120639541) (lf 7379508369780556333096) (lf 8120639541) (lf 8120639541)) (node (lf 12544308438262711230532) (lf 1157540564901183538) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9150688575524852891828) (lf 9076743924857162055706) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12819095695) (lf 981871586225446942) (lf 12819095695) (lf 12819095695)) (node (lf 12819325111) (lf 9371846809433940754486) (lf 12819325111) (lf 12819325111)) (node (lf 67626072694859) (lf 7305550241306580729868) (lf 67626072694859) (lf 67626072694859)) (node (lf 1135045111048782010) (lf 9224471005331995918372) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 128104984289445) (lf 7379508356586416799760) (lf 128104984289445) (lf 128104984289445)) (node (lf 47834058006599) (lf 9298276023513268551766) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587295) (lf 9224317869750525509644) (lf 17114587295) (lf 17114587295)) (node (lf 3490065) (lf 7453376426261984362564) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 286725) (lf 3522841) (lf 7748542345840383574084) (lf 286725)) (node (lf 1044936279962468516) (lf 7527172381168909221904) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1468220762757849154) (lf 9372081016405773746266) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 106390194915959185433296928) (lf 134149814779916) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 95118293082253) (lf 3162443) (lf 9224471030620763357266) (lf 95118293082253)) (node (lf 133603213615283) (lf 8855274910680699322396) (lf 133603213615283) (lf 133603213615283)) (node (lf 1695823) (lf 891801247240732698) (lf 1695823) (lf 1695823)) (node (lf 9150666052579047833768) (lf 9224281842053018107918) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14429905049) (lf 3219847) (lf 14429905049) (lf 14429905049)) (node (lf 12416639145) (lf 9371765736944066543656) (lf 12416639145) (lf 12416639145)) (node (lf 134704470319301) (lf 1157562555134066738) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827109511223) (lf 9224416956638909235226) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 270365) (lf 981877083783626787) (lf 270365) (lf 270365)) (node (lf 12819292319) (lf 9298122883533751631926) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139091) (lf 9002650696090946486284) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658288700) (lf 97867675353126) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1155205) (lf 3162407) (lf 137452107808836) (lf 1155205)) (node (lf 11611185293) (lf 6862900447727854010392) (lf 11611185293) (lf 11611185293)) (node (lf 119310502125765) (lf 891801246301208588) (lf 119310502125765) (lf 119310502125765)) (node (lf 876611) (lf 6125057700878335901710) (lf 876611) (lf 876611))) (node (node (lf 43432789811215) (lf 3342675) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622771) (lf 9372026939125384740892) (lf 12416622771) (lf 12416622771)) (node (lf 13893165199) (lf 747687708901818404) (lf 13893165199) (lf 13893165199)) (node (lf 139653413453998) (lf 7305649328194964455450) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 17044376608779) (lf 107212852977692) (lf 17044376608779) (lf 17044376608779)) (node (lf 12685107379) (lf 9150512894450206359592) (lf 12685107379) (lf 12685107379)) (node (lf 12618104422856315822150) (lf 13288874054) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9150697582724241866934) (lf 9224119724561060380708) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10773132750418740527108) (lf 981886979388424227) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1548473) (lf 8043744288718243676218) (lf 1548473) (lf 1548473)) (node (lf 9224371956933029609626) (lf 7453223273088327909388) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17114783935) (lf 8560199068592405823526) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 4899151877) (lf 3227955) (lf 9003056051943247773766) (lf 4899151877)) (node (lf 12819226767) (lf 6420178592157042720796) (lf 12819226767) (lf 12819226767)) (node (lf 50032947060747) (lf 725164211931660302) (lf 50032947060747) (lf 50032947060747)) (node (lf 1099005867796758692) (lf 91268994875406) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1187857) (lf 3260771) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 7527109338470707314718) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027432137) (lf 1107975679092113444) (lf 14027432137) (lf 14027432137)) (node (lf 16846315731) (lf 9224119719063502241818) (lf 16846315731) (lf 16846315731))) (node (node (lf 102265185861787) (lf 963849490866135056) (lf 102265185861787) (lf 102265185861787)) (node (lf 8389107771) (lf 9371864818334892130348) (lf 8389107771) (lf 8389107771)) (node (lf 16577650887) (lf 1157560357721391178) (lf 16577650887) (lf 16577650887)) (node (lf 9445854497302812360888) (lf 9224254832549881741348) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10846928735012546469922) (lf 1144034160575987747) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1614019) (lf 9150512912042392404040) (lf 1614019) (lf 1614019)) (node (lf 14832853149) (lf 7453286323483111211020) (lf 14832853149) (lf 14832853149)) (node (lf 3252619) (lf 7453367409167124955186) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155085) (lf 3473729) (lf 9076843030437243453514) (lf 1155085)) (node (lf 11879702673) (lf 7379472334386467536924) (lf 11879702673) (lf 11879702673)) (node (lf 51132458639373) (lf 1044923633766301710) (lf 51132458639373) (lf 51132458639373)) (node (lf 1621357445551554600) (lf 107761669537806) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 14295441541) (lf 3178869) (lf 14295441541) (lf 14295441541)) (node (lf 12819292327) (lf 8043735266125826129950) (lf 12819292327) (lf 12819292327)) (node (lf 133605361377491) (lf 11141390374) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028021) (lf 7453376403172240179226) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1302559) (lf 918820090991108124) (lf 1302559) (lf 1302559)) (node (lf 16980091037) (lf 8043618184630142189620) (lf 16980091037) (lf 16980091037)) (node (lf 14564368537) (lf 17248993398) (lf 14564368537) (lf 14564368537)) (node (lf 13946297033705294348346) (lf 9002956954059747770404) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 57727112241189) (lf 6198817656675055681552) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713432342661) (lf 9372081008709192351820) (lf 112713432342661) (lf 112713432342661)) (node (lf 6375989279) (lf 9002902897670079692812) (lf 6375989279) (lf 6375989279)) (node (lf 3178765) (lf 9002920932959310135346) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1161964990027087876) (lf 3391773) (lf 9076707919149887209540) (lf 1161964990027087876)) (node (lf 12483674284) (lf 9150485859658302554128) (lf 12483674284) (lf 12483674284)) (node (lf 8486466157489772093634) (lf 9372081032898448162936) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2105567) (lf 9224479999337111142412) (lf 2105567) (lf 2105567))) (node (node (lf 112711552835717) (lf 3293515) (lf 137454523727976) (lf 112711552835717)) (node (lf 133053122248883) (lf 7527172387765978988572) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027448523) (lf 945844442769276954) (lf 14027448523) (lf 14027448523)) (node (lf 17114734823) (lf 9076743918260092289038) (lf 17114734823) (lf 17114734823))) (node (node (lf 14429905031) (lf 3391869) (lf 14429905031) (lf 14429905031)) (node (lf 12416622745) (lf 9150422822457658785832) (lf 12416622745) (lf 12416622745)) (node (lf 14564368581) (lf 1044942876494856260) (lf 14564368581) (lf 14564368581)) (node (lf 1684415537923153974) (lf 9076897047244492931098) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1319069) (lf 918828887084204067) (lf 1319069) (lf 1319069)) (node (lf 17114325151) (lf 9150666024534118629430) (lf 17114325151) (lf 17114325151)) (node (lf 122610245066955) (lf 6125012663782550487052) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153060609606975676) (lf 7748515307749944885286) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1613957) (lf 3326247) (lf 7748542346939895201862) (lf 1613957)) (node (lf 1433647) (lf 8043537104443686584344) (lf 1433647) (lf 1433647)) (node (lf 128107668906181) (lf 1157540562351046668) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990885) (lf 7453223274187839537166) (lf 1990885) (lf 1990885))) (node (node (lf 9961593097067841052682) (lf 3539287) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 134702859460787) (lf 8043537107742221467678) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436465229) (lf 1157522971775352868) (lf 5436465229) (lf 5436465229)) (node (lf 13577380161131920359472) (lf 90170288537626) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 50029725442059) (lf 702640709056036880) (lf 50029725442059) (lf 50029725442059)) (node (lf 138001394393243) (lf 8855419032465845207080) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804250415303) (lf 1157562556476244038) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393833) (lf 7748434241857140441124) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 99517145063557) (lf 1080973869248479299) (lf 99517145063557) (lf 99517145063557)) (node (lf 1515697) (lf 9150566947541339553850) (lf 1515697) (lf 1515697)) (node (lf 6241869909) (lf 9002749775282748817420) (lf 6241869909) (lf 6241869909)) (node (lf 1056893) (lf 9224281855247157641254) (lf 1056893) (lf 1056893)))) (node (node (node (lf 4899282961) (lf 3391797) (lf 135253218738246) (lf 4899282961)) (node (lf 1450033) (lf 7600770212876601507868) (lf 1450033) (lf 1450033)) (node (lf 58829979607051) (lf 747675612126429198) (lf 58829979607051) (lf 58829979607051)) (node (lf 15638257831) (lf 7231925395697705566222) (lf 15638257831) (lf 15638257831))) (node (node (lf 5436219409) (lf 3211625) (lf 5436219409) (lf 5436219409)) (node (lf 11437260579666835947558) (lf 8043618172535514284062) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14027399313) (lf 801732003941990438) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 8560090975604278968346) (lf 2007157) (lf 2007157))) (node (node (lf 119859250970779) (lf 1116971880478433296) (lf 119859250970779) (lf 119859250970779)) (node (lf 4094009373) (lf 9150404811357684154414) (lf 4094009373) (lf 4094009373)) (node (lf 5973401625) (lf 14094180434) (lf 5973401625) (lf 5973401625)) (node (lf 2056315) (lf 108862657576996) (lf 2056315) (lf 2056315))) (node (node (lf 100617059377319) (lf 5756068777307456864272) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 9298122893429356281928) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 9002812825677532119052) (lf 16980353229) (lf 16980353229)) (node (lf 3318163) (lf 9002893911361545863218) (lf 3318163) (lf 3318163)))) (node (node (node (lf 15944059559941) (lf 3178821) (lf 137452510462026) (lf 15944059559941)) (node (lf 16174686381) (lf 7379481341585722294300) (lf 16174686381) (lf 16174686381)) (node (lf 114912724082885) (lf 1098966829294845966) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803301) (lf 7453376396575170412558) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14295670941) (lf 3252619) (lf 14295670941) (lf 14295670941)) (node (lf 1515577) (lf 9298140884738121613342) (lf 1515577) (lf 1515577)) (node (lf 1089990970819895490) (lf 1107976778603741222) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 139104664461525) (lf 9002902905366661087258) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 86441664369572614550798350) (lf 1134992876326117404) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341883) (lf 9372026952319524274228) (lf 8523341883) (lf 8523341883)) (node (lf 1794139) (lf 1157562559563251828) (lf 1794139) (lf 1794139)) (node (lf 140204578857179) (lf 9003056033251550101540) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 7046832169) (lf 8043492064049366286352) (lf 7046832169) (lf 7046832169)) (node (lf 125907840311429) (lf 9372026969911710318676) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114587355) (lf 8560199054298754662412) (lf 17114587355) (lf 17114587355)) (node (lf 3326221) (lf 9224317890641246437426) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 13020217476) (lf 3359007) (lf 9002956971651933814852) (lf 13020217476)) (node (lf 1523886) (lf 9372062961325334003728) (lf 1523886) (lf 1523886)) (node (lf 8486466157489704943750) (lf 1157503178955145228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2105565) (lf 7231817309306648477710) (lf 2105565) (lf 2105565))) (node (node (lf 918828891648401540) (lf 3539277) (lf 135256305746036) (lf 918828891648401540)) (node (lf 31339638579237) (lf 8043699236229295472668) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609439695047) (lf 10805788698) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114652879) (lf 9224416950041839468558) (lf 17114652879) (lf 17114652879))) (node (node (lf 117659959230598) (lf 3539325) (lf 117659959230598) (lf 117659959230598)) (node (lf 16711622809) (lf 8043681228427855724584) (lf 16711622809) (lf 16711622809)) (node (lf 16443416773) (lf 1107993271278157892) (lf 16443416773) (lf 16443416773)) (node (lf 140204444672215) (lf 7231871364596804927524) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 319523) (lf 927837185984806947) (lf 319523) (lf 319523)) (node (lf 516145) (lf 9372080996614564446262) (lf 516145) (lf 516145)) (node (lf 122610245001371) (lf 7748326142271943819276) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089087) (lf 9224254833649393369126) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355835527) (lf 3522861) (lf 9076707920249398837318) (lf 13355835527)) (node (lf 1360121175547961358) (lf 7527172385566955733016) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 1044953874296258756) (lf 10805673996) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1990851) (lf 9076536752677232869390) (lf 1990851) (lf 1990851))) (node (node (lf 113811198713999) (lf 3440993) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622757) (lf 8043564129339985739806) (lf 12416622757) (lf 12416622757)) (node (lf 5436448785) (lf 1157533966891794468) (lf 5436448785) (lf 5436448785)) (node (lf 1153054011328954544) (lf 7231871359099246788634) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 50031738707979) (lf 783705503086960656) (lf 50031738707979) (lf 50031738707979)) (node (lf 12550824091) (lf 9298239969427482083368) (lf 12550824091) (lf 12550824091)) (node (lf 135804653068499) (lf 1044946171204288545) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955257345633878072) (lf 9224173767756588924964) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 810742502202318980) (lf 1135019264605519907) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 2105521) (lf 9298276008120105762874) (lf 2105521) (lf 2105521)) (node (lf 8389369941) (lf 7305658327697637818380) (lf 8389369941) (lf 8389369941)) (node (lf 2105597) (lf 9224317884044176670758) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1188989886728896516) (lf 3424567) (lf 9224480031222948347974) (lf 1188989886728896516)) (node (lf 7583703087) (lf 8855148809891132719132) (lf 7583703087) (lf 7583703087)) (node (lf 99740291233317385788735498) (lf 882794047180668942) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781959) (lf 8560090969007209201678) (lf 16577781959) (lf 16577781959))) (node (node (lf 936836693155233932) (lf 3285391) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12416639155) (lf 9371783745845017919518) (lf 12416639155) (lf 12416639155)) (node (lf 12470404365078758056002) (lf 891803996489564198) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 68727329169461) (lf 9224173762259030786074) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85837127663781805736280076) (lf 981868287690563608) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107373) (lf 9150485876150976970798) (lf 12685107373) (lf 12685107373)) (node (lf 5973286937) (lf 1157562557281550418) (lf 5973286937) (lf 5973286937)) (node (lf 68727732002907) (lf 7748542328248197529636) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 819750800968704134) (lf 6862873421732043227152) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 46734412128261) (lf 9298239987019668127816) (lf 46734412128261) (lf 46734412128261)) (node (lf 6376087639) (lf 8560172032700990390284) (lf 6376087639) (lf 6376087639)) (node (lf 3449251) (lf 8560181060790966075442) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42334217805837) (lf 3293509) (lf 127557442535506) (lf 42334217805837)) (node (lf 1466419) (lf 8043600157037493141532) (lf 1466419) (lf 1466419)) (node (lf 121509793849485) (lf 1157560353694859278) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905372803273) (lf 9002902898769591320590) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 116560313417880) (lf 3375481) (lf 116560313417880) (lf 116560313417880)) (node (lf 8120639543) (lf 7379481348182792060968) (lf 8120639543) (lf 8120639543)) (node (lf 51132995625029) (lf 891810593559330866) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298276040563618513108) (lf 8560235090792355086362) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14966579355) (lf 900827138461597726) (lf 14966579355) (lf 14966579355)) (node (lf 4228243487) (lf 7896107283534492270646) (lf 4228243487) (lf 4228243487)) (node (lf 67626206978075) (lf 6124958620587021942796) (lf 67626206978075) (lf 67626206978075)) (node (lf 1144052860663513306) (lf 135250937036836) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 101716168335525) (lf 9150341744470226436112) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670170696942895236) (lf 9371927891819419615318) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967038111) (lf 8560235083095773691916) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 135251876560946) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 565253) (lf 3195173) (lf 9003056050843736145988) (lf 565253)) (node (lf 1351112876781576204) (lf 6862891440528599253016) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 57729796874311) (lf 747686058225090572) (lf 57729796874311) (lf 57729796874311)) (node (lf 1777825) (lf 84671925010446) (lf 1777825) (lf 1777825))) (node (node (lf 17043571204107) (lf 3195219) (lf 17043571204107) (lf 17043571204107)) (node (lf 11363464596172608782372) (lf 8855419025868775440412) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 122609439694991) (lf 1157560354500165658) (lf 122609439694991) (lf 122609439694991)) (node (lf 139654084739278) (lf 9076897040647423164430) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 1515673) (lf 3473791) (lf 1515673) (lf 1515673)) (node (lf 67624193450011) (lf 7600977385056530694184) (lf 67624193450011) (lf 67624193450011)) (node (lf 52232641470535) (lf 1157536168196784198) (lf 52232641470535) (lf 52232641470535)) (node (lf 135805189939383) (lf 8560036937906308562980) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88253503491431971867082756) (lf 981884780365135907) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564857) (lf 9150485882748046737466) (lf 1564857) (lf 1564857)) (node (lf 138003407790235) (lf 6125057699778824273932) (lf 138003407790235) (lf 138003407790235)) (node (lf 17114816759) (lf 108862791794726) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 1677860869) (lf 3457327) (lf 9002956972751445442630) (lf 1677860869)) (node (lf 1450159) (lf 9150548914451132366872) (lf 1450159) (lf 1450159)) (node (lf 50033081294923) (lf 1107974028415385612) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638241445) (lf 7305658328797149446158) (lf 15638241445) (lf 15638241445))) (node (node (lf 927828394321764486) (lf 3539297) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16443220149) (lf 7379517371482252951582) (lf 16443220149) (lf 16443220149)) (node (lf 14027448525) (lf 1044925284308811812) (lf 14027448525) (lf 14027448525)) (node (lf 16443662515) (lf 8560036932408750424090) (lf 16443662515) (lf 16443662515))) (node (node (lf 102815008792731) (lf 900799095143424016) (lf 102815008792731) (lf 102815008792731)) (node (lf 9224227824150620029082) (lf 9372080988917983051816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577650899) (lf 17248632906) (lf 16577650899) (lf 16577650899)) (node (lf 136905775456473) (lf 8560172045895129923620) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1026919682631049348) (lf 1144031961552699427) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 565315) (lf 9150503904843137646664) (lf 565315) (lf 565315)) (node (lf 8389369885) (lf 9076545758776975998988) (lf 8389369885) (lf 8389369885)) (node (lf 3187075) (lf 134151559610406) (lf 3187075) (lf 3187075)))) (node (node (node (lf 5033271307) (lf 3350935) (lf 9076743951245441122378) (lf 5033271307)) (node (lf 7583703081) (lf 6862945485923151052828) (lf 7583703081) (lf 7583703081)) (node (lf 119860459299010) (lf 1157536164438687758) (lf 119860459299010) (lf 119860459299010)) (node (lf 66528037642313) (lf 7305793436785970806798) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10537345157) (lf 3457393) (lf 10537345157) (lf 10537345157)) (node (lf 105015642841255) (lf 9150485867354883948574) (lf 105015642841255) (lf 105015642841255)) (node (lf 1522266157846519874) (lf 1157536166049300518) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 139104664576213) (lf 107762474844186) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14832345243) (lf 810733698323603484) (lf 14832345243) (lf 14832345243)) (node (lf 12685058205) (lf 9150666020136072118318) (lf 12685058205) (lf 12685058205)) (node (lf 16711885015) (lf 1157560359734657128) (lf 16711885015) (lf 16711885015)) (node (lf 69827243630651) (lf 9076707901557701165092) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1035927981531652230) (lf 6198808649475800924176) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 11953868501719538221060) (lf 9372081006510169096264) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6376054863) (lf 9224254819355742208012) (lf 6376054863) (lf 6376054863)) (node (lf 3178761) (lf 9224263847445717893170) (lf 3178761) (lf 3178761)))) (node (node (node (lf 81000834017453136398098442) (lf 3227975) (lf 134154512400466) (lf 81000834017453136398098442)) (node (lf 1378133375302656034) (lf 7600896313666168111132) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 936861435992506508) (lf 747686059164614682) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9150666052579048063176) (lf 8560199055398266290190) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12282224793) (lf 3473785) (lf 12282224793) (lf 12282224793)) (node (lf 3825541145) (lf 7379517376979811090472) (lf 3825541145) (lf 3825541145)) (node (lf 119311307530437) (lf 1157552659529269298) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298262528114529304756) (lf 9224317877447106904090) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14966579343) (lf 981871586225709086) (lf 14966579343) (lf 14966579343)) (node (lf 12819325103) (lf 9371864823832450269238) (lf 12819325103) (lf 12819325103)) (node (lf 50033349713947) (lf 7453124193896525578252) (lf 50033349713947) (lf 50033349713947)) (node (lf 1144052310303523002) (lf 9224480012531250675748) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 128105521160357) (lf 7379517363785671557136) (lf 128105521160357) (lf 128105521160357)) (node (lf 12027664488512367419458) (lf 9150666044325327929434) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 778329) (lf 127552744914956) (lf 778329) (lf 778329)) (node (lf 3522833) (lf 8560181070686570725444) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 548869) (lf 3244315) (lf 8560199085085080240196) (lf 548869)) (node (lf 1044936280432255142) (lf 7600959357463881646096) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 118211393167559) (lf 9298276037806919712880) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827037) (lf 135249326424076) (lf 1827037) (lf 1827037))) (node (node (lf 112710479126669) (lf 3195211) (lf 9224480037820018114642) (lf 112710479126669)) (node (lf 133603213631667) (lf 9150422815860589019164) (lf 133603213631667) (lf 133603213631667)) (node (lf 43435743043599) (lf 1157533966220705818) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150666052578913616040) (lf 8560235084195285319694) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12282224775) (lf 3244411) (lf 12282224775) (lf 12282224775)) (node (lf 12416639129) (lf 7379535391378320605224) (lf 12416639129) (lf 12416639129)) (node (lf 14295916741) (lf 891820489163980868) (lf 14295916741) (lf 14295916741)) (node (lf 66528440148023) (lf 134150754304026) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 270361) (lf 1080956277062393896) (lf 270361) (lf 270361)) (node (lf 17114325175) (lf 9371909859828724056118) (lf 17114325175) (lf 17114325175)) (node (lf 121510733439131) (lf 9076437672385918910476) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227422780) (lf 9076599816266155704358) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 11074117765) (lf 3211559) (lf 9076897070334237114436) (lf 11074117765)) (node (lf 12684992653) (lf 7379409281792660979736) (lf 12684992653) (lf 12684992653)) (node (lf 128106595147973) (lf 1157533965281181708) (lf 128106595147973) (lf 128106595147973)) (node (lf 876579) (lf 6567779558648170446862) (lf 876579) (lf 876579))) (node (node (lf 43433863553039) (lf 3391829) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702591025331) (lf 9372062967922403770396) (lf 134702591025331) (lf 134702591025331)) (node (lf 14966972559) (lf 747687706754334756) (lf 14966972559) (lf 14966972559)) (node (lf 1974385) (lf 7453223280784909303834) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 112163272884259) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916399648923) (lf 8043744278822639026216) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311441748167) (lf 17248600134) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372063017957162926262) (lf 7231925407792333471780) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 99517413531813) (lf 981886979388497978) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548465) (lf 9298122885732774887482) (lf 1548465) (lf 1548465)) (node (lf 9224362949183415074970) (lf 7748371178268217606156) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445881521099733975230) (lf 111061815083046) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4899282949) (lf 3277107) (lf 9076843028238220197958) (lf 4899282949)) (node (lf 1564847) (lf 6641539521041959993372) (lf 1564847) (lf 1564847)) (node (lf 58829040082955) (lf 1157509776159227918) (lf 58829040082955) (lf 58829040082955)) (node (lf 1908967) (lf 9002758783581515202574) (lf 1908967) (lf 1908967))) (node (node (lf 1140973581) (lf 3309923) (lf 1140973581) (lf 1140973581)) (node (lf 34638307680295) (lf 7600896314765679738910) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948557) (lf 1157560355171254308) (lf 16174948557) (lf 16174948557)) (node (lf 16846315699) (lf 7231925402294775332890) (lf 16846315699) (lf 16846315699))) (node (node (lf 119857371906203) (lf 981863889644052496) (lf 119857371906203) (lf 119857371906203)) (node (lf 4094074925) (lf 9372026947921477763116) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061571270) (lf 1157562556744679498) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 7453376408669798318116) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1324083581899038754) (lf 1117024657037197379) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1630403) (lf 8043744296414825070664) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 7748434228663000907788) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 7748515314347014651954) (lf 3260675) (lf 3260675)))) (node (node (node (lf 24740152582155) (lf 3506497) (lf 9224416983027188301898) (lf 24740152582155)) (node (lf 16174686383) (lf 8043555121041219354652) (lf 16174686383) (lf 16174686383)) (node (lf 100344237589254090412032012) (lf 1157552657113350158) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1621361843598065704) (lf 9002893891570336563214) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 14295670937) (lf 3309941) (lf 14295670937) (lf 14295670937)) (node (lf 16577454263) (lf 8043744273325080887326) (lf 16577454263) (lf 16577454263)) (node (lf 8929206034056162730178) (lf 17248337958) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905641205973) (lf 7748524308352129875994) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 34636696870927) (lf 981870486713819164) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341815) (lf 9371864822732938641460) (lf 4228341815) (lf 4228341815)) (node (lf 16711885001) (lf 16778535034) (lf 16711885001) (lf 16711885001)) (node (lf 13946306040904549089338) (lf 9076743930354720194596) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 3288670247) (lf 6862900443329807499280) (lf 3288670247) (lf 3288670247)) (node (lf 117111478853765) (lf 9150666037728258162766) (lf 117111478853765) (lf 117111478853765)) (node (lf 8523603999) (lf 9076689873965052117004) (lf 8523603999) (lf 8523603999)) (node (lf 3195149) (lf 9076707909254282559538) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3440925) (lf 9224281871739832057924) (lf 1106053)) (node (lf 12483674284) (lf 9371864802941729341456) (lf 12483674284) (lf 12483674284)) (node (lf 7896134315035445444742) (lf 141303753916449) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1826977) (lf 6051225688587089690638) (lf 1826977) (lf 1826977))) (node (node (lf 112711552966797) (lf 3342667) (lf 9076897090125446414440) (lf 112711552966797)) (node (lf 133053390684339) (lf 7896107269240841109532) (lf 133053390684339) (lf 133053390684339)) (node (lf 114912858300559) (lf 1157540563290570778) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114734799) (lf 9224317870850037137422) (lf 17114734799) (lf 17114734799))) (node (node (lf 100066162573446) (lf 3416479) (lf 100066162573446) (lf 100066162573446)) (node (lf 16711622837) (lf 7527172394363048755240) (lf 16711622837) (lf 16711622837)) (node (lf 16443449557) (lf 1157552660737228868) (lf 16443449557) (lf 16443449557)) (node (lf 1684412239320891446) (lf 9224470999834437779482) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1319065) (lf 981879282806915107) (lf 1319065) (lf 1319065)) (node (lf 9371806279240076607646) (lf 9372026953419035902006) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003676356819) (lf 6567734521552385032204) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445872513900345000124) (lf 8560172046994641551398) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13221798021) (lf 3424553) (lf 8560199086184591867974) (lf 13221798021)) (node (lf 11142112670088899641358) (lf 9371702677753190219800) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8560262142083443769540) (lf 1044923633632083980) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1876163) (lf 7748371179367729233934) (lf 1876163) (lf 1876163))) (node (node (lf 9961593105863934074890) (lf 3318163) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12148170917) (lf 9150341752166807830558) (lf 12148170917) (lf 12148170917)) (node (lf 7583965263) (lf 882795697723179044) (lf 7583965263) (lf 7583965263)) (node (lf 16175145169) (lf 9076536759274302636058) (lf 16175145169) (lf 16175145169))) (node (node (lf 50031738724379) (lf 711647908310794256) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325107) (lf 9150566937645734903848) (lf 12819325107) (lf 12819325107)) (node (lf 14564384967) (lf 945866977925742625) (lf 14564384967) (lf 14564384967)) (node (lf 66528306077785) (lf 8560090981101837107236) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 125906229469349) (lf 1117002666804314179) (lf 125906229469349) (lf 125906229469349)) (node (lf 1515681) (lf 9298140900131284402234) (lf 1515681) (lf 1515681)) (node (lf 8389369947) (lf 9076536751577721241612) (lf 8389369947) (lf 8389369947)) (node (lf 1056889) (lf 8560235097389424853030) (lf 1056889) (lf 1056889)))) (node (node (node (lf 4899282969) (lf 3424565) (lf 137452242026566) (lf 4899282969)) (node (lf 3288719405) (lf 7822131141761518780444) (lf 3288719405) (lf 3288719405)) (node (lf 99739700883462732043010058) (lf 1157516373229092878) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023655) (lf 7305712371992677990414) (lf 2023655) (lf 2023655))) (node (node (lf 82209907429036952849072140) (lf 3309929) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93696104730989123407855654) (lf 8855274911780210950174) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16174948497) (lf 1157522971909570598) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867093) (lf 97866870046746) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1286173) (lf 1116971880478695440) (lf 1286173) (lf 1286173)) (node (lf 8389107757) (lf 8043618181331607306286) (lf 8389107757) (lf 8389107757)) (node (lf 8120901717) (lf 17248698450) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979499) (lf 9002902910864219226148) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 96218610196615) (lf 5829855753602429288464) (lf 96218610196615) (lf 96218610196615)) (node (lf 46734412161093) (lf 9371909869724328706120) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 9076599801972504543244) (lf 14832738461) (lf 14832738461)) (node (lf 3326211) (lf 9224254840246463135794) (lf 3326211) (lf 3326211)))) (node (node (node (lf 24740957921293) (lf 3195205) (lf 9076897073632771997770) (lf 24740957921293)) (node (lf 11879653521) (lf 8043564128240474112028) (lf 11879653521) (lf 11879653521)) (node (lf 114912724082829) (lf 1157559254183215118) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835899593) (lf 7748524301755060109326) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14295670917) (lf 3277175) (lf 14295670917) (lf 14295670917)) (node (lf 3825655861) (lf 9371927861033094037534) (lf 3825655861) (lf 3825655861)) (node (lf 1089990970954113218) (lf 1157560355305472038) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104664461493) (lf 9076689881661633511450) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960982613844549646) (lf 783713199668355102) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 4228309039) (lf 8043618185729653817398) (lf 4228309039) (lf 4228309039)) (node (lf 51133398278219) (lf 1157562559697469558) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204578857147) (lf 9076843009546522525732) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 7046897705) (lf 6862945479326081286160) (lf 7046897705) (lf 7046897705)) (node (lf 8412670172896167502018) (lf 9372062998708729348180) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967070879) (lf 111060070252556) (lf 14967070879) (lf 14967070879)) (node (lf 3211535) (lf 127555295051826) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1089541) (lf 3408159) (lf 9076743947946906239044) (lf 1089541)) (node (lf 1417261) (lf 9372080975723843518480) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 725164211797442572) (lf 1646665) (lf 1646665)) (node (lf 1810593) (lf 7305604285601620901902) (lf 1810593) (lf 1810593))) (node (node (lf 918828892453707908) (lf 3359055) (lf 137455329034356) (lf 918828892453707908)) (node (lf 33538661834789) (lf 9371864809538799108124) (lf 33538661834789) (lf 33538661834789)) (node (lf 13893198023) (lf 17248239642) (lf 13893198023) (lf 13893198023)) (node (lf 17114652847) (lf 134149948997646) (lf 17114652847) (lf 17114652847))) (node (node (lf 117659959279750) (lf 3359103) (lf 117659959279750) (lf 117659959279750)) (node (lf 1531963) (lf 9150485872852442087464) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834406084) (lf 1157560357318737988) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204444672183) (lf 7305658340891777351716) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 417827) (lf 981880382318559267) (lf 417827) (lf 417827)) (node (lf 1056831) (lf 7896107285733515526202) (lf 1056831) (lf 1056831)) (node (lf 138003407855819) (lf 8559982881516640485388) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138711704186634616894) (lf 7453376409769309945894) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1368199) (lf 3359023) (lf 9224281872839343685702) (lf 1368199)) (node (lf 1360121175480778766) (lf 8043681219631762702360) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1044953874766045382) (lf 9396297740) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 133056343867586) (lf 9224110705267177717774) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 113811198697607) (lf 3473761) (lf 113811198697607) (lf 113811198697607)) (node (lf 134702591025317) (lf 6862999530218191224862) (lf 134702591025317) (lf 134702591025317)) (node (lf 7583965257) (lf 909817295487451172) (lf 7583965257) (lf 7583965257)) (node (lf 16577896691) (lf 7305658335394219212826) (lf 16577896691) (lf 16577896691))) (node (node (lf 10404368998033204142090) (lf 810727101253836816) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16845856947) (lf 9372026945722454507560) (lf 16845856947) (lf 16845856947)) (node (lf 14967038163) (lf 1044946175029739594) (lf 14967038163) (lf 14967038163)) (node (lf 136905775554793) (lf 7305793448880598712356) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1026919682631073957) (lf 1144026468625399884) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105505) (lf 9372062984415078187066) (lf 2105505) (lf 2105505)) (node (lf 6241820701) (lf 7748380185467472363532) (lf 6241820701) (lf 6241820701)) (node (lf 2105593) (lf 127554489745446) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1188989886728962052) (lf 3473719) (lf 8560235117180634153034) (lf 1188989886728962052)) (node (lf 3288702993) (lf 9150296715071022415900) (lf 3288702993) (lf 3288702993)) (node (lf 120410416455883) (lf 1157532865903755278) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781927) (lf 97866064740366) (lf 16577781927) (lf 16577781927))) (node (node (lf 7674638256168252850316) (lf 3375473) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135802102669491) (lf 7600959365160463040542) (lf 135802102669491) (lf 135802102669491)) (node (lf 12470404365078758056002) (lf 1157533967026012198) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1675407239156768820) (lf 7305793443383040573466) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10478164998020239958028) (lf 711654507528044572) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685107357) (lf 8855401021365870575662) (lf 12685107357) (lf 12685107357)) (node (lf 8120901657) (lf 17248878696) (lf 8120901657) (lf 8120901657)) (node (lf 68727732002875) (lf 8560199067492894195748) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1035927981531660455) (lf 7379382255796850196496) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 11953868503918762827842) (lf 9372026963314640552008) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 6376087631) (lf 107761535320076) (lf 6376087631) (lf 6376087631)) (node (lf 3482023) (lf 108863597101106) (lf 3482023) (lf 3482023)))) (node (node (node (lf 80999653353768227677749252) (lf 3342661) (lf 9003056058540317540434) (lf 80999653353768227677749252)) (node (lf 32439284441139) (lf 9150404801462079504412) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912724033677) (lf 1125988427059118094) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803241) (lf 9076689875064563744782) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 116560313385092) (lf 3408249) (lf 116560313385092) (lf 116560313385092)) (node (lf 3825639465) (lf 8855220874082240544808) (lf 3825639465) (lf 3825639465)) (node (lf 64327135158341) (lf 1157533967831318578) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618513076) (lf 115459056353306) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 122606218076303) (lf 927828389891694622) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341871) (lf 8855337975369133785142) (lf 8523341871) (lf 8523341871)) (node (lf 52232909905947) (lf 6567680478356856487948) (lf 52232909905947) (lf 52232909905947)) (node (lf 1144052860663513274) (lf 137449960325156) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 128104447402149) (lf 7379472327789397770256) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670172895966150788) (lf 9150666042126304673878) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587343) (lf 115458116829196) (lf 17114587343) (lf 17114587343)) (node (lf 3440913) (lf 137450899849266) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 2483134469) (lf 3260709) (lf 9076843027138708570180) (lf 2483134469)) (node (lf 11879686309) (lf 7379400274593406222360) (lf 11879686309) (lf 11879686309)) (node (lf 7047028807) (lf 1157516373094875148) (lf 7047028807) (lf 7047028807)) (node (lf 2105553) (lf 9002704740385986658318) (lf 2105553) (lf 2105553))) (node (node (lf 25839664226315) (lf 3227987) (lf 25839664226315) (lf 25839664226315)) (node (lf 11363716797751741530148) (lf 9150566931048665137180) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 13893197967) (lf 1125988427864424474) (lf 13893197967) (lf 13893197967)) (node (lf 139654084739246) (lf 6125057707475405668378) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 1777817) (lf 3506559) (lf 1777817) (lf 1777817)) (node (lf 67623924949019) (lf 7896125290236420390952) (lf 67623924949019) (lf 67623924949019)) (node (lf 65427317907539) (lf 1157540566243360838) (lf 65427317907539) (lf 65427317907539)) (node (lf 9372063017957968363734) (lf 91270471270436) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10773132750418941878306) (lf 1144014369366392867) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1564849) (lf 8043699252721969889338) (lf 1564849) (lf 1564849)) (node (lf 9224371956933029675210) (lf 6567779557548658819084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114816703) (lf 9002902911963730853926) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 2751602693) (lf 3506479) (lf 9076743949046417866822) (lf 2751602693)) (node (lf 12819226791) (lf 9372026936926361485336) (lf 12819226791) (lf 12819226791)) (node (lf 58829174317131) (lf 1157560353560641548) (lf 58829174317131) (lf 58829174317131)) (node (lf 16443547845) (lf 7453232281387094294542) (lf 16443547845) (lf 16443547845))) (node (node (lf 927837190414786694) (lf 3162467) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16443154597) (lf 8043600158137004769310) (lf 16443154597) (lf 16443154597)) (node (lf 14027448521) (lf 1157552658589745188) (lf 14027448521) (lf 14027448521)) (node (lf 16846348531) (lf 91269800181786) (lf 16846348531) (lf 16846348531))) (node (node (lf 120407194837147) (lf 900799095143686160) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094124085) (lf 9371765739143089799212) (lf 4094124085) (lf 4094124085)) (node (lf 135804653068487) (lf 1098989367538040865) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775456441) (lf 107763145932836) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1368103) (lf 1080983764853276707) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 9371864833728054919240) (lf 581699) (lf 581699)) (node (lf 14832853205) (lf 9224119711366920847372) (lf 14832853205) (lf 14832853205)) (node (lf 3195139) (lf 135251071254566) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1812062219) (lf 3375425) (lf 9224317903835385970762) (lf 1812062219)) (node (lf 7583703057) (lf 7379454319987958022172) (lf 7583703057) (lf 7583703057)) (node (lf 119860593516738) (lf 945844441963970574) (lf 119860593516738) (lf 119860593516738)) (node (lf 66528037642281) (lf 7453367389375915655182) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12147990681) (lf 3482023) (lf 12147990681) (lf 12147990681)) (node (lf 12819292339) (lf 8043699237328807100446) (lf 12819292339) (lf 12819292339)) (node (lf 120410953392339) (lf 945847192018108454) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576181) (lf 9002893898167406329882) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12684861581) (lf 837755297094647836) (lf 12684861581) (lf 12684861581)) (node (lf 16980091061) (lf 9372026949020989390894) (lf 16980091061) (lf 16980091061)) (node (lf 14564384921) (lf 1157562558757945448) (lf 14564384921) (lf 14564384921)) (node (lf 69827243499579) (lf 9224281854147646013476) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1384489) (lf 6862891436130552741904) (lf 1384489) (lf 1384489)) (node (lf 11953868503918561476612) (lf 9371900864724097204300) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8523604055) (lf 7453376395475658784780) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 7748542335944778924082) (lf 3211529) (lf 3211529)))) (node (node (node (lf 81000834017453136196747268) (lf 3260743) (lf 135254024044626) (lf 81000834017453136196747268)) (node (lf 1378133375436873762) (lf 7822257242551085383708) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 990906280989769868) (lf 1157516374034399258) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9150666052579048063144) (lf 111060204470286) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14429708441) (lf 3506553) (lf 14429708441) (lf 14429708441)) (node (lf 8120639529) (lf 7527091329569755938856) (lf 8120639529) (lf 8120639529)) (node (lf 14564368595) (lf 11946696754) (lf 14564368595) (lf 14564368595)) (node (lf 9298276040562678857908) (lf 127553684439066) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8191210140627843104910) (lf 981891931754414110) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 9150512902146787754038) (lf 12819325087) (lf 12819325087)) (node (lf 67626072694811) (lf 7748272099076415275020) (lf 67626072694811) (lf 67626072694811)) (node (lf 2072701) (lf 7305712385186817523750) (lf 2072701) (lf 2072701))) (node (node (lf 828759099802173604) (lf 9371765723749927010320) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12027664488512367419458) (lf 9298239996915272777818) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 778321) (lf 9003056020057410568204) (lf 778321) (lf 778321)) (node (lf 3408153) (lf 108864805060676) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 286731) (lf 3277083) (lf 111063828348996) (lf 286731)) (node (lf 1044936280432255140) (lf 7822320286348798918672) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 113812943986823) (lf 9372063014101892137072) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827033) (lf 137448349712396) (lf 1827033) (lf 1827033))) (node (node (lf 112711552868493) (lf 3244363) (lf 134155988795496) (lf 112711552868493)) (node (lf 102266796671155) (lf 9297996768450533867548) (lf 102266796671155) (lf 102266796671155)) (node (lf 12322848423588720590862) (lf 909815645750247450) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 8255266891) (lf 115458251046926) (lf 8255266891) (lf 8255266891))) (node (node (lf 14429708423) (lf 3277179) (lf 14429708423) (lf 14429708423)) (node (lf 16711622839) (lf 8043618178033072422952) (lf 16711622839) (lf 16711622839)) (node (lf 16443416787) (lf 1157533969039278148) (lf 16443416787) (lf 16443416787)) (node (lf 69826975031351) (lf 135250265948186) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 270353) (lf 1116985074618228776) (lf 270353) (lf 270353)) (node (lf 12819226783) (lf 9150566945342316298294) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139083) (lf 9224011624975863758860) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025498824769596) (lf 7305793449980110340134) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 13221601413) (lf 3260711) (lf 9224471022924181962820) (lf 13221601413)) (node (lf 103915460010125) (lf 8043492068447412797464) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107668906183) (lf 909804099200434188) (lf 128107668906183) (lf 128107668906183)) (node (lf 194620672196642) (lf 7231862345302922264590) (lf 194620672196642) (lf 194620672196642))) (node (node (lf 43433863667727) (lf 3539285) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915996995749) (lf 6862945487022662680606) (lf 103915996995749) (lf 103915996995749)) (node (lf 8191291231262545068174) (lf 1157516374705487908) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1657395039200477232) (lf 7748371185964799000602) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 50029859676187) (lf 119859854393379) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107355) (lf 8855401018067335692328) (lf 12685107355) (lf 12685107355)) (node (lf 135804250415315) (lf 1157559257941311558) (lf 135804250415315) (lf 135804250415315)) (node (lf 9372058511608756486326) (lf 7305712384087305895972) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 95119098552453) (lf 981891933633462330) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548449) (lf 9371909862027747311674) (lf 1548449) (lf 1548449)) (node (lf 9224371956382669815962) (lf 8560027917512914272268) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105473) (lf 9002920926362240368678) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2751668241) (lf 3309875) (lf 9224416980828165046342) (lf 2751668241)) (node (lf 1433743) (lf 6862900449926877265948) (lf 1433743) (lf 1433743)) (node (lf 58829979639883) (lf 738678859104550926) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577798375) (lf 9076545759876487626766) (lf 16577798375) (lf 16577798375))) (node (node (lf 3288473615) (lf 3342691) (lf 3288473615) (lf 3288473615)) (node (lf 65425170161715) (lf 7822257243650597011486) (lf 65425170161715) (lf 65425170161715)) (node (lf 14027432081) (lf 1125990077601628196) (lf 14027432081) (lf 14027432081)) (node (lf 16309182643) (lf 7305712378589747757082) (lf 16309182643) (lf 16309182643))) (node (node (lf 981886983952629915) (lf 981863889644314640) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094074909) (lf 9372080991117006307372) (lf 4094074909) (lf 4094074909)) (node (lf 5973401685) (lf 1044950573076250706) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302006923448) (lf 7748524313849688014884) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1324087979945549858) (lf 1144046259834699888) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1663171) (lf 8855401035659521736776) (lf 1663171) (lf 1663171)) (node (lf 16980353237) (lf 8560090967907697573900) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 8560172053591711318066) (lf 3285391) (lf 3285391)))) (node (node (node (lf 42332338626571) (lf 3522881) (lf 134153975529546) (lf 42332338626571)) (node (lf 11879686313) (lf 6715398554930970476572) (lf 11879686313) (lf 11879686313)) (node (lf 12249052440094493458444) (lf 10805690382) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132506789404873) (lf 9076680867865308987406) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12147990661) (lf 3342709) (lf 12147990661) (lf 12147990661)) (node (lf 16577388711) (lf 8855419026968287068190) (lf 16577388711) (lf 16577388711)) (node (lf 981902380739748034) (lf 1098969579348983846) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136905641205941) (lf 8560181047596826542106) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 52231030431771) (lf 981891931620196380) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228341807) (lf 9298122882434240004148) (lf 4228341807) (lf 4228341807)) (node (lf 14564270233) (lf 17249026170) (lf 14564270233) (lf 14564270233)) (node (lf 140204713140467) (lf 9224317882944665042980) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 7046766631) (lf 7379409277394614468624) (lf 7046766631) (lf 7046766631)) (node (lf 125908377247941) (lf 9372026966613175435342) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070935) (lf 9224263826554996965388) (lf 14967070935) (lf 14967070935)) (node (lf 3244301) (lf 8560235103986494619698) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 8560235113882099269700) (lf 1597573)) (node (lf 1425580) (lf 9150548910053085855760) (lf 1425580) (lf 1425580)) (node (lf 8486430125394151096454) (lf 137449759055994) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1810649) (lf 6125012664882062114830) (lf 1810649) (lf 1810649))) (node (node (lf 774704907479523460) (lf 3391821) (lf 9224471042715391262824) (lf 774704907479523460)) (node (lf 133053390700723) (lf 8043681221830785957916) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027448519) (lf 1044923634571608090) (lf 14027448519) (lf 14027448519)) (node (lf 17114734767) (lf 127552879132686) (lf 17114734767) (lf 17114734767))) (node (node (lf 117658348617862) (lf 3473789) (lf 117658348617862) (lf 117658348617862)) (node (lf 12416524441) (lf 7600959370658021179432) (lf 12416524441) (lf 12416524441)) (node (lf 134705007206597) (lf 13154656324) (lf 134705007206597) (lf 134705007206597)) (node (lf 1684415537855774774) (lf 9224480007033692536858) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1319057) (lf 1116987273641295907) (lf 1319057) (lf 1319057)) (node (lf 516157) (lf 9298276005921082507318) (lf 516157) (lf 516157)) (node (lf 122610245066907) (lf 7231817308207136849932) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153060609606779068) (lf 107763280150566) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1171591) (lf 3391789) (lf 111063962566726) (lf 1171591)) (node (lf 1360121175547961382) (lf 9371765728147973521432) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 972891882211819716) (lf 1157552656979132428) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1990887) (lf 8560027918612425900046) (lf 1990887) (lf 1990887))) (node (node (lf 96216999387271) (lf 3375457) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702322573477) (lf 6862972508620426952734) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436465169) (lf 1157532867380150308) (lf 5436465169) (lf 5436465169)) (node (lf 16175145137) (lf 9224110711864247484442) (lf 16175145137) (lf 16175145137))) (node (node (lf 50029859659787) (lf 756683906732064784) (lf 50029859659787) (lf 50029859659787)) (node (lf 12819325083) (lf 9298140890235679752232) (lf 12819325083) (lf 12819325083)) (node (lf 16577667287) (lf 945866981079924810) (lf 16577667287) (lf 16577667287)) (node (lf 113643749955258445950812216) (lf 97867541135396) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 125905424130181) (lf 981896874993221667) (lf 125905424130181) (lf 125905424130181)) (node (lf 2105529) (lf 9371927876426256826426) (lf 2105529) (lf 2105529)) (node (lf 6241869853) (lf 9224110704167666089996) (lf 6241869853) (lf 6241869853)) (node (lf 1056881) (lf 115459861659686) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1188972293469110276) (lf 3506485) (lf 9076897071433748742214) (lf 1188972293469110276)) (node (lf 3288719401) (lf 7895918118056491204636) (lf 3288719401) (lf 3288719401)) (node (lf 99740291179273090748661770) (lf 801729253887852558) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892551) (lf 7453286324582622838798) (lf 1892551) (lf 1892551))) (node (node (lf 97316511015053) (lf 3342697) (lf 97316511015053) (lf 97316511015053)) (node (lf 11437512784544570728498) (lf 9150422816960100646942) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1728595) (lf 882796797234806822) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 9002812833374113513498) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10478020867438799962124) (lf 1134986279256350736) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8389107741) (lf 7600959373956556062766) (lf 8389107741) (lf 8389107741)) (node (lf 5973385241) (lf 1157559258746617938) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979483) (lf 9076689887159191650340) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 127005338443943) (lf 6198790635077291409424) (lf 127005338443943) (lf 127005338443943)) (node (lf 42336097181701) (lf 8855419050058031251528) (lf 42336097181701) (lf 42336097181701)) (node (lf 16980353181) (lf 7453367388276404027404) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 7453376416366379712562) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42333143965709) (lf 3227973) (lf 9224471026222716846154) (lf 42333143965709)) (node (lf 16174686377) (lf 8043591149838238384156) (lf 16174686377) (lf 16174686377)) (node (lf 121509793849541) (lf 1107974028549603342) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835899561) (lf 8560181040999756775438) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 98966516727940) (lf 3309943) (lf 98966516727940) (lf 98966516727940)) (node (lf 3825655849) (lf 9372026940224896368670) (lf 3825655849) (lf 3825655849)) (node (lf 1744981) (lf 1125991177113255974) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 9224263834251578359834) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671579279) (lf 837756396606275614) (lf 10671579279) (lf 10671579279)) (node (lf 4228309023) (lf 9150422830154240180278) (lf 4228309023) (lf 4228309023)) (node (lf 67626206978131) (lf 5682236762817187397644) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204578660539) (lf 9224416962136467374116) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 89464347826477860678582308) (lf 7379454313390888255504) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7822338331541218279556) (lf 9150566962934502342742) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967038159) (lf 9002920912068589207564) (lf 14967038159) (lf 14967038159)) (node (lf 3244303) (lf 9224416969833048768562) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 106501) (lf 3490079) (lf 9224317900536851087428) (lf 106501)) (node (lf 11068316686594672459788) (lf 5829873772398985314328) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 57729259987013) (lf 738678858970333196) (lf 57729259987013) (lf 57729259987013)) (node (lf 1777873) (lf 7748326143371455447054) (lf 1777873) (lf 1777873))) (node (node (lf 7527046286980976582788) (lf 3490127) (lf 137455463252086) (lf 7527046286980976582788)) (node (lf 64325524299827) (lf 8043708243428550230044) (lf 64325524299827) (lf 64325524299827)) (node (lf 113813078204559) (lf 1157559254988521498) (lf 113813078204559) (lf 113813078204559)) (node (lf 15503843503) (lf 135249460641806) (lf 15503843503) (lf 15503843503))) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (node (lf 67624059232283) (lf 9298059825442386935848) (lf 67624059232283) (lf 67624059232283)) (node (lf 1761367) (lf 1126007669787672644) (lf 1761367) (lf 1761367)) (node (lf 136905775308983) (lf 7453232293481722200100) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1351717) (lf 963869282075574307) (lf 1351717) (lf 1351717)) (node (lf 96718788214909369626001440) (lf 8043681238323460374586) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 120410684874907) (lf 84671790792716) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093889002893577273406) (lf 7748524314949199642662) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 1630343) (lf 3408175) (lf 8560235114981610897478) (lf 1630343)) (node (lf 11879702695) (lf 9371846792941266337816) (lf 11879702695) (lf 11879702695)) (node (lf 1044953874766045380) (lf 17248124940) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16443580645) (lf 6567788565847425204238) (lf 16443580645) (lf 16443580645))) (node (node (lf 113811198828687) (lf 3490145) (lf 113811198828687) (lf 113811198828687)) (node (lf 16443187381) (lf 8043591150937750011934) (lf 16443187381) (lf 16443187381)) (node (lf 5436416017) (lf 945846092506480676) (lf 5436416017) (lf 5436416017)) (node (lf 16846332147) (lf 7453232287984164061210) (lf 16846332147) (lf 16846332147))) (node (node (lf 10404369013426366930954) (lf 837748699420712976) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 138001260109979) (lf 9298275998224501112872) (lf 138001260109979) (lf 138001260109979)) (node (lf 135804116164807) (lf 1157552661139882058) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554777) (lf 7453367401470543560740) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1026915284316102788) (lf 981897974504865827) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 9445588753034933305504) (lf 9372080998813587701818) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369933) (lf 8560036924712169029644) (lf 8389369933) (lf 8389369933)) (node (lf 2105585) (lf 9076843010646034153510) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1006739467) (lf 3391803) (lf 115462277578826) (lf 1006739467)) (node (lf 7583703085) (lf 9297870667660967264284) (lf 7583703085) (lf 7583703085)) (node (lf 981897982156300482) (lf 891801246435426318) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15503777959) (lf 9002812826777043746830) (lf 15503777959) (lf 15503777959))) (node (node (lf 936845490254913678) (lf 3408241) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12416639143) (lf 7896107270340352737310) (lf 12416639143) (lf 12416639143)) (node (lf 1522263958689046594) (lf 909818389160312865) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1675405039931916340) (lf 7453367395972985421850) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10537361549) (lf 878288799225069596) (lf 10537361549) (lf 10537361549)) (node (lf 16980091067) (lf 9150548926545760272430) (lf 16980091067) (lf 16980091067)) (node (lf 14564384981) (lf 1099005863232700520) (lf 14564384981) (lf 14564384981)) (node (lf 68727731871803) (lf 111061680865316) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1035923583082487942) (lf 8043465042451602014224) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 97926090784102505085681668) (lf 9298276015816687157320) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523604059) (lf 9002893890470824935436) (lf 8523604059) (lf 8523604059)) (node (lf 3514795) (lf 9002902918560800620594) (lf 3514795) (lf 3514795)))) (node (node (node (lf 81000833945388945089052676) (lf 3162439) (lf 9076843034835289964626) (lf 81000833945388945089052676)) (node (lf 11289668611578937106466) (lf 9371765730346996776988) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 990906280989769924) (lf 1157562552718147598) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132506789159081) (lf 9224263827654508593166) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 116560313417860) (lf 3424633) (lf 116560313417860) (lf 116560313417860)) (node (lf 3825639449) (lf 9150368779262130241576) (lf 3825639449) (lf 3825639449)) (node (lf 12544308438262711230546) (lf 1157536166854606898) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9298276040563618382004) (lf 9002956948562189631514) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 122608365592731) (lf 963857187447529502) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341855) (lf 9150485880549023481910) (lf 8523341855) (lf 8523341855)) (node (lf 67626341195803) (lf 7231763265011608305676) (lf 67626341195803) (lf 67626341195803)) (node (lf 1144052860663316666) (lf 9076897052742051069988) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 128105521160359) (lf 7379481334988652527632) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630279) (lf 9372026971011221946454) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 9076743917160580661260) (lf 14966972575) (lf 14966972575)) (node (lf 3457297) (lf 9224471013028577312818) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 4630618117) (lf 3309861) (lf 134153572876356) (lf 4630618117)) (node (lf 11879686285) (lf 8043483061248158040088) (lf 11879686285) (lf 11879686285)) (node (lf 7047028805) (lf 801729253753634828) (lf 7047028805) (lf 7047028805)) (node (lf 1712289) (lf 9076491716680959082510) (lf 1712289) (lf 1712289))) (node (node (lf 43431850270731) (lf 3277139) (lf 43431850270731) (lf 43431850270731)) (node (lf 11363716799950966136868) (lf 9298140883638609985564) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14966972615) (lf 1157562553523453978) (lf 14966972615) (lf 14966972615)) (node (lf 131956832059566) (lf 6567779565245240213530) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 14564139161) (lf 3539327) (lf 14564139161) (lf 14564139161)) (node (lf 11584834534455804051482) (lf 9371864816135868874792) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 65426781003847) (lf 1044943976006484038) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372063017957968363702) (lf 9002758795676143108132) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10773096719422698307588) (lf 1144014369366499382) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1564833) (lf 8043708259921224646714) (lf 1564833) (lf 1564833)) (node (lf 8191345281055680184474) (lf 7231862344203410636812) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140204578693311) (lf 9076689888258703278118) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 4899086341) (lf 3162419) (lf 9224317901636362715206) (lf 4899086341)) (node (lf 11745419407) (lf 9372062965723380514840) (lf 11745419407) (lf 11745419407)) (node (lf 43435877294091) (lf 1125988426924900364) (lf 43435877294091) (lf 43435877294091)) (node (lf 16443547813) (lf 7748380186566983991310) (lf 16443547813) (lf 16443547813))) (node (node (lf 927837191354318991) (lf 3195235) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 9002857885867424759972) (lf 9150404802561591132190) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948559) (lf 11007172644) (lf 16174948559) (lf 16174948559)) (node (lf 16577880275) (lf 9002758790178584969242) (lf 16577880275) (lf 16577880275))) (node (node (lf 120409073885339) (lf 918813493921341456) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094124077) (lf 8043618180232095678508) (lf 4094124077) (lf 4094124077)) (node (lf 14967038151) (lf 1107996569813041226) (lf 14967038151) (lf 14967038151)) (node (lf 136905641238745) (lf 9002893903664964468772) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 30239724216359) (lf 1117012562409111587) (lf 30239724216359) (lf 30239724216359)) (node (lf 614467) (lf 7896134315027861192776) (lf 614467) (lf 614467)) (node (lf 14832853197) (lf 7231925394598193938444) (lf 14832853197) (lf 14832853197)) (node (lf 3219847) (lf 137450094542886) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033287691) (lf 3408193) (lf 127556905664586) (lf 5033287691)) (node (lf 11879702701) (lf 8043537106642709839900) (lf 11879702701) (lf 11879702701)) (node (lf 1679437) (lf 945833995731091470) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 7748515294555805351950) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14295474329) (lf 3506545) (lf 14295474329) (lf 14295474329)) (node (lf 12282388647) (lf 9371864810638310735902) (lf 12282388647) (lf 12282388647)) (node (lf 133605092925651) (lf 1157540564095877158) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028069) (lf 9076680874462378754074) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14832345229) (lf 878304192388087836) (lf 14832345229) (lf 14832345229)) (node (lf 12684992669) (lf 9372062977818008420398) (lf 12684992669) (lf 12684992669)) (node (lf 14564368585) (lf 16375881844) (lf 14564368585) (lf 14564368585)) (node (lf 67627146502203) (lf 8560235096289913225252) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 26940786663461) (lf 7379400270195359711248) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747322053) (lf 9372026965513663807564) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054815) (lf 8560181039900245147660) (lf 6376054815) (lf 6376054815)) (node (lf 3293449) (lf 8560199075189475590194) (lf 3293449) (lf 3293449)))) (node (node (node (lf 95117487743109) (lf 3293511) (lf 137453047332946) (lf 95117487743109)) (node (lf 102816619602099) (lf 7896044218846057807900) (lf 102816619602099) (lf 102816619602099)) (node (lf 990904631520952460) (lf 1157522971104264218) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8855486620552901755048) (lf 9002920913168100835342) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12282175623) (lf 3539321) (lf 12282175623) (lf 12282175623)) (node (lf 8120639513) (lf 8855256902879259574312) (lf 8120639513) (lf 8120639513)) (node (lf 121510330785989) (lf 17248436274) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 9003056027753991962650) (lf 2023543) (lf 2023543))) (node (node (lf 1318945) (lf 900812289283219496) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 9371873831031705026614) (lf 17114325179) (lf 17114325179)) (node (lf 67626072629275) (lf 8559928838321111941132) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727732084829) (lf 7453286337776762372134) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 8560118009301034123428) (lf 7379535378184181071888) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1468216364308684866) (lf 9372026973210245202010) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 761945) (lf 9076842996352382992396) (lf 761945) (lf 761945)) (node (lf 3424537) (lf 9076689904751377694788) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p40091 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x81401c8434a3430e5c425890d10bd45fe01c917e900b23ac402519f8c1e10da8cec63907e5466e11e8212a333069411451978cf21d2260ccc19182e0eda8cac379042533266638cc9076d464e0aa829f101a464647c884ca31f1af431a518d8d6e18d28c5c359057d46263258634a30f0d6413383b6a30b0f7c21b51838b961e428c0c2b303e606e28aec3c322b945fe32b81daa2fb0ab4146517b855a03ba8bcc6c50c6945de443889ca2eb0d3c8b151738c9a18d28b8c8eb0fdd45be1e3845ca2db0ab4145516b8f3619343935169866a084a8b3c7a90bc21e628b2c7a90f31458e3d585bb072e055442f9161921a202a8afc7af0d520e5c46d88dd10c5457628284eaa2b7243446b490591d62412205c3c3084a102a8acc223011d455e31f8634a2ab1b0431a4895922e22528a9c2bd0375454688281c4a29f22fc313514d8c9a1c8a879c57d2269300e1d983a9005a009c1144b098c3a0ed41d9808701a91d4e3d987b10ea61d543ad875f18052c163db87b516162c1432d8b08976f1afc87947538f661ec48a68baf0ea62eda8a6c7590e9a2eb23e1c7b30f62449c3e1514b908a0ffa8a4c8ad10fd432e86584528f831f0400547cf9056136c3e788a2a28f435c41151458a0a13a28a1c48321592fd63db87b517e91f2e00587c98f961f2289cc7cf105543fe415840321c71f3c44047c383261edc3da87b30f62184c30587c30d7a19343b9877521e61a6c38e871f0ad60c542cf84830a2e0b0424a90e304fa43f44208d1d0f7e0ef443c8402a1c733e467a87c7878244ca3e1c1bd0f6e1ecc3d886130c160ed41d783a105d21f0c314862b0d361a743b9877504560c54123817d0f8e438c89c91410b3d1fb648187ec8f8f0e843d887b70f8618a434e8247037a0ebc1748d01193631cc02e860b07420ed40be87b30f6218ac3ba83150ee615ac3db86290d36064c8a091431aa2356c1e090ff0c7618e43e38cc51a2a1f14010800aa287182c1d083b502fa1ecc3d8862b0eea0c543b9856b0f6e18a434e822b0d36064c8a08d5121fe1f1c41381e70389450630e860b0b2a129c89dc539006e04523e1c7b70f661ec467f87c30d361a84317822b0eea0c5489d513f852244f627780f6a1df064c87781c88f8733fc3db87b30f621f0c3bb8773062a18bc34e822b2277358c871c1930592438c86e511b877a064c3db87b50cf619f420a81dd07fe43b60e2884590fe22b441447c3890633fc0de83a1075e0ba40c987b70f6a15ac3e183c70b2a127424a8455108a0ef48768d51193631cc02e911b0f7e21e41ff8415083a356c322867aa2371ed43d987bd1136002c26c801509de0fd468a84f51ad21adc37950ed877a064c3db87b50f661ec416490ed0f7e210413e83150eea18bc34e822b039220a43e5887f08060ffc28f84150cf6352420b8d0900560fc2876c3bd03261edc3da882510f2071c20183ff03ba147c20a8b8b0d0a3522422c1930f6e1ed468e8d290592211486e90ed108234843df86450cfa20940ee81c6908b064c3d987b1062a1dd435b82131a4e08ac42281c90f8e209a876c2c90326437442087bf104a446a3e1c48319fe06f41d083af05d21ecc3d8861d0c26182c2cf83c90d861dd418a86350c9e191425390a11a4a1f0c64d8c91059244dc0c990ed10f11f0e2b58d6303264374164884110861efc3e1882510f220140e3840307fe145c5c58d3700c200bc09c816302292e2e3db87b50cbe19845c55139890615ac2ca849519f233d489ac3c122692fd632f866117e944de20e83fea26b147c899c40309b644c643c89031135221e4758886a25f0f74896c86b0f761ee63dc800aa257088c0dd51298042068a86ec19321b920863e78820a24f1b14892c3350ee9448e1e3802708e20fd2890c3c109b1447e85f8898a167002c85981a2a23b03b4009511b83ce071a88cc2c9222f147c87e5115840a06e2889c3c10d9e1b3413d90fb09b1444645688a0a21f01c461b48c39186189a886c62709b2230e461910b91a6227a884c0290375441e1de841d080143c6212867a908b0f043da87b3108a227c13c90f109b144163138825120622fa881c2c91ac544060158012a1ff0f043da87b3108a227c13d84d9052213bc37b8d6921a613d466286411a2943f61e084db04fa43ee45088ad108d43e60f181c6a1ef064c16490d18c4e434413e50f5804e004a879c7b50f6214ec38e50f18da21b4c5c750ef904a43b63df884104f943ae01480f6a1d3040400950e78c521edc3da861d0c3219242178684a1cb00a400950e3839243868528840a1bf09e442087bf104a071a86ec2c904f9436e4618626a1b320fc86bc901103143560578012a1a70a6413d47e392021f8a853d0a7110d434646190cf91a62112866c4512197002c44388eb0f812d7e3838b5ea1931ed43d982af0de942b68568452911722b44454caf995e078c68650c7a15a1142862c033002542b68568886a187114c20190c1a15e2212441c883217f240443550bd8f6a1ec429b871ca1770efc31340e381c6004a85cc02f002542de15886f4a16b002c859c81912021ee2858c8bf215f240c43c50ad8f8642ae4608626a15314e427650a791d62302852c9031049428e3db87b104821a72850c3bd077e346a84fc1930391427632a871e84ef065413b509b832a09e226ac3c109a9) (ReplayFast.packedGroup 6 0x20c6b0863f22a505960b282bd1ac105963db87b117be12e412e8187012e018c0cb87b517c21ecc5f187a716ca0d2417c88d714720a7c425884d0fa21f4c3f9885f101a03341cb816524062a520b2c0990f6a1ecc3d883b502ae037c8ee86f715be059464b48d78f6a1ec45f0855505f21ecc5f18349030e065c14f884b0fa21ff408c40978f6a1ec45f087b717be236c32e8b1f012e235c0d381a90f6a1ec45f087b717be196c5de89b50cb2187430c843707ea144c6b04a2f8c3a18641d983af2345235e04b8d61035718fc15e9108812f1ec43da8be10f6e2f7c46d865d163e27f450687b317c61b3c3668b6517ba06940d58b43012e235a4fec61d076a0ecc06c48db8f6a1ec45f087b317c6236c5b28a2f160627f454a8d6101d61b345ee4b039aaa26843d888db16ca18ec3da87b70cfa191c1d783a1055a0ba40e08a7799fe440c6724a2f8f62236c15e8b6493fb1ec446d8b650c3a0ed41d981a503562d0c06c80971419268631d87b70f6a192c0fa867c91b7355431d87b50f622f843d98be30f6e0ebc1d082910d9e358486486f519fe18bc35a867d1ac607d467282e90592070245ec8bd0c4d236602d8627214e113a46bc0eb15291e1e3ea88da8dfb15549094097829a08540368097186d1a1634286290d051bde37e862b0ded1aae0128012896b0ecc1d7820483831ec43db8b8d03822de425a87b51722196c3c38b3d0f4e095c35588d90fa61ffc46b8a2f05fe06142a881188f0f1ec446b8a2f17021edc5c687b5172207045bc865b0f662e4c4d0861d076a0ecc1d783a90f0e1b3c5b089fd1aaa29dc11480ed01d6004c048804d01ae2c0c01891e294ef1edc3da81b1034a1a123c3c7871ac127f63d888d7145e07045bc8049241e27f246bc78717021ec43da8b910f662e4c6b086cf24351e1e5c087b10f6e2e343da8b9103822de432d84b50f662e4c3d386cb170a18dc33d862f0dea487459e8257069a1aac46b87d112161e1c2dd80eb14ed48765c286370f6a1ecc3db81c10cf618bc37a864b0d0a0ebc8f1521b81ca2d825c0c7b30f622e4c3da8b9117021b340e08b85133a35825c2c7b10f6e2e340e08b790f6a2e4432d8d54933b1edc3da87b30c6e1bcc1f2c62f0cf509e61e68d1083831ec44ce87b517221edc3d98b931342187430c81c107ca2e043668d6116f610dc2178d110c9218dc33e801b0dfa1bcc0ee82910d7633fc13c883f057a1eec660881903412dee31e846980560fd21f2c7b10f6e2e340e08b7b09621ecc5c985b70f6a2e443d3861d0c32486c1e58b85086a19641f291ff13fa097435588d70fa2223c234806f14ee03ac2898b610d9e35828ffc7b10f6e18741da83b301ae02bc05886a087cb486c1f291fe970b486c1f28b84a4371ec40e08b7b0c3a18641da83b3085e00dc90d80d9186e27f403791ff01d229da90dc0230c3218742178b85806e47fa0e0c7b11342187430c861303820f7c8e68481133f008c3dfc037002507063d987b117261ed45c88b810d9a1edc5c681c11606197422f8d551ac218dc3df41c18f6a1ecc30e861907660ebc90d8d610382196421b820707be0f8415e86fc8383486c6b0845f0c3a184c6aa86710f7e0f7c0e084808f7f10543d8899d133e1ed43d986190c161bf437982910d6a1ae435d8d631a9a33fc13c883f0f7621ac3df8d11084a34942a2851f17091efe00d83d88383077422f84150f62267c30c84ef07be4734688801b07ae21ac43687bb0f7e208c3ee81c10f6226845bfc0230025070620a87b1133a00cc01c840700a631a46728b7f014a070290dc7b10f6a2e443d98b931342187430c8613076a0ecc1d786cd0d9e2e045b083df239a03ac2408023002600cc01c80d723c6023a90cc0350025485e85f8876a42b15fc6985213869e16ec399878711ea4846486890aa41f18741da83b3241d439e873867ca41f021c06c520d903e482e4568872a4130f7c21648038fb2200a903c1a503fd481615e86f4a40716ec0aa52018c4e21ac48088bca3ff1ec44d08012a3fb0ea41d087c3067547ae36191eaa3f71b1419b828ea19318fc35d90c8a3f3136c44fc00b113e234c3e251f78c9a1a6a8fac7b70f661ec434d862f0ee947ce3278412a3e305bc0a251ef80a6208c3edc9010fb547b688281c8a3d71ecc3d887730b321f0a871c82b21c610028f4c5390825479e01b8412a3cb1ec42fa8620a3c7099c0d281fca3c31eb42a485d30c05104e1e28412a39b130c8e651b7a36e05528d6c2050406099c8d651df8f621a728e0c4bd002647041e1842ea3bb0e84305817ca3b718e41fa51d98c061e548d488aea3af2d3c2cf51d58c8206e28e9c63b037147361ef842ea3870f0c25e85e9239a470c31084550abe0fd2359c7b709921aca8e8c1cd03f9473e3db86b2a39b16f42df83f4a397115425351c990be0e5a8e1c4bd238618825a7c4e709d21b0c2d14ad595aa02940518ab095ab2b540508b4ea38f0f0c1f951aba3560e5a8e2c1a5040d470e21184a6a3830f142038012a37f098410547218e4218bc39251bd8d820a328ddc6bd0e3946e63ec88ba91ef1f4c47b51b78c06202c48688b0a36b243441751b3831617340468160a363243445248b78fae22dc30151af8c0e129a8d6c63f0375224645c8890a35721748d4c9171229469e22a859ea34b3d9c2bd8f5ca347)) (q (ReplayFast.packedGroup 6 0x1ecc60486cf069e16ec1d983af0fe6065c10381e9166928be17c81830aaa0462506c023044606da2d9c7b30f621edc60485bb0b662a8c0758bea90c31ed43d985030d721bca3ffc8f90ffd21364308396810b1ec43db8023010a2d1a3e9c6390cf516de3db87b10c9e1a72065c7b70f6a1ec41d983af0c8a19ec31d91d10d3902163d887b7019628f43d98c09138e0ebc1d48085069e0d241a68aa316d62d140ab80eb2366020c5088049008e2f5459a8a2f23c60694516867100722832042c7b10f6a1edc60380cb147a0bfc2aa87b318121e9c3e985bb0b6616dc5518beb012e03ac0428b6b14221b3c3eb87330cb201240238bd5145e2cd23ebc18511fa1f5c4264b6197d603ac5b54b5d8afe2ffa3e9c7b10f6a1edc60380cb147a0bfc2aa818500c61ecc60487a70c3a186430583b507660ebc01a802f006e046406b87fd0ffe28443e887d31016223c43088b3146e2a8c0ab91dd15de2d8430185d90bc6177c5ff8be717ee129c22a810b0872025c0e0846506de0f2c1cb842f04a22f5451c8b5d13fa07f434b863b0cf52d863d887b70c3a0ecc1da80d71422186430584af096e12cc5f38bd5012e129c238842e8197018c3d987b10f6e30243da8c070f4e18741da83b316c203e407f8101005e2cf457781c117ee035c551818105e60dbc2a485df142216ec1a79175019646da5b0c0230f6e1ec45a3c9c700252d0e3d987b10f6e30243da8c070d9a1b3c5f580e516d5214648b8850967b1ecc3d887b718121ed460380df10962fac36687b10f6a1edc60380ff020207043908bf70e0a35a258fc8fd100322e44004b03882e345428f8d0895bf00c40094a37869e05524fec9fd1a0e1074686499d8f6e1ec44ce865b146d26763db87b1133a2f5245ac3b3075e47123eac603019a1f5445a4a95947e22ba548c7ff11f222ca3eac7d50fed28fe48b8812945b00ac8ed48e9920623a246dc31d21a120be0c8819519551f163e2800a8f77064c86f427984f21bf61e188da84f309e43dd8d1113fa186430e842f0f761ed43d983b3075e1bf410382bd0c7e1bdc37a85070d6a20ba4fec41f145920be30586190a8a1ec45e688199a4a353428f8d628f77186430e842f0f6e1ed43d986370d0a19ec506862f240909e641786370c921edc3da867d0cf610541e289fd1a2218dc13c87b50f661eec37a911d0de51eee0ee8279147e0a4415e819507660ea4660801b034220643dd883f04f60c54530c0130422008c1144a3f8d721adc1dd87b50f661bdc2778d4d1ace006c1ed886b0f76226426c856b0af2116c69d49fd99fe1ed43d989fc905f0f1413c882f147e03840094a3f8f6a1ecc07186f68dfb187430c84370f6e1ed43d886fd1aaa301c5ea8a378cc22cd2509c63f037120be1e283b3075e20bc8728206905f187430c843714721bf630e8619086e1ed43d88d551a22107c4ce8bd884f31ec430e861907660ebc00888db105e10dc13c8039040a35546888ce503ce107c58c42798022236c417827910960ecc1d786fd006a081237ec61d0c3210dc3d88a390dfa28dc6aa899d8cba2c62425c7b50f66037c06e86f6905f004446d82790c3a18644178037085d09e613c801111b600343db87b50f66187430c83b3075e212c15e863f0dea06e401b80350c5e0814217867a9097003404b91ff012215463d987b10c3a0ed41d983a901b208a450a910f168d09e600888db001a1b2c04b87b50f62187430c83b507660ebc2a880f101ee00d415e81fd006e00bc08080ff085e035c0e0899d147e2f6413c8bec8aa3004446d800d0aa203bc01a800d0f6e1ed43d9861d0c320ed41d98037005e040407f842f01ae070450986371095284e30c861d085e1b2c3da87b1075e46b451f8bd91672012c5094a3f8c32187421787b70f620bcc51f8a37166a012c5084a3f8f6e1ec43d38bd516322a445e6865d0a92484a2a8c01111b61b2c15e86f101ca00d42a84a378cb63434516c4191a411bf63da86190c3a10bc3d886fc8aa31edc3da861d0c320ecc1d781fd0aa2439c21b4551875e0ecc0fe87b50f62154437ecbd9147e013459c4551875e0ecc0fe8a390f6e1ed434287b10f4e154458c8a91146e0bf432e86fc8aa30ebc1d981fd0f621e9c2a8865b197a33840f08a61145a0bfc9094a398f6e1ec451e8b35009a2f52417c6370f6e1ed43d9899d0cf603ac4174a0d8f6e1ed430e861907660ebc0fe842f0c9619ea46dc51316f52136400811882cb0f7490681a0812f025c42687b102c9025e01a809719821ec41d983af11b527f635d90b6936b213404b87b1076627f450689b5002630dc66083af018a31a401888db83fa33940f08b1e8ff708fc0eb47d98fb21fea426c023075e0ecc04b87b1109a2c7c0fe800d0c3a184c1da83a9045203645a18a0d186e01b40628a9518d2058411f820b027602e2426c0970f6218741da83b30752008c11480d9168628346608c37033201b45b280e7152905964da8012812f1ec43da8be10f6e2f7c04b802502ca2c7c32e884d036e18ec6aa43fb87f6235e8588626909b088c04b484b8cf620be31786f4853f456c4174165812e00943d887b517c21ecc5f181650d9e1b345b28bdd034a03ac04a4165812e009403181970f6a1ec45f087b317c60594506829f152a02542dd834f034a2d9417c87f38306464a14fc097004a) (q (ReplayFast.packedGroup 6 0x10d258fc7b303822db43a78b7095df1d743ab855095db05bc0a54ad38c6218a401383f09183230485d4aa383264542502c2ad21d51bae56a8a048db71b6c375863495432d2c5af8b568867133413880d6886310c430b8432952b0d8c3c74a918976472a544c4c30b7e1882354c7af0d5129663d9830d0dc61d1251ec34f0f0928e6302860908f928de2ac85ef097a1882517c02f017128563018a9502d927262a581188b7300a48e94155830e01bc2dc8154938f023423e49a18d720f2428384ea90270bfc2aa8603152204622a8c813005e1ec43d989a1138e27242a8801293431ecc3d889c900462682508c6bd0ee9271e01587b30f6227244d0c9a1002526d687181c6934300bc409490b847e084a47ac6490fa710943e9484b8ca6212a452cc6d18ca1cac639484b8d7e42f2409c813109600ac2a8c0290c3a1ecc3d88613090215445f1486188e20242425c84b0f661ec44e48b7e9027204c425c037010a1ecc3d887b5181621845ed865b0c3a182c4528c651a42212c69b84a7090a2fa2452c8610195212e3d887b30c3a0ecc1da80d7142a02143da8c0b10c22f6c32d800d1392319442589fd018a19041f88471185d032e3db87b501961a12430c7b70f661ec430e86190c16218450a88a50906101c25384350c8a477c45ac22b10c21edc3da861d0c320ecc1d78435085e18e433e81cd03fa22d447a890b2236031460e490b818a309247ac00d044611c404948b598b2446c62648a58f621edc30e8619006e10d4322869a911f237c3fcc8b90ff121861da861d0766035a42fc25d09720332409c7b30f622724009480f80560fca3fbc6b50fe318dc1c7c6470c6905ae3348634829f061c05185e3019a1fc43fb891711ba204c407816b071e053a425c7b30f62187430c83b3075e081c21a8b3b00962f6a40ac539021d204631e88609017061417f855502322c7c39947d1917220422d9c6b50c6915363248436896718f431a40db81b62a84544813114b1036e06d8ad3024e2eba232c3c5092e117213cc3df090103f61e286b92151036e096812515d9031e0df8ce0812f33846ad82c919f5021607e8085012e036c61c4097812e021430987b30f6a18740638b650ded031e3d887b7018e2a8c13c89c70f7e1edc3d880850c26031c55180eb17d616cc13c87b5180e212c51e82ff0aaa025c07e89c70f4e187430c8481079618f427c83f3114a10d43e8865911ea1cca13cc7b50f66039c07486f681b7025c3d887b70c3a0ecc1da808501b2284407e86130752031c5518161138e18640628c6d01b628f40248bd504f200340158479085e125c22e813d017509e63d887b7138e42e206dc7b10f6e031c55189c701b5025e3d887b70c3a0ecc1da808501b228440638aa3138e025c59a8047147a036e06d8b3d002503f63d887b7018e2a8c3d98c090f6a301c36686cf16c1025e3d887b70c3a0ecc1da808501b2284404b82790f6630243da8c0701fa2dac3678c39018a31b404283a90f621edc4e383b304520bce01490b8812f025c04287b70f62443c5a240fd87660ea48cc40c984fe0cea063c0c70fa2202c17987b10f6e02141d483b301fa08a45a2861d076a01b406441538c820fca07ec0c70fa2202c3d987b10f6e30242dd8183010a1ed4603861d076a0ecc06c8a1101fa2fac23286cf16d628dc0368b45034a054c0728a3882a702143d887b70c3a0ecc1da80d914221ecc60485bb0306031c3e8880b146e01bc4da80fd17d618640a9918488cb1edc3d880c70fa203f45f5890b10161ecc604834f0b761e9c3c1874b0f621edc30e83b3076a021406c8a110f6630241a785bb0306184c3058a3702a201bc09089b50902144c28285a11a9e15f45ff40fd8f621edc30e83b3076a021406c8a11114a202c3d98c090b76060c3da8c070c261b342a68a3709f201bc1e580fc85e71ec43db87b318120d3c2dd80e082a726843d887b70c3a0ecc1da808501b2284406387d1111e202c3d98c09069e16ec0c186130c160bcc1e583df012e01bc2598153183a119409087c3087231042d18b5c85e71ec43db861d07660ed404280d91422031c3e8880b0f6630241a785bb0c26038403780fd890226d2070c18302a9031e3d887b703061ed460387fd018e28f42aa82ff0231031e04287b10f6e18741da83b3018e032606c8a10818f1ec43da87b7180e03f45fb8549116220543d98c090b76060c3d380c707220bcc0e080fb15de177c30180c902d9031e47a87b10f6e031c5b587b5180e03f45fb8549138e1e9c5a180e10e5e1c140e087f381fe004a07ec7b10f6e031c5b588f510be1ecc604834f030602143da8c070f4e18741da83b301fa040c57781c105e60dbc1cb8b4301ca03645f58a110a9a096412a8733166a2d1432c88b4818f20543fe87b10f6e060c04287b5180e18741da83b3145e28f43f985fb0a922fdc07e810315de07041b7816d0132035450887b10f6e1ed460387f30a922fdc2fd87fd145e28f417c885f102a1ecc604834f03061e9c07e810315de07041b78397018e05b23f9c7b10f6a1edc60382f90f66302436787a711ea1ccc5a387f296cb144c2404b478cb21ec43da87b7180e0a440a68085138e18741da83b3075e0364508806f136a2d1c4ce8205040e00d48724b478c3a186421b802b07be03da3f9c6590f621ed43db8c0705f2) (ReplayFast.packedGroup 6 0x1d4459b44ad87660ebc0ff87b507f2147c6a98d4919be32e459981e30cb62c8a17ec3b3075e07fc5938d2119c235241de81930f9d096e1d983af03fe1ed412d84ad0a3e335469082fd196512b61d983af03fe1ed46a48cdf19720bf64ce81e317b9096e3db87b50f661ec45df8bcd178e2f2c5e48b11172a2824256865d05fa096c1b58343030e457a073c63122de2ca40a4814b020a039c0094b2987660ebc0ff87b516522f845a28cd51a4234ac659899d163e078c3808b2c97c322945938d5c96530ecc1d781ff10222ca45a28cd51a4234ac6598b1f17c12d165a28bed8a3e354a594c8a5177e34ac2428d44818f083c10991690666031c13f88110132182c30985a10c621edc3d8861d07660ea435084a708b646cc5f68bf6964f1ed45938bf516512fde318801301fe03ba5a9cadb16a6028450540c7a2d2084c199820f0c8a186430585451542204404c86130b4218c43db87b10c3a0ecc1d486a10906129c22d80c717db022c11440c78c62182c30985a108b62fb41d491b31022026458483b3075e07fc5fb80c715fe2c666908d5d192243cc6a440c793fa1ed43d88bf3133a031c58c4bf787660ea4430822897db187430c842d07be2fb25f9c7030e0e2f22408c65110212fc60ca827c97df0ef41ff4bed8c520ecc1d4912304512fae5938bc90cba2c425f4c3bd0776341a5c4c19102c92dd66668195062a18c431786290f6a1ecc13d82910dea33a486990e5194d20463278810963f2c7c90a8c8c963f15f42bc8c8895df2c7c57787b303822c7c3a88b88810b1edc3d9808517fa1d445d44885993e354c2bd8d44902318bc3d987b110221dd419c87c319c920465ba888510212f9e01681b697c718c43148c0307e12f7e2a88626910b19344424ba780fe08a25b4c7b70f6a1ecc5fe8b2b16d22fec3678d58974b0ef487f909e96871ecc3d88bcd178a1d3c5e54b2f877a452c84f48a58f661ec44528aef174e1d3c5d24885848e2cbc10983330c16083c30c85450f6e1ec432286a1166a120c24e90a1110a34ac66a8d1d190a346c0c9857d00c21a1c8564885896a182c30985a1168622145a28d5b005e35446a1857919da18c4009801517be088c87a8cc516062f860f18b12910b12d43da888519c2337c63e8b270afa2fbc32e8b24968b1ed45a2851f1a9232344ce857f0e022f465958bd10cbe2cb25efcced1a8630f46a881930d0e15e402d90ca97b3337c8798c7c968735b46a98c9f1a8a15ec89a4b2f8c6218bc5978b4309d92d2e852886c96871edc3d886130c16091c3508213093a0ccc2d14b2f8c6200bc00985170f6e1ec4322824716d61a841098483093a0ccc8508b2f1a56335468d8c8503261a1c030857f21592cbe309860b0b4612d45a5888518fa336c34380610afe430a442c193080621e44818885117e2f644ce8b2f0eb2189a597cbd9133a064c31387b30d0e1d345a18b2e97b71a1c3134bd9992234dc34380610afe114a5a5c01519e2327c6a2819300c22dda408c64d18b220446308c730a3e2f6462648a58f661ec45a58ba290232dd45ed8c4d0326316431786290f6a1ecc1da864518ca204419991dd17be0b0413f81e7083a1bd40e388a51056216c467866497bf18bc31884e905162ce60728110902319146328c73189a1ed44088b6516d6079c20e8b3917bb1c0458a4bdb98e63164626851717b30ef40c987b50c8a2dac63281e7083a26d45b2899d0e062c52408c1930c5e084c147822b058220440e448db99ea34741e08d2b11b63212461cd1d078234ac642857d11852f560ca90d0979f120c8b74b2b8f6e1ed45e78bfb0cc22caa57ac7b70f6a2bd25e9c31d19212ef632e8b9a96f700bc5bd47c98c4e002c3e488c4976335b46768d011732326a5d7c2c917330c748774b7587422e641d4824704260cec31883b50c3a0ecc017816f00262dd405c4b998c9a31dc6288c59077a31340c987b30c32182c1d783a105d231cc16481c117322ebc2a28c610a3e2e0c3a8874d21a12ebe3228c59077a064c3db87b10c3a182c5d784a718b61a84343822b23d92ebe0c98c6518b218c4317861d0c322e142cb851708b613ac40881c703ba482457f48119056216c4788829115a21fc6328c73077a10043868417102222925cccc7718a20ea41d0833b188a084c18e8b93845643ba593c7b7164d2e4616f8114971b33ec6908d5b012e445c6a44b5b933a2d7a599c99d0f6e1ed45998751160a2ec43308b9896671edc3da87b316652c9e5938bf5178d26763da87b1010a267459c865f17b12d4632e865f16a52bd65ad8af50cc22d425c2c6310c5e2e062cb84ec96f705bc08a4b798c5e0a3a5bbc3bd0806002c3adc87912061ef22a8c7550eb61542461c8c309b52dd601180d895ff1edc3da8aff17162dd432e8b768f9f1f3c0e44b7199c2025c8778cfa9023204462a4aff8f6e1ed457f8b010cb62bea5b5c64f0c8a2cd25b2c6510c8a12d25acd105038d2d263a88b8296432c84591865b161d2ce63da87b1133a2ce2550c7b50f622a845ac87030e022d225acc7b10f6a2a840e0870516b12d86017816f01812d7e1d783a105d2025c0e04b298cb62ca25aec2c919f12d2e5f8875117e52d1e4638626968b18c431785170a3e13b46984b4383ce34da59ec01301ce050a59dc51708052cce6028b330cc22f4a59ac61d0c32)))) (q (q (ReplayFast.packedGroup 6 0x8ac31887b5075e1174174825b1a42357467d8b5f012e1f3c2428d37095a203e5e98b708f9f2bcc5d2425b902202641d0807f0c9a0ebc22e82e9018e47ac32786450d2e18c43da87b3076a0ea45b58b5b04b62bfc38182c91a0633d42428cf708b212b419d91dd04222ccc5848a0b0cbe1f3c585445d8c8a3554063819300fe193c3228697045618c4317845d066612b4147828d0582072459a882b04b6216c463880f110a04240858b3c901f267485080c723d6064c4088701101e34ac5ed8d1a901f1ed43d9848507f235145cd875117ad117656d85171022026403f8697018e2dac12d864f076a47740c9822b0c6218bc31487b50f662bdc22e84dd0de6203c16081c9105220ac456885b10fe23c48838d27160b1cac386480f8f6a18a430e881101320ed41d980d7133a193c322863115fe1c0c505880f13f92bde06391eb1022064c8508af705820724415885b118e34ec2428bdb1a552bde063861323d6182c2d1899d10221ed457f87031a7612146958c850afe2f4256dc811013201fc34b8b6b133a096c32783b523ba2214380881101321ed41da861d0766035c50583f91a49282e56d80a31415096e3db825b15ee198432e8bc095ef1edc3da8be50cbe2f0a48ac91511092bd628b82c10e4101fe03f864d1ac512b62cb845c80ff191403f8d5516d612b203fc64500fd2bce3808b7c955b088c240407f8c9e084c063881101321edc3d8861d0c160ea41d086a10906129c03f8aad19aa0ef457a833b15e62cec5c24af38c62187440880990c161edc3d886ff0d42129c063821307520e8457a833b0b2e116c6708cd5075e0ba41078879120621045798b3516b62bfc3818af7020e2dd257bc0c70c6218bc275881101322c243da8b53082e14146684af5818e18bc3d987b10b2a1dca579c0c70c6218bc1d483a109da2e142ca833a955b1bfc1d083af05d20c5406391eb23fa165c5c28517166a2d6c5568d2119f60ef420188791206210486e4aad8f6e1ed43d98aff037e0b243818b3716622c4c3a78d0280ff01fc6724aa1877a100c386887d11db234c47649e9832244a203fc07f1aa9241e469890680ff0ed4408809904260ccc8ee80c70f6e1ec4350820f0c6218bc3da861d0c160ecc03f851709da2a445b5899d17c61c0406b89fd16a524563838afe80ff20440c980990c6218bc31487b50f6624545b589e9058209fc08586f5002601fc6018be913fa2d4c3958d2703ce26d203fc3b50c3a0ecc03f80d493d3267440880990f6a0ed430e83b315fe06fc3818aad0142035c4f9491596d622123d3c59b0f85031e3278651018d1e6605280a713d112d639082c121dd031e32680c6895b1ed4256425b8f6e1ed459041698f6a2ef458240e79a562fb46b640c79032191430c860b0a8a031c6708b351651031e30c860b0a8a031c1d083af05d205a407386970c8a096c8fa87b303262cd425a8b5b110a2bcc6ae80971691096e30c860b0a8a031c31787b30f620ecc1d78af50ee60ce42b591fd19aa338466f83bd09b6226c4818879080210541028b2681cf19143db87b115421a846948ced1ab6120c07341698c8a031c1d083af05d21edc3d883a904561a84109848304b60cec57a8b35096a2d6c20d8aff02d21c1c676441b9a42356c28f8d4882d317741ba81210f4e2bfc0df8707181a34a46a887991ada245448e8917117222bc40b8169083615bc0a0841d155115be3da8b2a88371ed43d9874f0ade2c5c59b841b23c1096e063862f0f661ec43b983390ad647f466a825b19d92bd618a86190c1615140638b35096a2214579819519f52bce1d083af05d2186430585450f662d6c4428d5d012e2e343a78b82818f193406344ad95ea2d4457b865b15e5039e0c983bd0f6e1ed45aa8b570806197487640c7818e12b46b68ced032634a41de87b50f6619146ad8b6b096a26745a1822b01ce0b0484f882b10b6231c5a28b330c4e15443a68b050cba2eca5a2cd5b095a35b46a8862f0c521ed43d986130c160ccc13f85a11936079c37a857d16262da2073c4ad1ada354431787b50c26182c073828f198a0ccc0f185a1193615f4595cb1316552d0e3228d5b095a35b46a88811013218c43db87b50f620ed430e86130c16083c10986a10666129c2d091dd1936116c2be8b0916562c4c32e865f16a52c4e596865b16252ca625a888496470ccc1474b1f83ce2bca442c7b5164e2faa12dd13519bd031e063862f0c8a096c073917d0c520ecc1d7820904fe08140da44ad8c5e1ecc3d8912484b719140638811013218c431487b70f621874309860b07660ebc107821322d21a841118333094e168422d8481005a096c13f911484b7031c073c62f22d9031e30c860b0a8a18bc31487b50f66184c1d983af018e08ac322869703fe039c1088335066616848b784ad058209fc5b586f504b62d1466a8d211a5632cc6938b1f03c61cac596425b902222145938d2119c2096c69b48858c16184c2d08b43110a2f12256c3b5102202648ee860b0c8a18642a286310c5e18a4088811516d60a2c00680e507e627f440c82fd8f6a1ec45b98bf31799096e2428ba481cf0ecc1d788110132031c32281ff0d2e08ac30c860b0a8a18c431787b50f66184c10491f516f20b045b5828d01ce15ac2ce84591612096c17e84ad19aa34846958cb3133a078c3808b050f9f) (q (ReplayFast.packedGroup 6 0x1ec43db869b09061a74115861d0c16091c25380850666084406586c701d60b0440c8ba481d71864305807f0f621edc34d84830d3a08ac30e8247094e021450583330422032c36385450c560a1c59a80eb02d234646b68d5d01ce105c17e41698f6201fc3db869b0d3a091c30e860b094e02141998211090608ac065862b0d8e0a1c59a80eb0f9e064c12d841b16060ffc43c887f120622b445f8829038a07745998bdf02d103ae30e860b094e0f1c60183f307e22a44075814884b71864305807f0f621edc34d84830d3a08ac30e8247094e0214199821101961b1c2a287cf0326100c43f88ad1052096c0ee81c484b7187430c8d55086a2212065c21503260f1c03f8635051e0a3416082910362032c6908cb303c607248a3819c81970a3c16083c7174a2cbc28b8b81083a106a042c61d0f6201fc3db869b0c161a7412384a7078e08ac24190a30f6a1ecc30983a90742032c04283b5176e1fdc2b78ccd18fa337c674819504b61af419d8cf10b42117212dc07f04b515be3da87b30c26182c0c987c323fa16841f08d2b19ea32146938d1d08bb0c742be8bab22262eb21f0c07f223618ac27043b5810a032c03f87b10f6e1a74123861d0d36182c25383c70456120c85187b5076a313466a8ccd18fa0ef40ca805d018e19ec20a83ff10f221ec48188eb0f7a1fbc00580ad002a004c03f88b4876b0214065807f0f621edc34e822b0d36120c1f0911b0c560ed21f0c7c308b90ed603f90a3010a18743d887b70d36182c34e8247094e0f1c12dc635018f18ec31c83e0810b032c30e87b100fe1edc34d860b0d3a091c25390a30f6a1ecc1da8bb704b6333466f8195010a1af438f871d0ee61dd416085170ad60c5487e408580fe2edc666819519be31f467083c70f6a1ecc30e86190c26182c1d483a1067633c42d0831d0afa116c0428bab175a196c8898b9719d210b406383df0d6a1bca12dc0cb00fe0ed45db87b50f62184c30581930f8647f42d0825b1a561d4c4618af511b5096e3e1807f0f621edc34e80cb076a1a6c11584830f6a096c28b872105822cbc20e8d5d19f62e64648425b8f6201fc3db869b09061a7411583b5176e1f0c0c987cf080621e443f8903115a226c41481c503ce35246ae825b1921138603f87b50f621c7c38e82c10a2e2e921dac07f21463394065807f0f621edc34e822b0f860ed422ecd291a5633d45d78c84876b01fc85187b10f6e1a7411580cb0f86203c22e807f21461ec43db869d0456032c3e1856f0c3a1a6c3058247094e47f410883a1075e0ba41da91dd0c32184c1d983a902ca145c4088161044613840ff8682902347f43e187b50f6620440e0870116de2afc5c78a750ea2049464f4811a3fa1ed43d882c90e0e1c1463f8aa5176a049457844e18c560f1c309860b08e2448c22d84e10b41117603f90a30f621edc34e822b01961f0c22e880f97621bc603f90a314ed117603f861d0f621edc34d860b0d3a091c25383c70c6a428c11580cb0f8615bc8fe821107420ebc174861902ca145c22e864103521a0a22ec61d0c320ecc1d781ff08ba1a0e21689148adf35744078cfa88bb0f1c309860b07660ea4114847108b645142d0416580fe1ec43db869d04561a6c24190a314ee2e92065c0cb0d8e18743d8807f0f6e1a6c305869d048e129c1e3863502ca18e4851863b07c301fc3db87b50c3a18641d983af03fa10bc341416580fe428c672861d0f6201fc3db869b0c161a7412384a7078e032c363863502ca0f8422e86f1055a190a22ecd25032601fc3d887b70d3a08ac06586c705160b040e48829115a21fc34d83e117d2120c4fe83fe87c3032c282816580fe1ec43db869d048e187434d860b094e0f1c851822b01961b1c31a816509d2145c1f0845d055a0ac4321445d80fe1ec43db869d0d3608ac241828b05822e9469243e18056187430c843507dd0596363861d0c16129c1e3848308be2a4427684eb0a2e13bc1f38be902ca33546708cd10806105c43b90bf07a905965f484ef0a2e064c0b2828b0582042c0e48ba5002620a46838015115a21cc1ee416583262fa42778291055a27f41f083fd1a4232cc68381e3004205921f0c19310ee21fc48088ad10d620a41ea8caf0389032e03f87b50f62032c36082e10e3d032e30e87b100fe1edc34d860b0d3a091c25383c70c26282c2d0845b076a477485187b50c320ecc1d783a90a8a117406583e103fa18ec33d8635085e4734140847102c243aa1f0c07f0f6e1ed430e86190d0619f431c842e819701fc3db87b5076a187430c861307660ebc1d48115019610bc8e683e108e219f40b08a0503f9117603f90a30f621edc34d84830d3a091c505861d0c16129c1e386130b42116c22e8d511ada326c2be8d5b19da187430c83b3075e081421a81e70add117630c860b0a8a2b6c22e881119a91176160860b0c2616843e7822b00fe0ecc1d7819303922c64414882b115a216c43f88a1118e11740738af30c6a08144ce4af38f9e0a143a98626933b1ed43d980c70c4e26743a687590e02300256dc61d0c320ecc1d78205086a2c6448ac9151339282e3d987b1224d20465ec8cf08f9f0ef41e08d1c88bb100c68e8d2b190a096e2be84da818f187430c83e1085901fe5b2865100fd025e28b811480ff33943268d63018e47ac40883a100fe193c32686450d2e) (ReplayFast.packedGroup 6 0x1adc8ab48c5878a1efa461c57b09b522fe242840290271c3c26d87930ad61dea0a7c4af029d06160c2881291770f245a748b98306458a45ac1932231202e3d6880a915b06144e448978f5628f2434c309230d1ed63da919687ab0eec1ea43dd87760f72399c7ad0e651cc63d6873082a3060c0a847958f521e523cbc7a90f2d0f5e1dd83d687b70eec1ed43d987760f62397c7ad0e5d067e0c8819e87fb0ef41fe4401877a10020cdc1910335068e0c881a2834306440d0419d83220672066c187019904660c281188f071eac3c147858f561e12227c3bf089d11461df8450889b0efc2264453877e114a353c7af0d4d21664348858906721a4419485b9172225a40bc8b9102d002e42d800a9093216c424480990b620223f5c85b0fd51f8642d87e08fd322b43f447df915a1f7a41dc8dd107520c646e8830915323e4454485391f2214a42bc90d10ad201e46988068fcf23ac3f348b39206232a3eec9030fb922c648088e2915f2404464468991a21a22313c8c50c4d180e45d8602914b22cc30148659162180a431c8af0c050e5e43283968f9b218c1cb400b8f9a002a3dec7bd0015135e1e084d689b70f0426d48a1878643d2442c19521a509ee0ca827a838f064c0e341c38326070a0e2c1930389100e1de840282db06040b6487f8bd22a4243cc7b315292186013886082a700b40a9485f830e217a234c3c308d121ce01b91e890d70f0c51648678abe473242ec30923c520d60129158905b0f0c8ce482b8f66460a412c029230103660c780d881a7063c06940d1831e034206bc18f01ad0fc61e183f081ab063c06a41618316058222cc3c708b10fbe1e183ee87eb0f0c1fa44e9879213a2273c3c909cd13961e484e487db0f0c1f64411878a1042206c3c50819103e1e2840e89d70f242754457878e115a22dc3c708b51e463d987908e931ed43a447478f6a1d1a3a2c7b50e891d0e3da87428e831ed43a0417d831205f23d2c7b10f491e3e3d9878e8f1b1ecc3c6478b8f661e2a219c18f086516de2db807a90330d7c8d948118ca2428a407c8f910591fbe1cb86032372219a3f2c15702911f3e42e83968f4f0e5c43488668eb705bc05d47538c9e128c01984128e4b064c87c44d3877a147c26946f18456084a2b7c3bd0add1a0e48b88348c3342bc40d456f832626d22a8c229041d09f60ca82c104f913b618a821504211386199821289b3065487e44d38af244ca25ac3c909d9117601a8b908837002c3ad81c087ff08fc01881da87e70f1c31a43e1847e00c431a828503b50ed619c821285fb429484f425b83ce2c520e4c2c1051505a60178165802a004a075c3390f661ec450840c7879218d203dc07f2146339403f87b10f6e1a7434d80c701d6120c115807b07c23492075c07f176d01ee03d807f21463392073d0af108101ee03d8d2481970ccc042c6c105c20a3a03dc61d0f6201fc3db869b0c161a7412384a7010a096c0c987cf018e0f1c115848309c218ac35a86c10196240c3f288411136039c63b8d531a0635ac075821100f615ac54884d909de13d42348d1880f708541e3845b0292117c0a6808d1882015c062807a81d70ecc1d783a907420c54104827b21a60a448848cc881cf1ec403f87b70d36120c34e822b018e1f3c0658903117e226c42084e10d82064c0738cff0c4e1f3c063807f0f621ed42a887530ad6353413e84db0582145c39240e780fe031c3d887b70d36120c34e822b09c21b043e781930f6a0c5467f8d5503ce071441488ad10fe100c28b84b481971ed43d88879104a100c57a909e818f01fc8518ce5010a18743d8807f0f6e1a6c305869d048e129c115848321460ebc1d0819301960ba412d80e701d601fc063911a81cf18743d8807f0f6e1a6c305869d048e129c042825b21460e841d780cb05d2064c11580e701d734a46958cf505920724415882510b6240c463884101d6165c577831521dd03ae0c987cf17be4372073c61d0f6201fc3db869b0c161a7412384a7010a032c1e380eb0c56059428b8b8100fe1ec43db869d048e032c30e869b0c16129c042825b02ca0ef40c9848302d2106c073855111ae07020b4c7b100fe1edc34e80cb045605a468086f121dd07061de913682d303ac3d8807f0f6e1a6c34e90a307420ebc06582e90456120c1d98165083605a4597841516062bfc32081fe81d718743d8807f0f6e1a6c305869d048e129c1e3808504b603ac2cb86350d72428c1d083af01960ba411584830382340c6b68d5d1ad60b243958b2f17160bf20e0c07f214605946b183a1075e0ba43da87b314ee07043808b870e9e2e3a17ec7b507660ebc1028b0084b71ecc3d883390f4e1dda0b4c51f16b903ae065881902c9032e03f87b10f6e1a741238193010a187434d860b094e0f1c115848321461ed430c8a0b0666084406580c70cfa18d488d81dd0d761b1c6948d2b1a4e34743e78545038a20a44158825115a216c48188a111e2206c0758287058220643d988a50e1a15ac26986d10d9a2d9a075c1dd042a0a440d2819d1965032e30e87b100fe1edc34d860b0d3a091c25380850666084450581930456120c85187b50f66032c35d86c70f9e03ac6948d211a56349c395816905820724415885b118e23c4313870b0aa21d345d941699a4234a430c860b0a8a0ecc1d78287166a481c48a40eb80fe))) (q (ReplayFast.packedGroup 6 0x2f3a5cec45f16b3120c22c4b09878e1efa56ec31504252a4e1e390e494ef184c575407f824e2a1a03dc07f00f5298602b87ca91cb482c4724a0b80420f6c425d20d034101fe64d807e902307740dc47c38bca0ddc8ec45b78b6e0f723d8d1a90f2d0ece5498add024a2e721d4c599028903ae19c821080ff2044075807f1ace01ec1e28cf707660ea467287c3067229822dbc19124010bf60c98b5881d701ec1e28cf721c901fe69d868700f60f141df80eb00fe1ec442588110b6e3394115863503261b1c8a78a7705f9236611587b783ce07123d8c7b100f60f1467b8b7e8f6334ec34388d9186e016c1df807f0f6e1ec44088ce50d36064c8a148d99a7615e46a6482f882a2fba3d9d20b07b518762a182e88c272eb40928a9e8c171aec31a40eb9a1a03ac69d43af8a7212d2075ccf7161203aa1d0c7ed015903ae3d8862b0f6618743ba83390c261ec43d9862b0ee63434305859f0f6e01fc34e869b075e0e844088247141603ac0be82e922811876686861d0c2611f4305882f0b46236461b8c951ace016c343857f135e32e246cc3bf1ace344434386410c72304a417c8d9105e359c68886390d0e0efc609ccc11aaa1edc3d8807f0d3a08ac4088ce503c62a8a417c8d91ace1a1c1d483b304521edc3d8807f0d3a3514123882f00be304a6a2c3a9076608a402d882f8f6201fc3db869b09060844199882f089d23663208d111022359c3d8807f0f6e1a6c2418687186e23646724d43835e004a688cd1108c230da69bc2df021934c686b81a09a5715ec89048f780420f62452c8f7114934a620a83da9a4f13d41ed4d25a1b63486867909a9a3b18b40094d1b8046346631687be9a2b0f6c9068c769a1b326c03d4d098456083a683c02302ae03da681c03503ad3406199814a99ff165c22d4cfb88e2116267cc50709d133de01b807a99eb145c1fe4bb58d8e2ed21fdc70107f533c601c841099db1b0c31a4ce9878a18d2670c51709b5337e01b840e974b0b245d24cdb80420f7266ac02b217133460f181c4972300845c84ccd90e215e4885912081d701ec42586130c161674075859e9993120c5d24c7398e609ea662d147038932f689c88ce99730efc8634cb390922212657c2c105220a2a5ebc1dd17ad32ae0c880211919329e57f840296532ca48b74c9f8e561c2264dc07f0f6e1ec424a869a992f241c3b24c9180ba1f2a646d20107b532269088864990b06543134c7f8af2136a46cc193077e236263ec16101dd2afe02b8abe98ef00840cf499d80ae2672639d0fb224131b640d8c69a14a071a632c8b30cc931863f0888098b7007c62cc41707b2315690b8bee98a3097425c88df0d4d31360b0835b01e931162de85a29883084c22c80b7185530f685c817c98731b148be4c2f805a0fc2615c38702f93096361859909d5307601481b6981b030405d8c0b84c60362604c7290e19301e28f840281cf039c84d4c0585820762601c6790df1300616481c697ff1b0c8ae4bfd8a2e2fee27784e897ef191431a44e58a2e13bc2724bf58b322dd25f9c4bf239d2fb62fb817c97d742940e24be98792004a5f2c35904be0eda5f1c64f081d2e6e3bd87750b822e6a5f0cc2b18520eda5efcc8d19160eda5eec72b0cc92f6e164909a8dab1cac36a4bd9898a473a5ebc2910371230616481c703ba23040dc4bd38a3e10025e8d1ab0f2d2f364438450979713bc5e4c56b22412f1e28b84d6978b135c5e1c4150a2e10425e0c2e902192ef628b8402976f00e40198e3e976b14142744bb3873a081a5d8c53910e6104425e841116ea109c5c04baf8ef61dcc1ab879097370d743c84b99860e1d125cac6c309d12e461ec920d033d234624288d117dd2e3e28b8400971b079c0e34b8b8c7210941f84b878a0213aa46ec41511b92e16282882c97070c443a24b818b0616343104b7da1ae28b25bcc50309d12dd636184b49207228c48140cf819e023a5b7c64b16dd2dce89683d896e312148a4840296df07dc5b5c2d703b12b6e01c8ada91830a4484d444f889e221c4604b6989de11a25b3c45322ee44825b2d14908012d7e8678bf096bb1e4c3874b5b8d6e18dc31a4b5789de4482441c88307b12d56210840e96a31924212840e969f00ac1f74a2d83c228b25a4c4bb07e12cc63248b30968b00643e54b43902e0e5a59dc41516752cf64768812967713bc4164b378d8a2c9a59ac2c9213d2cce01583f09663109420848d791ae1002597c45f09de0fd2595c55b0e892ca62b584da964f0f0c31c86349643220c2274b198532426a58bc41509de471a589c70d0cc2071a585c41708012c263168b7e8daf1cac36b48db91b6189a581c3f107ea10542778b0188022bfe89884d695ef006c3e54af5908e426a579c16f145d234e32088d295e3131c06b4aef857206ea56dc3c516fd2afe0628078954b0a4437c4a958832100253ac4bf14e92a463c986a291bb23742074a7584de473a51ec1e9145b00640cf4a118a2e120c2094a0584a621324fec3610f21272626b90fb213526d611586a50d3d267606280170f821f9c03c49178532426c48ad0d9034524361e184b38d6e12ca481c4f509ad240645b891c91f319041fa48eb82ae0252471c641005a0fd2355c037078a1aaa46ec483089d236e88884d691a700b40dd48d1889e232e20a845f07e123268bb8450918f) (q (ReplayFast.packedGroup 6 0x482c4665153a3420a72856c49708b1350e32b8039215a104c2ac843696d7097c1db4a75893a11624b6c55b0e8124ae3ed805285c700d417181da8997132c06b482582ae050a0d3d153006a454c49581a700e6477441291531256069c4b6807323ba18a45b54993844608424bac437082125b68a9896d047a08dc495807303e6072c6a183b68bf300d40ec438b871617e40be496d834e084a4a0c4ef01e924ce2e0878e88ff130406c41a7a2a624ac03981a7046e08f4104847f076e350c1a881cb22852496261919f090111fe495915303e611fc15981b2834f454c01a892b22a624940d3820e83a3194453a41a7a2a624ac0398221043a0edc1bc81a7006a074a0d3c92b22a6069c8f4863103a2004a496c93312ea25b44964933932624cc0538940932702844b68992a3d3454c039892b044208741db837923c700d40ed51e182c203ca8efc78f0df547761088213044208748edc23d076d458e1119162a39712fc8e551d9860e0eda8e9d20b22b1474631d91cd8c8e463a8e5c6911246473a8b1c20f042233dc8b1519d8b96467206ac263016603528e2c41707b1470e3a8875d138146e620c8beea36f17ac3b787a4a3670e241bf8212a35b15942b08152a32b0e048ca51ab8eee468e3bd86b70f2145b6016864122d946766aa91250f1d466647c8458a32f1a6c132c6a304ca473a8c9c3c7002523e6016864111f2116c617855f0bd216f425e8620a30f11648b7840f0826437e2f390dea30b11841ec496d814a028c4b65163804a088c506915722c606ea5b3c57916cd32266448782a30715e48905181801a45b6108820f036e06ec8ad835122d9458e1a89162a2f7193c34f4b21800e000c312846116420f728bbc339029145d6108820f22db0dec8b1c261076d456e0dd8309036d456620f83d8a2af088c0128a0d061206ea8a9c19503263e0a6a1c92b0442350c23f8aeea15b00e485651518fba014a8a5c0c500a545162b28748849300c4328824903b5450688c80529a8724ac8a091450c5207643168d4292d73f4c20c8fc6929f26444b5806d129d451649582210c760e8c1d2821106a208148a1c02903654506495863b07460e94006822121f208441a881b3039a081289bc5c50c4144ce2a18112a25300e4209512784420842578caf1011d44961ab821088ff00a4495447b88fe184423d4af195e2025288dc71f0e4e156c3a451198fc221d288bc41907b14456188866f040d438e01c8657082614fc8715113861e0432887c72b220b42c433250d38af2434a881c41707b5332e11f80310ca2332c48550ff8c962d6a87cc21306a6083a87ac23704d6083a876c241041d439e19381590285438e8b7803908b242b486fc5591511434e22990a9a2ee136a194c329042135260118cc09a6f11bc21186209953195c01c8ca89997075c65fc20f06f20c0c4984ca983ae0c0c1098379126f24dc109496384821944854837d041e00d40ed81d705ae24c249fc23d041524ee1128210926f083c498c26706a60eda495c19503223cba494c303076d07d60fa864b0d0124960f988250c52075a491c21d041d24860188930909f06240c68d3680e706240c68191032601cc4278ca9194642f40068d36915b06240c583330285213e039818b031a00a40784079831e0624498407380e60f0c03c846321ca06540c98035199501e6039802b0786004c0c88193006a328a039c19100e632fc0c7818b032a118c41a8c1e80e7065403c807319fa118e014818b031a45ea0a8d0c907b901e6031818f0316187c30a83c71242248c23c806f124901ce49d8073032232b410a84ef00f2258c654860d031e06240c58615031a06440ca893f125a24ac494846108c632d422d911d126a0d1c17b829b109e20043e888ad02a2250c090812509ba24dc4c5c3350b4124ee0c88cad0326328c30d818f0c3e00c401c8c47196210bc20c80c5127501e60c88cad0326328c003800308be0f7443787e700f2258c01880c5188d258e0c881931946063c0c480c5188e24c611f80b880e7018c498807292b3194c6a449318c2a187c2404073831e062c039898b126201bc4ac4073831e258c039806d127d258e0c7818b12c601c449550d189de432e01180f0a193447c8904b7d83c207145be8822a18f07840e24ca9832a064465450c3805603c285ec18b031a03c285dc6c709d142de20b866317de42c68a488cca15b195c20750a98482084a311c6250c46005c3de50a78aae428e2f78620a14319343cd871c94eb1a743518a7503ad35b60068015215e1f74852840100aa071c28b81170582044a6b5c6870afe114a5d3c269174d35a61df90ac8e0b429485784010e0a071a68ac0211a29359e362828a9ac70364131820e9ac3156c3a34d5d8c8a2d6a6adc53b0d7e13a23dac3110f6935668da821a9aab0d843c74a6394c601bc03989f494c7298c03889de9aa709c406c4d5183ce199465e81c682d719c40b54667a39e1e3c3338d4f96b61e426a6c02301dd352601b8543082535162b487488dbb1b7431a4d3b88561a02688c59508b5343635e917299ef083c1bd821099cb16fc2e284ea998302540488be584d2035a03dc07b17c92ec603d8bb0970301ec5c04a8980f62a2251bc07b146d326e03d91c290d301ec434462180f618821dbc07b076d325628f83fc986f433c4424c138ad6) (ReplayFast.packedGroup 6 0x1e92915c30d0dd21d22914c26901b1489e2b185148a1f017400545098a12143c3105225848e084a911d1f321be2f8a910c1930015487e20884bd0825487622d9213897645ba8fbc5bf08f9451e459881aa28319042828468a22f006c88b513f911a114a494c33300520ab4143828d0c56138410881b904be0e0411089289087210c44e827b227e448288ec333042112b61e384aca21b090c11c83b6a1df1bcc18686faa14f0a34180828e88af11c422b454d8c0e1824209854d0819313e0d18c3389da09ea47cc45511f1307e25d86c319ca1b0c5ba90a709d528d61ec843d17dd1e4e27d882c8cff13f429484e682a70f0c0a945b7877616da26cc647164d02d61e0910c8013192421286390cfd001e00386150c1a0024267859f0b3a062c0c483390285001e004818f0312062c0c6856b1866115405a800709de1e4c60f805709b228d486588ad189e03bc1488143062a31ca26ccc330ad600240c5818f08aa1e4c0068a3509b1307e277848321de06240c685170a3e044461d82c105ce0b8460d8c1f2242226c45190a5143b212465944d98312062c0c690cb115a050c50e831509b1001e0038a35816a30cc2418009031206342b590d1001a28d2003cc3308aa063c0c58793000d43f60c4818d001a043a877c40322621352868c3c7217128d660c87c6800f30cc05a8483001215ac0c4818d000e0b0408887658a2e1f1a003d0cb031606240a18315115a28740c6800721fa145c087800d01e102d600480b50eca33cc86588ad143a28d401c8189031606342b58143062a434407984ef2242228c424921b17e14346865818b0312050c18a88ad143a0634148827b108e444460c84da99e7063c0c489208ecb30cc22a8764816b02d46198455215a1d9486588ad0c3902d661984550eca334c619818f0312062c51a8c2300b2320c4568cf302860c545178189031a08ac05a921b21dd18761d68189073e063401b810d0c3a043a865d0cb00ae017460a50cb982201646214c3393f230ca69cc79b23ed30ce6198c669967427c5f88c6b84562b72619cc6b031e062c4308057186531ae68784590c2a187c240845f031606340008c6b21a20f72635c871221600242b5912109de062c0c690ca985b0c5413d4b9183d22e42610c65104821a7a60cc517021d2d7e0868111006e151226cc10d021e0b0428b84d895b70afc0794abb8312063401a82e7021928d6611805718ad287660f8057189d281e20a81dd0d0127e60c7818913f127ee30f8615164e1202004c009146a00244fd805900ae28724fdca070012304402e89fa956310746a34a6b908a2fba51ac18f0312091c24e80be944b063c0c48033092e02ea50ecc5d0b2e310a484c18b031a2422503cd4b140e002450e805d18cd28762cb8c92940f00240c781890eca11544fc49ffa28e067a4fdc3ad074e0ec41cf8be10b2e305248ac4191905242614880ee8ecb063c0c587928753245413d400993f606240c587651a72016c030805f1886304462e83a918ea050c4568687062a313c56d800918911e4e01180908ecb27ec306861f094e34e40c781890316187c1d8839f0ad6016c030805f1886304462e83a9106a0f2463a8c47028622b43438315189e0024624865104821a8c34f8793236e473c3b287f7121232cc63540098312063400490f717aa31bc160853b022127ee0c78189048e28ba4fcc02f017520560c4818d102927d6008864d0d7e18d204dc0230135213608c87ff1099277e1a78782901b18dc0ccc7350d01038635d828a81730284623409b831e062404d89e714d6487455d8a1d008e2aa40e58ab1001a02e4608809d0056308400a83ad074e0ec41cf802918320eec039818b031a066204dca1d005630844ef8a6b24420384023839f07620eb41d3802918320eec00a80730316063404d8199968a002c40f8875242503864ef921d00522874007800d002a063c4fd89ff033227e488e8a070b6a153c070827f183d03861cf83b1075a0e9c60c8277108220fc3ee90d700a6068c17d834b01c220343ff8118833329ac0158c210052003400a818b031a0a4407984ef033245041ed4199873e0ec41d683a71832063c0ee81e9185a192c0eb8199041227d250ec18d031628740c48a252442487490f8c1f146a15ac006810f0a2e13646148539184610045af887ca44306240c58315024a050c60a521f94d60034427521d801a06240c6921a8137026c608800d00f1485627780f294d700ac610800d002a0eb40c78189074e0ec41cf818d183629740148c1903c227bc5548a6b242a070c90dc2c1021948560c5818d1052208c90590d724270f6c0d084ef052203ca535c00d031e06245354a35831a0624512818b028a28d40938c1494d708ac05080b9182129761d683b12429277e1d6818f03160ec40c689df143a011c52e8a6b2426072c90ac02903f9484e0c68189001a0432535c18b031229240c789df001a02e453580a11821035626080d4a41f0c2418081d8a33f107c39583db233e1992906c2ad0b712bbe1108aeea41315f426d5207890a2dda902c25d09721aa2901c5590a8947fe050837302d947f61818261039608128fac6c723ea0a3c8f6c37d02fa14d48f651f58d8e0e0c084817d23db17b425a51eb8afa44828f4c47115a547761e38b7ea343157c2ab8410a23f135c88f83daa33f))))) (q (q (q (ReplayFast.packedGroup 6 0xe9c30a833f02520e4417882ff05ee2af45748ab7246e2b9c25c857701b6178437f871715ca17743ca891d116e2294334c6e30f2117860c48125031e27ac1a0861b075a29643a38b99114a2bac32c86cb0f06243c3c392048aef186c30683ad073e1c543a3922d173104a61198125031225f4167818b02520d9c1b2836b15662af406d81cb072a0ecc1ebc60d075a0e7c3d282e90d8a1de21d9c79b1ac90e561d386150f1e1e442b98850825308cc092833f031e06244f582cf02fe062c1d386150252094412e8ab315ce0da4348868f15b22b8406d91ab096e17843c78797114a240218bc78315d504a6119812503120c5c55b8751031e27ac0bf833f06820e5c02487d10f4e229c489897b025201cc1d38615072a1e4436586ef15c616d40aac15509f200ec5b94395846604941678189114a225c57543698c3e0ec433b91ce867f06243d787ad15ce48dc5744317831208cc092818f13d625f43a883a70c3e18541d8804915b20c5c3d787ab15ce199c575431784660624092897b00e61d440c789eb025200ec005887500922b64148897d06820b3c30d817f0316187c30a83970fa205541d9831715c60f5c1ef8d17086e19c4334863516b61b0c28a43178316063490a423383160e9c30a818d062e2a7c3c882330dc61b8407942338c2a0e9c0c58317153e1e3c3c886b7031229441b4818f13c2259c3a8861f07622a742bb91cf15361e04119833f067a299453786ed0c6a0e541d683b1034a07fc0e782128467062c0c789e104ba155417f87ad0d960624528817f0f4e1f3c47f86830e66196c32e8a8f14be23cc11980a1014629b434c8a96846706240c58a5112ce05fc53b823314e6214453648f383160624528861b0c3e178c2ef8a9715322386202843490a30eb41d886950396231c0ff478183160c5c54f8615074e1dfe8d1878e8e9f1adc3bd4577831618541d3878f0f221adc4b3877b0ae718341cf87f724590c5e0c4818b14a20da40c789e10ea21df41a18317153a15cc3bb85770cb21d3c128825d14da1a3c54d474f8efa1ddc17f87ab0316063c4f0818914a205fc3d387cf11c21a0c4d2915f15361a343478a9714da028c119457785fe1eac0c5818f13c205fc30f83b1239e2a6c12e83971002155417f81188ae70b3c6b243178efa0b3c18b83fb8eee35921cac04714bd0c5e3be861b0c1a0eb41cf83170f4a1d1435b8778862f06240c68316859f18340c4839f031a1d2c1fd87a5059e0c5e38a871302210b3e1fd8615074e1d2c3c7818903160b3c18b8131025a1d5c52b43178e9618341cf87a50dfe063c0c58719062e15cc1ca812713ba12e42578a830d1a29ea2b9c3930aaa0bfc30a83a70e961e3c03f87ab0aee15cc0c7817f0316187c1d8874f116e196447e91cf0e5e1e043f78701024e277412e8a828e03063c0c489e504ba2b3218bc74b072618341cf87a50dfe1c0418b47198312062c5678127150901fe0c4818b00fd1c060c7818b072a049c1b989dd14d212e43478a82872b063c0c489e5097212bc566868d15890e4e0c4818b031a286c0938a22862f0e4c1ca85770ae606240bf818b0c3e0ec42aa874f116e196446f91cf0d4e2b340938a82859f1d2c30a83a70f1e063c30f83b1031a0b3c8e7877f062e28045188bab17520bfc2aa831b84ba12e4380880302310c5e0c7818902fe0c5c18d8751024a2ba457589eb0e322b9a3bfc18f02fe062c0c68a81153e2a744f08a1f15360c5c18d87198f560bfc12e84b90f4e1c0647086a6859f1d2c306839f07f61e9437f8615074e1e3c0c4818b0cb21c0418e831706361dfc1678a9d024a2ba2167c7510dfe063c0bf818b0f5a0bfc2aa873111e623ec47f88510f0e1e9c513874f174604942f185df13c22a5c54c82cf04a21a6438c8a669747063c0c489eb240a0944573868f1565289e0c78189134a04944f59205095e2b9c3468ae0934b063c0c589e1240a12bc54d868d152d1dfe30a83a70e961e3c0c4818b114a259c54f877f0fee357a452c1250b762baa3a8c189031606345138125143d1d3e3d682ff0aaa22943984701831e06240bf818b031a2b2c5008bad150228c45d587ab0b760bfc2aa873111f623f43c3920517521a345cf85e3095e22da1fdc615074e1d2c3c7818f0312062c30f83b1031a036c3a8874f140228c41fd825d04b22ea458391cf0cee01245cb43fb83162a0430a83a70e961e3c5d685bb069e062456585e506ee0634518818f14021ea40bf861f076248e41cb87a7123e459437f923b1752473c1fd8bab0ce62e5c25b85530fdd0fee0c58a810c2a0e9c3a5878f175a16ec3a68189159617940c68a31031e28044d287a900e605fc3808555174622dc25b84af172e0fec5cf84051a4548ee0bf87a711c20634518818f1402186c1d684b9240a1fbc32c85550e8e2eaa91cc189159617941bb818d1462063c50087a90c360eb40bf82fb05e20bfc17b8b0716da2eac5b19237175212e491c874724561bfc38b8ba122ca2e8c2a38900a473196433c86a9172e237c2a988b6a46f187c1d88675239d2d0e51f816c94ef0bc45a1816c8ea306240c5875d0ea229da3a7c18903161d3c03fc07f15a1304e910888117dd21c64368871215e442c5f78c13224148d612f8228a4670c8c1084975a43e25d246bc3bd082e235a918c13d245f170c0b0522d9aba) (q (ReplayFast.packedGroup 6 0x185421b890d0f22295c2d6834310ca48443c2403b8316063c0c489d9031a285c4aa80730c360eb4322864f0ca2193434a86930e8e290c05f8a4b14aa02946378c5718c6312432d865d0e0a00ec3de4185831606244ab818d142e152c2aa8a4f072229520aac18b025201fc09681310312175452585d701b6255c1d386150d2605541a1833d14ae29143c886ed0db9055603f8129026204b40c4818b0bae036c2ea8a4b0d32290c1b3818d142e255c2e98a4f0722295417f818f13b204bc52984b904ba186c0bf861f22be196432d88e1149104be094807f026204b40c4818b031e27640c68a17025e0124524412f8312062c0c789d9031a285c1b48047148101fe09482cf031e06240bf818b074e187c30a83b1072604bc4b88a4713ca0c5c0aa871905fe06142fe84b9095e12dc5668ac515821a34348866701b62abc03f837504a20d3c5e8418582520e4c0c4812f031e27940c280491582011c1b48aa6830b06240c7812f13ca04a41c9818b148e055438c8555062e16bc0bf818501b6175c56688b718a1061618b81290726055438c85550312062c0978a470b5e05fc17d86030fb222dc47e82ff031e27944b8861f07620d1c562833f239e1a3c32c8185155e1ccc03f8251014a1b3402480cd158e09e4560433f831204bc18b81290726055438c85550316291c2d7817f05f622dc46f833e868f0c5c094839302aa1c642aa8189031604bc52385af02fe0bec45b88df0d1a0cfe56687010d4d0bee0948189025e175456286990425055618b8189025e25c4094818b067e0bec0aa85d30bae2b241c880da862f0624097897103160e9c30f861507621ebc3d487ab159a036c56891cf0ae61e4217dc189025e062c523897102520e4c30d83ad0a9e152c2a98ac715922b041c880db062e1c0413c82fb0e8e1d2491587170dc22ad455c807f06920bdc1b888b885f706240c789e50cf20bea13cc189031e27940c58a470c3e1854031806f04f22b0a18bc61f07620c5a19fc189031e279430f83b1097212dc5668ac1062f19cc8e74155825206240c5812f148e16bc0bf88b710ca24448b091b1025206240c5812f148e04ac2d78393059e0e9c30a81550d961e4444b807e85f7011c55341558312063c4f2818b148e25bc03983a70c2a277c56887910dc21b8c5638ab5068e01240aa412f825e18541d3877f025e0b3c1fd4167874e18548d5412f831e062c094812713ba06240978a830d1e1a3453480bf0142319a097c18b0252049c4af8189031a04bc0b383170e31059e0c7818b024e277453480a109721ebc2ec839302fe155417d816710c50bee0c5895f0c36063c0c483a70c3e18542d685ab0ae22a1c53e8791030a0bec3278693017e318c62e865b0a0610b453c4167947e47fa097c12f02ce04a218bc577072204420b3c18f0316049c4ee84b90f5e257c2ec839302fe1a5434c8a7b01460bec0b38719072229fc2a58a1482cf15540b342fb8316257c1d386150b5a16ac5438a7d04671b6c3c84167831e062c4ee84b904ba1ebc30d817f0c3e22dc43188df112a1aa424386590cb60fdc21a8a78825f063c0c58129024e27744af895d025e0e4c167807303120ddc1b9836f01b629a4538804700761f2c52d8829072a072c0e18cef0f360f5a094c189031604a45658167175208cc1bb837301b61a3c5a64233831604a454081891596269c30f83b102ce2ea48e781850c260d3c2dd818d146208cc5d5855505fe0c5c0c78a01059e05fc17d80db0bca1e5c48e891f116e1e9c2578251173e1a445a642fb831e28040c48acb02fe1a3c3468b4d173e09442f184af0fdd06161d386150f1e35743c84167831a04a451882331756155417f8317134e062c540818f1402062456583ad02fe0e9c30a83b102ce184c3c787910d6e0bec0c2834706962d8c59f86ed008e2c1c0d2885d2312081a17dc9a7031a28c40c78a0103122b2c0c5837706e60dbc06d8b4d16da15cc02391fd160d061612e884c82cf09742aa82ff069e06140b3884c830b16ec25c818484670c5c09489a7031a28c40c58a81031e28040c48acb059e186c1d6817f074e185419f823305f60bc417b8b0716da2d8c91b85771752036c25c85e5072e1e443a287b50c261bfc5cb85bb0aa61f0a1cbc18d1462062c5408189159605fc36586e90dc62e8430985b50a9e322218bc129134e062456582cf03160e9c30f861507621ebc3d487ab181e2ea406d8613239e1a2c6a7423382520634518818f140208cc0238b06846704a41cb833f04660b3c18b4397934e0624565818b06ee0dbc06d857716d90cfe0c581291502062456583a70c2a0d1c1a78b630cd2184a18bc18d1462062c540818f14020624565861b02fe0e5c8e48801242201245cb87b5062e2e842a78118862f1b2c37086130b761e0a119c18f1402096412e8b07246e2ea2094c2cf031e06240bf818b0ea208cc092834112fa27ac09485fb0c0217fc2a7854b0aa615545718ae515b22ba419f839101b60c5c2f087a704b20974555836915cd178630d818905f60bdc5558ab70dd21ed218bc61b075a062448f89130f2a1bfc3a286cb0dc20c5a1c8c61b0c1a0eb41cf87130e8e48b43a2433f831225f40c5836506d62af42bb80da825306241198125031e27ac3a88129008e2aaa094c189046604940c789eb12fa1d44167817f0316) (ReplayFast.packedGroup 6 0x1274912824722de1dbc3514b038a3e0b2458181c6967f407c31b90189653078c40f8829160f067c4888cd0960725bc4144aff877a143a575c79b0d392ba644088a312cd2b9e164856e95cb18a48cb4ae380f218a411f83ff0d1632fc4854ae1904221246274ad998aa445a568c1d703b60c0c103489583d22252417c82f07dd2b3e79e86391ed1291e27a8a46959b107c5c84acba262136a564c21515792b1e19a82108ea315ec0308750958b105c62a83d6958710644af4ac190561de255fc63704cb18a43cd82651a712af6123820e957344b425b4a1fa416287a55bd16f08b215ac22f815090df2f344374ab58482076a36fc6df0ee92ace1129232955f087c1084aab8bd23112553c5390821097612e8662953f055c0784a9d8f5a18842448458953718442e28cc0953318ac196828f0702084a54bc32306b20842547d16f08b2179c2df85a0950f124c3d64a85857e0d6c0784a83861a1d22505c41f03d2282a540c18b031e023a09bc14d026d299e1ad835914ce0e941ad835901ae023a53fc4590bd2168253ec35906a2084253dc4c708ed29e615183b6948b18ac3148a4494ef43ec26b4a73870201ea538c88108010576011815d044a023a537c4190e2529b630b8a6988ee3302533c095098e023a532c379076d1eb623687ac94bf18ac3148525234213a252dc0350236040c0ec81db04c2081a52cc1e90e61295e8b7921d21450b5e01a82d72226076252ac79b0ee5294e43a83da94a306340c580ee949f098c06b4a4d8342348440e46858d5a130c3424a4b894e17a42f78202949309043474a47a1920f6a3c6c78d224129163cd871e9487207c42381a103ba301484d4a4193c2145251fc023146318b490c4a27834e288e16f828a943f1e341ee4a1b8482075a4efc3bb03222d1c01089de942f145c54a4a1583c20152500c191168e20840f08a2d12222a8a480c01b120127ae2c3845a93cb00dc213852d082127862de85c508b5277e030800a93bb0a645ed49d98a5213f427449a78ad6116a4d2c49522de116401b922292fb008c07a497b8b2a13aa4b8c48b08da11624b7d1492222259e20184831651258e1ed921717a5257e62a83da92bb0cd42d24957883225561ed92170801248e8578a94923f0cd4146491d9232482c4874919903e20a4489c1e1145a0714488c2151a11243e010890188320f6a2dbc1910b6d154e20b855291ff43a407a48fd8b2a344460f916e91f716f431048f38e5217fa475d0d7107e2212470c6010f6a47642ff48df8af6018486648db83c20682468c443224122e6199828c916f426c0f08d31107d229e2a188a5806e104244fc3390ef5225e8a4920b146922560d086d10cc9223e5a583da90f31aa45a34871888211143a84865882e3232431ce990d0e39f242cc5790d0e02d2428d13917aa2136635909e902b30b4108480184221fee67b833a8fdf046c07a47d98832078450547d188321f0e43883da8f6b089419447ad88e618823cbc5a100751e5686f916e8f27228c8f545b7816a16dc3c6c56b08be116a3c0c4f50f011e1e10f87838476083a3c0c4d71136226485790bf07ba2e74201477f8b8227f23a8c89f22411cce02f88d08e63006c8cf4719832a349238ac3c111b51c4e1dd8b728e0306548fc46ef80be481a374c3c718790dbe3248bb086cb0d941b7433f84aa0cfa371c1950a1d16de01085b68dc3108469b46dd83222d1236dc3bb17110e5e35c8b7884bb09741cb46a9877a4882349c017157d188e02b86228d2348a46b1468f995245fa346c6391a7512e611b8922868f15541a3412d897204b2345c0310ff519c631e802b0a26471a101c6c70969080610183ab040119a621587928ccf008c475424999960922309c18912c5180e0308d6a83eb18ec0fa46018d7a45aa2ffc6bd214117f6363917c872700d41c945fb8ac248aa2f2c0371029178e32b91288bc3195c67845d9862635122eac3c32359174e2668d528b770dfc8db45b58b9635522d7c6c7051d16ae3208c2e8b4f00d45b745a58d8e0a322bbc5cf10f115ce20b85718e0a19922a9c4f50a972f4c28f8afe89f315ac28b84b4896f006c20f83da83e307640ed81f303e2476a1fdc3610b8e1e3a1ebc41711ed0ece191910c872f12e4066888f02590e562d386050b490e4e32a82e703b50e4636082e105150dc62e0878c86df0cf417687cc86d318a423583f1069f12f422c434785fe1cc219fc07104350c5e27c82fba3621ff2167c7a504f31ad48b94233a1c2071a0c2c51f160505fe34c877682cf1914593415590b2244a098c4831ad104be24e916e825b097435341298d760ac414640db8c3e18541e383c308ed02fe8548450807706240c581470076324a03fc51f174900ee30d83ad031e06240bf818b074e18540c682cf025201fc098812d142e27640978a530f5e097425c81550076036c0b3836b0f1e1e5c52b8919123646a42d6834324221e1c43187830d52155436586590e92295201dc155031604a403f8131031e062409689d9025e294c25c87af12ae04cc0bf83a70c2a061401d80bf240a237c11988b6817f04a403f8131025a05540c58189025e294c09982cf0766196401d81850316062430d860d075a0e7c3d2874714aa196c05f8a48846716b42d58a570466293205fc18b031e06244ec84b90f5e186c0bf83a70c3e))) (q (ReplayFast.packedGroup 6 0x2c604884c10162330294ec14d0285219601081910776219294dc5ff1a1a180418386390e914a66317929788b613ac25a85c5252b155c52b52938b7a155c2f38620a5174a2c8e352918b7a141c2d0528f80b6118422851e5a43a47948b7528da1be11bc51b916ea5170fd486f84eaa26f471c1f88557226d4a2620b8a349097212c1ec528788e20fc2942c6370c154a0e27a878c913f227c5cb4a13857a284a940d21d0b9a120255bc49d156d49fe0ab8af0a4fb194c7b6527b883207842b75279877a1f2a380c3c10e01304e1de8c1286df00dc1b74ced878e33b293bc3c7231d1cfe324873e8db7008436d4aef80522bba679c3c919d92ad63288ab493cb19244f248a78ca6229a124ccf30491213e01a884ea4eb0c2c15f5273822e2502938c0231bfd43161e290c48f7706ec3dd81b6a4df090432881d6a397472c34e526d84760eda5f1c49517c549ae20f81e9229549a60f191d8a4cf18a4123849d041e1a7c22c826b17b1499624a91f2a2bf00948af4ae380622b8a931c21524c30c54105525f8522045c07a525d973a0f6289fc039227d43fe1e390fe80f300c43258078a4b7017485ad0b5145924464888a2ca4b318ec31a4b6f89ea2dba3c6c8a310ea1e325b7c02116dd2b7e1e38ade9baf00cc6eb525797a6492e164924aa4ab45245ac52538a3e447a2e9c5d30179494608b81108a97105c2a5524f90fa2204867924da272230253bc51f14ed07de27a8b00826704cc26d407980f208fc485868b041e0cc40fb893096db105c594914924162db288fc021223d287628f82c9143a2ba2925ca1d110149261dd862711a21f2253bca7709ae226c45190a5109220445ed5247882e078c2b74811852209d44084a778a3e29dc86e52458aae1c8a3b0c7a90f561d82921c51f09ad490620b87b3165148fe030857b0e0146c68d88f20981f0eec00f8c0ea47b1b0432383f2a42315ec03083bb016a484465c4b07a2722c1a91dc57d2069227e44f83b4a4731a643bd5237a14a435c583522d8326064478e522b8326064474e522380be015c6e15221864e08420ccc1dd0331485e10a8b93972608425d1c3bb17451eee14881dd0f75213642690dca42b11846dc41318c4e4444098521187a61f22098c8c30af6018409852079ea61a1c7b3520580c2017473c4af787762bda86cc65321b12d8e1488b630df12f1627a8bc48263145c0988412a40313d405a51ff8afa291a3cbc39f0c2a0e9c19d8796a3f315ec7d551dba41612da8eccc6d033d47265639169236f085411589fe960f078c583427d8a2e09f239fc4270e7e19ea8d8cceb22c636ea5d1c01f17452a963948aa4a35b31248b18d72a353082401d51a380b6362a8cfc05f00b635ca8c4c6b50e6a1be23caca25092e1e54856517f89463a028bec22303552fae0ee8beaa2d71cd438e4851832621428b2c73503761bd637c83fb87f61bd28b0c3b7221a0cbc10548119022071a8afd16304462a0289fc079047e1a3a5b9c19316e52376905888b11ba0f62604cc090df144c610a820a8e6f1cdc31f863b208544be2a18752a25b18ac31485430e452b6e0c68615074e062c1d6861b0a2a2b6a894c2231726264a88bc01f1b49444e00d841f0e252a760108a9ca2073a3c31b8e94a1f7410431b9048894312842488620a1d30aec37b50e1a416222c46e88f691a30004905911111a20f72437c86f07b92a760c88a9ca1b314f424f8412a19b166c22d489f8d32166c44f4cdb853241225b7ccdb16dd432602c8d7aa15320a40e350a386c21dd2850c19303223c5254ec3bb0f912a1e54385910b0e2a72706c05d1c9937f61dd912e9727083c18a8b92950f45bc543845a8f1b1e341ee4dd7892e28948c34d6b914621d45e24d65a41644445e2cbc507b52eae1dd805d1755336e90591110f1a336a39bcf490c6e3d32295c52b0e6d358e030848515fe44fa6afc3070e9135563518bf384d62fca6a9c33104252eb63158bae959f2b3c31d8bac986f0c5461b4d45888e136a59fcb3f0c7a18e48434d179a2e18ec31f9060864335141904d4f9f6a18dc7dd4d458c7618fc84343219ee218dc7b4415582aa0c8269dd05f0c763d5a61ecc3d20e534de82f863720cd2326030857b119234ae27a8d2a97230ef45c84d258042007c6d14d218fd2207a68bcf590c6e3d52678cda90c823752665ce0300b23c1265fc2470179287689c8a1c99673cf431e8f70995301746c94c9199223d8c3209012992318fc31e8f38991b3fb431b8ff0991318f46ea4bbd89062ef262acc551ba618f46fe4c558c6e18e46eb4c5198a2404c31c907498a318dc31e900e989f3bf431b8f04987b18dc83d4c2f8f361dea616cf2f0c823f2260fc0571c1927fe0f189ff19a1303e02c800a958318fc315859b01d60ce422d8221158130161358228979b20a44238cb2979318fc6d44bb184d6473a5d6cacf0c8240625d5c195225e002c22f88a31792116a5d4d0d904f507463cd824103a12e9627a9102974701643e5439384820e4a055c7ed01552e86423827a84fb09f40884b9f840a06ca428c851168d2dbe14c8b6e916f0a6445b4b978b3645ba5c8d20123891cde31586290e6e1c725c4c1e116f331b40d04ad988322b625b9c05d0f912d6622f8b5917dd2dbe40f8847189d2db65f78b9d07ad2d8e3948664969b0ef46484b458c52) (q (ReplayFast.packedGroup 6 0x82c196832300e60b7c01a810d02da0c3c0f941158506082c0d3832d064601cc107926d022a069c13882cd85a6085a141c20b00e217a42f5860904121a84135819484e3082c03885e90bd6069c196832304e208240d380730d4209ac53c4271834e0a8c0f8c20b034e0cb419180730f060eda08ac0710bd617a4304820b04e20eac08a82090329045608a827100e217a40d3820b066a0ccc1ca8459054207c4145811500e6069c1058335066601c41ca83c70c56460487242718416069c19a833300e20e542f48459022a07c4196832300e60edc10e9175055a0d2a0f8c1a7065a0c8c039827f03e20c0c0f9c93122e907c6304860503e219045568481004a06ca0f8c6090c0a06d40dc802d155903360d3832d064601cc25c83b705a2069c196832300e612e41db82a10536069c196832300e607c400680cd0c560a0c8c081b9041207cc49b40cd80e6069c191832d05160a840664115834e01c42f685e708ba0452125c30d051504560c981911e32069c1058335066601c41ca80710bce17b42f48609034e082c196832300e606440c989a52142092c13f8115022200bc18592a51c460edc11d892c8497069c0c9819104160cd479183332456329465080710bce17b42f58609065a0c8c18a80730c4a0e44790851f21e6136c4bb89bb132e226c44e837711d224143b182cd022a0b04169870d076e0be41258270859b06440c9802f1c464a9405189428417084c105819103260b3478e42db80f62b1a166c1a703df084c11e81ee854f0d84919429d834e0a8416882ca8417069c14e82870702084410e820a853b0ab40d3426f85a60c2c0864253955a1162127ca97050d08d62d082318b7e1162117c2d305460a1a105c1a700e6449c1db82a105a60a1a0f7c07305be00d411b828f050e18bc9078252810709a40418228832b1a8c3508645239d033625c83b680e30334038892705e504261049142819b01c412381a7019a0b844ca81a7019a08bc13f8999065a0c8c1058071013201cc0c881931e42083c0ca83b704d228bc084820313721d4c9504195832206540c982eb060e0c0c4df8983049e08c441c880f232207bc395829c845f4894038422d867a121a105c1a705be0336066820a842f1b1c14540cd845e033403881a700e62a5c88641d3865a084a066c0cd00e2074c18481a700e6084c196893683a7266c4ca836d0132069c0c881950326260c12782ef045a20e4407885303de0b3408182a3034e0ac437f86590322064c3a18f1f0e5626fa081c03103a503360d382ad1336033410b88390205085e4cd80cd10a6085c4cd82cb032a26641769191034e0cb416d807303220edc10e82348417266c066899905da082c42a883b020508d6137898c820701c404c8193048e08d44ca40cd80e20db4123899480e3069c081834100e20a9c16d40718206069c1568341059601c403981a7065a0edc0818341019a082415091090692069a1a5c1b5069318ac145434180e203341c08073034e040c178831f85a60eda178c323224d0b6e191828685970a1c0d342a98b9e058214dc62f051509c60c8819506921b3c8a9426f868a0a6a081c1032459094e15483b6845f0a8c0d34103848203364ca80cd04a609444de8433128903364ca822f00e2069c0398193019a25141378979014208b441c885302060c8c19683b7042e266c18183051306011c4a9421785d6082e0ca81930595040e4ca8193045e03344a2826f12f20284116883710ae1a0c0c38071043201cc0ca89a3042e2594105857713821eac1a187cf05d6040c1db420b86be082a081c195132a08bc1378979032603344a280a1045a20dc42b89a3042e259441d8683030e0864081899b134615dc4e087ab06860d943e7899905e203744a941039346265411780cd128a09bc4bc80a1034e340410c8193070a0b6c4e18e0f1c92049408191c284df265411780cd128a084c1178071034e01cc0ca819306660c8c19683b702fa0bac16985f7133626dc16580a510aa20ec116422f834e0dd41b383731386268c4bc8333071503364ca8193019a08ba10cd169034d033634188d500e2033406b4217824a0d0418f40cd8952133435389bc80e3069c12583a5047601c44a2827104d24a9c066897925520e2c2fb86a0819b069c953898d132a06440c98373045e20dc06691b500c6085c563834d06962704081c57712c903364c68191106e46d4066896506960862066c98d032205842e789c1069a0862038c23b132a0e9412581a70326040c4c1826704de263495389bd019a25e40508373045a20f43fc885f00c601b40388965135e17340b0448785ea1f3a081c1dd0476265412581a70322064c0b684871c4608744c692a7019a25e46258102890f08ec4ca81a7014225e427080cc82db00d416f81d28207040c023891b12a5033611d8995073a069c8fa838b02fa270c2e885f70be6121c4db89b9019a2592081c187032602841b9822d008e20f43418953102e1f3c0b682ef0bbe266c08189b892370d141a5899901ba259242dc2ad0365121e30283a50f0e0582066c4af049606440c980a506ea08bc41e883b0ff2216c48d80cd090e459c036851f131a087471652a1a5423c62954c39d04c609a40be92a78666082a952c0d70f0e1a42951c6c122e54a8628f90a0a53f1ae4274800d0c7a4a2a660c6b909d5) (ReplayFast.packedGroup 6 0x27dc05389e68767063c0c486ea8707047428680f086ef142c288862086eb00dc8994373896e239436b43718052047c07a43678d820a2a1b2c311069b099c1024349869206e21a5c6390d010be6014863b05f10d0620e86652162100219ec46110dd0c7e2b1811085f316e449881ba85e31d1c6b0856109d10bbe0ec826103b50bae2ae856309d109b62ad8a8281b309b406c42db834a06a437d42d5873a0b4633986b2859b0e0c08942cb82fa0abe0178112854f45343d242a1853a3b8c91d902a853b0a7481f857f1dc90a762bd85791ddd0a264b98012826b15ec09a425794c242a20c8c72b083e3542034c3bd03c606440108417158a42dc5f7895f10ee42bc2d890d703420d146098069051211148a7421b84ae20c410d42898962095c23388931066086a141c30114c909c61e087ca84df0c045638a7322d1093e47490a5215e147c1648b1317a5086616a82a30515082e3ef920b00aa49cc1ed41f185ce17e20f7c0ef01ea17240b041d38a3e2b9a0d3c6490c69040e10b85a5037206ec16982dd1261033600c81e1198a068204ac24524d901ce03980950af615f48064095a02e15fc80140739dc23b642bc8ed68007033404a80030ad6069c19a86c50ef601cc08181d305120e141088b6b0425074e04a821902060254001856b034e0cd4362877b00e60e2416d4109866a30e2081c095034e0cd436290a6819b069c04a86c5000615ac19a82a70ef1025600181a700e606440668109012a040c0b681ef042e16bc19681f103a6069c0f7819100060334084810302da16bc1968323042e0254039823714f107c6328809483df069c16f809483ab194487a869c82db05b47578ea70af23a920b6d1a50afe15f47a941158646093a081c0950ca2040c0d38095022a000c2b5916f021205b45f6845c82db0f1c4858ae307c1040e0d38095022a040c317816d050a478c001856b22de17bc08481a7012a0454081862f02da0a141ff817d064601cc137416d834e07bc04a4115865a466a081c073034e000c2b5845b022a45bc2f780950212289c0b6830d06020c2c14781f103aa040c84e817d16bd05b604a81a7041601cc1db8237126e05b2105c32314fa0a320f8c55d034e000c2b5916f0bde0254084828b051e0cb4081817d0325040e11f8271020507563d286550482074e0ea8869041d064e01a810c822b1b1c08a409582120334001856b034e01cc0c8819324563c8c2bf857d1e2e025478c411581aa339494a4109800615ac0d380731a02042408a81d3070607c403d911c83e313840d34115834e0a8c084c1a70666000c2b581491a0201cc143838309c2084412f835f063d03360d38073125204240d382a1041603341819142819b082c08480cd03e2069c15080030ad601cc0c98217022a116c8b6921d09020d248b1420b821203340d382a1041607cc0f8830f005a0e8c1118c7c841704241d180cd03e2088c0b081a70542000c2b581930416116c08a8217060a00a4077420b84462ab4909847a83e700b48ea40cd819a0a720f8c1a702120a84001856b03e2116c4f085cd21d504260d38073125204220e9c1a7000615ac680833300e60a1c2708211070e01ea0dac535096904260d380730212087411083b7065a06d41c082ad059506d60e981a68213069c1788109034e01cc25c83b7065a24fa084c1090006064c0da8fbe83e3069c001856b032604543638b86836b064c0da857f1d7906d60c98fa4822b04547d98eb90afe3e8208ac1150afa15e475b4115a3f23b0a084c0030ad6069c039819308b648748b6917505a212044f080d502123efc0c9857d1d7904260c98fae81ab1b1c27540958d8e4a5a038c9e12529000e0c981f300063eec14181a704160cb4191807300e20edc10e9175036901c60d3828300e2082c1998335022a0c8c04a922f034e0a8416685a10b7a43aa001c003012a064c6dc409580e2069c1058333066a045408482eb050601cc1118025012a170c2d086c7055a458c037c20f03660a2c31d91fc80070a0c0d3820b06460cb40398003076e08740f840038006069c1058333064601c4031922f05060cd408a82a1060e0c4c10b85a10b7a03ca001c1a704160ccc191807103260a0c19a811502120bac36583711d7a3efc241832d00e601bc177919901aa3e3c10e83b700063ed40fd920c8007064c0d380030e56107c7de91ff055e3eba06ac071034e082c19983350506042419186cb06e201bc031922f05f2035410742f9834e253c36782ad05f224d4036895a85df064c6228fa511c63e3c59084610d9a26ca175c5bf08aa168a037c1a704160ccc191807100c648bc0848283022a0cd44b481a700e60ab48758029188a16f407784550ac626c4310806f0982252a084c283022a069c1058335065a0c8c199807100e608d417583b70542085c181810905dd0be64c4898f0d9e2642177c1a704160cb4191807305d60edc0388333066a045411a82830542085c182820f044648bc077802905050bae141821d0f050b46012885a855f0a8416a8216836b0abc31f81b48537356c29d82e116720e4211ac23507290a0e0f9922c84e3069c196807306120ecc49b41f3822a069c105832d066601cc0f9817d05be08fc08183ff0c5e083c4348a2283e7069c105832d064601cc0f9826f846e0edc168803505ae09bc14d41f3834e)))) (q (q (ReplayFast.packedGroup 6 0x460088d4a84fb1f7c02940ed98ba33741fb861b0c1a0eb40c781890316187c1d88d47156210d410281e713de2aa406280a318522c3c43084a6802303b41398551001a09f400846ed80320784254c257034109f61d683a714a224d432082be8023154400684a90312062c0088143028a0c542b5827c8db7221400c892c802300441398d0d0f2d154607682730aa200ac49a4551a17a13bc52882911295135e673861b075a0ec40c687491aae081420e81e714522c54219c55505130bfc3eb872e84fb42f4277890918e503b607683f704e6186c3068189031a10cc14481890316050c19c818903160a2426b81450ad6050c18a802f0022003455d80ed07ee183430f8615076216743fb86db0c5218f431f83e1239e09f42a8869f08b2082454084808aa3063c0c583a7076221fc34c80910aa109f61d8861f239e18a40768ae50d3a120c1158bef10fa2204867913904fa33748638cb684fb06240c6827d0f8d1b6e008827889af0a2455d86b501da0fdc0c4818d021a043c38d871709ae0fcc43444d78d96186c1d6861f076218b431e863f0c6e10b426b465787864632259cc690e250a2613982890952195c1e187970c8e12ca32bc0ed0c3e0fdc144861b086a19c2254c27301da0fdc30d860d03120634219428984e603b41fb861b0c1a06240c68289086710cc5af428984e61e5c07684a9051200340088035005e343413987970762187c8e7863f0c520fdc1f083bd031e062c55f879b0d3a120c1158bef10ee21ec44090d722e244e430e80912196319c0568657003603143718c148caf333c4898cac8c3b062c30f86150762120443f91a915e10a2630f861b01da0fdc254842d0d960eb40c483b1031a043408782e70e2e0a24316863f09af07fc8e783e10026063c0c6818b074e187c30a83b10136018c240822914c62eec5198bb9161a19744054289831206341398797021a043c38d9277031206341398797021a043c38d861f0c3603b41fb84a9085a18340c586150b3e463400783e1051225844d48127192512a61398189031a135c08682e70e6a191c31b80ed07ee186c1d6861f076210bc34084a903f9135e32386370f2e00448c644338c3618341d68189073e06342a282e9006a043a076c94f1a9609cc30d81890316187c0c680ed006e1874086810f0582145c32b84ef0a26135c451884917e20c540a188e90f2e43fc21b84328caf195c1e284a904e606240c5861f0762063407880f300560a4484d88472222136c2b581450f2e463435b86370dda350c56886990ee503b64a784a90c3618340c4818b031a32c407680f101e6005400690fd052204342a282c105ce29340f08cd281db253c2548cb10d96352c30d860d0312187c0c684ef0a2634140768a51001a43f408685170a8a10bc38d8717223e0b9c1f0841f14ba43ec34040ed804213bc1e0818f03160a44076894b006a00bc6698c5703c21b6c0d0845f103e024442d8c22929f352c13983ad0312062c1d3839f031a24d41e1802b01e229442778291057e19044a58035006e253c28b811105820ba484d8847222244842b58d0d028a1e5a4a7c60d031e06240c5861509ae228c424827b062a00ec0a1856b000e167c3808861002e308a4a5c189031a043408782c10a2e27224a2c4251059250e00b8624927f002c45149358c36185428a818b031a03c40148ada925b189442347978c1a1e5a493c00b14e123a630681890316185401d81430b3d23960c4818d11c923560c5818d10dd1c360c7818d161a28cc0238a0287c323541f08d0483eb42bc474870d0e52249c2008415083a07d46314927917e100420a841d03ea34d248dc18f031a010401e89d091cb0b8408648df883a235e3958d5091ab0f8420e8d0a917b08ac664489d8312062c0a2489397de002c4404879890a2fba438c10f10df137407848698c1a06240c58615028a050c19c859c84af189440f40038006095a42dc00314c109c600182708837000c20d48598006492242bc003181d21560018ba290a7000c43c4131800604c241ec00310b120ee00192109073000c889483780064802419c0031ac5143e001850e9063000c5c84817800642ca407c00316991fe60018afe8f97000c93c47c980062ae23e2c00311bd1d4600187508f83000c46b47bd800621c23dcc0030f911bbe00186ee816b000c05a47ab800635a238ac0030e291e0e0018cb8889f000c227471380061ef2375c0030f711b5e00187c08d9f000c3e246cd80062d1a359c00321b51a9e00188bc8d07000c85546278006189a32ac003229d189600187ca8017000c00545a580062dda045c3cb0c3e185455683a70762022c11444b980062bda045c5a509720f1c1e5861f0c2a2ab422f808b002600dc3128003000e085400d86550006006c1dd90b48cab29bc6584625878e004c00380350036334c2fcc419090d177e3068189074e187c1d8839f042606543b785bb046a0a6c19d45a58796187c30a847689730f2c30f8615155a085425c808b08be06240c58145078e004c017916f006e120c2d2848315b200d466945d1857e29422e7c6bd14a91696001801b07762b646588c8324b6315a25cc3cb0c3e185455683a7076208a2258c003133912a601482bd14a10ece0c781890765121e001871288bb000c6fe443380722f8a1f0c41f0832347a1d9cad50766) (q (ReplayFast.packedGroup 6 0x43c2f283c5031e187c30a89f9145e1014204809b144a23a4142820900da18d41f5847884b3308c00e8cb081db118c008408b8bbe03b413b8189031a022c16081110a2e1004440861b0c1a2d7c3fc80110032006c0e5c46310d232b2076c189031a022c160810d005e003413b861b0c1a2d7c008884f189203b485e410b8a2e135a045c08b0022213c671408b87c200440c4818d0216145c87e810f005e022c62e90bb01db13bc0088a5105221742045c18d031200440858517021e00bc1f0884f0116072c43480ec839706340c4811121fa00440b3828114a1022e0858517039622045f78485031a062408890fd07ee186c30f842f0115053e27790ba8117120c008884f075a0ec42318a5103fa09fc0a7821103c232d4656808b08b1072e0c681890022044487e91390e19042e1f083f70022186c30f84010ade22040f09139213e042c0e583b3085e21a412c43b3831e062450480a115ad072e0e580110c3a3172085c1cb04ee0fdc008861b0c1a151430e861b07ee183413b85450802220489c909f045615bc0e585df077a004430f805d0f32042c434842f0766292c8c9801500151e661de891b00151dce0178c1903951c3684f822b0e1a084a2efc011115a324a0e5c189031a00bc90d81ca87c309dc1fb8011109e22b430d860d031e06240c5818d099e15145af810f058200bc1f08c7b1886227464c851f17a615bc44081e1227231e484f88350f32432c60943e1831a0624008861b07ee183413b84cf0a8a043c0178b5f05820ef442788ad0ee6147c1f08ceb00ba21c43898c13214a120c242909f1a7e08ac2ef916e90e3063c0c58017003230ec41a8cc28ee706340c480110c360fdc3068277099e1514087802f16be0b04427840110fa220488588ed227221c4362833522d2204c115909f19d509de0c4801105361dcc44088e5005e22b41d6818f03160e9c1d8839f04ee2f7c62e87f9002e00645f08835196d09de0c480110536063417081110a2e1b0414783350ee621f4885886f10ee435c857888111ca00bc006839105220ef44568871113a09dc865871284ef227400888ad031e062c41a8a8118f2085413b489d802222b40c7818b002e006460a883518f121c60c7818b241231d43fc8017003230fc41a8cc690df004442788ad18f633749048cee8ee700440c482e1031a2e3c0884755890633d2325c3bd0c960712008c01119f91c6e2bd806a8e1b09fc528464ba14a1c4a30ec46310d2311c93d8c528ba3118c4348c470fb2314a1f0cc6f0a3e315a13bc1e1033501ae1e0806a84b3118c65b41f5a2161aca0e5c02f031e062451788bd017506be8578654832700840d0406b927e136a008c06b00221794691414f831e06244f780a3155101ae1d6892d002217940d781f50ba200d41f08193000e0ef41398189073e0634035851702220b041748d5b09de072c312800b105221d41ed814e8397072c42089092135072e852801b029f333c5c68d0a80d7187c30d892d002217940d7842d04ee18342e8802f094e00d41d683b1040a0f840c98007031e06240c5818d0802135c43e90cf039614ec0888b1114122efc5468ad705820964035814f024a2fc20e5c5d1006a00440fa819304e60eb40c4818b073e06340e544d7877a249a13bc011073e0e9c13981930b2a165c19d892d042209dc0458d0e84ef06340c481f509ae04440c7818b04ed135e00881f511aa064a13bc091002209cc1d685d1006a0e7c1748d5b09de1bfc16081af03ea179449683e10326165430f861b085a0ef41d3845909062fbc4fa887710fa42bc45890cf0caa141c52884d705220afc36c827703621d540368c3e8ba300440fa81930312062c0c6887083eb00440fa819280db063c0c58a631516280c0368b40835f00440c981af03eb06240c6800d021a43f426e82c1002a001c1de818b01e60a440ebc62515e906be0c980110312062c0c68871032600440c4818b031a06bc01a801104e60eb41cf82e91ab6191c35f83c904e60eb41d3850714a2496415f41cb85d206be4378110832700441e48273074e0e7c01d889d06761b0c0c981af0e3619141d683a70c6a2d6c2e841af80221b0c1e483a7076200d432586350c762dfc11490ec83270e9c01d8273073e2274008833b16ea14ec4908517062a24b42f283b107c2064c8b7845b09060ff443e90cf035e1c6c0e5861d041d072e0458d1321ba333a0d7c6c3079200d43288241232618d40eb81af15a1064e00885e5125a0f8430f861b085a0e9c01d8273073e227419d8b750a76248436184eb09de145c1e4860d03120ec40c68773094e24d401a81930582072c1d9894b15a231bc0fa886c8397063c0c5861f0c2a072c10480130136018c53184790e1924d6008839f074e09cc01d889d06761b0c5ba853b12421794306861f094e24b41f084eb09de145c2008877110242fc89c894b045624d46898b35199d248613983ad031e06241cf818d005e24845e047738022179449683e10c3e0e7c1d382730076227419d86c309d613bc5ba85170c1a1854253840110ee42fc4a586950ee626843c8494b87c2187c30d842d0766314c49ac01b07b5174631d85d0925b0044434c18b031a1414861480b803216923cbc485117e4304226472f8a0a356a38dc01104e60eb40c4839f031a003487e810d0a760ba22a8c64b164d) (ReplayFast.packedGroup 6 0x24a6199821300f64472493c649006e21cc1d7853906de27942f488fd243e16141d845f38bda17cc1014921a0ce0a647ab491b8d7a30ba48ac4bb08520fc2484c5ef07e212ec43848fd89d22aac25a48fb87460c240f745458aae151247cc5790f5523a62428ca691cb105c1ea406d80be1214036489d913a13a2422c8450805238625e84c91a7123560078634917b25c42c383b0915b079c398410380362b0a003c00702052276003928a812b001c04a4871800e44da1bbc00706ed01c6003807090df001c8f24869800e295a433c007253d2186003929884df001c137484f800e4a4a141c00705051eb600389a48f33001c94642f9800e0be23cbc00714911dce00391608e1b001c87144a1800e1282372c007150d1b8600388fc8d1f001c3d6466f800e2382284c0070a11188600389288c3f001c886461d800e23e230dc00721bd185600389368c1b001c8ba45e5800e24c22efc00723011746003916c8b5f001c3704573800e461a259c0070d1d118e003919880f7001c03d436f800e0dba217c0071701102e0038a888813001c51b43b7800e326a1d8c0070c410eb600383b6874f001c31484130bd2487c2748a5f11f50e7e314803505ce0764391866f06221b942b08748850b001c19b828503190cde2358458850b4a4c8b740bf8d0e15e405f4281a3f61b1419b82c116ba1dea043c087245105d60ba8c0c84ff0eec1ee8259a17e1a9a0e5cd210d25066e0ee804e831f00ac077418d8c92102a0c5c64117cd06265ab83ee825715e4228412787864402091c417090d03b628b85a481b71b1c28382b10df502e620c8c1280db1a1c869404d83ce192a025c2b112b901260f18572808710540a9403f8532293201dc6c5066a0a3a008c3350b5d001e01d8011109e22b40038c7b008600fc02540438022213c456803b000e31ec0c7818b01da328c01f8cdd0782010c667802b217a294427782910ea2068466c881f10c243448658270808700ec0038011109e00fc66e806d115a31ec0c4818d0832334c1e28037021e2dfc28b8c1b00b2215c03588a304fd00fe0368011109e17944348cd30832333a01dc06d0022213c1d6818f07620634021803f008a02e44e74007802222b40038049007607842318c78809301b400888ad0d8e17946418915083a32040b38c8e8077001c0368011115a186c3068189031a01346418915083a320464783c30c7200ec0248b5f0d820e3a045c05f0f2d012600888ad19160b0417081c7193220a428f9111009100ee31c8011115a322c30d860d031e06240c5818d0ad600ec19a8c9d0af2321c22d8861247a19144fd828516bd013600888ad191601b420a8189031a00dc087810d0a2e0b040e38829222201242b5803b066a32742bc8be3190d012600888ad09b6322a003c06d0312063400385e5006e0434160804b0116036c02680491442254409184b281b7063c0c5818d13b6012450c408b831206340088037021a17941e2884f115a18341d68615076207f410286490c7645e42d0803b050a18d2026c0070bca012c0c4818d002200dc08682c1109e0eb40c783b1009a02e44f1404d802222b4306818f0c2a048c0938125038e20a431289391316251a025c06d002222b4306818f0312062c30a818d009601344e589cd024e04944eb898b13a5001e0368011115a18340c78189031618540c680070116012c02689cb139a049c09289d713a60cd42d080db08c632c206dc06d002210640e5408b8022213c1d683b1011602e623181fc8117001c0368011115a18340c781890316185404589db13c6049409389ed13e20cd42d086c701da32c420e84191976059c656408b80da00440c4818b031a012450c8a210246118c658864b01b602e2003c06d0022213c1d6818b076206340cb81e103fa022c003819b009228640958a2a8337001c0c7818b13b604ac4f8408b80da07841d88011109e0eb40cb81fd031e066c024892f0115066e0c689510117189404540db831206343b9408b8022186c3068189031a207c41481c7038a0b04115820f042a066c1488391042e2d7a036c011109e22b41d6818f03160ec40c6808b08c607f4036802301e229440488a810522085406d8b7f006e00bc6418cd31962219c62b805d03c200644bf881680db0ec4008884f075a118c0fe808b115a063c036809921960a046118cd304b232c406281e1125e1022140c011115a01b404c90cb08c6213c1d68189074e0ec41cf818d0bca00dc08682c105022f8460d8c170782078400c84b28813014c1f0c7db0dd50a0603680c5002e06240c68011006e0434160810f0a2e179414088ad0132432c231884f07c2102466e83c10d9e01ac885827f8ad609fc437440983c20eca1f0c18d0312004401b810f0a2e179465b806b0ad615f401d8335198d0ece8f781c6850301b400884630116213c4568189031a31ec6418c15113a31e401b80c503c2043402982c10fbe42a2036c08b002222b41408c8300da310a140c011109e022c30d860d031e06240c68281005e28bc472810f021a08ac160806d1846334c2a28869213e341442a882880db00bc1e2806c85030044231808b109e22b40c4818d18ae432c6088c49188e179401b801703c231740868271058242a213fc335007501b6036801284ef0174138409b80ba15f4035406d831206340088037021a))) (q (ReplayFast.packedGroup 6 0x15562df85e9234d12262f4858709120ec21a3c3470aaa1f5a5b2cb65168d163e2c783b08247007c091401180222de6137895c932b0ccc27089950421161601b921e864b161428084e682b30564192814285570eec44942a5854a0aac1d64b77a41644445e24b758d7e12d25aec3bb082e20c492a862693530af48754087848e083c04380bc8e7f18245ae473b86660a1a047c157011d19ee32484250c7219ec39f873b0ac226a24a0c01b0fb6435c85f8055022e25024fec493091200ac1bb8a330b5e0fd248ac2110eee172c4fe4771825e1dc491244f7884a245203ec7e3217e01f41ee814d22790bee17b84f705f604625b5c32b0ee92d7624c91968f633cec0f38f128f531ea45e843138ad20c4c3a3436b9e263c6c20b8f14845b1ea41b587b104591da63b489328817102c2c88a3896af016c3c14491892200cc210840c96a311ac1d84b2183c62de254bc3c10d4d256602b85a4926325642a186530d7e2a5c6ad89bf075e24c45904b4d8a0a139a3ccc02b0f312d262818cc0968f0ef431346f9822e273a19bc489066d0d9615e81ab14260d9437c43a78c560e9a0edc2ef03b6483c1bd4b418c72227259cc1571a9913fe27f83b0950b00ac32082ad150a0a2a59ac6b90c7a2272595c6290c5e1be2593c62b1647105c4fc8b0a891b123422c49158c72104420789150c722a1a590c037234225d4932892694df18e45374b15898a21c2589c6c711392c46361889c87fb106400d8a3507fa114c28b856b07b613bc2734183a38e060631584e8826b060c0c0813495ff11ac1bb4af79382116247cc68711f12bd601788a0891f127c2474aeb8056144407a4ae78b8a0ec256dc687090a23e256bc415178e229256ac03721c902ce26080b2958f0ac41c841998c8e18dc0cc4ac58b921452561c2b101c1299e27a883c81cf147c5508403194e1b44073494b94ce0afa171c417129508f6328823d05c52afe20b8bd287a70f4c05a4abb96c22ef45bd4ab98d860f245fb493f890a017c49f83f49563185c8d74aab80be452444587cb002a1cca118c5ed155616841ca80b704612aae2f68c2a8157015c06280ab0e252a9e3628a70812f058c04b4929854624a254bc00d151b194c29b8a8b896a2a262748413243e17a42de91a107610d566ae91ce86a30d5409f82a885070d4414149d58bd212ec1d84349843a46cc1d6404584c20eac1ce8614808300a41568348807b010401e804513a92a1e2f78870834f0f140d34a8586f206ec0dc83030bc92a0e2b092449503191c8b54a798a7e124c2064a738c9a2baa2ddc62908b245bc5ec85bf0d3616ec3d0876f0b4129c619a8381851a0e04147487f90fe024a021c4ef008529be5988b51084a17bc5194a658d7e13ac27485810a4e0ec2531c00d0f3314148ae862b08b61e648e34a618bee12b23ccc3df0f32139a52fc6bb078600ac07a87f3051502ce0598a4e94bb1cac632865487030c041c0821287330c041748399057d296e343857f0f050b7616e832d050d295e0148aef037206ec13383ac9387270c0e24a138052284a52ac2c91719294618782049497456c524c095041d28de07591b7076928ce01583f1238e12ec1bb4a2b823a273a514c037114a043c21bc11d086d289e630805481b328bc06c80c0944b13bc4be4a238832107c773435b86b613a2510c81f03250d6e01a8a5b01ea03c4907835a94332a1407a435b86b60afa504c1e3059231b40c94a05883e235a501c41f03d2064c8a3866491af0b2446b49fb8c5618a429d872293f3145c5fd83da93ef041c0a549f1984a166419c80e9029127b631583b5067248e24f3c3392449212e20f81e9109527960f1819293c7452490589dba4ba2fba4ebc59b22ed1ece5c68d5110521b443d949c1801a27022a4c1e9083a068440d90af0fba22cc200805500a6198c332854905fe0c6a4e5c62b0b2e272c25a49bf8a7226fa4e9c4750ccd27462c28b86874f0e9c25a49cf989a03c24e6c6870f81272e315859700e213aa4e4c55d01e1270e05280529383055c05849bf8c5612d401b83a6937b25f48f049bb8782016400b86ce937317a4006887f07de0fd425e862b094e13a42c08408936f080c03880d49367120c67d4995851a429c03d48b98d8a47ec13788b881930d441bc80c88f1726543c549b187121e924d7c4ff08d218ac5c349a98c7225148788009001a0c445958b30934b193c67449a386f217924ced2350769266e1a983310759266635c8cf8905b10ac416499780be1eaa4cac361224926460178b7e931f171426183b0810f131c04347af8f5e28121bdc35106f60eb24c6c5790f05250600681a107b60a444a0498b843a18340d94989804249024c1c4fb076125e65cb83b50b360ce40bf4457a246213c22b4407880e12f421a497788b20edc22d497388e2118a0d7c3bd035e2f4a4b5c00d09f6159c175862b238d219e281886681b3130406c496980b2307a4b2cc970d652586327887292b705bc086495383c2079c1648f6c92a325ac4a7c41d083e3f024a5c1af17dd251e1df8655215e214c21f8bee927f117c227448f891e0ec249cc1e10032192a166c2cd02f924de7e484611fc122760158505113924d659188b906661384151838184220e0403d454d8bd21532498c5e90b7a13ec25083b1076e2d22497c02f02de043a496c037154d) (q (ReplayFast.packedGroup 6 0xf2c3148035073e07c46f082e70a2e25d42f085e3243e04742b28a2901e61bdc1b18577055248c44f642e79792008436580ad05ce456443687dd159a07c45ac8df5083e076c6e4911f09e2161c149829503d2014c02a8255023235643fe42e783e22d646fa86cb015a107c5e481db1b92447c2788587052600841dd82e711323192173c1e90fb622bc02980550636198a0f8c39f0d96161c056841f179207a4010862b03e237d42748517220e255443b87db217e01548ac85b105f507c636580ad083e2f24010863f03e2441c26b887710fa42fc885844322b107c601a862b0c52145c28f8e0505ce07c417791150e450e7e3658bc9006a02b420f8637079618a4277850d0a0e37d488f851712ea0e7c6f0854b1c09110e22184da9417105445342f18c5613ac31b828d0ed20bc22c3cbc900421b2c05683bb0b0e282c63186cb179202b437384ef187a37d440f911121ae319626d84430dd5318e36580ad1792008420f85170dce206c3ee81e900aa045c63185491bc1318e5e486cb015a1b9c40e90cf006e044c160909b16423724627c1db1b71110e22f856b0886116c6f64c3d97921b9c40d90af0c5613a428b910716b12ea66448e0296b326fc6f04a5f8562297a59fc41903ed28fe28f8b4722224822269c48509a5276e28f8ae8932b37ec31d8da8922336e45718d808e2f37d420c8d2689673cbc1838eaa815b0c8459f80210966440c38b90fb015a34dc3f6c05f090a10641554717806e18b438b8b7f18c91c5e59f84b322060c8401083bb0e2e353c42d89188e2f02b469b8b3f08c21e5c87d80ad1a6e12cc881805f06422cfc01083bb090a1bbc22e800b0ae6223461e870d89a211322b9c05f0c561bbc5fe845c896712cc5718d4e896712cc87d8033015a34dc31680130046319402d8ba9064112ce4ca8b3f083202b469b832100420eec4408875146a1b32056c321167e00841dd8a3f0dd61c4c05690d7214a2d62056c0ad189e00d46a740ad967e0c84010871710ea220405689db21f502b659f8321004218b45bf8c65018a0eec51f87130fda1bac86b86290ae612cc2418d4f122202b2259cae3220628fc31680390e1a12cc241822b16fe02b40628c648eab117c27784590eaa13a2627c321147e2ea659f802107761bac3898adfa1ae42944894a3f8e2e21d44408b3f064218a451f8c4f00ba2b7a51fcb3f06421c5c43a88810c5228fc632805715bf440c6eb90fb083223dc5ce91b8947f1c5c43a8321167e00843168b7f147e117c1ec8419006e43ea51fc62d138211624f4cba913d1095e12b8a2c93b710644ed47178642208489c8717147e440c56f8c630046319251fc321167e00841dd8a3f18cd31a689c88210c56064c65781c6947f31a46468a3f223931a651f809906422cfc01083bb0dc6002c627805718ca098e107808f04c60b7a51fca3f1a9e208419082151459319e2878c4e947f0c8459f80210776002c02b8a3f18cb380c31b8dfa85bf008c93f41db806a0b7c0ed4c6386422cfc01083bb18c6002a4cad139104226541904c63a2722084190805716b3440c4cacae30e2f244c6a743078c562a644ca42f18d8e13a410b86f7060e1c5c17843d5a292482c5ac83d483b718ac31481db051515762ae87d6818300bc060430986120dea630c36124693176185807a98af3a64826848520d51ece1818309042d0726315829103921eca629c05d0db923ae4758b88989b18ac182830b051527064e08b7e9897107c8a54c499e9618ec8204c478a0a141c3214c43865a08641d64c3f841e43e41358bb112e208a2132c63d0c72099430b8bec84db1e6c3008d0d04da1c7a61dc2c91799157e4f0855f09360ec2426c2c9109930e62388a74985f12641d843e187c20152615c06504aa1f52614ce0f00c238f2611c2710782189a3bfc77b0efe1dd260fd0a51a123342119c2c904652c6637386dd103d2c1e4108b0682630f04098423384662c6260dc2c90ead07d62bc81f498330eac1d182291001305e2c083b097130a64373428f883e082a0edc1db051d1e1620e81e7116615c23abc019171105563ab81550f0915562f4898f0aaa16fc22a88ba970b00ac5c24c1580b630462308838981f105c4728bfd08011b9e0f48019034109b6373826c81b300bc06c48e989ea23a2167c3c7059d17062e0879091270ef44494bed87864a6a20dc3bd08350bee2a782fa94b7018452d45f9803617e2055c01701550d26110834893170eac4c5498d8d0e26320bac60902e92f9e1df923e96cf1a1c5b347c987761f22337c7870cdd250e1de8942826b018409a4a5f8a26297a45ec59111792f8e1e38278873f18ac1cf437185660dc23ccc5970f31023e011808e95031ad45404a79806e29e24bdc6c312f52f861e392a2846f00841ed41d5846e07525efc027250d2f4631b918893470c0c4d1476986ae1da24eac5bf13a9263e2af898e912b006444a47bd877e1ef2429c3bd10a51f2600d87c88f8b0efc3e24751877e1d425e0c7350d6a18dc379835d2311289e20e81e7144e441a5dfd1ef038913de32484f69777193c45245f18bde17c435141f583ea136a5dcc4bf0d452e8e3cd911a9393155c4e44b918592491a5b5c78916d50d1e30c819e85ff0bfc1a34b8f878209c46424b818ef217ac3ba484b8b2245ba3ebc5bf0bce0ec22c3c01b1095) (ReplayFast.packedGroup 6 0x185410790f9073a08a20e7c9c50f2a26ac3e686170ab2155c8b784e30b2e054c21783b908ae18d40fe8201039e179460c8bb30c2907f64d587cd0aae1e544e286170ab245bc271859708ae054c21785510bca30640fe839d04c218523e6c9ab0f2a2c6c23587cc96a318bc44e4b1b88b21e524e2ca310f5a1e524d6c027232526ae3d9898787760f0429c90108bcb1b1c2f247b3877618361de8ffc8bcb0e043d98323065a179430649858c722c4a4bfc3b900251e5657c8539163919861df902e8cbf457c23e442f87820efc21790570a722c6a32ec65d138a26b432f89868cbb19744bf865b13091976330865d13551ac61d680950d621a7a210c421238e0fb400684bb16a910be3d68b1a826f42b43ca842e81ef04dc07b4b1d877e0ef48174b1b87820ef481c83bf077a1b848174b0d8dc240e21c4c38904252be61df8ad78782415a566c4250ce129e601190c494630ef41e0903893db120422c49b58c922d6a4cac46f16a1122622c848908b524963618583170d0d3e1a783ec923f0ef41df83bb0a0a3fe248bd0ad0b7e1192217c037092e29e4235842f0819244622f8b688a5b1c5458b81ae885f14b41d841b58d860ec421781b4912b0ebc29c862f23cd17d6324921f0bea104212bc01904ad1ffe2c4916e8f6320a43db47178f621c5c0f48f8c8ffb008488b47d98c76457a39fc5eb0e7d05363db89b50cd901de0a680768faf162c60b47cd8fae45ba3d7d19713621e9434f839d17b109661dd825907b11e2600b80191b3d1c5e0f087b08cdb079c33146199b5613d46cf45f5884e0ec218fc557063d178e53a812f093a16fc5b080c102f616822f0c7f915d1161e4df853910e633cc1f988fc8aef147c45f437b8cda4512121c307154e168203dc239048601ec1bd8210892b01746b9444380c2017c6b744418c521a7434f83a78bea1e92178c50705e1010600281db132a33c46e48041189d08de905911115ae08da1c2c8af21ae107c0f488950e610db634386cc86c71b9c1a2c619220d086e27a925283e318ac8a4920b03e210020edc21b03b60d121a0c1e906810d160028dc885f713a428b910685df30fc34e421b843636e46fd86390392375210dc21b1b710b9e3438a9c843701045d481e30cb200640028dc905ce086c31283071b2e018402e8ded24ce360212ac3bf00be1892103d21724d107c628b8bfb046d076602f8485112500161a281d91b7200144ca804119e100161a281d91b72001418a81f1053207840d0881b039242946ea86391bf61bc466841d985ce00d40de8005062a07c431482ef032e0a641b1862504aa37b448882110426017410a825f246a365c48b81a30746272c16088211bea076494182fb040d0d8e3148a42868b00641a242fb8c723752173c3bd07820bea002c2e7000a07c41a280010db50b9e1b1883f21ae07c41738cf11baa0a6431c81a103d237ea173c363107e435c42383bb0c4a0db46fa83851bda0954020899505ce0e7e0f08192870b272c6cb805d039224421b6c849108e07c427a928311a237b21b1c1f1110a0bba0f8cba903e2380a1a2c01b19e10bbe4ca8cf1008236e46d482ed805228c2173c99504bb0a64056425580be244210dc62b103e20a40d081c705220a641608254839307c470181c91bea13d410d8de1006e07c470184f5043637840208995004218a45bb891883932d6402089950c56078410d84ef09d2356c28b8e05152a49ec44082c90391086e20c8041132a07840f88e030fb208dc14c8875039331a46e441ad870a1c72020c1f11c0618ac0f3801b083e010441488232292482c45784b71a4e19942778df50e5613a45938e050a6e3782020c1f1079619643218b8d058209740d681c9008237220e4c1f107961964321825d036207245c682c10f6e006c0f38e0318023814154821b1bc109765c682c103ce19640f8862b051637246008e0504ba0aa61ba85d9225909760f88e03171a0b04315828b1b9207243db841f0036079c1e586590c8637842188af90352086e10d914924162c9c38b421b8456211c930827a83931edc5c6836d0582107c00d81e703e20f2c32c86431c0630c43158629052207241768dc918020a5c70280290416233433186650f5e1ca439687ff225a1c8c08c8de10a2e289a0f8c6290d9618dc5e4863f015a30c461a8587052207c46dc82ef043609746f682a90f6e08ac24a8c3f0d3d0aa620f81e9004220a441187df241622bc02a84b722b2199408b84ef08be1ca407986f706c615dc86682a884ab0a2c6e4421b883e07a401083bb15461b3432a87e1104244e4459805300aa28b45c6866304aa0bdc1a2821b06da1f3212ec3cb087211ec17783f705ce1b2c0f88db90c6e18fc100858705222f2405681e9004218ac3438e0704ba1114220839f123e37221cfc70105f72d646fa425d883e456458e8b0d10da10143ee90a511662c6c02989c304b90b9e17382ef9bc207c46dc86cb015a107c5e4802107762ca458391492416278c3668a351bd90b9e28b86cb03e236e42c38291015a107c5e481e900420b9c6c082ef001a082c59442ef8b0e0a4431f8637079618a41d389750822104c6fa860f0aca4684492856709061bdc1778ded08b61da4079821104260d8c91a42ef8b0e0a4431f805f11f2381c3c489bd133a03aa173c5170ea507c62c382910c6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c2c344219d563af401d83c515f210848c689bf1de92c6e0f182fc95f3008457c88b7859222da57cc3eb1d9110861e28ef70d86108256bcf071db62b5c56a8eab1d7a08de01d8f0509ea3b344ee8237108d2b9e14c839e95af0f145ad4ad586de3bd2551c1e115170b2417e4a8983c20bf24abc51f12ad2a1e20e81ae8a5b147c296419381021b343538555104222bc2778b63032529be1488bd0944313d401082991aca2882535cb4722921b9e28f8a9486cf02040f086cd05fa208416086e705220d9a532c425114d293e1e187f6938b00b4320924f138928c628f841d221e441a508c2ad05ba295a503c02d0a2603d24e2c02d0c8229dc0218bd289ef00dc27b43418a3e0d024d7c03714dd15a61e28ad486eb194c2a1803706ea25d42b4872285fb020417e49ab8a3e2cfa2a8d21723b1086e20c821a871f1afc14dc63b071d001e01480068407080c85d82e1053618042a8475785321d5a4c3c341154a0d8a4c1c0810e3125fe5ee91470325253635f84d8929342bc8528401140e071a063c6370d72031a49ec2c11585001e156800681fb1ae401b8a8901f9247e25b8b4b0f6d22ee36388958a7200dc545488f8d8e249a0d3c637034d21be277856b0e39213e241814c908b19343cd85ff0ac214923e6ca1100d51ece0e38417111d1e56361848108fa140c27d886f175d12ee25d8ae68e3b14e427346f3882e0762330c6870af22d5a32ecbb10d3917ce09d80f08b1f02045514559908a071a2aac08119550efe148807c87771afc275807116e9073e20e8a6b0f6d02061dd8081077e073c80345518be631120e7c1cf01022c72292c71d1abe1c9a0e7c1cf0a4914de24f91f288af115c5c5452581022be21b0d0d72272244a0ffc3611266116a040c08103fd13fe059845881031eb404044bd859a043a23cc6bf14ca162c2754409891630ba1dec02b08110206040845b0b0211641de84090f6510be18e827a88130604282840907dd0ef61dd83bd00563ff2216c539030300ac282818107e910864df863487d726fc67943e992ee0fc21f1c581135d0ee622c845b09161f5a0fec62f0d3d073e4df850508d2020604087cc839b19048af4081839e0ee44278081098610941f583de810311e442781cf010207f41df83e3085e073429b852507d211d426284c70012108473f8def12da12f2210c6110c7a140c2168420897b418406284bc88f3213c1dc81cf08f20f7c1f14479839a11e21efc0bb09860f7c211858f09cd11e6365884f039e07f41df853707d2130c262800912da197482f43e987d2073a1f1c1cf030700ac2828182877307f41de83b90cc10f065a685050b7e17a48eb43b9839e14e401b83b910e6103431783df09d10ee629c8bbb07be155427341cf877607f41df83e309760f0480181cf017611e41de8ff9006e0ee45bf43e389fe0f8c1df83bb03fa073c1de8ff90782400c01b8873021e1034324843689ff073c0fe83bb077e0f0480183bd1ff200dc4398895081a18bc2f6898f09d10f8e1df83bb03fa073c1de8ff9098615420e7c1fd077e0eec1e08795200502060fe83bf07760ef43e681cf1ff214e404083bf077607f41de81cf1ff200cc3e684bb077202ec5bf8478839f1f342828081097613fc0e783e30ab200bc8e044ff81021294379863909fe22ea379c08103fa0efc1de86f3094640b2379c08109760fac3e681fd077e0ef43a984a510e20e5c27490310c5628cc0fe83bf077a1f3485d8fcf082a0f8c3798be891771f3404089d5169921c62e28982810302043e6c1fd15f11bce1df83bd006213a47ca86bf11ae40ca216c62f02f61d1c1d1830d23bd05ee3178b2b085a1bca040c17b0f9a21c40fe80bb07720204263875b0a0a22ea3adc02f0eb502ee2df85c509cd020601783b109f622ec5b0816f010202ea0bdc02f077205ec05d8081018121c629c884f83fa2c723e6c1fd077e0eec1dc83bd1ff200cc5bf847a8f2b0ef429c8ff88f1f0ec42ad85611175196e019840c8103131c60580af0102004a30dc6c7070118362638a4e83fb1eb41dd81fd0c19154601b840c86bb16d43c7835d11a507f63d681fc885b0d743c741fd83fa10b451884ad08de11ac238802b169a14143eb89cf12d625fa29fc567139d10b624c87ad077618344ca87ad07820ef40fe8455085a40e227fc42b146512f64a4893d0cb6253222bc00d166110b627d84e6880b130c21642cfa3660b3a0fec1fd130e1ecc0fec46b08de07f4204861b22dd0fae0fe8559086a0fa629c81fd080a186c8b78af883fb07f42e28557076214fc0fe83bf07820ef41f48471123e40aa1f4c1fd0b8a0f9c1f48a87109e45bc23e41fd83fa073c1f5845723ee28e457c84eb0c5e18ac207800d10e1115e0e783eb004e471c3148cde87d72c740fec1cf08e211bc0ff916f0b2e157401589ce839f073c0fe81ff87820ef43d6903883fb0efc56b81cf8bde073c1f58ce4839f17bc1d88525163a17bc22a8456839b1e544d589c5039a17bc0e781ff03fa11bc22a840908af13ac1f5c62b146507f64d589c5039a17bc0e781ff0f2a07f42ac84090fae26ba0ffc55709fd07f65a789aa839f07344d584bd09762d3c0e684bb0f2a271426e845a839b10bc3ca89ab138a1f342ac855722de073c67d86390b2e054c1dc845907d6004c2f28c1903fa09840e681fe83fb) (ReplayFast.packedGroup 6 0x20417142578102095a1f0c08107c129560408c52895302042544a0381022c62055c081015526be0408a5c92cb02044b241d78102075a36dc0810db5000e040800290b7020442d4851810221424a4c08116e5143e040850e902f020440b46e381021b8a36ec0810db91c4e04087128dd7020437546d781021b5a367c0810d9d1b3604086cc8d67020435946a781021a9a341c0810d05189e04086268cab020432a462581021892005c081001512c604084b090d702045ea47b9810243da0f8cef503e23b6a33dc0190caf02043dc447b845629ca0f8c47b1d56195c6798efd004207c477442038a76080a32bc0050d7a225223dcef50cb23aac1b78cf31db602b477480111d9a0a6423d460b8582175e29d860088f7106423d839e881f0b044a4403f8bae1ea2002cebd000a0f0c7788657007e3c3c756868700560204313801904aa42e470f42378a2621aa01fc657000a3bc47558237081e19ec0e4860b01021b344248b1d03c6280c359910b0caa429401f8a551d9e00dc52e84151649182e77881c9010200ac3668849140615e4359910b0caa42940f08c010c1626bc7634a039da62774786496d81023b4c7778f030592147c12781e30ab2226c6a2865492131a1c545467b9de219ec343863d078600ac289846908be2a244c682c900be1c1e85c8e108cf73bc476982c915f1168e20a8670881f195c11b84cf072a3aac0028ef10b46297c207808103c20064100867b1e1a3bbc5188f02881f3aac2d180050cae08dc52f8201010200640f084cf072a3bc4207867b8d0e0db42bc8a8910420b044b681a0881f3bc47868f03006e0724040802b03c22e4452e862b082a103c48484108c232634597883c8b4708dc7558657000a168c778460b8a3e2d9459d84d48b4702040f080190b461a1c1b68a8910420684148808105821a1c359910b0af20a1c18a89650e0e31fa2d1c9af0392168a1b0c87706c222022d1c08100563bbc1e18655215e15dc85c8e20846f02047558657000a3bc433d860b0b4608dc77883c1007f020401f86110d0e0b2432a8ecb0f0a3b1a308cb27007d0f0621683c30a720f0443945a381023aac00286570cf6182c77885311df63bcc77b868703c6297420a85a3083a3b922d1c02b114a337c484862b172114c629886c7005614148ae90bb0a5214d42d1861119ca10d41f745318d8e10b4282915d19ca42ec29885a28c17001432b8eab0cf63bc43058a031df63bcc764868703c62a2a501cb350009182e31e83c30c1519ee0408ef10cf6280c59b82379df63bdc7648687046d2cde778808103c200640158b850a0a105401f836d0fc2208402a925f034100fe00c81e11da600fc7864a039de2280c77d8ec90d0e2a8a33dc6391de219ec34389af130a3b9404086271116195485787d3878600ac39990b91c2d19ee31c8b131df5002600487d30cf62e0a501c6b91681195e78386571d5600144868aa71dfa078c5018f048caf195c78346ed81021bb232bc0051d56195c59b8f0503c2280a32bc6390cad2e4604086cd1042078400c8a89195e06825c3c29918352de644d8d4495af079c17e4005800a3b6a147c41715ad00160028ebc83eb020434381f4800b3aac0028913051d2d8e5bf8d98964b2d8c208496d85220a1c18a89650e061c1c596896d16492da6230805b21c1244e78480811de20db489c8687152e435c4894b638a2e31fa0fac51f03e90a3e1478f0696b3105c0108ad7928e20c2147cebd15ae0a3a593c68715112be60e48a88912f105c44b4ad7800a3bc40e48eab05822a22147c0051de23aac1478efb10b302041b68587a2722162147cef103923aac14780810caa42942c34a0196fe365a2c3c1e118023b32147c0810d9a208456b821684df020450041c98d0e3c22024c8b31d96012476340fd8a7203f2002cedb1e0e161c14781c91de23af475580051dfa3c1413781e3140708cc766400584de001475e4421878a267a002c4211dfa00841e28ecd006e46345bf800508c2016c45bc41f090d1c6627a88ac8b0f0a3c0e482c10b0e3ab47608ef91e02008436181e319e6071c414914924162c9c44a8eec8b0f0a3c0e48eab0b0e1c6475c8ebf1d761cac5bc8eb10532280a38cc1c9051e3aac2c3864319e63bdc1378af90e31161e75e86b70d962d6477a8587116e3ba25acccf31de92bf6230805b02450a3e0e4828f1db62bf47834b55967e3c12137c6c504dd2bf67788eab15fa3c145a7c4f50042054259fc4f502a12bf616086b71d7a069c774851f24f50a3e75e8ef503920b04755828f16f23c143ab8ecc851f0a3c77a426f866a09bc14640d589de15ac06a4ad785220e7a0e4c1c91e0d2166410891282a321643de845d08960542147c63719e507260e4828f1d791086774851f1dfa2e44766428f851e3aac01d8edb1dd2147c76682c924f50a3e76d84211d560a3c321803b19e61c62147ceab0d960a3c8c68ee91dea22de01080ad03e3105c0f88b288e333b947798ef71d92078c20b829912fd00fe164803e88f707c440f44219db63aac01d828f16b6008476688b71e090a3e1e48ef4846f0a64164871883932b5c2108f071d7a3b6c75582371d5600ec77e8ecd0042078c1648a4d05220f148c681c900460a3c59441c99de2072423d846104022bf258ececb13ba3bfa210c42107d63be2210c4211db2)) (q (ReplayFast.packedGroup 6 0x1b843d683c70ee20f1c5ad903b00ba2a9c7e8897b85321bb21d3c7ad074d25b600c8864874f0e9c37083c7003221943b8ce6d168a1dc431a486580ba26321d3c7ad206e33b4623897a86af3bc40188393009207241d3868706ae3a9c7548a8710c90e9e1ab862f1df6193475783f71e1e25b428f8f0306c7078c20e8363195e15ba1abc35714861a1c53881e30fda1954852862f18022e441d34a718c9e3b9a521c64f1ddd242632686511d8121963268eac8fdb19343278eec89f3193c76a43578c9e3a8a0e4c03110ca1fb47788031009207241ab84f91d9a225c137864d121126363128b289213078c78385598a3e093c1648b790ab1225e0248ef489f3290c77443a78c9e3b1a1abcea71d3e1934328864f1d5a3a74751851f049e0b2442090dd062a0d5c43e9106870b194475d43578c5e442c59e41c986ae00c2024c0310c9a3bc4018898d00920e143f68eab0c5e18a452181c91dda0e9c44b43858d0e194476141c9948601243f68eab006218bc31481c9113a194475941c98d4e18bc31483a7083e07a41c284f880931fb4755898d072600c431786291de20724521889d00923c3c7768edf0d0e2d62024c1e300923b844848ec48093078c317802100920b2458d86871dde105c3d98bfd0add290e327803083933aac4c680311de2072411f498d80620f64432c6511d790f66018864d00620f644324897913a3b7a432c62916223b6a1ecc0311de20e4c3f68eab0022193c02483d90042078c58d81c710ca20a444b8eec90cb00840f18c011052452490592891dd10f661648f06809300840f18ed11d8e012420b881b10da19541ec8c77087a01a23f6c3931df9169e3c286548adb19443278eb489f3064c77543a78c5e189c432914905f713bc17d43938c8a00c21adc1e118010d5e3178a708497036c4d0812906ae24ca11fc62f1721075602d8d8e83a3150c8dc4031800a0e4c018403589f21eaa018c1d10062001401a8241047a2b4487a81d5074e30820e8c005006a169c4c640798e8a2e641254031800a01e401886bd09b200d40e840798fda3aac018800506b600d47788ae300f208fc48683c314863bf477a8f07047e0a6470d8ee9090a15dc89a80e710ee21f42b682c71162433c36a827b06860552521cf0b1dee3bac70e851f0dde00745b1407995c6243403c8b1d006a2cdc02f8a42966f01e470d44ed89da205a593d14911161cca58ecf0b1dee3bac70e851f16390d6e778800500623aac3f68ae30d862434139835a95c724345718aa71d8e3b447678ec9164e3b2c1a0c72b06812c9e28f80791c222c7600c86ee95c7004476649a38032242e28f806a8d172dc45a343ff8e5607a4332435b80562d04282835a868b0d1451e403180620e4c00242498016220437590bf082e28d432b403180622b8c75582491db508fe1ff823f0d16242c4d1820e849300147788f070042147c12486ef1c352b8e3f68ee894870a6400c86dd14852b5610a84b0945321d45e24a1b8046082a500c8851063189442346f3882a224a018c0311de919ee02f865680633b6c77886f3039219ec0028eab14523bf44188031143520c61e480211dd220c42308a00945319ec00280390a72487c3098a288de719ec0028ef119e62b8c75583eb1db6008477e8ee90de6386a50dce1b00be2a72178c2b105e119ee76d87ed0cf6001477881c91dd22d1c8a4824911b6386a4c6c2411436185611e861491b712148dc47ed8f2e001233dceab15aa19ec76d47d380be1b7233dc0051de2008403c8ee90fda386a2d9c6870cf500160028ebc83e30f0c31e8278800b3bc400281f11d550a0e00e885a83e3072413740058fa616cc00281f105063aac0f18ee91d9a0db440d88da86db4294857879b038e0714160822b0c022ef4351428386da3bf20f8c1f1000a16cc1b683c30506343246dcb891e0916ce0f883c3000a18f42d947d3800a0db47788eab1dfa1f4c0e483668fa700648e44707971220843664543a15e19521b6c54303e218e40028ef10fa60db47558a4f14ca1c1c58e8687107a13bc78282991dd2236c22f83ed07ea105400a894691b71a1c54b90d7131a000446d4b2588a6221c36b4b1d94ca18e477781c90c4e2aac710894d805e049a383c63907863b4c76386870caa189c01590af11161ccc38349138c4a2e823e9c1f10c720f0c8aa80048a8707c431c80051de20db44a68efb0d0e195431390af111629943e98ee486db18e41e1918e859b00dc2a1912f0552487c86c811d059a28a2101c51706d907c60f8820312263aaa573c6870cad111e22385a495b7017c56d4ab3a2161b3a101c1f104063bc4770868704de3a82101cef5040607c40028eab0d7e3bc40e48efd16b22254774420384063bd23f8c78715662a641d6420383e2001475582031de2072476686a721ae1fc45738f048fe31afc1e487f096331afc4934af9a17e1a9a545c62510510dee005887483e33b6c0028eab1de200840f8837b1dfa3ba420b81d91c361e6c12388a7841e3554539437b83e200141e2918f06f6190a295c655246e1a9a1bdc3c5231e1e6c29582a98a8600dc4ba42838a86229c15485ff05b20dea0f8c00503e23aac778828300422d547784a5d856e2f42141c73500421af40a884ef17a22f0415b879b012a1c7c53982130d5e0a0a1b6c2e10e450206040836c85c7) (q (ReplayFast.packedGroup 6 0x1804522855b117a116c23988688e6f269c39b4b9d8036389a4d3c1c111b3006c79e478980363d0239bc1c1026638c40e0805d0f961b8c574851717423d0430086e585822f322a0c01b0f11124e79e801f1b51108e7a0801f1b590d565ce8892850b2d8c1aa828503823d2c19bc4230dc90a160e081210a82005439b833709260a14307837714550a1624982848e6f005c6d0454183822f446098c1710b62b445e682c10f5a3d3c30085170a8214bc3808995134d0d560e08c21003607045ff8b63182e017413888290dc607041e38b3b2506267c5ea8629078e3d3c7a6873712e21e1c3cd835511b21a725ffc1c117fe30863d68f3497ff006c0e08bd116c6304c0e08bfe982f1eb47144bff8dd6002c56887db17aa4a0c5ff4c138f5a36825ffc7ad1c521cdc5efc1e718952f561e387ad1a1a3d3a5e8c05900ba35c25e7d27d1e91048e20b823702452d1e5a38967a222452428f89669793079c20e9107171a2f1602a85170582045c1574bc1802e36b25dfc41913c52ef602c88b6976719246eb4ba18036095a5b1c1c114e32a9c79748a983ce03145df4489802e1aa2142c9950911076e01582848383076c58681c08feb404c3fb901484af10642fc8237973a304a0e0c6e10fea08dc0ed8257003222a45d98e8513d62ca472f914919f6120c0e048a9970622a45ac8e5e915319641e3805d16762d64276901518a247323fac23703b6095c3708aa711523f9c00c87f491531b845538b8317791fd68e488651ca1148629088a90fe908de0ed83c7004642e40ed825714e22d8c00c8b5900462e84731847119f6116c241856b123245248888236974301745d0886509da157c486908696c700640ed8b8304ae2d645d98e6294e3076c12b8b6300322a9c0118bc1178a22044518a7108e233ec22d84830ad608da5e2cb070ff2394a5e0cb831c962ece40789189743203c5d94a719f8e219472540f789de134407b41899126228c0c4423797de062620a818883b7095c1e3823714e2076c66a86e116b237420edc237078e335412b823714e20f1c0b48ba1078e04cc5e081db178a078c5948b070fbe233c57490b90a32107402a8d6d103619945c48288978b2d646e941db878e076a5e0cb591bb12e8655383c719aa2d646df413395a2276c28f82c9187621245f89111026529c611b8a71078e3352538ca7104ae2d645d04bbd96b23f12581c163022129c602c801d0855221616481d684db1934136423784ae2d8c5538a71110a08dc5de8b0300322f043708d7c978321943708df296072f046bf801903c62c0c6c28b07119e2ba428b841d11e723cc3324bc1803201741e3898d09da2cec62a8d0d1bfd2ef644282371b8e25b46ba488580b21e5600e85958c4a246211bc795078e18e48e682371aea36142ca8d7d03c22c0a11bc795078e18e48e6805d046e221400c8ad10b2a37da442c5951b8908de02e8795078e18e48e6888500320f1c31c91cd15a213b411b8e08910b37344ed80190ff11e5602c801d078e18e48e688850b2a3fa456884ed046e42022cac5950d8634443ca84ea910b016400e86a913b62ef4276801d078e18e48e69093046f00ac28982370ce220b420a840b179e224a276c625108e0a642768884977b016400e86a913b60f1c31c91cd1fe529c65b18e6316c62a9c12b8a71177a374c3c48864977b007442d8b291f8e2ecc370900e97672ca459d901d00ba2ea63548bcd15d20b0428b860094e32d8c5538a711b7e1e241e38b3b1bb2076e0ed91cc97431b848084b998b2a2ffa5bcc625103d2c5e9218b1717a51e5623585c50b2a1e525b8cd6716db0a443764b6384ae2d660108b458832278c48c4b3d804207848dc84191385169627a924289cb117427285a493fb016402e8d7e93d700845b643bf877e205a48bc64d06d923ae3548713119e15c2425c291109516be09b8917090242b212bc7ad04ad123602e842b84e22462211c02708e2108c28583ee850b18e44a289fd050904de2328591122e125c8568033026e16bc20642578032095a1d3c66f232a180212bc257161a10ac5bc8b7084af10ac4f58aa7074e2d6412b8b45091a2194726829911d631ac066448d9cde3f4c02e897a84af2a9c486848d167a0f1c7378fd300ba2cec37182570dda41143c68215052213bc67b897d16fe04043374977804e11c44bb8bde96b310ac5b18b70968b39cc4329042885727ac1d38b45154e2e845cc8b59004e11c431c842a97432a9c5cc8b831ffa2dbc7068b7297330f1c5ad90489707009c2388cfb08b618e41db83f096e7002c9414b599faa2dbc7fe4b45878e27ac5ad83a7154e2d1435e84d91ffa3f545b79048968b2a9c1d38b7916b127ae00c8b44891b396c4328ffa8857123422d89eb07e2164421583b095672acc8904b45968a2dcc5bcc0591bc12dce1d38aa716b2191c5b8c98d20812d8e02c805d1af12d661388fd51876412a5aac1e304e212a44148291038e212e1608d668abf157c31491e9004e212a5a2c0191689157e31491e9224633ec1b4855e968b2c343229041167b21947384087805e29d424e80868aa30b240f08550967701745684b0d878e2642425c47112ed0e9e1d3864f1619124e249884a966f01645684b1da2b2482c5944ae3954e3f42568c62518752a2e54581c694e3007442d89188ee301644c643a7874e) (ReplayFast.packedGroup 6 0x1a41a3887882171054085472590ca3f4a0ccc01903311aa655586268ce7206407845c183c626ba132c3c31a1a07c45f68ab104c9169600a87be859b0254116cd530759077e3cd86bd123617043ba419983be3a1c11682cd00ca077c0cc92050e261bbc85285170b4a19343cd86010582427c11588a68b4b06643778517240a1c4c85283f70c8e1e6c3008a810582427c1158a730d461ab425386050bd2173c87c87908aeb2c9c313422d845a01940ef92050e26429436790cf20fa21347f4422d80ca077c90286c50e2642941164199a40a066482a81e30aea416c48b87128aeb066482a920503c61c4c3ca90a518023f720ccd205154e3f743678713219e4294426905b0c8e13b482c85a503320db2207c6471019077e166806503be39f403087130aea19cc2078e8e8ce701843678807026a09c4414881f0d52228c2bd890b1d2231c40f18b550e4a3344254819f1cb20b0c162824d052a09d446187cf0272146c5a145759cfa018435488a30aea1af446184d90a2e398c3cd8d2b15023a522bace7d00c215ec4858e9687db0b0416c82e51726087c1d641df859a017440787f90e26220441983ed03be15dc2ba8b292111077e02e871300ca077c2bac64d0ce512367ef840f83c6245a0efc80f0e96103c0ef8b2920c5077e02e8713049e34cc0ef440f96523f7a1f6c065059a01743fc888d11021c4c20784850aee07642bd848d082a113422f87bd09de0f3444990210c720fb2207c83300ba1c4c3a5840f0aea224e323867383c20db22d2c4151126135c24185171a7219cc2ff45758ff2228c440805d0aea1694276906c8b4b203c42389dd1a7a077a2bac5750c721692207c05d0e261adc31b89530c8e1cd43cd85ff0e3e145c20749538d6e017438987dd0ff2220440788471052059c4a9884d167a402a4a9c05d0e261f743fc8881101e20a459e8fc28b4b3f942ba802b162d15d67f28fe30b4a3f0a0efc80f11de211c414805d0a3e242c2ba81de9067203c414805d0d8a08b619a803b051a0b04148909f045608b2246c57b10650b36032848d240a0b347368953131a3a123cac6250f29254e1e29205136a2a9c744897b1ca10b36032848d240a254c0328aa71256048412a88651052211c81b8fe709da213483a90770ca60b324a9d205154e254c12a891892a740ac7ee83c5136a13b482c492b931a41523cac8290f291236032848d1cfa22de030842a9097392c4bd8e64859b2434166479583c61e52417cb9b05191f9e20a8bba8f2b071c42584a886b73f5c1ad904e8e6f1b1419a8b6d05191bfe1e289b48cdb08ac93143bfa4d644648ac4337877e1baa116d131102d077e1648c0121ba2f6c38781df04590a26030805d21910a161e28deb136a37ba032c6e100c9048e00f81228383007c32b4147802e106a092c017018a10740f380b792561baa032c0651ec2049405b86e10382019477a40b78b3643345cb80b704ad04963708065038204941428ef4824b095c0e08065024a1b846c98e17003a015c1e384ed15a2263477b8ef90fee3bca092c1c100ca2a9c3708ec880cb01941428124816f0ce41da80eb016e02340a34285a19a275c04680ea824b0494755812500ca0a141448cfb090611c422d8591004e25c448c914906ee20ba144c3371dd10a160928065050a0a222d7d19505b20eb2190c7ad1d8d0a261e3899f1dd1019612b81251d5619b41e38cd504ae0192073c2c901cd0196336812500ca363c1448b591b210a260108bb3215a365422f8b1c80cb0194142c12516b23b6a032c01d0cda049439b80650dfe0a1476a83211dce2c1c5948b6f03c6233c3c687df144613c402a82890cc90196092866d003a1cdc3ca866d08ca15ac8568033092e007403287e703c6067c40f911109b6145c20684c30b5d1f9e0928efc80cb19b4856845f024a007477e81e31db6456420f88b710da01948a8479586423b9c77682078592081a39bc3c717663b541908b6f1dd61fdc2a88eec8cdb095c33646a5925621da336c66d024a365a336c257024a1e5402b8e1a874f00dc0934321954e3b1a12bc3b501d631844bc413380ae002a092c133161a049209bc2c910a104ce099801521a20492099c125129a04dc5b181330382095c19083a71b3e369c20b89e3105223343db866d04561a9453943a7824a070402c87130fba189441486a911022f247b44321826e07041e391cd0fee0c8402c8d9f0c321f42190c65903821aa479e92830641095e6d68f4100b2095a09bc125026e00548684137824a07041d381371e950e9e0928b6303820e9c1428f4a874f07041d38dd7215a2ecc22f87371e8236b45de8bce8e6f42b422f8bb303821cdc56880591b4e474c61d4737966e367a1d3cda1166e3d3a142c6531bad04961428737024a11c467d845b090615ac89a87c70a2e07041d38f72824b04940e086f3802e36a20c4c3a303dd049639b828516c60704092802708e233ec22d84830ad644d43e3851703120e9c719418980ba1b8c0c4412596c60a1439b81c11c6207045e8812504e22ea2092c1c115a209c441486a9114636b45e68ae9024a3db437587db12a6106c20e89c2824b18e436b880522e21f9c1388847018a1bcc18a8213042208ac10a80a9024a01d2379c27b052200ac07b91210ad645bc24184990de628ca39bc2850e6e2d8a2adc3c71a1a)))) (q (q (ReplayFast.packedGroup 6 0x6d6361902d00662a342a8906281d300ec24683c901d201940e4803b089212340da802f0d860f244c6812706b6217a0dac48d124a1b0c4ec81b50c1200ec01783c90892019425b83af0a7212842cc91d7092210340e484ef082a2634583805914a6212a25bc03b091a0f244c88449017a01946ee8737096d123622481e3066e02f401d8065037a00bc246902b0ef60724093892b2006016420b8de9040210c441f448d80760cdc0328449005e29e46f48127091a400a25bc77103910d8625b85d3154e0d8401d8833005e1b0c1e48991024e0d6c6df4833807600bc093803b005e00740f183f7160e2ca44a788810fbe014c5f780c3090632fa074c59901d230921b0caa70ba612dc05e803b005e0d840938fc68ba72a9c19b8fe8896f174c25b870d8c9e0faa25bc4b70ba62a9c01d802f017a3f4c1e4806505f6004c0e480150d11174e01d84b7066e02f457183c500662a9c2e98fe68d1301844c645d3802600545bf81271b8a3f1448c846123a512de2e9833700ca00ec5538fdd1f9e0f24361802f0a72004c27484ef002a2a9c5838875005612dc7e145d380ca02f45538fde8b2b20a4466814c894702d45978782866f00ec4a68019066e119e01d80651232189412380610a9d1126032859487af00cc53c82470946174c8bd4337807602f403281bd066e40140f183d71ff21c344c681c900b2373c4c88201086210744c043d7817a019419b9005007629e42248dce866f1d2c19b88331312105c5948b07091a13cc8a4920b0d9a2fbc1eb84ab08ce2244344483f9302264219bc03b00ca0cdc419848d80ca2ca451b848c9067019405e905e8b2b263451b80610391153e1da81c8895f1f145978750891b21540e4444980ca28dc41981c8888b0ce40e4425d8af6072205ec25d017903a685c80e923e110ae224844515b10cde8178a791bd90a1602d8461066d02f600c80bc83330f2485c40bd8076253403281c9017a0a1480340bd817a06641b0c6c306b724641b0920b091902f605e90110076066405e806503920a1404c8d2f1a5a078420c891906c245243ef920b0c4a21548dc805500a6243c47b84af0bb6153c2d88c2b0faa09445be419980ca07240cc828580c216520ccc065017a40bc1b79056817b006405e806503920664142842b0af6018431c83c306b6242c68684ed21250d6e01d80610c720f0c1398be704e2145c414883f09da47341ad483f80662cc2215c19907863572142c19900ca072401d842b00b22bd46f641998332019445b81c883330a1405e80650392401c2158059107e0c541088199042520fe6f6886510822b7c41f486584f60a440f0841914362462142c0bd00ca072401d82851ff20f144da900909da217e02c884b9322373a142c833205e29e4142483380b210aa142c659050a3772406c00b1ad502f600c8065039200ec45b802f154e049c7e1880d1f9e02f47f184f5123902f601781271f8620347e786b70c6e20cc7f2864711aa10ac02c8dc30f6a078420c891922921f7c1058bef00a60adc24180c30c3e02f2419c02f024e3f0c4068fcf0a3e0d861b08a94901b049c7e183c50c9226d45bf8fe31b8626ec42b910b14511f3e02b8ddc8f7f017c02b8dce8f2b145c337478f8896112489a477b946e415239bca3720591cb6188871e870f008c3f288250e5a15ac1c3912118ba13bc54f472d9a0e2f2c3f2470d946e40121e6c48500be054400581d90dde22341e6870c850b192414281e1006e2882392c6950ef5072e23081cb18ed175e35e879b2146077a290c51711d1106e28f88e886db150c2bb42fb879216645fa89f1067227dc009403b80ca00ec0e4825d876a03ac0ccc22b01c708545be403b80ca066401d80e304ba0bec03085d706da00640f086c30c4a002c38988291102106c28284e90a2e441c48b8e5318023a4220dc0190e260784730841d11d6245c733436d88360bee00c81e10792133c73d841d05f639741b680590512009c5838b290026220446787df10ce441c5f786650cc6014c73f85db0e5a1cac290885e86db39ec17d8e5d083a00640f088eb0e5e3a0217dc0190d862c1c4c4888105f50976071803b03321b0c1b680611682106c2eb825d1095175e03086c30832006400584d710ea123628b8bfb121d106e030873686db00ec0328e7c84bb0f246ae40e38076066473886c30792048401b83af0a72163427480e3097900ee00c805d03320194005871311021f74852803b091a097459e836d090a22fc43c841b0a2e10544cc81830dda0a6480d436d8e2642940f081c7058230043ee800b11022cf436185d70a0a227427486290a2e0db4883906284bb017412e45d78bae402a246c03b03321b0c032848d0f9e017438990a503c2300449283c902421c946688b8d04560b04825864d0f3634345398601148a1a8c29984bf0f1d1c9636190450c9a1e6c4ec853b13321492246c03b00ba066412ec6590c8a33cc12e86ec8077017400588810332019439283f70f2a00ec45f88790a2e10540c1848d12a11e5602e8713214a1f7400588810d862d040f08b3d038e0b045b88fc88e4b066436180650f7e1e5439287cf8c9e22523dfc6c30f2a249c7ea479580ba1236376829112b900ee02e8713214a07840e382c100763f7c24687851fc91dd63cd864d177229ca1a3d13910922132034c485082e) (q (ReplayFast.packedGroup 6 0x70e41481c30456223a224c009078a1fd2173c3bf00120064173842507ae1e5c71f805f09da19c47d842e7877e00241eb87971f1638fc02f844905ce3eca224c3d7001238fc02f8019078a357422445a38cb202b2224c4ed1f610efe00483bf07ae3a1402f8895007616cc83c43bf912a0f5c004803b113a225400481e107ae0efc00c803b037a0f1402f86570d0e00dc5bf844912f6031484185a3016d0efe01d8009077e227642c8e8c877f006401d8009078a017c32b8687202e0efc01b8b7f1bf1225600483c5112a017c02d8bb7113a2dfc6da489d80120f1489f8b7f0f05225600c8797001214e432b43bf88c20efa449cfaf0f7241f2448c16f0285220e0048fae902f1b744238c33102d21ce02f805b1ae915b62b68030909b145c17448458c3e084a38ec71d01e90fae2bc846107d62f0c05f4831803e0542406cf1d0c7e3eea3c1c05f00b635f23a9c00317ae075a38ecac501dd1b6e27a880c8a731a1c29c45f5803e46122c2c627003e118446e44499b6a37cc2248df88a733ebc074907e87a715ec030878307a62522182c84924990ba64978b7b060a46541744009801214e43a94007800e0eba29bc021003e366a0eac06103a90356230801f04fe03545ab43eb803e0faa246c1e70b1d10de5838080804b0094895433d803e0cf21f5c46111064a3a1adc4b11b150c9618e870c82fb0acc1d6416590b630ea004c5690011043e28b8bb480131eb41ad800881fb006c7a140398b2e26da004c845001200e43d68fe0807303f400487ad007201243cb884d1c7a3a0c18e803712c212348bf88630f7100e601c810f01fb1e5c07e410f80121eb401b848d1eb6193c1f58f5d078a012402e831d021e3c5c0b2870c821f1eb4004864f07d63d74024831d00ba2584439817d22760b044188bf081fb14e401b853701f900e629c80370a6e00e43cb80fd81fa0c942fa40fd806e193c24680fd0a7216145dd843712ea043c08991a107321c7409e80f280731eb432780090092017400c8039063a1e5c01b80fd091a1b6c500906c8db71c3436d8fa68e1b20c486e403980321eb4024805d001200e43d6870d11223eac01b8299091a22148384039801200e455a926f0582077452682990e1a22463d6864f01fa41ba447c81f108e067c9318bf090e71eb400d8f3690df2b8436644e78a2e139a433c1e9083e2502432c50f0d99217e6928dcf003a3cda426ce3d007638aa125c2ad12b9012e025824a875f006c1d7484b9e2600746d8482f802e363a3bdc2fd17ae260a2d2c01b002e36c2004c3c50b4a002239bc01b00323c92072c01901c9163600d80171aed12f600c8b9c881b0b243dd43af802e36fa1b7c0170036376a1b0c01700363762072c01b1e2500263bd836101ca002429c89bf17ea457c22143619262039402d836100120f1401b8013004a361c39b836101ca016c00483c5006e004c0128d851aea0d1c04040e58e6e00240de840d0a722fd401b86c3075e163425e84e9137e0dbc072440d88720d6c1b0843910c60d842068e628edf1dbc10940e58052046c072834d83720d340dd43618e1a0d843bdc009137e001a2e0c63b0c824072206c0370a721dec317840c86b726fc5a8835a881b12d420684e886c3193c2e083608b732be41ed436186c220ba248c68720450d8639b8255108e20a433d884d106508f615985b880131c341b08009092210e411e8530892300243638439126a1b1c29c8037075e42ec2488c44908b193c45d47718d0e3dd21b0c36100131dc4004483f815a18d2004c64f00111d5e8ed8626801300242e0c6bf1129002639b84390012218c74b8e3115463952004c0090e6e10e402f892d082a0d6c3ab83df1fe61dec7928fc70b823f2a3abc67b0d0e20cc84590951eea408c14c8a08801310e458c87570e6e39541ef805f107e0b0429c8037125a044c0048415022e189c3bd87df142a3c9241fc05f151214e43bd80091e491d5e21c8b190e6e1d5c1648e970e6e1d5c164867b10671a1c84b47578eae10e44318e3115121cda3abc7370cf61a1c84a87571ee90f7e3438ff48013002435683de881b13bc2b587ab0d4e120c85f8d290819172e21c85ca847b1b1c49a417d8bee08f40be47078d0e1c1a25cc4b90c4d1cde3cb8736905f017c00580811fe91cde39b8e428b331afc2cc84e88e6f1c3439b477b8c4e482c4968873082a120c1ed886f0f551dc629c89988e6f017c32b85d38d0e3efa2e5c05f185116d623084b08b5b007c62541558b5a05521e0c6b507810efe00f83be824b015c09242f1803e2f7a125c2f10495166635e884483ff16d40ff417b8c5205ea2bfc02901e9157e1918c4284db1af4136454d861e23ea25bc01f24d500263248008869f11ac1a7435d8b960d7224fc3a5131512462f3854c81630034058448d8d7e2a32233c0270abd0f8e23783e28887016c22143098036456206dc2f101b5020e1af808284c3098418442198d82086201dc197007501f600f807c8417006c10543c18c7645921b2c63f06c90d6e29c88a506b60f0222bc05f09d910b62128639162a2e2a1efcb31031a115c006849f10e225121b0c439111d0d6e29c83df08590cde2bf87aa866b182453441b5802e3692074c03b1ec102f619a86c5105d00ee00c803b01d202f40328467066e415436183c906c206d41ad8cd52009) (ReplayFast.packedGroup 6 0x1d3c48a44a1802e368a244cb6709de24fa224c05b002e2c920afc15f135908d602b8234884f015c4a14425868e23c2209c0e91e31101e02c8122880b0164005415f88e233ec22d80b10bd2057c2d043fd88b245bc2c9899487d72204446887507f90e86363838b8036106432a90af08022ff42dc437987922642126c419049901c603884b4854b165c0ab867f028a29843478cfe81c30a94070433f8906117c56c42e1898e27543ad425b8a762dd2121cd07153e0c2c4a540978582025a11ac017018a0e843894123802e04c206dc02b170a19a421483e307621f5c29a8b4c81470f1c23889c119f502167a580851ead02660f38a30810b3c7404c8f2f00ca028c06d8f6f010a1aec52f8f43158604a41bc893506463abc0918daf0f0e0b4c1d6411391462c5a042c0651ece3dbc7bc82351e86105c0fb85170a3e3dec042839105c21b0432687230e4e17ec2ec81130222003401785f3071508d60328f67046a049c0158c3908e233ec4b8845b07d2126412183770c1e101c1f7423580ca3dbc6d7823517c2499c0928e34846b01946d781271ef6147c0ac8eaf00b21224574415989c24474122923512520564082873a81b7036c52f86bb126a3cf47b48eab0702048c19683231b521e1c15283ad05a6038206dc0a301b63d8479e8f690c863dc420b8be103ee147c7b940db81463da406d823517c208649338e310fe204946d442359ec20484032878b1ee23da47b9851f0e5643cc4b3848311de45bc11a8a8f193e181c3a6874117f1036e093802b1d5612cc19984e1223a489412283e9125211c439d9235020a0562051c0a3136e186c3b480da8147028c3638f3d1ed2190c7b8841717c217947b9872b13b201e41dc840504b5028e01c861b136e0cb419180a3245e2c4c282802b024e03c43149267217626e462686b10aba1162051cc39135a33ec28289b881333d2c7ab809901463cb478886cd2272189c8a48a97115e0cfc798864d06d71074213433f9e5a169c78840a39e3a028c04c42718832104a051c6272292028c19f82710a3e169c54a8f3a867f2f84563864284e33d041388f6c8147028c015833f010e0daa19fc33f17c2499c718436b8b4e38ba19fc3c7217238ca051c0a30c4e4524888802b067e3db45f080cb04323aa43f8805d1286369a051c6270d9a45243ef9111227200ac19f80a30d8219345f080cb04320e042af87f1047630fc34e869f0f42120c245837717de10541f7846f1456265219fc4cf0a3e06bc6038415090611648b7846f0ad6135427791c70c521cfc12140a3883a02845f789b31b59028620e81e7002e270c5f7409981423c4479580991e4a3cb403287c10a2e0b8c2418627082e0f5422c916f16ba13bc2c5801f09d2367431786bf12e21eba04cc627013238940978a751872165c2c0858b08d62654438802b024e25ac4e7409981324524051810f8a0a00ac0938a6307c626e42c58cfb08b2273c4b589948147165c25684830a0a139c20140a19ed2028478c810f06d6028c789410f821e189a053c7870abd0286212833f0402028479c841d05c61a9c36685a7090622bc89c83eb1ec9028605080a687d719340a6414f8c4e45249058c0e814f021c71384bd16b9028604c91f5013210c405040a38f82189c28b814f07a9028620e81e71552028c0e78b0f04560284245820f17ca27ba051c1e7083a026424180a7014611641f5860d13dd10960438e31084a10740f384a1135e189c35386cd08923d92250c3cb1ec6324435d83f308ce04946d24425878e189c8a4841d0b4e10949518f728893452445791390c9a109e4278bee884b10045f78517090642ec1f384588827006c4f1433f80720cfa208cc0b0eb50fae20e8b1e873f106400d85b884e3105c138433f883a079c0658f65126a26bc35d8f62824701640914317802e195a087c41d2292043c20042c388e20ef467d4295883209c600d824d93c6189a098c41d09ad046601b8127023104b62bd81310c52128a08cc037025a00ec17383c507ee09c4149811916fe382c02d883303810466010815109e207843438579152e2a2431386b30b1e1f6c86b82c505864444483839f145a31fc14a8275049a25943b085dd0a4622ac40187a70232061c027429380421542138c12d007609c4814868700320f1432b805b067d09c6173812d003200ec1e282710c9207841198c011052209c3ef911104aa1894867805b17b60a4c1f58425230631fc2a385170822104c20a8427094201542d48317023110965bf8dda87d72dfc6bb4271825a00640de871707ae00ec6008829227209540408e68825b00dc138879701ca04b422485d30c920b9c21c8273078a189c0989111072609545bf83eb16d210946de43eba33e39241f58d72889309c43cb80e5025a0b9c37f815109ea3eea212c84d18fd0efe02f87cd16490cfe5bf8dd8825b1e5c13883d71f6a04b4721429f80b60702138c7971f1d07a60308270825b017c00c86dd1406002c375881f119a0a5443a87db003207a420f8a3d0612014c331833f053e04b2173c0091ec2070e0e183bf14ca070c1df8167084a0b9c01d8273001219c436441c385ce0efc1eb803b0012227401d81bd0c92196400483c500be1f4c40f8829003207844bd8c0108920e7c0e182750b461a1c41f90850d6a420a2d1c0090b46269444986b520f5))) (q (ReplayFast.packedGroup 6 0x2a9c794425d80ca3d5a0efc0a700220904209892d014e29c405383e70f6a0fe42428f7103be039c7b941df80ca0fdc13281df0a2e0ce412e87c687f3009c0328f5907f23d6c1a38099022618e47aa43f980ca1ed43c382cd07860fdc35e826502ce145c7aa841d07da046c580826d14490f9e053806507ce015c02f8da287cf1bcc0058881014e01941fb83e70dde15dc28b82651ee50f9e03283c31b4604947aa8639239a23ec7ad40a780223d841f380a711b23dc479e80ab89ea1f42053c3e70022057c1208f1d014e0f9c2448493015618e42d1802b0b0502ae379862500162f345748da900a3145c16086eb0fb61b5c8b880c501560fe402880528b070fa427483fd8c0e12641fe453380ae36a2249cda9024a3da20dfc3e915fe471a028c051037e045c58180a881570b0402b80170dd61f6c0628235015606fc0b19251009d12260088f6087cf00447ab848500be3d8447c8f74821f122400a8892814f043c00883e71ec214cc7b88f2f0d82032c1c08f3d1d56213405384928a673d8427d853309ea23742c180cb1e5d160e0b680b487cf043c1fb801104823d841f38439010a18e491e8f2e87cf0fdc46e83e7010a3ca426cc6c109b10f9e02f84850c4e23e43d58f3307ce2aaa299cf7915b63d6227dcf4315b63cda087c10f00223d847b98f3d13563dc2274c02b08d611bc1bb882d076111e656d8f7a821f3dcc008824107ee043c21c808502ce1b245c181271ec2147c0ac8eab0de61782087c011021e3d5a117c22f0129043e242805f021e3d9447c8f7a87cf0c1c0b6410f91ba0db47b04011802215ca03cc3c90d7e193431a807908f2185c23583b880f313ec1f383b88023004448e807881171e64087401180f20024120801101163c5c27486bf0c9a13647aa852711ba14ec13245278d9a195489c90af11660daa274cf171eb613a459a86c302ce3d5478b8f5909d7107446b44e99eb6137646e81368117004403c80090792090427486bf22e607c42d4826509d6145c299852709ba15ac2c1808b0dde0ec422f801511c20fba274c485079616a43618505162213a45678cb31ee63c7428b872b05922a822d4c8dd0c850046008824100f216a446e80350d8e3cba335c56b0899190e01588be8b5300247948985010915ce0048f4a80f300247a580790dc23cf403c85a90792343412085731e2e1d84321801b00ba0f246868713214a14ec23d46438d86190c365801b115515ce03c83c90b52193402f868516b6006c1e48d0d0dde15cc28b866b0f151a167b4801b049119ae33787b50662077a23dc6010bfe0b04335847b213d16a679e85a9048201e417d804900ba3c747b9801b15a116a603c801180223cba03cc0790b52237479e83bb1d56196602e85e580361c9a2d4cf3d00f21afc1c5421984321fc203ccf3d0b5201e44968f731e5e006c46e8b3b1d560cfe19f84ac8b533cf44968079074216a47ad8789049916a61d081370b523ca21d0c48503a101e6120800904e60e843b880850c8a031c46e89b70bca01e436389d887431b1c139824100120f2449380850cb2191431a83a1159d01e6363807907721a143eb492f8dc623aa496c2411e3924ae3438034923b1e6448e49278d8e00d248ec009021d245602c8e1286833a3c74b83411d2923ee01588a68b8f184c32b44eb8f361b0c2e384ea9157017445548eb90ea220459148e98a963d6a244c485091123763b88f56917f15d43158034917b22f422d916f09321a3a45dc8ed062a1cda45bc05d00ae363a455c00b10ea02b420b89f909ad213e02e884e914f002c08948a59fc61a1c7fb489d83d2189a089c88102251a2e41689948b9f016c6bb4035890a017c01a868a813f014c04f8bee8b8f173c2e38bac912b03146fa489380be1214447c5790d0e2c9219fc33f19fd095e12b90cd08e62e5c2cd87b5076a0ce43c8817e90e3015c276484f80ae36321ffc41d07fd0dee1bd8d26909b1fe49414813842a0c544f443a9842a0c541d4480387922dfa155c43d05551ffe70b80591af91fd60118a9f24ea341a04bc807219e025a3e7c62504aa1f3a038c6b900e233023e9c05d0dae20142be850f01ee01aa0afc3c708e233ec4e0815e8f9b0d3c07a87af8ace10d204bd10b063a15f4904809717e104e62bc8687077d025e04b81388f43015c3d047a78d6e2daa2e2c8371e6911de2e284768f43031405b479388be12c23c5c4611b511da62e285148db7166c86692810291185602e86da8c27015c02e8d908483194412042d780ae32a2120c2411a06184c16b86148ec30bec37081c88eb70024817474f88c201f23a6caf906111d065bc8a3c8e7f002c4ed47378a3e204a393c41906ab0d542fc44a38af2128a38bd05d05ce3faa05fc46100b602fa348c6911e551ac67928d9d1e52305479641758bd205d22d0c7ff13d9126e2d0860909363032287c50f0f251a461738f52882310445b0467f8a6e3c4a070c39b01c114c608785308cd302bc047450382f20cea260c4c10d210eee2cb83ba872f18f42818b49072e0f8c1a7858b0a520ec22f9c11707c310641f045dd883216e22d9c7f913b512ce34c84b281c30eac16980e08b531cdc12645a78c4e13d450f88368b472f444b48d888aa3183c4de4535a49615da291c33302de1384873822f0c3d139e2709235223912f635d89348967) (q (ReplayFast.packedGroup 6 0x13768388019114d08be2708333046e08ba26bc02b09ee40ba1f8c3c3005642e427b826f0c724a8c1f88687212e315c28f878f10150fc61378687005613dc826418f80be39d203bc02b0fb61f8c029804f082a045c1f8818f08be01da269cbe11ce912f60f081d28947189c4458655215e1ccc2518e98888b10740a3844509061652250c05b094511e615684788927005c3a943f98c8200ac1fc4489a172001223dc6410056188415683f987f207ca23cca8505190cd619a81de88a7130c21a860f0cbd111602d894285bb1904577802b055a06ec10e862103e600942a682dd07591096277818688372534002441389320254350440f9f9e3f943c28fde87f315341a641df8356284c0ef826714a10f6650580b687a3164c197814a873302545258375842608741aec32f07590cf60b2864115de025423185d109d211ac10e83490932065219ac5130ce2284c37e82bd064b19e41ae86f6863300643a042f980121c5a17ac05b06790b861208538852f01741924155868605520dac01903690a1600b87a08503006425042658c2e0b8212ec01b105d095e29b884a847b01941ec421984820e62101c16505f1079661c8b828233065c08c41c3832e070a0efc2bd140d061e0118a9e82cb07ec11e4135803e0a1207ec187185501fe0c387d4800b0014718401190ae23aa002c011000a01fc7a382411e3203f40328aa70d2104a6302833481fb004403f80051e8e03f43d68f5281fb03f4008807f000a3d1c21081b481fb004403f805f15ce3d9a03fc2411e3a00147a583c500fe1eb432780fd1aba24340948f551e6e079c20f801b0f4210846d1412980be01fc07e83c50c9e243435b918d0d9620fc79e88391a361e2a07ec7ad00fe04a407e8f3700361eb41e286cb026a3ca426e8f5b0d6a09e43fb88dd1a2e2b5c1608374826b12f41ab88dd10c903f603f8acd0f5a237409487ad00fe07c47ad863d134a1aec79482c901f904a609a83a7025104d63d688dd0cf504a6210854080ff00147a583a700fe01940948f371eb22a9c00d8f290c9e04d400d81c9006e185209ac065067203ac21085d71b4605947ad412980fe01941d38aa700be1d2c210854104aa002c3678829108e23bc4518875100e04a40e48751118604d430c851703be07943f385f483cb3cfc7928f4117b61c34164851d18021b4417a8297063207943d4870a83bf20a403283c51a1a180423d82c1179a1ac2094c54100be0ce407582150bae04a40a885b50c3104a67928ad11e8103f656b8f54814f0864951407f814e001403f80fd0d0e15e409485c51e9904a6053807f01fa1a1c313911100be23e42418c7f0a2e00dc8f940fd9ef23d0c27a8f4301fa054205ec45f15a9029e03f8005014e3d147ac8f370c9e006c46e8627006e2dda053c0050f5a3d2a03fc3a71e96001600880051ec101b62a18878800b24b40538011000a01b405e807f090a10e47b9851f0aee44d443e856b0af623b40e482811e5d01fe242807f226a3dca087c4390ad615ec0e483390e4a0ed203fc4390af607241da822b00fe3dca05ec011014e00140368a7108720f9c0f8848507f101b603680bd090a10e423c84d3226a3ccc25e816c817b01b432686b5090a10e405e873515b63ccc49a816d04061f1a036c06d0a6a11e2085c05f0d0e043a036c64d0d6a02f439a8f7500be121403685790d0e145c229872311161b9205ec485087202f446e82e31ed102f60f8843909f50016053800500ca099403286b7017a3d6c28f82c902163cdc0898f550c8a2f341a38b93229244444788c070e6e1c3c24182091521044e164824f157e210444d887d11764372085c2c900ca1adc0b38f55049e210444d90dd062a109439b40bd80ca07c43cd80bd1b46217c02b8713122e077c0ee8f55081e042c54040bd8f36193435b87870f6a0b3439c82d90e3d00160538241017a044c1fb8129010a191412b8f5d1e6e3d6c794851f0d7624d400292090136226c857840107a2237438a42578c8a0f1c9428f2e825304a47ae8f5b0a3e0b241a388a311e2136c38787590eba21aa094ca1d1ee501460288ae88227193405386b5017a0fdc00882410226021431b873517c63ca449a800502da017412b885f0f0e157c09442578c9a080c0354113814e104c39a80bd0226097479b88dd0c4e452432680a70d6a006c4a48357046e0fb412b4413817a044c7aa864d11ba149a12ecf370c9a1ad46d1885f00ae216c005888103be3d5439a8bcd0582095e50b872283bf04946d14113814e0fdc12083c70fee077c3c3897111b2044c79e8f69082e2efc0f382010862035c41481c5013a27ba11bc3271275077e2a085330227002c43a8f3d1ed2471420b8236817b090405383f7017a02140b386bb1e5d02f605381f10c7a02f47ad82c9068e2f340898015004e216c6d140bd814e18f44bb8a1d1b5a015c33884151782135c3e580511799029e0088f6103be029c12080bd1e3e095c7898413079a097433f441388363c8212ec7b50f0e0b341cd85210cdd095e78b8f131e3e095c74e80e5109902f612e80a703be104c05e8f731e7a106c7b840bd8f3602f4797441384ba12142098f7301ce3dc2209c25d090a029c03281df07ce0fe63e385170c020b0402f8485179a4524445825510f211341e78f3c87cf15ac2bd84451235097612e80a684cb) (ReplayFast.packedGroup 6 0x130c0c091f71699029e282800900561ebc0c191c707de18ac2ae915c813700ac1e190b90086026c58983070c720024298409b878600ac244809b0086042c59a80a704dd026e1e1802b2172010c59a80090116026c085c72f008503c62e680f10202049a053c68707be20cc5c3909481373f848338b8720d1010e0de809b066a0f0c01590b901361904015815f0086415c83f8e870d0e15d41d3903880ef19342f887208087057c04d86410056457c0218e7d10c63a642508d808087042c0de809b031a19048af847b02be2bbc015814700be010c1cc8a4b056608540f981dd061e03d427786111c0e029c00b80c500ee1ef4353404380be1904308908b1c0e3c240f38017050a010c3a84147a05e37b482f89a500ae005c06281e707b21b22085c09b031a19048af815f15de00ac0a383990566046c07a84ef021639f441e8e988217042c56d908b024a381a085c10b1bd9051e0da810b1cfa218c22184a28217015c0fc810b090a051c84541f9824a417a0dacded1b02042c703418d81361904577816505ba05dc1d6815f00561f64322816707320254364818d0f461a7435186ad094e28e42f785ab0cee0b540dc87210192084a0bbc21d03f230720afc09b08c6174422f8471042a057c04d8177036a06fe231846b0c822bbc01583fd073226541bb8370836b00ac231847108d611bc32081b5037e26541bb853e836b1eb4231846b0ba22ec43208aef0c0e126421a916f02a615ac2f584ef08261a8489082b30456226c5f581f282ef0cf404d415f9d0e12c46fa415982ee0f42053ce0709623a6204dc3c3005642e404d815f02b2029c04d841b0f5a40e40da8e8703c241cc44a841d04fa2ca20edc2d70ffd056620d809b014e2e0c0ed90391d0e045424c83fd0c8a45bc2f586a304560b5c49c40a7813600ac1e180a721721bf48ce846f0ce218f4289834f0f5a056421a86070aca0b3c0bd86f714fa0adc04a865d041d056608a86fd233a18f4289912314be19c424c83fd0c8a45bc60c85eb0d461a6c11d809505a243a2053c3c3005642e404d80a702be056420d41a180b238520acc7ad02b2080448c84271caa068474a42019b9206847014159803239c47ea904910e2378208ac02b0c7213a41f440a78136106c1e1811502b2021c0f0801901c624640538341101e3bf47838a311e09029e00c80a717c20e4402082910a92109c74741e5893212ea0acc0870f5a006407189191ce209dc77441158056464c04383c30c7219140f283e902b211bc274849922de15ac2f586a3040213bc4e7811b0fe6045404a4201a242161c451407b80f6083a0e1ca551231026e10081c3013619c437e84c30a2600ac10383f7086a183c2b3838301ea0adc15d8095138e083a100c1c320ae106c0e182011fc206848334207874e40ba100c207083608040e1802b0786038c77890b90056006411f8b0700ba218c366423f8afa078c31286d7001601ac254881f105220144518291033e33448f5866d01ed081e0e1809b20bd080683581c38136106c01583c30386080431e85130ce2297c13c8415040e08fc343893f0502078c32a88b30cca1c144a68e8a85032534742423f80560f0c83c8feb210a078c60088292172452443c8e8c840f18f41e182790ce2105452f84bc8403106c42c82010386026c20d90792106081c7f5829900321522103c41b0136080483c801901c61a2477d4201883610b420d82010d0e0064071889d047d080604d841b038600ac103828107660802140ce010032038c02d8f030af60e4c4859090840f0f0c053908b040309bc41980992129070e04d841b0786070c31e8279074e297c42c8fdb208e414c00c82068387026c20d82010502070c81b903b207e1c1c7e841c385f2070c3438fe7052f006429542818836026c10081e100560a0481b903b207e1a1c5c880e306ce18ac772903d14b6232c4d74281884206d41eb878305c2195a100c41b040221642c386cd209a0f5c14042018136106c1d981bd0402106c00c809b00560e54343857901c608fc0308751095e1bb436b806b0c560a444028297051908fe11f8030872b00640f080e3072a123c030857b0ea21bb413784ef052220cc07a908b212a1cac2ec8b2c891f290c01843b3805619340658031072715ec03080190dda1d4436b806b052220148de8297862a03da04dc41b00560f0c0b3809b0a2619c452786bb082a135c247905d20b63f7416481e100320ecc0e388290fbe42e402a8e79022e0a5c06280f10726055c6f4448f891e135e04d841b09ae293c0b386bb0a2619c420a802b128a13740f08fe103a641a226ed0331f9e078400c8c011052209c3ef90cf00aa497c5ed44d78136106c26b8671082a059c35d8a4f097b09bc41984bd07bd135e04d85130056251420d88592099026e04d90570136123e20d885920fd033606286a510f1026e20d848f01363f8483389210199068614c80cd83c2006406681a10456207461b8212891f106c04d842d80560f0c85c826f05031a1c1ef8863050242521f8c6872099063601589450a161444247818d0a7a1c4421688f48503017c4bd409b84de0f0c31c92a3005642e41f884d709ee0a046f6886300ae1374834851f01360e4c071c4e1066608ac071821089bb18e426e44f7878600ac85c86392546218c117839300ba13742be89a320d1))))) (q (q (q (ReplayFast.packedGroup 6 0xb2416b82d503650b5e0ee824f20f903fe0d480ff058701340f98afd1be90aee5a58c0081ff00a407f82bb0f6a088c16b42bb81fe06a40f9804d03ce105c014824f05760b0c19482d78366083c16ac2b301290b0e014821d04420b34159811b03722b040f740ff835207cc20b804d045a00a40ee80ff0446083c11581c5049e20a413882ba81ff000c0de9057008b011410280ff0a990aee82d82dd20b1093e35e82c283e70134116907283530134053c0032021013611680a70099042e02d807c81ff0ce436d40a780521adc15e810b142607740d5917d0c7e029c07f81a915fa0b0c70241a99bf6007c02d8713122e422207fc003060e408410e8aef0052000c07f8e630312266c4224189805e062207fc003024a3752053c1bd0d6e00a415e810b03560874509917d014e41a444f8112814f1adc50981dd0c7e2f8c05382c320bd01f600f807d0dd5029e50981ab043a45f431f80a701fd044e2a68204814f00a400181bd014e39740178317058206a410240a78006029a07fc00305ad039e1118abc814f04946e7404d814e08b4014804d01ce03fc0898afd0576381474b915f034318b485c40ff81ce422428f83471206421a073c0032032039c0c0824f1082437418a92251cc5039e00184850302039c80f404d845a029c01480ff05aa044c026906921a23a6c00d82f8809b00a416a8113009a07cc111820f0456006c0d087b6809b0cf411180eb041e3bc4115804c867b105c0da81e703a50b5682f8a1d211103fe0538003045a03fc16a8a1d20410b4616882d5a01613ac80442d1943a04946ec40ffa03a287480240a7845a03fc05341cf890a073a15dc01b079909b627a891e822b3bc4026c05d0036013207fc0ff0d7a079c16140ff805206f407f81150c5a42e413641158d7a00a48af826d005e04540dc834d03130c3c16c818884db006c1e68e8e81ff00a407f862d217209b411180eb0832006c15d8e8f1dfa017439342bba0c239ec778805d06f509b6014862d2172006c82f8ac10e4e27f477e40ff8052457c07f90d120bd03fe00d905f1d1e1c9c02b8dfa814f08b4014830701fe029c31690b90c52000c21c82bb0456073c2428e62814f0c1c01480a683530c3c0c4c95b0a99029e0f380a7122e210207fc22d00060b5419a843101fe1ed41f6855a81ff2b040149193005218b40f3841d01fe0b04136860105a204040c440ff80522e4c11081a903622bec07f81ee85ab0b5419ac003200d0c5e577915f00521eec10e82cd048e0acc08d83b503dd0c1e0019018860b13d441842f989ea0b8620b87c285bb300465e8bdc85a31af416842d7a00a0b561e38d0c821b05bc017810c85a319345d142c3882e19343cd82c30582180438f85170e52441458542c3838e15bc4118517115e23ca085c63f0215044e55f8113110218ac182428588762392053c79b0c9a1af4053831505090aee3cd86bd0eea1a8c55884a70bde1492142c27b17e20a4416081b90e5a446a140c6f10b1d09f600f928310b6215470e423f82ee08fc1d6422d82ca18ec5778177059906865df88288303000c810416b9cce0d8480a87bf171d042e1648a770a3e0c1427788f11811029e3cd86bd1736175c0dd40439cf23a0473f8a771cf213d472e4003808600ec0018b110c82106a001c003008600ec20d4003874e000c053804302163f52001c3a70005026e740818100ae37c2001c02b078642e40018973014e05ac23185d1037e117c10a904b18761fa46f080170d2606845684003814e026c0b5802b0c82457c82582c900063784738805b0925000e7358ddd205a079c00b8002831f08b4182818e8137010c320816515de05dc10083ad013608fe19886450f3a091434e80f10d5a129c30285e9235508b6182800b002e37920b5c16b0085081e53987751761029e4a680a684032bbc0b281770c3e08b2053c04300760014320915f014d057e0b88824814f06f4021803b000a19040fc815f014e042c11f8ff31fda3fc404c8fe883f31adc1008206814f029c021803b000a19040af81bf03f23a5c4e28e8683f3010c01d80050c82029c0af83b5045608fc0fc848504fa073c839427d890a073c4e2908883f307e413e905b09d6416213ec9c5036908fe053804300760014320802b02ca08ee5778398840f144c1b242018c820802053c04300760014320915f014d0806289867114260af460140a7808600ec00280a7037a174410e864115de0b3415983f8822b0acc08a41f9a0aa271483141f3824a38120dad063024a37c20c6c1251bd9060e7ef8dc3024a393a0c0c3171be105ae320815f8786343208ac115036e01141024115843a0d244cd8b9a82171b1423c40a7808600ec00281650c8200ac577809b022a042c21480a711c614441bb803b000a19040bb83ad0f3e0cc43c891ab17020edc31780f0814f010c08a84290c82029a085c043007600143208aef02ca04540bb83ad06620f0c8e8809b02a616ac28585110e8a28e423e882b0b3e042a08ac3c30d6e19c40b58a1282171de426283e481e3025435140a795de05940bb83ad066247dc41583890eed026e3208aef02ca118c23785d1022a08741a48591133646aa021c09b039a010c282809b02a6450426180a70056042c078847c81b70fc481740a78a0a00ac1f18799139e036c053414787c60b0a085c1830302) (q (ReplayFast.packedGroup 6 0x50e0bb83ad0c8e1e8c0c840dd82e20cbc0a581430b8603742ce85e70221056615c82b302b207ce0d88a4882b30af48af815903e6006c73881a50c264104005871325061f741788de283e70acc01491930bbe0d248af82b9057a069432681f2834b0acc15c80290731056615982b90052464c2ef821d075a06941a4915f078e0af414880070c8e0a6c0ac81f3003639c430986250016211c9418fd71dd610bc82841f381e2120c08185e509ea332a0eac1d50036093473841d5852a073e00d85c6832303c424181d082b3191c8ca815902e20cbc0a581430b120374088852f0e220ec434084c90cf906063ab904482c30af450981ab0c7e00a435a83c102c105d601483a507460ae41138b9e82c30d341b2831107f5056e2308660822b046c4ad40cd8af20bd203ec05b0b090136576802f1122056c0ba859c808b016c2434007808a1b84022824b008a00240268fd5009a001c31d863f008a002403e822317260b24066904a80fb001c022804d0c760024001807d1ffa378482081f300b620e203ec0450eb60136003863b009a01f408a81610446083c1158fed048e073c72a41618c763fb457e8040822b011431d863f005204243da82232252083c164822b022a0334844410983e6010402d85f880fb0134003863b005201f47ef81090f6a088c107822b022b025415980ff0f61042602680070c7601f47ef804505f63bc436180111b8501f6022804d000e18ec31f807d044644a410782c90212091c0668e80821318fc31d81090446083c11582fb0229042683180cd8a76166203ec04505f63bc402686c3079200a403e8011019a42e46bd40cd8d860bec1368ef080fb001c0cb8d3a809b001c0cb8c2d066a01140038029009a1ed4111878722520b3416082c9056606cc18889fb03010136001804505f6075431d8629203211146ea4007808a0024001915f000e01347e08fcf1b82118455c824f1fa63934178911906110136003804505f6457c004804d0402093c03e8e6b1af239bc2218c1080fb0114004892505f6457c577816105aa33cc1e48613019a3434084807d1bbe378c5028de480fb118403e41099dd63b9c50287ec80fb007c02280090dc601f443a8309208903360048613205a377400f87130fba0bc2026c003008a00247fe8007808a249417d915f15de058416a86c3079200a402680cd032208041278007090a35d47298e571a1a007c20b88eb02123962003d15f049e21cc49282fb15de058416a83c90052000c68680070586372c6e68dc708320fac084c7e102110b0e2308ad883230bec8af86c31de2370c55c80111fbd0336026804522be00240018fc31b7e08041278fc71c96253c1d781e701990136022892505f6457c577816105aa1b0c1e48003009a0b0c100824f0886343416b81911c3a38642758e1e8323006c0c88853087a17e216bc04505f6249436180090052000c24281911446006c43c895f10ee13bc85f89cf172a17d408b8517144e36520c8c2d705ba0b246fd81911c050b766ff836104910b5e00f846110ae1394446866a8587013402282fb22be1b0c0148ef10402093c14482d70586006c0da870d0f962214414881085af35ec0088e7a85ab141c4d442c3808a1934679426d803624ba026d15f008a0bec36183c9000606f419a8201049e3434026826d1cc2399c2758e6484db000c0de804d03aa00a40c082c904da13ac80f426d8926374a127c3c905e5080655c8044821322b40f384ef0df2015203ec01f005210344428215052201f2026c50706c9004600f8010808b0424022804d1fd101160848044823f0ebc32b40458ad200a410090d10402093c02680450c7e18ec560811f1c9a3f5c7e9826d1d8d08fe02e87c8823f2b0431d863f000608fc111820f19ee1ed401488bd012a181c08f837105661ba42ab81b323fa0442136c05d09ea1f2211fc23f003e3fc472a884d1d9908fe6ba8d8d1b960ebc4264045805208048c985df047e087457781bd00060b348af8029056601140dc423f805208048c985df043a2bbc0b282cc8403093c026823f040218ec073826c8403457c100826d9fc23f546e48afd1fd908fe127804d047e3f8472a863b03823f54111820f0456073c7f641c183e63f5402081c11fd908fe127804d22be000c11f8fe11faa3fb472a8dc9126e07062428c5a80db01b40e08dc0847f2bbc0b2823e849f01340018fc880db121432b844f079e01b2116c417075e09b44548dca81433f047258dbf01423f1a105c01b0f061c4c3ee80411d0e0bc483941f388c20102056c15109ea010460a80ac835310e43df85ce821722dc48a8d7681ff079c20f820a809b15a402640a7806e2a4a026c0a7009a40e2053c04d01fe065c053810b22be088c8be820f0456312413690488217029c01481a903560af410a8de108c2042a0d4d049060a378207fc04d045a00a400181bd01fe45f45098045205d03fe053802901fe457c111862d041e03ac85c822b035244a416082c903e6156c136904e83e709b481841a9a08640b47738e6f09ea006c5d540ff814e00a48248de1205e13d400f90d10f1a04cc73840a780063ff2026c1a901fe45f402682c3014d06a607f8a1303ba45f435b804d045a00a400181bd06ca0114277900320aa37a400f824f0f660b2482d40ff809a00a40d481f301fe1ed4111820f1726) (ReplayFast.packedGroup 6 0x8ec31d863f0c5618a4021801b00063a1c0dd839b07560acc08d81d501ea03bc38e84ef0b92185c8e784810882116c115813d063e0b0484f882924160f6c20f885b1be5070600380290382434404d41c195de010c00d8029000e07041068e8701b60e64159811b083206e407a81dd09de0f6c4af886d0fba42944e1420d8036069401481b903ba010c0ac8a5702ca046c07a84ef0b72107c83941c195de00a40038003037a464c2ef83990566046c0dc80f501de0c0c2e481b50e3a10240b0916f027a164c5af41b58b92185c18f8aad027a116a03bc029055a009403b40d98c760362056c0ad011d060e419906880df1b340c4800a808715a40148043055a060c012c025044618ac037418380860ab43108029030618ac146832d064607bc626849f0759060e02180778c4205e450840438052010c0d0915f00ee05e45778043000e0496400821d024905e601482b30a9a06e2092c61f075a05e41404077808600a403b8223011e033c31690d5041d033e111802902ae033c57791570ee501de01480430342010c003807701372bbc014804d02de0a04127820922b501de0438043800e06f4021863b013601dc11180d982ea200203bc09b008618ec03b800701b2006c09280db044d04961068863024a0f3419e905e824b07040c140d98136010c31d863f00ee001c001812501b2099a04dc09b01ff088c13140ad8c1a083a04dc0430052001c0cb822d04a6026c06d862701fe312204dc253008601dc31d80070006026c72a81c11fc1026e04d88630832495c0da409b8d9a0d1c1b080ad0135094e116825304cf010c31d80771faa00a4820904b01fe30ea129c0430c7618fc03b8003024b04947f989ab1fe1049650e83610fa213d4704908d024a3a6a11dc221244108b615982b9037702540a1406d87be3f82021caef000e00a4001804300da00940dc81bb03de077408b818f0036062411680db0cad08b60c483e0841b0624611418f805207bc08e820d245e063c52090ea841b116c8b78819093212ec875418fa45e43ac4f092910c1217a4129406d808601dc0038291057a01b40c780db05421b3441b8849209e2f6c7eb418f85660af41488aef000e457c00d8095031e395442788531fe626ac452418f95ba063a0dac8330369063e13d90cf0d660834431406d800e01dc15e86c905660a440218aef00060fcc8af806d00360254322821320820c5413683211fae3f6c4a791fe80db0acc15e829100ee000c04a8213062a01b41d78ff31caa16cc4d58f0480db09ec13888468087001c01481a503720774021806d031e036c313858f05fa0564888822b0582295c18781ff81ea03bc277821302762f1c088418f805206ec0dc8267004a001c00181ff03e60594188830f0dea1bdc077862f0a1a172420484590b422f6430482cf0d3501b60218029034a06e40128077000e07cc11d830f01b603d481786cd0c4e13bc468818f00da39c2021c029034a06e40128aef00ee000c021822d0732059418780f509de09f453b836102a206d4740422d805206ec0dc802515de001c00181ff0732059418886f709de08b413ec3af12ae3fca116ca7706c20b848444043805206940dd81b904ce07740128077000e000c36481f307360594188830f060603d438e84ef0c2e181c2ab82a704762ac40218195045639542c7822d07be417a021ca7706c205440da80428477069411d426d84f6211c424862504fa4a0c3098d8281b30ae40d888008193032406c833a83130a242218ef081b30dfc88d4077805201dc13681a1005200940dc8aef0312153452b861f04260df406c418995de00a40dc80250312093a136c07705660ae430f826d0362083a136c2b300ee0ae430f800704da457c109829b86760df4140c0c1098228ba136c2b30572093e30f814386ea083a03bc003037a050c03b86290c5618fc31d81138052075424f81128497046c0f741fd8052127c089839b0746046c19d899303dd075616c811b01ea2a0c38e4113840a06cc1108349075a0b9488d4077828600a40de8025037206ec577826703aa07f40f7854d0226295c323824b012a1e8c078869d097e19d425382e500ed092e32391932366465408087210cea025434e41fd837a001c01481bb02c206e40ee8aef000608ec1cc80db02ca0c3c181864d01ea1c7454184ef0c2e2ac45d881fd04560714414920b120108ee5778029037606e4012800303e60c3c18180f501de1c742e48617063e2ab4918845a83e700a411d41d5837a00a40a181bb0372099c0ee802503e615340898a570c8e163c17e822b058207543d1869d0d5a065433a8077094d089e313902f04aa39c20eac02503a907ce0de80070286058401481b903ba000c0f9830f060603d4077871d0b1e0c7c115813b042507ce01481b903ba295c0acc32f0501050e15982b903e6056415c82b30522001c01481430732006c113886301b602540c8820124c20832113c00700520acc15c8399052205dc1d686470036218c06d80950f4603c434e86ad094e17dc172838d062a08361e68ef1101e211c13d8fe08323025419d83ad043a08320a1c14305720acc0038029037a06940c8839d040a06dc100c0950c9a1e8c0788bf30d39064619d83ad029708748df81b682870acc15c82bd02ee0eb40ac800705ca03740a182a1106e39cc77583d32061))) (q (ReplayFast.packedGroup 6 0x4c06781f302ca0acc8ad809b0372085427784fd03ba050c4fa80f70caa01d4439840e81ef3f240c183df114a1cc482f407580060ebc36686550c4e1a9c3f09139215e103c90580a107b61d3c4a78dc680a3058409d807500a2000c7314075837a001c0b080510052000c09280f7069a0a4409f8003000e457c085807481ef001c0b0812500a2000c09f915f01ee00a400186cd227221240bb8eda81ef03dc021412595de001c0b08801000601448af810b037a00a40c4834d052203d404a812483132bbc0c0c21d075a0d24021802901e346548c983c90c8a025431a80f10426122c24c837d0176138c26f81010ce6116a05dc111023a0ee405d83b082ef1b8c460836082c3014402180090792001c014800301fe004c0f982b3013606e427e81dd028604fc31382fd059227d47ff8dd9084e399a028c05102c204ec028800702ee218c001816122be1634037417780520144003804302c22bbc004915f100208741a48e7102060254241816b88b206040ca41618006010c004800701fe16340f9809b09de13f40a1886302971774738405182d6014409dd15702f101460b581bd00a22bbc0038029069a0a440a5915f0276006c0c48191073a08140db8201110a060a09dd15f00a206f4014834d02d6010c5778007100208741a483ad232a05dc0b08043012a04ec317886113b216041dc87d70812060626286a0829705ac02180510012052c36687e122be006c3718ee705e236420a5c051037a00a41a6829102d6001c001829502960814506818900e9052e0b58aef000e00a41ce833b029505de29d8d5b0bf61c820b5c04315de00241e480070052004c0b583990566026c0dc84ef09fa07740a180db003610644fa83db0576060a0b5c04300120f24014801300a205ac0f982b3013606e427781dd13ea0bf4164818082d707cc04d84ef073d050e25681e519fd014657780430012001c0b28177075a050c0f9816b22be218c7388165008600a48d981030c8a01420b5c007008600240b58e151cee0c743dc80f71ce905ae001862704e21f642c6818910a5050e0b28aef008605dc1d6802901ee0e640a1816180360566021800920962cec774414380522bbc0b2839922be191409d801b0312010c07b802908321f2c0ec8829108e2304834413b808600a48d980f10906040e0818ad909de117c22d83b90b0228aa05cc01b0171044e28381ab1426268416a86b905b60d7c49940f787920e3a06cc485132d033e1e480290a0e0af447f899880a3120c0784043805203640218007000606f4028862d0c760374067901081bb088c4c98b7f02ea083c3fd866901fd033e02880cf00520682067c051000e000c0218029032e30b406e810b019e04fc03986cd0c4e01d432b80b510124444148836f04ba136c18e80f6819f000c0858197000e18ec616863f0c5618a40de8439014e398c6ea80f510b62b44423813b03fa033a06ec0030086014431d863f0c5618a400381bd01ba04fc3668849068e04ec089816a82770a440d88814813700a404d40dd80a200a468c843900a206f411d8003008618ec31f862b0c52398c6ea80f500ae06ec56882b30226033e2e082d12095026e15987ee80a3457c028800701362bbc067409b800e014404d802921a2014657780070006010c0148051021603747e28e5f202e374476c80c5002e0c7438989130fba0a440f781b9022e066a06ec04300063f2406e80030086001c09d813f8922401a09dc00300860144577800701ea20040858aef02f2063c04a8291024b2b7448940dd8006010c028810b023e000c0218051000e037403980030216001c01480030d9a189c32b877b00ea02d4404911104ba0a4413a80f709b50376003805115de200400180430216063c14880758d9a195c424836f085e0972028c0510006010c80840518052001c001804300ea12448038fc91612000c00380430922401c0018007008600a407a8e631baa015c005875315a206f48c985df01ba0584028904a81eb005c6ea40dd80ae2bbc01480030e261d4c85282c1034a06e40ee81c50456050c08d80f501de06d438e40758ad2001c001804300ea03747e18fcd1c962b6c7e040dd8c4e444436688490052001c3bd82c101ba06e40ee81590b1e295c115811b03fd0376577802905220acc06e827b075a0c540a540758c4e452436691390fd61f840018aef0052464c2ef8215043a04940508dbf075e392c0b280c500ae0eb403a832f02e24a72092c0292326177c57780030ef60b040d281b903ba163c11581430426046c07a80ef0b9204fc09d81b510d20442021c0290086036615680250c4201dc315862d051a0a2c03dc3230fe607ba021c043044601ec00381bd01b2457c021c029008606845778043000e01ec067c1790249010e021801b00f6076c06786290c763a1c77a8fe90dc61c4c1058881119e42940e09039014e415a0e0c36b20e5033e2b4807b02f22bbc02181db0036001c0148003019e20040c8824504260c547f489130522063c0dc81ef01b607742f940cf808601ec0ed84b880f700a400181c1044645f407f81570cce033c03d90eb01de158c3b441c18052231401481c10c5a42e40ea407b83620acc03d41d58052001c0e0863b0c7e18ac3148003047608340dd839b0566046c0ea871d0c2e181c55887a515c9083601480070382) (q (ReplayFast.packedGroup 6 0x1934095801b0832349c4368875215e1b9c7908029217204cc72341839b6e154c6dd412b8ca23eea04cc65100f6193c7c386510c9e3e7427a864d1f3e19147cc809914b23c5204cc6510c9e3e743268f9f0c8a3e6431480290e622f5c1b9407b8c9e01ec7fe807b0c9a4044003862f0132409479f851f0076409c095889b0caa48243438edd201224d450e8fca8257026403d8645203619343c29024813301ec32290190c9a01ec8088007025602647a0412b80f64044066c1e30032107448c8b0722921f7c467840100aa014c33185490a320bdc18d407b8c8a001c327864d00f6033481d908120ea3d8c20b803b03c6420c4f590590d0e1a9c32a88af0ae1033603d864f2092001c327864d0c8a194431780cd0256060c0028f771ef2147c55f806510fa3d6488582471186153a0c1c12b082e00ec0f1909903a6147c1b18ff68257001c7b5803b211d033684380070c5e03340fa812b03c6021450e8f5882572afc43b90d70a3e105c00381d30ade021416089e505220a2c7f840cd800e3ddc01089eb086e41b203dc18900f613d4066802103c604ac20b8ba51a2a21b410a8c1e8257078c010864f0c9a2d3c0c1812b04662dbc819412b89ea193c326862f0c521c648198fd9126a1fb4287812b09a5060e01d84f5115a414a066c4f5000e193c32680cd115a3d3a066c007000a13d4327864d0c62105c0fb851f1322108c6d68183019a1d447bd89e71d59060e27a800705f2060a03dc645000e0624327864d0ca206340c7807b1eca13ac042407b8c5e27ac0f1841720b601ec4bf82c105920a441458fdc831f193c81c418d800e03a40c68f47207a40fc0f18687083e26ba0c6c007003603a40c69149082e482c51a828e831b10e446686270d0e481c1ff90848313062432290728313193c32686450311033634380cc8313001c0c48f4913563db20c4d041007626ac8488a6716b2418a0c1c8e91e8905ae10786a104d605aa0c0c21302fe45ba0bdc213096645ba0bbca7f08b505d632982a882c3253472141599c8e015c6dd415599c2196a0a6cdb100ae38e20a5cdb300ae38ea0a1c6e11f5d04f609d8e0f00ae362a09dc059092904be0018f40825713d455b4125951632bc254411f80063c92089cc4d0759010e0178042821714240bd410988d6142434541038d0e04aa07fc16f050103de31f86b50c9a235411d81bb14960ad439c86f481eb457c31d8174808b118420c804481e34524372409f883a45243ef809e81bb43345cb859b067212cc1da40d18ea2075c005891315660b1447381550db1033e3439094819318ac8af407ba0b6416446f905480eb480c2a291c68087010c0978a750bc616fc118849a80df0cac1af889080a3079c20e89ae8087127453a812f04ca1042020d0b91d21001e02180070bfa0ab410b83c900521884012807a8023021c06d400780860f2401490b900a218ac0218007000606f4008806f019201d402040c985660e8c31d83c9005201b406e80c880eb01bc00882b30746010c00180510c760f240038029037a037412589cb2446047a037c01105660e8c028863b0c56010c1e480070052000c0de806f01ba01d4064886280eb163415983a3001200a432b89d90236026c0f784ef0286052c0d48e5c80df014400882b3074618ec02180090792001c0148003037a01bc06e80750193272c125407581b604fc00d841903b2063482f406f80a2004415983a30c76010c1e48007005206f406e806f0d9a092c00189cb068e1efc005811b06c203bc16c825b0a7604f4088406f837a001c028863b00860f2406e862b001203444e586270716006c3e7401180a218ec31f862b0c52010c0038003037a00440508075008206f4001800700860144314862b0c7e18ec00880a100ea01bc7e440758792037403689d90772339424084090c12131434f869b012a26c415c81fc80df00440de800700a218ec021800900063f541e480dd075e002412680ce808301d47254011837a001c028863b00860f2406e863f0c5618a4004802900060284037801110c6398c738841904e220a44668bcd1876276408182c10e92120c4fd814d1d2100460508051037a001c31d80430792037431f862b0c52000c020801101ea002c3128ad11102233c4148bcd13b20b043a489fb02b20dac2e04011800e01440de863b00860f2406e80a1008218fc31586290022006c0ac81fd03620ae40648210802318ec315804302121794778905f002237b2020c057008101be0508051037a001c31d80430792037431f862b0012000c07880d10b1a189c037813710a20b044ec874913f609c473a40f18c56000c085865706de097418e87b910d60d8416089d90e9227ea068c051037a001c31d80430792037400481cf00a2010c315838a814308ec0dd407580120e2c726405180ea04ec0288007014201b472a915f000e010c03a811300a22bbc00480290006464c7e48801043a0d241d680d1012a27d407882131fe610c43a1895106fa2d4c0b5848302063f5c3958fd28143014472a80a1000e010c03a80510012000c8af884f01ee3f047e68fc31d8a121419b40f780a2010c00480cf9faa07442428fe08143010c02880090006457c1d780cf0d9a19543f09139215e02841268fd305e23702067caef000e01d40c0880080eb014402180090792001c014800301fe) (ReplayFast.packedGroup 6 0x2147d48fa319ae147c883887710fa22c4867910b11da490c26d84ef238e0fd426187af08f23dfc0ef857f1f4e0a4451886d5160a327c13d81ed03d60d0c163803e810b0104317862912e6174444f821d044205e4166408180f6010432786511f2a25cc6d985d1010e118c10a87931c7501ee03986510c9a193c02086450c5202647da8fbd083a10e4016818517a621f4885924309de114c8e340738ca23ebc001804180e60104808407380821934046800700e63d043278fff019a0212039c08500820234003864f0c5e01ec0958073126a020401d81e31f9a0b2450e8b1b0ab24032095c0071e6a00ec800407380f60104046800700e6020609581311e8501ce28f807b00820234318818900763b8428f8073201a44d4030848500d605a4734407b810a0104046807b0c9e04dc04081830a3e063477892090f0a226a0c6c1830a3e0214046864f00f6010409b8081025606264b789188307193c03d808d0082021409b808102563fe427c808712da396a095c041011a001c0958f3681031a1c0409139031a078c0c48c01030506363438439000e3cd451f835683131a1c49e8b1a83073b1451f8fc0826f1d2c0428041011a193c3178935030604dc3438081068e2a1c7e041838c5e24d4020808d0c9e3f2450e8ffc826f001c79b8fc303c60b2409f82fc810b0104322901880831914020808520e504ce81f868720550216326864f00f602340208631010a04cc81c81e30c5e18a420b819313d6105c0f18989160e13bc4408875119e28d4332818320b61c1440d41338c9a010404680071eca19147af80050c9e3d1c31880850f0a21b48ac845f14ea03a49038654810b001c01087fd13220012020c08d000e1934042804100421e22020c085011a001c3268f73011a00ec099808500f61b2c32686450c6204dc02081e3082e2c1c59488cf0fbe19942198054808342448318adb0d0e0a7c9388040826f02345ac8133810a193c326904a810b0234003864f010a006c099803b00ca00147a28247154e0ed479381c900c22b42099c64f011a001c042864500f604cc09b8f49000a3d447a292250af202043438315227219544b281e7083e2e3445987030cc904de327818901b604da0c4c64f003619143178189031a411c7e98687126a189c0f48ee6831b006c0c684371fb506360f1862f126a2b0c1608b1b038e1a1c41481e91485062632786450c5e40b47e781e3126a2b0c77882c124d2049410a805d157a39aa099c07b011a02140438007000a008432786450c5e0a4c099818905822b0c7ea418980422c1c43a864d0c8a18bc3148b2124d20a4410a8211041e1a5c22c916f08be0f742778b2b0df60c4c4be835101e504ce00380051cde3f4c49a8ee700ba07840924085811a01ec28f8133082e2afc580887709de435c4578085030727940f182910cca1ca4595408582662afc43e910b110229ac28f808d000e193c3228651000a021c12388dd000e0ed40e4834711860212099c08d000e19143178133007601940028f55244a2a9c0878315116a3cb2099c645011a29ac0038133000a3dbc04386871ea904ce3178645011a29ac0108133126a060c50e8fec830700840c1868720bd060e7f78a1d15a21e3c83241338c8a29ac28f81331e06060c832878f0e35060e04385b31d2504ce3228efd0a3e4824491889a8263001c002862f244a043c5538315116a3c92095c08d000e048e0438004811b193c328808d1f35026632786511f350236095807b0ca202640918f8f0ca21934322862f010e02347238e0f1c8224d444f8e371c92152c277851f0c5e18a44b381310f82211c47787590ebe1c24552827a811b19343228651011a15ac7da8fbd0263147c5658abe811b1934322865108b645bc22f848309321a5c107808d0262006c62c41319f6e36dc28f801f12b1023622d80230d1e02341c141238132048c095807b0c9a1914328862f0c52021c0988fb71c8e105c02e801b06a904c628f81311c82105c00d8ae912aa215c27791ad130e0012098c01b0b65048e04c812b00f619343288f91010e38e42d980e522fa169204cc6511f4a04ac3268651026601ec04c851f1f790266098864d0c8a1944314812322be06241c280991e360ce40108182831318a48af86510c6227340c481c901d60ce410a9225068a00120c4cf23132200843778e4882471934328818902462bf46dd81f51b79048e32686450ca218bc0918d8b1b7603ac1da854b04be1a5427787a706ca08a20c4c64d0c8a19441c280991b6e0ce400f8183a44a1bbc72041318c9a191432886310c523e447c68f890a3e04c46d8812380b6048a098c51f1f1a457c5bf8f13005e38e400c805f026104ce3268651025601ec32281331f223e347c4851f1186226c8579106826718bc31481331f523e8c28f854b09de0d944c38f16813302647db41338266105c7da41338af63ed47de851f0a9620ec26d84ef1136226485790bf06ca325478e843d11ed02660fa8fb880f701ec04c812b8ca23eba04cc07b013204ac3288f8e8257193432286510c6218a4095801b0266060c8af81891f6e3c845d28875132220847238a3d17121fe410a8f85223a24220c4c51f0aa62cfc3c08fa2826704ac00d81330436193432286511f6e2e9443688750fba208432686450ca23edc25b8a3d1592391a099c6310ca2)))) (q (q (ReplayFast.packedGroup 6 0x3c02787ad0092006448c80871ce209dc774808d24160f1c02b8de100063ff45bf8af708be1a3c1ee811d084901ae57b83830d1d013e001804f001e021c024891904e200644078e62809f003c0438049123209c43ef81e10032001c0de83c70c4a01ac04680e30006398c7e4885b013e37544b88787046e035c0118b7f02ae0b7c57b82150d1e2df48ec8383023a027416487f501de013c2b0885d05fe27ca035c00f0092246400c862504e2078476d8e1b10b6027c6cb8b831df901260038123001d010678e89731b71003e03d824100da010403a806d001e012475e806100d6390c55e83d704463e6c0378f8f078600b485c406fa42a17e2035c06d001e065c035915f0fb219044068fb51f1e107c00d8b3f110601ba035c06d00923af40078db9002e188c12a87dd108e01ac10a8211001e00a40368041062a0cc413d82910406234c0d98fb51f1e07742d6406b9b72005c258845f242a3e3c471914109de1d447d7404980da003c02080eb076a0854111822b048e36e472184b1087a08d2007c06d0082090478e8019009200fc03d8faf014a3e0c03581c901d60ed419c8215048e390c02f83190d9e13b47da910b1f762d6c1c3890d001e36e409a8f8e80d70904024806d00f602947c1803f1e3a0064020806100d6243405bc4ed1f7501ae03d8061048201240368faf014a3e0c01f8f1d00323e3c0358e4307ae3e6c20c82ab0bf101ae0368f8f0af6018400c8041079a01ac59f8f9b0a2e3eec08c8bbb0dfe1e6c8dd856502e90296553804080930124020824100da01d65538f828093010417d80490d860024120806d1e3a006403d80611f3618943758713103e42fc85780a51f762e2403a8fb51c86059c46d8f8e814b00240368f9b079200640208d5d1f6a4a2459a8f8e80f701b41208fa480db0104003803b154e01ec7ab4041814a036c0208797016d010605280db07ae218c00388dd0082108448c82831bd9010600388dd03c2000c09f80a501b60f5c43180090d0e010402f907f00da02e40788421223a381c10a81ca81731a1c0f080190ea213d409286bb212902960528241016f174c7d240a5800e000c46e813f0032078420c80b710c60294078891922921f7c90588db00a6015448780c5022e13bc0c38dec816f106400388dd03c2006455e8919042a45243ef91d9178a2a52052c003027e001c46e81e10032017420c80b9016e029432540ed890603b447e410b8006217a078c049006300fc01840e98a520b4c088409585a60252069d1cb02d5034622d86990edd033e3b6876b0ece0602059c02b041e11c467d80b301250336370803f010e00ac066890d0c5618e417782090efd03361f4846b019a45bc0bd8499041213a432e40cd88d6164422a84e9232d031e003806481330a444894075853201d2040c5d7042101ee0208f2e80df07647cd40438082010c034c069000e10e401d8005048e0ed41ab80610792001c00281690cad01a600384390076001412383b506ae489418a806901d215ec41d88b5025d01a601d8007007e00149128331048e43e455e86bd0f3629cc10386a30d5e120c11482cd0cde1cf428b871f01e2100a021c041000e00ec002843900860b9c0348357218a00540038005000629e4037878b0f8901be0038f3c80d300ec0038005076a08e40758033078a2dfc0378228808700ec0038f4a808301040218007007600141eb8f4a8087001c020803b00863d8417d823d00c2000c46c8ad10c4a3dcc3058bcc8087010401d8007099e00fc0028439157a091c91290f9076a0c5419883570af622d47b9879b14e6081c35186af090608a43ca87c680831a1c21c800700d2010c3b880db004202642678b3f02a20f34040909509de3a64020909700f629bc845409988561a1c83f80070ee20084124908b0c8a031c27680ce81031e3c28f84470e0101ee55e8813244901a600382e70d0e000c00483f7087201ec08c804107ae04fc74c8069211501ee003807387ae0012034c05f00760084034807309ea0a64068407380764252034c6b5034e4132023c247157a4894579802f21f20cbc13483ad05b20452020c041052e10e401d83d710c600640394041852e00ec02080430d0e078c21c803b0042011c74680690265011e01086870076011c73b807380be2632023c021087200ec1e688628083006401f8abd042a078c0cf881f2222206c85789ff045649a416084390076001c3128061089600c45bd8abb0a2e136c020404380061242020c43905ce04ca01fc041000619443278f9b008200fc23380430ca201cc3268fbd1b72007439f8057010e390a01fc03f0ca201cc020864f0c9a18bc31480471f363e947de8e430a3e2b6c242805f0aee3efc43d887d110e442c087844d12221352023c6510c9e011c7cd4075a44a0ea455e40478ca219347de80430ca21914039851f1f6a2af410a8344808700fc3288f1c807f01ec01f86511f4900fe020802d013202341b4803f06ee054a01fc64d0ca23ef401f80730c9a010404c808d005a0da4231846f132a175408580810ace194432286290c9e01d44b9851f1f6a3eec518872b008628ec0698047141d02660208973010201cc32686450ca23af47de8fb51b72147c203408d8932164c8b740858412062c13088d2807f1d2c040807b008200b4039864f0c9a1914328862f0c52) (q (ReplayFast.packedGroup 6 0x28e04788a1030e03e40c38d07061602844128327065e0eb40c8821f0159028657a808f8142021401e80c902ae008c0c38b39011e087c11283ad06020adc0868a9b14da1452047c187007a199c04784768143021408d80a1064e1e1c1d640a18236021449d8aaf07590216197815e807b03240ab802323ba2c3404287e5028a116c8b7921d064e11c423985f707620e0c08e8193030e0a444c7878715e205c406b8215000a02e4410819d007a068a042cb0d23ba02840a082111326085404240a18b2616248ee80c9045e055c01190e715ee028c3478383139204740c981110602028415f40c9854a0de406484fd0a021414011815702520ec40478223020105c607c817102fa2ce2080c0c909fa1404011850502ae04a41d8808f042a2fa4042c10116720a4400280850032068a080c11b01f220941a9821f06b9023e04784c70ccd03260118be9045e03241bc8189030e04044cc40c982ae088c41a80c90cce07344e88a7a832b45c407941939a0e489c59c419182ae008c04882690ccd063e3f288250bda16742de80f9030d06360c18fba83170a1c14686330fe506260118242830b0074027412580c2468a034c4190249003e00780688307003c2d34181801e149a06cc00f01b10146007805082ff003c3a6407d801e01f20bdc00f091905e600786a882eb003c44e416b801e15d201ac00f0069059e0078756829f003c0a74165801e0efa0a9c00f071504b6007812c82a3003c2244143801e16e206ac00f01a904fe00789de8277003c1b64137801e2c9209ac00f0aa904ce007852c8263003c171412f801e2a5a095c00f251d049600781ae8233003c4a34115801e09fa087c00f10a50426007883681ff003c46440fb801e1f1205ac00f016903de00786b281e7003c34140e9801e1142071c00f0ec5037600787b881b718ac49540d3a172390a01cc61b06460cb44db80390d8e25c43c380870fae0eb48fa82eb01d10096156802481a305940dd40cf801e2d1a066c00f03a1032e1de8458811718ec0fc808a81330c7402e80990fa5031614c800f10dd02f60078af88173003c36640b78c6618c40d687228167003c5b240ab801e2a72052c00f1075027e00783a0813b003c25c409b801e096204ac00f0ca9023601f890c8117284c15e851308d20c943384085a1ae020600786a680f71aac0024079801e189a03ac00f0b6d01c6007826e80db003c5ae4065801e0192035c00f05290196003826f0009013e0078656802300441348af28093091c07f401196c211fc579400f8482003c04380650092004400780dd009e1eb45538f871efa38ec75a8b9900da017401f8db3121a005c7ce84ed00e9013e027800f0022012403583f700ca0f1c01f80711c723acc7c58079002a03942d288c713260324111915f0c7622f44b887870b76083c30780d70d3221fc5d7407980ba01940248011001e002c31285b315d2211c7c885170d7a49dc3cd85ff0c020b045f883150dbe0202038c03f0092003c486806d00e201d6002802d0ba21904231821d044211bc166807503f606e4186834b0d1a102c204916e80eb1744110864107e6033c4868463105611ac8cb80d30c3a02140bf4071802204f4035806f803202da036c049001e25cc059847119f60344066406b80922a9c0354065809200440078aa70f5a021c06e80651d623df432c8e3680cb003c02480650022037404387ad003601b40028b6f00de477409e87271f3501be037800f0092004404387ad00360f1c03887270dd63e744338d5d1f3101c609d805d0f6a22f43c38e45023a143416682b712f901be007804901ba004475e406d801e012403284cf0022037401f87ad00360f1c463806d1d6a02ac75f406d80920194267803f001e0f1c4638011010e1eb400d806d1c763e74371928280db012403284cf007e003c1e388c70022021c00d85e500ba02ac722406b80223e0a032c0490022050c007404f801e1b84024c011001e1eb41208f9b00923af4043804f00ca3eba027c0110092003c1208ebd00de3e0c3d68f9b011a021c721807500e201b4002801900d601e402b8727102e013c148802b0c7a144c37e867102121f32035c0232326055c0354079848200446dc406d80ea01c40088049001e090475e87ad1f36021c11d81bf22fa03dc0dd804f0b4a01b404d40758022003c3d682411f36012475e808700ea00140df804f003602aa03ac011001e09040378f83010e390c0248ebd003213b45b78057009e028c6dc406f802201241208ebd09c20914494806f0e7608dc04a4071848200447dd406f8022012400782411d7a021c31084e714fa1cec87380fb020a44741af8005003200e47d780cb0f5a3e6c09380f3009e01b627785e50832258c0ac4065867e022c027404984820124008800f0f5a021c7cd8e4300ba1794027c0111f1d0126008800f0f5a021c1208f9b1c8601740248f1d00321fe40278faf072e01e47dd8fbd09da3e0c46783ff0d8e059c7da404f801e090400880491e3a00640438e4300ba1eb47cd85b31f7a07c47dd84ed1f060e4426c829114063ed2024c011001e0904020c0871c86065c23185d1017a0102008c04f00da0024024800f00223ba41dd80390b2e412c7ea807119b6306a008c00f00da00240038065002239c40e1804880db003c02787ad2072012448c80190c4a) (ReplayFast.packedGroup 6 0xa47cd802b01f100ce0148f9b024e00ca01acf9b078a004c01380351f7e03ac19c80390ad60524044835f133900e60068fa51f3600a41eb8e43004600fc1e28013002a059201ac00d1f4a3e6c01483d71c86008c01f83c50026005409c402980463eba013cf9b004e008c0cb80331f5d009e1d38f9a8047008c0048f9a8047009c0118f8e804f00347d2894d1c8600d47df80db02f1008e0068fa50046390c9128abd062a085420c801b01e602e406681530136050c482882108761b0c35c802503463efc7dd86d301c500960068fa5242a088c78e4023801a027c7d2401d9b6e00f475d400d801a007406582411f1e01e40068009048209c47cd401d807a0034401801d043e08940138459016200a401186bf0a76356c06f80250b5e0442012c45b0b1647b4620402384820034013845b0b16160400e82250dc20094011803d00720ee44b889d909fa14a408e86b9137a286410c839b059602ea014ca75004f00340118199001a0904239846d028e1b8401280e5007a390c01386c701723af43718f82804f27643eb886909690076011803d10061b84107801d02ba024c400846d136e1b1c4ec87d6803b02bc30684fe801b00341208fae801b09041e3802702460074010800d00520ccc0978079008201ec02b80750dba13d409e8fbb16fe1aec0d388671d75015e13b8e42808300a45538fbf003a03dc483800d06460ccc18a8027024601d427784f51f7601042be80e30efa1aec07082b1158e1bec37b86370e8e0c4c2a8404180d63ad2006c02702460074010800d078e01043d68f7d03063eec0678f850fee01b47c04041803a0e0435d8104803b00a47c78027099e007402083331d7901060158aa707020844109862b04be0104114803d014d01061ac835f031603ba00ecaa70242009c09184cf00820c8c02b801d08e21e1c3f8817701520a8c57540578242029c00ec0b9003a36e2020caa71f7e15f4090802b004e133c1c08211042618ac12f80a7045202d41ac835f2279009e0208f8f004e01ac7cd4029801a3e0a013c1970066190400680771f050036013806f001a015c32085d1005a457c10a8f9b218a00a202bc02700de00340cb80331f35009e006819708be116423184830066009c02b8fb502623e6a02bc00d0c76457c22f8463004e065c019845b0ad611642418f9b226a017472183c70036015c6dd84190fee291c7dd4057878e015c5b980851f7901be006806f0082009a037c05d001a01bc00d807d078e18fc13c406f801a0244037915e8123033c0ac85f880bb00341e382f28053390c2588db8804f00340cb80331f0e009c1e38013019201e46d8802f029a250a013c029001b048c006802701ae021c72187ad078e017402b803d029a052c5b7806d019e3eec6db87f702b10176091800d004e035c0274027810e390c013805703090036043800d012204f402e8185004d0176043800d0122390c12b80c31d6500360438e430f5a003475a805d015500365b78fbb00420f1c03680cf001a3b043fb8eba801b021c721802116de017436780ad1f7e02640068096815b00840368fbb099e00fc1e38b5b1f69024603180271f1d01be0568024804f00640378241004e02440f880cf1b7502461208090804f09040438471004e0fa431e8091818a3eea037c7ad0482024412084cf010e390c75a805d007e01bc0158eb5121a3efc00c8098819700ac09383e314c614143cc858b139e25ac4ca80ca809b00f40264025807a0092083c007021503ee0038356815b2b04056408d966a0232068c24105d1029e891847113c205da03ec0a31f7501ee010849708ca42b42b5845f013603dc20a910b02a900ce7c7807b218a00a47c7807b014e3e9486280231b3600cc23080d10c9201f2068c17f1e35029e03d90c5002a42b45d9845f1e36107c04d407b800a01ec1118e43042a08840538fa5242a017c07d835b096220e40688db681f7006c90a80fa80f70014721807b0036041c7d2805f03563eec27a921508b9041e0d581058036063200ec01d080904067a380071f2d0206698808081f3018409640f5807a36c2074ce4302763e4424280d700be10e4447813707ce3e4a06bc03d04ad03268af803d015b0bb405640c380ba013a056c0070f5a030c06480ad01ae3e5c003863f1f7613d40b340d780d6030a056c0c90186001c31f8fbb0c763eb475d80d7015a3ee206bc57d021103263d680c3000e18ec31580c902a63e62064c7ad0186001c7cd862b082e01e40a791490eaa0f52061c641000e3e3a056c0291a32001c3208f8f000e00a41e386410c7618fc7dd86e1015a0274000806d03063eb2056ceb51f0e3e647cb84f5217208fc71d40a99532044a012c02901ea088c0128800814713d408a40a18b4a013a048c03d1b65023e0bc8e42810b1fdc7dd40358d8600d4721403d811e08bc0648085104a055c0a2856b062a008c0508003007a09047d28e4300be024422f80e9110e3e0c4218fae8123055c0428145007a023c05185110192209419c859d0c1202846a44085811e028c0508003078600f40ab802302c648640b98fa51c860ddc02f84750122030c04283b5045606540544085845e023c05185130192228407c8b3902e60ddc4e9822323160c34082810708ea008c0ab80910142087c2658ad3166618ac266803d010a063c15382090d39))) (q (ReplayFast.packedGroup 5 0x5a00ac001000e002c79a40118012001c018400f841e084c87c801105350026005801500020074011800f000e0014912824721f2002400c8483004b2d8428180c0803301e444580010046001c002801d002a003c00c8abd048e10e41e480031e86180c4c8801101f5008e00c8001000e002408f40198002001c002801d244a091c87c8abd0012005400c8023001e08a41ce826915e60cea011c3cb0002001c00c8541003a002400a80451b39007600080070ae500260008007000a0de400080070012007400a8da101aa000c79a401d802a133c000800708721b1c49a889700c2001412390f9157a2a9c00680190a8200743148c0501da1a7a00ec001000e00341e4804b0d8e4a8c5fb801d1e7e3d040288f3a803b1b1c0a940198002001c1bc8004802b00040038015002f002c0914015801600040038f56801b000c000400b80e200061208017002a00a40008027001a3e9400e8e43000a00643778e43090a017c00280190016223c09b88751f7e1344046890f01d1007600b80150002008c00689e7002700bc0b79225048e2af4873832f05022bcc5b0878701062e9c25283ad028a347400989330b3a18cc2de90ee802f005c00e80010c7e00b200bc0010c7e00347d2805b22be36e200ac0250032005c00a80e5000a2bd46cd4015800245f400a85a4804b00040068fa5009e0184092917d01e1005604581de800300a4000802b1f7600347d28025002a049407385ca804b00347d280051d3a2af40128f13078605a40ba4025801a3e9401280fe802b00740008fbb004e00347d280330c7600d475980151d7500d60068fa502ea006c7c74033803a00b68af80a0803b00b41e180d3005a1904013800d02d63e92000c02b004e00347d28001003a00cc320894d011d00ce031804900090076000800d1f4a016c03180a0800300f40158fbb000200cc07a83c3004e00347d28d9b005a00747df889301a500767dd802b000200cc07a83c3004e366c320802d026636ec8e8801c806700347d280a3004a03ac5338fbe8003000400d80f4802b13d403c920b02120a140984001800200540198fbe802b0f0c00a802b004e007431c91cd026646c200ec121004e00347d2801d083a01e48a4887902c100ae00c802a8067009c0068fa515b623e40198e428057065c0068fa5005605d4078402b805600d44f38e42806b00ac45c833901d63eec013800d1f4a04ec2eb84571f0900ae7dd8197004e00347d28fbf0af200ac06c81751c8603c40198151005e049c07a40338906091c5b0402b89ea333448740279f3600dc019800d004e00d42b6802b1f1e04fc7d2402b801a3e9401380350ada) (q (ReplayFast.packedGroup 4 0x3c27a8001000e00140438f590d6a004455e922506a600fc123816d0302345c7aa8ac7004a45cc39a833b09061d9405b4011801200040038005157a48941a9803f048e021c00784f509de29cc19c833104d603ec1d68181014a3d6452e8f54801f003c0348001000e3dca007c06909e613c420c801b00022d140f080b300f202e404d80cd0a361f7c41091390956270c087811900a631dc6a080fc800700040018009000206f40088001002a003c00b800b00f2001c7a2801b007a07a47514017878e003c4c880650001003e00a800f0002001c0058da0801f003c00b800b0002001c00285231e4d005e000800700163a8c02c809c801f003c0048001037a00460058100801f002c0008007001e3d4402180c71e89003e00080071b42007c002801104e61d2c0ad8f45078e003c115817b1e921fdc0c18f4c802309cc00080070032010c00880051b423d4423080bf00b6145c08180d1005e222404b8ea28023000400c8043004203cc03c888704aa00740088e77002e35e200ed0531bca005e2bc812a8023002400080f3110e0064021801701ba0c540088de70256013414e4011800201e48888019002e09cc63f831d0a2e034400840198012005c00080071bba041c8198f45007640d403c80dd10b60c5418e8e6b009a3bc200bc001000e) (ReplayFast.packedGroup 3 0x680010006001c0058f3c800700140018001000e002c0394005800200140088009001d00460668095083200040028011017a23dc2d884ab03c2006c85787dd214a100459e805500a6431c0e385170a8e176c08b82510582004c03f80670155004e00482af18bd004620c813500120014000800f800e3d82002c4190036050c000800503c213cc27884ef0832006c05980790172026c06680810a361f7c31288212272117c24184ab138610fc148805500a631dc22c811700ce03f44be8c26800b00040038005010e004405280fb008e003a008c009002200040038005010e13d47ac80130012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40091 : (runProg 6 (evenMask 217) (s40091,get4 s40091 0) p40091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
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
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h50 h51 h54 h57 h69 h74 h75 h85 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s40091 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,Z7740,(R u1 Z4 1)⟩,⟨(R Z1038 u68 68),Z4854,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5866,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2466 48),Z7026,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z286,Z3651,Z7830,Z286⟩,⟨Z1284,Z5143,Z1284,Z1284⟩,⟨(R Z1976 u118 118),Z6310,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2678,Z7150,Z2678,Z2678⟩⟩,⟨⟨(R u75 Z547 75),Z3866,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1440 96),Z5360,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2169 74),Z6528,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3005,Z7477,Z3005,Z3005⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4276,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1603 96),Z5692,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2326,(R (R Z6896 u54 54) u118 118),Z2326,Z2326⟩,⟨Z3165,Z7582,Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,(R (R Z7761 u54 54) u118 118),(R u1 Z45 1)⟩,⟨(R u85 Z1126 85),Z4921,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1845,Z6062,Z1845,Z1845⟩,⟨(R u112 Z2487 112),Z7081,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z308,Z3704,Z308,Z308⟩,⟨Z1335,Z5186,Z1335,Z1335⟩,⟨Z2021,Z6349,Z2021,Z2021⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7401,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z618,Z3894,Z618,Z618⟩,⟨(R Z1490 u21 21),Z5393,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R Z2212 u11 11),Z6580,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3048,Z7499,Z3048,Z3048⟩⟩,⟨⟨(R Z907 u50 50),Z4512,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u96 Z1647 96),Z5733,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2344,Z6950,Z2344,Z2344⟩,⟨(R u119 Z3254 119),Z7605,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3555,(R (R Z7782 u54 54) u118 118),(R u4 Z155 4)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5057,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1879,Z6100,Z1879,Z1879⟩,⟨(R u113 Z2558 113),Z7101,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z352 u69 69),Z3769,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1360,Z5258,Z1360,Z1360⟩,⟨(R u112 Z2065 112),(R (R Z6384 u54 54) u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2934 113),Z7421,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z660,Z4017,Z660,Z660⟩,⟨(R u32 Z1522 32),Z5464,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u75 Z2234 75),Z6623,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3099,Z7529,Z3099,Z3099⟩⟩,⟨⟨(R Z957 u3 3),Z4701,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5764,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2377 112),Z6983,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3321,Z7688,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3616,Z7805,(R u1 Z212 1)⟩,⟨(R u96 Z1232 96),Z5087,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1931,Z6144,Z1931,Z1931⟩,⟨Z2648,Z7131,Z2648,Z2648⟩⟩,⟨⟨(R u74 Z499 74),Z3832,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u75 Z1402 75),Z5287,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2115,Z6428,Z2115,Z2115⟩,⟨Z2984,Z7452,Z2984,Z2984⟩⟩,⟨⟨Z721,Z4152,Z721,Z721⟩,⟨(R u96 Z1560 96),Z5597,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2280 112),(R (R Z6680 u54 54) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3127 u57 57),(R (R Z7547 u54 54) u118 118),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u4 Z992 4),Z4763,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1750,Z5815,Z1750,Z1750⟩,⟨(R u48 Z2409 48),(R (R Z7004 u54 54) u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3359,(R (R Z7707 u54 54) u118 118),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3449,Z7745,(R u1 Z14 1)⟩,⟨(R u85 Z1070 85),Z4862,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1808,Z5871,Z1808,Z1808⟩,⟨(R u112 Z2474 112),Z7034,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z290,Z3666,(R (R Z7835 u54 54) u118 118),Z290⟩,⟨(R Z1302 u81 81),Z5147,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2004,Z6320,Z2004,Z2004⟩,⟨(R (R (R Z2705 u21 21) u54 54) u55 55),Z7155,(R (R (R Z2705 u21 21) u54 54) u55 55),(R (R (R Z2705 u21 21) u54 54) u55 55)⟩⟩,⟨⟨(R u75 Z557 75),Z3872,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1450 96),Z5369,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2176,Z6544,Z2176,Z2176⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7482 u54 54) u118 118),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4317,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1607 96),Z5700,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2330,Z6932,Z2330,Z2330⟩,⟨Z3191,Z7589,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3505,Z7768,(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1147 u118 118),Z4942,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1856,Z6074,Z1856,Z1856⟩,⟨(R u113 Z2506 113),Z7086,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z321 u3 3),Z3719,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u74 Z1339 74),Z5198,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2030,Z6358,Z2030,Z2030⟩,⟨(R Z2865 u55 55),Z7405,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z626,Z3973,Z626,Z626⟩,⟨(R u85 Z1501 85),Z5405,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u75 Z2219 75),Z6596,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3052,Z7514,Z3052,Z3052⟩⟩,⟨⟨Z922,Z4572,Z922,Z922⟩,⟨(R u96 Z1651 96),Z5743,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2348,(R (R Z6954 u54 54) u118 118),Z2348,Z2348⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7610,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3561,(R (R Z7788 u54 54) u118 118),(R u4 Z159 4)⟩,⟨(R u119 Z1193 119),Z5063,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1887,Z6118,Z1887,Z1887⟩,⟨(R u113 Z2604 113),Z7106,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u4 Z360 4),Z3793,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨Z1375,Z5262,Z1375,Z1375⟩,⟨(R u112 Z2073 112),Z6400,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2942,Z7437,Z2942,Z2942⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4035,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1532 32),Z5526,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2248 48),Z6632,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3104,Z7533,Z3104,Z3104⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4732,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5776,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2387 112),(R (R Z6987 u54 54) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3325,(R (R Z7692 u54 54) u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z257,Z3620,(R (R Z7810 u54 54) u118 118),Z257⟩,⟨(R u96 Z1241 96),Z5104,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z1950 u54 54),(R (R Z6152 u54 54) u118 118),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2664,Z7136,Z2664,Z2664⟩⟩,⟨⟨(R u74 Z503 74),Z3852,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1408,Z5304,Z1408,Z1408⟩,⟨(R Z2133 u73 73),Z6440,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2988,(R (R Z7456 u54 54) u118 118),Z2988,Z2988⟩⟩,⟨⟨(R Z747 u11 11),Z4177,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1575 32),Z5643,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2287 112),Z6704,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3141,(R (R Z7552 u54 54) u118 118),Z3141,Z3141⟩⟩,⟨⟨(R u4 Z1005 4),Z4778,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1756,Z5837,Z1756,Z1756⟩,⟨(R u112 Z2429 112),Z7009,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3378,(R (R Z7713 u54 54) u118 118),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,(R (R Z7749 u54 54) u118 118),(R u65 Z27 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4900,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1815,Z6030,Z1815,Z1815⟩,⟨(R u112 Z2478 112),Z7071,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3677,Z7842,(R Z295 u69 69)⟩,⟨Z1307,Z5156,Z1307,Z1307⟩,⟨Z2010,Z6328,Z2010,Z2010⟩,⟨(R u119 Z2823 119),Z7161,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3878,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1457 96),Z5376,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u74 Z2180 74),(R (R Z6552 u54 54) u118 118),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3028,Z7490,Z3028,Z3028⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4361,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1628 32),Z5706,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2335,Z6937,Z2335,Z2335⟩,⟨(R Z3210 u118 118),Z7595,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3531,Z7773,(R u65 Z126 65)⟩,⟨(R (R Z1171 u21 21) u55 55),Z5007,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨(R Z1867 u68 68),(R (R Z6081 u54 54) u118 118),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2513 113),(R (R Z7090 u54 54) u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z333,Z3759,Z333,Z333⟩,⟨(R u74 Z1343 74),Z5225,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u48 Z2044 48),Z6366,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2876 119),Z7412,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z634,Z3989,Z634,Z634⟩,⟨(R u85 Z1507 85),Z5412,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2226,Z6604,Z2226,Z2226⟩,⟨Z3077,Z7520,Z3077,Z3077⟩⟩,⟨⟨Z927,Z4609,Z927,Z927⟩,⟨(R u96 Z1655 96),Z5747,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2359 48),Z6961,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7615,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3572,Z7795,(R u4 (R Z163 u3 3) 4)⟩,⟨(R u32 Z1209 32),Z5068,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1896,Z6128,Z1896,Z1896⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7121,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R Z400 u68 68),Z3808,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨Z1388,Z5266,Z1388,Z1388⟩,⟨Z2084,Z6412,Z2084,Z2084⟩,⟨Z2962,Z7442,Z2962,Z2962⟩⟩,⟨⟨(R Z694 u10 10),Z4059,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1546 96),Z5547,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2259 48),Z6648,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3109,Z7538,Z3109,Z3109⟩⟩,⟨⟨Z972,Z4739,Z972,Z972⟩,⟨Z1727,Z5780,Z1727,Z1727⟩,⟨Z2401,Z6994,Z2401,Z2401⟩,⟨Z3331,Z7698,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z263,Z3637,Z7817,Z263⟩,⟨(R u96 Z1247 96),Z5127,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1957,Z6163,Z1957,Z1957⟩,⟨Z2670,(R (R Z7140 u54 54) u118 118),Z2670,Z2670⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3857,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1419 32),Z5311,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2138,Z6448,Z2138,Z2138⟩,⟨Z2992,(R (R Z7463 u54 54) u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u75 Z762 75),Z4212,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1579 32),Z5661,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2302,Z6887,Z2302,Z2302⟩,⟨Z3150,(R (R Z7558 u54 54) u118 118),Z3150,Z3150⟩⟩,⟨⟨Z1016,Z4794,Z1016,Z1016⟩,⟨Z1761,Z5855,Z1761,Z1761⟩,⟨(R u112 Z2433 112),Z7014,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3392,(R (R Z7724 u54 54) u118 118),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3488,(R (R Z7754 u54 54) u118 118),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1117 u21 21) u54 54),Z4905,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R u4 Z1822 4),Z6048,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u112 Z2482 112),Z7076,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z300,Z3697,Z7852,Z300⟩,⟨Z1316,Z5178,Z1316,Z1316⟩,⟨(R u119 Z2017 119),Z6342,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2833 119),(R (R Z7166 u54 54) u118 118),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3882,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨Z1478,Z5381,Z1478,Z1478⟩,⟨Z2191,Z6568,Z2191,Z2191⟩,⟨Z3044,Z7494,Z3044,Z3044⟩⟩,⟨⟨Z894,Z4449,Z894,Z894⟩,⟨(R u96 Z1643 96),Z5713,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2340,Z6943,Z2340,Z2340⟩,⟨(R Z3236 u55 55),Z7599,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3539,(R (R Z7777 u54 54) u118 118),(R u65 Z130 65)⟩,⟨(R u85 Z1177 85),Z5028,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1871,Z6092,Z1871,Z1871⟩,⟨(R u113 Z2551 113),Z7097,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z347 u69 69),Z3763,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u74 Z1350 74),Z5247,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2050 48),Z6376,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2927 113),Z7416,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z644 u9 9),Z4007,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u85 Z1512 85),Z5416,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u75 Z2230 75),(R (R Z6610 u54 54) u118 118),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3082,Z7524,Z3082,Z3082⟩⟩,⟨⟨(R Z933 u81 81),Z4673,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1659,Z5757,Z1659,Z1659⟩,⟨(R u48 Z2363 48),(R (R Z6966 u54 54) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3317,Z7622,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3596,Z7800,(R u1 Z199 1)⟩,⟨(R u32 Z1218 32),Z5072,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6136,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2628,Z7126,Z2628,Z2628⟩⟩,⟨⟨(R Z405 u68 68),Z3828,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u75 Z1396 75),Z5272,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6418,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7446,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4129,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1556 96),Z5576,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2273 112),Z6664,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3119,Z7543,Z3119,Z3119⟩⟩,⟨⟨(R Z986 u81 81),Z4751,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1735 u50 50),Z5787,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u48 Z2405 48),Z6999,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3339,Z7703,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z270,Z3644,Z7822,Z270⟩,⟨(R (R Z1278 u9 9) u57 57),Z5138,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z1972,Z6294,Z1972,Z1972⟩,⟨Z2674,Z7145,Z2674,Z2674⟩⟩,⟨⟨(R u75 Z543 75),Z3861,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u32 Z1426 32),Z5342,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2162 u10 10),Z6508,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2996,Z7472,Z2996,Z2996⟩⟩,⟨⟨(R u75 Z767 75),Z4233,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1599 96),Z5671,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2312,Z6892,Z2312,Z2312⟩,⟨(R Z3156 u117 117),Z7565,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z1028,Z4828,Z1028,Z1028⟩,⟨Z1770,Z5860,Z1770,Z1770⟩,⟨(R u112 Z2437 112),Z7021,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3397,Z7733,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3439,Z7741,(R u1 Z6 1)⟩,⟨(R Z1039 u68 68),Z4859,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5868,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2471 48),(R (R Z7028 u54 54) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z287,Z3661,Z7831,Z287⟩,⟨Z1287,Z5144,Z1287,Z1287⟩,⟨Z1977,Z6314,Z1977,Z1977⟩,⟨Z2679,Z7151,Z2679,Z2679⟩⟩,⟨⟨(R u75 Z548 75),Z3868,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1444 96),Z5362,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2170,Z6532,Z2170,Z2170⟩,⟨Z3006,Z7478,Z3006,Z3006⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4293,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1604 96),Z5696,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2327,Z6898,Z2327,Z2327⟩,⟨Z3181,(R (R Z7583 u54 54) u118 118),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3498,(R (R Z7762 u54 54) u118 118),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 Z1127 85),Z4926,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1846,Z6066,Z1846,Z1846⟩,⟨(R u49 Z2500 49),Z7082,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z309,Z3706,Z309,Z309⟩,⟨(R u74 Z1336 74),Z5189,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u119 Z2022 119),Z6350,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7402,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z620,Z3902,Z620,Z620⟩,⟨(R u85 Z1497 85),Z5394,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R Z2214 u11 11),(R (R Z6582 u54 54) u118 118),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3049,Z7500,Z3049,Z3049⟩⟩,⟨⟨(R Z908 u50 50),Z4533,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u96 Z1648 96),Z5738,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2345,Z6951,Z2345,Z2345⟩,⟨(R u119 Z3255 119),Z7606,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3557,Z7784,(R u4 Z156 4)⟩,⟨(R u85 Z1188 85),Z5059,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1880,Z6110,Z1880,Z1880⟩,⟨(R Z2574 u118 118),(R (R Z7102 u54 54) u118 118),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z353,Z3771,Z353,Z353⟩,⟨Z1362,Z5259,Z1362,Z1362⟩,⟨(R u112 Z2067 112),Z6394,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2936 113),Z7422,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4025,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1523 32),Z5480,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u75 Z2235 75),Z6624,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3100,Z7530,Z3100,Z3100⟩⟩,⟨⟨(R Z958 u51 51),Z4705,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5765,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2378 112),Z6984,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3322,Z7689,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z247,Z3617,Z7806,Z247⟩,⟨(R u96 Z1235 96),Z5092,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1942,Z6146,Z1942,Z1942⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7132 u54 54) u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u74 Z500 74),Z3842,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u75 Z1403 75),Z5293,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2121,(R (R Z6430 u54 54) u118 118),Z2121,Z2121⟩,⟨Z2985,Z7453,Z2985,Z2985⟩⟩,⟨⟨Z724,Z4153,Z724,Z724⟩,⟨(R u96 Z1561 96),Z5603,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2281 112),(R (R Z6684 u54 54) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3130 u57 57),Z7549,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z993,Z4768,Z993,Z993⟩,⟨Z1751,Z5816,Z1751,Z1751⟩,⟨(R u48 Z2410 48),Z7006,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3372,Z7709,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3452,Z7746,(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4865,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1812,Z5872,Z1812,Z1812⟩,⟨(R u112 Z2475 112),Z7036,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z292,Z3668,(R (R Z7836 u54 54) u118 118),Z292⟩,⟨(R (R Z1304 u73 73) u81 81),Z5148,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u119 Z2006 119),Z6322,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2818 119),Z7156,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R u75 Z558 75),Z3874,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1451 96),Z5370,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2177 74),Z6546,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7486,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4333,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1608 96),Z5702,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2332,Z6933,Z2332,Z2332⟩,⟨(R Z3206 u118 118),Z7590,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3506,Z7769,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1148,Z4947,Z1148,Z1148⟩,⟨Z1858,Z6076,Z1858,Z1858⟩,⟨(R u113 Z2508 113),Z7087,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z322 u3 3),Z3724,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1340,Z5203,Z1340,Z1340⟩,⟨(R u48 Z2032 48),Z6360,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2866 u54 54),(R (R Z7406 u54 54) u118 118),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z627,Z3977,Z627,Z627⟩,⟨Z1502,Z5408,Z1502,Z1502⟩,⟨Z2223,Z6600,Z2223,Z2223⟩,⟨Z3054,Z7515,Z3054,Z3054⟩⟩,⟨⟨Z923,Z4575,Z923,Z923⟩,⟨(R u96 Z1652 96),Z5744,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2349 48),Z6956,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7611,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3564,(R (R Z7789 u54 54) u118 118),(R u4 Z160 4)⟩,⟨Z1201,Z5065,Z1201,Z1201⟩,⟨Z1891,Z6119,Z1891,Z1891⟩,⟨(R u113 Z2605 113),Z7118,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u4 Z372 4),Z3794,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨(R Z1381 u11 11),Z5263,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u112 Z2074 112),Z6406,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2946,Z7438,Z2946,Z2946⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4037,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1533 32),Z5529,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2249 48),(R (R Z6634 u54 54) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3105,(R (R Z7534 u54 54) u118 118),Z3105,Z3105⟩⟩,⟨⟨Z967,Z4733,Z967,Z967⟩,⟨Z1712,Z5777,Z1712,Z1712⟩,⟨(R u112 Z2388 112),Z6989,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3326,Z7694,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z258,Z3632,(R (R Z7811 u54 54) u118 118),Z258⟩,⟨(R u96 Z1242 96),Z5105,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1951,Z6158,Z1951,Z1951⟩,⟨Z2665,Z7137,Z2665,Z2665⟩⟩,⟨⟨(R u74 Z504 74),Z3854,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1413,Z5305,Z1413,Z1413⟩,⟨(R Z2134 u73 73),Z6442,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2989,Z7458,Z2989,Z2989⟩⟩,⟨⟨Z748,Z4181,Z748,Z748⟩,⟨(R u32 Z1576 32),Z5649,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2295,Z6708,Z2295,Z2295⟩,⟨Z3143,Z7554,Z3143,Z3143⟩⟩,⟨⟨(R u4 Z1008 4),Z4779,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨Z1757,Z5849,Z1757,Z1757⟩,⟨(R u112 Z2430 112),Z7010,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3380,Z7717,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3460,Z7751,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4902,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1817,Z6032,Z1817,Z1817⟩,⟨(R u112 Z2479 112),Z7072,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3679,(R (R Z7846 u54 54) u118 118),(R Z296 u69 69)⟩,⟨Z1309,Z5160,Z1309,Z1309⟩,⟨Z2014,(R (R Z6330 u54 54) u118 118),Z2014,Z2014⟩,⟨(R u119 Z2830 119),Z7162,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z3879,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1458 96),Z5377,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u74 Z2182 74),Z6562,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3031,Z7491,Z3031,Z3031⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4389,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1629 32),Z5707,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2336,Z6939,Z2336,Z2336⟩,⟨Z3211,Z7596,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3534,Z7774,(R u65 Z127 65)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5012,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R Z1868 u68 68),(R (R Z6082 u54 54) u118 118),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2518 113),Z7093,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z336,Z3760,Z336,Z336⟩,⟨(R u74 Z1347 74),Z5230,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2045 48),Z6368,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2892 u118 118),Z7413,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z638,Z3993,Z638,Z638⟩,⟨(R u85 Z1509 85),Z5413,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2227,Z6605,Z2227,Z2227⟩,⟨Z3078,Z7521,Z3078,Z3078⟩⟩,⟨⟨(R Z930 u81 81),Z4613,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1656 96),Z5750,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2360 48),Z6962,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7617,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3575,Z7796,(R u4 (R Z164 u3 3) 4)⟩,⟨(R u32 Z1210 32),Z5069,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1897,Z6130,Z1897,Z1897⟩,⟨(R u113 Z2615 113),Z7122,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z401 u68 68),Z3823,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u75 Z1389 75),Z5267,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R Z2104 u57 57),Z6414,(R Z2104 u57 57),(R Z2104 u57 57)⟩,⟨Z2965,Z7443,Z2965,Z2965⟩⟩,⟨⟨Z695,Z4101,Z695,Z695⟩,⟨(R u96 Z1547 96),Z5548,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2260 48),Z6652,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3113,Z7539,Z3113,Z3113⟩⟩,⟨⟨(R Z983 u81 81),Z4740,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1730,Z5784,Z1730,Z1730⟩,⟨(R u48 Z2402 48),Z6995,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3333,Z7699,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z267,Z3639,(R (R Z7818 u54 54) u118 118),Z267⟩,⟨Z1254,Z5133,Z1254,Z1254⟩,⟨Z1959,Z6164,Z1959,Z1959⟩,⟨Z2671,Z7142,Z2671,Z2671⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3858,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1420 32),Z5330,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2141,Z6498,Z2141,Z2141⟩,⟨Z2993,Z7468,Z2993,Z2993⟩⟩,⟨⟨(R u75 Z763 75),Z4216,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u32 Z1580 32),Z5666,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2305,Z6888,Z2305,Z2305⟩,⟨(R Z3152 u117 117),(R (R Z7559 u54 54) u118 118),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z1017,Z4796,Z1017,Z1017⟩,⟨Z1762,Z5856,Z1762,Z1762⟩,⟨(R u112 Z2434 112),Z7016,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3393,(R (R Z7725 u54 54) u118 118),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3489,Z7756,(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1119 u21 21) u54 54),Z4910,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1824,Z6050,Z1824,Z1824⟩,⟨(R u112 Z2483 112),(R (R Z7077 u54 54) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z302,Z3699,Z302,Z302⟩,⟨(R Z1328 u10 10),Z5183,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2018,Z6344,Z2018,Z2018⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7170,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z3884,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨Z1482,Z5382,Z1482,Z1482⟩,⟨Z2200,Z6572,Z2200,Z2200⟩,⟨Z3045,Z7495,Z3045,Z3045⟩⟩,⟨⟨Z904,Z4493,Z904,Z904⟩,⟨(R u96 Z1644 96),Z5714,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2341,Z6946,Z2341,Z2341⟩,⟨(R u119 Z3248 119),(R (R Z7600 u54 54) u118 118),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3540,Z7779,(R u4 Z152 4)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5044,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1873,Z6094,Z1873,Z1873⟩,⟨(R u113 Z2552 113),Z7098,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z348 u69 69),Z3764,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u74 Z1352 74),Z5248,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2058 112),Z6378,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2928 113),Z7417,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z647,Z4009,Z647,Z647⟩,⟨Z1515,Z5417,Z1515,Z1515⟩,⟨(R u75 Z2231 75),(R (R Z6612 u54 54) u118 118),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3086,Z7525,Z3086,Z3086⟩⟩,⟨⟨(R Z934 u81 81),Z4689,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5758,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2364 48),Z6969,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3318,(R (R Z7624 u54 54) u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3613,Z7801,(R u1 Z201 1)⟩,⟨(R u32 Z1219 32),Z5077,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6140,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2645,Z7128,Z2645,Z2645⟩⟩,⟨⟨(R u74 Z496 74),Z3829,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1397,Z5274,Z1397,Z1397⟩,⟨(R (R Z2109 u9 9) u57 57),Z6420,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2978,(R (R Z7448 u54 54) u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u74 Z704 74),Z4137,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1557 96),Z5581,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2274 112),Z6668,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3120,Z7544,Z3120,Z3120⟩⟩,⟨⟨(R Z988 u81 81),Z4752,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1736 u50 50),Z5788,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u48 Z2406 48),Z7000,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3351,Z7704,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z271,Z3645,(R (R Z7824 u54 54) u118 118),Z271⟩,⟨(R (R Z1279 u9 9) u57 57),Z5140,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R Z1973 u118 118),Z6298,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2675,Z7146,Z2675,Z2675⟩⟩,⟨⟨(R u75 Z544 75),Z3862,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1430 32),Z5353,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2164,Z6512,Z2164,Z2164⟩,⟨Z2997,Z7473,Z2997,Z2997⟩⟩,⟨⟨(R u75 Z768 75),Z4235,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1600 96),Z5679,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2313,Z6893,Z2313,Z2313⟩,⟨(R Z3157 u117 117),Z7566,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z1030,Z4839,Z1030,Z1030⟩,⟨(R Z1786 u51 51),Z5863,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2457 48),(R (R Z7022 u54 54) u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3399,Z7735,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3445,Z7742,(R u1 Z7 1)⟩,⟨(R Z1040 u68 68),Z4860,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1796,Z5869,Z1796,Z1796⟩,⟨(R u112 Z2472 112),(R (R Z7029 u54 54) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z288,Z3663,Z7832,Z288⟩,⟨Z1293,Z5145,Z1293,Z1293⟩,⟨Z1990,Z6316,Z1990,Z1990⟩,⟨Z2680,Z7152,Z2680,Z2680⟩⟩,⟨⟨(R u75 Z555 75),Z3869,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u96 Z1445 96),Z5363,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2171 74),Z6534,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3009,(R (R Z7480 u54 54) u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4299,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1605 96),Z5697,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2328,Z6899,Z2328,Z2328⟩,⟨(R Z3182 u54 54),Z7586,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,Z7766,(R u65 Z67 65)⟩,⟨(R u85 Z1129 85),Z4927,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1847,Z6068,Z1847,Z1847⟩,⟨(R u49 Z2501 49),Z7084,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z310,Z3708,Z310,Z310⟩,⟨Z1337,Z5191,Z1337,Z1337⟩,⟨(R u119 Z2023 119),Z6351,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2840,Z7403,Z2840,Z2840⟩⟩,⟨⟨Z621,Z3938,Z621,Z621⟩,⟨Z1498,Z5403,Z1498,Z1498⟩,⟨Z2217,(R (R Z6584 u54 54) u118 118),Z2217,Z2217⟩,⟨Z3050,Z7512,Z3050,Z3050⟩⟩,⟨⟨Z920,Z4535,Z920,Z920⟩,⟨(R u96 Z1649 96),Z5741,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2346,Z6952,Z2346,Z2346⟩,⟨Z3260,(R (R Z7607 u54 54) u118 118),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3559,Z7785,(R u4 Z157 4)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5060,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1881,Z6112,Z1881,Z1881⟩,⟨(R u119 (R u113 Z2602 113) 119),Z7104,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨(R u4 Z354 4),Z3773,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨Z1371,Z5260,Z1371,Z1371⟩,⟨(R u112 Z2070 112),Z6396,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2937 113),Z7434,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4029,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1530 32),Z5505,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2236,Z6628,Z2236,Z2236⟩,⟨Z3101,Z7531,Z3101,Z3101⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4711,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5774,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2385 112),Z6985,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3323,Z7690,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z250,Z3618,Z7807,Z250⟩,⟨(R u96 Z1236 96),Z5097,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1946,Z6148,Z1946,Z1946⟩,⟨(R (R Z2652 u50 50) u51 51),Z7134,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u74 Z501 74),Z3848,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u75 Z1405 75),Z5298,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2130,(R (R Z6432 u54 54) u118 118),Z2130,Z2130⟩,⟨Z2986,Z7454,Z2986,Z2986⟩⟩,⟨⟨Z738,Z4169,Z738,Z738⟩,⟨(R u32 Z1573 32),Z5624,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2285 112),(R (R Z6686 u54 54) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3131 u57 57),Z7550,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u4 Z995 4),Z4773,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨Z1753,Z5832,Z1753,Z1753⟩,⟨(R u48 Z2411 48),Z7007,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3373,Z7710,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3454,Z7747,(R u65 Z19 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4875,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1813,Z5946,Z1813,Z1813⟩,⟨(R u112 Z2476 112),Z7068,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z293,Z3670,Z7840,Z293⟩,⟨(R (R Z1305 u73 73) u81 81),Z5151,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2007,Z6324,Z2007,Z2007⟩,⟨(R u119 Z2821 119),Z7157,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3875,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1452 96),Z5373,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2178 74),Z6548,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7487,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4349,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1624,Z5704,Z1624,Z1624⟩,⟨Z2333,Z6935,Z2333,Z2333⟩,⟨Z3207,Z7591,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3510,Z7770,(R u65 Z71 65)⟩,⟨(R Z1169 u21 21),Z4951,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1865,Z6078,Z1865,Z1865⟩,⟨(R u113 Z2509 113),Z7088,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z323 u3 3),Z3756,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u74 Z1341 74),Z5205,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2038 48),Z6362,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2872 119),Z7409,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z628,Z3981,Z628,Z628⟩,⟨(R u85 Z1503 85),Z5409,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u75 Z2224 75),Z6601,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3066,Z7516,Z3066,Z3066⟩⟩,⟨⟨Z924,Z4579,Z924,Z924⟩,⟨(R u96 Z1653 96),Z5745,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2351 48),Z6957,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7612,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3566,(R (R Z7790 u54 54) u118 118),(R u4 Z161 4)⟩,⟨(R u32 Z1203 32),Z5066,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1893,Z6120,Z1893,Z1893⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7119,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z377,Z3799,Z377,Z377⟩,⟨Z1382,Z5264,Z1382,Z1382⟩,⟨(R u112 Z2076 112),Z6408,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2958,(R (R Z7439 u54 54) u118 118),Z2958,Z2958⟩⟩,⟨⟨Z671,Z4039,Z671,Z671⟩,⟨(R u32 Z1534 32),Z5537,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2254 48),(R (R Z6636 u54 54) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3107,Z7536,Z3107,Z3107⟩⟩,⟨⟨Z968,Z4734,Z968,Z968⟩,⟨Z1723,Z5778,Z1723,Z1723⟩,⟨(R u112 Z2389 112),Z6990,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3327,Z7696,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z261,Z3633,Z7815,Z261⟩,⟨(R u96 Z1244 96),Z5110,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1954,Z6160,Z1954,Z1954⟩,⟨Z2668,Z7138,Z2668,Z2668⟩⟩,⟨⟨(R u74 Z505 74),Z3855,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1414 32),Z5306,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2135 u73 73),Z6444,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2990,Z7459,Z2990,Z2990⟩⟩,⟨⟨(R Z749 u11 11),Z4197,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1577 32),Z5658,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2300,Z6712,Z2300,Z2300⟩,⟨Z3144,Z7555,Z3144,Z3144⟩⟩,⟨⟨(R u4 Z1009 4),Z4788,(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨Z1759,Z5851,Z1759,Z1759⟩,⟨(R u112 Z2431 112),(R (R Z7011 u54 54) u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3384,(R (R Z7718 u54 54) u118 118),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3462,Z7752,Z35⟩,⟨Z1095,Z4903,Z1095,Z1095⟩,⟨Z1818,Z6042,Z1818,Z1818⟩,⟨(R u112 Z2480 112),Z7073,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3680,(R (R Z7847 u54 54) u118 118),(R Z298 u69 69)⟩,⟨Z1312,Z5164,Z1312,Z1312⟩,⟨(R u119 Z2015 119),(R (R Z6332 u54 54) u118 118),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2831 119),(R (R Z7164 u54 54) u118 118),(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z3880,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨Z1466,Z5379,Z1466,Z1466⟩,⟨Z2183,Z6564,Z2183,Z2183⟩,⟨Z3032,Z7492,Z3032,Z3032⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4401,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1631 32),Z5711,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2338,Z6940,Z2338,Z2338⟩,⟨Z3234,Z7597,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3536,Z7775,(R u75 (R u65 Z128 65) 75)⟩,⟨(R (R Z1174 u21 21) u55 55),Z5016,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R Z1869 u68 68),(R (R Z6083 u54 54) u118 118),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z7094,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨Z345,Z3761,Z345,Z345⟩,⟨Z1348,Z5236,Z1348,Z1348⟩,⟨(R u48 Z2047 48),Z6370,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2921 113),Z7414,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z640 u9 9),Z3997,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u85 Z1510 85),Z5414,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u75 Z2228 75),Z6606,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3080,Z7522,Z3080,Z3080⟩⟩,⟨⟨(R Z931 u81 81),Z4620,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1657 96),Z5751,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2361 48),Z6964,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7618 u54 54) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3577,Z7797,(R u4 (R Z165 u3 3) 4)⟩,⟨(R u32 Z1215 32),Z5070,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1899,Z6132,Z1899,Z1899⟩,⟨(R u113 Z2616 113),(R (R Z7123 u54 54) u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z403,Z3826,Z403,Z403⟩,⟨Z1390,Z5269,Z1390,Z1390⟩,⟨(R Z2105 u9 9),Z6416,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7444,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z697 u10 10),Z4123,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1548 96),Z5573,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2261 48),(R (R Z6656 u54 54) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3114,Z7540,Z3114,Z3114⟩⟩,⟨⟨(R Z984 u81 81),Z4741,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1733 u50 50),Z5785,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2403 48),(R (R Z6996 u54 54) u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3335,(R (R Z7700 u54 54) u118 118),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z268,Z3641,Z7820,Z268⟩,⟨Z1255,Z5135,Z1255,Z1255⟩,⟨Z1963,Z6166,Z1963,Z1963⟩,⟨Z2672,Z7143,Z2672,Z2672⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3859,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1424 32),Z5336,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2144,Z6500,Z2144,Z2144⟩,⟨Z2994,(R (R Z7469 u54 54) u118 118),Z2994,Z2994⟩⟩,⟨⟨Z765,Z4221,Z765,Z765⟩,⟨(R u32 Z1581 32),Z5668,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2308,Z6890,Z2308,Z2308⟩,⟨(R Z3153 u117 117),(R (R Z7560 u54 54) u118 118),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z1019,Z4803,Z1019,Z1019⟩,⟨Z1763,Z5857,Z1763,Z1763⟩,⟨(R u112 Z2435 112),(R (R Z7017 u54 54) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3394,(R (R Z7726 u54 54) u118 118),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3493,Z7757,(R u1 Z41 1)⟩,⟨(R u85 Z1122 85),Z4911,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u4 Z1828 4),Z6052,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u112 Z2484 112),Z7079,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z303,Z3701,Z303,Z303⟩,⟨(R Z1331 u10 10),Z5184,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u119 Z2019 119),Z6346,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7398,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z3885,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨Z1485,Z5384,Z1485,Z1485⟩,⟨Z2201,Z6576,Z2201,Z2201⟩,⟨Z3046,(R (R Z7496 u54 54) u118 118),Z3046,Z3046⟩⟩,⟨⟨(R Z905 u50 50),Z4509,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1645 96),Z5720,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2342,Z6948,Z2342,Z2342⟩,⟨(R u119 Z3252 119),Z7602,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3542,Z7780,(R u4 Z153 4)⟩,⟨(R u85 Z1185 85),Z5053,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1874,Z6096,Z1874,Z1874⟩,⟨(R u113 Z2556 113),Z7099,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z349 u69 69),Z3765,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u74 Z1353 74),Z5253,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2061 112),Z6380,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2930 113),(R (R Z7418 u54 54) u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z648,Z4011,Z648,Z648⟩,⟨(R u32 Z1520 32),Z5453,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2232,Z6617,Z2232,Z2232⟩,⟨Z3087,(R (R Z7526 u54 54) u118 118),Z3087,Z3087⟩⟩,⟨⟨Z936,Z4693,Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5760,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2375 112),Z6970,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3319,(R (R Z7625 u54 54) u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3614,Z7802,(R u1 Z205 1)⟩,⟨(R u32 Z1221 32),Z5078,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6142,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2646,Z7129,Z2646,Z2646⟩⟩,⟨⟨(R u74 Z497 74),Z3830,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u75 Z1398 75),Z5280,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2110,Z6422,Z2110,Z2110⟩,⟨Z2979,Z7450,Z2979,Z2979⟩⟩,⟨⟨(R u74 Z714 74),Z4147,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1558 96),Z5583,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2275 112),Z6672,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3121,Z7545,Z3121,Z3121⟩⟩,⟨⟨Z989,Z4757,Z989,Z989⟩,⟨(R Z1737 u50 50),Z5801,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u48 Z2407 48),Z7001,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3352,Z7705,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z272,Z3647,(R (R Z7825 u54 54) u118 118),Z272⟩,⟨(R (R Z1280 u9 9) u57 57),Z5141,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R Z1974 u118 118),Z6300,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2676,(R (R Z7147 u54 54) u118 118),Z2676,Z2676⟩⟩,⟨⟨(R u75 Z545 75),Z3863,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1431 32),Z5354,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2166 74),(R (R Z6514 u54 54) u118 118),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2998,(R (R Z7474 u54 54) u118 118),Z2998,Z2998⟩⟩,⟨⟨Z774,Z4236,Z774,Z774⟩,⟨(R u96 Z1601 96),Z5684,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2314,Z6894,Z2314,Z2314⟩,⟨Z3158,Z7579,Z3158,Z3158⟩⟩,⟨⟨(R Z1036 u68 68),Z4848,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z1787 u3 3),Z5864,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2458 48),Z7024,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3433,(R (R Z7736 u54 54) u118 118),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3446,(R (R Z7743 u54 54) u118 118),(R u1 Z13 1)⟩,⟨(R Z1041 u68 68),Z4861,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1798,Z5870,Z1798,Z1798⟩,⟨(R u112 Z2473 112),(R (R Z7030 u54 54) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z289,Z3665,(R (R Z7834 u54 54) u118 118),Z289⟩,⟨(R (R Z1301 u73 73) u81 81),Z5146,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R Z2002 u55 55),Z6318,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u49 Z2698 49),(R (R Z7153 u54 54) u118 118),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R u75 Z556 75),Z3870,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1446 96),Z5368,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2172 74),Z6536,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3018,(R (R Z7481 u54 54) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4303,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1606 96),Z5699,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2329,Z6900,Z2329,Z2329⟩,⟨(R Z3184 u54 54),Z7588,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3503,Z7767,(R u65 Z68 65)⟩,⟨Z1138,Z4932,Z1138,Z1138⟩,⟨Z1852,Z6071,Z1852,Z1852⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z7085,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z320,Z3715,Z320,Z320⟩,⟨Z1338,Z5197,Z1338,Z1338⟩,⟨Z2025,Z6352,Z2025,Z2025⟩,⟨(R (R Z2864 u54 54) u55 55),Z7404,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z622,Z3954,Z622,Z622⟩,⟨(R u85 Z1500 85),Z5404,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2218,Z6592,Z2218,Z2218⟩,⟨Z3051,Z7513,Z3051,Z3051⟩⟩,⟨⟨Z921,Z4536,Z921,Z921⟩,⟨(R u96 Z1650 96),Z5742,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2347,Z6953,Z2347,Z2347⟩,⟨Z3264,Z7609,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3560,Z7786,(R u4 Z158 4)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5062,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z1885,Z6114,Z1885,Z1885⟩,⟨(R u113 Z2603 113),Z7105,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u4 Z359 4),Z3774,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨Z1373,Z5261,Z1373,Z1373⟩,⟨(R u112 Z2071 112),Z6398,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2939 113),Z7435,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z668 u69 69),Z4031,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1531 32),Z5508,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2243 48),Z6630,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3103,Z7532,Z3103,Z3103⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4720,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5775,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2386 112),Z6986,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3324,Z7691,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z251,Z3619,(R (R Z7809 u54 54) u118 118),Z251⟩,⟨(R u96 Z1238 96),Z5103,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z1948 u54 54),(R (R Z6150 u54 54) u118 118),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2660,Z7135,Z2660,Z2660⟩⟩,⟨⟨(R u74 Z502 74),Z3849,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u75 Z1406 75),Z5303,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2131 u73 73),Z6438,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2987,Z7455,Z2987,Z2987⟩⟩,⟨⟨Z740,Z4172,Z740,Z740⟩,⟨(R u32 Z1574 32),Z5641,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2286 112),(R (R Z6688 u54 54) u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3132,Z7551,Z3132,Z3132⟩⟩,⟨⟨(R u4 Z999 4),Z4774,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1755,Z5834,Z1755,Z1755⟩,⟨(R u112 Z2428 112),Z7008,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3375,Z7712,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,Z7748,(R u65 Z23 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4891,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1814,Z5951,Z1814,Z1814⟩,⟨(R u112 Z2477 112),Z7069,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3672,Z7841,(R Z294 u69 69)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5152,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u119 Z2009 119),Z6326,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2822 119),(R (R Z7158 u54 54) u118 118),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3877,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1456 96),Z5374,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2179,(R (R Z6550 u54 54) u118 118),Z2179,Z2179⟩,⟨(R (R Z3025 u51 51) u57 57),Z7488,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4357,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1627 32),Z5705,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2334,Z6936,Z2334,Z2334⟩,⟨(R Z3208 u118 118),(R (R Z7592 u54 54) u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3528,(R (R Z7771 u54 54) u118 118),(R u75 (R u65 Z125 65) 75)⟩,⟨(R (R Z1170 u21 21) u55 55),Z5001,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R Z1866 u68 68),Z6080,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2512 113),Z7089,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z332,Z3758,Z332,Z332⟩,⟨Z1342,Z5224,Z1342,Z1342⟩,⟨(R u48 Z2039 48),Z6364,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2873 119),Z7410,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z633,Z3987,Z633,Z633⟩,⟨(R u85 Z1506 85),Z5410,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u75 Z2225 75),Z6603,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3075,(R (R Z7517 u54 54) u118 118),Z3075,Z3075⟩⟩,⟨⟨Z925,Z4601,Z925,Z925⟩,⟨(R u96 Z1654 96),Z5746,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2352 48),Z6958,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7613 u54 54) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3569,Z7794,(R u4 (R Z162 u3 3) 4)⟩,⟨(R u32 Z1206 32),Z5067,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1894,Z6126,Z1894,Z1894⟩,⟨(R u119 (R u113 Z2613 113) 119),Z7120,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z382,Z3800,Z382,Z382⟩,⟨(R Z1383 u11 11),Z5265,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2083,Z6410,Z2083,Z2083⟩,⟨Z2959,Z7441,Z2959,Z2959⟩⟩,⟨⟨(R Z692 u10 10),Z4041,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1535 32),Z5543,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2255 48),Z6644,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3108,Z7537,Z3108,Z3108⟩⟩,⟨⟨Z969,Z4735,Z969,Z969⟩,⟨Z1725,Z5779,Z1725,Z1725⟩,⟨(R u112 Z2390 112),Z6993,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3328,Z7697,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z262,Z3635,Z7816,Z262⟩,⟨(R u96 Z1245 96),Z5122,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1955,Z6162,Z1955,Z1955⟩,⟨Z2669,Z7139,Z2669,Z2669⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3856,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1418 32),Z5309,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2136,Z6446,Z2136,Z2136⟩,⟨Z2991,Z7460,Z2991,Z2991⟩⟩,⟨⟨(R u75 Z761 75),Z4211,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1578 32),Z5660,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2301,Z6886,Z2301,Z2301⟩,⟨Z3147,Z7556,Z3147,Z3147⟩⟩,⟨⟨Z1011,Z4789,Z1011,Z1011⟩,⟨Z1760,Z5854,Z1760,Z1760⟩,⟨(R u112 Z2432 112),Z7013,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3385,Z7722,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3465,Z7753,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1116 u21 21),Z4904,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1821,Z6046,Z1821,Z1821⟩,⟨(R u112 Z2481 112),Z7075,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z299,Z3686,(R (R Z7848 u54 54) u118 118),Z299⟩,⟨Z1314,Z5167,Z1314,Z1314⟩,⟨Z2016,Z6340,Z2016,Z2016⟩,⟨(R u119 Z2832 119),(R (R Z7165 u54 54) u118 118),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z565,Z3881,Z565,Z565⟩,⟨Z1476,Z5380,Z1476,Z1476⟩,⟨Z2189,Z6566,Z2189,Z2189⟩,⟨Z3035,Z7493,Z3035,Z3035⟩⟩,⟨⟨Z883,Z4445,Z883,Z883⟩,⟨(R u32 Z1642 32),Z5712,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2339,(R (R Z6941 u54 54) u118 118),Z2339,Z2339⟩,⟨(R Z3235 u55 55),Z7598,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3538,Z7776,(R u75 (R u65 Z129 65) 75)⟩,⟨(R u85 Z1175 85),Z5020,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z1870 u68 68),(R (R Z6084 u54 54) u118 118),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2550 113),Z7096,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z346,Z3762,Z346,Z346⟩,⟨(R u74 Z1349 74),Z5242,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2048 48),Z6374,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2924 113),Z7415,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z643 u9 9),Z4005,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1511,Z5415,Z1511,Z1511⟩,⟨Z2229,Z6608,Z2229,Z2229⟩,⟨Z3081,Z7523,Z3081,Z3081⟩⟩,⟨⟨(R Z932 u81 81),Z4629,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1658 96),Z5752,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2362 48),Z6965,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7621,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3591,(R (R Z7798 u54 54) u118 118),(R u1 Z195 1)⟩,⟨(R u32 Z1216 32),Z5071,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z1919 u69 69),Z6134,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2617 113),Z7125,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z404 u68 68),Z3827,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u75 Z1394 75),Z5271,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6417,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7445,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4124,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1549 96),Z5574,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2269 112),Z6662,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3115,(R (R Z7541 u54 54) u118 118),Z3115,Z3115⟩⟩,⟨⟨(R Z985 u81 81),Z4746,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1734,Z5786,Z1734,Z1734⟩,⟨(R u48 Z2404 48),Z6998,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3337,Z7702,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z269,Z3642,Z7821,Z269⟩,⟨(R Z1275 u9 9),Z5137,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R Z1971 u118 118),Z6168,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2673,Z7144,Z2673,Z2673⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3860,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1425 32),Z5337,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2159 u10 10),Z6504,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2995,Z7471,Z2995,Z2995⟩⟩,⟨⟨Z766,Z4229,Z766,Z766⟩,⟨(R u32 Z1582 32),Z5669,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2311,Z6891,Z2311,Z2311⟩,⟨(R Z3155 u117 117),Z7564,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z1024,Z4816,Z1024,Z1024⟩,⟨Z1765,Z5859,Z1765,Z1765⟩,⟨(R u112 Z2436 112),Z7020,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3395,Z7731,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3495,(R (R Z7760 u54 54) u118 118),(R u1 Z42 1)⟩,⟨(R u85 Z1124 85),Z4916,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u4 Z1834 4),Z6058,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u112 Z2485 112),Z7080,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z304,Z3703,Z304,Z304⟩,⟨(R Z1333 u10 10),Z5185,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u119 Z2020 119),Z6348,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7400,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R u74 Z607 74),Z3886,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R Z1487 u21 21),Z5389,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2203,Z6578,Z2203,Z2203⟩,⟨Z3047,Z7498,Z3047,Z3047⟩⟩,⟨⟨(R Z906 u50 50),Z4511,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u96 Z1646 96),Z5727,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2343,Z6949,Z2343,Z2343⟩,⟨Z3253,Z7603,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3553,Z7781,(R u4 Z154 4)⟩,⟨(R u85 Z1186 85),Z5055,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1875,Z6098,Z1875,Z1875⟩,⟨(R u113 Z2557 113),Z7100,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z350 u69 69),Z3767,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1355,Z5255,Z1355,Z1355⟩,⟨(R u112 Z2064 112),(R (R Z6382 u54 54) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2933 113),Z7420,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z654,Z4013,Z654,Z654⟩,⟨(R u32 Z1521 32),Z5459,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u75 Z2233 75),Z6622,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3092,Z7528,Z3092,Z3092⟩⟩,⟨⟨Z941,Z4697,Z941,Z941⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5762,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2376 112),Z6982,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3320,(R (R Z7626 u54 54) u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3615,(R (R Z7803 u54 54) u118 118),(R u1 Z207 1)⟩,⟨(R u96 Z1229 96),Z5083,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1924,Z6143,Z1924,Z1924⟩,⟨Z2647,Z7130,Z2647,Z2647⟩⟩,⟨⟨(R u74 Z498 74),Z3831,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u75 Z1400 75),Z5284,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2112,Z6424,Z2112,Z2112⟩,⟨Z2983,Z7451,Z2983,Z2983⟩⟩,⟨⟨(R u74 Z715 74),Z4148,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1559 96),Z5585,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2279 112),(R (R Z6678 u54 54) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3125,Z7546,Z3125,Z3125⟩⟩,⟨⟨Z990,Z4758,Z990,Z990⟩,⟨Z1749,Z5813,Z1749,Z1749⟩,⟨(R u48 Z2408 48),Z7003,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3357,Z7706,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z285,Z3649,(R (R Z7826 u54 54) u118 118),Z285⟩,⟨Z1281,Z5142,Z1281,Z1281⟩,⟨(R Z1975 u118 118),Z6308,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2677,Z7149,Z2677,Z2677⟩⟩,⟨⟨(R u75 Z546 75),Z3864,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u32 Z1432 32),Z5359,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2167,(R (R Z6516 u54 54) u118 118),Z2167,Z2167⟩,⟨Z2999,Z7476,Z2999,Z2999⟩⟩,⟨⟨Z777,Z4275,Z777,Z777⟩,⟨(R u96 Z1602 96),Z5686,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2315,Z6895,Z2315,Z2315⟩,⟨Z3164,Z7580,Z3164,Z3164⟩⟩,⟨⟨Z1037,Z4849,Z1037,Z1037⟩,⟨(R (R Z1788 u3 3) u51 51),Z5865,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2461 48),Z7025,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3434,Z7739,Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40091 ok40091)
