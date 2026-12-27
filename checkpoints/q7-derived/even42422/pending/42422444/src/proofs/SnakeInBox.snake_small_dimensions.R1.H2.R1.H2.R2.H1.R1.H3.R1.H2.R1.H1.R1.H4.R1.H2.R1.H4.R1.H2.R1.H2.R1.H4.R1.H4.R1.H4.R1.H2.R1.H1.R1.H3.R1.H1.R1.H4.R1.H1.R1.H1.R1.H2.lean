import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s30167 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3359031) (lf 127553416003606) (lf 1204357)) (node (lf 128105521160359) (lf 8855148809891132719132) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906121) (lf 7822338317239982850094) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911047) (lf 882794047717539862) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301739535) (lf 3506545) (lf 1125991174495961126) (lf 5301739535)) (node (lf 11879702701) (lf 9298122869240100470812) (lf 11879702701) (lf 11879702701)) (node (lf 113813078204559) (lf 8855355989767643299894) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735759) (lf 13288128545) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1253401) (lf 9371765723749927010320) (lf 1253401) (lf 1253401)) (node (lf 16845873339) (lf 8043744273325080887326) (lf 16845873339) (lf 16845873339)) (node (lf 14967038151) (lf 9298239990318203011150) (lf 14967038151) (lf 14967038151)) (node (lf 1153058410315186360) (lf 129753177555052) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 52228882882575) (lf 7379472332187444281368) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548473) (lf 8855419032465845207080) (lf 1548473) (lf 1548473)) (node (lf 14832738461) (lf 1157552656979132428) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 9076491715581447454732) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188989886728962057) (lf 3227973) (lf 129752707727386) (lf 1188989886728962057)) (node (lf 1523884) (lf 9297933718055750565916) (lf 1523884) (lf 1523884)) (node (lf 14631403723) (lf 7822239241346715402292) (lf 14631403723) (lf 14631403723)) (node (lf 128108608430249) (lf 10805788698) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9346855575561) (lf 3473789) (lf 127556905664586) (lf 9346855575561)) (node (lf 11363464596172608667668) (lf 6862972508620426952734) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 5436448841) (lf 9150666024534118629430) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279995991998988336) (lf 16778535034) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1269787) (lf 9150548910053085855760) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 7600842277067709333544) (lf 12685107381) (lf 12685107381)) (node (lf 5973286937) (lf 9372081028500401651824) (lf 5973286937) (lf 5973286937)) (node (lf 139654890217658) (lf 6124949611188743929864) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 270365) (lf 7379508360984463310872) (lf 270365) (lf 270365)) (node (lf 117111747322053) (lf 7379508371979579588652) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070879) (lf 738668406630522894) (lf 14967070879) (lf 14967070879)) (node (lf 3326229) (lf 9396191244) (lf 3326229) (lf 3326229)))) (node (node (node (lf 221197) (lf 3457357) (lf 8560036937906308562980) (lf 221197)) (node (lf 15906349229) (lf 6863008536317934354460) (lf 15906349229) (lf 15906349229)) (node (lf 130306960629963) (lf 8043681235024925491252) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930605) (lf 747687708901818404) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7674638256168252833928) (lf 7379382255796850196496) (lf 16509747316) (lf 7674638256168252833928)) (node (lf 135802505322663) (lf 9371756724247253647390) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698602709) (lf 9298140900131284402234) (lf 14698602709) (lf 14698602709)) (node (lf 68727597867093) (lf 1157536168196784198) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 102815008776339) (lf 9150287705672744402968) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228243487) (lf 8855256902879259574312) (lf 4228243487) (lf 4228243487)) (node (lf 12765696389844770185242) (lf 738665108095639560) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 139105067180253) (lf 7305649318299359805448) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 125906229502117) (lf 8043618169236979400728) (lf 125906229502117) (lf 125906229502117)) (node (lf 179225630408775) (lf 7600977387255553949740) (lf 179225630408775) (lf 179225630408775)) (node (lf 729121) (lf 141296774578190) (lf 729121) (lf 729121)) (node (lf 3408159) (lf 130851414065166) (lf 3408159) (lf 3408159)))) (node (node (node (lf 95118293082253) (lf 3490145) (lf 909817292467552292) (lf 95118293082253)) (node (lf 16040452239) (lf 9371783744745506291740) (lf 16040452239) (lf 16040452239)) (node (lf 52232104534031) (lf 9150539922645040398388) (lf 52232104534031) (lf 52232104534031)) (node (lf 1135039063399366860) (lf 1107975679092113444) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 47832447049751) (lf 7379409277394614468624) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639513) (lf 9297996769550045495326) (lf 8120639513) (lf 8120639513)) (node (lf 12544308438262711230484) (lf 9298239987019668127816) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 140204310323415) (lf 111058459639841) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 85837127537679366701088780) (lf 9297870665461944008728) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516129) (lf 7822338313941447966760) (lf 516129) (lf 516129)) (node (lf 8389369947) (lf 141296371925000) (lf 8389369947) (lf 8389369947)) (node (lf 140204578889919) (lf 8560172030501967134728) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1035927981531660455) (lf 8043744270026546003992) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57729259970569) (lf 7822230230848925761582) (lf 57729259970569) (lf 57729259970569)) (node (lf 1712289) (lf 141300532297748) (lf 1712289) (lf 1712289)) (node (lf 3424553) (lf 13556596756) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 13221568645) (lf 3473723) (lf 135249997512726) (lf 13221568645)) (node (lf 128104447385737) (lf 6641584557038233780252) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262138234951729288) (lf 9150512897748741242926) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 1062938032812687382) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154370575) (lf 3408249) (lf 129755526299716) (lf 3154370575)) (node (lf 11879686313) (lf 9371927859933582409756) (lf 11879686313) (lf 11879686313)) (node (lf 131406606491847) (lf 8855364996966898057270) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203773452463) (lf 17248632906) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84628054144109948558278664) (lf 7527172381168909221904) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1126004373065261210) (lf 8855419026968287068190) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14430036119) (lf 9298122900026426048596) (lf 14430036119) (lf 14430036119)) (node (lf 2056315) (lf 1126029660020228204) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614550765582) (lf 9371720692151699734552) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515697) (lf 9372026945722454507560) (lf 1515697) (lf 1515697)) (node (lf 6376087631) (lf 1071945231396356108) (lf 6376087631) (lf 6376087631)) (node (lf 3178761) (lf 91268860657676) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92919001325701) (lf 3211591) (lf 137449289236506) (lf 92919001325701)) (node (lf 59927477723173) (lf 7379481341585722294300) (lf 59927477723173) (lf 59927477723173)) (node (lf 42336231399437) (lf 9371765743541136310324) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803273) (lf 909815645750247450) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 82209907429036952849072136) (lf 3383707) (lf 135253487173706) (lf 82209907429036952849072136)) (node (lf 12617973941) (lf 8043564129339985739806) (lf 12617973941) (lf 12617973941)) (node (lf 5436416017) (lf 9372080996614564446262) (lf 5436416017) (lf 5436416017)) (node (lf 132507192107217) (lf 1157533969039278148) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6107144219) (lf 6198808653873847435288) (lf 6107144219) (lf 6107144219)) (node (lf 12685058221) (lf 9150368779262130241576) (lf 12685058221) (lf 12685058221)) (node (lf 16711885015) (lf 88520753422358) (lf 16711885015) (lf 16711885015)) (node (lf 139654822838458) (lf 9126969352) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 1319069) (lf 7896017195049270280216) (lf 1319069) (lf 1319069)) (node (lf 125907571875973) (lf 7896017206044386557996) (lf 125907571875973) (lf 125907571875973)) (node (lf 17114587343) (lf 10805690382) (lf 17114587343) (lf 17114587343)) (node (lf 3375385) (lf 82472901722126) (lf 3375385) (lf 3375385)))) (node (node (node (lf 614427) (lf 3539279) (lf 111061680865316) (lf 614427)) (node (lf 1433647) (lf 8043600157037493141532) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 7822338320538517733428) (lf 121509793800333) (lf 121509793800333)) (node (lf 1639378441600868396) (lf 882795697723179044) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 29139004497941) (lf 7895891089861657165840) (lf 9076689904751377694788) (lf 29139004497941)) (node (lf 1107989974287310998) (lf 8043600158137004769310) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14631485652) (lf 9372080998813587701818) (lf 14631485652) (lf 14631485652)) (node (lf 2023543) (lf 1157554859894734918) (lf 2023543) (lf 2023543))) (node (node (lf 981871590655615122) (lf 6346391613663047041048) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325103) (lf 8043618178033072422952) (lf 12819325103) (lf 12819325103)) (node (lf 14967070923) (lf 10805641224) (lf 14967070923) (lf 14967070923)) (node (lf 9445872513899808129212) (lf 7231871349203642138632) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1026919682362613892) (lf 7896107267041817853976) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 127007486189767) (lf 7822347323339725979692) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827033) (lf 88520752545812) (lf 1827033) (lf 1827033)) (node (lf 3195173) (lf 909805197839646734) (lf 3195173) (lf 3195173)))) (node (node (node (lf 112710479093893) (lf 3309929) (lf 111061815083046) (lf 112710479093893)) (node (lf 8781505959783715618958) (lf 9371846795140289593372) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61029271330831) (lf 9298122882434240004148) (lf 61029271330831) (lf 61029271330831)) (node (lf 1135037413527748780) (lf 882796797234806822) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 100615582834835) (lf 6715371526736136437776) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622839) (lf 8043681222930297585694) (lf 16711622839) (lf 16711622839)) (node (lf 120960776315076) (lf 7896161338824648720460) (lf 120960776315076) (lf 120960776315076)) (node (lf 1144050661371723990) (lf 1126010968322555978) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 846764701413228684) (lf 6641584554839210524696) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 499745) (lf 9371864816135868874792) (lf 499745) (lf 499745)) (node (lf 6241820701) (lf 1157503178955145228) (lf 6241820701) (lf 6241820701)) (node (lf 9445881518900173848766) (lf 78074720927756) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1384489) (lf 6198817663272125448220) (lf 1384489) (lf 1384489)) (node (lf 114912455614661) (lf 7600878309163263246382) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906709733) (lf 141302814277652) (lf 15906709733) (lf 15906709733)) (node (lf 3375405) (lf 950292) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 882795696314450053) (lf 3408193) (lf 90170288537626) (lf 882795696314450053)) (node (lf 8560081976655523119240) (lf 7527028272577902870556) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 50033081294923) (lf 9371900848231422787630) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642281) (lf 88520753315862) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113811198713999) (lf 3506553) (lf 137452107808836) (lf 113811198713999)) (node (lf 16174686377) (lf 7379454321087469649950) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125297862) (lf 7896161326730020814902) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144046262788341934) (lf 15839010924) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 101715094462601) (lf 8043681215233716191248) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094124061) (lf 9372080983420424912926) (lf 4094124061) (lf 4094124061)) (node (lf 9076798002144061472918) (lf 9298140915524447191126) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615675) (lf 1126030756914511905) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606218043535) (lf 7379481339386699038744) (lf 122606218043535) (lf 122606218043535)) (node (lf 2105521) (lf 6641611587432091074604) (lf 2105521) (lf 2105521)) (node (lf 8523604055) (lf 141296640360460) (lf 8523604055) (lf 8523604055)) (node (lf 3375377) (lf 747674511742386188) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110512261177481) (lf 3342663) (lf 8707908122574102265882) (lf 110512261177481)) (node (lf 90673421238059478307602444) (lf 7379508363183486566428) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 7896044232040197341236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579048063176) (lf 1071945232335880218) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 114908697059469) (lf 3506559) (lf 135255500439656) (lf 114908697059469)) (node (lf 1499191) (lf 6862999530218191224862) (lf 1499191) (lf 1499191)) (node (lf 16174948559) (lf 8043699252721969889338) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464106941382832) (lf 1157552660737228868) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 50031738740763) (lf 6715317487938654404632) (lf 50031738740763) (lf 50031738740763)) (node (lf 9298010295745849426076) (lf 7600869298665473605672) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564368537) (lf 725156514947497992) (lf 14564368537) (lf 14564368537)) (node (lf 68727732084797) (lf 84671522357256) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 29140078370853) (lf 7527091320773662916632) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276964864197) (lf 7527109346167288709164) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 778329) (lf 909815644944941070) (lf 778329) (lf 778329)) (node (lf 3490073) (lf 90169483231246) (lf 3490073) (lf 3490073)))) (node (node (node (lf 5167751181) (lf 3424599) (lf 11006804004) (lf 5167751181)) (node (lf 11879702695) (lf 7527109337371195686940) (lf 11879702695) (lf 11879702695)) (node (lf 8707800064226900869260) (lf 9371864822732938641460) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823949) (lf 1044925280483049505) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1243022086335823893) (lf 9297843639466133225488) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 3825655861) (lf 7379535385880762466334) (lf 3825655861) (lf 3825655861)) (node (lf 14631485586) (lf 9150512912042392404040) (lf 14631485586) (lf 14631485586)) (node (lf 69827109511223) (lf 1157560357452955718) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1286173) (lf 7379409281792660979736) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 7600959370658021179432) (lf 12819292319) (lf 12819292319)) (node (lf 16846119115) (lf 1044909887320236040) (lf 16846119115) (lf 16846119115)) (node (lf 69827243663423) (lf 108860778528776) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 161631296618535) (lf 9298077831044803428376) (lf 161631296618535) (lf 161631296618535)) (node (lf 117661570236615) (lf 9371900847131911159852) (lf 117661570236615) (lf 117661570236615)) (node (lf 1810649) (lf 141298250317844) (lf 1810649) (lf 1810649)) (node (lf 3326245) (lf 11006148628) (lf 3326245) (lf 3326245)))) (node (node (node (lf 918820095555379332) (lf 3211631) (lf 11141021734) (lf 918820095555379332)) (node (lf 3288719377) (lf 9298077833243826683932) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300615) (lf 9372080995515052818484) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856700463) (lf 1044926383820439590) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 100615985488019) (lf 6715398548333900709904) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416524441) (lf 8043708244528061857822) (lf 12416524441) (lf 12416524441)) (node (lf 65426780905495) (lf 9372081008709192351820) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050110474928310) (lf 127554154299496) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 990895282853224588) (lf 7600815246673852039192) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 401441) (lf 9150512894450206359592) (lf 401441) (lf 401441)) (node (lf 14832853205) (lf 725164211797442572) (lf 14832853205) (lf 14832853205)) (node (lf 1056889) (lf 9395404812) (lf 1056889) (lf 1056889))) (node (node (lf 26940786647049) (lf 6715326497336932417564) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035271) (lf 8043618181331607306286) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 17247928340) (lf 15906676901) (lf 15906676901)) (node (lf 3506477) (lf 6125012669280108625942) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 40134926016521) (lf 3522881) (lf 107762474844186) (lf 40134926016521)) (node (lf 12550791341) (lf 6862963500321660567580) (lf 12550791341) (lf 12550791341)) (node (lf 120410416455883) (lf 9150666020136072118318) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361844068098088) (lf 1125988427595989014) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 113261375783055) (lf 3375485) (lf 130855172161606) (lf 113261375783055)) (node (lf 64325255864357) (lf 6862963501421172195358) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465229) (lf 9150548930943806783542) (lf 5436465229) (lf 5436465229)) (node (lf 1974385) (lf 1319028) (lf 1974385) (lf 1974385))) (node (node (lf 972865490711134344) (lf 8855364976076177129488) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8389107765) (lf 7822194198753371848744) (lf 8389107765) (lf 8389107765)) (node (lf 5973385289) (lf 9298239996915272777818) (lf 5973385289) (lf 5973385289)) (node (lf 140204713140411) (lf 137449758998644) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 8191210140627843104910) (lf 7895990173451506008088) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 46734412161093) (lf 7822203208151649861676) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 88520215658510) (lf 8523603999) (lf 8523603999)) (node (lf 3490065) (lf 111060070252556) (lf 3490065) (lf 3490065)))) (node (node (node (lf 900812294115631236) (lf 3539273) (lf 9224480007033692536858) (lf 900812294115631236)) (node (lf 12684992677) (lf 7896017197248293535772) (lf 12684992677) (lf 12684992677)) (node (lf 114912724082829) (lf 7527172400960118521908) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579047833768) (lf 1157560354500165658) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 114908697043081) (lf 6198790635077291409424) (lf 137454792163436) (lf 114908697043081)) (node (lf 11437512784544570728470) (lf 7896017198347805163550) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14027432081) (lf 9371900854828492554298) (lf 14027432081) (lf 14027432081)) (node (lf 1007735) (lf 141300398456900) (lf 1007735) (lf 1007735))) (node (node (lf 120407194837147) (lf 7600761203478323494936) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341791) (lf 7379517376979811090472) (lf 4228341791) (lf 4228341791)) (node (lf 1794139) (lf 88519813005320) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 9076491713382424199176) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 99517413531813) (lf 9150404799263056248856) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276964839556) (lf 7527172396562072010796) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 761937) (lf 1062938032275816462) (lf 761937) (lf 761937)) (node (lf 3440925) (lf 108861181181966) (lf 3440925) (lf 3440925)))) (node (node (node (lf 42334217805837) (lf 3375457) (lf 8560172045895129923620) (lf 42334217805837)) (node (lf 11745419407) (lf 8043618171436002656284) (lf 11745419407) (lf 11745419407)) (node (lf 1695823) (lf 9371873829932193398836) (lf 1695823) (lf 1695823)) (node (lf 132507057627309) (lf 1071946878649925665) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1237015) (lf 8043483056850111528976) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 7896044219945569435678) (lf 3825639449) (lf 3825639449)) (node (lf 64327672045589) (lf 9371900862525073948744) (lf 64327672045589) (lf 64327672045589)) (node (lf 140204444672183) (lf 1157552661139882058) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 33537051025421) (lf 7895918115857467949080) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325151) (lf 8855337967672552390696) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029609626) (lf 1157554855733985288) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138711704186097745982) (lf 130851011411976) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 127005338443943) (lf 7896161310237346398232) (lf 127005338443943) (lf 127005338443943)) (node (lf 1646665) (lf 6862999539014284247086) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 2105364) (lf 1777873) (lf 1777873)) (node (lf 3260711) (lf 882796790993436692) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7527046286980976582788) (lf 3408241) (lf 8560172046994641551398) (lf 7527046286980976582788)) (node (lf 7583703085) (lf 8043735265026314502172) (lf 7583703085) (lf 7583703085)) (node (lf 114912858267791) (lf 8855337975369133785142) (lf 114912858267791) (lf 114912858267791)) (node (lf 1648379043718479918) (lf 91270270582822) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 963857191877664914) (lf 9371756716550672252944) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 67624059232283) (lf 7896161313535881281566) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384967) (lf 9150548944137946316878) (lf 14564384967) (lf 14564384967)) (node (lf 113643749955258445950812216) (lf 1157562558757945448) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 34636696870927) (lf 9371702677753190219800) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564857) (lf 9371900844932887904296) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 10805673996) (lf 14832804045) (lf 14832804045)) (node (lf 2105593) (lf 84671790792716) (lf 2105593) (lf 2105593))) (node (node (lf 89464347826477860678565896) (lf 7600770212876601507868) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107132035269) (lf 7822320302841473335342) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 1157515274254319638) (lf 16577798375) (lf 16577798375)) (node (lf 3506479) (lf 8560036930209727168534) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 1196164) (lf 3424567) (lf 129752439291926) (lf 1196164)) (node (lf 128104447402121) (lf 9150296715071022415900) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769540) (lf 9298077843139431333934) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 909815645481811990) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603766799) (lf 3539313) (lf 108864805060676) (lf 25840603766799)) (node (lf 11879702697) (lf 8855419025868775440412) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491851) (lf 9150503894947532996662) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203907735727) (lf 13288874054) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 13745439023113) (lf 8043618164838932889616) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325083) (lf 9150548917749667250206) (lf 12819325083) (lf 12819325083)) (node (lf 16577716439) (lf 9372062995410194464846) (lf 16577716439) (lf 16577716439)) (node (lf 1153058410315055288) (lf 141303082811500) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 52231030431767) (lf 7527046284777389129752) (lf 52231030431767) (lf 52231030431767)) (node (lf 1548465) (lf 9150566937645734903848) (lf 1548465) (lf 1548465)) (node (lf 16980353181) (lf 1062938032141598732) (lf 16980353181) (lf 16980353181)) (node (lf 3482023) (lf 6125057699778824273932) (lf 3482023) (lf 3482023)))) (node (node (node (lf 84122371432581) (lf 3293509) (lf 130852219371546) (lf 84122371432581)) (node (lf 1523886) (lf 6641611578635998052380) (lf 1523886) (lf 1523886)) (node (lf 14631420107) (lf 7896026217641687826484) (lf 14631420107) (lf 14631420107)) (node (lf 136905372803301) (lf 17248239642) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 44533509398537) (lf 3506557) (lf 129755928952906) (lf 44533509398537)) (node (lf 93091568025198314593222676) (lf 7379481342685233922078) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7583965261) (lf 9372026953419035902006) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279995991730552880) (lf 17249026170) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 2080612379) (lf 9298122862643030704144) (lf 2080612379) (lf 2080612379)) (node (lf 12685107373) (lf 7822203205952626606120) (lf 12685107373) (lf 12685107373)) (node (lf 8120901657) (lf 9372081032898448162936) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663316666) (lf 76974940848136) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 270361) (lf 7527082313574408159256) (lf 270361) (lf 270361)) (node (lf 125907840344261) (lf 7527082324569524437036) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967038159) (lf 738678859104550926) (lf 14967038159) (lf 14967038159)) (node (lf 3277079) (lf 135249326424076) (lf 3277079) (lf 3277079)))) (node (node (node (lf 614413) (lf 3490125) (lf 8707610890496253411364) (lf 614413)) (node (lf 15906218125) (lf 7379517370382741323804) (lf 15906218125) (lf 15906218125)) (node (lf 121509793849485) (lf 9298059832039456702516) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129722466349) (lf 11007172644) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10403111059) (lf 7526956208386795044880) (lf 16778215540) (lf 10403111059)) (node (lf 135801968320663) (lf 6863008537417445982238) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430150803) (lf 9371927876426256826426) (lf 14430150803) (lf 14430150803)) (node (lf 68727597867061) (lf 1044943972181000225) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120407194820755) (lf 9297861658262689251352) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341871) (lf 9150404808059149271080) (lf 8523341871) (lf 8523341871)) (node (lf 14832853195) (lf 738678858701897736) (lf 14832853195) (lf 14832853195)) (node (lf 1153060609606910172) (lf 8560027915313891016712) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 810742502202318980) (lf 7527172385566955733016) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 179226167279687) (lf 7822338316140471222316) (lf 179226167279687) (lf 179226167279687)) (node (lf 663585) (lf 1157560353694859278) (lf 663585) (lf 663585)) (node (lf 3440927) (lf 9530408974) (lf 3440927) (lf 3440927)))) (node (node (node (lf 112710479126669) (lf 3514795) (lf 9076707901557701165092) (lf 112710479126669)) (node (lf 105015105872015) (lf 7822320292945868685340) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197556239) (lf 9298113875234985246772) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135039063399366828) (lf 11141390374) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1252047979033067543) (lf 7822131135164449013776) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416639157) (lf 9371783745845017919518) (lf 12416639157) (lf 12416639157)) (node (lf 102762974726248130400518164) (lf 9372026963314640552008) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204310323383) (lf 111061479882826) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 85837127663781805736280076) (lf 9371657641756916432920) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1056831) (lf 7896125290236420390952) (lf 1056831) (lf 1056831)) (node (lf 6241869853) (lf 1107974028146950152) (lf 6241869853) (lf 6241869853)) (node (lf 9445881521099734106302) (lf 8560181037701221892104) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 126455515512999) (lf 9298122867041077215256) (lf 126455515512999) (lf 126455515512999)) (node (lf 99135164195684672269221896) (lf 7896017207143898185774) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9445732885817342951584) (lf 111061479538708) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3457321) (lf 15570108436) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 11074117765) (lf 3506491) (lf 137449020801046) (lf 11074117765)) (node (lf 128105521160329) (lf 6715371533333206204444) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769480) (lf 9371873826633658515502) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9076870068535266164902) (lf 1157554856673509398) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43433863667727) (lf 3424633) (lf 130855037943876) (lf 43433863667727)) (node (lf 11879686289) (lf 9372080982320913285148) (lf 11879686289) (lf 11879686289)) (node (lf 122609439662223) (lf 9150512902146787754038) (lf 122609439662223) (lf 122609439662223)) (node (lf 131407143362735) (lf 15570108449) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 84628054252200188107210772) (lf 7600959357463881646096) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548349) (lf 9150566932148176764958) (lf 1548349) (lf 1548349)) (node (lf 16577650839) (lf 9371909876321398472788) (lf 16577650839) (lf 16577650839)) (node (lf 8523849851) (lf 130852689182830) (lf 8523849851) (lf 8523849851))) (node (node (lf 87421577519247) (lf 6641611576436974796824) (lf 87421577519247) (lf 87421577519247)) (node (lf 1515681) (lf 9298275998224501112872) (lf 1515681) (lf 1515681)) (node (lf 8523604059) (lf 1157555955514064908) (lf 8523604059) (lf 8523604059)) (node (lf 3211529) (lf 7231871351402665394188) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110512261111941) (lf 3227975) (lf 8560181047596826542106) (lf 110512261111941)) (node (lf 59926403915789) (lf 8043564128240474112028) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710733) (lf 7379535397975390371892) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803241) (lf 1044923634571608090) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 82209907429036952849055752) (lf 3408255) (lf 137452510462026) (lf 82209907429036952849055752)) (node (lf 12349513892) (lf 8855220868584682405918) (lf 12349513892) (lf 12349513892)) (node (lf 7583965201) (lf 8043681238323460374586) (lf 7583965201) (lf 7583965201)) (node (lf 9445818464107210014928) (lf 909834887673495620) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 50031738724379) (lf 6346382606463792283672) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 9371729708147047514152) (lf 12684992669) (lf 12684992669)) (node (lf 14564384921) (lf 141302814277665) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 1044909887320129544) (lf 2072701) (lf 2072701))) (node (node (lf 1319065) (lf 9297969744653746339864) (lf 1319065) (lf 1319065)) (node (lf 125908377247941) (lf 9297969755648862617644) (lf 125908377247941) (lf 125908377247941)) (node (lf 14966972575) (lf 17248141326) (lf 14966972575) (lf 14966972575)) (node (lf 3408153) (lf 6125012664882062114830) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1155085) (lf 3391829) (lf 127554355527716) (lf 1155085)) (node (lf 61026049777679) (lf 8855256896282189807644) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 7896125296833490157620) (lf 130305886822541) (lf 130305886822541)) (node (lf 1639371844329504812) (lf 882795695575695396) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 46731190542357) (lf 8043465042451602014224) (lf 1107996566927343690) (lf 46731190542357)) (node (lf 1107986675685179542) (lf 9150404802561591132190) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 119861130461330) (lf 7822338331533634011208) (lf 119861130461330) (lf 119861130461330)) (node (lf 8523817079) (lf 1071965573770756166) (lf 8523817079) (lf 8523817079))) (node (node (lf 981886983952629915) (lf 6420178589958019465240) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325087) (lf 8855274917277769089064) (lf 12819325087) (lf 12819325087)) (node (lf 16846151899) (lf 882794046778015752) (lf 16846151899) (lf 16846151899)) (node (lf 1153060608667254972) (lf 8560036922513145774088) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1026919682631049348) (lf 9298059816646293913624) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 127008023060679) (lf 7896161321232462676012) (lf 127008023060679) (lf 127008023060679)) (node (lf 1827025) (lf 141297310679060) (lf 1827025) (lf 1827025)) (node (lf 3227941) (lf 9076707889463073259534) (lf 3227941) (lf 3227941)))) (node (node (node (lf 112711552835717) (lf 3342697) (lf 127554489745446) (lf 112711552835717)) (node (lf 1450033) (lf 7822338307344378200092) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465414) (lf 9371909858729212428340) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 891803996489564198) (lf 1957999) (lf 1957999))) (node (node (lf 118207768879251) (lf 7379454313390888255504) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622761) (lf 9150485867354883948574) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 9298113888429124780108) (lf 1761367) (lf 1761367)) (node (lf 1144050661371723958) (lf 1157554862176436328) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 990879889489084556) (lf 6715371531134182948888) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 466993) (lf 7822347321140702724136) (lf 466993) (lf 466993)) (node (lf 8389369933) (lf 88520081440780) (lf 8389369933) (lf 8389369933)) (node (lf 2105473) (lf 7453124193896525578252) (lf 2105473) (lf 2105473))) (node (node (lf 22542605918217) (lf 6346391615862070296604) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125765) (lf 7896026214343152943150) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241477) (lf 129753177489428) (lf 15638241477) (lf 15638241477)) (node (lf 3391789) (lf 16509747220) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1122313) (lf 3440961) (lf 7231862351899992031258) (lf 1122313)) (node (lf 8560118005452542083208) (lf 8043537106642709839900) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5302231115) (lf 9150548926545760272430) (lf 5302231115) (lf 5302231115)) (node (lf 62129453998121) (lf 141297311449110) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113811198828687) (lf 3539321) (lf 111063962566726) (lf 113811198828687)) (node (lf 16174686353) (lf 7527028273677414498334) (lf 16174686353) (lf 16174686353)) (node (lf 8191291231262545068174) (lf 9298113876334496874550) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080995317645164718) (lf 17248911468) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 119307280507017) (lf 9150485859658302554128) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107771) (lf 7379472340983537303592) (lf 8389107771) (lf 8389107771)) (node (lf 1777753) (lf 9150666042126304673878) (lf 1777753) (lf 1777753)) (node (lf 68727731871803) (lf 1126030759531855982) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7010483411371519295630) (lf 7527055291976643887128) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2105505) (lf 7379481350381815316524) (lf 2105505) (lf 2105505)) (node (lf 6376054815) (lf 1107974028415385612) (lf 6376054815) (lf 6376054815)) (node (lf 3408145) (lf 9076545758776975998988) (lf 3408145) (lf 3408145)))) (node (node (node (lf 110512261243017) (lf 3424585) (lf 8781695098869074690074) (lf 110512261243017)) (node (lf 11879686309) (lf 7527082315773431414812) (lf 11879686309) (lf 11879686309)) (node (lf 100344827939109294114897932) (lf 8043618184630142189620) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579048063144) (lf 88521021751322) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 97316511015049) (lf 3539327) (lf 137454523727976) (lf 97316511015049)) (node (lf 65424767508519) (lf 7379508364282998194206) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027448465) (lf 8043708259921224646714) (lf 14027448465) (lf 14027448465)) (node (lf 9445818463007429755056) (lf 1157554859760517188) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 6107389979) (lf 6862891440528599253016) (lf 6107389979) (lf 6107389979)) (node (lf 1564735) (lf 7822230227550390878248) (lf 1564735) (lf 1564735)) (node (lf 16711885001) (lf 1157502079175065608) (lf 16711885001) (lf 16711885001)) (node (lf 68727732019293) (lf 7305604282303086018568) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 160531650773029) (lf 7600878297068635340824) (lf 160531650773029) (lf 160531650773029)) (node (lf 954875284611965060) (lf 7822257251347178405932) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 778321) (lf 1157536164438687758) (lf 778321) (lf 778321)) (node (lf 3522841) (lf 91268994875406) (lf 3522841) (lf 3522841)))) (node (node (node (lf 24740957921293) (lf 3539287) (lf 135250937036836) (lf 24740957921293)) (node (lf 11879702671) (lf 7600896313666168111132) (lf 11879702671) (lf 11879702671)) (node (lf 8707854109071898132620) (lf 7822347327737772490804) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823917) (lf 1044925284308811812) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1243039678521868309) (lf 5829873768000938803216) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 3825655833) (lf 7527109338470707314718) (lf 3825655833) (lf 3825655833)) (node (lf 1744981) (lf 9371873840927309676616) (lf 1744981) (lf 1744981)) (node (lf 66528440148023) (lf 1126008766681628705) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15944730714125) (lf 7526983234382605828120) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325175) (lf 7822320299542938452008) (lf 17114325175) (lf 17114325175)) (node (lf 14698504347) (lf 1044923633363648520) (lf 14698504347) (lf 14698504347)) (node (lf 115457138711704186634747998) (lf 111059801817096) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 161631833489447) (lf 9371864807339775852568) (lf 161631833489447) (lf 161631833489447)) (node (lf 126457663258823) (lf 9298122878036193493036) (lf 126457663258823) (lf 126457663258823)) (node (lf 1810641) (lf 91270269943828) (lf 1810641) (lf 1810641)) (node (lf 3162407) (lf 882795691481792532) (lf 3162407) (lf 3162407)))) (node (node (node (lf 918828891648401540) (lf 3244399) (lf 135251071254566) (lf 918828891648401540)) (node (lf 7583703087) (lf 9371864809538799108124) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967755) (lf 8043618185729653817398) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826438094895) (lf 1157552658723962918) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118208171532435) (lf 7379481334988652527632) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711622825) (lf 8855364983772758523934) (lf 16711622825) (lf 16711622825)) (node (lf 12618104422856315822150) (lf 7896161339924160348238) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 2039929) (lf 141302814376040) (lf 2039929) (lf 2039929))) (node (node (lf 17044242358287) (lf 7822176175558769311768) (lf 17044242358287) (lf 17044242358287)) (node (lf 1056817) (lf 9371873823335123632168) (lf 1056817) (lf 1056817)) (node (lf 14832853197) (lf 738678858970333196) (lf 14832853197) (lf 14832853197)) (node (lf 1056881) (lf 6124994649384040972300) (lf 1056881) (lf 1056881))) (node (node (lf 57727112224777) (lf 6862900449926877265948) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906183) (lf 9297996778346138517550) (lf 128107668906183) (lf 128107668906183)) (node (lf 15369543845) (lf 141303753916436) (lf 15369543845) (lf 15369543845)) (node (lf 3522861) (lf 84672461881366) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 40134926082057) (lf 3547567) (lf 108861986488346) (lf 40134926082057)) (node (lf 12483674284) (lf 7527046286976412385308) (lf 12483674284) (lf 12483674284)) (node (lf 119860593524939) (lf 9372062977818008420398) (lf 119860593524939) (lf 119860593524939)) (node (lf 1621357445551554600) (lf 738678859909857306) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 927837191354318991) (lf 3391869) (lf 13288505414) (lf 927837191354318991)) (node (lf 33538661720085) (lf 7822194193255813709854) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436465225) (lf 9298122883533751631926) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946281) (lf 2105460) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 972878685320454294) (lf 9150512881256066826256) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094009373) (lf 7895981175048344272936) (lf 4094009373) (lf 4094009373)) (node (lf 8120901717) (lf 9372081016405773746266) (lf 8120901717) (lf 8120901717)) (node (lf 139105067032763) (lf 141304022384756) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 8191210140627843072142) (lf 9297942723055982067736) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 178125984563269) (lf 9297942734051098345516) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967070935) (lf 141296773791758) (lf 14967070935) (lf 14967070935)) (node (lf 3522833) (lf 127552744914956) (lf 3522833) (lf 3522833)))) (node (node (node (lf 900812294652502148) (lf 3162443) (lf 91270471270436) (lf 900812294652502148)) (node (lf 11611185293) (lf 8043591149838238384156) (lf 11611185293) (lf 11611185293)) (node (lf 121509793849541) (lf 7600959377255090946100) (lf 121509793849541) (lf 121509793849541)) (node (lf 9150666052578913616040) (lf 1125988427864424474) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 6493974569610265067656) (lf 6346364587667236257808) (lf 15972860014) (lf 6493974569610265067656)) (node (lf 93696104730989123407757334) (lf 8043591150937750011934) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16174948553) (lf 8043744288718243676218) (lf 16174948553) (lf 16174948553)) (node (lf 8389599349) (lf 1157560357318737988) (lf 8389599349) (lf 8389599349))) (node (node (lf 102814874558611) (lf 7895909108658213191704) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341883) (lf 7527091329569755938856) (lf 8523341883) (lf 8523341883)) (node (lf 67626206978075) (lf 141296371138568) (lf 67626206978075) (lf 67626206978075)) (node (lf 114852675792889672658288700) (lf 6125057697579801018376) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 95119098552453) (lf 9297978751853001097240) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 7600959372857044434988) (lf 1630279) (lf 1630279)) (node (lf 761889) (lf 1157554856136638478) (lf 761889) (lf 761889)) (node (lf 3473693) (lf 111060204470286) (lf 3473693) (lf 3473693)))) (node (node (node (lf 86321394720901) (lf 3408225) (lf 882795694703280164) (lf 86321394720901)) (node (lf 16040452263) (lf 8855274910680699322396) (lf 16040452263) (lf 16040452263)) (node (lf 61028197556295) (lf 7896161325630509187124) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127590605) (lf 90167738400801) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 30238650343447) (lf 6198817656675055681552) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639541) (lf 8043618172535514284062) (lf 8120639541) (lf 8120639541)) (node (lf 64327135043605) (lf 8855401035659521736776) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775440087) (lf 1157554860163170378) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 51129237069837) (lf 8043492068447412797464) (lf 51129237069837) (lf 51129237069837)) (node (lf 516157) (lf 9298059825442386935848) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 1071945231127920648) (lf 1810525) (lf 1810525)) (node (lf 115457138711701987074490430) (lf 9127755784) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 127005875314855) (lf 8043735262827291246616) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259987013) (lf 7379508373079091216430) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105561) (lf 107762944606228) (lf 2105561) (lf 2105561)) (node (lf 3309863) (lf 1044926379994693652) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1171471) (lf 3441009) (lf 882796794214907942) (lf 1171471)) (node (lf 3288670225) (lf 9298113862040845713436) (lf 3288670225) (lf 3288670225)) (node (lf 131405666967695) (lf 9150485880549023481910) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735783) (lf 1157560355305472038) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 963870386017198226) (lf 7379517363785671557136) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 67624193450011) (lf 8043735266125826129950) (lf 67624193450011) (lf 67624193450011)) (node (lf 16577667287) (lf 9298122896727891165262) (lf 16577667287) (lf 16577667287)) (node (lf 113643749955258445145505848) (lf 1071986461069115425) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 52228882915343) (lf 6420241640352802766872) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564849) (lf 8855401018067335692328) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 882794047046451212) (lf 16980353237) (lf 16980353237)) (node (lf 2105585) (lf 7231817308207136849932) (lf 2105585) (lf 2105585))) (node (node (lf 97318121824421) (lf 7822131141761518780444) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906181) (lf 8855337970971087274030) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 747686058896179222) (lf 15638257863) (lf 15638257863)) (node (lf 3522863) (lf 107762206408726) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 9463472261) (lf 3522871) (lf 130851950936086) (lf 9463472261)) (node (lf 97318121808009) (lf 9297870667660967264284) (lf 97318121808009) (lf 97318121808009)) (node (lf 7969930299079227113608) (lf 7896134300734210031662) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781959) (lf 1044923634303172630) (lf 16577781959) (lf 16577781959))) (node (node (lf 43432789811215) (lf 3252619) (lf 111063828348996) (lf 43432789811215)) (node (lf 11879702673) (lf 9150566931048665137180) (lf 11879702673) (lf 11879702673)) (node (lf 122609439694991) (lf 9371864823832450269238) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507191861423) (lf 17248600134) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 31337759301641) (lf 9297996761853464100880) (lf 31337759301641) (lf 31337759301641)) (node (lf 16845889723) (lf 9298122870339612098590) (lf 16845889723) (lf 16845889723)) (node (lf 14967038103) (lf 9372081009808703979598) (lf 14967038103) (lf 14967038103)) (node (lf 9445854497302006923448) (lf 1157560360003092588) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 86441664369572614550798358) (lf 7600833261072361553944) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548449) (lf 9150666016837537234984) (lf 1548449) (lf 1548449)) (node (lf 1826911) (lf 1157554856002420748) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 90169349013516) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92918464454789) (lf 3342661) (lf 10335715354) (lf 92918464454789)) (node (lf 1417261) (lf 6715398554930970476572) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 8043600170231632674868) (lf 1679437) (lf 1679437)) (node (lf 136904835899561) (lf 882794047985975322) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 82208726765350394861289480) (lf 3539325) (lf 130855440597066) (lf 82208726765350394861289480)) (node (lf 103366442524836) (lf 7600842271570151194654) (lf 103366442524836) (lf 103366442524836)) (node (lf 5436448785) (lf 9298276005921082507318) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279994892218925104) (lf 891820483057057825) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 32437673631771) (lf 9372080975723843518480) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107357) (lf 7895990182247599030312) (lf 12685107357) (lf 12685107357)) (node (lf 14564384981) (lf 88520082333708) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663316666) (lf 738665108095533064) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 270353) (lf 7600869289869380583448) (lf 270353) (lf 270353)) (node (lf 125908377215173) (lf 7600869300864496861228) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114587351) (lf 1157515273717448718) (lf 17114587351) (lf 17114587351)) (node (lf 3293463) (lf 137448349712396) (lf 3293463) (lf 3293463)))) (node (node (node (lf 221199) (lf 3359055) (lf 107763145932836) (lf 221199)) (node (lf 130303739076749) (lf 7527091322972686172188) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 9371846808334429126708) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 17248321572) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1237139) (lf 7600743184681767469072) (lf 137455463252086) (lf 1237139)) (node (lf 855785096552431766) (lf 7379517371482252951582) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14698586259) (lf 9150666026733141884986) (lf 14698586259) (lf 14698586259)) (node (lf 66528305913909) (lf 1157552660871446598) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120409073901723) (lf 9371648634557661675544) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341855) (lf 9371765736944066543656) (lf 8523341855) (lf 8523341855)) (node (lf 16846135515) (lf 747672307484598280) (lf 16846135515) (lf 16846135515)) (node (lf 1153060609606910140) (lf 9076536749378697986056) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1026919682631073957) (lf 7600959361861928157208) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 179226167328839) (lf 8043699245025388494892) (lf 179226167328839) (lf 179226167328839)) (node (lf 106390194915959185433296928) (lf 1125977980355747854) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490079) (lf 135249460641806) (lf 3490079) (lf 3490079)))) (node (node (node (lf 112711552868493) (lf 3539297) (lf 107763280150566) (lf 112711552868493)) (node (lf 131404458746023) (lf 7896107269240841109532) (lf 131404458746023) (lf 131404458746023)) (node (lf 52232104501263) (lf 9371900851529957670964) (lf 52232104501263) (lf 52232104501263)) (node (lf 1080994217999302828) (lf 17248337958) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1252047979033116695) (lf 8043492064049366286352) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639145) (lf 7600959365160463040542) (lf 12416639145) (lf 12416639145)) (node (lf 14564368581) (lf 9372062992111659581512) (lf 14564368581) (lf 14564368581)) (node (lf 140204310192311) (lf 1157560357721391178) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 85837127663781805736230924) (lf 6346436649659320827928) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499769) (lf 8043699242826365239336) (lf 499769) (lf 499769)) (node (lf 6241820749) (lf 1125988426656464904) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099733975230) (lf 5682236762817187397644) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 126456052383911) (lf 9371909843336049639448) (lf 126456052383911) (lf 126456052383911)) (node (lf 99135754527527676485877768) (lf 9297969756748374245422) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892581) (lf 127550328414228) (lf 1892581) (lf 1892581)) (node (lf 3506473) (lf 15838576660) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 13221601413) (lf 3350935) (lf 882787998121885718) (lf 13221601413)) (node (lf 6789194545579406164104) (lf 6862945485923151052828) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443753096) (lf 7896161322331974303790) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 1071945232067444758) (lf 1908841) (lf 1908841))) (node (node (lf 96217938927759) (lf 3449251) (lf 13154287684) (lf 96217938927759)) (node (lf 16174686381) (lf 6715371534432717832222) (lf 16174686381) (lf 16174686381)) (node (lf 131405532684431) (lf 9298086854736732602422) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773255855) (lf 15570575464) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 84628054252200188107210760) (lf 7822320286348798918672) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124085) (lf 9298140884738121613342) (lf 4094124085) (lf 4094124085)) (node (lf 135804653068487) (lf 9371927890719907987540) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827377979483) (lf 141303217029230) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 122606218076303) (lf 6715398552731947221016) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105529) (lf 9372062974519473537064) (lf 2105529) (lf 2105529)) (node (lf 6376087583) (lf 76973598842892) (lf 6376087583) (lf 6376087583)) (node (lf 3293449) (lf 8560036924712169029644) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92919001391241) (lf 3260743) (lf 8707755000186771390490) (lf 92919001391241)) (node (lf 11068532865974057410596) (lf 9297942725255005323292) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 59928551661581) (lf 7527109350565335220276) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789159081) (lf 1157552657918656538) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 79724190736521) (lf 3441023) (lf 129757942218856) (lf 79724190736521)) (node (lf 12617949348) (lf 9297942726354516951070) (lf 12617949348) (lf 12617949348)) (node (lf 14027448525) (lf 8855337977568157040698) (lf 14027448525) (lf 14027448525)) (node (lf 9445818464107210014896) (lf 1044942872669356065) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3959676955) (lf 6420169582758764707864) (lf 3959676955) (lf 3959676955)) (node (lf 16980091053) (lf 7379508369780556333096) (lf 16980091053) (lf 16980091053)) (node (lf 14564368585) (lf 141303082745889) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084845) (lf 6051207670890045292552) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319057) (lf 9371756720948718764056) (lf 1319057) (lf 1319057)) (node (lf 117111747289221) (lf 9371756731943835041836) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587295) (lf 882794047180668942) (lf 17114587295) (lf 17114587295)) (node (lf 3424537) (lf 84671925010446) (lf 3424537) (lf 3424537)))) (node (node (node (lf 3020136461) (lf 3424597) (lf 129753378816036) (lf 3020136461)) (node (lf 11142328850567662002190) (lf 9371765730346996776988) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 8707854109071898132676) (lf 8043699249423435006004) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639378441399271468) (lf 891802890870751265) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 46732801155093) (lf 8855121781696298680336) (lf 9224480033421971603530) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 9297978755151535980574) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14363033746) (lf 9371864833728054919240) (lf 14363033746) (lf 14363033746)) (node (lf 8121147447) (lf 1157555959406379078) (lf 8121147447) (lf 8121147447))) (node (node (lf 981886983818403986) (lf 6641539518842936737816) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325179) (lf 9150422822457658785832) (lf 17114325179) (lf 17114325179)) (node (lf 14967070875) (lf 1157533965012746248) (lf 14967070875) (lf 14967070875)) (node (lf 2089087) (lf 8707610875103090622472) (lf 2089087) (lf 2089087))) (node (node (lf 1368103) (lf 9371846792941266337816) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 8043735273822407524396) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105567) (lf 88521021014036) (lf 2105567) (lf 2105567)) (node (lf 3260709) (lf 10334978068) (lf 3260709) (lf 3260709)))) (node (node (node (lf 112711552966797) (lf 3244397) (lf 129753513033766) (lf 112711552966797)) (node (lf 3288719405) (lf 7896125283639350624284) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929465358) (lf 9298239976024551850036) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574799) (lf 909818394999078950) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 100615985504407) (lf 7527028265980833103888) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416622745) (lf 8043699237328807100446) (lf 12416622745) (lf 12416622745)) (node (lf 65427317907527) (lf 9371900864724097204300) (lf 65427317907527) (lf 65427317907527)) (node (lf 1144050661371592886) (lf 1157555961688080488) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 990895282853224602) (lf 7379454317788934766616) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 466977) (lf 7896134297435675148328) (lf 466977) (lf 466977)) (node (lf 6241755165) (lf 141296639574028) (lf 6241755165) (lf 6241755165)) (node (lf 1056895) (lf 8559928838321111941132) (lf 1056895) (lf 1056895))) (node (node (lf 57727112241189) (lf 6420178592157042720796) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 9150404811357684154414) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 141303082745876) (lf 15638241445) (lf 15638241445)) (node (lf 3440941) (lf 16778215444) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 22541666230281) (lf 3473729) (lf 7305649328194964455450) (lf 22541666230281)) (node (lf 8560118009301034123400) (lf 8855193845887406506012) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6107553867) (lf 9298122879135705120814) (lf 6107553867) (lf 6107553867)) (node (lf 66527500509225) (lf 1107974029086474262) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 95668115996815) (lf 3187075) (lf 127556637229126) (lf 95668115996815)) (node (lf 8855234388183685070992) (lf 7895963155152276619294) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8781650092566125297806) (lf 9371900852629469298742) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144046262788145326) (lf 15973228654) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 119309428007049) (lf 9298059812248247402512) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094074925) (lf 7527046293573482151976) (lf 4094074925) (lf 4094074925)) (node (lf 8120901719) (lf 9372062999808240975958) (lf 8120901719) (lf 8120901719)) (node (lf 8523833403) (lf 1157562559160598638) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191075032088930599054) (lf 7600842268271616311320) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9445588753034933305504) (lf 7527055302971760164908) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604047) (lf 1125988426924900364) (lf 8523604047) (lf 8523604047)) (node (lf 3440913) (lf 107761535320076) (lf 3440913) (lf 3440913)))) (node (node (node (lf 756688309946753156) (lf 3457353) (lf 8781713113267584204826) (lf 756688309946753156)) (node (lf 11879686285) (lf 7600869292068403839004) (lf 11879686285) (lf 11879686285)) (node (lf 114912724082885) (lf 9297996781644673400884) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855486620552901755048) (lf 141297579884570) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114908697059465) (lf 5756068777307456864272) (lf 15838642284) (lf 114908697059465)) (node (lf 65425170161703) (lf 7527082316872943042590) (lf 65425170161703) (lf 65425170161703)) (node (lf 14027432137) (lf 7896161328929044070458) (lf 14027432137) (lf 14027432137)) (node (lf 974965) (lf 1157555959272161348) (lf 974965) (lf 974965))) (node (node (lf 87421711769747) (lf 7379400274593406222360) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341815) (lf 7896017203845363302440) (lf 4228341815) (lf 4228341815)) (node (lf 14564270233) (lf 725157614459142152) (lf 14564270233) (lf 14564270233)) (node (lf 68727732019261) (lf 8559982879317617229832) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 160532187643941) (lf 7822239225953552613400) (lf 160532187643941) (lf 160532187643941)) (node (lf 1026932878649892996) (lf 8043618180232095678508) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 778273) (lf 1044923633766301710) (lf 778273) (lf 778273)) (node (lf 3375389) (lf 7453232281387094294542) (lf 3375389) (lf 3375389)))) (node (node (node (lf 42333143965709) (lf 3490139) (lf 137449960325156) (lf 42333143965709)) (node (lf 16040468655) (lf 7822257242551085383708) (lf 16040468655) (lf 16040468655)) (node (lf 8707854107422429315212) (lf 7896134304032744914996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091597) (lf 1157552658589745188) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1243039680132481045) (lf 6862891436130552741904) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8120639543) (lf 7600896314765679738910) (lf 8120639543) (lf 8120639543)) (node (lf 64327672045637) (lf 7896161336625625464904) (lf 64327672045637) (lf 64327672045637)) (node (lf 69826975031351) (lf 1157562556476244038) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 33537051025429) (lf 7600770210677578252312) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819226783) (lf 7896107275837910876200) (lf 12819226783) (lf 12819226783)) (node (lf 16846119067) (lf 1157552656710696968) (lf 16846119067) (lf 16846119067)) (node (lf 115457138711704186634747966) (lf 127552476479496) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 161631833538599) (lf 7896134288639582126104) (lf 161631833538599) (lf 161631833538599)) (node (lf 126458200129735) (lf 9372026947921477763116) (lf 126458200129735) (lf 126458200129735)) (node (lf 2105565) (lf 141298384551956) (lf 2105565) (lf 2105565)) (node (lf 3211559) (lf 1044925280483049492) (lf 3211559) (lf 3211559)))) (node (node (node (lf 918828892453732493) (lf 3285391) (lf 137450094542886) (lf 918828892453732493)) (node (lf 3288703017) (lf 8043708243428550230044) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300559) (lf 9297996782744185028662) (lf 114912858300559) (lf 114912858300559)) (node (lf 1648386740367253582) (lf 1157555957258895398) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 118209782210711) (lf 8855220860888101011472) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622809) (lf 9150512888952648220702) (lf 16711622809) (lf 16711622809)) (node (lf 12618104422856315822102) (lf 9371900865823608832078) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 66528440393833) (lf 1157560359734657128) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 34636696870935) (lf 7895963151853741735960) (lf 34636696870935) (lf 34636696870935)) (node (lf 96718788214909369626001440) (lf 7896161319033439420456) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 1157515273583230988) (lf 16980353243) (lf 16980353243)) (node (lf 2105599) (lf 82472767504396) (lf 2105599) (lf 2105599))) (node (node (lf 89462576903014139050622984) (lf 7379409283991684235292) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 119310502125705) (lf 7527172397661583638574) (lf 119310502125705) (lf 119310502125705)) (node (lf 1062977070777794724) (lf 725164212468531222) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3359023) (lf 90170020102166) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1188989885655154697) (lf 3178821) (lf 111061009776666) (lf 1188989885655154697)) (node (lf 12483674284) (lf 7822194192156302082076) (lf 12483674284) (lf 12483674284)) (node (lf 119860593524939) (lf 9372080992216517935150) (lf 119860593524939) (lf 119860593524939)) (node (lf 1621361843598065704) (lf 747686059164614682) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 113261375897743) (lf 3416479) (lf 135253218738246) (lf 113261375897743)) (node (lf 64325524299813) (lf 8043555122140730982430) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965263) (lf 9371909859828724056118) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991999184976) (lf 16510099574) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 7969822190145161576584) (lf 9371873810140984098832) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107757) (lf 7379481348182792060968) (lf 8389107757) (lf 8389107757)) (node (lf 5973385241) (lf 9298276037806919712880) (lf 5973385241) (lf 5973385241)) (node (lf 140204578660539) (lf 1157562559697469558) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1318945) (lf 9371729699350954491928) (lf 1318945) (lf 1318945)) (node (lf 178126521434181) (lf 9371729710346070769708) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070927) (lf 725162012908371982) (lf 14967070927) (lf 14967070927)) (node (lf 3277077) (lf 129751768203276) (lf 3277077) (lf 3277077)))) (node (node (node (lf 900812294652559497) (lf 3195211) (lf 7231871364596804927524) (lf 900812294652559497)) (node (lf 15906218149) (lf 9297969746852769595420) (lf 15906218149) (lf 15906218149)) (node (lf 130305886871749) (lf 7822320306140008218676) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 1157562553523453978) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252850316) (lf 6641512492847125954576) (lf 135255903092846) (lf 7674638256168252850316)) (node (lf 101717107859607) (lf 8855247890182446678046) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027399313) (lf 8855419042361449857082) (lf 14027399313) (lf 14027399313)) (node (lf 8389566549) (lf 909835981346619425) (lf 8389566549) (lf 8389566549))) (node (node (lf 120407060603027) (lf 8043483061248158040088) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228309023) (lf 7822239234749645635624) (lf 4228309023) (lf 4228309023)) (node (lf 52232909840411) (lf 725162012505718792) (lf 52232909840411) (lf 52232909840411)) (node (lf 114852675792889672121417788) (lf 90169080578056) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 125905692598437) (lf 9371765728147973521432) (lf 125905692598437) (lf 125905692598437)) (node (lf 47834058006599) (lf 7822320301741961707564) (lf 47834058006599) (lf 47834058006599)) (node (lf 729169) (lf 1157555955648282638) (lf 729169) (lf 729169)) (node (lf 3490077) (lf 127552879132686) (lf 3490077) (lf 3490077)))) (node (node (node (lf 95117487743109) (lf 3440993) (lf 9076680879959936892964) (lf 95117487743109)) (node (lf 12819226767) (lf 9150422815860589019164) (lf 12819226767) (lf 12819226767)) (node (lf 43435743043599) (lf 8043735278220454035508) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127590573) (lf 90170758955044) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47830836387863) (lf 6715326490739862650896) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825541145) (lf 8855274911780210950174) (lf 3825541145) (lf 3825541145)) (node (lf 12544308438262711230532) (lf 9150548940839411433544) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136905775440055) (lf 1071967772794011722) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 51131384569877) (lf 8855148807692109463576) (lf 51131384569877) (lf 51131384569877)) (node (lf 516153) (lf 9371846801737359360040) (lf 516153) (lf 516153)) (node (lf 6241869909) (lf 1157555955245629448) (lf 6241869909) (lf 6241869909)) (node (lf 140204578889967) (lf 135249057988616) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 127005875364007) (lf 9298113859841822457880) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 7527082325669036064814) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777825) (lf 108856349040660) (lf 1777825) (lf 1777825)) (node (lf 3326247) (lf 13153894420) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2080514063) (lf 3457393) (lf 9076680881059448520742) (lf 2080514063)) (node (lf 7583703081) (lf 9371900838335818137628) (lf 7583703081) (lf 7583703081)) (node (lf 122609439695047) (lf 9298059833138968330294) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507192058063) (lf 1157562554328760358) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 963870386419859607) (lf 7896026197850478526480) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11585104751533025091610) (lf 9298113863140357341214) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384919) (lf 9371909873022863589454) (lf 14564384919) (lf 14564384919)) (node (lf 113643749955257345633878072) (lf 1157555961956515948) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 52231030431771) (lf 6641602569237720039448) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564833) (lf 9150548923247225389096) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 891789696731193356) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 7305604284502109274124) (lf 3350935) (lf 3350935))) (node (node (lf 101716168335525) (lf 7895918118056491204636) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502109321) (lf 9150485876150976970798) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 1157516373765963798) (lf 15638257831) (lf 15638257831)) (node (lf 3391797) (lf 108861718052886) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 11074084997) (lf 3359035) (lf 10067279894) (lf 11074084997)) (node (lf 101716168319113) (lf 9371657643955939688476) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560226109437932765320) (lf 8855364992568851546158) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 1157552657650221078) (lf 16577781927) (lf 16577781927))) (node (node (lf 43433863553039) (lf 3375481) (lf 127556503011396) (lf 43433863553039)) (node (lf 16174686383) (lf 9298140883638609985564) (lf 16174686383) (lf 16174686383)) (node (lf 131405532717199) (lf 7896134305132256542774) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773452495) (lf 13557309514) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 48929945346057) (lf 9371783738148436525072) (lf 48929945346057) (lf 48929945346057)) (node (lf 16845856923) (lf 9371909846634584522782) (lf 16845856923) (lf 16845856923)) (node (lf 16577650887) (lf 8043744303011894837332) (lf 16577650887) (lf 16577650887)) (node (lf 1153058409375531192) (lf 1126029657402867745) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 86441664369572614550798350) (lf 7822194189957278826520) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105533) (lf 9298239969427482083368) (lf 2105533) (lf 2105533)) (node (lf 6376087639) (lf 1071933684510367756) (lf 6376087639) (lf 6376087639)) (node (lf 3547567) (lf 7305649320498383061004) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110510650499205) (lf 3162439) (lf 135250265948186) (lf 110510650499205)) (node (lf 26941055082509) (lf 6862972507520915324956) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551710789) (lf 9297978767246163886132) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108474212521) (lf 891801247240732698) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 82209907429036952849072140) (lf 3359103) (lf 13556940874) (lf 82209907429036952849072140)) (node (lf 103366442524836) (lf 7822203200455068467230) (lf 103366442524836) (lf 103366442524836)) (node (lf 7583965257) (lf 9372062982216054931510) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107241) (lf 891820487016497220) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 50029859676187) (lf 5829873772398985314328) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091067) (lf 8855220874082240544808) (lf 16980091067) (lf 16980091067)) (node (lf 14564384969) (lf 88520216551438) (lf 14564384969) (lf 14564384969)) (node (lf 138555311210682) (lf 747672307484491784) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1319071) (lf 7822230218754297856024) (lf 1319071) (lf 1319071)) (node (lf 117111478853765) (lf 7822230229749414133804) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967038111) (lf 747686058359308302) (lf 14967038111) (lf 14967038111)) (node (lf 3326231) (lf 9529622542) (lf 3326231) (lf 3326231)))) (node (node (node (lf 614415) (lf 3490127) (lf 108862657576996) (lf 614415)) (node (lf 8707709976289488437388) (lf 7896026204447548293148) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 7600977391653600460852) (lf 114912724033677) (lf 114912724033677)) (node (lf 1639378441600868428) (lf 882795691481792545) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 1269907) (lf 7822104113566684741648) (lf 8560181070686570725444) (lf 1269907)) (node (lf 1107989974287311014) (lf 7600878300367170224158) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14698602643) (lf 9298239979323086733370) (lf 14698602643) (lf 14698602643)) (node (lf 68727329169461) (lf 1062958370958917665) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 837756402579759250) (lf 6198817661073102192664) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325111) (lf 7379535391378320605224) (lf 12819325111) (lf 12819325111)) (node (lf 138003542139083) (lf 747686057956655112) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606779068) (lf 91268592222216) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1026915284316102788) (lf 7822320290746845429784) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 118211393167559) (lf 9371864818334892130348) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827037) (lf 1157562552718147598) (lf 1827037) (lf 1827037)) (node (lf 3178789) (lf 137448483930126) (lf 3178789) (lf 3178789)))) (node (node (node (lf 95118293049477) (lf 3178857) (lf 108862791794726) (lf 95118293049477)) (node (lf 131403384938639) (lf 8043681221830785957916) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197523471) (lf 8043744285419708792884) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135039063399170220) (lf 882796790993436705) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 87421443301523) (lf 8855148803294062952464) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639129) (lf 7896107270340352737310) (lf 12416639129) (lf 12416639129)) (node (lf 14832804037) (lf 9372081006510169096264) (lf 14832804037) (lf 14832804037)) (node (lf 135805189939383) (lf 1126010965704917025) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 121506572230797) (lf 6420223625954293252120) (lf 121506572230797) (lf 121506572230797)) (node (lf 499761) (lf 9298077839840896450600) (lf 499761) (lf 499761)) (node (lf 8389369941) (lf 725157614727577612) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099197104318) (lf 6051171644292049518604) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 126456052433063) (lf 9372080980121890029592) (lf 126456052433063) (lf 126456052433063)) (node (lf 99135754527527676485861384) (lf 9371756733043346669614) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1884388) (lf 127554154201108) (lf 1884388) (lf 1884388)) (node (lf 3522857) (lf 15972810772) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 13221798021) (lf 3375425) (lf 9076680872263355498518) (lf 13221798021)) (node (lf 8560118009301034123428) (lf 7379454319987958022172) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 9298113871936450363438) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 1157555956185153558) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113810124972175) (lf 3473785) (lf 135253084520516) (lf 113810124972175)) (node (lf 11879653521) (lf 6862945487022662680606) (lf 11879653521) (lf 11879653521)) (node (lf 131406606491791) (lf 9371873831031705026614) (lf 131406606491791) (lf 131406606491791)) (node (lf 1144046262788341966) (lf 17248878696) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 84628054252200188107194376) (lf 7896107262643771342864) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094124077) (lf 9371927861033094037534) (lf 4094124077) (lf 4094124077)) (node (lf 135804116066455) (lf 9372081013107238862932) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827377979451) (lf 1157560360137310318) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 105014031999119) (lf 6862972505321892069400) (lf 105014031999119) (lf 105014031999119)) (node (lf 1450145) (lf 9372080988917983051816) (lf 1450145) (lf 1450145)) (node (lf 6376054863) (lf 88520082227212) (lf 6376054863) (lf 6376054863)) (node (lf 3326217) (lf 8707610877302113878028) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110511187435657) (lf 3293511) (lf 8781541976481743814682) (lf 110511187435657)) (node (lf 11068532865974057410572) (lf 6862999529118679597084) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 100344827939109294114947140) (lf 7822257255745224917044) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835670185) (lf 1062938033081122842) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 97316511015053) (lf 3473791) (lf 15570206824) (lf 97316511015053)) (node (lf 103366442524836) (lf 6715425577628246376478) (lf 103366442524836) (lf 103366442524836)) (node (lf 14027448521) (lf 9150485882748046737466) (lf 14027448521) (lf 14027448521)) (node (lf 9445818464107209818288) (lf 1044942876494856260) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 6107160603) (lf 6641530511643681980440) (lf 6107160603) (lf 6107160603)) (node (lf 16980091037) (lf 7527082322370501181480) (lf 16980091037) (lf 16980091037)) (node (lf 16711885013) (lf 10805583988) (lf 16711885013) (lf 16711885013)) (node (lf 68727732084829) (lf 82472499068936) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1351717) (lf 7379517368183718068248) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 9371765739143089799212) (lf 125908377182341) (lf 125908377182341)) (node (lf 778333) (lf 891801246435426318) (lf 778333) (lf 778333)) (node (lf 3473689) (lf 8559982882616152113166) (lf 3473689) (lf 3473689)))) (node (node (node (lf 5167620109) (lf 3359063) (lf 130852890460196) (lf 5167620109)) (node (lf 91277957943850287122137102) (lf 7379535384781250838556) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8117504253868195217548) (lf 9298077846437966217268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091621) (lf 891802896977936420) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46732801187861) (lf 9150269686876188377104) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974220062870) (lf 9371765731446508404766) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14631469202) (lf 8855365006862502707272) (lf 14631469202) (lf 14631469202)) (node (lf 69827109511255) (lf 141300532674630) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 981886983952621714) (lf 6862900447727854010392) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819292335) (lf 7527172394363048755240) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356811) (lf 909815644542287880) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827243729007) (lf 107761266884616) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 30239724216359) (lf 7822338305145354944536) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575865450695) (lf 9298113870836938735660) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1826977) (lf 90170758299668) (lf 1826977) (lf 1826977)) (node (lf 3309861) (lf 747687700647411732) (lf 3309861) (lf 3309861)))) (node (node (node (lf 774704907479523460) (lf 3342701) (lf 130853024677926) (lf 774704907479523460)) (node (lf 3288719401) (lf 8043699236229295472668) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929432590) (lf 9372026952319524274228) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574767) (lf 1044926379994693665) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118209782161559) (lf 7379472327789397770256) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622837) (lf 7896134291938117009438) (lf 16711622837) (lf 16711622837)) (node (lf 65427317907479) (lf 9372062994310682837068) (lf 65427317907479) (lf 65427317907479)) (node (lf 1117028512710705334) (lf 127551134302241) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 8117414157133615939724) (lf 7527028270378879615000) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1056825) (lf 8855364989270316662824) (lf 1056825) (lf 1056825)) (node (lf 8389369885) (lf 725162012774154252) (lf 8389369885) (lf 8389369885)) (node (lf 1056893) (lf 747674506507747340) (lf 1056893) (lf 1056893))) (node (node (lf 57727112241161) (lf 6641539521041959993372) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 7822257252446690033710) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 141303216979988) (lf 15906676933) (lf 15906676933)) (node (lf 3457325) (lf 1044942872669356052) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 40133852274697) (lf 3506497) (lf 91269800181786) (lf 40133852274697)) (node (lf 8560118009301034107016) (lf 6641602571436743295004) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1486237360290627659) (lf 9371909855430677545006) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1621361844068098120) (lf 1157560354231730198) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 113260302041231) (lf 3219847) (lf 129755660517446) (lf 113260302041231)) (node (lf 31339638464533) (lf 8043537107742221467678) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125265038) (lf 8855401025763917086774) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144045712428351662) (lf 17248927854) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 828750302635278472) (lf 9371846788543219826704) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094074909) (lf 7600833269868454576168) (lf 4094074909) (lf 4094074909)) (node (lf 5973401625) (lf 9372081014206750490710) (lf 5973401625) (lf 5973401625)) (node (lf 69827243499579) (lf 137447141703713) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8191210140627843104918) (lf 7822203197156533583896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 7600842279266732589100) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 1157562552583929868) (lf 6375989279) (lf 6375989279)) (node (lf 3457297) (lf 108861046964236) (lf 3457297) (lf 3457297)))) (node (node (node (lf 900803498022609028) (lf 3490121) (lf 1107970178648277018) (lf 900803498022609028)) (node (lf 15906250925) (lf 7822230220953321111580) (lf 15906250925) (lf 15906250925)) (node (lf 130306155323595) (lf 9371783757939645825076) (lf 130306155323595) (lf 130306155323595)) (node (lf 9150634525732254580904) (lf 1107974029354909722) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 97316510998665) (lf 5829855753602429288464) (lf 135255768875116) (lf 97316510998665)) (node (lf 65424633159703) (lf 7822230222052832739358) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948557) (lf 8043735281518988918842) (lf 16174948557) (lf 16174948557)) (node (lf 1007733) (lf 107759924707361) (lf 1007733) (lf 1007733))) (node (node (lf 102815008792731) (lf 7526974227183351070744) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341807) (lf 8855247895680004816936) (lf 4228341807) (lf 4228341807)) (node (lf 16711884953) (lf 1157503178686709768) (lf 16711884953) (lf 16711884953)) (node (lf 68727329366109) (lf 693629117190586376) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 160532187676709) (lf 7896026202248525037592) (lf 160532187676709) (lf 160532187676709)) (node (lf 1026937276696404100) (lf 9297996777246626889772) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 761945) (lf 1157552657113350158) (lf 761945) (lf 761945)) (node (lf 3391773) (lf 107761669537806) (lf 3391773) (lf 3391773)))) (node (node (node (lf 42334217707533) (lf 3318163) (lf 7305793448880598712356) (lf 42334217707533)) (node (lf 12819226791) (lf 7896044218846057807900) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898083468) (lf 8855364995867386429492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091565) (lf 1062939679260966945) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1243039680132513813) (lf 7379400270195359711248) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 3825639465) (lf 7822257243650597011486) (lf 3825639465) (lf 3825639465)) (node (lf 51132995510293) (lf 9298113886230101524552) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204444672215) (lf 1044946175029739594) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 51129237069845) (lf 7822131139562495524888) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325167) (lf 8043681228427855724584) (lf 17114325167) (lf 17114325167)) (node (lf 138003407790235) (lf 1062938031873163272) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138711704186634616894) (lf 129751499767816) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 100617059377319) (lf 9371873814539030609944) (lf 100617059377319) (lf 100617059377319)) (node (lf 126458200178887) (lf 9372080991117006307372) (lf 126458200178887) (lf 126458200178887)) (node (lf 1810593) (lf 1318932) (lf 1810593) (lf 1810593)) (node (lf 3227943) (lf 11140382740) (lf 3227943) (lf 3227943)))) (node (node (node (lf 918828892453707908) (lf 3342703) (lf 7305793449980110340134) (lf 918828892453707908)) (node (lf 3288702993) (lf 7896161312436369653788) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967751) (lf 7896107283534492270646) (lf 131405666967751) (lf 131405666967751)) (node (lf 1648386740367253550) (lf 91267250044961) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 819742003801809042) (lf 9297969740255699828752) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 9150418326558640242840) (lf 9371873817837565493278) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 103367511432038939215052822) (lf 8855401038958056620110) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077753) (lf 1126027460996972648) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 52228882915351) (lf 8855193843688383250456) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564861) (lf 8043735271623384268840) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 747686058225090572) (lf 14832853149) (lf 14832853149)) (node (lf 2105597) (lf 8707538819708075819020) (lf 2105597) (lf 2105597))) (node (node (lf 89464347826477860678582280) (lf 7526983236581629083676) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595147913) (lf 7600959373956556062766) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 738678859641421846) (lf 16040927463) (lf 16040927463)) (node (lf 3457327) (lf 91269531746326) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1188989886728896521) (lf 3195205) (lf 127553684439066) (lf 1188989886728896521)) (node (lf 1425580) (lf 8043555121041219354652) (lf 1425580) (lf 1425580)) (node (lf 13826097355) (lf 7527091336166825705524) (lf 13826097355) (lf 13826097355)) (node (lf 132506789404841) (lf 1157516374034399258) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1187857) (lf 3441021) (lf 137452242026566) (lf 1187857)) (node (lf 64324987297813) (lf 6715398556030482104350) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465169) (lf 9298140897932261146678) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991999184944) (lf 17248993398) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 972878685320454280) (lf 7896161305839299887120) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107741) (lf 7527055300772736909352) (lf 8389107741) (lf 8389107741)) (node (lf 8120901705) (lf 9372063014101892137072) (lf 8120901705) (lf 8120901705)) (node (lf 139654890217690) (lf 5239505895649074839560) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 270367) (lf 6715425574329711493144) (lf 270367) (lf 270367)) (node (lf 178126521466949) (lf 6862999537914772619308) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587355) (lf 725164211931660302) (lf 17114587355) (lf 17114587355)) (node (lf 3293461) (lf 130851279847436) (lf 3293461) (lf 3293461)))) (node (node (node (lf 122893) (lf 3391821) (lf 7305658340891777351716) (lf 122893)) (node (lf 12684992653) (lf 9371756723147742019612) (lf 12684992653) (lf 12684992653)) (node (lf 112713566560397) (lf 7896107282434980642868) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 747687700647411745) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7674638256168252850312) (lf 6862873421732043227152) (lf 137454926381166) (lf 7674638256168252850312)) (node (lf 135802102669479) (lf 9297969747952281223198) (lf 135802102669479) (lf 135802102669479)) (node (lf 16174948497) (lf 9150566947541339553850) (lf 16174948497) (lf 16174948497)) (node (lf 8389566517) (lf 909835987185123398) (lf 8389566517) (lf 8389566517))) (node (node (lf 120409073885339) (lf 8855139800492854706200) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341879) (lf 7896026211044618059816) (lf 8523341879) (lf 8523341879)) (node (lf 67626341195803) (lf 725164211529007112) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792886373586534460) (lf 7231862342004387381256) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 125905424130181) (lf 7896044216647034552344) (lf 125905424130181) (lf 125905424130181)) (node (lf 1468220762757857351) (lf 9371846803936382615596) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1056857) (lf 88520216444942) (lf 1056857) (lf 1056857)) (node (lf 3359007) (lf 129751902421006) (lf 3359007) (lf 3359007)))) (node (node (node (lf 112709673787525) (lf 3473761) (lf 8560181053094384680996) (lf 112709673787525)) (node (lf 16040583343) (lf 9297996768450533867548) (lf 16040583343) (lf 16040583343)) (node (lf 61029271330891) (lf 8855392017465150701620) (lf 61029271330891) (lf 61029271330891)) (node (lf 139104127393965) (lf 141298250973220) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832447000599) (lf 6862900443329807499280) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639529) (lf 9150422816960100646942) (lf 8120639529) (lf 8120639529)) (node (lf 12544200349672429617172) (lf 9298122893429356281928) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 136905775308983) (lf 1157555959674814538) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 85835946946058649289785356) (lf 9150296712871999160344) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516145) (lf 7600977385056530694184) (lf 516145) (lf 516145)) (node (lf 6241869901) (lf 88519813791752) (lf 6241869901) (lf 6241869901)) (node (lf 140204578889951) (lf 137448081276936) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 100067236446375) (lf 9371900836136794882072) (lf 100067236446375) (lf 100067236446375)) (node (lf 57729259986953) (lf 7600869301964008489006) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105553) (lf 108862456250388) (lf 2105553) (lf 2105553)) (node (lf 3408169) (lf 13288128532) (lf 3408169) (lf 3408169)))) (node (node (node (lf 3154255887) (lf 3482023) (lf 8707908129171172032550) (lf 3154255887)) (node (lf 7583703057) (lf 8043744272225569259548) (lf 7583703057) (lf 7583703057)) (node (lf 131405532717255) (lf 9371846809433940754486) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192058031) (lf 13154656324) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 963870386419851410) (lf 9150404794865009737744) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685107355) (lf 9371900839435329765406) (lf 12685107355) (lf 12685107355)) (node (lf 135804250415303) (lf 9150666037728258162766) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315186392) (lf 129750157590561) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 34636696838159) (lf 6862963498122637312024) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105535) (lf 9371909852132142661672) (lf 2105535) (lf 2105535)) (node (lf 16980353229) (lf 1044923633632083980) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 8559982881516640485388) (lf 3416479) (lf 3416479))) (node (node (lf 92919941079177) (lf 8043492070646436053020) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 9371846805035894243374) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 10805755926) (lf 16577847527) (lf 16577847527)) (node (lf 3424565) (lf 111060741341206) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p30167 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x466452651bf8eea1dec6518779194e1a7c3088b450062240401989bd005647148e087d10bbe17548df8457074246a28dfc7750ef6328c2558779194e148c0d185d507260e1c02580ab0f261e543cb877f0f021e0c3db87ad102a217c086818322fe29320c1c0d90eee1dd4654876b0b9a0e4c1bf856f063e17140b18375030604840cb8ace8d3f470c34f91bf2355470e3ba8779194e176c1c9838d05c247148d9469f8eea1de46538c950eee32a43608d610eea1de46538c950a361ddc65486c10ed61bf444587810f2a1dec651869f0c7e32143208baf0fa2177c2ea91c12336115c1ff8ef2a337012c0328901034a466a34fc7d10eea1de4653877b19461ddc654876b1ab23bac1fb83ff23821a7c43d8781111647148e18c950d82146c37e51cb878647261ce91c7903a209a8e2c2df05c22d1401989bca3871f446ac8eeb07fe46aa34fc7d10eea1dec651876b0bbe17542e686a50d3e128c24e84ab0cd63214647890108ae02b424b51c184fa09fc5a28031120146fe3e887750ef6328c3bb8ca90742321431f8d5907fe3baa8d5c5db0baa13a28cdc4ab01551f463ba8779194e1ddc654838d070e46ac3e885f10bd2466c77951bd84fe12ac35251bb86321cfa8dcca4d00da05c28dbc31f0ade1bf439f91979112226e44e889a8fa31dec3bb86610cc646ac31e87750ef2329c6518ca90ed617541c983870fa22d1416f827d236e46e437e888911161dfc3c0889b10f61a942dc84ab0e7e240418f8065232d46e63bd87770cc21dd43bc8ca70bb6175428d851f192a456463f51b78eee1dd43bc8ca70d7632a28dad1b1120200548d9c11f137946c62ef83930722019406051afa222074a8d6c7cf1047215c41147d18eea1dec3bb8663071a46bc8d6477d8fa21df41cf51af8eea1de46538777233a32a28d6d143185146ae3ba8779194e1ddc654877b194618445a2838d235a198c8a191aaa35b1dd43bc8ca70eee32a41c683870be20a9c8d5d19d185146a63bb877519521de46538c950d823a6a8d3c7870f65469601580029be737cc37a8de8a3470e1c1c682a8a3430e341c382a6a33f323c2cb8acea33b1b0c74d519b8d860a9c61451998baa0e4c1c38170a32f05c45265195870e0dfc8798308a32717fc34751918c020f5a8c7c18b029146363e98789912a1e22885c0010baa0e4c1c3814900b605c277ec7770eea3b6e38f855521e51f763ee910b078536ee28483d6836f0a7c0db4d8b8ef61ddc3ba8dbb2316199c2f282430d1e362c0218ede9b771dec3ba8edb1dfa1a3c34a860104c23b2422e8dbaa3171dec3bb8660a3131dd42d485e2a30f18ac3834a21a30e0c4c1878a20a30f286418e8a5e8a2b1dc428a85870b8946161bf85cd0331196e32d85e6a2bf17148af84e2a30317148c08756a30717148919181a2a621628bfd17102d945263bc9148914f229c4548898827704ec001517d83520c941a38394a2d70d3c8b5517b83720a928b7c4af0b3a45dc8b785e3083214b41dc46b38ef612ec35951458c4245128bcc77b0d6545de2b88573077137466e88dcf072920464088374a2eb1a6c33c516f895e45bc2f151738a5614c42665155a2aa0dd28b8c0c7000545be1f58492a2db1e1c432516b83ae0b128b4c7811115459e4089165913a1faa8b1c20d042e17f40f3516183521604036816ea2bf216c8aec89d109521863c288610b89456e2e48492a2b30e84274484390c6210a8abc2d10daa0dd48919155901e454e45488a68ffb0a8c1ba87fd113a20428a8c5330e09453e2f583b6a29b18242f3514b860a088a8a4c62f0e0d35d64b086c312bd35ce1448329037235d46b98394a28f0d1c11151458c4e179a3ffc88d0ffd450e0dc913ca28317f42f3513f8bd2179a89ec329054d045e0d581168327069c0c9513b8742103289ccdd31baa0e5289bc1a70356251a89ac7270eee15fc3a551338c12079a830c6b520c144c630483d6a25f069c1a58192a25b18042f35121863e4482895c5ff0bcd44a62f985e68eb71db42c8875aa24f1d742ff86f0900f22a440351258eda16543ad51238eda1d6a890c76f0ade0dd40b28811223f22743db511d86ea21f443f8814a23708ec037484f9152213a422c8a910891f663ec87a390ea1e8a88cc5df0baa000c0049117800a115a88ac391070e003c00682469697177c1c9839100ca02f25a3c77b0ef22d345a3860f1695444e42b882ea223439c3e94d138ef61de4689477d8efa2092887c77d0fb944363ee83c522171df441851098ef61de4318863307b207a41e081d1105e215c3ed51078012000a882c77b0ef2184c30a8ca09a27184c30a8d12a1e71ddc3ba90f30e3d440e3be87d0a2031dec3bb90faa1ff003421f83b8a1fb1dec3bb90fc991319cc3378c88a1fb08f433150fb887a198287cc1cd21ea43c287bc00d000543d63bc8775071a0dfc37486eb0a160b12879c5511d12012471150f19d3e1ad474d50ef82a6035a876c0c5099943ae35a8dc0a1d30aa40e550e7912a1f1a872c6d51835438e3698d0290770e7c41d881d912a2072870c7790eea141c37450df815a026286ec6b5056e384a86cd0d91e19436e213839e9053225c41450d98d6a3c3a86bc50909a11f5644b87d4a1ab1dec3ba825b0d213ad61ed8eb4a1a7129c13e86130d4543460eb820ea19f177c2ed83c70805) (q (ReplayFast.packedGroup 6 0x1be28e7c551061147362f691c58bf2179a8e1c5f3077147062f983b6a37745c48dd51bf834615bc064919ea37717541c9838702d937ce6f98df08fc721fc3f14e5f8346397a8d4c5070591204e1ba810d10261eb644687ac9d9f46a47674d2190260dd268fc5d507260e1c09a816c98df0e341c382a90ef61dd463787770eea1dec6908779233a347a8b3d16706e946e60d1810f015646d63d6888d0f2920162f686308f0f1e1c4024801915220028d9c5db07260e34002811ea3630e4c1c685db023546b643187b084e709cc35251a99ac20f7475c4d558c2635528cfc31f02c93c1636191ba99c70b6c37e4b898ef61dd4671860f1711338e3bd87751e0a338a642c6111909466e2e290cf8f5a223442e47838f061e5a786c8a90f7d397e08787b702c92f563bd87770eea2f5472f8d20971318545c44f058c222d726aac0191aa93bae3bc87770eea348c3698d169cbf190c5eb4bd58ef61dd431f864517a935661c6838706fe0b240eb80c31a5b0c241114cef873e329e8d681b4994709640f14c958f0e1e6a642c0151aa930a63ba877919de1ddc67886bb1d352ebe3bb87751d261cb476d8ea2968b223c37e4a4d84c21a42480c39b109746b40d947b78f6e22743d547eb8c223bca3e8c78310f91e4e00282468c771dec3bc8ef31cbe082431cc63b0bca18e23c0c6fd07ce223c3bfc87f106913be1c8838d041e085422fc0070005060e3bd87790eee1dd43b585db0baa32a46518ca708be31fc253851f0c1e46a40c18baf04f21904352887b0f0220cc277869f8f260f9a277c4ef00961dd434f89bd08be31fc2ef83930722004c00b80c1120113be3ba877b1946117c63f84a70ef2329c30787771952060c5d786410ed609e435288790efe1fac3e88f030d8630a418e838d070e08c40e0c1af055d060e3ba877b19461de4653845f18fe183c3e8877719520e341c384ef0d8630a40c18c850c7e3bac157877b0ef207040dc863a8f270e5c27441838eea1de4653869f137a0b840d1845f18fe147c3bd8ca3094e212c5a2804b00da0194526890104fe466c3c987950f2e1dfc3c087830f6e1eb440a885f030604325a2c84b0eea1de46538777195213bc3618c290d3e26f4170877b1946117c63f860f0a3e129c3e885df0baa0e441c38457048e0e5c0d781b907ce2d1441c827d03f21e1c3f344ef8eea1de4653869f137a0b843bd8ca308be31fc307851f094e1f443bb8ca90ed6177c2ea8f030dfa18fc4478c850f0620d442583e709de0e5c22b484b8eea1a7c4de845f18fe004c00b91b112011a7e3e8869f2352176c2ea8393071a13a408d91150f0b0314001469fa3521dd43bd8ca30ef2329c22f8c7f0c1e1f443bb8ca90bb617541c9838d070e2ebc3208eeb1e061b0c61484e9055e047c2f580090412071a277c04b0eea1dec6518779194e117c63f860f0a3e129c3b582e10dfa222c3c084ef03461e545268061120209fc05544ef80961dd43bd8ca30ef2329c22f8c7f0c1e147c3bb8ca90ed646dc34f863f12020194642445f8fa21dd43bc8ca70ef6328c3bb8ca909de321431f845f192a1b04781445f8bbe117c00985db1096102c3068785072e1dd43bd8ca309de32142518777195218fc2b58779194e1dac1c683871ab2012c219883f10821dfc3c1887911421a941b3827904fa1cfc5d78b450d8645ec614484b8f0a0e9c1cb87d10eea1dec6518777195213bc642863f1a5a128c2b5845f00261de4653876b07220e341f68eeb0c222d1410b82150c12079c6ac804b0866212c41f877f10b61714782823b00e53c163ba85df07260e4405f8091011a467a6acc77509de321422f80130bbe0e4c1c880c1239a24023c2c45f0026176c2ef84050eea1dec6518777195213bc642863f0fa20e4c1c68ded023e26f40818e0b018a142407d44ef8bb617548ac87750ef6328c2778b4508be004c3bb8ca90bb60e4c1c687850c8246d45d74c8f80d6000a3c2c7770eea32a43bc8ca7192a1b043e88f0289df1f4427787851e052b3e06180028f0b1dd43bc8ca70eee32a42ed85d50d82456464a44ef88be004c3e887750ef6328c3bb8ca90bbe176c2ea864123862ebc8d8890109de115c206804b00da1834526878509d23252425c45f00261dd43bc8ca70bb60e4c1c6852323651a7e3bb877519520c7c2b7877b194612ac13f81a50ef2329c3b583930d3d1e163bb877519520c7c2b7877b194612ac13f81a50ef2329c3b583930d82146c34fc6fd1112222c3bf87810f6e1e5442e8163014e1714090817b00f6461456744ef8eea1dec6518777195219045d791c308be004c3bc8ca70ed6176c2ea8393071a0e1c1cb83a1192a1b0428d856709de183437e88890efe212c271811f137a032c8dc44ef8eee1dd465483a1192a1de465386c10ef6328c22f80130bbe176c1c8838d0816085430481e71de61a6c12d8f0c88bf1f443ba8779194e1dec651877719520e441c6869f0c1a18445a2845f1ab2085c3208baf037230a43618d6088bf1dd43bd8ca30ef2329c34f8611168a18343e8877719521dac8e091c5006600c44de89010346148c25591bf190a15ac31f91cd009602ac3c987950f2e1e643bf87810f061e1441f87ad10be22042198431021a1714350839708be323c8678c9d0dda13bc78251cd8eea1dec6518777195218fc3e88d8500aa) (ReplayFast.packedGroup 6 0x1e460e8d051aba1a2c31943e78a4612ac13f81a50c1e005c05583e70f36206c41c41f78eea1ddc1c9838d0bb6047c4f385df0baa10142748ce71a1e005c0658d3a83031ddc3ba85df0bb60034005840509da3b3c67340698eee1dd40c08003001a01a40338d2b17ad06061c985d5070e031c0b6415d8eee1dd43bc8d2318de0e4c2ef85db0baa0e1c00981f70c1a183c3088ce7171e09f42018033006200ac4f3892503460b8429184ab093a02ac8dc87990f361e5c431881b10fe205c43287af021a05748bf80798eee1dd41c683871516032c0648d0f18e20e8415781b900f105763bb87750b9a0dfc1c980d903362c443b585d5070e35a40b8817f03022a2c1ba815d0b8912763ba877718de1de469181f70c1e339c3088b8f0062249401989e70bbe176c306840304fa004c1c985d5070e012c24e81ff09b219ac34e81711516014c0648bd7037231c234ec04b18de12ac3bb87750ef2348c4f3852305c2068c3b5810f0f62218c44086a123322a2c775805517ae33c40dc83a118e2343c3628df0893b012c63787750eee1de469181f70c1e339c3088b8f0066279c6ec87770eea0e4c2ea838d070e05c415784659516032463841f78eee1dd43bc8d2308ca32a4232827d093a0ffc34e87750eee2d1449281a5002636944318799015202ac6db888310361f9c43e887f111e1de4691876b03ee2e3c019820913ce148c27686fc9b6f012c63787770eea1dac2ef85d50d461a943d9863d23ba3aa20fbc1e900961dec3bc87770eea177c2ea8391070e07dc0fc81cd035e13642fb86330bd2115c1238cf100ae2f5a6d2c7750eee2d144928465093a0ffc34e827d00261de46918c6f0ed61f9444086a30cd613640e68203171e0b7c0fb4b4588ca12741ff827d00261ddc3ba87791a460e4c2ef8391017a00c4017804b171e279c16f81a30a462d148d58d0f1a562f5c0308a8b0196222c08783170f6231c443191a10fca06bc0fc4d2b8eea1ddc6788c6f0ef6089432186671e063acc3c08dec968b1ddc3ba87791a46148c02585db0baa01940318bd715160c6c8f4888b819615a472f469d80261ddc3ba87791a4631bc1c985df0bb617541c885bd0b7212ac251892519e202f4018802f00ca018c0258b8f13ce2f5c54582df0636397c06591e8893b119413e8c6f0eee1dd43b583930bbe176c2e683911b6e100c76287b30d3a1a8c255849d094624946828cf1017a10fc249469d88ca3bcc13e80130eee1dd43bc8d23071a0e1c43e888310fe206c3f3869d13ce00cc5c782df03f206bc41acde9055e0a7c638469d8f5e223c6958ec50eee1dd43bc8d230ed6176c2e682e10a461bec08686c909e203648f0427d98de1ddc3ba827d04fe2e3c018892488cb004c3bb87750ef2348c637876b19ce129c28f846513ce1a747798db71d8a37a43c083e7106e218c44087b30d46434c13f8b8f005a24923d9c7770eea177c2e6866b08ce125c68247818eee1dd42ed85d5072e136c8f4469d8eea1ddc23289e70ef2348c673851f18de129c3bd876b071a0e1c31c8203041200b4157892518e209fc16d84d90cd617dc351863110fa17ac43f84ed168913662ef85cd07220dfc6de446589b203643bb87750ef2348c673851f18de129c009877b0ed6068c170810d0f621ecc431881b112220e437e83e7072e119431c820909db1ddc3ba87791a46176c2ea838d070e0abc2748c710d8a343a232c7770eea1de4691876b05c2339c28f801309b203640d1810d0f62218c44886fb18de129c3d9881b10720f9443288810726177c2e6837f1b6e1e042e2883508ca13b45888d051a2e03cc0cc8493092e154c33584210d3a18f488c48359b6e1ddc3ba85df0b9a165c2c6817b1a0a346c716855309251e0663787770eea339c25380130ef2348c28f80d903460b8408687b3103620e41f383970ed61ec443188910dfa176c2ea84d523d113663bb877519ce004c1c985cd06fe066c58891b113ce1e047798db709b2381a3c0c7750eee46c44f38ce700261dec3bc86390412222c3bb87750ef2348c1708c6f0ed6176c2ea838d070e0abc63888350f0237c41cb80cd23d1222e3ba87772362279c2e6837f0726066c5888ce7002618ec6fc84d91b4920d63bb87750b9a0dfc1c9819b16220a7c6e58d9b09b306040cf87770eea1de4691851f18de183c253876b0bb617542e682e101ba345c28886c90df6222c4478891111a21fc431885d106a1ec42e283e7021e13641cb91e989d2343a6dec49704d21ddc3ba8d0518de307433887770eea34143bd8c1d0d2a021c6de51e790c61e628f2c27f0956029a8f1c19b03022c428f0c5111a2d477e3bc87750bf21ba2530c7770eea0e341bf8a60990b32145c751dd885a115c6784ca985be0b845c7803313cd1e06253860f0a3e1e02530c2c914c232a26aacd5519cd476612c809c9853142407c4bd58ef61ddc5ea8c289dd731bc3bb87750c82014c5454a618eee1dd47758a611a2d1ef643187bc99870f5c1e885fb08192a263bd87790bf618ca530c0df1c2d281e6618a8914c204c45034cc3a3b22b8c0938cc29b03360471681531bd1476e1d08456a1af031486b511da23a1a928ecc12b024a2c3a6c2c3ef006d2f563338bd51b09462e8c58246a3af474c0ef51d5801213a28e9c38d06fe0b1430382c8a3a30c7c2b7873b232e))) (q (q (ReplayFast.packedGroup 6 0x20161ed839a8fd719cc3388c6e8fcf43ac6e147bf9e3a1ad478d47b3810a021c55447b18ef61dd457b8af30cde2a923cdc5e50ef61ddc22586608f332fdc669866f199d1e5e0d080cb05ba043a3c8c01704ee014c8dc4781865605c23b5c28b01791a8e2cf87688d3b2fb48728c12881312fc14980be880f101c2ec84088c770cbc3a44633800a05aa318c4b50ae6178a310c7730d4512f625e80bc82e306a40b8451f863e1cf2077c0ef05ce01a228ac5ef076913b62f783b889b3171c2e5845289af149c2d184af0bc5129e1cc84a10865128e28c839907c5127628b80dd02150e9e0d0831b00a6059216fc76f0ace1b1c39f427d853e3f7a08ec2e10a461714867810a80d314ac08d4031870e0e342ea85db07261dd43bb803109d201a408e8d0f02e209f4545406985be01a403d87770eea31bc1c985d5070e127400980ad000624941d381a504fe12ac0548a8b0f2205b409d8d1f027a22a40908cc91622346c3df83390b1a061a24ec38d070e1dd43bb85db006217542748d0f0ef2348c31987750eee0e4c1c685db023e279c01885d509d2343c16f83871ac237c406581031516384c567816c85bf00c4002800b05bd0e9e01887770eea176c2ea838d070e13a4687811d04fb033c24e411d8eee1dd42ed80310baa13a468787791a460e341c386331be100c601887770eea1de469183930bbe176c2ea8391071a0e1c004800d001e05c406082af023e2a2c4928c7113ce03246f88d3b0d8a005c68783a719cd00c600184a300621ddc3ba87791a460e4c2ed838d070e04746f883ff023e279c13e869c894700c43bb87750726176c1c6811d07fe047c4f3827d1a1e032c8dd8a8a84fb130c06291df14c1047601885eb0eee1dd43bd87790726176c1c683b70c6217e426180c514c2046c4f3403180d201ec3bb87750ef2348c63785df0bb60e341c3811d0946343c28d84a70c1e18446738b8f081600c4019801304fa24944f381a5095602a4170879710fe1ebc08780cd0939129e3ba87770946343c3bc8d231de61b148d18c7089473a3c08e806900f61ddc3ba87791a4631bc2ef85db0c1e18446738b8f08160e841d38031002609f46788003124a128c0d280a90f36206c43284c3098a345c68d855f0a29047608e8c6f0eee1dd43bc8d2319ce183c747446584b2088a08ec3ef023a003c00180c70eee1dd41c985db0baa0e341c3811f0c4205b4154846513cd04763bb87750ef2348c6378391071a085c5c78611094d01e6425839c80d301e4034811d09ae0fdc1f682df8eee1dd41c985db0baa0e341c382af023e13b42748c7113ce0b7c6f844d7823a01e403487770eea1de46918c6f0bb617541c8838d070e0abc2538c710c222e3c10b83ef0066376427489e705bf0334687411d80f21ddc3ba87791a4631bc673860f023a0b7c253cef31caa1ddc3ba838d070e20d216fcc6f0eee1dd467384a70ef2348c28f80690776183c1f2883710c6224403c877b0ed60e341c385fb0c6217ac15784ed19c631c208ec7770eea339c03c80690726177c2ed8391071a004c05f8925002e00644f38b8f023a085c2fd850907a906062f890fc82bb0b7c0fc4079835e01a43bb87750ef2348c637877b0726177c1c8838d070e01e449280bf017a001c0c08ce70c1e18ec26b815d0bf6201226bc5f3076a019487441818eee1dd43bc8d2318de0fbc1fb803102ba1fac5c7407980d21ddc3ba87791a4631bc1c985db0baa0e1c03c8007030205c454584d707de0fdc274815d1a1e3bcc6f88d91019e18440298c71171e06e45eb44d78eee1dd41c385d5072601e4003818102e22a2c637809f0ef2348c2ed838d19ce00dc01c860f023608245678d808303004c63784ab04fe069403483bb0eee1dd43bc8d23009602ac3cd8797103621fc43288390f5e0604673860f0a3e0f920c0c01300d21ddc3ba87791a4631bc3b583930bb617542e6837f07de0fdc2748d0f0a3613640ae8dc11de63ae430884d7171e171401989e70f0a0b848f1810c82bb1ddc3ba87791a4613643c08eb10dea0f9c75d407980d21ddc3ba87791a46176c2ea838d070e0574025800b0302339c03c8df10c420fb4274869d9a1e18ce362849c8c431ddc3ba87791a4613666f983e78c0a438203cc7770eea012c0c08ce707260e342ed811f13ce027c03487791a4631bc2ea91bb1516032c68784e907da01e464241818eea1ddc1c9838d0bb6047c4f387791a4631bc00b83e71ac21e0469d415d8eea1ddc1c9838d0bb6047c4f381af00d231bc2ea838702e2060454580cb0192343c63884e90be60574029805517ae33c40dc83a1171e2a246aa415d872e1ddc3ba87791a4631bc1c6837f1a660f9c00a8ce7171e0e846b98bd480d31ddc3ba83930bbe176c2ea8391071a0e1c0ae80bf124a01a408f817113ce2a2c0c080c9093b0aa463841819ada34ec0508d9a80d305743bb8775072617341bf80691622066c0cc8181159d07de21f807080d31ddc3ba80691516012c2ef83910726057405f89250ef2348c63785db071a047c4f3818103ee0e5c1f38ce7081617ac24e8015171e188403c8d9b1bc2020c04287b3221237bc86a8dd4893b05743ba87770bbe0e441c980bf124a01a454581f70bb631bc3bc8d2300960e3408f89e7072e0f9c673840b0bd606043bd8d371a9a34ec04180850f66) (ReplayFast.packedGroup 6 0xe34163866b0d161dec3bc8777072617341c380c5018e14445f5811b06122ca40c1803504421b3c5a58c8b1942329420f8d8b0c7e320a47acaeb010a244a41cc77b168e20e430a8611199d20e63bd877919fe184c668469d830201ec3bd87790eea0e4c10f869d11ea18042fd86051cf63bd4787824b154a0f245fd84631dca107c63a8b4b230a20e459548f591ea1a74111818100f6177c2e69195018e2e0c24b8c750fce2fec5d785f917db011c7724baf8302011c76c4b838bee17fc77a8a89154923d647a8e6496af07bc0e948f58d3a306c2ff87159dfa2f5234ec71516ae23d477e869c91eb1b24603469d8bf6180434e83cb0a122a9477688f51df12d5e38a86c90446060403d85df0b9a0e341bf82c7232a031c5ab85f7092e1fac63a87e696af2a245528e8e8fd72fa43bc877518161b4460447158e2a39942fb81811dfa092c35c8f148e2b1b24111818100f60e4c1c6837f16ae18041638c571cea39cc3f58b8317da1c5418383cb230a387c3d881731bfa031407f4b8387922ebc5c14c578c02306e0c0824b1d2d2d5e3648223030201ec3bd87750bbe1734305869509262d5c7324c178eee1dd45c5c5510e3d2d5e364837f071a0b1c77e9195018e154c5448bfd1d1e1dec3bc87771682073c3688b8b170a2d5c3868ea2982717948809114980f0e341bf82c697f71dec3bc8b21181218446034b2b98de306c3088b2a97db1de43ba87eb049639cc73d8e7d0e9e31bc681861116e52ebe1c6837f1ce639ec5c486d5175d2f5e1c985cd06fe0664061819a8f33155c87947158f321dec3bc871517112ebe1638b409707060403d860906fe0e4430082690c0a17ec1c683c9079a20d47398eed1dea092c163869c96f7181c30185fd0ef61de43ba8cf719fa33e43698f0f1dda1b443088c8703b62db25b8c38d070e0a943bd87790eee33fc680919d18ad1c565a38715171d2dbe6428cfc805300a410b4aa58ef22a9238ac66f0e292d1e3bd877916e12ca63bd877917ad1f9e5a387e71d992a965528bfb1652183c58e4b579706183c5ab48358ef220d45b74b4788c6119c7604b118e1e2e2a41ac77916f6344c58847e788ba3b7a0c0c1810c0e1f9c3ba8777175e1c7c0c086090c060e4c2ef839104b2087c5f680030aa220d45a38099000e08ec0604bed830209645d787750eee1c84183871f072617341bf8551018a20d40cb809c975f060430386090c06177c2e6838d070e0dfc5f68259175e087c11180030612304c164818b16fa025463d84909827000c30386090c06176c2e681df182606ec2888c79168d1b9e07c86e701292fb60c0860714c2371a5d7c181070e0dfc12c8223018e0c225c0c05d048d2dbe5bd8cdd0c222d520c0c7770eea3b6c5c0818091eb1d3c0c18b891ce60adc703403191ea00c45b74b818c0a2aaa5b7c777030623d43878c9e83033bf40c0482b90e620aa5a3c5e50ef61ddc1c985df0baa17341c883870922026402e80c1048e002422786608f331dec3ba879890e722144394b2782a6291a3e3c7d5103d1c5630a8cfe830336ac0c08aaa8dcf46cc1c985df07222fb20c0ce850bf217fc3bc87750e2a031c2778a890dce1bb475187c703023992552c77b0ef22c9a0c0ce9709d6031c54484ef0bca1dec3bb8e8f17122d1c5b781810432198c749869b154a2ebc74d418197121dec3bc821f03022c9a5b7cb89044206045c64b478ef6177c2e687eb1702073c337855309222dba3e3cb411d1d1b9e06385ff0bbe173437391d318f2062c2488c168e2b17e43bc8775070e0dfc18487c70dda474c06284cd195a32bc7478715168d32be71e80411b2d32b62ed85d521ee13a23e3c5f90bfe142c74b8e6506fe17341c9819709d60e1c18482210ef61ddc7518e8f195a06043e38cc7168e1c342638cbc8f8f1dec3bb80310e1e346426384ef15122a920c0c2250cda1a6c1e28e93104e060444a8e450f8e07b40d94cad9d1e388c11085e50ef61ddc3ba8391071a0e1c637869b1d2619840c09161041e281c5c484c715112d1e3bc84ef15122d1c5c686130c2232ba654c145013932667668c979e1e13c47074c138726177c1c8818b01ee000c6098094980b19bc67f46d38ef61dd43698c04990b321c60cc6d119f12dee3bd8b7a97d72fac7324bfd97123a3a5c6cb890ef61de4552870f168e331430a8cac954b1dec3bc877715492e063bd8777039e19bc5c3870d17012dee5bd8d1319b52e263bc877518de2e245c6861319c92fee308861317f92c9e60c8b270c2a2fea63dc553221531e62a984d098eb154c2114c1d8ef21dd46378d150c222dfa60bc3930bbe0e4407c8003012e304e8d98bed804603025a0c77b0ef22d048828c790c2231ea5f5d0dd1d3d2d0e5308ef896831dec3bc8b411686183c59c4bd7992e2cfc3088c9896e32dbc5b8860f16a12e363bc877517122e3234ec7790eea1a725eaca611e392e3e3bd87791812301c3078bf68da733f43378cf68d3b1a7436986d10d9e2faa369c7750ef21a740c186d3182d2df60c5809c90e3225c4384b45a21a0752588c60f16f92aae53087be954b34745c3861519c12a262ef85db0806441c2054a618d723a7a47ac777030631cc3868c7480631c5c38980308e2b1c54388803090fb03d4288484b8e16330241cc66d11ea021455548358bbe173430186090921)) (q (ReplayFast.packedGroup 6 0x1d12204c7770e850ea60d6840881df06ac0774393911a1f821c8c3750b8a45b440c4387901e0dd21bfc375103620620dfc601091a0f5a061c0ad00e500c6061818b029d00a60df877521e21ddc38f8551005200c42ef84ef0b9a124487a837f23be142c1c9869d060e065c1c3438d91521fd2014ce8500521de43ba80310dd2142c27787770726177c2e6837f037e1a7438f90f5060e15440cb8491070f47646d580471d1106fe75186b71d350606654842280531ddc3ba8029171600a45308725070e0dfc73e86e71c7a0c241118259008a371a014ca610e4a13bc01887770eea0e4c2ef85db0b9a0dfc2488e65106a20bc3cd87bf0bce1c7c2aa81991d3e060428884c700523a3c01885e70bbe176c00181bf03ae20e41d48402837f00c40f180310bce0e441c680030da206fc10b802b171e19bc5b8402980620e441c681e501ee00a40014181871a0dfc3f582c9018a13340c08e8f0fd61dec3bc88390fce075c3698b8f0d9e3012417c031105e179a41ac4ef21b120be0188391071a0dfc12c8799013a026410f81e3059203c40de8003004a085a3f5c8db0ef21dd45b74029837e00a23f3c7790eea31bc681860f19a51b463bc87750bbe176c6378d030c22183c5b986d119a51ec612182208f371f9c22d8db28dcf13bc01885df0b9a0e441c6837f018e31d424b82590f321b9c10f81e300060b2407a81bb042e009404a46e780620e341bf82590f32078c1648d5903161b9c001479984b2079a392c03121f11c568e483c08da34694205469d8eee1dd439045d5800a2b3a277c03121aa17542ef877500621dec34785cd0d22098424984ef15561ddc3ba83070f321c922eac03121e913be01890d521ea43cc55541d989e20f120c0c5df0bb60e94201403180620e34304869d072217ec10a820f000e000c063837f030201ec30084ee806317342ef818100f600c430184970d3a07642fe85e50baa0e441c68387043e088c36880c718ea000c0dd821700120014227918a8da317342ef818100f600c430184970d3a07643bd87790eee1dd41c9838706fe461441a83090e3e305c3f386d100061c543cd8b8f1232246a368c5cd0bbe060403d80310c06125c34e81db03b2181c06284c716f61ec464c4183818e31e2018c18100f6177c2e6839106fe00c424b82690446060c3f38c752329060e0c0807b06fe0e4401882690446087c2e685df092e1a742ed85d5071a060c47380c718ea3a143f586d1028a23d426747eb8bf22fb40c046d183020dfc1c685f9058e01ec1c882690d3a07a43bd87790eea0e4c2ef87eb11b60f1441788570fb623fc10480bf0da123fe1bf838d0bf20b1c0c0807b072209a43f5869d03d21dec3bc8775041a23fc368c91d12361b4464481d31ce923fe34e80250005239e1bf818100f60e4401884ef84d246541114183830201ec1bf8391006209a4111821f0d3a0e3410781bb22e24652018c69d07220e342fb820f042a001c8b885f707221a741c6820f042a001c00185f70bfe24842778a8906fe0e3416383910d3a083c0c0807b0bb617341c380c517d61444018841f182e0c24110823b16962f543bc88ff03060e1c1c985d502da239c3678d81148d00c62e685ff0bb603142888beb0bee24842778a890ef61dd434a837f071a0b1c1c8869d041e175477e91950ab208840188f1d0306060403d87770eea0e4c2ef85d50b9a0e4410c823b0e4202f42ac88e700623be2277c69d030201ec5eb84ee95130e4434e838d041e0854003800306fe0e3416383930bb617340628beb0a22046c56389b3190e037446d8e16924317dc34e818100f6177c2e6838706fe124c3458c1704460c2406384ee8f630e4c03d91850f62236c71c81731c2d246649080831216183c48c492195e6183c572491d95ee020c48e491b95ea020c48d48f5800606ec8ea820c91cf0e1c1c985d502da1de447388ff0dea1b3c6f98e35164e3642473c6d10daa2c0c042892091b71de43ba88db21c6060a46dc6cf0daa322a3cdc3930bbe0e4405f800501791a7634e879b106b17f4747479b8d3a18242e685df030201ec30184970c0e1e6c7688f0f08ce20e438a80c7008a38e23cdc69d11b6077430485cd0bbe060403d8603092e1de41c9838706fe1e6c5c4883916821f9c36a86d1083e108c60b8c75106a0c248c284c70442000c5a58c1311ea239c766874f1da9239e2338eb48f371a7446d81dd0c1217342ef818100f6180c24b86070bfa17941c985db07220e341c3840308161c5400480c502360aa401a81c9017a1e6c47387e7122710fc20f48e78b9a176c288877916e2244c4738c1d18322ca2489cecd0d363b22473cc9709e21a6c70548db8d3a236c38a80c523ad236e1c9818100f61a7430485cd0bbe180c24b88390fce31d48c2841f0ef6087c5528b4b010e022c47388e10c26236a38ac6090bfa2a2234ec18100f60dfc1c8869d04d217fc38a8efd030201ec1bf83910d3a09a42ff85f71686060403d837f07221a7413485ff071a0b1c77e86010bee1a2c3bc877707260e1c4898bfd10722d043688ea31d0a1174744841f18ea0c248c28221171a2d2c47a861316222d32489c18100f60dfc1c8869d04d218042fb85df0bb6100c20580091226000a47fcacb010a23fa489c5db030201ec1bf83910d3a09a430085f70bbe100c20580090bfe) (ReplayFast.packedGroup 6 0x35b61ed861b078235a688988689ac318241e94d5d84b6180c0f34d5989761aaa3d3c5a70329039607283c50f4e20c26aac5251a9b168c1ca4d3b8bfe1d7437448578d221a5c42b81e29a6f15442104d33869616840a2819697030a2c5c04d2b815a001406180711a470cac0b64d1f850a087a36ec2e911ce1c0c36e913e9a3b1b7c4734d1b8a521bfa68cc0c50a16133268ac2f32291344e8b2822e9a0b03b408d42db85b61b0c37c4d038b4a0d4c372866e9a03088c10f83230516091a67fc43d083d33f614980c099f314dc08d4cf7800a05c23dbc7b7021528264b48b3301962822672c21f06920882671c5730af2133a444c07700e20a2c05f40298052222243fc02910fd059e01481668a9700a42a54631805218c226bc02909ad3386014916e8bc700a48be43958052178a156c02907290aae1568381055501a6075806899bb1ac43558287046e087a66dc42519a3116420f4ccf99322c3251ecc631356032c51e4a5f824e297a653cca7073933262408422998f089410f4cc58b320d148c04caf8b320d141c84cad93fa036c49d493193e203744984a6f94de2bb40928cb0953b031c2aa8148953327ac54e812b153132a60568036992f0c1c1104c5f992e317a652c7830f75328600781c6993f00148b8450f8a1e0b1a64cccc1024a2a1a64bc641174d030e00280c2991745a43b44c898ef6192a642c5530841320e56c8ac301be253a571c70d15c5189e01a8627006d0efe27583be98f708ec00581c698f31b2c3ab4c6f800e07fc01d4c1d800e307262bc1ed03a130760ff81c698370a7c0da43e78486113a014d0f107ce00a260cd11103a1305e887886a9827092c0e84c0ba1ce06ca604c243043d301e0788196980b226c3b34bfd860e088a5fdc3c117db1e3c4184beb888a107a5ebc3db07362f568e383c08ea317c42f346f784fe12ac18f856f0342228c440873d0e7e1a8435286f70ea20dd25d7c68d0e012e3e17486fe86d706943b587690f061eb4054836b021d2e36192816e971715c42ac4b89801e0ed25c1c2870d5d2dee2968525079d2dc627590ec96df15545a6c0c7099d2d2e14280c0968f001c0e54b439c0e38141ca4b4191362042405c0c52009200e26984cc8a831504401880a965717dc2f34b2989a61322593c555018e1342588c4590d2d2c0e0cb809c95ef18041e944b7896e45e257ac42b084e3e52579c42b084e3e2a575c53102352aae14686ae954b12c41e94a89a2aa1d6242cc3e110b1298617582149243002c001491d89d60f5248dc5fb07a5246600280028f8b0ffc3e248898a1236ec1ea84af111123fe26984ce91130f5426883f30a9511de23b888891eb1ca438f83270e09239e17486e6859f133c264800109d60edc1ec83c285970b3c1bc82ca91b71cac3a6871e912f225c267454b8a8a152c2f148a98e4e1c141bb8700913b439c442489780020ee244ac69b0c35059e0a481a902ce178a446c2b703a9222e00483ef076d22261f483d2910b07ac0d947c58012453a15ac7c506e90ace15a82b3072121fe2f5800d229e0ed429285790bc521d62f585e690db0f7c1e1486783fe070a432c18b012920e62f9883890c712e405f485f8b060cbc0b8485d9112226c39d485b88920ee242cc4270735215e258829122f12156723839090a307cc0d9484d84ce078a423c32d0e09210643088b0907f17cc00783b89073003c0e548378d4220d63e8876a90670cfc8ab479189521e42417c76f23a104760d1811c90371dbc8db481985ca45aa40bc51d111520560d091208f2f14743cb44a38942128a24ec1a30939129e2b284a68a3f1dbc28f480f8ee23c12139c77304e520360d0919e8ef31de48c346fd8ee21bf237dc7710df5058e0d0816282bf06840af4161834205820b2c1a102c91d5e3b687568eb31db43ac47538eda1d4a3aac76d0ea902960d280a48df31dc437c40ab834a02aa053c1a5014d1a963b986a4821f068c087410983460422085c1a3021504360d1810c8e771dbc39d473f8ede1cfa39ec76f0e791a863b986a08ff7206c3fd47f390361fca401c86310a91fde43188468feb218c41b47c590c61f123d3c80d0f4d1e8640687a08f1f20343c747a590ae1e923cfc8570f3d1e3642b878c8fdf21fc42047eb90fe1fda3f3c87f0fdd1f8644688508f7f2234426479d911a20ca3cdc88d10051e2e44e883e8f0321d43ce477b910a21b23bbc8970f151dd644a88668b8b21942e2476b90be17123b4c85d0b891d9e42d85c48ecb21642e24375902e0dd23b1c81506e906160cf8184830f067c0c340a9834a02a20c4c19f031118ce0d4863280cf019c3c046a38eea1a8a3a5c77922a118ee3bb863a8e9306b43b544bd835a12f20fbc00d03ed01a60d580688e8f003c8e042df86320b7a3a2c1a523c91d0e3b991bc8e4b002c88d470785d6450a060c1ad018102ee0d680ba817f06b405f416d835205b205ec1ad017905ae0d4816a82d306a40b4416f835205ba0cdc1a70335065e0d381968d631dec35846af8ef61aba356c77b0d591aae3bd86aa823f06ac08f41198356046208dc1ab02351c163bb874a8e071de438347018eea1da237fc7790e091b9e3bc87028da71de438046d18ef21bfa0cac1a7032906660d381988d3b1dd43b3466f8eea1d922efc7750ec5176e3bb87488b9b1ddc3a344ef8eee)))) (q (q (q (ReplayFast.packedGroup 6 0x15a46538079062e09dc03f807d0246029c652815e80ff34e400a838b071e069c548807f15d102060008d790016001415284e11452069c0d48a430102052457481291b99290e0008d790016001415284e11452069c0d480810292048c6e64a299a7200541c581a703520e3c0d589f5141e083451481d701ee290c06d8dc8945306a40d389f5035a02548798a28810335e400282a51a72138400a838b00160e3c8708001034e43d4548807f841a06b40d3807f0102366c6cc4081835a069c0d48045008e02046e68de315ca43c40a3407f835a069c04a8aa300fe366287acddb070a0e2c1c7837d1ba206b40d381a90bc2175c03e81231b3237340b08097012a051c3dd87e721ea2404112831b04ee01d420c844d0c7a08ba87ac1ad0352109410c807489c306ac0d48935034e254409184e0a1e7020c6cc45bd835a175c2228dec89c306ac0d48935070a35e41c5800b071e0df41528dd1000a34e487085bd0ad213822dec1ab034e25446ed838b070a0e3c1be839d103e1ddc010807d03d636646d2913889c3069c0d480011af20a946e681490aaa002c1c583850bae06ac27082af0b9a268436389ca89c30a940d581a9126a05843dd87830f721efc3da8f0d034e254427085b10b7a43cc0c3835f014d43ce0d381ab00fa2542878c219083201d2559c31f0e750a9615290e11af2002c0d581a9126a17742eb8ab3019e13a44e34ab387160e140d582af13410a968708e7f000235e40058005054a00546a442a5854a0e2c0d381a9071e06ac87589f5141e083455981d701ee290c06d8dfe956706a40d389f5035a025451480831b510a961c581ad034e06a41c781ab1a86040c00a8df701ee0a944fa8a0f041a075c04a90f114510a960d581a71a86040c6fb80f7002a0e2c0d6838f01920a945968ab3041a075c04a8bdb21e3020c6d142a587160e1415250ed903a439c1ce80cd036943ae06580c9194d43a60d381ab1522036c4b650e589d22432871c1ad03562ce44d7801511f543860068d789d9312cc76450dd87c21bd41ce8f0f0c3909160058245039543661fb83d2a1ab17a459550d384fe12ac31050cf85c2148c0868f8ba36a02a278ec2e50506075c10a4f1b8b5a066a78ac52d0a4a0f52787c82310d12a96240841e8d671acc55291789e0b18246b083d70a4e1032426c60310993c0e73d86b1097e00e277ec6070bcd3be6243841e9deb136c1ce80d51de71e844124e458b0605b2637c4b10d550bb60038c6f05da0b9c72281c89ddb08ec1104c6f806a12f46374edb9db63bb4231846721253bb6852845d21313bae1ac85ad0331395681090230d36407a433c86705c6395242bc60310ad3b961108223047208cc76fc25705593b6e7e08fb908b63eea767c23b1d9d3b662588d73043e08cc11e91789dab08f42f886649da30ba41564ecf843e08846728e929d9b17fc2fc8cdc9d930a1404880bc9d8b167c38e866e9d830d5c1a68222869f0d3c8a34baf86ae2eba75dc32704413a8e751841e9d731a3c75ac6971d670a1c8bc4eb18b360e5429385250e8d3aa626b85a30e8e14941ca4ea3801e17cc8e18421171214b42ce8571095e0e5274fc41f1d37108c1e983d71bf3166c6fc4e93801608ec63d8e851d26072a74bc249043d0bae110821f038e072c17583211d2d3a4e1908e929d2f0d24749c28305593a3e2c0817085d7072c17581c6840f001c10381c89d130f841cd4e858476002c63d82eb039539f620f8663086e1ac273dc4bb0d61399600381ff1cc939d6301826703cd39ce2bc83949ccb071c19481c89cab30740ff8e458bca079222ac4ad0929114622a85d308a1219e00388669c7b1c940058077038612e40ff80be9c731bac37885290e0538d62d4869c9c5b0c940374e238f1e209270fc5070de1385e1ee839a8c4b0bcc3128216975f16a45d74e1382060082707c5a309a1076e0ed821f1c0a36dc14582ac9c1709643018dd59baa1192703c55109a138161118323043d37f612d821e9a071c7468146a38dca1a8a6fcc5270c6137ce22786649be30ba43814def860208826f6c2430f6201d46f4c325027e05b26f0c43b07d60e526ecc609044637560f1821f068e0b946de4dcb844636f410f4dc786a203d42d3819a9b87096c3018dc11b860d2c0cd821f03ce078c15e8dbc9b87096c1114dc18b5616b434b4dbd85120c8c1564dbb89b60e726dbd14703bd36ce119821e9b5706b40d5800703fe00d26d2c1ad034e366e12c80949b17362c6d480451c42031c0d480471d0e011471081a71b23154c0a44d8b835a069c04a8219035a069c0d48d911b161c946bc80410086388474385530295364612c8e63043209242128d9b1d0e36446bc8041190a38826c8c225035a06a411d80711c8600146c84d9b835a069c0d48043009235e471080710002051a6c5c1ad034e362c6cbc459012d36466a4889d83d6074444e87d29b17390c0d681ab1b02092412c82191cc6362c3e488290faa074462b81e903d63a346a4803d07b20fdc1e08e829b17398c11281ad034e06a42f085d70356362c741809709023a1c02180491af238841218147000201c4442844d1b0a35226c5ce63035a06ac0d981e903da07ac7468d49007a0f641ff83c11cfe209c40e839a9b0306b40d38094919306b40d381ab13aa232404289589ae712c434282870d61) (ReplayFast.packedGroup 6 0x6a452e82f90e621cbc09388d50956127c52d868114a51cc61b1852305c2175c1c287090bb628943b7853f0a7606b40ce81a90bc20e3c64588610c1a22448bc86f90e620e44400812711aa09fc52d4801835a069c46f827f15b90be62eb83850e12176c51283630b9e0df434e866b0cde1b2440082f894bb069c0d48adf024e2972512c1a70352297a400c1ad03521cbc093834111aa289c255868314b51cbe0d681a711be12ac24f8add0d022b521b1c1a7035206ac4998127129d0be61af835d06c614fc29d81a7033a06a42f0838f0a46322c430860d112222048bc86f90e5a1a8456e812714b50ae638485cf06fa0ad434e866b0cde1b242eb83850bb606b40d3819d0bc20e3c0d582b922f2200417c8adb120633044e08cbf197a1dbc18f82e10a4609fc255872f192a469c1bf817902ea1cce3a2815302150be60d681a7033a0be417d895b024a2c2c58688e50e662c22400c1ad033a06a40d58a59150e2a1446c893d15060be417d87338ede0b84291827f09560dfc397c89311061be439686a085731c242e7837d056a19bc364869d0bae0e142ed81a70352183487a82f905f61cbc15c86e5950a049458542b992b61b240d6819d03521dc417085230df6221c447889310021f441bf8733191643f409285970b2605dc46c8a7514fe0ae4138868d0dca289287ec66b035a069c47290d304e22c243418aa88e6719ac0d681a70e66049447290d3093e2c243408af08e6719ac0d681a911b2434c24f8a830d0229d2397c5d7070a1c242ed81a7035243e4543872f0e663c0287cc1250ade2c324adc1a7035206ac4ad81251279322e3b882e10a46322c37d50f58cd606b40d3819d035206ac56d8903198229644e08cbf0ede15bc17085230df6223c44887d121a632f43408cb30b2e127c43050f38bc20e3c3159178856b069c0d482b5140d212e05487830ec50ad62eb83850e12176c87890e51095062606d82d3056a0622878c1a703521c5c3878ccea1cb069c0d4870d14bf297c57050e1835a06a41c2838f048e00340384ee9887e00344898421154a33841da4ee3818a000410185fd03ca00ec31b82e719f139be2a88d37099215e478a839486af0d5c34482690c0e1c02735c281048d39262bb8d229aa306840d2819f11a600bc4fa4d459c9235440f68d449c9307ac0f98e6e9c5f04e4712c57702dd374607a8dc98b4e065a6c0c06d1d1d355e17787029aab0a2c0604cc3887a1082652c261044532768c88df915ed30a62388422960f0f5425783d695cb0464551c52b0a621322521c421095a108a514c0090765245633e84b10d6124061f783d491f700048c747478ae61d1c25a8eb091db097412982ac90b7003442d48e18b92172c66148d784861ec4225800d027601da44ec4ad19c613446aa84ce8f9b13948a747818f021f3241eccff0b3a108240ac5f910e9143e1c581a706fa06ac07b850f01f11f0e3e1803f008a35c23e1cd670082367a3e0c75d23251ede01e87b5806e001c10746a3834e06ac64e8b0701b627922dec1a70356255406f8aee82c317842eb88750bce17a422b4081835a069c04b407d810201f40b080411b1e154435b8d9489c317740d685e1035600d401e800908050a960d681a704c2121c04d4187835a069c2408096810302040b080451b51058603e85530aa238ec35b8e32810301f42de81ad03521c940d38d8102c2092412c82250aa202040d681a903ee012c2ee85e100e22a94002840500f2061c6a58e49113a39a20c3c18707ba39ac44e8e4e83e344440d94187870a175c2ed85dd071606a40d58d571aca350c69c82af09d2357c396829f147906160f5890082c306b40d381a900ea020620c809680fb02040d381a9028e36c4022807c828f011c6d44081810206b40d380951b4a3a1c02180491af20e2c0d681a70352175c1c781ab0e4a01d40388ded044a08640008005001a051c69f820d1c4a387470d8e2f03d6109c476896f002e2402094c3dd00f102067438081035a069c6d2809708b2109429c8417107a1f5473181ad034e025412481a903a204a40008d8b00dd04a60d681a90e4a000c002812882bf34f40f58df6825335240f58e428103010c6bc407d80fa38a203fc1a703560314614407d953a3ba435b8ee280f317740d681a90bae06ac870807911ae230403e80cb21c901f60d681a700f223840d588c10352235c000837d00fa0204260807f121a37242b4851d01ee04a40b08187030a37342cc814702be245a0c3c1ad034e23840d4812311ad05fe3d68d2082c31f043e1911f0f5a05941b2810a82bf1b94762412986b60d743db8164810306b40d388e10352235c0a48911024e373203fc1a9035a01e446b8d79000201f4260890d0ad20e2c1c2837d071e002c6e880051a7201fc0f5913903d207cc6f385fd03c6069c47081ab1182036c47d812302c21ed478680811b32099c3518917011316641a28186810300040d481a71af206b403c88e111ae048c6e68147000a34e41c2838b00160e3c1be8dd100fe07c40d588c1020a175c023817f1bc6205418385bd0bb6245203fc1ad034e23840d588c101b623ec1c5838f11d608340eb809511e602246cc407d835a069c47081ab118203e448780dd1b9101e66bc800500164384000838b070a0e3c1be82a51a72376c6e884e1002a28a404085b90ac6)) (q (ReplayFast.packedGroup 6 0x21063828ae08fc3224437e45978b9e0df434e83850bae05f6382872681fb04bc04dc1a70352026c56d817d197a03f41a28341140e1cc45f840fd8352026c52c81a715b617841c7817d197a1abc39b8c99063e15bc33581ab138203f465f852305c21f840d68903014606742cb8a070b321d6445888b310c20dfc24f827119661a145f845978bc20e3c35781ad1206069c56d819d0e621a045f88cb304e2165c24f83908e67217437e417d8356026c4e080fd197e1f840d48a59035a240c0d38adb033a0e142eb811d108105de0bb84ab04fe0e441ba815702b6479c8d6874502e6042a0bbc27f02ed047613f852305c20c7c08e817782fa05ec0bb837523ce46b4399411d863e15bc255827f0a460b841c885c502f205d464a874502a6047207ec7e1013606ac4e081a914b206b448181a715b6028c2ee838b033a0e142eb80fd05ba0b4c5a48c7321e61c1c65e8a0709561c143738d1519321b24655856f0a4233123f0c09b034e2b6c0d483850bae1dbc42040fd8136214c42580fd035627040d48a59035a240c0d38adb014617741c5819d070a175c1c78375102234848f386d711360e4c65587e116920054382870319321834314856f0a3e07e465e81af095619040558bb50096091a3f0c09b10a6212c07e87e090a7069c56d81a9068a0cf4503870718e5212e0d4809b14b2069c56d83850bae0c7c420c70519311f860d589c1035229640d689030bba06741ba86d71a2a32aa36bd1ad23ce148429f40fd835a240c13d827f169243cc65e409b814606b40d3819d0352256c07e81250622239404d85b10b7e145c290852316022ba458581c1056a281c19c83ff06fe09ec13f8a970e562c221ffc5dd034e0b7468a8a96867317741c588b30eae1b2437342b58bba0e2c36b86e68383069c0d4833506762b240aec707140d026e0d380fd024a06b4472831112b6028c1c5819d03520e1415a8a97002a09ec16e8339140e026c5848773095605fc19a8ac90e0e2c2c30883ff237202ac064879515760e4c0e0815c87ff0b7413d8015034e06a41c2838f0096014c0a98a99021e091c3d781af0fc605720bfc2dd04f600541ba817f23ce0ffa04dc1ad034e23940ce85e1071e1abc340873115e2026c554849f0f660cdc693884a8673256c16e81ad034e0494472827b002a0c440ce85e1071e1db419d817f06fe0dd40a988b323ce02ac2d984ab0eb22c2433586ae856b069c07e8125035a23944ad80a3033a06a41c285d706720ad41ae82d305c22b2458590f3161212ac3838a070f261b2436f8b010b221d5c45888610e0a43e23c9c5dd11cd1c1e2ee86d911cd0ad607e8125034e028c0d48707066a0cec5648a070e6e2c343c985cf06fa0ad23c9c1a70d921b6458586bb105d1cde1c285d70e091cd6393869c8e6317841c786830d5d1c1e07e8125067206b40d388e5014606740d483850bc2175c1c7870704e209fc5548b090d5e1cac33586850d062ba45788a070e5212a42ca85db0eb243e4420470781fa049419c81ad034e2394188895b0bba067469083750f5a479c29f8ae90e0e3454585470781fa04940d3895b035a23940ce8339062234843d6837523ce14fc574872b16120dfc45283850bae1c1407e8311024a028c0d381a921f22c3428f873b0d86190455d870715311cae2f0838f0c5a45e229fc017095214ee08783ff82a602aa19cc1a70ee61dc458490f3161503f60d483850bae03f43828a8682ff005413d817f021d0ae6009840a81fb069c0d489ff0672256c18980fd150a0b8429182b90e561c9a15cc76f035206b446c81a713fe028c2e7819d0bc20e3c1be8f09057219bc503859907fe18348bc8a8304fe1a6c54443ff834e06a44ff85990ede06b446c819d07fe2a0c13f84ab06fe0e4444987370df90ffe0d381a913fe16643b781ad11b206742f0838f0d5e19ac3ac88ad116222cc8b4837f0dfa09c439b8a2b10c21a1424f8a7485731dbc0d481ad11b2028c0d3819d0bc21b2415c860d0df6221c449915306fe09dc138827f143e28ac5418aab0d0619ac3aa8a0685731b240518f090ede06a40d688d9033a17841c791791dee2a0c13f86110c820dfc5098a1f11260b6c3838a3a81fb1cac4ad85dd071603f4391870301463c240d481ad11b2069c15c8a830c7e19045378a1f07fe359400b801514ce18bc50943ff835a17842eb81ab09ea18bc1ff9117006913d60d68385071e06ac01e803704121e4a15cc1a9035a23640d590f30c52284c01e80151ac903f639585cf06fa03f415ac7270cdd03f639581a7035227fc4ad80a303561b6436b8a4901fa036c3938e188147173c0d381a9070a175c1be81ab0e12176c15a866f05721b6436b80fd014614fc4ad84f5024a326453f853b149113d60d381ab01fa175c1c287090bb62c345648b0101be13d229fc1a7035603f42eb83850e12176c56d8cc1197631cc29dc0e109eb38243968e1081471c242e7837d0cde1b2434e85d7070a176c0d3819d035614ec29f82f906c628943b780a3024e1cbc6418ad90a2e1da43f084f481471dbc0d381ab01fa06b40ce81a913e623545208a5701b60b4c19e851709ea3824429884f0e6a469c1c387650146043217cc1a703521cc215cc2b50bae0e1438485db034e06a415c82f90e6304c4095871314090be638485cf06fa19bc364869d035a) (ReplayFast.packedGroup 6 0xb8435d86dd0d810c7e1c281ab13820e2c1b280c9063d0d960d6890306ca2ed413b8155035627040a5819d06ce16fc2db8523074e1b043de885306e90d9e0d6890306ca2ed40298277035627040a585dd034e06a42f0879119560d9c2dc856d0ad246e45378cb7002600541d08b49228a10321b3c1ad120606ac4e08365176a1e44655805304ee05540d38adb029617740ce83a71cbe1ee43de80150f5a2d240858d1502ea1b043b8837486cb06b448185dd07160e140ac86cb023a09ec13f8b49197a1de436086c322f630ca08ec1590d9615bc0d68903034e2b6c035863d0b9e178408e8cbd0cb232c4252805506ca1e0c3f780a7086201ec0418085081e2fc4659868509290d960d6890300d60564365811d197a19646588055035627041c583850f7646fc18fc2a9186504762b7876f02aa06b448181ab1382069c56d814b00d618f42ee838b033a06a408e84ab0d821c0c429860d0e86220444187d123ce0dfc37b82d316921aec68a87071956281c29085990ed505660aa81ad120606ac4e0806b0cae197c65e8cb100aa15b40ac87bb02ca0c7c0648c32863f0e2c1c282a882b306b448184ab04fe01ac31e85cf0bc21e0c3f787d10e8a10c4350807b08c6103c3358495196505560a5806b06ca0d9c18d8159062e055418f8bb51866330432b8cbd0e6e06b448184ab03562704035863d0bba02ac8dc91e70a46220436086a50c1a355a39bcbb5186606b448181ab13820e2c1c78013002a005c5a48cab0372451410b47318f7e138a395c27f09564472372c4ab106a1d0a353c1a703522a0c0928b088cdf069c0d4814b0b9e0df43378a070bba0e2c37f895b00d606b40d586a70c5618a401e872b0dca005400d89108e57069c0d48a13024a2a5a37bc01505ba02ac0ac837e8dcb35946b1874f1ab51b060a586c1197d1b2e0a581a70352333a360c1a703521b9235dc14b034e06a46398ac3024e29020a5c1a70352052c710462f8a0e1342310c4870845165e13f86a0855f09fc255883681fb111421040a381461c4c38689068147241438b892480d706a42eb81a7029601ac1c287051c661c9c35b8e3a8137026c389870f161d026e5718ada80d701ac099809a80d7026c05181ad034e06740d483850bc2175c1c7836301fa27cc46f862f00d6297417082af0b6612ac24f8add15aa1abc31a86850e0a19ac5038aa1144a0d0c138831f15110abe04d836300d6297429182e10c5e069c0d480fd13e6158c0d688df014606742f0838f055e281c2c588610b8a22c464a91a70b2e1abc335875906be14fc29d8ad1002a1cac547459781360d8c0358a5d0a4606740d381a901fa27cc2b1862f055e281c2c588611146224445882e101460e142eb86210b2e19ac39487590ea6176c1ad86f50e762892310c6cb0df5165e0d381ad01fa237c04d8363035227cc0358a5d0a4618bc2b1819d055e281c2c58add10c2028c1c285d70e0a069c0d48a07144a1c8c37b869b1e250abe04d836300d6297429182e10c5e069c0d480fd13e6158c2e7819d070a175c1be859710c2224415787010d921be438286bb14490abe317809b06c601ac52e8523034e06a407e89f30ac606742cb85c5234e3254430889105c206b446f85e1071e212c56a82af22f21cc4306873715421bf45128271010e1b0429f80a715ae217456842af834e03f4335862f01360d8c0358a5d0a4606a44f98563033a165c2e291a7192a218444082e1035a237c2ee838b0bc20e3c56e8801055e188429f853b0c222b440098a8f042e103420585f32259212e335862f01360d8c0358a5d0a46069c0d480fd13e6158c0ce85970b8a469c64a886111020b840d688df0bba0e2c2f0838f0c6a1a1c56e8801055e188429f861115a22a3c29d8013042e44a4206453ba34e325429d45978136069c07e858915aa165c34682229083069c1e3847f15a2183c76b47e58b9e17842838490855f183407e8801034e2b7404d836300d6297429182e1035227cc2b181ad11be028c33585f70e6e434c512888110f20c7c8f3889b0e66147c36086c30c7e190456b8ab115a60abc54c46358bc20e3c34086ae80d718bc0d380fd013606a4425806b0c6a161c2c58ad9056a281a317c1a701fa0e142eb876f108101ae0d380fd0352026c1b180a30bba0e2c28e85170a422b5c56c8ad1056a281c42e87030fca20040d38add056a212c0d688df0b9e0e142f0838f035618343178a8f002a0b74055879523ce0e4c44081f90c4206bc335866d15aa0f1c24882210e5210841238d6500d600d242ec1a7035a237c0d489f30bc2175c025805523b62b4a3f2c5e1071e1f92425c1a7035a237c2f0838f095612a456e8ad10fcb18a48bc46358136069c0d480fd13e6158c0d688df06c606742f0838f10c21d9c2e288a30fca447c64a91a70c6a2b748bc90f30c522a3c568827b05ba14fa31ac09b034e06a407e89f30ac606b446f8363014617741c583850bc2175c34c827f10961c1438186e7144a18342fc851f0c7e19045698a9910ba2b5c1578ab105b246fc29f804b23b62b42157c1a7035a237c1c583850c6a012c0558015055e06e45474635870a17842eb838f048e115c2f681b9074218d242ec1a7035a237c0d489f3070a0e3c06586c7101a2ac40258247035e06e4547801505ba07e2425c1a7035227cc1c285d71566))) (q (q (ReplayFast.packedGroup 6 0x2b440bd81c102ae1294255849f15a62b7456a86590caa35cc54c8a2515420c6c39e83431681055e0a58075034e06a450381c10b1627cc2b1813306c6148c3b8806b0c7a06741c285d710c2228c28f8157144907061c285d70e121734872417b834e06b446f819d0c1a18b40bd4179802e12a429d85c4823b01d40d381a913e6158c0d688df0266052c1b182e10a461dc4035863d033a04740bc860d02ba05ee3728adc82f3069c0d489f3035a237c2ee819d0bc20e3c0bc8add0d6205dc335872f0d062b543b285c51542211464a91a70a76021c237853f00260eec2058ad082f318f42e7838b033a0e3c1be84ab055e1714335853b0e02004c10a821702ab181c3a8411d834e052c03a8363026601ac31e85cf06fa16cc29e85890b0e2b5456c815502ee2b740bc87010d3a1f94370811d0e4d05e60d381a913e606b446f82e10a4617742f0866b1082165c44088830dae14ec15c8ad082ef17841c786810d6105560d385b30c7a18340aa86a515ba057630f913e82ab18341b182e10a46173c1be887b22d21bec36490d50e0104ce03a814b00d618f42ee838b035a069c0ce81a9035604cc09385630256237c4a78adf02ee3454381877915a218340aa8add100214843b9874311021b5c43082d30b16057435d417780ea052c0998127034e04ac547814b00ea04cc09581ab034e049c4a781ad11be005413d8adf00d618f42ee838b0dce1c0c2fc815502ee02ac025805502c22b4a0bbc1a7035a237c1c585dd0e06055430681ab129e005413d85d70f2a479c3d6879d11021e5c3528ad715ba18a456885210d3d055625584a915ba18a45684133829601d409981a7035204bc4f9413380ea04cc0a5412d82e605ec8cd810c824b173c2f0838f0d1a0d5c24a811d8cb61082052c40b042a085c304875080eb06a403a8a590296069c09689fe8137281c340869c80eb052c035863d035a069c08e895b024a239404d807502aa0d7417d81c10d82148c0bb86cb21f2147c44f88a10f5a1e0c0bc810f02a6011405241798296047409281a7035a23944ad809b00ea05541ae806b0c7a0bec0bb90f90d96147c45186d715d222843e8833715520cd45648013002a2a5c78e860d0c5a1d0c3534177829604744ad8125013601d40aa81c10d82148c0d381a90676281c19b8aa9066a2b240d688e5062201ac31e85cf033a17840bb86a7095605e454c865f0cba2bb402a856d067222048f3884310c2029c218846100f6103c578868d09290ce60d681a711ca12ac2e7837d0b2e05fe33587010dc6179a0bcc4ab00a608bc3f8916523ce21e405586a5002600543068f1d152d05de2e785e1071e0df432786830d6247143804075835a069c0a5811d024a239403581a90ee61dbc3538b0d0caa195c576807500aa349204dc1ad034e052c08e812511ca01ac2e781a906fa09dc138827f15322aa435386570136056e3418734813706b40d3814b023a0494472827f0d4e01ac0d482771532196457680550cae1b2c391809b0f6236520aac1a702960474092831112b606740d483850bae05542d885170a46148458086c115d20ad41ff8a0706fe0ce438485cd21e105560d3814b023a04944ad806b0c7a06a40aa82d305c22b243608707140e056c36590f90e4643c428f88a31132454c0bb859116021b7c3c94177835a069c0a5811d024a23940ce886109561d5c35386c90cdd056e1c285d702af1ca42e64155835a069c0a5811d024a2394188895b00d618f42ee819d035217843b1837f10220dd43f387ef0fa2229488f91ad0dae2ba40ad817f02aa05dc1c890f90ada055c2b48a6f021e2bec32a801307421a9c206860d0e5505de0a5811d024a069c54b8ae9035a2394188806b0c7a17841c785af02ee1a84353862d0d6205e4365873d01361a0434187b315e105e60d681a70296047409288e50622256c035863d0352195c32a8a9915da014c11883a721d610ca0bbc5af00f6069c0a5811d024a06b4472806b0c7a173c0d485e106fa19ac2348af1092a125c20783c707922c042c88a070d3a1c9c32d8aed00aa10c20aac19d023a0c44408815b06fe22943b187d10f0606b40d3814b024a2394035863d0b9e06a41be8155014e16bc0298055153229bc32f86590d961a9c39e85970e12026c335869c82b706b40d3814b023a0494472831100d618f40d484a5095629bc35386591532014c68941558ec60e443c1815b014d04760d589c106ce1b04291877106ca05540d68903034e2b6c0a5819d023a32f413f84ab02ee05e40ba8341067a433c5f886bb0026005400b8b491956451478e411d834e2b6c0a5806b0b9e06a42f0838f06fa04741a28341140e2fc434186b1063f1c040acc5f9227d04760d589c106ce1b04291877106ca0c7c0aa81ad120601ac31e819d035217841c785b70c1a1ac40ac837f023a22945da80531b1e01d432a86cb0ade1cfa0acc1ab13820d9c36085230ee20c7c0aa81ad1206069c56d814b00d618f40ce81a904ee09c45da8bf102b2196434186cb1962281c2b7873f094a166460245b78ee218f440d86fd1982224c32b837f04ee2ed21b3c365063e05540d68903035627040a5806b0c7a17741c5819d10a634bc381860d0e5632f43bc8629169200f400a8d5e86cb06ac4e082e10d820b4c35d806b0bba1b7218fc1ab138201ac2ee831f05a6) (ReplayFast.packedGroup 6 0x91213dc3591e3509c630483d483f714a468e41c1897e33f20dcc2f519f105fe1a68ec482f717cc5c440678afa019a0bcc5830c7505de1f0839c82eb07940f381fd03f63b7a0aec2f10235056e25980bc82af119c1258b4482970dec1c482c4826713c41e1413190e61f5a096c6070586079a095c38107064342093c5cd0ba21c0a092c5750b99047648c80bc8157179421a83b5095e107a052c71d0b3e1a72041d13f0e0901d617086fa80d7173c0d381a906fa01ac31e814b00ea020c09581310156281c08e80a50b5e16cc2c489f9024a2814189873d11421f4439a81a9035a069c469866b0d02165c5004125834e06a40a580ab140e01d40418131025601ac08e80a50b1227e42c389fd024a179c32e8220824b173c1be86870dc21c0208ec3850bae1c242e682f8814b069c0d4814b0156281c0998075010604ac0d58131124e148c0d688d30ee201ac31e85cf033a0df408e835b066a0cdc4f889ed024a0294502873d11462184255815b1401029603581330ee2052c03a8083025604c40d381ab0352249c291811d06b602ac503833513e20cdc4f68125014a1fcc1af81ad11a618f42e7819d06fa049c4fb812d1532195c32e8a0102fe0aba096c057045d049e32f8220824b069c0d485610abe28144fb81250d12196a092c5cf06fa1c04371865a823b069c0d4814b0156281c0998075010604ac0d58131124e0b8429181ad11a61dc4035863d0bba173c0ce85e106fa0474441812515320c3c13b80a50b7215842af855d140a27dc4fd865514021cac350860d0c1e19ac4fa87010742196c3028402814b229431e81a7033a06a42e2873d014a2812092c1a9035a069c469819d024a171425284ab13ee19645004125834e06a4093411d8266052c03a80830256069c0d581a90262249c17081ad11a61dc4035819d024a2a6408e81278ac2157c502865f13ed04760a581a9034e01d40418131033a04cc3b8812b035a234c0d5892705c2049454c80ab140e148c035863d0b9e0e2c1c7837d023a2814052876b0fa2195c32e8a0104fe0abc372815d072219ac30689e9061a1c044f781b90bce181c1074125861e09dc1bf411d8266052c03a80830256069c0d581a90262249c1708523035a234c3b8806b0c7a0674189873d06fe228c13f827710c2280454c84a50cb227da055c133029601d4041812b034e06ac0d48131124e0b8429181ad11a61dc4035863d033a1c5c2c5833b015628142b083130e7a228c452886106fe1294255827713ee280432c8a988157020c19d80750b161c5c099814b0256069c0d581a90262249c17081ad11a61dc4035863d0bba06742f080ab0abe15744fb89fb0caa197c5008a9904fe0c3c395837f0c1a183c45989f50eb21d5c1d0866d0d9e100c4fc83c713f902ae035814b00ea020c0958131014a0cec2c587170266069c0d581a9124e148c3b8819d0eca454c63c40a5835206b40d388d3094a12ac4fb86551401026e08784e322ba1eaa041c1ad035201d40a5811d024e23541b180a50abe157452a8083002a02ac506408380d6052c03a80a50ac2289408e81270352157c52883850bae17342ae8a55035a235404d8a5b026618f4096807b010602145138a53024a1ca2055c1a914a206b446a801701564514527412d835a06a446a84ab04fe17742eb80a923ce22043a1860f09d20e8452740ab835a06a446a85dd0bc2004c00b913b149d02960d681a900ea052c08e812711aa026c52d84ab04fe1634099836305c2148c3b8806b0c7a17741c5819d0bc20e3c0bc86e50b8a2834306860f192a293c0558013014902ae09680a8813706b40d480750296047409388d50b1a04cc1b182e10a461dc4035863d0b9e069c0ce837d02f6026c50681570b8a1dac4308c950fde228c0bb8a1904ee02ac528865502ea289451087090e1a0e4450383410d3a1a0c513417782f606a431e838b070a195c512880f22f628ba055c1ad035223542ee85e104ee015c05584330026005c1cb8a4f0c5a10320bac17b0c7a06a432c865514421cf4512415780ea052c08e81270352026c50681ad11aa04cc1b182e10ee201ac0d384a5093e12a45288a53149e19643168a1902ee09dc50383450382055a04dc06b029601d4093817b035a06a446a858d02660d8c17085230ee2173c0d3819d06fa05e4252849f14a2294c32a8a2502ea1c24386809a82eb049c0d481ad11aa06741b1858d02f605e42528a510caa289432c8a21002a09ec31e81570e7a05d444f87ad021905ee0d485610abe289432a8a5082f3005413d812d0b8a32540544157835a06a446a863d033a16e42528a510cb219545108a2506fe229439e411d8266052c03a836305c201ac2ee81ad034e06a42eb88df13e60474547801502f2281c0ab81c1094a12ac5698add0cb2195454c87230636014c6ca8817089613a456b4179834e047454781ad11be04cc03a814b00d6173c1be8179094a12ac3978ad315ba1a7432a872682f30d8c0d381ad11be005413d81a913e6158c17085230ee218f42e7819d06fa14ec44185c50b122b540ae8add02ee1a0418f415d8c221d0a08ec1a7035a237c0a5806b035217841c7811d100209dc1388a991542196456984a502ae057434186b0823b01d40d381a913e6158c0d688df0266052c1b182e10a461dc4035863d033a0474503858b02f2)) (q (ReplayFast.packedGroup 6 0x27c326440989b60314000829f108206dc06b8101044a054410f806f1706023404884230aa2131c262840918b6318c3448c5f200506167e88f291fae0f7470b81eb0ac206122dbc0c708d218b42128201077601ec2db804510cf1adc8144201877641448128201008a1e047ad83dd1125027e04f8151044a01ba100c3bb0402011430f446990ce241406380450d6e1ad48148469204d267e0228fcc92b7031c0229016920b0eec30f895b0f791cbe06280c70bca1cbc12d890506fa0e2c0f384690591219e063886710c6256e1dd861f0f22121c13080650131219e06383bb043e098430f8863808a40921b1c725050a08ec00082690ea60d8c433832905511b9600085e9088a2fac12187b1181235cc372462d8776108420f879110c6152403d862c91230f74448492589d61322488c3db10622094483c3c119b62012482c72f04b618ec1be8d2c9207000422184210aee01da473c1ed0f9e1f6c29ec1b30a7a315a397c5e50e5e096c472c1e705ca078a40ec81d08452386056803491bf0afc0f348db8bca3ae246cc1ed112923566d2889d8bca09646ea879891270e6c40f87d520e206140f5853f844a14fa448cbd51c2d22261ed8f42910f07a401a481d994a0984699809c8f2b412c0f7903a8f23187c3c08795103a221c444841f08b2108400080c5098a218c04f80910f220f641ef83b3210d1e462f283c1104e1e24873801f003a1e440f481f303c63f6c0818ff8911317ac84685eb1a6e1adc8484887a0a234dc43cc6b720a9207620f8487103a11d443180af0d623d6c15584211e7a207443c488383da306a43ccf4f1eb23d547948d370bde0a7c32d8f5f1eae1cb434d8c6c903b17ac7a74795883e116443c888307ba0f04413878921ce1e4420f845907ba0f04413881d0f121794431809f0122007c0f481e31fae1e5483848839eb634dc440c6b71ebd21e679e83dd083e116438a905109b63f42425c10310951f961e08d6911291e4600081eb110a1f9400f47378e6e192a09ec0010842107c43184b3017e22241c1813d0f21218e000886300db01cc038832b00d91e06063878090c70004210813d00e11e0630f80e7815a1e0407387cd0c4e06ac4318423090a2a8c219486388322032383c913087e10842ce80010e0d206e00090e10e7d187e7e186b50d6e3f1c30f8fc48e0f150c2628707072a0ff451440e7815a1e043e686270356039c0898097090a10ca313c0010c4d1e0605680010842206c69540d581aa1e0460d479587ba36ea295c52b02310e8e3ca85c70b961724695815d0746100c2f4844c82bb02b4000815c90bb0f741e0485387be2fec3f9484b87ba3bd23b8c7710b56065c1a5809304450576109815d00711dc6056809504c221143b88d2a908b171c2e9849090830a7c26d80d5107b3bcc1cf48378f0600d239dc1f30fe61cec60d483599122082098c6790262315a419c10312ed206e2bb8070901b02b43ca85a1012d1eee34d87ba900317943ae8eb50f811fce1ef81f31c251f96112809f00e51f3621f84450be90e9e000829f074d1ef6130821e8403369410047bb884210943d9c39f103e2084438877b0cea236c3234795815a437c04b879386aa065a3c7c2430185080612c820080db05b4036878e8f2305b4031878f8aee10823c1c117023614d401c477980de01cc2c0816c8ee710cc1ca8471083d1dc6256844c8eaf11f4219475380de218c03b474580020fdc01d474387c207cc653473f835206b4037473b8f1a1f3a194c32906430c841104365833e0d9239bc77b0f95080e2f282028e6b088439a86f7089a01da39ac2210dee01dc25c806e8e5f179431d825b06ce079c111872b868e0ab2219c43908651c6e23e850111c11c1e21c841f096601c469180728df7131c27d842108861b5a36fc5e50dbd1bde192816c8dbb1c6c36e46e58cce01dc1938e448dbf13e478a84cc8dbb0c9c2e646d78846290c6a646cb8b8e172427446c18ba6176427446bb8eba1c7a347c5e50d1e193c38f46a798462abc06e899e8d4316840ca469f8d3e2ae406d89a88d3f038406f894c8d13269c06e8ab68cdf133433784d08d030a1405f460f8c1e3f0a337c57109d1197627c83f304e1196e2ba84088c77096c702462d8966125a30fc4690b6d08062f28223043e078c0f38201069e36f2307c29f1f4d080e3ae86ea83cb12a41fb82af040611c40f181e5170607ec31c45b988fe108c64e841e8b6f0ffc2a88423148616a424b45b1a2ce08ba2d7c5710af210822cbc52f0da116361ed83c28b131e3c435456388e610e420f4561903e08943ea853f843e09240e8453d844a3a5a29dc5511a6e148e44e84228a3f15c41ca44aba24e08fc7688d3a89530fdc1ea449f9f76109c7df446f83da0f6c65344698eba0ffa230c3dd03d6329a11fc23f1bdd10ce221839487ff154469b80fd088623d21d3c0d7036e0544112807686cf08d412a821e86cb1db46574189834606220edc1ad03b50d8e11d8e3c86bf1db441940298bf600a2176c1ff05d90d661a48e9286af0fa46f04341887a20f212bc2571b6d0ce66ec913284a309446d94213800a32a203ac52300e90846109838904210cd61fd87cc863f0b9c68243119c1639d217dc1a71b850be62b7880c85c30bcc3bc40a5869a0292161c3511ba10ae61958d80855f17ec86c42458be2) (ReplayFast.packedGroup 6 0x1f2c2a785470ee520766528261091a050404e47cb88461d5c21047b988fe16e42f08dab1e091dee24081871d3d13fe23f85b9083e175c2f081a9035a1c9422b43a3891a32940df8261013a0d2c6e44353890e20720dec6ef06a638d20a8c4ff07a9035e55284811d35007600e8150809f17442ec844d1a55007600e81bd009e17cc06b9084837b0e8c024877b0746036402785ed0be2110c1d384db07b61c5435a86b708b6031c8139029037a408a3bdc845074700747f087710242036402785ed0776428485383db09b60e740208715103e3e6422c87d5008a3eec11d83a311aa087c7a99069049211be0f781d0809f1dec0278150845308a403a404f809e1ee423780c700921f2a237c7b9009e211444983db107a136c14f871508de117446dc0490829224e44985e900920e9a449c0c710970124810484580921f323e5d0190bde40823dcc04f0f7200743b8812101b20eec85185ef214e42147f0829f07b6136c425871500823d4c22c8f99008a0e8c7dd47b9803a428c2f490a08f4303147fa404f809e1dee00e90490e5f031c394c0492021013e02781508de3031480044ab8de237c4374425f815a437c04a82230b560d2c0cb404f84be012402785eb04be1ca400e90a10d6e42ac42b801d1fc2036446a906903da239c60d80410f1a1f247cc87f30faa3d4c62b824904460c142554729803a192e02490a684bf036402785eb0c7a00741dd80010ee21f3422183a70d6e1ad40638e212052409c02388931f5a1cbc3c681ed0fe6010c60d8f3110361f2c056823f04be0e8c3bd87791caa211411287290c951056063872e874f031c80f404f809e05460a882298092058e06380c51fe5054600e8075818a3ffa027c04f00ea035e0638049203101d6027804911b6013c213863d0bea183400e80010f9a0a7c26d88410556436c080881f104a010c41487a12206206c06b81b7074e0544112822900de12e4226855b0af215cc2bf8163147a31743dc8c5f082a45a431181d900ea3182098c69b0261236e027883d8092110a3e6c0c71f99110e0639024809f007484287cd107a048406c863d003a3f8414f84db0886212c7cc8f53009e215e0228fba907b00743b847cd803a429a3b8c0c7203912ae063801d07760e8c05689050129097e2f585e500021d7412f8367060a12ac26388f50e3e174c224858322f201dc10c86908e531094695425f84460884140875d04be1ca426384aa837b00741dd81bd0eba1dc447a84c71a76449c17482c504be452a3b8c5ed0bca171c2e988db1db2293424940c3884a030a350c6a1225e09ec394465b9c5a1de2221c42d107a43ba027c01d07761dc41d1401d803a013c063865b08861f3402090110be6406232dc65b00823e142f88f9c8cb740442f8902088870e5c027801d0c7a215c0208f851ee217b47cd8fa107b6136c38a84590846107c2a18551098a196c22b84431f49215e31e8397018e013c00e90111f9a17b480f902507b6136c38a84590846107c2a18551098a196c22b9029088712d42214707818a401a027c707018a013c06380411fe51c1e027801d0df703147ba404f8e0e007406c804f124a031c4f688570bde01040d78fcd20421bec3e4803f0faa1cbc4838fac90af031c02788570e0d27b606388210e0d249649285eb1383031c020901e924b031c42bc04120311c1e02780d9035e0074063881b10ae3e542f78fa11ee201147b4870703da306c3e487d5120f315c124821f1c0a3404123809501320dec482c5ab032d215e7ca85eb1f350efe22c83be809f215c35b8925120a444c3cf8823120e013c7f64925803a00047b88fa509b60a7c4258d370aa23c8c2128423108233bc22c810103d21c541ec803a90af007442b8fa0920f34dc2a8842508460e7c22c84d3124a0f12482c0410f9e031c7e686fb204217a480f803f1125013e14f84db01ae013c1cf48a5884a34da449c8e70e5d215e06388218082409240dc0c71ef120363ae87288f9b3e142f98f948f2341342f9908883e307b40f88c568f03325c1838bfd0aae39ac19687268eef16040b5475f9f862354838472fa02e23547d647079f1223547b446fb845606da326c169064a0cac110462d806e00ec147815a837b17940de461f8be2155c64b8307084208e489a4181994a098424381808b6f0a348bc41bd84b6087c0de81e28ac3469c45244698eba096c42b401d803a17cc2f585ef087e206c234807b018e1c1c09e446987761f343c844438e5a335a204c80d084506168898823120d0076063801d030a027c80c8201808a3eda0c2c2ab003a031c06283bb208a40647fd8fdd211a39fc14f80450c3e1e0446a8f4f20ca07ac60d86b70d6a1f24848908f0faa0ffc2a8875f0df6074c7608ae5032e1a7a00ec01d013e0eec30f823b1206031c77686f7043e339404f83630e5e000403b842504921cfc06285e501a6256c0c284db073e207c02287d51fe607440ea888d03d20ac481381c30df61bbc19482ef05510616063899e81a7031c431409f8476087c48180c71dda1bdc392828519ca17b400088d5015a0244211855106120e0419482150385007606386e50bea11a431684390886109415580c70dca03141dd8001040216dc30f878111aa061426d839f103e208441287770ef61e848818409209a3fd479e83dd1096040c35f801d01a6))))) (q (q (q (ReplayFast.packedGroup 6 0x28ee24083d6905745d441583c0945f198433d871e830b0f6c0c288e6942739946d581ff183a08cc5094a29a226239a403c80705f9098e160826303cd284e12b82ac90e318ec12d86030446079c1a383088a7b443c29e480b808e00fc7cc475784820bfc1104745864e198a397c243088a19921fbc3f507a108262148f8e81d70fdc254820901d61d12378c09f072e0004175823d0bae178439f8df2888708f46fe42eb800208f4175436388523dda027c443009e0d8c2fd80c70de21d5c35c880b056e21c4859902903da074c3ed88230e5e01147e348718de21d5c221804f06c6202c15b80c70bf615444388423103e12043ea81d303da240e7de88d9808a407a405c5fb0c0a1824300906f20d62364443475786c617ec3028601009e42c485e869b0eae240a378c0c506c617ec3028601009e202c37890090d361ae43ab900a91b31a6c3ab415da35e06ca027c4430c7a0e5c0ae8a1306c6180430285fb0ee201d485290a921420adc0f681d30fa61dd4022804111b23eec7cc83d907c2013c7a94a1382ba0d8c304906882bb0314063844314520d8c30086050bf601240ae4735a0121ad4383415d884e18f41cb800102c63f3481383a71caa0adc0f687371426074c112822b1e621f6c40d88230e6a0e6c02385d107b2057440e4a2986c618245144a2b8e021c7a514c0c7144f238480b47378e6e06ca512c225144309240f84a1387c2284c42c48e1809241a229ec1ed0a7921c62a88d370846109443848af800223820dec1bd0dd11fae45787eb0499287e184806a94330f840f781771427388c70943f784120fdc3a281b90c6d283681486b72049110e22183630c0a17ec85886b5215d281e7e386b71f8527fe1a6870093db15fc22b40e784b20ce206ac0d501cd21c61cf83cd165121162d784c88e5f12045528423084a131c1cd83d907a1110e221809f0e5e179c3008fe68e5f110c397869b06c618147f586b90eae3fb2394cfed0d723faa221c72f06c6180430288710c0a031430482cb0c02031c306863d013e1a6c3ab8887108a240c35c900b056e3a8481484431d9e19343948fa48eaf34dc212875692b7240c483c6b50d72430a481d0c50d6e4302422d0530f671ae482a47578aa2108c22c83cd0992134c3d9472f8e5e21147f0472f813e1d5c39780490086206c0638e211d9d013e06280c7009d236e35c900a913b3f1435c8fc6910f41d435c907290e342f435a90ba90971ae4814483da17a1ae485f472f8e5e1d5e04f904906c6180430486050ee2183431e80c500ea429483490a905961a6c15b8e8702423b3c221864d1f321ca60a98a4a8dcb42a433bc6b5214d13fe85586b7214d110e356823307470a1c10f4363813e179a06bc6050bcd027e00e80d7013e07960628ffc81af027c0b180c501ad03ce787889481af027c0248fff112601147d440d5891a09840df80f30139027e04f80d7003a01240f2409f803a035c0f280d50082424c7cb8045013e3ee206ac01d01ae035482340d786c6035c06380d50e510d8e37280d7818e17c406b884b01ae17c406390a32042224c0228fbe81af0d8c06b804711b50d8e1d1884506c50e8e1b18043008e01242f685f1018e03642f29025103a206c26d83a30476436c72a9023043e207c12487d510e219dc44681d50e9a409c1588e1e86c7031c1b18fcd008a1d5a1b1c3630886429c44980451f850d8e2f685f1018e0e5c26d883d203e1dc427f902306c6219a41ec5f101b20e5c41e84ff01ce215a41ec4db0bda1adc35a80450082221c449883d1f79221e06385e500023e6485590a91f7608ec11f8507043e1de404883d6907b224c7e383631f8120760638fac8f771ad485447b98a0e1ad4829475fa0e2197635a90728c971ad47e245f58d6e427a1b1c551084611643dd40d786c617d432580d720d1192e00e90668beb256c1b1c5f5103a0d8c3af88d50cba192a1b1c5ed072e01ec01f8045018e407440d8e210f720ce411d8eed19ca240c37b8362903b17d4372c0d5018e412441e90108beb00740f284159d06227409ec0451f71039e40e83a281ab0364069813d0242039c20a86e5120e0a7c26d8041009227b44ff88931f3217d406a8f528beb06bc1cb8001015a221c21280731a56090c2e885f507ee05724ffc5e51f763a7c35a86b708fa11c47e28fc70a0e39ba483c41501ce04f402487568dcb04f402486e481870894061488789b60a7c000884119de040444347579f4e224c7f046e5882a039c069864b112619766d486b50d6e3f144ff8fc68c973eec8348e8711391056022813c81cf04f409080d3035e007413e8fdf09b601047cb804500923ee484988d501ce419c7a880d583d6040c06a413d81a606bc06c801d0bca1f3414f84db0556079409e81cd018e105428384c3204e0b2c15b8c20882b0f541ec8ca703d607b479884a9074d04f60d78397018e388480b801d03ca179420a88d5067200fc023825b10361dc43728e9f0bea197409e41e5818e406a09ec75703ca04f2069c44301a6241c7e188930c9528161f08e128b7316e423f807d084527fe28389fc8917122c23c839493fb17941eb8b0708fa39ba4fcc0411ed527ce78788d893e3040c42049ed800235e4492cd8b0e7d241e00e909a912717943bd404f809e057241ec5e50ef601147d840d78bca398c06b8fb28f97) (q (ReplayFast.packedGroup 6 0x66407885cb023903a60468351026e0c940c9819901e2171c67b800280c318f401185bb06e20db41b481a3034206740d28013116a22ec09b83250bc61cac17482e5117a233c45c81b1045a1fb43f38393114207e4407861111a223342c1865519ee01cc0b7405b834606840d2828504a622d409b81990b8e1bda016c023034606940cf88b7005a016c07480610c7a068c01181a1033e249c19281a5116e06742f1872b05d20b944a6895f128e052c4a48219047a252c0bc81c30c1a185430881ed12a2257425e8e7b0cae213416a8e768387068c0cf895f129a18f42e085bb06da070c4b082d5101e465c37e41c3834606840cf89270b0605bc5fe85cc82f3068c0cf895f129a18f42e185bb06e20db4009817903f21f7c1c9889b10f6203c13989610cae25720bcc1a3033e257c308895d0cae0b5472d414b834606840cf8927064a069445b85bb06e20db41b48013036208b43f687e7072622840fc880f0c2a25844a88583004e04ec0b740618c7a068c01181a1033e249c19281a5116e170c2dd837106d2067402580ad016e018c03085e30e56254c4a482e5129a091411789470fe206c44218da1008e10c202dc1a3004606840cf8927005a0c940ed81a3004606840cf8927005a0c944b0805b02963a3c4a9414b804600b40cf81a312c2016c0d08927064a069445b819d029625241458a5b0bc61cac10382e905aa17cc77f8d8d085a3ada0a5c023005a067c0d189610342249c19281a5116e06741128645043e0a142f1872b05d20b5477f405b834606840cf8927064a069445b819d00b602dc03180610bc61cac4a9894905ca25340e18645128e06c472b411b8c823c1a016c023033e068c08d81a1124e052c0bc8961129e0d3c0d288b7033a00b417482e305aa1c4478b414b8236008c1a781a5033e068c45b81a1124e0674110802d0656018452d82e905c6081c0ed81a3033e068449382d50e4e363471280430c3e3b8208dc11b034a008c0cf81a3116e06740d08927069e088c142894f0b8216ec1b683690c7a1ec4110802d05d20b8c172895f128e052c384831f12c20b54399860d0c2a18444a8895d004e1a0c781414b833e068c4a6895f0342249c2e085bb06da052c4b082d5101e227c8b486fd05b61844364895d0d06177a0a5c32b14b1046e0d28023033e068c45b819d0342249c1a7894f12c6052c3d88221005a0cac17482e305ca257c4a68947097e29640cf81a305d20b8c08d44bf834606840cf8927065618f44a785bb06d20d84384831f12c21c8c4078e2511320484403431f834606840cf8927065618f42e1837106d20d842c1865702de257409086110d4a1f4417e414b8346067c0118963033a068449381a5116e0d3c4a78221005a0cac17482e302961c840edc5830e09052e0d181a1033e249c0bc811b92c20b543878f1681db18fc3898f0681d30a2c68f402d84460884142832b0559008e173802306a20c7c07685c903360b1413182c880470b9c0168531023603a4011800281df12fc5284033877a3b0a011c02300ce15f467b8325044100b6077802d005f0004266402d834206940cf802d11c627ec01782e7000603a408d85d10bb205ac0b8813b06ee0e0c195821b058a096405e402f833e00b40d288e3034227ec17380b700c2178c110402d81de1334077814b0a6a00bc0ed82e7034206940cf80e902361744019802d1032234c37b816d0656086a019c11b0bb217440dc81a1033e1e0c63d82ab00661b343218a028d9b174437b80610441190e0d0819f1aa227bc4fb86c507323ada019c1a1033e190c0328a0313d227bc4f586c50362396a017c2e7076e00bc019878301d2000a0a5c0ef0296076e06384cc829714d40d081a5033e1b3437c88d31aa200b401789e90296000c05a80e90372280c30a81db1dc618e431b87759d9a0b2a0edcead1dde136c6f2414b834a067c0d086f911a600b4173877501d2046c2ec80bd050a052c0ed81e28eeb03bc26646f981de0b9c0b585d10aee046c07484ca8d9b0edc1dc83d90eee354229ac0ef099a179407782e701d2007408d853507aa3a02102c233040a071a321c0631d1e05ac3ab84568c3b03c4001451b86560ab4144828b00690b560d1819f1aea2532011c1a3034206940cf89270046234a13cc1a3034224f44a1870d128901460f683db17ae35b432183c10e2a209c41890e70eea443c0da861d03a60c5416a851b0d8a014413c888f0d9a1be213cc2790fce08ba321cbd70c8635b2395c2e30e55297e5ab81ef231a281206ac0d500051a9e2fd85e68d3f1a7c3534a5d83d630640da4a4d8b5e2932404c5ff0d251f463e8880894b70a2c0308246920b0254482809894af0c3452b47878f0e22ca52cc5830b99295e16b838694ab16ac047819494a71fec4594a51852602f23c4c78903d643b40104a4f9a7644ac89382e90bd61c0a291c5230841293629286d6910b22141db4a4b948646242114a499bf210ec26b8422910b0ee46fc84ce907f0edc1da85251ce51e0621f83b4867b07ac29f888483130cf40c4435f8b220d7a30fc61f0f0103ae2fd80ea85db0e2417647478e8e20fa175c5f105d529060048d84895317ec25443119b4a0c4246fc005015a00e2053d1e7014d039e6d280e682ef1f1c0bb42638c0e09646d288df04c528f60f6815c84c7328c12c82631b95) (ReplayFast.packedGroup 6 0x17e413981c30bce09e4130875d0406188c3484279871606348e6838f035a069c6cd820d0bf244fc12285e10bae1abc31c82b500fa23d2139c1ad034e366c015838b06fa0b12122c5dd0bc2102c40a8404840f0f7c1ee8e8d102a39fa0c6cd491d0606b40d38d9b005617742e78511040e1f6c0c682450332398a122c18d035a069c6cd838b06fa00ac1668e9d035a06ac27888fd136e398c00a81d2831b00ac0c64207835a069c88982071b2e0f12103c1dd09e23a720eec02b1bfd051e0158df509e238da03fc1ad035235ac3928dce805703140a3802b1cfe01f40fc8421075a000a015c02b1a9201fc741814707ba07e4269839d103e20a403e8423077e1342015c07f028e06b40d3802b1b36362c10f825b0b9e178424b81dd084500ae0d681ab005600f41ec81a7018a03e427580f70562362c10f82491cc6143c74187dd03a900ae0d581a7018a03e427580f70562051c00180051b16087c124838b06fa00ac0eb82071cc6143c16385f91d0605846688b4483bb03140d581a701f203dc0a3838b070a0df42a985510a160c240ee82c6828f3a1c0a3807f0483173c0d681a70bc2020404a8261092103c612080f11ce109060f581ef1ca502160d681a7010904a62ee85e10776101409441dd9b560e141c780030446088400281d703ba091c89f84e0845f17741c585e1071e102c10a90e2843710f428a4207871606b41c781ab0f6d07e603e84ce83b7141c89841c3834e06ac0e189af12a203844e441c3838631dc06e8ac48387037c06d8ae68343173c2f08493034e056c4648c8701b62bba0cfce9d0d6a3a620cec9b9136e1b3c4de4199856e3a720adc1991d7e056c765419988ba119c76e408597d223c40428a9e832706b40d3848d012d063670886b51c2905e60b98169834e16f4563415b88b6118c6d7414b835600dc8a28034828b36fc26d8d988283378c0248dcc826b06dc26d877c823b369c01f8d76823717842eb83e7089903c60f981ef1c8103b600d88c681d33a6435b8ea0817b160c0b840b78afa1bda051c6ff1a36018629784cc80b7100c205800909d900ce292857b072900b62f286608047008c0d181a1034a00b4019805b116a03a403080ad016d018607480a30342068c0d2802300b622d4019802d06a2371c49d80ed033617540018009000e009c49a80f1017a12e42598937083e24e41e8806081e306840d181a5116a051417f8b8101e23b2410f40f18342068c49a893b1272108c1e883bd08a235f47638ebd085624da076c1a30342171c2d085ad0b56053449c8423060e0bfc2ed82791b8a3b9c231845d1e22464476940e98146048402d8033005a0d4401185bb06d20d842da81a3034205040788143126624f4074827b128a1c5c2a082fc817b02f43a48285043503a60d181a1028624f40a08933034a22d4046808f016602d40c68ca517fa24e4357869d127e251433687171e21028e0d081a3034a008c02d88b5006600b41a885c306e20d842da80a301d203c452a8193032e24e403d808d0b4216b4496893d0846251433984d9049a24dc3fc84110fee11b2074c02d0342068c0d2802300b622d40198351016e3bac0cc80ef023a25142d5893f05160a1400189390cda24ac34a80071df6361c1158e58816f06840d181a5116a023422f8d0080c30ef46be8ec708563af202dc02d06a2016c03080e901e202dc00180ed02d20234192822281d30d440c98197015a02342e38b8d044502de016806100b6028e05680b702390186016805b026e088c0468dc7027204d4268405b805a016c030802d01ea0b0c05180010c6615f426540a38046068c0d2802d06a2016c07a88cb01d222ec019819d006a000c17280f1032e172c2d685ab013223b41298261064a37bc19786af11a2028c08d88cc81eb0d4409c85a10aee065c319861c81d300b41a8805b01d203c4001806101db06642e3863281d3064c030c1370441016e01683510046067402d800500c1016e019802d06a2008c0ce805b00c300d4172851a80b7068c0d2832b1c5e232c0038cf71cd6091c0b482b90b062ff414681371186234446680ed117d00ce01683510046067402d87b1044608841408241055a0ba417182e5006601840748e2f0346069446588cf117a0ae40b888c30842171c2be819b118e024c36288c508223b82074c023005a0d4402d87b1044608841208281033a0ab417282e90066018471780f101ea00d403384ca80c302343a485d302e100ce14081a30342069445a808d097a00ca02dc02d0046068c0d081a500b6090c0748061116903a609b864c80c300b41a8805b046e067412082ad05ca0ba4395823d0432008c1b883610b6a068c0d0892d125e250449480610586047403d808f127203a400180f1032e0c242d68709128a19cc3f5875881d306840d189391276170c2e0836d0026009c49a83d10c2a0ef46ee83e51c9a0a7c3fa87e080c306840d1802d06a2016c11b819d04820ab4172802312520ba44a082430282000c01389350c2a00cc0c580b51d1617a431c86370bfa1dd2019c1a10346250449489350c2a371c077815b127618e449c83d10065016e31e802d06a2008c1b8836d06d2068c0d0819d0026087c02d8061011a03a4495811d02821d5c39582ad125e0ba41728941125206c411687ed072607e430a8935004e000a08ec3510326))) (q (q (ReplayFast.packedGroup 6 0x2104719408380de03a473f8d8b084a077402080450236052c040873f00aa020c0948d35020621046df412980fa01ac1c2837d0251052e03e814180d60e141be814082370114020811a82831f0c094c01f0611046e0378e7f1b1635ac6cc80810e7e061c69c81291bbd01be03e806f0282046c03e806f029639fc2eb85e101d2113c02a85dd1d3213a421281dd034e06ac26d81031082276c4ab812f1c35052e69f80491a9d046e07485d70bc20204227406f81d217742e781ad034e06a42f085d7089e046c0b3800100dd05160d681a900e103a60748d370289021604280e8828b03a40d381a9153a3884074801f008a04760248db081e301f403540839b46350c0c381291c9d01fe063807e81030014492407f834e06a46c84055835206b4392405380fe015402985dd0bc2179c2f9840d000e020a03fce63005637fc1c5838f041e00ac1be82c5010a01fc2838080810b069c0d48a9c81030e2c1c7820f00560df416285dd0e0601543778b2700ff06642ee838b0e06069c04080851d1a01fc7104085834e398470d8e530dea05cc5654081834e3bc472e8e3300ff07b40b98a8c80f306b40d48385071e17bc0fb824680ab014c00f802b07160e3c1be86090c0218141e483cb058a09a45fe8da91bfe398c71081ad034e06640bc8173010a021c46e405380aa014c2fd83d480ab00ac1c5837d235203c403e85cf0bba0e2c02985fb0dce179c2f685e90bae0df447a870107a60e2c1c7868d0c6a087c31c84f522c5014e029827106fa00ac1c591a900a6173c2f08d61003e357424a80551b5201147104053835a06ac029803d1a9200ac03c808100fe01f4022806b060e37d2078c605012b141c1ea407f80a603c401585dd07160df4162807f1cc6066430287030a0e1bba03fc1ad035601fa040c01f1b5101fe87188e9002e25aa03cc1ad03521c940d58053007a007c01581a70bc2175c1c78079000602042f9817b038e08f48bc845300aa047403f8d3d1a6a354c6988d391a7e05cc0a98a0113d2184c4fa407f835a06a4392802b035601fc6ce8db51ace36646cf81ef0206054c494407f835a06a439281af005600fc6b78d7f00fe35c40f7810302e644da040c053010200fc6d6809f009e071c11e8db8810306b40d487251af6027c02781c7047a360a03cc1ad0356014c01e801f00560e2c1c2838f06fa003c0408d3d1bf62d0c70080791b3902062ee85d7001e13a40d681a90e4a06ac01e8081012a351c7388dd31aee369c73c83e10142136c4864095835a06ac01e80951a6a36d46cc8145143102562ee85d7001e13a40d681a90e4a06ac01e809500f235fc6f38ef10142040c26d88c6812b06b40d48725007e34c203cc1ad07c207bc03c80a111d502060d681ab1a9636b47578e691af6376c05081ef020622e2029c38b035a0e3c0d587b50429007e1c581ad034e0e3c0d58d9b003e0204029814b012a0f243db40958bc21774029801f035a06ac0d38d9b07160e3c270820f000e00dc20183d90482025413082490102116469b843d1d063a3474a882b1d21052e029801f035a069c6cd838b035217842eb838f0bce052c2708241041e34dc39287510be6115a0a5c5e7034e014c00f8081035a366c2ee838b071e06ac52080830002001c107803d078e19ba041c003013e39fa029c01f00a6090401585dd0b9e020c0a585f900021444703414b835a052a041c01f00a609040d681ab1a6e179c0b0862712310156183855700d5014e00f84a90a0e067a00fc1ad034e366c6a48053030e007c7318e870bf6067c1c583850bc2175c1c78815239a44fc041844d041a390c74c8e7f054e3a440f58427165e1afc5b3401f835a069c6cd8e63035a069c6cd8d4900a6061c0c98095012e116400f82491d1a3a1c72181f1044a012464b8e20803f17841c786b1071608540d681a90bae1c940af805508a6062400f83d902f63a341f08eab008635ea0c4cd77008639b202ac1ad03521c942f085d7047a17c433281c7001e113a00fc1ad03521c94124801f1dae010c6bf401f835a06a439285e1071e1ac40f781d10fb61f5c3c688731c26007c8ba8edd0086362200fc1ad03521c942ee85e10bae0624206844f141e2d3c00f80791af6360c3788002803f015400f4189801e17cc0e3823d1bd5057e0158e03008635ba029cd49035a069c6cd802b071606a41c285e1071e0df4741818d048a070c6fd815f042a2d0c13d83df03de383435888eb141e2d6434d8e09031237dc392823d1ade014c58941899a923a0c1c7837d071600ac1c281c302be2d0c1ef81ad031a09140d38d9b042a37ec0f788eb0bc209ec3588b5904fe06ac4b68a911c1a34a403d88e722260b141e183c1045e164c338818914ba0c540f8415f805606b40d38d9b038637ec694818d048a3a0c6a4807b07160e142f085d7071e06ac40a85f904e64734700913f02be0834708808307ba3824475896d15222ce45ad8739040e0a9413c86af056a2d642c9827f0311081e0158e091c0217842eb8e03089a109c5a741c3831a3a0c6a48207031a35240d681a71b36070c14042b5835a06ac48789c9002a2d52140c24500560e2c0d381a906fa2a74162838b071e08540d681a9045e43a40788725050207bc74642819c3a01046bb427b8bc20e3c130875d043e44ac2ff86910ca645e20e1c18d048a) (ReplayFast.packedGroup 6 0x18669d912b00c2449a074c47101d101862f481fb00c237c2276c50100e7139c083407180e23924039409b8a3a026a17ec60505f9138604f84d987b60c1c2c644d788ea107a117c5eb07aa0f4c11785eb040505c606284fd022603ea018c38500620c940b844bf8af2041a048c4b3012102fe1d480bf097219920b6c0bf0ba605b225ec5d922b512a600084938c0a141c26884cd07ae2c1c2ce85711e2a041a248c5070cdd122e13a831506e90a960d182a482f30a0c1c4837b02f1080e2d18202812b0fb42fd809488db17b48a0440d8bfe1032231c04f0005060e26784cd0a8613ec083414f8aa610fc21a843b09ca041c0a485a7030505260a78149064a3a3a048c0910d01113664b8a2517f900865f6802086c746bc0da434b884e0d8a0a6c14906960532183c4eb10060e72033cb6f0aaa325c1838067029910ce88988230782336c1cd41f98aa607e426840b1816201c2215c50901e107e62a981f9099d02ee14580ba81e303c4268416f8aa2133a09dc3270b0605bc67b813a881b1d7434843398a4e0f1c19c4405a246294c12743e78b3a12521f2c3090692087a1d5c3ab09dd0f2e273889709ce13241b783c7099e0074063842120360dce024909286df0ecc00084ce82d30d1c0b4436b86d60dbc1b98f8b021d0f262ca849b10c10efe28c839922bd0eb6314874a87570cb475d43958c9e179a1c7d12b0da50e2e311864f22f10d2e1a5819a870b23ec5674085897202121bec37d070a25d4070896a870b036c06e8b3e86fb2a544a380df15190dc616f80cd0ace1b1c398889e85530b64154436d803a000a1b4c0dd02190d66115842b0d361cda10dccff0bde330c08e821a86af13940834339895e102a195c2b709e2038a18fc53305ff12bc08342fd8a1a0f5a175cf5b0d6a3d72173c79503d607cc83542db9f9e07bc7ea42d583da3c9a166cf4111123cfa161c1ed1ea90ae614f8f70856b151c21042ad9fc60a7c85742a9819a043a153d0890852428a152c5170ecd0a060f78d4084ff0e0c1c482a881ff18248988b070b3a041a041c0f901fe14c4041427b803a179a13cc1c3000509ce2c1832f02d9091679e82419eb60a7c794422f895a08361fc83b4828b17ac1da84470289007e00f84cc840f12bc25d87c0803f007c4424203803e20fa019c01f006507e600f8a4c83ef007c52541f1803e1b5a0eec01f0a45074600f8a488387007c17541ad803e3b3a0d5c01f091506a600f87ca834f007c4fe41a1803e14ea0cfc01f0865066600f877282eb007c0ba4193803e3ba20c6c01f1dc9062600f88ec830f007c6fc417b803e1d1a0bcc01f1b9505a600f8dbc82cf007c7584161803e0d620afc01f1d51056e00f83568297007c19c4147803e3a8a014c01f0051051600f887e8283007c2a54129803e18c208fc01f09ad047600f8ce08237007c8c44107803e0e52082c01f055903c600f85e507ae167458384cd0dbe147a074c435083d02160328d5481070b9c08f401f810a007a03ec31506fd01e6134822280df17cc650402b8bde179a00fc5cf0bae007c015855906fa0e1450f4055995a291a015c02b00aa06a40d681f700de364c0208e3680df007c35c86b51e31007e02a81ad0352007c0fb80e880d71544211401f803e01ac08e804500d738a40238d9e80a717ec89f40358bde1c12015c0550bba00ac01a806b00a6131c527887080a701ac02a910700a501ae01a83850bae015403785ef0e0a0df403586bb0611014e01a805500de17cc1c285dd0b9e175c1be8053149e0c242ac80790441014e015803500aa01bc2f5838b0be60e3c10b85e10bde45e42f2825b0d2207846818222806b015403785eb0bba0e2c38185ef0be6179436485cf070a0df401a870906121a7403586e9098e014c8838054806b015401a910700aa17bc2f585f300a70e2c1c782170bc245e40ee81ab1a92390c7468e911d2a375c0f9869b106500d61c785e100aa17bc2f59179070a175c38285dd07161c0c2f982a7035a06ac0008053006a01f46a48e431d1a3a4474a81f30d362cdc5c386c3170901f61c785e100aa17bc2f59179070a175c38285dd07161c0c2f981dd035206ac72e8f011e163bc46af869b03e625dc50a8b87170a0414083882e80a7007402a85eb0be60e2c0d6838f0356085c5208e828057015403785eb0bba0e2c38185e50056173c1be82c50dd6020c34e807d003e00746d480531d05020e015838b06fa0b1402a806f0bd6177438183850406020a03ec05500de17ac1be85cf0bba0e2c38185e500560b14375869d003e1f0c0fc800d07560512037d12b00de3bf406b812900f9020e18480f080fb3a0c1c7837d04d2173c1c285e10776125c11191cf084501be03e805522563bf41c581ad03520e141c7837d035601ac184801f0bce20543028141001a1c9439f820f00de020c1db406f80aa00340a2802b07160df41628da900de130c64740e9803e1f0a041c035048901fe00084c5077101be0ad85cf0bc212540ee81ab02d2068407080dd13650156037807f00a9020641188ff073d01560378e7f01d210940ee802b0bba173c1c581ad034e17842eb837d00fa020c02a84570f86061c2118e2708b2121c00f8d9b1c6238ec34e8bd71c5617a48e285111c6e0b340a3874f0d45015604180e91cfe10940ee808100aa373469f8e1b0206)) (q (ReplayFast.packedGroup 6 0x68c04340a7803614840d1827504de021e5cc8b95172e2e445ce80bd094215948d381a480fb0bd403e827504de25ea03ec59705de0bd403e8997131626744c9897b132a146416b876d09420e642b285950a2e029c27a833f067601644c6898f125a0ba42f1407d8b2e0bbc17a807d0276351409981b11306021c4c34133934e04cc4d1413b85420b341f083dd20bd04ce25083990542029c04381b1135a26943b6859509ea012c02b80c11179021e2b284a10a3225f44c4898505ae1db41a1859505360a741c8407d8b2e0bbc17a807d12fa260c4c38989130a0b5c2508519073215943b683430b2a029c27a839100960c5c186892b027625fa03ec59705de0bd403e89a7135a268c4d283990eda12842ca808709ea029e7238e6703da3ab2043c059014e24ba03ec2f505ae0c540d88395039e04cc03e89df010e26d2099c1cf03620c5416b82f513a626c4043c76d0686008c4089165045901f628c82f509420e642b28e4720ae392c03e89bd13ae0ba41de8d1b13c901f61a18365043a0e442c2859513aa26cc4aa852910f9005614385e5024e0bbc14c91790cae071402d85970caa0ec435886030c0219fc33d866b0c7a245405182f50de60054009808705ae04cc03e89911302271c4e689c513860c540d885650b2a12640fa8e3f004608c20fac3430eda0bd411383910726144c0fa8b8f0463073c4d7413384ea09bc5c9407d83460bd417785970026021c16b807d19962ee46668bf5017a0c543d6822680fb068c17a82ef0b2e004c04382d7026602f43d6807d17ee334c5dd8315044d01f605e91a70aca14740d1849900fa06945ff407d817a1ebc3f1851d03460b5c03e81a5177e06c40fa81cf0da60ba463f41a58eda16542e24133977a069402c8a63014f0cbc2c18cf7007501f60d191a7014e02f466c8bbd068601f205ec51d0551029e3b685bf05523362043cc3d13422f6c6228ba1187630e428e81a305ba09bc1a1876d093216542b2876707221e2c185831b061e28c46158583017a37a40258c41003310442184015802a30f44d08bdb188a30ec61c851d034608c200ac63d0d32029c140801504ea006200acbbd11de2efc5c98bbb177214740668015010e12642ca856506d5006618a81b1054200647a28f431e82185c434911302660f0c5b88f2c8033068c16b8019002a0a5c28e891711e6242c48484d50eda0d0c24c859507210a8679f905903de40f2140c63d0382012c140827503490a060d18bbd177e2e4c5dd8bb90a3a08c63b68343093216542b2918310c222c435c8758834b0b5c18a81b104621fc43f687e70ffe069466c80cd054106960d1876d0ec60d0c5fc8bf517ee14742b284990b2a2182053c2d7132226044e689c5138609bc1a1831503621db405388c103820ea4025807b04621fa48b2838d1022093c1408e50814f126413782d7034a021c02b80a709150a660938478852f0b5c00a80cd122e23cc477876d06860c540d887fc84d73cac16a8f24844f1db41a18d208147049c23c80a281db1db454440a3824e0bd42cb828700b609ac1d682ef0bca1a648bc86b1122a18f432a86570cd619ec33f86010c060ec40e286d10ba2172429483bf01da2d845bc897316462ccc5b58b1916ea12843b683430b2209b416c83bd062a0dfc1af821d1166212459e850d0eb211ac1748709081e156406380a281db0bd42cb83bf075a0bbc37980ed165e2c7c4b78b5f162a2da45b182d9019a09b424d83150eda0d0c10e835f1a4215a459d87ad14220ba424e832f152606d61a8810481db12842b28297036a2dfc58d8b25166a2db43b683430b2a03b20dac5650942089c0da83bd162e2dcc5908b31062a09b416c821c836b0e648639057219241dc753861910d6440c88781b4844f163c2c88b72836b15941cc84a109ea1dac0d9877f036a0c5411383e305662d5a14bc565073212844b4897112ca25e44b389750b2a09b418a876d06860ef43b4839120ae1efc14b829909c50efe0d1897112e625bc4ba8399077a3a921d6c5190a4225ca02dc1270b2e14cc1d6838922f21ac432a860100b50a1e09382ef0bca0a448bc86b10cae180c252426b824e0bbc17a896d165a068c16c8287169e195425b8eb30d5609ac1c1828d163a19ac33d867d16262d745a883150eda0d0c1c391530afe176c2ca87090eb10a1e09382f512da165c5a9851d03460bbc2b2828722f21ac448a86570cf619fc1df42ef85de1b4a17ac53705ea1bfa252c2f3042a2d1c10743bf96262d445ae8b1d165a25b42ca84990eda0d0c076c26d05b203b2143c37b04d60e24146828705260a4468d86ff075a2c745898b550b92144c29b8b2d11d625b416c8315034a129410e8b5d0cf61c0210ec76d068616441c841278bfe1ac410e81268537128428c8565077e0a6c1c84517862a06c442a44f58aca14643b587ef094d0e5681e904107b640fa076c3150721006600c80ed1219006600c8015138d08762ff86ab0d621b6c10e83890e0614bc3a086dd099108762ff86b1050e0a3410e438b87160e0c1c487030ba20e54382438b89ea0e2c89586b08a2b1db42c884a12305143e19f875a824f0e0c1c4812689eb13d42f3450d8a1a157c2b28b768a1b2d942ae8b6089fb128443044f5871611e61c486d2828b00340a243e988f20fa41e844ef886a041a0fdc1ed06c5) (ReplayFast.packedGroup 6 0x1b4c03182e10a6e14cc4e6852f13be144c895865113a60e6426e40578ede0bcc369801700c617fc17085330a5e144c148805701da2f4466c8c65013600bc608826d22561d443288625041e33b4009812d058215ac25081050152161c2c98d0d15fe34cc07a833081530b640d185c50722469c19b810f197203241928a7c81370b84299852f00c6336436485131ae633d404d856b03ea33b204dc49b077a163c0d1876f0135015e0d1876f05e61b4c03186c905c214cc289863d0522159c0458c4500ae35cc62c858f077a126c04dc765109e13ca02bc2f30da6018c148863d01162eb418e82e10a6631142ff85c90cd61a5c5f3826d005e44ac3a885ef0ca218941078c510026073409682c1094204140548ac10336026c047835d066e23e461b8057064a205c51f40a98732037435e900c8137066c03d808f049e23e43fc91e7015100be179802e802f018c17085370a5e14a431e829105e6005c6858d1718d6022c4f240638bfe0a4417986d90d061d4404d40178bfe1b2417085330a6e14bc29485130b9219ac31e829105e6073c0318d0918d2337c00b8333067e0d0c0828c9b0256305200bcbd303461db43a6866b0522033c5828017017e305468881271ae615740778cfa819f0b6418a80cd03461db42cc9123115a22cc3d6837f017a042c136801301b6305478e8c9a817f0b6406681a30eda1d343358291002e30546b9835519f6165424d9125003622b42b487ad1502042c09c80d9032d005e16c8bd3062a068c124826d0d2e0dd48d680bd0026005c10b89230be2023c05f40638c7a19ac17085130a5214bc29b8533039e068c3b6874d0bfe1b2414881e700c6092409980ed1796316c067826d05b20e1c8a991230eaa16643878af9036a32d2099c29105c214a429785ff03ce068c36485130cd618f4179856701162ea418e821d0b6616640998ab9044e1cf44538754844f1c3c0da8c30843b0b842998529187e068c3b686c90a2619ac8c184a1189607d6328912a80c7068c3b6866b0c7a0a4417980630ace022c61f8be31ae631542ca80ef8936460a031c1a30eda19ac14880ed1796316c66a8c0d05b235cc67985950936449400d88b30ad615bc1bf8ce914ee09dc328891f094a018c13380ee83cf18f41798333067e0d0c08281e7011632440958c0c83cf308c5f1812b8ea204aa045c6c70115073e3b689d9135227244f182df0ace22644519153039e0d841a183c9133235cc4ea41cf8d92448c3aa85990b161c3c4ac89e1137e06d668c8d3283631b5419f82d301be06943c382ba834b1b54287413b81b2037406f819b159904361858105068e043409d8315061a2eda09dc10d17560c3c61a410d863a0c641898b9e81db03b45e7831518c503b618e8319174d033e6848bcb18b6342c4ec8c0d1a0e0c740d182d9068609b42c5870d01d9032e3b68bcf13ba303c16c834304da204a053cc6318922adc61e8c650ad61664250801a8137079c107408b819a0b6416f8319021a227c00987ff042e06bc151408789a6021c00980230116033c06580a31351022e26980870136022c2c88089224622b43d680a7094228cc0668936826f0a448bc86530d620bcc1c741338eda02248c1858b18cd049e2c585911a21043605e856105bd029e49a80bd1461028e4d189a10a2a26b2045ca3914da2a0449d808b14c9026e539894514d228fc545808b87320dc202dc4a100b502262c8801a810f021c04485670ad229c2044c08714d615bc67540878aca15ac2b68a7a80fb274425089ca80b70e64217402f9c721b4a00dc76d23050066148820e802b0e2c2f2812705de165c143805b01460a648bc86b1122a18f432a86570cd619ec33f86010c060ec40e2801500fa068c290801b010e00bc00c8ba3175a2e9c5d284a10aca04ec0d2804b234e1e5c42f8a1680330bbc2cb80a70036148416e81a30c7a04343b6834301362f0c5e484a10b2a02241c8876b062e0c343f78a1d1766160c42f8de9009600645e6408986861db42ad855f0ada2f3450e8de904e62ecc090813914ae2a6c786808b0111026e3b68521034602f48d691a706ea0c5c186809b1782286c5d8849b034a160c6f4855d1789026e06683990aca026c14e8fd2821b2f1c5e88399019a3fbc7ec81ed1fa500be31e808705de165c053801b005e006c29082dd034618f42cb82ef05ea04cc6248c6518a612843b683430b2a06c40d28391234e0c6c187810d146e30bc06c8273039e04dc3448c5a8363156c2af856d18ba28dc6f4885f185e012c18785b08267006c29082dd034618f417781b10f561eb48d3878b036a31442538059026506d6113831b061e04cc2538c47146630b424d81a50b0637a42ae8c4c8363006c29082dd0346165c1778797021a036409981b118b2311c51a876d094209cc27a81cf0b2231520d8c521021a03640d1859705de06c41978273039e07d409d8c4b01be0da460f8ab505d206d20fac49b18a231ac1cc858f077a3a9c27a41cf8a5214442cd8b4c8277126c09d41b1893628cc51f813b8eda165427a41338096217c51a8a3f14660d0c3b68565073212842ca81a50ed21dac3fd879d0fde128c217845d0499021e17785970036068c043813317ce2f845ee8bdf0eda12842ca84f50096016442f8a228267006c2cb802f83620b3417a86d10a5200bc01d40878a42)))) (q (q (q (ReplayFast.packedGroup 6 0x3f82034c00101a203542dc814b00d2215c3b8406983da06c406881570bd617bc0348af710020f641f782eb11ce1e340248e1302c501a60d880d102ae01a41f583a5078e0222034c0d1091207b40d885f30556055c00080d50bde17941ea84c70986141c27c836f020e16042bf84490e4e1c7c1808baf043e091c1c4817900d22824023860e829703442dc800101aa04340a58151808e41a20a5cfab00923ed206dc3eb02a10346068889301b6429406380492045036e0688893036217ac06d8131874e012485040db81a2224c0a580c7144e031c44981b10bde036c81080492145036e34d81ed036217940ea886b112a0f641ea83d3098e130c22c836f026210941248cc70e6d03460a585e5036217bc2f581e70be6061c40e81211f663f047de8fbf03da0314155869b0c1e3e9c10b8fa9157a239c1b181230f3e036c0684187829617940d885ef0bd6079c0ed8203075606c42f585ef0be6179406380c50556085c0fc90af074e42b41569001030e42ca0fcc1b10be60aac06280c703f1085e3d381950b560f5a101c14b03b617940d885ef0bd6079c2f980c7018a0aac350820303f307e44314203836217ac02283a683f306c42f781f920da3f5c80b82031fed07e60f6824b18ae1f4c8738c1b133d076e06380452045075e14f818782e61cb455f414b83f2052c46a8205042e3f0c35a8fc5030e075c0ed4217808a07e20c3c1b10bde061c04b85511a6e2ebc21d88f4840b011450342038d3605cc14f8abc83f3235440e80c7204a1ad481381db012e011c3b841f588920eca0ebc1b10bca075c583827107ce0e9426441d7878e075c2d1845483af06c400081d683cf356463783d283af0ecc2618270836b011480c41b1813e06c40da41d5a20614f20d8c09f211a1ad435b81b1039f012484241b5818e40620bac0010cb5029e05381748363027c00e9083211e424428381a6834b3b0434e41878bca0f4c2f283d70846061c20f41a387ca08820cdc543020d05a60f5836282cf0d44603416581c61f640ea40ff8ae23c5407f4063818e018a0b0c52d22b1025e23f8096829f031c0a740158c5600520afc5ef21f5055e3008476829b00343c0413b800e0812075c5ed01d500a60628028821b180c0864139891a2bda09bc0c703f104ce062842a825b15d436e412b86220bea093c6ef0b4a1baa010c3df03de0084436410f8002015e2fd8056821b357412d8dfd03c623940b4822282170a14672826882130aac10882f681eb426c13e904681df3e8415c8f8481db1ad480340e18d6a41c206fc14109a103762d289fe803309ac00c82da819f17442ec844e819b15cc2cd810680ab015449880e101be249a065c2a11ec207b47a440bf8c0a141c1e740bd828e10d421d816702be108a054c3dd0785029e16082bf0209028e2a8841a8137000410183d4812f181428385e7034e06f404585431089022e283847d0c0a0c7c1ea408982821322043c5f10f620584604407d860a041203dc261043e021404c4067815a2412031c553083a11f423884cf09a20534292857d020d016e27882b702ad01662338c1304961f5c439867880af0fb4117402f9a6e1544212842308b22f5a011c0970f26026200dc067000500660f581f31fb5005e0f982ac802b0054179829122f21ac409b86d30bfe018c00c801703ae38e200bc05b0032073417986d3002e015c2c8876d00c617fc36482e10a6614dc29785290a261724335863d052200bc096810d058244ac3a881050ca21894009802300f6159c03e808900360d0c19d8b9117b62f745ec84a109ea0c9402c8a228037159c01180130b22448c00d88ab115a226c88f87ad0e7a1c34387808b185a31341928d33010e2ad406e8108811712846158ba1064a28c4043805905f102264c58343014501f62b3876d01160b7c44c88a322a621848918343132212844c9407b8b221db403d899717f22f8460082d90ad612842e282a50112469c44d83450676043c39e8aa717de03243868d33064a29e203dc76d0686448c45888b3013609b41bf840500f6066c03e82d9014d01f64e7807d138d026e5e18bbd00fb15ac27e405b85c214a4299801904e2073417986d3002e015c2c880630bfe1b2429b852f0a261724335863d052202a434b802f025a0434160912b0ea2194431280130046016c03d80bd00fa2f3c04d8c0e817b2eac5f2809b868609b4202407d8cd60b84289852f0a6e14cc17986d30d92005c02b85c9003202a414885ff00c600bc89586510ea21894011807d0026033404d80bc80b7144c03e85910b9212f40cd840f017e016c891834506862ab205fcc630196037457e405b915a1eb4455878b017a310c627856500b501f64ee89d1133601f42b28343011102a60e685910cd635cc0eb826504ce02a419f81a5036222b44d5879b05a20aec06c80e103362582054cc931376309c6468c7d02760b6406683bd021613dc42787a880330a4417980190be2129204dc2f305221b4c364866b00ae005c2c887a922a6448c199810506760d0c1ad87ab223e2e6c5f98325225628b4328856902ca0164601405785e61b4c03185ff05c214cc29b852f0a260a4402b89e719ce31c468780cd22561d44328862519e2004c1cc80bd0f5645742b284de80af0bcc369806305c214dc297863d00ae277c4d685670d8e0b7c44f87bf05e6) (ReplayFast.packedGroup 6 0xf2c08d42e98b3e12aa16fc3df08b61f92101c87500c3018450641db83d60f74709405183da0f6c22d83c100a2302c4134061a032407416d82f920220bdc2f3806103b60ba417d8203003a010c47382df1046216217dc20320590ba63ae804700863ebc7bf826106ce1a5c206847b22f1076e00e81db05d20bec101c3db0406239a17dc42703da40bc34d83590e6e089416f821f04920a62174c1ed206a0bf481641db803a40cc818902b084e116c4488f3500860ba2030c5e7003a0bfc3ae806109f6076c183840d0492407c17d8c56860f193c25881410e3d076e00e81da85ff407480f902303da406c17ec3db08b6080c02887cf03650bee3ed91131046138480d42f985b644fc17b85e72042406480e801d084e406c17c875d008e010c7d682dd04c22c4444842f9a03a109c00e804320460b7422d889085ef0b6c17ac1e70bcd0bce80f902511063f32177c1eb01c50bae81c86b7206d0ba648c8f7e85c3031416542df9e6624647be42dd9e6224647bc42dba04e0b6635a902485af040419542d587ba0e72169c4d3239505de0bb8b56835706ac1e8429987c20a62168c5ff0eba34ec29784aa83a7108452189ec81c7074c3ed878d0f4a038a01bc5310a5a00da0fbc45708a613940fb88f4859b12b425f4227844e3e4a160d10d03a50afe35b8fe8823345cc08c42818cd20a0433342bb870609a20c1c1830a92133a150c4b119fd0a062f48d7280ef003403b415f8bde057c66182810cc9046e257811a82f311d40bc4281865a04920c8c2a10501006606480188107031428281910105018e2a9841d21ae018a078c01d01e10ae62a183cb08390ace20f842108e6066a150c4e507d60a3436f83b0850303a4150819b08fa0a02156c6b51f91026e30284ad0c5e132400e83a101350a3e0628082818315e41ab405f801245c2012c28f0972017c01280c085331a6c14c429389ca066a120c4b7052609020dec5810ded022e302808b03790aa6240847d0832111413783f503ba132400085310c5905f61bb834d02f90a9621f80c7029101ce292807285470a8c28084f903e211c41e384ed03360dba151c50109f207c4150c0e90336106a093c12721ed041e1f8819b020e10740cf8ce3018e0a1a14ec1070b5e060a031c48100c507d6083829b03ea17ac20541f5801a139c0fa429b89ce216a14cc46f182e09aa14bc72701ba1c7a148c8f501ba22a2146c001003a0eda051c1f109ce028c17f83b4850b16e41424287804603045a5837b160507c621d84ee819b110421b80cd03e10a1628380dc85030f2c083427d954a15cc664426d820e050428284d081ff182426680ff09a109962fd8b0704ca0f52065c0cb054209b40f9907884ef10b413ac835073509ce3e38e88833715240cd426f888210dc0834241896e16dc1c18778802f005c120426d83d60a82135c1ef0c3509961f9810684bf23542f340e39c26040c1ec891d01c504ce09985e6849f403435a900e849b01240238f64816704140c480b31209075e0eb81e71f461ad47d042278d6a3e4210ec1f321b9080e00e911310460c1c1e141d78406007411381d71f423e5c1ed839d103e20a42c684eb09a208b42aa8551043908c67b687431e3d089e2698227045f3e84116c6b71f49089e00e8b6f02de08767cc821780923de2101cf9d0bde3e520fdc01d08bd079e00e81e683f3031c0d041e78a0e03c20edc0610eba1f0427d868f0d5205020ebcf9d0bd23e6a0e8c7cf0fb60cf20c9c01d123105fe006844707650296052880902fd052e1bd814a824f00740c940db9486108422081068157027c09380db00021e84822904b208e02ac2fb85f90bfa413c829903b00b63ec40d880411f0906c600e90ff029a244c2d7852d02f31214083413d803a04f20b9c1d1099104f687f843f098a1082093c09f01b6412c2fb85f90bfa414c09080c50f42411c827903b09e2016c15b8fb10d7241542a88d370846109422c8891168a3cf4020824904be3e1206dd04b0bf6034e00e85e680cb036c00e800107a60bf40ad810722ee107200ec01d00ca06c42f987a0803b06c42f980651fa2007403281b10be6027e0639010803b007403281b10be61794069809f1e7a1ee4480409f803a06c42f585ef0bca027c359828d0745027e0d885eb0be60194825801d013e049c34d904f0b7204f2093c0d90bca06c400e8121030e05cc0938179042d05ce0d885f300ca05cc0bc8fb0830f0fac27c83d482f306c42f98065003a224c09ec0492091049e06c8013020604644ae401d836217cc00e8065208d027e0d885ef00ca027c3c840698d6a4272032c069003a3f7c034801d03ca01a400e909b01b205e4034801d00ca42641b983530279019603481b10bde007484b81d7030e1a6c335829f01b205e40908069036217bc2f9801d0bca419c0f681fb06e6075460d82b1056e21ac3e4909d0c321f543798c1318ae1bac0938fb9049206943b08905043e34040328d3683af05e4034801d0829061e00e81b100d217ac84a4179818e0074034901a82af3cdc35a8f3882970a3c48240d18c963f0a034c1b10bde17cc2f2800101a203542dc80690756031c06282ab042e052c7f08fff0ee2428c7dd90a703ae42aa0a5c069018e01245064069818e03442dc800101aa06c42f580691f7a011c850406981a216e40348fcd0092)) (q (ReplayFast.packedGroup 6 0xc45b740a98242014c01b801b030e01047cd80a921ee062484341218242079406281d90e6905a601b816580360402090c037040201240904133a1ae151428483e902f9048601b8fff212604cc30286e4821f00dc22681018092061a054cf9b12323d5203ac2351ea5014e02981cf006e019e024810080a7073c00e91c5006e42a40e7803702e601d47f090a7053e00748e281cd00a6043c84982b709e205a415582e11ea6308c26187c480a700748e2805300ce02a2080c0c7030d014e8498053009f428c0279084815342147a98075215213c40544067803a47143b8812100ea42a406284f1056e01047cc823f01660de41058067115e09240808164839f006c0e74031870a15f4018423592323e620e7c037030e073c0248037008208d20e7c037030e073c1358037030e01240c482851ea506260e880a910460622142c91904db01047cc426b806e061c024803721261a9c85381e70f75093e8428235a1ee3e62054c2cf015105ce01b8173030e031c11a424183d63d5211ac03702e6080600d818683b3007406b418989d6200c16a417d89ca09b20b9c045006e058e0248fba82c3141c3178491099a17641f38b7a80d301a484d40ab8bde0ec204fc049008a27e201bc551013e108421f81a1006e058404f812f006e411a04fc551006e027c0d08cc9018e047c055901500b6404a055c551013e068408f8cc9006e02ac0b0c05b208902ae0208f86813f02ac01b809f0341047e2a8811e829b168c1e68496815f1ad482e40ab806e02ba02dc02f015500ee2dc86a700a60074142403783f2016c01b8551034234dc2118a431992000400e80c502c6121401d9019018205ca01dd01b08b210944488bd71e62407c8e29027011207641008401105a07a401d87a305ad04be0d0801d0b72035c0b0405b825e34dc21f81a1018e00742a880fd006e058c40e90212032013c80d802f203e2cac8e2902300b6409a08fc4230842093c21d828d023e1322097c1f9006e3de401f8fac823b003408e814c8213406c2dc902281df0b6c47a40e587be09aa065c48700f63be2057c041008a3d9a055c0ab04f500de0e6812101960eec07280ef025e17642a881a11a6e03f4310827b000205f4120860b09f613241ff852f0a6200dc37187610422042411f8105031202bc11a829482fb154407e85d1056a05f41ff4037815a00da15ac5c90bf21c041ff4201856e13c4160412f825e107c211854f033d04be2428179033e0ad2077c0e5019606842a8813d1a6e108c521842505d604bc100891101dd0bae22c80c5003a0eec8e28b2b092e0bac2d18b2885d708041cf8045103e3ea47e2882903b10b660628918859f444c0e8412f83aa03be0228fbc81cb0b6402080cb01ca03bc7cd8a29059d03be0d080010aa234dc19a82ea81cb010406580e51f2a00bc7cd40e58082068400e91c51f4601040d0801d238a1bec06c80cb039a0adc27882cb0aa2108c22c80ef055603940978c2485d710ec174c17908450b3e0d0801d059d0b6602080451ed10b3e2a88d37049e0b3a148c27b0341093e21a8579087a15440fb42318b4a23d20d8c3dd086607420d4c43f09ae06c2066c56306ce121c3108ca504c245e4052c0a50d2902ce05981892295032e16c80cd1a6e15442118a4301960f3423e80c10991065670382850a0213e413740cb8c0a18040b0855121ae07341658cc90bf604842118a43079a11f4264819509a616bc274853103ee0aa410881a9049e032c1be41a9808a0104307823082c315440d483ff01fa10842e482da819b15440e68291019a06841ff84210002108c21f80f50d0e16a4841860b02c20ba2066c551034234dc52180cd198610ec0fb817382e60a32066c1a11a6e03d42a8842300020a440e680cd0c161a2c343871f03a6197c10f42e98dc21322066c551084634dc174908302c2132437084fb0e3e03340e94161884a134c2d78161059a14c467781e903da07ac01d8f6285d3140c16ec6cb09910a462a885f90bee0a441ff80fd0842108c2d482db8e020ddc1a69134852301047cb4089859a1444044428582de381c2a8862f0a020a442bd8727050a1c7a16cc5e7003a0682168d0230c06405a164c0431f01061e01582c900a34074015818720220b4416d86050bfe01442f290232032406c22d8fcd05b20004062816303aa011c429883100863eb479883c11ef20f6446f8213076e0bc457542d9a046116c17987c910520f041ef91071e610146811805120350b460c3901e85930b6c303901684db03141364207856228f2101c3e113e621620c3c02b05b217e4813417f87ba21743c4882682d7010c7bd414199461e64172834f0591046e42582ea8137025404d406188b62f5a015c2db0056407477e88d5008e3eb201ac70b0ce900ae80b8a0d203a00ac069801300860b72015c06105b6046c101821101a600ac80e901105d2407c0f6901b0282139c01a82d1030d00d680e84c105ee203435d912b064e00d20a0c1ed099a133c27d854502820bdc103817f055614ac0b58fcd14120a7c81242f783da061a174c02b2022346428582d1203e07b480d8187a0463cc416f90208237080c03082db0a0e12a417b82e9003a061c1ea83d70956046c273917709910ba6283862f099a13941748b8a85ef0b6c03082030137141c0c383d5160e0f5c25581410136) (ReplayFast.packedGroup 6 0x400c7f290211f3a0adc0a982a70c9a2912032cffb2112422c84382b715ea1a6c6404063810241a4029c0431f1100ae490801d0359006600c9053005602fc839402b81a600ca011c27316ad006600c806500a6412402480ed20210066070801900560214031803309022a94664854918ea0a1c25c8022810b018c01980a909022a94664827d0a9231d422b8055816a008a029c0bf01c100ae0708019005600c435c80431f4900ae0218f8480330384015805300aa0064093806380c6412202ac5fb011641247ff8fe11ea60adc17740198056014c0708033004e0064802900320023cbc7fd8fff0532021474b401981c2073410880330596009c15b8067090200ec5528cc904fa15240d2808518ea08840cc81bd1a660f9427c82ab07020f4408b874b06fa015434f80190339019e7f08f53210a297c8504053806602a448c80c701d2013a015c0e100ce014c0158ff50062236a015c40f0bf603840718049005603b600d87b281c70adc01880ed03d61ae40718fec81db1ae47af405381c2019c0768033081e009c029800d22e20402029c2b700a603c48258f3d14be3f42078c0310d7220f485c90b304063d7a029d0450062014a033c40f00ce2462070c03301a60382074c481081101ae0b4800b124208ec00e81c700d6072a040c0650101035e02482c8810300cc240877b154a332413e85490bca04dc01181ad010212e422b40658066120463a8064810b00cc2408c75154a1c6c042802281a718240a040a9a20e007401983ef220e222c27384e5098606aa045c03303b217ec2408a3b12360abc2808106810300cc24080e901a633240938549050d01ae0a58a6080cb107c6648beb086e15240cd828709f20fda01dc033090201aa019c033010200ea019c0d1007600cc03282a3032210fc04d895a8067011401d80810066046c09b803a80a3087c110834905760f92019c03b006604bc2a881a11a6e108c614801d0386179c22b83cd0af2132201dc0510152014433b4033806600ec04582a30322019421f809b1139022e01d80510116012c7e5408b80760144156403b8066022c01d8065012f00dc4ad403b8076014404b805120c200ee0458033006200ec032895a81a7064415180e900120fbc1e880f1076e11f4060403b8116014402580d3006200ea069c0510116018e0188062817f00c44ad40978096418a045c033012e035c151819101a641cc032c2a3032210fc04d843b01d2022c03280bf0742060a06bc09700a202a602590a8812f00cc04b82a3032210fc04d80a901a709c4898847d02b5026e08f8e06812f025400d8906812b01140c3403ba19a1adc865403380a200cc2dc81f3215216e433b403380660004254809500a200ec7dd40958066025409b8001034212a404b86b9008a409a04bc045205102560288033095242a402281870036018e35c90aa8077068444e4033806600ec0318fc1077602540638045021102567e083bb008a026c0844063807600cc0318fc70d723f14040c60501a6025a031c095007600cc03186b901020074063804501ae409a040c6b9008a02042a9862f12b50206249902680c741d484880630f0a402a031c24b008a40a40638063084a154c31790c5111a02043ed409b8aa618bc41e40978c0a141c3178097099a152420f83cf16f604a201dc03300a213fa019c13f013600dc2a8803b21ae0584019801d018e108c6148d370bce035c350847d029a0b8426482ab0b5e0b340fb8531055205947b980411fe10596108837d0d3e0b9c1224033813615440b78e070c5e00ca0b0c551229a079c00e81a702de00ce280829700660594238841a827f04bc04dc09500a241240189068812b000c00e914c80df17cc0d6405183ca011c028809b039a103c09f804300923da440e823b1232058404a806f107209fc53041618c0a058209fc051008e0794254804300923da47d6881d04760d9c48c813f0c5d08d684886b7211901460e7809b00623ec404d81cf081e006c0228050815f02bc82d41cf839e18144ad4229a1761adc85f420ba1661adc857420190f241420f9c1e7225507662e885c909f209920ebd07d0d6a41ea0c4c1f3140902a635c80a88137103c0c481d703ca141c04d81e7225607620f2c04701a107663049131160e12541f382dc83af062430481cf85ea256a0cad0b90d6e42d209fc221027e1d4a0c4c04b0ebd05f683a86b720e105ce2f686a680af003c02b4169801645c2075c0eb08bd05962dc819481471394051408b8b72022a0afc43d02bd052e141814a80cb1814032409b8c12026a09cc553054904c60fd8a12824310ec15c410f8086093206ac63d03ad01fe00e807e806306bc01840b3808e3eca054c6b5210101d67d286b91f45014e35c9090804f180406a848d027209843498099043e12ec013805d1aa9006e063801a8097076424940318096014c01b8131009600c40b98037018e061c03a810f1fc101d6024826d11ce1e34063800101b201d47a987f3212607643724075847e02b4059877906f2089451089048097012c0188037015205a40f680751f320744001800d0f1a3f845029084815300dc00d8041030d012e029803702ca4282018c0370452014c0189001006e043c7ff4031824202a40188037009605a4127404b806e043c7cc818912323d4a018c173006e012c02081870aaa))) (q (q (ReplayFast.packedGroup 6 0xbc1ed871508b231d420f84230c9a150c09d80238be208f413c821f0346001c12a83810652008a09dc4db072e115c36084b514c608b40a988668273154414884c903a61c7c370860a8267032c003813281431524050412fa106003c09485f4807f009c01f908b001e04a411440df818e154c0a784ca807f009c0978007025604cc01f8027000e17cc09480de82671e141a9412f819604ac097803f807e3eda097c0cb001e04a435b803f1f8d04ae7ca800f025208b2013c02b004d018e2f68b2a804f04ac0138062825704ac031cf9909fe006c031412b8036010c11741298be6023a093c1371419047e28184c8823b256c895822882270afc7f6410f8cfe3372071c4c101c613a2085c3b9076e0ff40f8408f80fe047c047816e821310f40a3410780020682077c01901fd037e895895a819b006484e912b213101e61848078813f027c087901c8163111c05840778bde01da00fc019003d012e1cb804a81730bb400a408981120052012c025002902d60d78014814715e40fb403d807a0332050c4830845026e02d904680d3006405a4015802a016c0344095904a20c426c4015812a00545034095802a01a404a81011f7601a4303804901dd025600a80d080e308ac13b406b817201c200ac01500d6011404a880a80d701ac00a80690776043406f809b008a00fc08d8f7903263bf204dc2910bfa06d401788d8812b327c0c3406b802a02540358fbb00be01247d64095812a017c00a4095812a01ae00a800900d601a2047c4e70aa2026c11880a280d7021400180a112b5005600a806b0036281a035c04700d60054034808f026e13fa047c1f91ea6023c84240bb91023d6a035c047002a006c00a806b09fd0286303827a803f17ac00f406b8aa6039c210812b027100560838069030e3eb479881cd204a01ac80c803f1ef20284168902301de096c6fe863b0ac640a411183090d720de4760834f204e44f434881e1002a1baa050c46711222294433406ba04a061c7988fad010a01ac81480f307560aac7e690211ef20a7c39680a1045623dc05d8baa820f01140b180691f861ad45038fc50203181c148406b810a01aa077c27b01dd01a600c806901ff427c35b909a81e703cc87b40fb864a1d4a034c0fb003a006477e806881f700647dc81a1008e424a07ccfb9007e3e5a079c01d122610fc08e842081df006c0d081868113098c012c025081e256c00d8100804b0224372895b0aa234dc2118485004a0964111821f060a197c51540898dca0064012809d018a256c2a88d370846290c24280890ba203ba04ec1a112b5023e1ee808e804b009413386031cea1884243809d028637040b34025804a000a078c19723b103b60568005106d0096301848704ce3be404c802503c50206062808081d7016c00c904681d306840d4811e8127024c0a440e78032037a071c52f0dd1016e100805b0157006c207810080b7080405580e300b64122071c20103424122070c43909ad01de14d844b04861ec437b807681570804822801b0156021482440ab820202160d0813d023d007e00680c7003e139404284d10a9a07d4223820c810b140c0428144809f330c1a0843d009e150c01984e507f602aa06fc0c70aa631d45218e0f092d035e07e8243088a30240858dec81a7109c44840cf9cd6091c111837b061102d667f8341015f057c150849681530ddc1c182691c09022e268808b099d023e5938b6f011713ac169408587f201ca040c50b09a101fe21e8d3680d710f467f8cc302be01fc150819b052602ac1fd83390999019e27280de807b00f43d8406597d6302422282430501015e13782b2809f057c1508cdc807b2fac2228c0901fa090c01dc12d050100ce0bc826f083d00a602380431ed1008e10a81c48033073c0198019018a1424014803b099a134c0998023210a013c01e866f22e603ec15890a102ee3d4a027c019018a008c28480ff007641a2011c019018a008c2848921164e009a011c04f0062008c00c80c50a12133426980ff0052124c01e8f3d20a6412c82882e721b9013e0118019018a00cc28484cd0266134c268853901fe00ec01481bf009e248433786c10a5a033c66e83d11daa1164025883b082d013e00c8509018a03fc0148023099a134c249803d207641cc8358f47043a41c2011c019018a00cc28484cd02662c9c02789210045013e01980190a12031424980ff099a04cc0eb8031015d00f60198019018a1424266813301fe124c337817102260fd407c83d1031e023c16382e50079012e57982088033012c00c4023809205aa00cc0330032039c04080232152013c84780570152003c035917101ad013e02780431f45013e043800b08c642da011c019010200cc073802300ae02a4035800f22e2013c7cc806380824072027c00f22e2009e0218216804700640b980190066039c165802b00c6013c04080231ffe0adc03340238066006407382cb0056018c027802700ca008c11e821f049202148008f2f1eea11bc2148272810b22343ed808510460adc35c808b1d12297c2148f7081173c8c7af80410036055a011c0650046401480190011e5e0d2c74481ef07c203ca011c023010b010c7cd4023856e021457a802300863c8a042cfe514be3d5a032c0431f29013e0408033004e03ac003845f22e209e400e804f08a204ec356806508c6) (ReplayFast.packedGroup 6 0x2a340268123103500f601280230032007402c80752256026c8e28037039a031c01c807d044a00f4028407d804a008c00c815d013500f6012801d00b201d48e280230032026c01c81cd0422031c00b864d006e028c06c821f034609741c08117058a01fc1b18a0b12d601340648f70807307ac1614017804a006400e805900ea008c04d91c5006e028c0e680c701b200f403e803900fe089410f822119ca068c0ba8381065202440468117058a108c263869f002e0df203fc15d147a090201ec0250046006400e805900ea44ac04d91c5006e07340638051044a28f4481403980b204f400e8075238a006405180d900020384056807d01da00e401e88ae80fb007402c8075238a00940118019013600dc05181cd018e03640f4814b02ba083c1128381034501d6012808100b101a6022801480b300940118019013600940188023018e02f2029c0e101da22bc46f803d822a100a012c025018e00f480b903b003a01040d68f88807b022401e80c7003a02e403880b3035a07f4171807d013d00f604480c7003a016404e80750082046a012c03d021a009201ec0c70032007480b8049008201148348f891f66014c595803c80b3000400e8251009e072c19082510c0e029a027c60700fd009e0d780090112020c8324009818e06bc0048089004e19ac034803100b2013c05ec187009213fa034c0c720da405c03488e0804f06bc044801d004d01660188194801300640d7800901ea426c02c866b004a00c42fa40598032426c31e81af0556028c06c801d213204348338031213e033439686c9056e0eac1658c26801306bc00e80890012009e013906f20e244ac32e4027803a00c408e4009818e006433580c1006202f450680190cd603040f6869b00b2028c01380310092005405d895b09fe002409084e5098a0ba205ec0190cd6030401880bd041503060d7808900a502f6018881512b50196604872f17d61a1403240a3818a028a038c25100e102ce00e80010396072414481fd00e1028e00e87070d6a1adc804900b1dfa028c7fb404f803a013a03fc239014d013e03f8001009e086a013c0270fe5018e0db9070805f02e403180b30be200bc46a8a07008a049a059c02320e217c435b802f20e9023e0718182810b02cc042906880ff03a408380f3011d018e77e895a801300241b683b900c6152408f406980fe01a205cc1a1038600ba034c0b9009e01a205cc5ef2256221a05ac02500b640fa00ac015140d02be3c681da802b005400c8fb8802b034405780b9016a006476d801502aa11b477e8fbd0be63edc24f8bd6817302bc00a844308da11a406840b580323ee4057810101a102be7d980a3804600c407540a184b2087a04ec1ad0111025e10c841f08461964052400783fe07ec0988007039202e4171807d84b2077a017c02b005d00de011803680ef009404d4071831a0c0403e406780ce1332036c5e5145d00be0d08085003a00ba012c02500da181c12f80b480db0064029d06f004a06bc833806d20d201c404b8053013a41b446b8076813b3d1c40a906b05ce0b7a04bc06d20d201c402f8049202d01c6837906700da41a422d906500e23d1c44880430092109c7c4901720da090c64b817c80e34194036906920de419c012807102b241ac03084250852011c7c4878f1f6501c6012906f20ce01b4834906d084e018483585f904f62464029406d80da02140be406d80da01947c481370082405a036d067004a01b42fc907105221adc83a406da0ca41b4837906b0d36419c1ed80711f1206bc09b9017008a3ecc070806d0d563d1c203821105ce2d62036c2d9015a0014204845917ae10940364025835e00943af409399fe0d0403f804f015d01966048065088a03f45f585751bda035c0568090810700c411a40338066150c06d40818046025a02bcd190a160204041828f03162e2a01fc69b0c92030c32340278b120392011c019004e008c7ef800b06da06b2011c02700463f7a017cd370aa2179c2118a4303a61c9c05184c90e3e1a1c37080dc804700fc02b802f004e07347f281c3004606840ac872880af00bc02b8027039a18f435b8fed021204ba02bc02700ae3fa2031c4350182042a02bc0270d6e003c0948fec807f009c7f4402f804e3f840218f70804f00ac00c803f005e009c099823d0386018c10f805710423e82011c23d0442087c0e185f10342008c02b812b03463b643a240578126039a011c1c3034208f42f880a100ae008c2e88c750eae173476c8662805f00fc013809d21363e84857802f01f10276013908d1f4202f40a380df104100fe01f8139004e070c8e6809c8127154c642809318e904e601f8133804e47344ad8109a39a17b4083855102522cac69b8a4303a6028c14b84c8807f00fc01381090266070c0d0820a826742541cb81cd041604be2a88d370522108c52181d301461c7c34381388213009c843800f02521adc859403f807e009c084812f1f2e1adc84f81f90082406a097c4db0cd6009c0e6802f07b61c5422c8c75083e108c3268543027604ae21185f1047a087c1108051025a094c73e4109804e04bc01f8027039a04ac08481c3034208d2095c66b0256041c2a881291a6e290c0518138825704ac07cc041024d00fe01f802701f2426426d83db0e2a116463a902300823e7a07cc027026603e426d8027039a)) (q (ReplayFast.packedGroup 6 0x2a00cc001002e00c4002840f009a015c4ad401380920012008c013002e00340008031000a1adc7f684db053e118402180108027004c00b8009000200c4002840f046a1adc805804d00ae011c00a40138026005a006c001002e00c407740098002005c01880190012426c00e8235000a010c005801b1fd1002600080170062256c00e823500321adc84f80092172056400690b280131adc00e8001002e00c411a8005084e010c7d280091ebe27c47f6401d8002005c018895b0032007435b909b000e0364002840f004607340248043030e08bc026800b003e01a401c81030422082c429802107be104c275896d12de0e84020401d800e000400b8031000a103c0118019213e430c4ad80490086061c7d2804d003e3d7c39d90b2802f000401180ea800b005c0028001002e00dc093801d0409005e00080170002008c824401d800200dc01187bd194a09840c0848701960c8c04b90df019d006e00080af03a1005e01884fe802702fc0004011801608b435b80091ebd002e0058f5a801b00040ea8074800b000401180eb00020204002801d000a00340ac8001006e014c2a481a50066176427d802f00b2179c29780350dda08941588a3d04150036000803712b600040e680a9000a00dc07380530a9205640288125034a08dc0068379069e38e400885d909f6016429786ec8023014c2a4826f009e107c258802c801b00040e680a9006e01e2002c0050032000401b80fe800b0034000802300b60014008400b80123e82002c137001a0004011805b006e073411a895b0362014c2fc91c50176150c2a481a501c600bc02c8d19001602a402880cf000a067c0354011800200dc11a81850415003e0008023000600ec0888010801b0034000803701f10036000803700ca08ba005c17900a9001e000802301d600c40894001801a000400c8076800300040138251001e001c00d88d503f6004c00b809f0476002c07d81a2803700ac000801b001e0944013809f000600940dd80a0804b096412b8e050209006e003800f0002009c1bc83811d0a0c24232809e800f003c000802700e20de40fe801318f6001c04f80a104b2077c15e89051aaa172c25980f0802700041c0800f04a2009c46a81fb013e08ec005875302da1de2007c01b0002004c050802702d2003a009c001004a256a007c80b00523eea006c10d0003006483380450096004c030802720d2018c0be8001007e00f4006847b091e01ca006c03f09ce09843de8ca50646003438c8003013201ec00783af170201b42f3400d8e3e1a5432b88468003006c1308ca5000213040bd80aa80031c740208001016e003423d869503820262022c04520c9018e042817c80973d1c022804d20c90116022806120e2009c83486b7165641d42f680aa808b01bc7d980610f7a0894013804b08b2018c0338f4b008a020a033c06100de3ecc3de822504c23294013906907ba01f40218f8d048641fc21382750d320292031c06f1f6601843de8225004e41a4021806300ea440c428903b04763e22031c02720d201bc7d980610f7a08940218067100a2094881806304760024793807f1e75018e3de82251e4201147b780631f05019e3de802720d210a4033824301aa021a025c06f1f6601843de8225004e41a4021808917ae01d4881804b10a2019c1218f888097009c834842701163e0c11e804a811708ec12190428113009c8348f8d0012090c7a580d320fd021e8958226810700248348f8d1fb64104214807f826a41c2037c02702a10186030907080cf109c02580091e99018600c80b5004e41a402180611f1201bc83240618cba009c834804320de018483680871f1101860139069084e01848e6906a80030004033407d8002022a03ac001012901a6000811880cb000487b40598002060a029c00103b9013e000829c809b000488340458002117a020c001099900fe00084ce807b0004268403b800203da001c001000500d60008221043e077401a812d086e043c3314035883e087c01d8220805f00042a185e50bb2023a013c02702fa00040d04027805e0222012c233009d007600c8092802f0634044400d801a02c2004c9190003028c00c80250046016404d8001002e04f4013800911ce06143c68fdf03123d42004c059004a007403a91c50046006404d8001002e04f4013909503623d52000c0010562009400c801d00b201d489580230136471401b80a3018e03640048017006a425480f8045002a102422c8485034a00f4413883121ce443c29f81b2807b0f141e084eb07b21bb40dc8212806b016400b813d004e007403a802500460064895809b039a019401b80a3018e03640ea886f10ee061480d909f2132425c034869b081200fc22c8034804f009401180190136009c7ee4017804a008c00c801d00b201d404d91c5002e3e5c7b8803d1f35005e01280230032016404d80c7002e010480d87cd007b06140134009804a008c00c801d00ea026c8e280c703da407c01e80250046006400e805900ea026c0f691c5018e028c80f8fe3008a3ef400481e901b2014a00bc01d00ea47144e04001804a006400e80750046026c8e280c7002e00040f6901f007b01047cd4001807a031c02c80170c9a0094011801d00ea44ac8e280370146073406c800100fa089410f8051034609741298381041e20dc162808d1416) (ReplayFast.packedGroup 2 0x2005402380048003001c0088009200e00040118005081e004c0c3800b194a0c0c1308e050f7a089400b80110316000c5be886508f601741458b811aaa041486a805f001e081c857400b80020014008800d0012005c80390bb08b60064846817f0086))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30167 : (runProg 6 (evenMask 217) (s30167,get4 s30167 0) p30167).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6661 := (m.poolC false [51, 57] [15] 0 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [15] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h25 h50 h57 h67 h69 h74 h85 h89 h105 h117 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s30167 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R (R Z7347 u25 25) u89 89),(R u65 Z21 65)⟩,⟨Z1024,Z5069,Z1024,Z1024⟩,⟨Z1864,Z5552,Z1864,Z1864⟩,⟨(R u113 Z2613 113),Z6254,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u5 Z304 5),Z3831,(R Z7631 u122 122),(R u5 Z304 5)⟩,⟨(R u96 Z1229 96),Z5181,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2016,Z5676,Z2016,Z2016⟩,⟨Z2821,(R (R Z6497 u25 25) u89 89),Z2821,Z2821⟩⟩,⟨⟨Z565,Z4848,Z565,Z565⟩,⟨(R u85 Z1501 85),Z5298,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u105 Z2226 105),Z5833,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R Z3100 u122 122),(R Z6678 u122 122),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z742,Z4956,Z742,Z742⟩,⟨(R u96 Z1648 96),Z5408,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2389 112),Z6080,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3333,Z6944,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3635,(R (R Z7439 u25 25) u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5100,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5591,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2664,(R (R Z6306 u25 25) u89 89),Z2664,Z2664⟩⟩,⟨⟨Z354,Z3877,(R (R Z7706 u25 25) u89 89),Z354⟩,⟨(R Z1328 u25 25),Z5224,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u48 Z2041 48),Z5702,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2864,(R (R Z6530 u25 25) u89 89),Z2864,Z2864⟩⟩,⟨⟨Z618,Z4891,Z618,Z618⟩,⟨(R u96 Z1546 96),Z5332,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2260 48),Z5871,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3153 u117 117) u121 121),Z6718,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4981,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1749,Z5433,Z1749,Z1749⟩,⟨(R u112 Z2431 112),Z6113,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3420,(R (R (R Z6989 u25 25) u89 89) u122 122),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3675,Z7495,(R u5 (R u1 Z199 1) 5)⟩,⟨(R u85 Z1130 85),Z5127,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1958,Z5612,Z1958,Z1958⟩,⟨Z2749,Z6350,Z2749,Z2749⟩⟩,⟨⟨Z405,Z4741,(R (R (R Z7730 u25 25) u89 89) u122 122),Z405⟩,⟨Z1404,Z5246,Z1404,Z1404⟩,⟨(R u105 Z2110 105),Z5745,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z2958,Z6572,Z2958,Z2958⟩⟩,⟨⟨Z656,Z4918,Z656,Z656⟩,⟨(R u32 Z1580 32),Z5359,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2318 u41 41),Z5973,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3192,Z6797,Z3192,Z3192⟩⟩,⟨⟨Z927,Z5007,Z927,Z927⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5473,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2467 48),(R Z6160 u122 122),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3462,(R (R Z7124 u25 25) u89 89),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z287,Z3762,(R Z7543 u122 122),Z287⟩,⟨(R u85 Z1190 85),Z5147,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1992,Z5635,Z1992,Z1992⟩,⟨(R Z2781 u117 117),Z6394,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z531,Z4774,Z531,Z531⟩,⟨(R u32 Z1432 32),Z5266,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2159 u41 41),Z5784,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3042,(R Z6617 u122 122),Z3042,Z3042⟩⟩,⟨⟨Z693,Z4935,Z693,Z693⟩,⟨(R u32 Z1630 32),Z5383,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2351 48),(R Z6020 u122 122),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3250,Z6842,Z3250,Z3250⟩⟩,⟨⟨(R Z984 u81 81),Z5042,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1834,Z5514,Z1834,Z1834⟩,⟨(R u112 Z2485 112),(R Z6200 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3510,(R (R (R Z7240 u25 25) u74 74) u89 89),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3594,(R (R Z7351 u25 25) u89 89),(R u65 Z65 65)⟩,⟨Z1031,Z5075,Z1031,Z1031⟩,⟨Z1868,Z5563,Z1868,Z1868⟩,⟨(R u113 Z2617 113),Z6274,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u5 Z314 5),Z3859,(R (R Z7692 u25 25) u89 89),(R u5 Z314 5)⟩,⟨(R u96 Z1238 96),Z5186,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2020,Z5683,Z2020,Z2020⟩,⟨Z2831,(R (R Z6504 u25 25) u89 89),Z2831,Z2831⟩⟩,⟨⟨Z587,Z4859,Z587,Z587⟩,⟨(R Z1515 u89 89),Z5303,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u105 Z2230 105),Z5841,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨Z3105,Z6686,Z3105,Z3105⟩⟩,⟨⟨Z749,Z4965,Z749,Z749⟩,⟨(R u96 Z1652 96),Z5414,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2403 48),Z6086,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3351,(R (R Z6960 u25 25) u89 89),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z181,Z3644,(R (R Z7443 u25 25) u89 89),Z181⟩,⟨Z1113,Z5105,Z1113,Z1113⟩,⟨Z1931,Z5597,Z1931,Z1931⟩,⟨Z2671,Z6318,Z2671,Z2671⟩⟩,⟨⟨Z378,Z3881,(R (R Z7710 u25 25) u89 89),Z378⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z5230,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R u48 Z2048 48),Z5707,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2869,Z6536,Z2869,Z2869⟩⟩,⟨⟨(R u5 Z627 5),Z4905,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u96 Z1556 96),Z5337,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2274 112),Z5891,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R (R Z6753 u25 25) u74 74) u89 89),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4985,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1754,Z5437,Z1754,Z1754⟩,⟨(R u112 Z2435 112),(R (R Z6126 u25 25) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3432,(R (R Z7057 u25 25) u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3688,(R (R Z7514 u25 25) u89 89),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1148,Z5133,Z1148,Z1148⟩,⟨Z1968,Z5618,Z1968,Z1968⟩,⟨(R (R Z2756 u50 50) u53 53),Z6362,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z471,Z4745,Z7739,Z471⟩,⟨(R Z1409 u89 89),Z5253,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z5752,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z2999,Z6584,Z2999,Z2999⟩⟩,⟨⟨(R Z666 u69 69),Z4922,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1600 96),Z5368,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u105 Z2332 105),(R (R Z5986 u25 25) u89 89),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3208,Z6808,Z3208,Z3208⟩⟩,⟨⟨(R Z933 u81 81),Z5015,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1797,Z5481,Z1797,Z1797⟩,⟨(R u112 Z2473 112),(R Z6170 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3489,(R Z7149 u122 122),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z291,Z3799,(R (R Z7580 u25 25) u89 89),Z291⟩,⟨Z1199,Z5156,Z1199,Z1199⟩,⟨Z1997,Z5641,Z1997,Z1997⟩,⟨(R Z2785 u117 117),Z6410,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z541,Z4787,Z541,Z541⟩,⟨(R u96 Z1446 96),Z5272,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2188 u74 74) u122 122),Z5796,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R Z3046 u121 121),Z6626,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4939,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1634 32),Z5389,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2361 48),Z6032,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3262,(R (R Z6890 u25 25) u89 89),Z3262,Z3262⟩⟩,⟨⟨Z989,Z5057,Z989,Z989⟩,⟨Z1845,Z5524,Z1845,Z1845⟩,⟨(R u113 Z2549 113),(R Z6212 u74 74),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3527,(R (R (R (R Z7245 u25 25) u74 74) u89 89) u122 122),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3615,(R (R Z7400 u25 25) u89 89),(R Z87 u74 74)⟩,⟨Z1038,Z5079,Z1038,Z1038⟩,⟨Z1873,Z5571,Z1873,Z1873⟩,⟨Z2646,(R Z6282 u122 122),Z2646,Z2646⟩⟩,⟨⟨Z336,Z3863,(R (R Z7696 u25 25) u89 89),Z336⟩,⟨(R u96 Z1245 96),Z5198,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2024,Z5687,Z2024,Z2024⟩,⟨(R Z2835 u117 117),(R (R Z6514 u25 25) u89 89),(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z599,Z4863,Z599,Z599⟩,⟨(R u32 Z1522 32),Z5312,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2240,Z5855,Z2240,Z2240⟩,⟨(R u57 Z3112 57),Z6697,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z768,Z4969,Z768,Z768⟩,⟨(R u96 Z1656 96),Z5418,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2407 48),(R Z6092 u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3392,(R Z6968 u122 122),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z186,Z3651,Z7474,Z186⟩,⟨Z1121,Z5117,Z1121,Z1121⟩,⟨Z1948,Z5602,Z1948,Z1948⟩,⟨Z2675,Z6334,Z2675,Z2675⟩⟩,⟨⟨Z383,Z3885,(R (R Z7721 u25 25) u89 89),Z383⟩,⟨Z1360,Z5236,Z1360,Z1360⟩,⟨(R u112 Z2064 112),Z5720,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2891,Z6548,Z2891,Z2891⟩⟩,⟨⟨Z634,Z4909,Z634,Z634⟩,⟨Z1570,Z5344,Z1570,Z1570⟩,⟨(R u112 Z2281 112),Z5954,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3165,(R (R Z6782 u25 25) u89 89),Z3165,Z3165⟩⟩,⟨⟨Z894,Z4993,Z894,Z894⟩,⟨(R Z1759 u97 97),Z5455,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2457 48),Z6138,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3437,(R (R Z7084 u25 25) u89 89),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u5 Z257 5),Z3719,(R (R (R Z7519 u25 25) u89 89) u122 122),(R u5 Z257 5)⟩,⟨(R u85 Z1175 85),Z5139,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1973,Z5624,Z1973,Z1973⟩,⟨Z2772,Z6377,Z2772,Z2772⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4749,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1414 32),Z5258,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),Z5765,(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨Z3006,Z6596,Z3006,Z3006⟩⟩,⟨⟨Z671,Z4927,Z671,Z671⟩,⟨(R u96 Z1604 96),Z5374,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u105 Z2338 105),Z6005,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3226,(R (R Z6830 u25 25) u89 89),Z3226,Z3226⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5027,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5493,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2477 112),(R Z6180 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3496,(R (R (R Z7204 u25 25) u74 74) u89 89),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3820,(R (R (R Z7585 u25 25) u89 89) u122 122),(R Z295 u69 69)⟩,⟨(R u32 Z1209 32),Z5163,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2004,Z5652,Z2004,Z2004⟩,⟨Z2797,Z6426,Z2797,Z2797⟩⟩,⟨⟨Z550,Z4814,Z550,Z550⟩,⟨(R u96 Z1456 96),Z5287,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2209,Z5816,Z2209,Z2209⟩,⟨(R Z3051 u121 121),(R Z6662 u122 122),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4944,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1639 32),Z5394,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2375 112),Z6042,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z6906 u25 25) u74 74) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1001,Z5061,Z1001,Z1001⟩,⟨Z1850,Z5537,Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R (R Z6224 u74 74) u122 122),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3533,Z7294,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3619,(R (R Z7434 u25 25) u89 89),Z160⟩,⟨(R u85 Z1070 85),Z5091,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1899,Z5581,Z1899,Z1899⟩,⟨(R (R Z2650 u50 50) u51 51),Z6290,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3873,(R (R Z7701 u25 25) u89 89),(R (R Z349 u67 67) u69 69)⟩,⟨Z1322,Z5211,Z1322,Z1322⟩,⟨(R u48 Z2032 48),Z5695,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2840,(R (R (R Z6522 u25 25) u89 89) u122 122),Z2840,Z2840⟩⟩,⟨⟨(R Z613 u74 74),Z4879,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1532 32),Z5320,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2253 48),Z5864,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3135,(R Z6706 u122 122),Z3135,Z3135⟩⟩,⟨⟨Z774,Z4973,Z774,Z774⟩,⟨Z1723,Z5424,Z1723,Z1723⟩,⟨(R u48 Z2411 48),(R Z6102 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3397,(R (R Z6984 u25 25) u89 89),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3660,Z7488,(R Z190 u67 67)⟩,⟨(R u85 Z1126 85),Z5121,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1954,Z5608,Z1954,Z1954⟩,⟨Z2679,Z6344,Z2679,Z2679⟩⟩,⟨⟨Z392,Z4735,(R (R Z7726 u25 25) u89 89),Z392⟩,⟨(R Z1383 u25 25),Z5241,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u112 Z2071 112),Z5737,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z6560 u122 122),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z648,Z4913,Z648,Z648⟩,⟨(R u32 Z1575 32),Z5353,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2295,(R Z5962 u74 74),Z2295,Z2295⟩,⟨Z3176,Z6791,Z3176,Z3176⟩⟩,⟨⟨Z920,Z4999,Z920,Z920⟩,⟨(R Z1763 u97 97),Z5464,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2462 48),Z6150,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3454,(R (R Z7119 u25 25) u89 89),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z267,Z3758,Z7525,Z267⟩,⟨(R u85 Z1186 85),Z5143,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1977,Z5631,Z1977,Z1977⟩,⟨Z2776,Z6385,Z2776,Z2776⟩⟩,⟨⟨Z512,Z4763,Z512,Z512⟩,⟨(R u32 Z1425 32),Z5262,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2155,Z5773,Z2155,Z2155⟩,⟨Z3032,Z6608,Z3032,Z3032⟩⟩,⟨⟨Z679,Z4931,Z679,Z679⟩,⟨(R u96 Z1608 96),Z5378,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2345,Z6012,Z2345,Z2345⟩,⟨Z3235,(R (R Z6835 u25 25) u89 89),Z3235,Z3235⟩⟩,⟨⟨Z969,Z5036,Z969,Z969⟩,⟨Z1818,Z5510,Z1818,Z1818⟩,⟨(R u112 Z2481 112),(R (R (R Z6192 u25 25) u74 74) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3503,(R Z7217 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z299,Z3827,Z7591,Z299⟩,⟨(R u32 Z1216 32),Z5173,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2010,Z5668,Z2010,Z2010⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6438 u122 122),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z560 u67 67),Z4837,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1476,Z5292,Z1476,Z1476⟩,⟨(R u105 Z2217 105),Z5825,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3075,Z6672,Z3075,Z3075⟩⟩,⟨⟨Z738,Z4951,Z738,Z738⟩,⟨(R u96 Z1644 96),Z5402,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),(R (R Z6058 u25 25) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6935 u25 25) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1015,Z5065,Z1015,Z1015⟩,⟨Z1856,Z5544,Z1856,Z1856⟩,⟨(R u113 Z2603 113),Z6240,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3542,Z7326,Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3575,(R (R Z7348 u25 25) u89 89),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z1025,Z5070,Z1025,Z1025⟩,⟨Z1865,Z5557,Z1865,Z1865⟩,⟨(R u113 Z2614 113),Z6262,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z308,Z3832,(R (R Z7688 u25 25) u89 89),Z308⟩,⟨(R u96 Z1232 96),Z5183,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2017,Z5677,Z2017,Z2017⟩,⟨Z2822,(R (R Z6498 u25 25) u89 89),Z2822,Z2822⟩⟩,⟨⟨Z567,Z4854,Z567,Z567⟩,⟨(R u85 Z1506 85),Z5300,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u105 Z2227 105),Z5836,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨(R Z3101 u122 122),(R Z6680 u122 122),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z743,Z4957,Z743,Z743⟩,⟨(R u96 Z1649 96),Z5409,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2390 112),Z6082,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3335,Z6946,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z178,Z3639,(R (R Z7440 u25 25) u89 89),Z178⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5102,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5592,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2665,(R (R Z6308 u25 25) u89 89),Z2665,Z2665⟩⟩,⟨⟨Z372,Z3878,(R (R Z7707 u25 25) u89 89),Z372⟩,⟨Z1333,Z5225,Z1333,Z1333⟩,⟨(R u48 Z2044 48),Z5704,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2865,(R (R Z6532 u25 25) u89 89),Z2865,Z2865⟩⟩,⟨⟨(R u5 Z620 5),Z4892,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1547 96),Z5333,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2261 48),Z5872,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3154 u121 121),(R (R Z6720 u25 25) u89 89),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4982,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1750,Z5434,Z1750,Z1750⟩,⟨(R u112 Z2432 112),Z6114,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3427,(R (R Z6990 u25 25) u89 89),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3677,Z7496,(R u5 (R u1 Z201 1) 5)⟩,⟨(R u85 Z1131 85),Z5128,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1959,Z5615,Z1959,Z1959⟩,⟨Z2750,(R (R Z6358 u25 25) u89 89),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z443 65),Z4742,(R (R (R Z7731 u25 25) u89 89) u122 122),(R u65 Z443 65)⟩,⟨Z1406,Z5247,Z1406,Z1406⟩,⟨(R u105 Z2113 105),Z5746,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨Z2959,Z6577,Z2959,Z2959⟩⟩,⟨⟨Z657,Z4919,Z657,Z657⟩,⟨(R u32 Z1581 32),Z5360,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u105 Z2326 105),Z5974,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨(R Z3205 u122 122),Z6800,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R Z930 u81 81),Z5012,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5474,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2469 48),Z6164,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3463,(R (R (R Z7125 u25 25) u89 89) u122 122),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z288,Z3763,Z7544,Z288⟩,⟨Z1191,Z5150,Z1191,Z1191⟩,⟨Z1993,Z5636,Z1993,Z1993⟩,⟨(R Z2782 u117 117),(R (R Z6406 u25 25) u89 89),(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4777,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5267,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2162,Z5785,Z2162,Z2162⟩,⟨Z3043,(R Z6618 u122 122),Z3043,Z3043⟩⟩,⟨⟨Z695,Z4936,Z695,Z695⟩,⟨(R u32 Z1631 32),Z5384,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2352 48),Z6022,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3259,Z6850,Z3259,Z3259⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5045,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1840,Z5515,Z1840,Z1840⟩,⟨(R u112 Z2487 112),(R Z6202 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3512,(R (R (R Z7242 u25 25) u74 74) u89 89),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3595,(R (R Z7352 u25 25) u89 89),(R u65 Z67 65)⟩,⟨Z1035,Z5076,Z1035,Z1035⟩,⟨Z1869,Z5565,Z1869,Z1869⟩,⟨Z2626,Z6276,Z2626,Z2626⟩⟩,⟨⟨Z320,Z3860,(R (R Z7693 u25 25) u89 89),Z320⟩,⟨(R u96 Z1241 96),Z5192,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2021,Z5684,Z2021,Z2021⟩,⟨Z2832,(R (R Z6509 u25 25) u89 89),Z2832,Z2832⟩⟩,⟨⟨Z588,Z4860,Z588,Z588⟩,⟨Z1519,Z5304,Z1519,Z1519⟩,⟨(R u105 Z2231 105),Z5842,(R u105 Z2231 105),(R u105 Z2231 105)⟩,⟨(R u57 Z3106 57),(R Z6690 u122 122),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z761,Z4966,Z761,Z761⟩,⟨(R u96 Z1653 96),Z5415,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2404 48),Z6088,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3352,Z6961,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z183,Z3645,Z7455,Z183⟩,⟨Z1114,Z5110,Z1114,Z1114⟩,⟨Z1934,Z5598,Z1934,Z1934⟩,⟨Z2672,Z6326,Z2672,Z2672⟩⟩,⟨⟨Z379,Z3882,(R (R Z7711 u25 25) u89 89),Z379⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z5231,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨(R u48 Z2050 48),Z5712,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2887,Z6538,Z2887,Z2887⟩⟩,⟨⟨Z628,Z4906,Z628,Z628⟩,⟨(R u96 Z1559 96),Z5339,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2275 112),Z5930,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3158,(R Z6758 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4989,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1755,Z5441,Z1755,Z1755⟩,⟨(R u112 Z2436 112),(R (R Z6128 u25 25) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3433,Z7069,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z247,Z3708,(R (R Z7516 u25 25) u89 89),Z247⟩,⟨Z1167,Z5134,Z1167,Z1167⟩,⟨Z1969,Z5619,Z1969,Z1969⟩,⟨(R (R Z2757 u50 50) u53 53),Z6363,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z472,Z4746,(R Z7815 u122 122),Z472⟩,⟨(R Z1410 u89 89),Z5255,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u105 (R Z2131 u97 97) 105),Z5754,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨(R u57 Z3000 57),Z6586,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4923,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1601 96),Z5369,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u105 Z2333 105),Z5990,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨(R Z3210 u122 122),Z6812,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨(R Z934 u81 81),Z5019,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1799,Z5488,Z1799,Z1799⟩,⟨(R u112 Z2474 112),(R Z6172 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3491,Z7150,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z292,Z3800,(R (R Z7582 u25 25) u89 89),Z292⟩,⟨Z1201,Z5158,Z1201,Z1201⟩,⟨Z1998,Z5642,Z1998,Z1998⟩,⟨Z2787,Z6414,Z2787,Z2787⟩⟩,⟨⟨Z542,Z4789,Z542,Z542⟩,⟨(R u96 Z1450 96),Z5274,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,Z5800,Z2189,Z2189⟩,⟨(R Z3047 u121 121),Z6656,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4940,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1636 32),Z5390,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2362 48),(R Z6034 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3264,Z6893,Z3264,Z3264⟩⟩,⟨⟨Z992,Z5058,Z992,Z992⟩,⟨Z1846,Z5526,Z1846,Z1846⟩,⟨(R u113 Z2551 113),(R Z6214 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3528,(R (R (R Z7246 u25 25) u74 74) u89 89),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3616,Z7401,Z141⟩,⟨Z1039,Z5083,Z1039,Z1039⟩,⟨(R u5 Z1875 5),Z5574,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨Z2647,(R Z6284 u122 122),Z2647,Z2647⟩⟩,⟨⟨Z346,Z3864,(R (R Z7697 u25 25) u89 89),Z346⟩,⟨(R u96 Z1247 96),Z5199,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2025,Z5691,Z2025,Z2025⟩,⟨(R Z2836 u117 117),(R (R Z6516 u25 25) u89 89),(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z600,Z4865,Z600,Z600⟩,⟨(R u32 Z1523 32),Z5317,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2242,Z5857,Z2242,Z2242⟩,⟨Z3115,Z6698,Z3115,Z3115⟩⟩,⟨⟨Z771,Z4970,Z771,Z771⟩,⟨(R u96 Z1657 96),Z5421,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2408 48),Z6094,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3393,Z6969,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z187,Z3654,Z7475,Z187⟩,⟨(R u85 Z1122 85),Z5118,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1950,Z5603,Z1950,Z1950⟩,⟨Z2676,(R Z6338 u122 122),Z2676,Z2676⟩⟩,⟨⟨Z385,Z3886,(R (R Z7722 u25 25) u89 89),Z385⟩,⟨Z1369,Z5237,Z1369,Z1369⟩,⟨(R u112 Z2065 112),Z5727,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2892,Z6552,Z2892,Z2892⟩⟩,⟨⟨(R u5 Z638 5),Z4910,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨Z1572,Z5345,Z1572,Z1572⟩,⟨(R u112 Z2285 112),Z5956,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3166,Z6784,Z3166,Z3166⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4994,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1760 u97 97),Z5457,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2458 48),Z6140,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3439,(R (R Z7096 u25 25) u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z261,Z3724,(R (R Z7520 u25 25) u89 89),Z261⟩,⟨(R u85 Z1177 85),Z5140,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1974,Z5625,Z1974,Z1974⟩,⟨Z2773,Z6378,Z2773,Z2773⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4751,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1419 32),Z5259,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2136,Z5767,Z2136,Z2136⟩,⟨Z3009,Z6597,Z3009,Z3009⟩⟩,⟨⟨Z676,Z4928,Z676,Z676⟩,⟨(R u96 Z1605 96),Z5375,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u105 Z2339 105),Z6006,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3232,(R (R Z6831 u25 25) u89 89),Z3232,Z3232⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5028,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5497,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2478 112),(R Z6182 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3498,(R Z7205 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3821,(R (R Z7586 u25 25) u89 89),(R Z296 u69 69)⟩,⟨(R u32 Z1210 32),Z5164,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2006,Z5658,Z2006,Z2006⟩,⟨Z2807,Z6428,Z2807,Z2807⟩⟩,⟨⟨Z551,Z4816,Z551,Z551⟩,⟨(R u96 Z1457 96),Z5288,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2210 u41 41),Z5817,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3052,(R Z6664 u122 122),Z3052,Z3052⟩⟩,⟨⟨Z735,Z4945,Z735,Z735⟩,⟨(R u32 Z1640 32),Z5396,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2376 112),Z6046,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6919,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1005,Z5062,Z1005,Z1005⟩,⟨Z1852,Z5540,Z1852,Z1852⟩,⟨(R u113 Z2558 113),(R Z6228 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3534,(R (R Z7296 u25 25) u89 89),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3620,(R (R Z7435 u25 25) u89 89),Z161⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5093,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5585,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6294,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z351 u67 67),Z3874,(R (R (R Z7702 u25 25) u89 89) u122 122),(R Z351 u67 67)⟩,⟨Z1324,Z5215,Z1324,Z1324⟩,⟨(R u48 Z2035 48),Z5696,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2841,(R (R (R Z6524 u25 25) u89 89) u122 122),Z2841,Z2841⟩⟩,⟨⟨(R Z614 u74 74),Z4880,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1533 32),Z5321,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2254 48),Z5868,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3141,(R Z6708 u122 122),Z3141,Z3141⟩⟩,⟨⟨Z775,Z4977,Z775,Z775⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5429,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R Z6104 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3399,(R (R Z6986 u25 25) u89 89),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3661,(R (R Z7490 u25 25) u89 89),(R Z191 u67 67)⟩,⟨(R u85 Z1127 85),Z5122,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1955,Z5609,Z1955,Z1955⟩,⟨Z2680,Z6346,Z2680,Z2680⟩⟩,⟨⟨Z400,Z4736,(R (R (R Z7727 u25 25) u89 89) u122 122),Z400⟩,⟨Z1385,Z5242,Z1385,Z1385⟩,⟨(R u112 Z2073 112),Z5738,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2947 57),Z6564,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z650,Z4915,Z650,Z650⟩,⟨(R u32 Z1576 32),Z5354,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2305,(R Z5964 u74 74),Z2305,Z2305⟩,⟨Z3181,Z6793,Z3181,Z3181⟩⟩,⟨⟨Z921,Z5000,Z921,Z921⟩,⟨Z1765,Z5465,Z1765,Z1765⟩,⟨(R u48 Z2464 48),Z6152,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3455,(R (R Z7120 u25 25) u89 89),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z284,Z3759,(R Z7528 u122 122),Z284⟩,⟨(R u85 Z1187 85),Z5144,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1989,Z5632,Z1989,Z1989⟩,⟨Z2777,(R Z6389 u122 122),Z2777,Z2777⟩⟩,⟨⟨Z518,Z4768,Z518,Z518⟩,⟨(R u32 Z1426 32),Z5263,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2156,Z5775,Z2156,Z2156⟩,⟨Z3033,Z6612,Z3033,Z3033⟩⟩,⟨⟨Z680,Z4932,Z680,Z680⟩,⟨(R u32 Z1627 32),Z5380,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2348,Z6014,Z2348,Z2348⟩,⟨Z3236,(R (R (R Z6836 u25 25) u89 89) u122 122),Z3236,Z3236⟩⟩,⟨⟨Z971,Z5037,Z971,Z971⟩,⟨Z1821,Z5511,Z1821,Z1821⟩,⟨(R u112 Z2482 112),(R Z6194 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3505,(R Z7221 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z300,Z3828,(R Z7594 u122 122),Z300⟩,⟨(R u32 Z1218 32),Z5176,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2013,Z5669,Z2013,Z2013⟩,⟨Z2818,Z6444,Z2818,Z2818⟩⟩,⟨⟨(R Z562 u67 67),Z4839,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1482,Z5293,Z1482,Z1482⟩,⟨(R u105 Z2218 105),Z5826,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3077,Z6673,Z3077,Z3077⟩⟩,⟨⟨Z739,Z4952,Z739,Z739⟩,⟨(R u96 Z1645 96),Z5404,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),Z6062,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6936,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1016,Z5066,Z1016,Z1016⟩,⟨Z1858,Z5547,Z1858,Z1858⟩,⟨(R u113 Z2604 113),Z6242,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3543,(R (R Z7343 u25 25) u89 89),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3579,(R (R Z7349 u25 25) u89 89),(R u65 Z62 65)⟩,⟨Z1027,Z5071,Z1027,Z1027⟩,⟨Z1866,Z5560,Z1866,Z1866⟩,⟨(R u113 Z2615 113),Z6270,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z309,Z3854,(R (R Z7689 u25 25) u89 89),Z309⟩,⟨(R u96 Z1235 96),Z5184,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2018,Z5679,Z2018,Z2018⟩,⟨Z2823,(R (R Z6500 u25 25) u89 89),Z2823,Z2823⟩⟩,⟨⟨Z573,Z4857,Z573,Z573⟩,⟨(R u85 Z1507 85),Z5301,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u105 Z2228 105),Z5837,(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨Z3103,Z6684,Z3103,Z3103⟩⟩,⟨⟨Z747,Z4958,Z747,Z747⟩,⟨(R u96 Z1650 96),Z5412,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2401,Z6084,Z2401,Z2401⟩,⟨Z3337,(R (R Z6948 u25 25) u89 89),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z179,Z3641,(R (R (R Z7441 u25 25) u89 89) u122 122),Z179⟩,⟨Z1095,Z5103,Z1095,Z1095⟩,⟨Z1924,Z5593,Z1924,Z1924⟩,⟨Z2669,Z6310,Z2669,Z2669⟩⟩,⟨⟨Z374,Z3879,(R (R Z7708 u25 25) u89 89),Z374⟩,⟨(R (R Z1354 u74 74) u89 89),Z5227,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2045 48),Z5705,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2866,Z6533,Z2866,Z2866⟩⟩,⟨⟨Z621,Z4903,Z621,Z621⟩,⟨(R u96 Z1548 96),Z5334,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2269 112),Z5879,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3155 u117 117),(R Z6750 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4983,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1752,Z5435,Z1752,Z1752⟩,⟨(R u112 Z2433 112),Z6116,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3428,(R (R Z6991 u25 25) u89 89),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3680,(R (R Z7512 u25 25) u89 89),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1140,Z5129,Z1140,Z1140⟩,⟨Z1960,Z5616,Z1960,Z1960⟩,⟨Z2754,(R (R Z6360 u25 25) u89 89),Z2754,Z2754⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4743,(R (R Z7732 u25 25) u89 89),(R u105 (R u65 Z447 65) 105)⟩,⟨(R Z1407 u89 89),Z5248,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u105 Z2116 105),Z5747,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨Z2962,Z6580,Z2962,Z2962⟩⟩,⟨⟨Z660,Z4920,Z660,Z660⟩,⟨(R u32 Z1582 32),Z5362,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u105 Z2327 105),Z5977,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨(R Z3206 u122 122),Z6804,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R Z931 u81 81),Z5013,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5476,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z6165,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3465,(R (R Z7126 u25 25) u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z289,Z3764,(R (R Z7578 u25 25) u89 89),Z289⟩,⟨Z1192,Z5151,Z1192,Z1192⟩,⟨Z1995,Z5637,Z1995,Z1995⟩,⟨(R Z2783 u117 117),(R (R Z6408 u25 25) u89 89),(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4779,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5269,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 Z2164 105),Z5787,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3044,Z6624,Z3044,Z3044⟩⟩,⟨⟨Z697,Z4937,Z697,Z697⟩,⟨(R u32 Z1632 32),Z5385,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2359 48),Z6026,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3260,Z6886,Z3260,Z3260⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5046,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1843,Z5519,Z1843,Z1843⟩,⟨(R u113 Z2506 113),(R Z6209 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3514,(R (R (R Z7243 u25 25) u74 74) u89 89),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3613,(R Z7359 u122 122),(R u65 Z68 65)⟩,⟨Z1036,Z5077,Z1036,Z1036⟩,⟨Z1870,Z5566,Z1870,Z1870⟩,⟨Z2628,Z6278,Z2628,Z2628⟩⟩,⟨⟨Z334,Z3861,(R (R (R Z7694 u25 25) u89 89) u122 122),Z334⟩,⟨(R u96 Z1242 96),Z5196,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2022,Z5685,Z2022,Z2022⟩,⟨Z2833,(R (R Z6510 u25 25) u89 89),Z2833,Z2833⟩⟩,⟨⟨Z590,Z4861,Z590,Z590⟩,⟨(R u32 Z1520 32),Z5305,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2232,Z5846,Z2232,Z2232⟩,⟨Z3108,(R Z6692 u122 122),Z3108,Z3108⟩⟩,⟨⟨Z765,Z4967,Z765,Z765⟩,⟨(R u96 Z1654 96),Z5416,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2405 48),(R Z6089 u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3357,Z6965,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z184,Z3647,Z7456,Z184⟩,⟨(R Z1117 u21 21),Z5113,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1943,Z5599,Z1943,Z1943⟩,⟨Z2673,Z6328,Z2673,Z2673⟩⟩,⟨⟨Z380,Z3883,(R (R Z7718 u25 25) u89 89),Z380⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),Z5233,(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨(R u112 Z2058 112),Z5713,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2888,Z6545,Z2888,Z2888⟩⟩,⟨⟨(R u5 Z632 5),Z4907,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1560 96),Z5342,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2279 112),Z5934,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3163,Z6765,Z3163,Z3163⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4990,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1756,Z5442,Z1756,Z1756⟩,⟨(R u112 Z2437 112),Z6130,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3434,(R (R Z7071 u25 25) u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u5 Z255 5),Z3710,(R (R Z7517 u25 25) u89 89),(R u5 Z255 5)⟩,⟨(R Z1172 u21 21),Z5137,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1971,Z5620,Z1971,Z1971⟩,⟨(R (R Z2759 u50 50) u53 53),Z6365,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z475,Z4747,Z7817,Z475⟩,⟨Z1411,Z5256,Z1411,Z1411⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),Z5760,(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨(R u57 Z3003 57),Z6588,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4924,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1602 96),Z5370,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u105 Z2334 105),Z5996,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3211,Z6813,Z3211,Z3211⟩⟩,⟨⟨Z936,Z5020,Z936,Z936⟩,⟨Z1808,Z5489,Z1808,Z1808⟩,⟨(R u112 Z2475 112),(R Z6174 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3493,(R (R (R Z7191 u25 25) u74 74) u89 89),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z293,Z3813,(R (R Z7583 u25 25) u89 89),Z293⟩,⟨(R u32 Z1203 32),Z5159,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2001,Z5648,Z2001,Z2001⟩,⟨Z2795,Z6418,Z2795,Z2795⟩⟩,⟨⟨Z544,Z4790,Z544,Z544⟩,⟨(R u96 Z1451 96),Z5280,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2206,Z5801,Z2206,Z2206⟩,⟨(R Z3048 u121 121),Z6660,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4942,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1637 32),Z5391,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2363 48),(R Z6036 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6895,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z993,Z5059,Z993,Z993⟩,⟨Z1847,Z5529,Z1847,Z1847⟩,⟨(R u113 Z2552 113),(R Z6216 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3530,(R (R (R Z7247 u25 25) u74 74) u89 89),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3617,Z7402,Z158⟩,⟨Z1040,Z5084,Z1040,Z1040⟩,⟨(R u5 Z1886 5),Z5575,(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨Z2648,Z6286,Z2648,Z2648⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3866,(R (R Z7699 u25 25) u89 89),(R (R Z347 u67 67) u69 69)⟩,⟨Z1250,Z5202,Z1250,Z1250⟩,⟨Z2027,Z5692,Z2027,Z2027⟩,⟨(R Z2837 u117 117),(R (R Z6518 u25 25) u89 89),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z611,Z4866,Z611,Z611⟩,⟨(R u32 Z1530 32),Z5318,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2248 48),Z5861,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u57 Z3118 57),Z6700,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z772,Z4971,Z772,Z772⟩,⟨(R u96 Z1658 96),Z5422,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2409 48),Z6098,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3394,(R (R Z6982 u25 25) u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3656,Z7479,(R Z188 u67 67)⟩,⟨(R u85 Z1124 85),Z5119,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1951,Z5606,Z1951,Z1951⟩,⟨Z2677,(R Z6340 u122 122),Z2677,Z2677⟩⟩,⟨⟨Z386,Z4733,(R (R (R Z7724 u25 25) u89 89) u122 122),Z386⟩,⟨Z1378,Z5238,Z1378,Z1378⟩,⟨(R u112 Z2067 112),Z5732,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 (R u49 Z2895 49) 57),Z6556,(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨Z645,Z4911,Z645,Z645⟩,⟨(R u32 Z1573 32),Z5346,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2286 112),Z5958,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3167,Z6787,Z3167,Z3167⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4995,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1761 u97 97),Z5459,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u48 Z2460 48),Z6146,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3451,Z7099,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z262,Z3739,(R (R Z7521 u25 25) u89 89),Z262⟩,⟨(R u85 Z1178 85),Z5141,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1975,Z5626,Z1975,Z1975⟩,⟨Z2774,Z6380,Z2774,Z2774⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4757,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1420 32),Z5260,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2153,Z5768,Z2153,Z2153⟩,⟨Z3018,Z6600,Z3018,Z3018⟩⟩,⟨⟨Z677,Z4929,Z677,Z677⟩,⟨(R u96 Z1606 96),Z5376,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u105 Z2340 105),Z6008,(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3233,(R (R Z6833 u25 25) u89 89),Z3233,Z3233⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5030,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5505,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2479 112),(R Z6184 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3500,(R Z7209 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3823,(R (R Z7587 u25 25) u89 89),(R Z297 u69 69)⟩,⟨(R u32 Z1212 32),Z5167,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2007,Z5661,Z2007,Z2007⟩,⟨(R (R Z2808 u51 51) u53 53),Z6436,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z557,Z4822,Z557,Z557⟩,⟨(R u96 Z1458 96),Z5289,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2212 u41 41),Z5822,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3054,Z6668,Z3054,Z3054⟩⟩,⟨⟨Z736,Z4946,Z736,Z736⟩,⟨(R u32 Z1642 32),Z5397,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),Z6048,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6921 u25 25) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1010,Z5063,Z1010,Z1010⟩,⟨Z1853,Z5542,Z1853,Z1853⟩,⟨(R Z2574 u122 122),Z6234,(R Z2574 u122 122),(R Z2574 u122 122)⟩,⟨Z3536,(R (R Z7309 u25 25) u89 89),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3632,(R (R Z7436 u25 25) u89 89),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5095,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5586,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6298,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3875,(R (R Z7703 u25 25) u89 89),(R (R Z352 u67 67) u69 69)⟩,⟨Z1325,Z5217,Z1325,Z1325⟩,⟨(R u48 Z2038 48),Z5697,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2861,(R (R Z6526 u25 25) u89 89),Z2861,Z2861⟩⟩,⟨⟨Z616,Z4882,Z616,Z616⟩,⟨(R u32 Z1534 32),Z5330,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2255 48),Z5869,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3147,Z6712,Z3147,Z3147⟩⟩,⟨⟨Z777,Z4978,Z777,Z777⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5430,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2429 112),Z6106,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3417,(R (R Z6987 u25 25) u89 89),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3663,Z7491,(R Z192 u67 67)⟩,⟨(R u85 Z1128 85),Z5125,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1956,Z5610,Z1956,Z1956⟩,⟨Z2734,Z6348,Z2734,Z2734⟩⟩,⟨⟨Z403,Z4738,(R (R Z7728 u25 25) u89 89),Z403⟩,⟨Z1394,Z5243,Z1394,Z1394⟩,⟨(R u112 Z2074 112),Z5743,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 Z2952 57),Z6569,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z651,Z4916,Z651,Z651⟩,⟨(R u32 Z1578 32),Z5356,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2310,Z5966,Z2310,Z2310⟩,⟨Z3182,(R (R Z6795 u25 25) u89 89),Z3182,Z3182⟩⟩,⟨⟨Z922,Z5001,Z922,Z922⟩,⟨Z1770,Z5466,Z1770,Z1770⟩,⟨(R u48 Z2465 48),Z6156,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3456,(R (R Z7122 u25 25) u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z285,Z3760,Z7529,Z285⟩,⟨(R u85 Z1188 85),Z5145,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1990,Z5633,Z1990,Z1990⟩,⟨Z2778,(R Z6390 u122 122),Z2778,Z2778⟩⟩,⟨⟨Z519,Z4772,Z519,Z519⟩,⟨(R u32 Z1430 32),Z5264,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2157 u41 41),Z5776,(R Z2157 u41 41),(R Z2157 u41 41)⟩,⟨Z3034,Z6614,Z3034,Z3034⟩⟩,⟨⟨Z690,Z4933,Z690,Z690⟩,⟨(R u32 Z1628 32),Z5381,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2349 48),Z6016,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3248,(R (R Z6837 u25 25) u89 89),Z3248,Z3248⟩⟩,⟨⟨Z980,Z5040,Z980,Z980⟩,⟨Z1822,Z5512,Z1822,Z1822⟩,⟨(R u112 Z2483 112),(R Z6197 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3506,(R (R (R Z7238 u25 25) u74 74) u89 89),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u5 Z302 5),Z3829,Z7595,(R u5 Z302 5)⟩,⟨(R u32 Z1219 32),Z5177,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2014,Z5670,Z2014,Z2014⟩,⟨Z2819,Z6448,Z2819,Z2819⟩⟩,⟨⟨(R Z563 u67 67),Z4843,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R Z1490 u21 21),Z5296,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u105 Z2219 105),Z5827,(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨Z3078,Z6676,Z3078,Z3078⟩⟩,⟨⟨Z740,Z4953,Z740,Z740⟩,⟨(R u96 Z1646 96),Z5405,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),Z6065,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3328,Z6937,Z3328,Z3328⟩⟩,⟨⟨Z1017,Z5067,Z1017,Z1017⟩,⟨Z1859,Z5548,Z1859,Z1859⟩,⟨(R u113 Z2605 113),Z6244,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3564,(R (R Z7344 u25 25) u89 89),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z64 65),Z3589,(R (R (R Z7350 u25 25) u89 89) u122 122),(R u65 Z64 65)⟩,⟨Z1029,Z5072,Z1029,Z1029⟩,⟨Z1867,Z5562,Z1867,Z1867⟩,⟨(R u113 Z2616 113),Z6272,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z310,Z3858,(R (R Z7691 u25 25) u89 89),Z310⟩,⟨(R u96 Z1236 96),Z5185,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2019,Z5681,Z2019,Z2019⟩,⟨Z2830,(R (R Z6502 u25 25) u89 89),Z2830,Z2830⟩⟩,⟨⟨Z574,Z4858,Z574,Z574⟩,⟨(R u85 Z1512 85),Z5302,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u105 Z2229 105),Z5838,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨(R Z3104 u122 122),Z6685,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z748,Z4959,Z748,Z748⟩,⟨(R u96 Z1651 96),Z5413,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2402 48),Z6085,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3339,Z6950,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z180,Z3642,(R (R Z7442 u25 25) u89 89),Z180⟩,⟨Z1107,Z5104,Z1107,Z1107⟩,⟨Z1930,Z5596,Z1930,Z1930⟩,⟨Z2670,Z6314,Z2670,Z2670⟩⟩,⟨⟨Z377,Z3880,(R (R (R Z7709 u25 25) u89 89) u122 122),Z377⟩,⟨(R (R Z1355 u89 89) u122 122),Z5228,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u48 Z2047 48),Z5706,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2867,Z6535,Z2867,Z2867⟩⟩,⟨⟨Z622,Z4904,Z622,Z622⟩,⟨(R u96 Z1549 96),Z5336,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2273 112),Z5883,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z6751 u74 74),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4984,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1753,Z5436,Z1753,Z1753⟩,⟨(R u112 Z2434 112),Z6118,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3430,(R (R (R Z7042 u25 25) u74 74) u89 89),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3686,(R (R Z7513 u25 25) u89 89),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1147,Z5132,Z1147,Z1147⟩,⟨Z1963,Z5617,Z1963,Z1963⟩,⟨(R (R Z2755 u50 50) u53 53),Z6361,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4744,Z7735,(R u105 (R u65 Z450 65) 105)⟩,⟨(R Z1408 u89 89),Z5250,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u105 Z2122 105),Z5748,(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨Z2965,Z6581,Z2965,Z2965⟩⟩,⟨⟨(R Z665 u69 69),Z4921,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1599 96),Z5363,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2329,Z5978,Z2329,Z2329⟩,⟨(R Z3207 u122 122),(R (R Z6807 u25 25) u89 89),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R Z932 u81 81),Z5014,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1796,Z5480,Z1796,Z1796⟩,⟨(R u112 Z2472 112),Z6168,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3488,(R (R Z7127 u25 25) u89 89),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z290,Z3793,(R (R Z7579 u25 25) u89 89),Z290⟩,⟨Z1193,Z5152,Z1193,Z1193⟩,⟨Z1996,Z5638,Z1996,Z1996⟩,⟨(R Z2784 u117 117),Z6409,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z539,Z4780,Z539,Z539⟩,⟨(R u96 Z1445 96),Z5271,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u105 Z2167 105),Z5788,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3045,Z6625,Z3045,Z3045⟩⟩,⟨⟨Z706,Z4938,Z706,Z706⟩,⟨(R u32 Z1633 32),Z5388,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2360 48),Z6030,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3261,Z6887,Z3261,Z3261⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5056,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1844,Z5520,Z1844,Z1844⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R Z6210 u74 74),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩,⟨Z3515,(R (R (R Z7244 u25 25) u74 74) u89 89),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3614,Z7360,(R u65 Z71 65)⟩,⟨Z1037,Z5078,Z1037,Z1037⟩,⟨Z1871,Z5570,Z1871,Z1871⟩,⟨Z2645,Z6280,Z2645,Z2645⟩⟩,⟨⟨Z335,Z3862,(R (R Z7695 u25 25) u89 89),Z335⟩,⟨(R u96 Z1244 96),Z5197,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2023,Z5686,Z2023,Z2023⟩,⟨(R Z2834 u117 117),(R (R Z6512 u25 25) u89 89),(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z591,Z4862,Z591,Z591⟩,⟨(R u32 Z1521 32),Z5306,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2235,Z5852,Z2235,Z2235⟩,⟨Z3109,Z6696,Z3109,Z3109⟩⟩,⟨⟨Z767,Z4968,Z767,Z767⟩,⟨(R u96 Z1655 96),Z5417,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2406 48),(R Z6090 u122 122),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3359,Z6966,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z185,Z3649,Z7457,Z185⟩,⟨(R Z1119 u21 21),Z5116,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1945,Z5601,Z1945,Z1945⟩,⟨Z2674,Z6330,Z2674,Z2674⟩⟩,⟨⟨Z382,Z3884,(R (R (R Z7720 u25 25) u89 89) u122 122),Z382⟩,⟨(R (R Z1359 u74 74) u122 122),Z5235,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R u112 Z2061 112),Z5714,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2890,Z6546,Z2890,Z2890⟩⟩,⟨⟨(R u5 Z633 5),Z4908,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1561 96),Z5343,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2280 112),(R Z5943 u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3164,(R (R Z6768 u25 25) u89 89),Z3164,Z3164⟩⟩,⟨⟨Z883,Z4992,Z883,Z883⟩,⟨Z1758,Z5453,Z1758,Z1758⟩,⟨(R u48 Z2456 48),Z6134,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3436,Z7076,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u5 Z256 5),Z3716,(R (R Z7518 u25 25) u89 89),(R u5 Z256 5)⟩,⟨Z1173,Z5138,Z1173,Z1173⟩,⟨Z1972,Z5623,Z1972,Z1972⟩,⟨Z2771,Z6366,Z2771,Z2771⟩⟩,⟨⟨Z478,Z4748,Z478,Z478⟩,⟨(R Z1412 u89 89),Z5257,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),Z5764,(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨Z3005,(R Z6592 u122 122),Z3005,Z3005⟩⟩,⟨⟨(R Z670 u69 69),Z4926,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1603 96),Z5373,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2335,Z5998,Z2335,Z2335⟩,⟨Z3222,(R (R Z6829 u25 25) u89 89),Z3222,Z3222⟩⟩,⟨⟨Z941,Z5022,Z941,Z941⟩,⟨(R Z1812 u97 97),Z5492,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2476 112),(R Z6178 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3495,(R Z7202 u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3817,(R (R Z7584 u25 25) u89 89),(R Z294 u69 69)⟩,⟨(R u32 Z1206 32),Z5160,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2002,Z5649,Z2002,Z2002⟩,⟨Z2796,Z6425,Z2796,Z2796⟩⟩,⟨⟨Z548,Z4803,Z548,Z548⟩,⟨(R u96 Z1452 96),Z5286,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2208,Z5815,Z2208,Z2208⟩,⟨(R Z3049 u121 121),(R Z6661 u122 122),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z721,Z4943,Z721,Z721⟩,⟨(R u32 Z1638 32),Z5393,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2364 48),Z6038,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6904 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z999,Z5060,Z999,Z999⟩,⟨Z1848,Z5535,Z1848,Z1848⟩,⟨(R u113 Z2554 113),(R Z6220 u74 74),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3531,(R Z7251 u74 74),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3618,(R (R Z7412 u25 25) u89 89),Z159⟩,⟨Z1041,Z5089,Z1041,Z1041⟩,⟨(R (R Z1892 u33 33) u53 53),Z5576,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6288,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3868,(R (R Z7700 u25 25) u89 89),(R (R Z348 u67 67) u69 69)⟩,⟨Z1321,Z5203,Z1321,Z1321⟩,⟨Z2028,Z5694,Z2028,Z2028⟩,⟨(R Z2839 u117 117),(R (R Z6520 u25 25) u89 89),(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨(R Z612 u74 74),Z4867,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1531 32),Z5319,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2249 48),Z5862,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3121,(R Z6705 u122 122),Z3121,Z3121⟩⟩,⟨⟨Z773,Z4972,Z773,Z773⟩,⟨Z1712,Z5423,Z1712,Z1712⟩,⟨(R u48 Z2410 48),Z6100,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3395,(R (R Z6983 u25 25) u89 89),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3658,(R Z7486 u122 122),(R Z189 u67 67)⟩,⟨(R u85 Z1125 85),Z5120,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1953,Z5607,Z1953,Z1953⟩,⟨Z2678,Z6342,Z2678,Z2678⟩⟩,⟨⟨Z391,Z4734,(R (R Z7725 u25 25) u89 89),Z391⟩,⟨Z1380,Z5240,Z1380,Z1380⟩,⟨(R u112 Z2070 112),Z5733,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 (R u49 Z2898 49) 57),(R Z6557 u122 122),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨Z647,Z4912,Z647,Z647⟩,⟨(R u32 Z1574 32),Z5348,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2287 112),Z5960,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3175,(R Z6790 u122 122),Z3175,Z3175⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4996,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1762 u97 97),Z5462,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u48 Z2461 48),Z6148,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3452,(R (R Z7118 u25 25) u89 89),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z263,Z3756,Z7522,Z263⟩,⟨(R u85 Z1185 85),Z5142,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1976,Z5628,Z1976,Z1976⟩,⟨Z2775,Z6381,Z2775,Z2775⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4758,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1424 32),Z5261,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2154,Z5772,Z2154,Z2154⟩,⟨Z3031,Z6606,Z3031,Z3031⟩⟩,⟨⟨Z678,Z4930,Z678,Z678⟩,⟨(R u96 Z1607 96),Z5377,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2341,Z6010,Z2341,Z2341⟩,⟨Z3234,(R (R Z6834 u25 25) u89 89),Z3234,Z3234⟩⟩,⟨⟨Z967,Z5035,Z967,Z967⟩,⟨(R (R Z1817 u67 67) u97 97),Z5508,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2480 112),(R (R (R Z6190 u25 25) u74 74) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3501,(R (R (R Z7216 u25 25) u74 74) u89 89),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3825,Z7588,(R Z298 u69 69)⟩,⟨(R u32 Z1215 32),Z5172,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2009,Z5666,Z2009,Z2009⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6437 u122 122),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R Z559 u67 67),Z4836,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1463,Z5291,Z1463,Z1463⟩,⟨Z2214,Z5824,Z2214,Z2214⟩,⟨Z3067,Z6670,Z3067,Z3067⟩⟩,⟨⟨Z737,Z4948,Z737,Z737⟩,⟨(R u96 Z1643 96),Z5398,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),Z6050,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6927,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1014,Z5064,Z1014,Z1014⟩,⟨Z1854,Z5543,Z1854,Z1854⟩,⟨(R u113 Z2602 113),Z6238,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3540,(R (R Z7321 u25 25) u89 89),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3633,(R (R Z7438 u25 25) u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5097,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5589,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2661,Z6300,Z2661,Z2661⟩⟩,⟨⟨Z353,Z3876,(R (R Z7704 u25 25) u89 89),Z353⟩,⟨Z1327,Z5223,Z1327,Z1327⟩,⟨(R u48 Z2039 48),Z5700,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2862,(R (R Z6528 u25 25) u89 89),Z2862,Z2862⟩⟩,⟨⟨(R Z617 u74 74),Z4883,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1535 32),Z5331,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2259 48),Z5870,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3152 u117 117) u121 121),Z6713,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4979,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5432,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z6110,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3418,(R (R Z6988 u25 25) u89 89),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3672,Z7492,(R u5 (R u1 Z195 1) 5)⟩,⟨(R u85 Z1129 85),Z5126,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1957,Z5611,Z1957,Z1957⟩,⟨Z2748,Z6349,Z2748,Z2748⟩⟩,⟨⟨Z404,Z4740,(R (R Z7729 u25 25) u89 89),Z404⟩,⟨Z1395,Z5245,Z1395,Z1395⟩,⟨(R u112 Z2076 112),Z5744,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2953 57),Z6570,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z654,Z4917,Z654,Z654⟩,⟨(R u32 Z1579 32),Z5357,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2311,Z5970,Z2311,Z2311⟩,⟨Z3184,Z6796,Z3184,Z3184⟩⟩,⟨⟨Z925,Z5006,Z925,Z925⟩,⟨(R (R Z1786 u33 33) u51 51),Z5472,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2466 48),(R Z6158 u122 122),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3460,(R (R Z7123 u25 25) u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z286,Z3761,Z7533,Z286⟩,⟨(R u85 Z1189 85),Z5146,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1991,Z5634,Z1991,Z1991⟩,⟨Z2780,(R Z6392 u122 122),Z2780,Z2780⟩⟩,⟨⟨Z522,Z4773,Z522,Z522⟩,⟨(R u32 Z1431 32),Z5265,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2158 u41 41),Z5777,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨Z3035,Z6616,Z3035,Z3035⟩⟩,⟨⟨Z692,Z4934,Z692,Z692⟩,⟨(R u32 Z1629 32),Z5382,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2350 48),(R Z6018 u122 122),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3249,(R (R Z6838 u25 25) u89 89),Z3249,Z3249⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5041,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1828,Z5513,Z1828,Z1828⟩,⟨(R u112 Z2484 112),(R Z6198 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3509,(R (R (R Z7239 u25 25) u74 74) u89 89),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u5 Z303 5),Z3830,Z7618,(R u5 Z303 5)⟩,⟨(R u32 Z1221 32),Z5178,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2015,Z5671,Z2015,Z2015⟩,⟨Z2820,(R (R Z6494 u25 25) u89 89),Z2820,Z2820⟩⟩,⟨⟨(R Z564 u67 67),Z4846,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u85 Z1500 85),Z5297,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2223,Z5832,Z2223,Z2223⟩,⟨(R Z3099 u122 122),(R Z6677 u122 122),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z741,Z4955,Z741,Z741⟩,⟨(R u96 Z1647 96),Z5407,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2388 112),Z6078,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3331,Z6940,Z3331,Z3331⟩⟩,⟨⟨Z1018,Z5068,Z1018,Z1018⟩,⟨Z1860,Z5550,Z1860,Z1860⟩,⟨(R u113 Z2612 113),(R (R Z6250 u25 25) u89 89),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3566,(R (R Z7345 u25 25) u89 89),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30167 ok30167)
