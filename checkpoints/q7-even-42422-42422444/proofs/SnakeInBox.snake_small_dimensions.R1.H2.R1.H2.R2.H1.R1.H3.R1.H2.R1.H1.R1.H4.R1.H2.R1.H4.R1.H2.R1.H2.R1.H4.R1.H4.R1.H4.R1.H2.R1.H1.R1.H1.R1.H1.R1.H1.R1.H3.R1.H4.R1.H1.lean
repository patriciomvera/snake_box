import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s10663 : Store4 := (node (node (node (node (node (lf 2113546) (lf 17114587295) (lf 8560181047596826542106) (lf 2113546)) (node (lf 17044242358287) (lf 3178761) (lf 134154512400466) (lf 17044242358287)) (node (lf 135801968418967) (lf 78074452492296) (lf 135801968418967) (lf 135801968418967)) (node (lf 14027448519) (lf 9076743917160580661260) (lf 14027448519) (lf 14027448519))) (node (node (lf 1812045835) (lf 15369543845) (lf 115459727441956) (lf 1812045835)) (node (lf 161631296618535) (lf 3326245) (lf 161631296618535) (lf 161631296618535)) (node (lf 12684992669) (lf 9002812823478508863496) (lf 12684992669) (lf 12684992669)) (node (lf 133055538430163) (lf 8560090969007209201678) (lf 133055538430163) (lf 133055538430163))) (node (node (lf 9961593105863934074890) (lf 1990867) (lf 127555295051826) (lf 9961593105863934074890)) (node (lf 483339) (lf 3293509) (lf 483339) (lf 483339)) (node (lf 178126521434181) (lf 7305550241306580729868) (lf 178126521434181) (lf 178126521434181)) (node (lf 47834326425623) (lf 1163278) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 12282224791) (lf 16980549821) (lf 1605700) (lf 12282224791)) (node (lf 133053122248883) (lf 3285391) (lf 133053122248883) (lf 133053122248883)) (node (lf 57729259970569) (lf 84671790792716) (lf 57729259970569) (lf 57729259970569)) (node (lf 14832853205) (lf 115458787917846) (lf 14832853205) (lf 14832853205)))) (node (node (node (lf 1630345) (lf 1810641) (lf 115459056353306) (lf 1630345)) (node (lf 999903581552427150) (lf 3211535) (lf 135255500439656) (lf 999903581552427150)) (node (lf 16711622837) (lf 82472499068936) (lf 16711622837) (lf 16711622837)) (node (lf 14966972559) (lf 135249326424076) (lf 14966972559) (lf 14966972559))) (node (node (lf 221195) (lf 16577781959) (lf 8560172046994641551398) (lf 221195)) (node (lf 26940786663461) (lf 3326247) (lf 26940786663461) (lf 26940786663461)) (node (lf 12819325087) (lf 108860778528776) (lf 12819325087) (lf 12819325087)) (node (lf 5704933445) (lf 107761669537806) (lf 5704933445) (lf 5704933445))) (node (node (lf 113811198828687) (lf 140204444672231) (lf 134152364916786) (lf 113811198828687)) (node (lf 3154436111) (lf 3260743) (lf 3154436111) (lf 3154436111)) (node (lf 125358554284229) (lf 78074720927756) (lf 125358554284229) (lf 125358554284229)) (node (lf 14564384969) (lf 9076897040647423164430) (lf 14564384969) (lf 14564384969))) (node (node (lf 1269787) (lf 3162371) (lf 9076897070334237114436) (lf 1269787)) (node (lf 3557187621) (lf 3187075) (lf 3557187621) (lf 3557187621)) (node (lf 14631420108) (lf 7305712370893166362636) (lf 14631420108) (lf 14631420108)) (node (lf 16980353237) (lf 127553416003606) (lf 16980353237) (lf 16980353237)))) (node (node (node (lf 1368215) (lf 1990885) (lf 1261594) (lf 1368215)) (node (lf 160531650773029) (lf 3178773) (lf 160531650773029) (lf 160531650773029)) (node (lf 12685107379) (lf 84671522357256) (lf 12685107379) (lf 12685107379)) (node (lf 14027448521) (lf 82472901722126) (lf 14027448521) (lf 14027448521))) (node (node (lf 9887797121270329483274) (lf 1621357445551554600) (lf 1359910) (lf 9887797121270329483274)) (node (lf 57727112224777) (lf 3277107) (lf 57727112224777) (lf 57727112224777)) (node (lf 17114325151) (lf 1114120) (lf 17114325151) (lf 17114325151)) (node (lf 121510330785989) (lf 108861181181966) (lf 121510330785989) (lf 121510330785989))) (node (node (lf 936845489248256140) (lf 9372058511608756486326) (lf 9002902928456405270596) (lf 936845489248256140)) (node (lf 11879686313) (lf 3195219) (lf 11879686313) (lf 11879686313)) (node (lf 179226167279687) (lf 7305586270103599759372) (lf 179226167279687) (lf 179226167279687)) (node (lf 1794139) (lf 97866601611286) (lf 1794139) (lf 1794139))) (node (node (lf 981886983952629915) (lf 3227907) (lf 1622086) (lf 981886983952629915)) (node (lf 134702322573477) (lf 7822230230848925761582) (lf 134702322573477) (lf 134702322573477)) (node (lf 1679437) (lf 97865930522636) (lf 1679437) (lf 1679437)) (node (lf 6376054815) (lf 135249997512726) (lf 6376054815) (lf 6376054815)))) (node (node (node (lf 1188989886728896521) (lf 15638241477) (lf 135250265948186) (lf 1188989886728896521)) (node (lf 125356406538405) (lf 3244315) (lf 125356406538405) (lf 125356406538405)) (node (lf 12685107373) (lf 7231925392399170682888) (lf 12685107373) (lf 12685107373)) (node (lf 185823237144659) (lf 90169483231246) (lf 185823237144659) (lf 185823237144659))) (node (node (lf 112161729937549) (lf 16443662547) (lf 108863597101106) (lf 112161729937549)) (node (lf 483373) (lf 3350935) (lf 483373) (lf 483373)) (node (lf 1548465) (lf 135249057988616) (lf 1548465) (lf 1548465)) (node (lf 1098999269653364932) (lf 9002956941965119864846) (lf 1098999269653364932) (lf 1098999269653364932))) (node (node (lf 151738242203672) (lf 139654890143962) (lf 9076743947946906239044) (lf 151738242203672)) (node (lf 168228903354419) (lf 3424599) (lf 168228903354419) (lf 168228903354419)) (node (lf 48933166964805) (lf 82472767504396) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827035) (lf 9002893895968383074326) (lf 1827035) (lf 1827035))) (node (node (lf 1946378253) (lf 3318163) (lf 127557442535506) (lf 1946378253)) (node (lf 30239992635415) (lf 5534662808028219293704) (lf 30239992635415) (lf 30239992635415)) (node (lf 13758931085) (lf 9002893890470824935436) (lf 13758931085) (lf 13758931085)) (node (lf 14967070879) (lf 8560172040397571784730) (lf 14967070879) (lf 14967070879))))) (node (node (node (node (lf 1171593) (lf 1585318752055656528) (lf 108861986488346) (lf 1171593)) (node (lf 87421577519247) (lf 3211529) (lf 1900648) (lf 87421577519247)) (node (lf 3825655861) (lf 9002650693891923230728) (lf 3825655861) (lf 3825655861)) (node (lf 14027448463) (lf 127552744914956) (lf 14027448463) (lf 14027448463))) (node (node (lf 106507) (lf 16577798375) (lf 127554355527716) (lf 106507)) (node (lf 161631833489447) (lf 3162407) (lf 161631833489447) (lf 161631833489447)) (node (lf 16980091053) (lf 8560172030501967134728) (lf 16980091053) (lf 16980091053)) (node (lf 133055538446547) (lf 97866064740366) (lf 133055538446547) (lf 133055538446547))) (node (node (lf 9961593105864873598986) (lf 1990835) (lf 1458226) (lf 9961593105864873598986)) (node (lf 1342104577880981514) (lf 3342661) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 178126521466949) (lf 7748272099076415275020) (lf 178126521466949) (lf 178126521466949)) (node (lf 65426781003799) (lf 134149948997646) (lf 65426781003799) (lf 65426781003799))) (node (node (lf 1253401) (lf 139104597278908) (lf 134153572876356) (lf 1253401)) (node (lf 133053390684339) (lf 3457393) (lf 133053390684339) (lf 133053390684339)) (node (lf 119310502109321) (lf 6567779557548658819084) (lf 119310502109321) (lf 119310502109321)) (node (lf 14832853197) (lf 115458787917846) (lf 14832853197) (lf 14832853197)))) (node (node (node (lf 1237135) (lf 1777873) (lf 115459056353306) (lf 1237135)) (node (lf 1351717) (lf 3244303) (lf 1998964) (lf 1351717)) (node (lf 1531963) (lf 7231817306008113594376) (lf 1531963) (lf 1531963)) (node (lf 999913480378695822) (lf 135249326424076) (lf 999913480378695822) (lf 999913480378695822))) (node (node (lf 1155085) (lf 16577781927) (lf 107763280150566) (lf 1155085)) (node (lf 22542605918217) (lf 3309867) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114325179) (lf 115457848393736) (lf 17114325179) (lf 17114325179)) (node (lf 7852433491) (lf 107761669537806) (lf 7852433491) (lf 7852433491))) (node (node (lf 1187857) (lf 9372063017957968363702) (lf 135251876560946) (lf 1187857)) (node (lf 96768768655502) (lf 3293511) (lf 96768768655502) (lf 96768768655502)) (node (lf 125358554316997) (lf 9002650696090946486284) (lf 125358554316997) (lf 125358554316997)) (node (lf 16711885015) (lf 84672461881366) (lf 16711885015) (lf 16711885015))) (node (node (lf 10404369013426366930954) (lf 3187075) (lf 115462009143366) (lf 10404369013426366930954)) (node (lf 64324987412517) (lf 3219847) (lf 64324987412517) (lf 64324987412517)) (node (lf 1687756) (lf 7748434228663000907788) (lf 1687756) (lf 1687756)) (node (lf 16980353229) (lf 1228822) (lf 16980353229) (lf 16980353229)))) (node (node (node (lf 1630359) (lf 1990887) (lf 134150754304026) (lf 1630359)) (node (lf 160532187643941) (lf 3277077) (lf 160532187643941) (lf 160532187643941)) (node (lf 12819325107) (lf 84671522357256) (lf 12819325107) (lf 12819325107)) (node (lf 14027432137) (lf 84671925010446) (lf 14027432137) (lf 14027432137))) (node (node (lf 9887797121271134789642) (lf 202317723467824) (lf 134151559610406) (lf 9887797121271134789642)) (node (lf 128104447385737) (lf 3309875) (lf 128104447385737) (lf 128104447385737)) (node (lf 1441185969646010416) (lf 134149546344456) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 134704470319301) (lf 108861181181966) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 936845489248256136) (lf 136905775554777) (lf 115461874925636) (lf 936845489248256136)) (node (lf 11879686289) (lf 3277139) (lf 11879686289) (lf 11879686289)) (node (lf 179226167328839) (lf 7748308127873434304524) (lf 179226167328839) (lf 179226167328839)) (node (lf 51133398278171) (lf 97866601611286) (lf 51133398278171) (lf 51133398278171))) (node (node (lf 119859250954395) (lf 3260675) (lf 134153707094086) (lf 119859250954395)) (node (lf 1098979476296319140) (lf 6567671468958578475016) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14027432133) (lf 9002812825677532119052) (lf 14027432133) (lf 14027432133)) (node (lf 14967070935) (lf 90170288537626) (lf 14967070935) (lf 14967070935)))) (node (node (node (lf 1188989886728962057) (lf 15638241445) (lf 7231871364596804927524) (lf 1188989886728962057)) (node (lf 125356406571173) (lf 3277083) (lf 125356406571173) (lf 125356406571173)) (node (lf 12685107357) (lf 7305712368694143107080) (lf 12685107357) (lf 12685107357)) (node (lf 185823505580115) (lf 7231925395697705566222) (lf 185823505580115) (lf 185823505580115))) (node (node (lf 112161730035853) (lf 16443662515) (lf 115460666966066) (lf 112161730035853)) (node (lf 368651) (lf 3408193) (lf 368651) (lf 368651)) (node (lf 104466222612656) (lf 5682236762817187397644) (lf 104466222612656) (lf 104466222612656)) (node (lf 1761367) (lf 9076743918260092289038) (lf 1761367) (lf 1761367))) (node (node (lf 151738242203676) (lf 139654890143930) (lf 127556503011396) (lf 151738242203676)) (node (lf 168229171789875) (lf 3318163) (lf 168229171789875) (lf 168229171789875)) (node (lf 57729259987013) (lf 6567734521552385032204) (lf 57729259987013) (lf 57729259987013)) (node (lf 1794259) (lf 7748524306153106620438) (lf 1794259) (lf 1794259))) (node (node (lf 120958896808090) (lf 3326211) (lf 1720402) (lf 120958896808090)) (node (lf 65424633258023) (lf 6567680476157833232392) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832738445) (lf 108861046964236) (lf 14832738445) (lf 14832738445)) (node (lf 14967038159) (lf 107762474844186) (lf 14967038159) (lf 14967038159))))) (node (node (node (node (lf 1237129) (lf 1827037) (lf 108861986488346) (lf 1237129)) (node (lf 855771350710796430) (lf 3326217) (lf 134155988795496) (lf 855771350710796430)) (node (lf 12416639145) (lf 7748308125674411048968) (lf 12416639145) (lf 12416639145)) (node (lf 14966972615) (lf 127552744914956) (lf 14966972615) (lf 14966972615))) (node (node (lf 1812062219) (lf 15638257863) (lf 1343524) (lf 1812062219)) (node (lf 161631833538599) (lf 3211559) (lf 161631833538599) (lf 161631833538599)) (node (lf 4228341815) (lf 107761266884616) (lf 4228341815) (lf 4228341815)) (node (lf 1744981) (lf 97866064740366) (lf 1744981) (lf 1744981))) (node (node (lf 13892722831) (lf 16309182643) (lf 134152364916786) (lf 13892722831)) (node (lf 3020201997) (lf 3162439) (lf 3020201997) (lf 3020201997)) (node (lf 116561924391109) (lf 8559928838321111941132) (lf 116561924391109) (lf 116561924391109)) (node (lf 103367511432038939215151126) (lf 134149948997646) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 1677910025) (lf 17114783967) (lf 134153572876356) (lf 1677910025)) (node (lf 133053390700723) (lf 3252619) (lf 133053390700723) (lf 133053390700723)) (node (lf 128106595131529) (lf 9002749775282748817420) (lf 128106595131529) (lf 128106595131529)) (node (lf 14832853149) (lf 9002956946363166375958) (lf 14832853149) (lf 14832853149)))) (node (node (node (lf 1368207) (lf 122060556402896) (lf 127553684439066) (lf 1368207)) (node (lf 29140078370853) (lf 3293455) (lf 2015350) (lf 29140078370853)) (node (lf 3959840795) (lf 7305604282303086018568) (lf 3959840795) (lf 3959840795)) (node (lf 7583965201) (lf 6567716508253387145230) (lf 7583965201) (lf 7583965201))) (node (node (lf 42334217707533) (lf 1108013067185733798) (lf 115459861659686) (lf 42334217707533)) (node (lf 57727112241189) (lf 3162419) (lf 57727112241189) (lf 57727112241189)) (node (lf 12819292319) (lf 127552476479496) (lf 12819292319) (lf 12819292319)) (node (lf 7852433477) (lf 9002893891570336563214) (lf 7852433477) (lf 7852433477))) (node (node (lf 9346855575561) (lf 9372063017957968232630) (lf 108864805060676) (lf 9346855575561)) (node (lf 104465350049934) (lf 3342663) (lf 104465350049934) (lf 104465350049934)) (node (lf 1630279) (lf 9076437672385918910476) (lf 1630279) (lf 1630279)) (node (lf 14564368585) (lf 84672461881366) (lf 14564368585) (lf 14564368585))) (node (node (lf 10404369013426501148682) (lf 3195139) (lf 115462009143366) (lf 10404369013426501148682)) (node (lf 7852171315) (lf 3416479) (lf 7852171315) (lf 7852171315)) (node (lf 1786060) (lf 8560090967907697573900) (lf 1786060) (lf 1786060)) (node (lf 14832738461) (lf 134150485868566) (lf 14832738461) (lf 14832738461)))) (node (node (node (lf 1630375) (lf 16242229476) (lf 135250265948186) (lf 1630375)) (node (lf 160532187676709) (lf 3277079) (lf 160532187676709) (lf 160532187676709)) (node (lf 12550824091) (lf 7231862342004387381256) (lf 12550824091) (lf 12550824091)) (node (lf 14027432081) (lf 84671925010446) (lf 14027432081) (lf 14027432081))) (node (node (lf 112711552868493) (lf 16577896691) (lf 107764085456946) (lf 112711552868493)) (node (lf 3154485259) (lf 3326259) (lf 3154485259) (lf 3154485259)) (node (lf 1564849) (lf 135249057988616) (lf 1564849) (lf 1564849)) (node (lf 1098999269854716114) (lf 115458251046926) (lf 1098999269854716114) (lf 1098999269854716114))) (node (node (lf 5704687641) (lf 1121530463204868280) (lf 115461874925636) (lf 5704687641)) (node (lf 1466419) (lf 3293523) (lf 1466419) (lf 1466419)) (node (lf 1646665) (lf 8559964867118130970636) (lf 1646665) (lf 1646665)) (node (lf 14832853203) (lf 7748515298953851863062) (lf 14832853203) (lf 14832853203))) (node (node (lf 119859250970779) (lf 3285391) (lf 135253218738246) (lf 119859250970779)) (node (lf 1098981675319574692) (lf 76974940848136) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14027432077) (lf 7748515293456293724172) (lf 14027432077) (lf 14027432077)) (node (lf 14967070927) (lf 91269800181786) (lf 14967070927) (lf 14967070927)))) (node (node (node (lf 900812294652559497) (lf 16443547845) (lf 8560172045895129923620) (lf 900812294652559497)) (node (lf 1368103) (lf 3178789) (lf 1368103) (lf 1368103)) (node (lf 16980091067) (lf 97865662087176) (lf 16980091067) (lf 16980091067)) (node (lf 185823505596499) (lf 7305712371992677990414) (lf 185823505596499) (lf 185823505596499))) (node (node (lf 1171471) (lf 2023667) (lf 115460666966066) (lf 1171471)) (node (lf 483375) (lf 3178821) (lf 483375) (lf 483375)) (node (lf 1613893) (lf 6567680478356856487948) (lf 1613893) (lf 1613893)) (node (lf 48934106587207) (lf 127552879132686) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 1252047979033067543) (lf 138554707230906) (lf 127556503011396) (lf 1252047979033067543)) (node (lf 168229171806259) (lf 3473761) (lf 168229171806259) (lf 168229171806259)) (node (lf 40136939708425) (lf 7231817308207136849932) (lf 40136939708425) (lf 40136939708425)) (node (lf 14698569883) (lf 108861718052886) (lf 14698569883) (lf 14698569883))) (node (node (lf 120958896808076) (lf 3350935) (lf 134154512400466) (lf 120958896808076)) (node (lf 65424633159703) (lf 7748272096877392019464) (lf 65424633159703) (lf 65424633159703)) (node (lf 990906280989720716) (lf 115458116829196) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17114587351) (lf 107762474844186) (lf 17114587351) (lf 17114587351))))) (node (node (node (node (lf 1368201) (lf 1810649) (lf 9002902905366661087258) (lf 1368201)) (node (lf 999886538786652302) (lf 3244301) (lf 134155988795496) (lf 999886538786652302)) (node (lf 12416622745) (lf 8559964864919107715080) (lf 12416622745) (lf 12416622745)) (node (lf 13893165199) (lf 1146892) (lf 13893165199) (lf 13893165199))) (node (node (lf 122891) (lf 15638257831) (lf 134151425392676) (lf 122891)) (node (lf 1384489) (lf 3309863) (lf 1384489) (lf 1384489)) (node (lf 12819325111) (lf 108860778528776) (lf 12819325111) (lf 12819325111)) (node (lf 64327135158341) (lf 9002812826777043746830) (lf 64327135158341) (lf 64327135158341))) (node (node (lf 13892837519) (lf 9298276040563618513076) (lf 135251876560946) (lf 13892837519)) (node (lf 103365905588364) (lf 3211591) (lf 103365905588364) (lf 103365905588364)) (node (lf 125358017413317) (lf 78074720927756) (lf 125358017413317) (lf 125358017413317)) (node (lf 14564384981) (lf 135249460641806) (lf 14564384981) (lf 14564384981))) (node (node (lf 118759605084310) (lf 140204243140798) (lf 135253084520516) (lf 118759605084310)) (node (lf 1482805) (lf 3449251) (lf 1482805) (lf 1482805)) (node (lf 14698537165) (lf 7231925394598193938444) (lf 14698537165) (lf 14698537165)) (node (lf 14832804045) (lf 127553416003606) (lf 14832804045) (lf 14832804045)))) (node (node (node (lf 1630351) (lf 1892581) (lf 127553684439066) (lf 1630351)) (node (lf 1315079681447624741) (lf 3440913) (lf 135256305746036) (lf 1315079681447624741)) (node (lf 11584834534455804051482) (lf 8559982879317617229832) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14027448525) (lf 7748308128972945932302) (lf 14027448525) (lf 14027448525))) (node (node (lf 9887652997286160605194) (lf 1908841) (lf 127554489745446) (lf 9887652997286160605194)) (node (lf 57727112241161) (lf 3195187) (lf 57727112241161) (lf 57727112241161)) (node (lf 17114325175) (lf 127552476479496) (lf 17114325175) (lf 17114325175)) (node (lf 119311307530437) (lf 9076680867865308987406) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 10035389090457605734408) (lf 9372063017957162926262) (lf 108864805060676) (lf 10035389090457605734408)) (node (lf 7583703057) (lf 3162451) (lf 7583703057) (lf 7583703057)) (node (lf 179225630408775) (lf 7231799293808627335180) (lf 179225630408775) (lf 179225630408775)) (node (lf 14564368537) (lf 90170020102166) (lf 14564368537) (lf 14564368537))) (node (node (lf 119857371906203) (lf 3219847) (lf 127556637229126) (lf 119857371906203)) (node (lf 7852171301) (lf 7822203200455068467230) (lf 7852171301) (lf 7852171301)) (node (lf 1786062) (lf 97865930522636) (lf 1786062) (lf 1786062)) (node (lf 6376087639) (lf 134150485868566) (lf 6376087639) (lf 6376087639)))) (node (node (node (lf 22541666230281) (lf 16443580645) (lf 134150754304026) (lf 22541666230281)) (node (lf 125355869667493) (lf 3326231) (lf 125355869667493) (lf 125355869667493)) (node (lf 4094124085) (lf 7231871349203642138632) (lf 4094124085) (lf 4094124085)) (node (lf 1728595) (lf 7748371179367729233934) (lf 1728595) (lf 1728595))) (node (node (lf 112160656195725) (lf 2007283) (lf 107764085456946) (lf 112160656195725)) (node (lf 3959791627) (lf 3391803) (lf 3959791627) (lf 3959791627)) (node (lf 1548473) (lf 134149546344456) (lf 1548473) (lf 1548473)) (node (lf 1098997070630109380) (lf 115458251046926) (lf 1098997070630109380) (lf 1098997070630109380))) (node (node (lf 151738242007064) (lf 17114554555) (lf 9002956971651933814852) (lf 151738242007064)) (node (lf 32439284441139) (lf 3342675) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535120453701) (lf 82472767504396) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810651) (lf 107762206408726) (lf 1810651) (lf 1810651))) (node (node (lf 1286173) (lf 3293443) (lf 127557442535506) (lf 1286173)) (node (lf 1499191) (lf 9076428662987640897544) (lf 1499191) (lf 1499191)) (node (lf 14832738501) (lf 107761535320076) (lf 14832738501) (lf 14832738501)) (node (lf 17114587355) (lf 97866870046746) (lf 17114587355) (lf 17114587355)))) (node (node (node (lf 1006739467) (lf 16443547813) (lf 108862657576996) (lf 1006739467)) (node (lf 30239724216359) (lf 3309861) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980091061) (lf 97865662087176) (lf 16980091061) (lf 16980091061)) (node (lf 133055269994707) (lf 7748434229762512535566) (lf 133055269994707) (lf 133055269994707))) (node (node (lf 9961448981879765196810) (lf 16577880243) (lf 127555295051826) (lf 9961448981879765196810)) (node (lf 385035) (lf 3195205) (lf 385035) (lf 385035)) (node (lf 178125984563269) (lf 7231763265011608305676) (lf 178125984563269) (lf 178125984563269)) (node (lf 65426781003847) (lf 127552879132686) (lf 65426781003847) (lf 65426781003847))) (node (node (lf 1252047979033116695) (lf 139654218858682) (lf 9003056050843736145988) (lf 1252047979033116695)) (node (lf 1089973376620331187) (lf 3211625) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 57729259986953) (lf 84671790792716) (lf 57729259986953) (lf 57729259986953)) (node (lf 1794203) (lf 108861718052886) (lf 1794203) (lf 1794203))) (node (node (lf 1302559) (lf 3482023) (lf 135254024044626) (lf 1302559)) (node (lf 135801968418983) (lf 78074452492296) (lf 135801968418983) (lf 135801968418983)) (node (lf 1695823) (lf 115458116829196) (lf 1695823) (lf 1695823)) (node (lf 17114587343) (lf 9002893898167406329882) (lf 17114587343) (lf 17114587343))))))
set_option maxRecDepth 524288 in
private def p10663 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x121607c82e0850303e4140447d835a064222dc3bd042e0f0a219c0b109d9109e237821708e509560ef816c82eb09540ec81d702e909560b7825502d904c60d5819a810f116c10e82190909021604380850262097a211c42708450fb61f683e6885f10bc10b8432884f086c10f84848847109c10b842288ef11f423b43ed842e0fb21adc02300520d6a222c1ad057910fe21f8217088913fe01180c5093913f62068217082511f610b847c89f702b4268418d8356063215dc0c50575063601080ef0319065615e800102e20b5c0ca816c83e706ac0f944f9804209da0fdc0ed03f502de05b8000895303ac01380b984ee127415980b9095113de0ef816e89db03a404944db81d207ea269c15b059a0b0c0a784eb09a5116e231821708b50b16162819c899f029c0e7419d859a0b5c0ce42d3835203a4169405981da0162251c0b109410ae615c84da832706b423e4161835613b2032c0290515006e0d480b100ca05840c881930035054e0e0815285d305fc251426b84d606420bac175041a06040b54255830a05d2084c10904a90a96152819882870ba40a1428b82ba133a0bac175051507ee08680da83f305bc08281fa810f07e4043427584ea036a090c037024200e227ac1db03410e9e07780e9074d08260a18209033513ce0ff818a83c307840f3816c89df06b40d483b8833b054c0bf819d02dd128e25181408373076c07a80d302dd06de0dc8207036d0a5e014810d04ea12a2145c17b041909360b5816f02e2074414b420983a20a2a100c1c1024e13ba04dc21f0135040e08b8102839308f4126418f839205aa0a2c18f028906d612281a2826304c4100419182c205020a2c209041606440a38145043a06d2080c23f020203820c6c4ad052209a2067c22b04290336067818d01990a2e0b8816c83cb06fc145413383ca04ca276c273033513460628090858b0094000412780520002082c16d031e05ba04dc1270136041425e40d3831e0904069824109a213b40d042ad84460b9a142c2ad01b50a0613a80dc84030804044427182f209c2127c22b096d07d6140801883e707040cc41ed844202620e6c15d05890726110824f02da051c0e681f503c2131a08cc1f3023101f60f6807c83270a14161413b83b6134208cc1c90325041608280d1023204ea278c1ad02810a5e14b814289df0b5c0cc42cf804e000214bc2cf0335017e02f8153052e0b32276c1c703f707ec106424d8202093412b80e489af090c07141e38486038209bc0f909ad04ce090807a82070494081813281eb076c0b640d383c6079c0d0403b807600dc069805281e703d409b80f289d705c40bf816a89d3007c13b44e7814e0262272c0af0141138e24f830c80830a2402044e1804e0102146c28d053d137e0bc816a851703ec14544dd815a028226dc0ef01250a8e05680910546028226cc02504ed00c600f803089af09e405144bb82b60b12251c4bb029d0b160a784a30589070e0e1819889ab09ec25241cf81f6028a06cc0fb01b1019e0e78066899b03ec05180a7099a0262187c15d061d05460df8150832b07440cd4051832a014225cc1650971047612f8259023a098a269c15b027d134612081a28947128c09f44cf84d604fa266c0e701b10ffe0d583fe898308dc10b8214861b02ac04842ed84860b9a175c0c9014906760e8819c85cf086410a40df81ce042c06f42e582c20c32170c2770566036202ac0d900aa066216fc0ed01b10b76110809a825b04b404442d982ba054216ac0b101210ae616a829e80630134252827b00610ab61568094856f08dc260427f8232031a127c221029508ce127826c819b08cc13f80cc80030ae400042b585720ad214bc2b9052d0a1615c828485370b9c16c429385da0ada143c2e105350a0e170829284f70b94143420385d60b7a09ac2eb0505033616e8202800309ec00040cb819604d406644978472085216dc497029d0a3616d828c8997124415f44c983821262259c08300e9093e175824e851712cc0524271841e051a021c043000209c4145405181a601420fbc1f704cd064e0c981e304190b8e10c82e2898f064410644c5846a085c261c2230429130610e8214897f08840a444bd843e0262171c165028d0b4e0a182d3012509fe13f82e2812f02cc04b44bb89460b12174c2c305420252169c29f05830b6c16042c784860454072427380020b4c170827285030ba414042bb81de0252127c2c702a1059e0c881f5049e08340b381cd0295093e0f081e3029504ce15d8132849b0934109824e85330b9414c44b98432052225bc23d042912d61218214810b04a404242cb85ca0a2a14ac2e105290aa616d82ca85470a74151427d84fa0aa2259c2a902a609f4166428985d60a22137c26f014912c601282b1821a12ac13ac2b104ea12be1398000857b050c135c2bd04d609a61348000854309f415042cf89460b3a24ec001093a0252148c2e9052101ae010807900d50b5616d82d4854b0b5416d82b284df0a9413782af01b912b603c805a895703ec06e42ad855a0a76174829c895303ac06d44a785c20ac2138c2e504e11296138800089470ba415e4495814a09e624a82a484ef09e413b80008943024c24fc001093b0a741748268893701e4019449982a6125e163849584de09b6136800089270bac163449185d60a92125c22b0495) (ReplayFast.packedGroup 6 0x68401480dd004a041c0c18478804b037401481a1004a131411a8109020e06d413b8112836b0e7c14b83b882270a9c13f82970875009606e8029034204240128113020f04ec09281bb034a041a089c39f05620eea012c0290342009408480dd013a01a4118410981ba00a40d08109076a06840148277054e042406e82eb01ee0df410581e28213076c0f081a5036a06ec083c499020e0af2012c13b024a06ec0d28499004a041e0bf8171020d03c60788113021103760148277053e0aac1598213040e096406e80ad04a103761d08345021a1344062809f81ba027c0614259840e084c123c02904ee0aac15381d5015a032412380c50709088e1e382b10749084e1038029014602b4241420b81ce13fa103c0290002081c1e08223096e00a413b81a7054e09fa103c1a1005201ee00080a1091900ee105820702f201ec01d4093832e0e9c277821301250686238800f04b211c400483c1034208ea12cc47104b207ac112800f028e118409384c10509096612c8471001e00a413081eb08e209c4007802904b21304143846105da09f41e28297074909f613e829706e2085c18f42878982049c0078285834e09f41e2427f81921374028427d898208bc02884b7096a123c258844884e311c4007827084f300a413b829f034213441c2427184b211c4112802904c309dc14f8261015a13ec11d834884c3068411d83be84bb06840514259801211c2128c029012309dc14f80ef0121091e061810d0881059e0228036828f05e426f816d0432059c0a3421385420822107c3b104fa0c9a051c27709420a9c07380a301ee078a0e3c20f04e205e412884de83070dfc0c183b682fb02b411d4025804a0af2095c1050426088c0e3817d04ba0964102812a83d706e423d410189c60c4a06cc0e7020101f611082a50442036403e815083d303ec170827701ce0a9c26784bc83bb086c26141918322132c27241c782da04140f54183818a07a202ec18300b900e60e380388397034413f418182ee06c408384c7028d05de0bb818083470774284416982d2068c0e580b1085108c6216843b08120ac423f41cb8156068a0cec0af046104be07484fe82530324272411f846e0984123411183820b12078c1cb023e0442050c1bf033901b6031801c80a30284161808700da00a401384fd08b603c4007800308ee109c028815d03520502036c285085e04bc02880a1010e0844001845b000a03241f68277095e12541538287087e029407b80e5021609e423b80f1025201b427e4285825e001c0284217818a138a097c21708b6108c097842f04fb02ac11d412f825e0054213427983520822097c0a105860b340978086842f028416182cd010e003c213812f82ba04ba050c423054209f410b842f04f2014418680ab014202d40004279859e000c22d4217859e003422d40518666085c1964035806a0142133c21f092d08ee01380c90475083620f821b08dd01b60e8806c8313084408e405d8312083202ac05500b9030606080bb0509098e056849f09d904c615c8130810302041774245875603242154199868603141cb40e381fe038a089c2430225049612084f481df0e64062834681ab03540cc80ef06c5040e092810282d3068c19180ad062d041e0ed816881ab0354076819880cf00740838066836706cc1ec81a907c906ce0d581ad07a9068e18a841d015e106a0d0c0ab015a0cba0ccc36501d20dca0c0c173041904ce0ad84f0822f06cc28540cf8302033a01cc1b1041900de01b8133007104260848258821f029c0f6406b804201aa081c11701ae040c149810e823709cc0cc407d834a0912037c07500de046c03e40898112056c187408985ca1002039c06f011201ca0a7c2a9058204be0a784eb027d03c610881dd034608440ee80f1034104a60da80f103c1044e089825f025e0392044c129011103f620c83cd01fa0fd2128c16702d9063e0bc818e823306cc08c424b815608ea0ebc1d702d9064e12581a90325092e22981ab08c5015615782d100a9087607480ef0641033e0b9816a807f08740674017802e00fa019c4d5006509160aa84be847709e4050406b80d60a64252422781f60b7a0fbc22705cd07a606482a283ab0324050409984360262070c23f01c1072e13181d503d20782084c26703ee07f40da40e3847e092c07181cb0211025e10d80968223044426b4239804609b20fcc225042901b6012806c83c309140d040f183c207e2071c23f01fe08ac128409b847603c4070809b01c5046611c819f043a0462285c23903411426109816d0342068c0f381f9838e07e2283c15f05b504660a4814b02320682282c18709ed011e0238074824703e412681228a07042c03a42818192009c24a4123850202f424a402d81a2048c0634019805a0062273c029032b06a40ca4229845212da266c2270981129e11284c0813302cc04c420985ae0b0c10442e981f60baa05bc2e9016d0ac601482b0854b0b2416684a704df09f426640d9837e03620d3c2d70586069c1044235844612da06cc23503320b4416b8491056a036407380d709cd08d60df82a50955033e11a80ce849b030405f826e81b703241db40b783520932036c08100d9025615082b5012a02dc06d450181560caa273c4e7014504ae095826683d707ac0be449581f212521f3c1a904d50f3e1f3821b079d)) (q (ReplayFast.packedGroup 6 0x5fc0e684bb00920bfc06482cf03ca069c0288335046a0cb2024c1cd0639006e00e801b001613dc0c380470095006e019801d04aa05e4024846100c209540bc81710096002402e84a700be02ac16980ab04760e3400d83a080bf0c7c09182f9060e009c131405d80ba02ac11d809280bb065c10e805d024602540d9820880bb0bec19080270889012e21c812307b901260028013041d007602e83f30066012400e805d00660124025814d02f205b40ec84df032e05140c5404b803a05e40b681c7056e07440a3803b0802101c056813080930174024805f07f6000c188804b0176015a02fc069009301741fd805d00920e5404e8027059e09dc02b84d3034e0a9c175827f06260014206823501f9012602483fd072a009c167826d034e1244174827f082a08a4201404987ee0ff41ca8243004e0324167826d034e124426e827f042a103c112840480671094019804900be13dc03c800b070e05fc011849904ee06fc0e0829f09f60fa403683f080f300cc03ac00f08e1017e02e83610066017401180c500060402024c03300ea011c04684f703be0954024817f00de01fc041807906ce017c1a74079804612640e083d680bf03e40e0805e8093023403a825502e213dc0bf81df006612ec023806f01060124043809100f206a406a808f028502461b6812306a9023e0cb81a901aa03cc0db82bd016a0bc2046c075006613dc0c3808d008e0da4091800b06a1011e0ef84f7022a011a046c03300ea13dc0c3844f00ea09540b88087804606a415e40798256130203ac38700ba0ff4039c023032901a602e800f080900ce1c3806909ee01cc019802302fe09dc24c829f037e01ac27d83bf00d60f1c26284ff01d60f12039c06909ee077c0bf806100e901b610c823480c3077c27b806100d901a602e8393004609dc15582a7018a032411d82eb018602a408184fe80670174034807900660dec009834705020d62019c25502e213dc0ef8087030a004c0398077018a008c019408780d60eca03cc361072a01ae01180c509d2032415382ab014a030c06b849c80d301ac27b81df02fe01a4036807506e101a627b817f00c200140344075818a01d41d2406d8486045403681ff04bd01d601184e90192010c155807f0a06030a036c2c7022a04b403a406b80ba1042021c0270192010a034c01306360e741b480ab009a0324268828d09c101860ef82c7022a018403a406580460cea031c15f0339014e0d480b6807705e4067803b001204e40298120807705d4004803a80bb0064212405782ba0a2c27582da809f013c0bf816b02e20192027c15d00520b6a022c2a7025100de02781c505360a3a00cc01903d500760bc84df02ce05b200cc01900d200740bc84df02da00dc0228019003a05e40b681d909be065c0a281a1029a062a01cc127014100be234823508bd00661c3801903d5009607d82e08033008400c8025034209dc252829f04f600bc06284fb0072126c0b8816d03a21104086806a8073008413b80c50002028414f8219046a000c15d80390156023c074844a805f06840128021000202841668277053e006427d802f018a0084252827b04ee0a7c15d849b02e205b40b581d702fe0174244848702a6126412983e903760722017c2430042000405082ad0919006600c802f00ae06e41ba4057803200bc0d08029020e0dfa017c01909ce0dda00ec4e708c100660d0801d003200ba025c15d061a053c14f402f804209dc14f82ab0566012c0628437005e1342025c02104ee0acc155829f020e0314268843d005f043404f4019803a00840d0809d04ee0a7c0178019009605a4268404b8042000405080c509c60c6414b8038803300bc0108001014209dc14f8019034e00e427d8278805f008413b829f005e018c0108001014209dc14f822f0576119c0438234805f008400082c3004212bc14184a504f609dc14f80c509a2029c03c81a9005e050402b804b02aa01b200ec01d03d5006613681350156057427180190515007601281a1003a000c010825c80c713ec22e401d803a008400080a108c2008405181a7015600e619c84c506650076117802100020284161801d08ce08d40c68050803b01e401084af0506129413d80a30352029c0a084ad00ae05540468063005e012c00e40258052009401c809101be0d14131833c81bf00a406f4091807200941234039804a00e401480df068a02b404840df84ee0a7c27d83bc8073009401c817d070500e6121802901bd009601280f1007203dc10c8235044503de1cd82b1052e0ebc26283ac807303c401480f70212044c10c82350192092c0da818304820b8c01c84b8836b0e04258836a822700a410b80c5019213a425282ab04f6030c086811305c60c7a089c1710935042607b8219046a03c4084811283070bcc25882f682270dbc258838882130684064802901ee03c406284e90556030c0868219046a044c22340f781e200a401283870192031427482ab0186043421a403982e6079c01c40f1804a090c0c1810907520ab41db824303b6045c07840df819209dc15382ab05d603dc06f41098052042201cc1db022e04ec01c819983fa04720c1c025034200a4084824303060ab41d44183805204241e3811380020282084c24304ee0a9c15580c905d603dc1c380df818a13fc06f80c281bb066427182fc804b) (ReplayFast.packedGroup 6 0x3c012802700460d22012c229001e004c0164001813a000401f824504ee0a9c05280fb0452119a000c1b9030e0104114850502de000413b81d105ae0acc012819b07fe0ac4233402588ae089c22c40178886007c00d801700560094120803b024900960178025004e008c02b8340804b00bc13b82a7004a1232017c031005e009c032402f84ee0acc20881fb091500ae00d801f002e00ac01183868057010c13b82a70566009401581fb005e002c1f8402f807a08d4025841109ee002c0bf850707d100ae00583ee802f00bc01f801708ca03b40234017837200ac07682750216005c22a402f805e119407680470052008c1ae404784ea04341fe402f83be00ac017802306ed00be076848504ea042c25983d6805713dc0bf81b906f2114422b80230002141c050802e802f03b4136828904d20a440b081ab03a2016402d807700e201fc1d580c9002e08ea00fc01f0056011c013802306b6141419e40478056007c13b82a7001e129c1d281290881007e015801b08c2007c013800f078101060148023007e14141ae402d80860102015c44300a2046400f80270052008c1af84f702fe01841be837b01f207040158152803f07a400f82370822043413a80e705ba07b4016848c803f09dc153804309ee05fc11b806d019204a400f8047070501b61f5800b078101861ab800b068d015e1a6807d0685014600d8460808f0ab40f4838a80370cc4221801b008e0e1c09181b9043e04f40458023032609ac00983ce808f006c1c3821f042204f4045802300020b34161804702ba0b640a081bb034a067c0c94047841a11f4239401b80a2015c21c822906e2008c0dc800105ae10f400d844b0386011a02bc057045201b4030838b01f60932030c277054e0acc030838a80db08a4011812304ee0a9c159806100260fc202bc47100a306e402880570655018607d84ab017a029202bc05100e60bd2028c05700a20dfa02bc15d00a50156014827480a3008c02b404d850612b2016c0d1042a031c01681cb023e092412d404b8766002c1ef404184ee0a9c1f882e9072100fe0138023067d00de02a80a0806309540b98011031613da008c23d040a0764132811c801b003421281b9006200441db4031802200dc0188027000e01e2018c011002a11b2008c011006e00c4019803f0456001c25b8041072a013c1804041859e01ac026403f802200dc1e08027091a06fc0d4811a802300dc0188011002a0ecc07f80e101ce0054003822b096e009c03584a100a202c41944011809600dc01f801107d500fe01f801508e900fe16782d70352070a01bc03f08a600fc1d58031006e00fc008803307ae04441fe403f88f600dc020803101fe08fc0a6803f055a038403080e4808312341e08041006f00dc025c015076100de0188243006e07dc00a844c806f120c0188033004e11c4230803700120e1c0258330806300c4212403b8362076c09d8199007500c6003803080cb00a40324041859e0282018c443078206e403680410062009c12a817108c20a2c198403180da00c423d82cf056e0284115848c809b134c0284031837200c4020806d009a09540b8808301d60ea403782fd02ba0254161813e80df03ac037408384aa05c40ef810509ee053418183b9075a0574145813f00460afc1a5849302f6054404183c8809b12a40264083849e13cc0c4404d808209540b8803100da009c231828b066500c6018804104aa05e407783c301d6030424e40318082013412a817102f200c41c3404d84aa05e419b80eb09fe0bd2020c443078201b402680870112053416782c3011a13340418040811b009c134829d03b6133408b83f908660c2a044c087004e105c07580b8810705c407a404d80da021c18884090022013407480270946020a026c027082601341e5408789b20acc26d4083899a103a03cc057065501be04a81a680db0054238406b859e069a020c089027d007e00f804080d313dc12a817f02e20732026c27303e50106026804104d90186071825704ca05bc082818a80430084257405f82be08ca018c0c50061015615a826e8097031413b829f05a9012610d81f8808f004c1e94043826e010c2424025804a073c021c0e7021d00ee0d78180806f003c01d4033808e0182015c2c909260a5402a401b835210f200cc1b90032006c210401d83ea09a200cc01b003200ac00e803303be0954005817909ee034c0b8818702fe000c2298037039a048c182403782460f6a019c01d03be13dc12a80d3003200ac00d806f010604bc09183528057006400d801d09ee09540ef804701a610f200cc1b900360ed400d80190092102412a817908a6006c00c8049081213dc0bf80330056017c235804b004e032424a823b008609dc25282db093202a415382cb02b2055c0f882e9006e138202fc0090036140411d404b82ba02ac0a782a703a900ce01984088093006c00e84f704aa077c06980490096017c0028123071d017e1a1802301b9012e00d801d03be13dc12a80d306fa006c00e806b0093077c27b825501a600ce030843a803b006400d81b90811006e2128033003a09540bc801b0092118412a800b008e05c427b817f039a000c18f81230611012627b817f00c20124025805d82460faa025c3a3004e13241e8404984aa05e40028049064a02ac11d83a88093018412a817109ee))) (q (q (ReplayFast.packedGroup 4 0x1ac1d84005801e04f400481b90326001400f812701da082424040058246001410482cf00d90016091840907c201a4002832a801f000c0048001031e1182004c4430007026c0018009002d000e00180330486003c0f580490822118401481a9066209ac241400f800607ac238846100a6057419840038022027411084b5001e000c004822c801f088425a818f0066005c112800f08220e1c1e084f906620114241401783d600440198471091a00e42084011803a002400b824303ba0044238846100a6056c24140178372090c0ee8011036e00cc121809d08f2120422a840b035a005c009800f010a0f8c06d80cb01020eda00bc46d024e005a008c011003a088401381a5031e002401981eb08e210441c38201004203641f5401d8486077400e802b006611840d48331004a0f9c241402b8372090c0ee803308f2120422a840b065606b4014826a803b088411481eb031e090c0ee803308e20e1c20880230472122c198848304060584057815f00be018c0f781d3003a06f40664025805202fc188840d03220fea001c00500060092010c04d0041009e0a5814902c605da012c0b3012e02640b282e3097200d403340018002048c00283ea803f043402a401b82b6014a00bc2c30265000619880010036088423040018886005c00f801b0002) (ReplayFast.packedGroup 2 0x42538001000a087c00184c5088600240058003000a000422184c5001e12341e084b10821002e246847b006e11c2004c0030886002c02e400180120004009805c8003120c000818f037211c423d801b08c1003e0d18266800300240018000800b00240078005024606e403a801100260faa008c46b08e6)) (q (ReplayFast.packedGroup 1 0x4218800508f600340018461031e08841c3824f004601ea001c003000a01a40278410800b000423880150861000e0008431000e0cc2000c019000a) (ReplayFast.packedGroup 0 0x372))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10663 : (runProg 5 (evenMask 217) (s10663,get4 s10663 0) p10663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h53 h57 h67 h74 h85 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have u16 := (R (R (R (R Z6673 u54 54) u55 55) u118 118) u119 119)
  have u80 := (R (R (R (R Z6674 u54 54) u55 55) u118 118) u119 119)
  have u64 := (R (R (R (R Z6675 u54 54) u55 55) u118 118) u119 119)
  have u128 := (R (R (R (R Z6676 u54 54) u55 55) u118 118) u119 119)
  have u10 := (R (R (R (R (R Z7283 u54 54) u55 55) u74 74) u118 118) u119 119)
  have u101 := (R (R (R (R (R Z7808 u37 37) u54 54) u55 55) u118 118) u119 119)
  have u125 := (R (R (R (R (R Z7845 u54 54) u55 55) u61 61) u118 118) u119 119)
  have good : Claims4 f s10663 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R u112 Z2437 112),Z7455,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z735,Z3351,(R (R Z7827 u55 55) u119 119),Z735⟩,⟨Z1402,(R (R Z6744 u55 55) u119 119),Z1402,Z1402⟩,⟨(R u101 Z2004 101),Z7020,(R u101 Z2004 101),(R u101 Z2004 101)⟩⟩,⟨⟨(R u1 Z199 1),(R u113 Z2558 113),(R (R Z7547 u54 54) u118 118),(R u1 Z199 1)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z3496,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1559 96),Z6836,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2134 u73 73) u97 97),Z7122,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩⟩,⟨⟨(R Z323 u3 3),(R u125 (R u113 Z2936 113) 125),(R (R Z7719 u55 55) u119 119),(R Z323 u3 3)⟩,⟨(R u53 (R u21 Z1062 21) 53),Z3639,(R u53 (R u21 Z1062 21) 53),(R u53 (R u21 Z1062 21) 53)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6892,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2204,(R (R (R (R Z7163 u54 54) u55 55) u118 118) u119 119),Z2204,Z2204⟩⟩,⟨⟨(R u67 Z555 67),(R u125 Z3191 125),(R (R (R (R Z7759 u54 54) u55 55) u118 118) u119 119),(R u67 Z555 67)⟩,⟨(R (R Z1304 u73 73) u81 81),Z3823,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z1834,(R (R Z6942 u55 55) u119 119),Z1834,Z1834⟩,⟨(R u112 Z2375 112),(R (R Z7378 u54 54) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u112 Z2478 112),(R (R Z7469 u54 54) u118 118),(R u67 (R u65 Z118 65) 67)⟩,⟨(R Z775 u80 80),Z3384,(R (R Z7838 u55 55) u119 119),(R Z775 u80 80)⟩,⟨(R u96 Z1452 96),(R (R Z6774 u54 54) u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u101 Z2018 101),(R (R Z7029 u54 54) u118 118),(R u101 Z2018 101),(R u101 Z2018 101)⟩⟩,⟨⟨(R u21 (R u1 Z211 1) 21),(R u113 Z2615 113),Z7591,(R u21 (R u1 Z211 1) 21)⟩,⟨Z990,Z3506,Z990,Z990⟩,⟨(R u96 Z1601 96),(R (R Z6852 u55 55) u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u10 Z2145 10),(R (R Z7132 u54 54) u118 118),(R u10 Z2145 10),(R u10 Z2145 10)⟩⟩,⟨⟨Z346,Z3030,(R (R Z7727 u55 55) u119 119),Z346⟩,⟨(R u21 Z1160 21),Z3647,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z6897 u55 55) u119 119),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2273 112),Z7170,(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨Z618,Z3317,Z7766,Z618⟩,⟨(R u10 Z1315 10),Z3866,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z6983,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨(R u112 Z2386 112),(R (R Z7384 u55 55) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u113 Z2508 113),(R (R (R (R Z7479 u54 54) u55 55) u118 118) u119 119),(R u67 (R u65 Z128 65) 67)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z3412,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u125 Z1499 125),(R (R Z6788 u54 54) u118 118),(R u125 Z1499 125),(R u125 Z1499 125)⟩,⟨(R u112 Z2061 112),(R (R Z7064 u55 55) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩⟩,⟨⟨(R Z270 u2 2),(R (R Z2651 u50 50) u51 51),(R (R (R (R Z7623 u54 54) u55 55) u118 118) u119 119),(R Z270 u2 2)⟩,⟨Z1005,Z3559,Z1005,Z1005⟩,⟨(R u96 Z1608 96),(R (R (R (R Z6874 u54 54) u55 55) u118 118) u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2167,(R (R Z7140 u54 54) u118 118),Z2167,Z2167⟩⟩,⟨⟨(R Z403 u80 80),Z3051,Z7738,(R Z403 u80 80)⟩,⟨(R u96 Z1238 96),Z3699,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6923,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2295,(R (R Z7348 u54 54) u118 118),Z2295,Z2295⟩⟩,⟨⟨(R Z668 u69 69),Z3321,(R (R (R (R Z7787 u54 54) u55 55) u118 118) u119 119),(R Z668 u69 69)⟩,⟨Z1342,Z5514,Z1342,Z1342⟩,⟨Z1924,(R (R Z6988 u55 55) u119 119),Z1924,Z1924⟩,⟨(R u48 Z2408 48),(R (R Z7393 u55 55) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R u113 Z2551 113),(R (R Z7484 u55 55) u119 119),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z933 u66 66) u81 81),Z3445,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1547 96),Z6829,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7090 u54 54) u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u113 Z2927 113),(R (R Z7700 u54 54) u118 118),(R (R Z296 u66 66) u69 69)⟩,⟨(R u53 (R u21 Z1051 21) 53),Z3613,(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨(R u96 Z1649 96),(R (R Z6879 u55 55) u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2187 u74 74),Z7155,(R Z2187 u74 74),(R Z2187 u74 74)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),(R u125 (R Z3152 u117 117) 125),Z7752,(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z3719,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1820,(R (R Z6928 u55 55) u119 119),Z1820,Z1820⟩,⟨(R u125 (R u101 Z2335 101) 125),Z7359,(R u125 (R u101 Z2335 101) 125),(R u125 (R u101 Z2335 101) 125)⟩⟩,⟨⟨(R u10 Z676 10),Z3326,(R (R Z7819 u55 55) u119 119),(R u10 Z676 10)⟩,⟨Z1374,Z6732,Z1374,Z1374⟩,⟨(R u101 Z1957 101),Z6998,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R u112 Z2431 112),Z7447,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R Z7456 u54 54) u118 118),(R u67 (R u65 Z115 65) 67)⟩,⟨Z761,Z3352,(R (R (R (R Z7833 u54 54) u55 55) u118 118) u119 119),Z761⟩,⟨(R u32 Z1414 32),Z6745,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u101 Z2007 101),(R (R Z7022 u54 54) u118 118),(R u101 Z2007 101),(R u101 Z2007 101)⟩⟩,⟨⟨(R u21 (R u1 Z200 1) 21),(R u113 Z2603 113),(R (R Z7552 u54 54) u118 118),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z3498,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1560 96),Z6842,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7123 u54 54) u118 118),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩⟩,⟨⟨(R Z326 u3 3),(R u125 (R u113 Z2937 113) 125),(R (R (R (R Z7723 u54 54) u55 55) u118 118) u119 119),(R Z326 u3 3)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z3641,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6894,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2205,(R (R Z7164 u54 54) u118 118),Z2205,Z2205⟩⟩,⟨⟨Z565,(R (R Z3210 u118 118) u128 128),(R (R Z7760 u54 54) u118 118),Z565⟩,⟨(R (R Z1305 u73 73) u81 81),Z3829,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z1859,Z6948,Z1859,Z1859⟩,⟨(R u112 Z2376 112),(R (R Z7379 u55 55) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u112 Z2481 112),(R (R Z7470 u55 55) u119 119),(R u67 (R u65 Z125 65) 67)⟩,⟨Z883,Z3385,(R (R (R (R Z7843 u54 54) u55 55) u118 118) u119 119),Z883⟩,⟨Z1466,Z6783,Z1466,Z1466⟩,⟨(R Z2028 u119 119),(R (R Z7032 u55 55) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩⟩,⟨⟨Z247,(R u113 Z2616 113),(R (R Z7593 u55 55) u119 119),Z247⟩,⟨Z992,Z3524,Z992,Z992⟩,⟨(R u96 Z1602 96),(R (R Z6865 u55 55) u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u10 Z2146 10),(R (R Z7133 u55 55) u119 119),(R u10 Z2146 10),(R u10 Z2146 10)⟩⟩,⟨⟨Z353,Z3047,(R (R Z7728 u55 55) u119 119),Z353⟩,⟨(R (R Z1197 u85 85) u119 119),Z3649,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R (R Z1763 u66 66) u97 97),Z6898,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2274 112),(R (R Z7302 u54 54) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩⟩,⟨⟨(R Z643 u9 9),Z3318,(R (R Z7777 u54 54) u118 118),(R Z643 u9 9)⟩,⟨Z1316,Z3868,Z1316,Z1316⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z6985,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R u112 Z2388 112),(R (R (R (R Z7388 u54 54) u55 55) u118 118) u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u113 Z2512 113),(R (R Z7480 u54 54) u118 118),(R u67 (R u65 Z129 65) 67)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z3417,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u125 Z1505 125),(R (R Z6789 u55 55) u119 119),(R u125 Z1505 125),(R u125 Z1505 125)⟩,⟨(R u112 Z2067 112),(R (R Z7077 u54 54) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩⟩,⟨⟨(R Z272 u2 2),(R (R (R Z2864 u54 54) u55 55) u64 64),(R (R Z7624 u54 54) u118 118),(R Z272 u2 2)⟩,⟨Z1031,Z3560,Z1031,Z1031⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R Z6875 u54 54) u118 118),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,⟨Z2170,(R (R Z7141 u55 55) u119 119),Z2170,Z2170⟩⟩,⟨⟨(R Z404 u80 80),Z3081,(R (R Z7749 u54 54) u118 118),(R Z404 u80 80)⟩,⟨(R u96 Z1241 96),Z3703,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6925,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2302,(R (R Z7349 u55 55) u119 119),Z2302,Z2302⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3323,(R (R Z7788 u54 54) u118 118),(R (R Z669 u69 69) u73 73)⟩,⟨(R Z1357 u74 74),Z6720,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z1951 101),Z6989,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R u112 Z2428 112),(R (R Z7406 u54 54) u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R u113 Z2552 113),Z7491,(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z934 u66 66) u81 81),Z3446,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1548 96),Z6830,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7118,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u113 Z2928 113),(R (R Z7713 u54 54) u118 118),(R (R Z298 u66 66) u69 69)⟩,⟨(R u53 (R u21 Z1052 21) 53),Z3615,(R u53 (R u21 Z1052 21) 53),(R u53 (R u21 Z1052 21) 53)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z6886,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2189,Z7156,Z2189,Z2189⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),(R u125 (R Z3153 u117 117) 125),(R (R Z7754 u54 54) u118 118),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z3756,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1821,Z6935,Z1821,Z1821⟩,⟨(R u125 (R u101 Z2338 101) 125),Z7363,(R u125 (R u101 Z2338 101) 125),(R u125 (R u101 Z2338 101) 125)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z3327,(R (R (R (R Z7823 u54 54) u55 55) u118 118) u119 119),(R (R Z720 u74 74) u80 80)⟩,⟨Z1375,Z6737,Z1375,Z1375⟩,⟨(R u101 Z1959 101),(R (R Z7004 u54 54) u118 118),(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R u112 Z2432 112),(R (R Z7448 u54 54) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u112 Z2472 112),(R (R Z7457 u55 55) u119 119),(R u67 (R u65 Z116 65) 67)⟩,⟨(R Z771 u80 80),Z3359,(R (R Z7834 u54 54) u118 118),(R Z771 u80 80)⟩,⟨(R u96 Z1444 96),Z6772,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u101 Z2014 101),(R (R Z7023 u55 55) u119 119),(R u101 Z2014 101),(R u101 Z2014 101)⟩⟩,⟨⟨(R u1 Z205 1),(R u113 Z2604 113),(R (R (R (R Z7557 u54 54) u55 55) u118 118) u119 119),(R u1 Z205 1)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z3500,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1573 32),(R (R Z6843 u54 54) u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2136,(R (R Z7124 u55 55) u119 119),Z2136,Z2136⟩⟩,⟨⟨(R u67 Z333 67),(R u113 Z2939 113),(R (R Z7724 u54 54) u118 118),(R u67 Z333 67)⟩,⟨(R u21 Z1101 21),Z3642,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6895,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2212,(R (R Z7167 u55 55) u119 119),Z2212,Z2212⟩⟩,⟨⟨(R u10 Z567 10),(R u125 Z3249 125),(R (R Z7763 u55 55) u119 119),(R u10 Z567 10)⟩,⟨(R (R Z1306 u73 73) u81 81),Z3854,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z1860,Z6956,Z1860,Z1860⟩,⟨(R u112 Z2378 112),Z7380,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z7474 u54 54) u118 118),(R u67 (R u65 Z126 65) 67)⟩,⟨Z894,Z3388,(R (R (R (R Z7844 u54 54) u55 55) u118 118) u119 119),Z894⟩,⟨(R u21 Z1483 21),Z6784,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2050 48),Z7057,(R u48 Z2050 48),(R u48 Z2050 48)⟩⟩,⟨⟨Z263,(R Z2626 u119 119),(R (R Z7613 u54 54) u118 118),Z263⟩,⟨Z993,Z3553,Z993,Z993⟩,⟨(R u96 Z1604 96),(R (R Z6869 u54 54) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u10 Z2156 10),Z7134,(R u10 Z2156 10),(R u10 Z2156 10)⟩⟩,⟨⟨Z354,Z3048,(R (R Z7736 u54 54) u118 118),Z354⟩,⟨(R (R Z1200 u85 85) u119 119),Z3651,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1765,Z6899,Z1765,Z1765⟩,⟨(R u112 Z2279 112),(R (R Z7303 u55 55) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩⟩,⟨⟨(R Z644 u9 9),Z3319,(R (R Z7778 u55 55) u119 119),(R Z644 u9 9)⟩,⟨(R u10 Z1317 10),Z3875,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z6986,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R u112 Z2389 112),(R (R Z7389 u54 54) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R Z7481 u54 54) u118 118),(R u67 (R u65 Z130 65) 67)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z3427,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u125 Z1511 125),Z6796,(R u125 Z1511 125),(R u125 Z1511 125)⟩,⟨(R u112 Z2071 112),(R (R Z7078 u55 55) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩⟩,⟨⟨Z289,(R u113 Z2921 113),(R (R Z7692 u54 54) u118 118),Z289⟩,⟨(R u21 Z1045 21),Z3561,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u96 Z1645 96),(R (R Z6876 u54 54) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2185 u74 74),(R (R Z7153 u54 54) u118 118),(R Z2185 u74 74),(R Z2185 u74 74)⟩⟩,⟨⟨(R u10 Z475 10),(R Z3104 u128 128),(R (R Z7750 u55 55) u119 119),(R u10 Z475 10)⟩,⟨Z1254,Z3704,Z1254,Z1254⟩,⟨Z1818,Z6926,Z1818,Z1818⟩,⟨(R u125 Z2327 125),Z7355,(R u125 Z2327 125),(R u125 Z2327 125)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3324,(R (R Z7792 u55 55) u119 119),(R (R Z670 u69 69) u73 73)⟩,⟨(R Z1358 u74 74),(R (R Z6726 u54 54) u118 118),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z1954 101),Z6994,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u112 Z2429 112),(R (R Z7419 u55 55) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),(R u113 Z2556 113),Z7525,(R Z193 u66 66)⟩,⟨Z936,Z3488,Z936,Z936⟩,⟨(R u96 Z1549 96),(R (R Z6834 u54 54) u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7119,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩⟩,⟨⟨Z300,(R u125 (R u113 Z2930 113) 125),(R (R Z7714 u55 55) u119 119),Z300⟩,⟨(R u53 (R u21 Z1057 21) 53),Z3632,(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨Z1712,Z6890,Z1712,Z1712⟩,⟨Z2191,(R (R Z7158 u54 54) u118 118),Z2191,Z2191⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R u125 (R Z3156 u117 117) 125),(R (R Z7755 u55 55) u119 119),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z3761,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z1822,Z6936,Z1822,Z1822⟩,⟨(R u101 Z2339 101),(R (R Z7365 u54 54) u118 118),(R u101 Z2339 101),(R u101 Z2339 101)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z3328,(R (R Z7824 u54 54) u118 118),(R (R Z723 u74 74) u80 80)⟩,⟨Z1380,Z6741,Z1380,Z1380⟩,⟨(R Z1976 u118 118),(R (R Z7017 u54 54) u118 118),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u112 Z2433 112),(R (R Z7449 u55 55) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u112 Z2477 112),Z7458,(R u67 (R u65 Z117 65) 67)⟩,⟨(R Z772 u80 80),Z3375,(R (R Z7837 u55 55) u119 119),(R Z772 u80 80)⟩,⟨(R u96 Z1451 96),Z6773,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u101 Z2016 101),(R (R (R (R Z7027 u54 54) u55 55) u118 118) u119 119),(R u101 Z2016 101),(R u101 Z2016 101)⟩⟩,⟨⟨(R u21 (R u1 Z206 1) 21),(R u113 Z2605 113),(R (R Z7558 u54 54) u118 118),(R u21 (R u1 Z206 1) 21)⟩,⟨Z989,Z3505,Z989,Z989⟩,⟨(R u96 Z1599 96),(R (R Z6851 u54 54) u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2144,Z7125,Z2144,Z2144⟩⟩,⟨⟨(R u67 Z344 67),Z2994,(R (R Z7725 u54 54) u118 118),(R u67 Z344 67)⟩,⟨(R (R Z1145 u85 85) u118 118),Z3644,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z6896 u54 54) u118 118),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2269 112),(R (R Z7168 u55 55) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R (R Z3262 u119 119) u128 128),(R (R Z7764 u55 55) u119 119),(R (R Z614 u74 74) u80 80)⟩,⟨Z1307,Z3861,Z1307,Z1307⟩,⟨(R u101 Z1899 101),Z6982,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u112 Z2385 112),(R (R Z7383 u54 54) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u113 Z2506 113),(R (R Z7475 u55 55) u119 119),(R u67 (R u65 Z127 65) 67)⟩,⟨(R (R Z905 u17 17) u50 50),Z3394,(R (R Z7849 u55 55) u119 119),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1489 u61 61),Z6787,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u112 Z2058 112),Z7061,(R u112 Z2058 112),(R u112 Z2058 112)⟩⟩,⟨⟨(R Z268 u2 2),Z2628,(R (R Z7618 u54 54) u118 118),(R Z268 u2 2)⟩,⟨Z999,Z3555,Z999,Z999⟩,⟨(R u96 Z1605 96),(R (R Z6870 u55 55) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2164,Z7135,Z2164,Z2164⟩⟩,⟨⟨(R Z379 u16 16),Z3050,(R (R Z7737 u55 55) u119 119),(R Z379 u16 16)⟩,⟨(R u32 Z1221 32),Z3697,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6922,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2281 112),(R (R Z7315 u54 54) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3320,(R (R Z7782 u54 54) u118 118),(R (R Z666 u69 69) u73 73)⟩,⟨(R u10 Z1327 10),Z5228,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R Z6987 u54 54) u118 118),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R u48 Z2402 48),(R (R Z7392 u55 55) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩⟩,⟨⟨⟨Z158,(R u113 Z2550 113),(R (R Z7483 u55 55) u119 119),Z158⟩,⟨(R (R Z932 u66 66) u81 81),Z3430,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u32 Z1520 32),Z6808,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2083,Z7088,Z2083,Z2083⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u125 (R u113 Z2924 113) 125),(R (R Z7693 u55 55) u119 119),(R (R Z295 u66 66) u69 69)⟩,⟨(R u21 Z1050 21),Z3591,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u96 Z1648 96),(R (R Z6878 u55 55) u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2186 u74 74),(R (R Z7154 u55 55) u119 119),(R Z2186 u74 74),(R Z2186 u74 74)⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),(R u125 Z3147 125),Z7751,(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨Z1255,Z3706,Z1255,Z1255⟩,⟨Z1819,(R (R Z6927 u54 54) u118 118),Z1819,Z1819⟩,⟨(R u125 (R u101 Z2329 101) 125),(R (R Z7358 u55 55) u119 119),(R u125 (R u101 Z2329 101) 125),(R u125 (R u101 Z2329 101) 125)⟩⟩,⟨⟨Z671,Z3325,(R (R Z7818 u54 54) u118 118),Z671⟩,⟨Z1360,Z6729,Z1360,Z1360⟩,⟨(R u101 Z1955 101),(R (R Z6997 u55 55) u119 119),(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨(R u112 Z2430 112),(R (R Z7440 u55 55) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u113 Z2557 113),(R (R Z7534 u54 54) u118 118),(R u1 Z195 1)⟩,⟨Z941,Z3495,Z941,Z941⟩,⟨(R u96 Z1558 96),(R (R Z6835 u55 55) u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R Z2133 u73 73) u97 97),Z7121,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩⟩,⟨⟨(R Z321 u3 3),(R u113 Z2934 113),(R (R Z7718 u54 54) u118 118),(R Z321 u3 3)⟩,⟨(R u53 (R u21 Z1058 21) 53),Z3633,(R u53 (R u21 Z1058 21) 53),(R u53 (R u21 Z1058 21) 53)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6891,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2203,(R (R Z7159 u55 55) u119 119),Z2203,Z2203⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R u125 (R Z3157 u117 117) 125),Z7756,(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1302 u81 81),Z3794,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z1828,(R (R Z6941 u54 54) u118 118),Z1828,Z1828⟩,⟨(R u125 (R u101 Z2341 101) 125),(R (R Z7366 u55 55) u119 119),(R u125 (R u101 Z2341 101) 125),(R u125 (R u101 Z2341 101) 125)⟩⟩,⟨⟨Z724,Z3335,(R (R Z7825 u54 54) u118 118),Z724⟩,⟨Z1401,(R (R Z6743 u54 54) u118 118),Z1401,Z1401⟩,⟨Z1977,(R (R Z7018 u55 55) u119 119),Z1977,Z1977⟩,⟨(R u112 Z2435 112),Z7450,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10663 ok10663)
