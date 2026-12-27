import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s22578 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 8043537106642709839900) (lf 2113540) (lf 2113540)) (node (lf 137451705696443) (lf 7896026217641687826484) (lf 137451705696443) (lf 137451705696443)) (node (lf 778333) (lf 81369363546126) (lf 778333) (lf 778333)) (node (lf 3326251) (lf 1126027458379579474) (lf 3326251) (lf 3326251))) (node (node (lf 10330573028833030774806) (lf 8043537107742221467678) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1459212463857270853) (lf 9372026969911710318676) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 139104396091597) (lf 882786895388885012) (lf 139104396091597) (lf 139104396091597)) (lf 3342697)) (node (node (lf 12080971941) (lf 9371927861033094037534) (lf 12080971941) (lf 12080971941)) (node (lf 61028197523471) (lf 127554154201110) (lf 61028197523471) (lf 61028197523471)) (node (lf 17114800359) (lf 1071941381092163610) (lf 17114800359) (lf 17114800359)) (lf 6346391609265000529936)) (node (node (lf 7583703087) (lf 7822230229749414133804) (lf 7583703087) (lf 7583703087)) (node (lf 1794139) (lf 111059332120650) (lf 1794139) (lf 1794139)) (node (lf 2105599) (lf 137447141163050) (lf 2105599) (lf 2105599)) (lf 9298122862643030704144))) (node (node (node (lf 24740152582149) (lf 8855220867485170778140) (lf 24740152582149) (lf 24740152582149)) (node (lf 12685058205) (lf 9371873829932193398836) (lf 12685058205) (lf 12685058205)) (node (lf 1810593) (lf 90162772344846) (lf 1810593) (lf 1810593)) (lf 3408193)) (node (node (lf 981886983952629915) (lf 9150368773764572102686) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 128107132035269) (lf 738678858970333196) (lf 128107132035269) (lf 128107132035269)) (node (lf 1648379043718479918) (lf 90163309215766) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3252619)) (node (node (lf 128105521160357) (lf 9371729708147047514152) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436448841) (lf 1062938033081122842) (lf 5436448841) (lf 5436448841)) (node (lf 13872528070709319761976) (lf 1044925280483164196) (lf 13872528070709319761976) (lf 13872528070709319761976)) (lf 9371702673355143708688)) (node (node (lf 3959873587) (lf 7822320301741961707564) (lf 3959873587) (lf 3959873587)) (node (lf 138003542139035) (lf 76971316985868) (lf 138003542139035) (lf 138003542139035)) (node (lf 3482023) (lf 107757643006002) (lf 3482023) (lf 3482023)) (lf 6862900447727854010392))) (node (node (node (lf 918828892453732493) (lf 7822257242551085383708) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819325111) (lf 9298122883533751631926) (lf 12819325111) (lf 12819325111)) (node (lf 1621357445551554600) (lf 129749620178958) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3342663)) (node (node (lf 1302559) (lf 7527109338470707314718) (lf 1302559) (lf 1302559)) (node (lf 128657491869899) (lf 88521021014030) (lf 128657491869899) (lf 128657491869899)) (node (lf 140203773255855) (lf 111056177938454) (lf 140203773255855) (lf 140203773255855)) (lf 3539325)) (node (node (lf 90673421238059478307651596) (lf 7822320299542938452008) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107603027) (lf 107762944606246) (lf 6107603027) (lf 6107603027)) (node (lf 1144052860663447738) (lf 9224434976534976888868) (lf 1144052860663447738) (lf 1144052860663447738)) (lf 7527055287578597376016)) (node (node (lf 11437260579666835947542) (lf 9371909854331165917228) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 6241755165) (lf 738667310205927436) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 127550328815666) (lf 3408153) (lf 3408153)) (lf 7600878297068635340824))) (node (node (node (lf 46732801155093) (lf 7896161312436369653788) (lf 46732801155093) (lf 46732801155093)) (node (lf 1056817) (lf 9371927876426256826426) (lf 1056817) (lf 1056817)) (node (lf 16846282987) (lf 111056177938446) (lf 16846282987) (lf 16846282987)) (lf 3539287)) (node (node (lf 270361) (lf 7896134291938117009438) (lf 270361) (lf 270361)) (node (lf 130306155323589) (lf 88520618459156) (lf 130306155323589) (lf 130306155323589)) (node (lf 9445818464107210014928) (lf 882790193923768346) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 5829873768000938803216)) (node (node (lf 34637770743847) (lf 9298122875837170237480) (lf 34637770743847) (lf 34637770743847)) (node (lf 12617996333166656798742) (lf 10805100594) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 2089087) (lf 5503500326) (lf 2089087) (lf 2089087)) (lf 7527109330774125920272)) (node (node (lf 1531963) (lf 7600977388355065577518) (lf 1531963) (lf 1531963)) (node (lf 6376054863) (lf 1125976880844259340) (lf 6376054863) (lf 6376054863)) (node (lf 3522847) (lf 8781695121958818873412) (lf 3522847) (lf 3522847)) (lf 6862900449926877265948)))) (node (node (node (node (lf 2483200005) (lf 7527046286976412385308) (lf 2483200005) (lf 2483200005)) (node (lf 4094124061) (lf 8043618184630142189620) (lf 4094124061) (lf 4094124061)) (node (lf 761937) (lf 2818752526) (lf 761937) (lf 761937)) (lf 3522861)) (node (node (lf 1269787) (lf 7527046288075924013086) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 9372081028500401651824) (lf 117111747322053) (lf 117111747322053)) (node (lf 1135039063399416012) (lf 1044916484390141972) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3342701)) (node (node (lf 161631833489447) (lf 6862963506918730334248) (lf 161631833489447) (lf 161631833489447)) (node (lf 131406606491851) (lf 137449758998550) (lf 131406606491851) (lf 131406606491851)) (node (lf 16711999671) (lf 882795691481808932) (lf 16711999671) (lf 16711999671)) (lf 7600770206279531741200)) (node (node (lf 7583703081) (lf 7379517379178834346028) (lf 7583703081) (lf 7583703081)) (node (lf 67626206978075) (lf 127554154201170) (lf 67626206978075) (lf 67626206978075)) (node (lf 3162371) (lf 5503500330) (lf 3162371) (lf 3162371)) (lf 5829873772398985314328))) (node (node (node (lf 42334217707533) (lf 7527082315773431414812) (lf 42334217707533) (lf 42334217707533)) (node (lf 16980091037) (lf 9371783759039157452854) (lf 16980091037) (lf 16980091037)) (node (lf 1712289) (lf 1062939679260966926) (lf 1712289) (lf 1712289)) (lf 3522881)) (node (node (lf 33537051025429) (lf 7527082316872943042590) (lf 33537051025429) (lf 33537051025429)) (node (lf 1044953874766045380) (lf 882794047046451212) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 132507192090831) (lf 3355787286) (lf 132507192090831) (lf 132507192090831)) (lf 3449251)) (node (node (lf 1342104577880981547) (lf 9371756729744811786280) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 7583965201) (lf 90168610832420) (lf 7583965201) (lf 7583965201)) (node (lf 2056315) (lf 7453367401470543560740) (lf 2056315) (lf 2056315)) (lf 6862963493724590800912)) (node (node (lf 33538661720085) (lf 7822338316140471222316) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003407790235) (lf 666609716167868428) (lf 138003407790235) (lf 138003407790235)) (node (lf 3244301) (lf 1126007667169984562) (lf 3244301) (lf 3244301)) (lf 8043492068447412797464))) (node (node (node (lf 43433863667727) (lf 9150422815860589019164) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819292335) (lf 9372080996614564446262) (lf 12819292335) (lf 12819292335)) (node (lf 136904835915977) (lf 5503336462) (lf 136904835915977) (lf 136904835915977)) (lf 3293515)) (node (node (lf 34636696870927) (lf 8043618172535514284062) (lf 34636696870927) (lf 34636696870927)) (node (lf 59928551710733) (lf 107762944606222) (lf 59928551710733) (lf 59928551710733)) (node (lf 9372022478413690945710) (lf 137447141425174) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3441023)) (node (node (lf 130304007577741) (lf 7822338313941447966760) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544200349672429731860) (lf 10805198886) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2072701) (lf 130849266024486) (lf 2072701) (lf 2072701)) (lf 6715425569931664982032)) (node (node (lf 3825655849) (lf 7822230230848925761582) (lf 3825655849) (lf 3825655849)) (node (lf 16980353243) (lf 76969169731596) (lf 16980353243) (lf 16980353243)) (node (lf 3522841) (lf 1062977062656868402) (lf 3522841) (lf 3522841)) (lf 8855364980474223640600))) (node (node (node (lf 117110136316053) (lf 8855401011470265925660) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564833) (lf 9298122893429356281928) (lf 1564833) (lf 1564833)) (node (lf 68727060930637) (lf 137447141425166) (lf 68727060930637) (lf 68727060930637)) (lf 3539291)) (node (node (lf 1319065) (lf 9371873817837565493278) (lf 1319065) (lf 1319065)) (node (lf 130305886822541) (lf 88520618557460) (lf 130305886822541) (lf 130305886822541)) (node (lf 9445818463007429755056) (lf 1044919782925025306) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 6641530507245635469328)) (node (node (lf 61026049777679) (lf 9372080988917983051816) (lf 61026049777679) (lf 61026049777679)) (node (lf 5973401625) (lf 130852689133618) (lf 5973401625) (lf 5973401625)) (node (lf 14093889002893577273406) (lf 127550328815654) (lf 14093889002893577273406) (lf 14093889002893577273406)) (lf 9371783738148436525072)) (node (node (lf 67624059232283) (lf 8855364992568851546158) (lf 67624059232283) (lf 67624059232283)) (node (lf 6375989279) (lf 1071933684510670860) (lf 6375989279) (lf 6375989279)) (node (lf 3162407) (lf 129749620506694) (lf 3162407) (lf 3162407)) (lf 7822131141761518780444)))) (node (node (node (node (lf 1384593) (lf 9371720694350722990108) (lf 1384593) (lf 1384593)) (node (lf 8389107765) (lf 7822320306140008218676) (lf 8389107765) (lf 8389107765)) (node (lf 106390194915959185433296928) (lf 130849265860622) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359031)) (node (node (lf 50031738740763) (lf 6641611579735509680158) (lf 50031738740763) (lf 50031738740763)) (node (lf 14228750533) (lf 88521021857818) (lf 14228750533) (lf 14228750533)) (node (lf 1135039063399170220) (lf 882786896328556564) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3285391)) (node (node (lf 31338833174565) (lf 7822194198753371848744) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978771065200842) (lf 88521021210650) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 17114521783) (lf 90163309264932) (lf 17114521783) (lf 17114521783)) (lf 8855148803294062952464)) (node (node (lf 11879686313) (lf 7896026213243641315372) (lf 11879686313) (lf 11879686313)) (node (lf 67626072694859) (lf 1126029660020228204) (lf 67626072694859) (lf 67626072694859)) (node (lf 3252619) (lf 127550328815658) (lf 3252619) (lf 3252619)) (lf 6862891440528599253016))) (node (node (node (lf 9887797121271134789636) (lf 7822239228152575868956) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 4228341791) (lf 7822338321638029361206) (lf 4228341791) (lf 4228341791)) (node (lf 16040927463) (lf 111055640772622) (lf 16040927463) (lf 16040927463)) (lf 3227973)) (node (node (lf 85837127663781805736280084) (lf 7379517371482252951582) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 181425459003467) (lf 88520081948684) (lf 181425459003467) (lf 181425459003467)) (node (lf 132507192058031) (lf 111055640870934) (lf 132507192058031) (lf 132507192058031)) (lf 3187075)) (node (node (lf 1417261) (lf 7896026211044618059816) (lf 1417261) (lf 1417261)) (node (lf 14027448465) (lf 882795695575695396) (lf 14027448465) (lf 14027448465)) (node (lf 68727731871803) (lf 90165456977956) (lf 68727731871803) (lf 68727731871803)) (lf 7822194185559232315408)) (node (node (lf 12416622741) (lf 9371864818334892130348) (lf 12416622741) (lf 12416622741)) (node (lf 6241869909) (lf 1071933684510277644) (lf 6241869909) (lf 6241869909)) (node (lf 3375377) (lf 129749620408370) (lf 3375377) (lf 3375377)) (lf 7895963151853741735960))) (node (node (node (lf 82209907429036952849072140) (lf 7600977378459460927516) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 516157) (lf 9371864826031473524794) (lf 516157) (lf 516157)) (node (lf 1117024664621465800) (lf 137447141163022) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3490125)) (node (node (lf 86441664369572614550798350) (lf 9371783745845017919518) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 100344827939109294114897932) (lf 5503197198) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856946225) (lf 738675006787321882) (lf 62129856946225) (lf 62129856946225)) (lf 5756068777307456864272)) (node (node (lf 846773498580074636) (lf 7822347321140702724136) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14564368533) (lf 10805100586) (lf 14564368533) (lf 14564368533)) (node (lf 14020102025499227553852) (lf 5503336486) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 8043591143241168617488)) (node (node (lf 3825541145) (lf 7527091332868290822190) (lf 3825541145) (lf 3825541145)) (node (lf 16980353229) (lf 1071933684510441484) (lf 16980353229) (lf 16980353229)) (node (lf 3440925) (lf 1126029657402867762) (lf 3440925) (lf 3440925)) (lf 9371909843336049639448))) (node (node (node (lf 954862087519273109) (lf 9150566931048665137180) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1548449) (lf 7896161339924160348238) (lf 1548449) (lf 1548449)) (node (lf 1639378441600868396) (lf 693635711978651668) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3440993)) (node (node (lf 24741763391493) (lf 9298113863140357341214) (lf 24741763391493) (lf 24741763391493)) (node (lf 8707854109071898132620) (lf 1044923634168954900) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980582613) (lf 882790194863439898) (lf 16980582613) (lf 16980582613)) (lf 7822122127965194256400)) (node (node (lf 130854635831471) (lf 7527055302971760164908) (lf 130854635831471) (lf 130854635831471)) (node (lf 8120901657) (lf 1071964470836232225) (lf 8120901657) (lf 8120901657)) (node (lf 17114816735) (lf 1071984262045827110) (lf 17114816735) (lf 17114816735)) (lf 9371846788543219826704)) (node (node (lf 67623924949035) (lf 9298113871936450363438) (lf 67623924949035) (lf 67623924949035)) (node (lf 17114587355) (lf 1062926485121810444) (lf 17114587355) (lf 17114587355)) (node (lf 3326247) (lf 1071986461069115462) (lf 3326247) (lf 3326247)) (lf 9150296715071022415900)))) (node (node (node (node (lf 13490266265) (lf 7600842270470639566876) (lf 13490266265) (lf 13490266265)) (node (lf 12685107381) (lf 7822338320538517733428) (lf 12685107381) (lf 12685107381)) (node (lf 2105567) (lf 909811792090447886) (lf 2105567) (lf 2105567)) (lf 3359035)) (node (node (lf 120409073885339) (lf 7822203200455068467230) (lf 120409073885339) (lf 120409073885339)) (node (lf 179226167279687) (lf 725160913262510092) (lf 179226167279687) (lf 179226167279687)) (node (lf 62129856700463) (lf 1062930883168321556) (lf 62129856700463) (lf 62129856700463)) (lf 3457393)) (node (node (lf 10920940896786848227364) (lf 7527055300772736909352) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 5436465229) (lf 909815645750247450) (lf 5436465229) (lf 5436465229)) (node (lf 139654621479094) (lf 882795691481907236) (lf 139654621479094) (lf 139654621479094)) (lf 7527028265980833103888)) (node (node (lf 16174686353) (lf 7896044227642150830124) (lf 16174686353) (lf 16174686353)) (node (lf 104576584825608357357961242) (lf 76969169502220) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326211) (lf 1071984262045827114) (lf 3326211) (lf 3326211)) (lf 8043483061248158040088))) (node (node (node (lf 94568470151309) (lf 9371765730346996776988) (lf 94568470151309) (lf 94568470151309)) (node (lf 8523341879) (lf 9371873831031705026614) (lf 8523341879) (lf 8523341879)) (node (lf 66528037642313) (lf 107756703268878) (lf 66528037642313) (lf 66528037642313)) (lf 3211591)) (node (node (lf 121506572230797) (lf 8043600158137004769310) (lf 121506572230797) (lf 121506572230797)) (node (lf 1053962173398221003) (lf 1071945231396356108) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 140203773485263) (lf 130849266090006) (lf 140203773485263) (lf 140203773485263)) (lf 3416479)) (node (node (lf 59926403964941) (lf 7600896320263237877800) (lf 59926403964941) (lf 59926403964941)) (node (lf 16174948553) (lf 1062939679260966945) (lf 16174948553) (lf 16174948553)) (node (lf 140204713140459) (lf 1044925280483426340) (lf 140204713140459) (lf 140204713140459)) (lf 9371720687753653223440)) (node (node (lf 1499191) (lf 9371873825534146887724) (lf 1499191) (lf 1499191)) (node (lf 6241820749) (lf 738667307253137420) (lf 6241820749) (lf 6241820749)) (node (lf 3490065) (lf 1044946171204288562) (lf 3490065) (lf 3490065)) (lf 7600842268271616311320))) (node (node (node (lf 1220629) (lf 7896134290838605381660) (lf 1220629) (lf 1220629)) (node (lf 499761) (lf 8043744288718243676218) (lf 499761) (lf 499761)) (node (lf 1117024664621220008) (lf 5503500302) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3424597)) (node (node (lf 122058542678175) (lf 7600977379558972555294) (lf 122058542678175) (lf 122058542678175)) (node (lf 112713566560397) (lf 130852689133582) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192107241) (lf 84665751093274) (lf 132507192107241) (lf 132507192107241)) (lf 7526956208386795044880)) (node (node (lf 1062952877763625100) (lf 9371873823335123632168) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 990910679573102740) (lf 129753177489450) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16980599021) (lf 137447141163046) (lf 16980599021) (lf 16980599021)) (lf 7822239221555506102288)) (node (node (lf 12416622745) (lf 9371765740242601426990) (lf 12416622745) (lf 12416622745)) (node (lf 6376087639) (lf 76971317280780) (lf 6376087639) (lf 6376087639)) (node (lf 3359007) (lf 1044942872669470788) (lf 3359007) (lf 3359007)) (lf 6346391615862070296604))) (node (node (node (lf 47832447049751) (lf 6715371534432717832222) (lf 47832447049751) (lf 47832447049751)) (node (lf 9445588753034933305504) (lf 9372081009808703979598) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 132507057873101) (lf 81367216242708) (lf 132507057873101) (lf 132507057873101)) (lf 3539297)) (node (node (lf 1315079681447600132) (lf 9371909846634584522782) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 61028197556295) (lf 10804936726) (lf 61028197556295) (lf 61028197556295)) (node (lf 16913465556) (lf 84667898839066) (lf 16913465556) (lf 16913465556)) (lf 9150287701274697891856)) (node (node (lf 15973466287) (lf 6715425585324827770924) (lf 15973466287) (lf 15973466287)) (node (lf 16711885013) (lf 10805198918) (lf 16711885013) (lf 16711885013)) (node (lf 1056895) (lf 5503336490) (lf 1056895) (lf 1056895)) (lf 9371864802941729341456)) (node (node (lf 94905178124558541550600218) (lf 9372080992216517935150) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14967038111) (lf 81366679191566) (lf 14967038111) (lf 14967038111)) (node (lf 3162411) (lf 1126010965704982602) (lf 3162411) (lf 3162411)) (lf 6420223628153316507676))))) (node (node (node (node (node (lf 1409392645) (lf 9371702679952213475356) (lf 1409392645) (lf 1409392645)) (node (lf 1126004373065261210) (lf 9371765743541136310324) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 778329) (lf 1044916484389896206) (lf 778329) (lf 778329)) (node (lf 3391789) (lf 1071986461069115474) (lf 3391789) (lf 3391789))) (node (node (lf 10330573028833030774804) (lf 9297915704756752678942) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1459208065542299652) (lf 9372081013107238862932) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 139104396091565) (lf 81368558485524) (lf 139104396091565) (lf 139104396091565)) (lf 3178861)) (node (node (lf 12081004709) (lf 9298239963929923944478) (lf 12081004709) (lf 12081004709)) (node (lf 61029271330831) (lf 141302814277654) (lf 61029271330831) (lf 61029271330831)) (node (lf 17114800343) (lf 1125984577425915930) (lf 17114800343) (lf 17114800343)) (lf 6420178585559972954128)) (node (node (lf 3288703017) (lf 8043591158634331406380) (lf 3288703017) (lf 3288703017)) (node (lf 51133398278219) (lf 1044946175029739594) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105597) (lf 107757643005994) (lf 2105597) (lf 2105597)) (lf 8855419019271705673744))) (node (node (node (lf 42332338626565) (lf 9297942725255005323292) (lf 42332338626565) (lf 42332338626565)) (node (lf 16980091061) (lf 9371900851529957670964) (lf 16980091061) (lf 16980091061)) (node (lf 1777873) (lf 90163309215758) (lf 1777873) (lf 1777873)) (lf 3440961)) (node (node (lf 119859250954395) (lf 9297942726354516951070) (lf 119859250954395) (lf 119859250954395)) (node (lf 14027399365) (lf 88520081588236) (lf 14027399365) (lf 14027399365)) (node (lf 13503584177088541343790) (lf 882795691481792534) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3375481)) (node (node (lf 15637749925) (lf 7379508369780556333096) (lf 15637749925) (lf 15637749925)) (node (lf 5436448785) (lf 1071945232335880218) (lf 5436448785) (lf 5436448785)) (node (lf 13872528070709319761976) (lf 1062939679261081636) (lf 13872528070709319761976) (lf 13872528070709319761976)) (lf 6420241635954756255760)) (node (node (lf 1482805) (lf 7896107278036934131756) (lf 1482805) (lf 1482805)) (node (lf 138003676356811) (lf 1062926485121253388) (lf 138003676356811) (lf 138003676356811)) (node (lf 3514795) (lf 1044942872669356082) (lf 3514795) (lf 3514795)) (lf 7600770210677578252312))) (node (node (node (lf 25840603766799) (lf 7896044218846057807900) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819325103) (lf 9371927874227233570870) (lf 12819325103) (lf 12819325103)) (node (lf 1621361843598065704) (lf 107756703334414) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3162443)) (node (node (lf 17044242358287) (lf 7600896314765679738910) (lf 17044242358287) (lf 17044242358287)) (node (lf 1679437) (lf 10804838414) (lf 1679437) (lf 1679437)) (node (lf 9372026984762366017742) (lf 1044946171204288534) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3359103)) (node (node (lf 90673421238059478307602444) (lf 7896107275837910876200) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107619411) (lf 107760797122598) (lf 6107619411) (lf 6107619411)) (node (lf 1144052860663316666) (lf 3355787302) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 7600842263873569800208)) (node (node (lf 11437260579666835849238) (lf 9371927868729675431980) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 8389369885) (lf 76969169698828) (lf 8389369885) (lf 8389369885)) (node (lf 3424537) (lf 129749620506674) (lf 3424537) (lf 3424537)) (lf 8043618169236979400728))) (node (node (node (lf 46732801187861) (lf 8043735265026314502172) (lf 46732801187861) (lf 46732801187861)) (node (lf 96718788214909369626001440) (lf 7822338331533634011208) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16040943819) (lf 127550328815630) (lf 16040943819) (lf 16040943819)) (lf 3359067)) (node (node (lf 270353) (lf 8043708244528061857822) (lf 270353) (lf 270353)) (node (lf 114912724033677) (lf 141297176592404) (lf 114912724033677) (lf 114912724033677)) (node (lf 9445818464107210014896) (lf 84667093368858) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 6198808649475800924176)) (node (node (lf 25841409253391) (lf 9371909852132142661672) (lf 25841409253391) (lf 25841409253391)) (node (lf 14899937495) (lf 111061479538738) (lf 14899937495) (lf 14899937495)) (node (lf 69827243663423) (lf 130849266253862) (lf 69827243663423) (lf 69827243663423)) (lf 7600896307069098344464)) (node (node (lf 33539064487979) (lf 7822338317239982850094) (lf 33539064487979) (lf 33539064487979)) (node (lf 8523604055) (lf 882782498282045452) (lf 8523604055) (lf 8523604055)) (node (lf 3178789) (lf 111056177938502) (lf 3178789) (lf 3178789)) (lf 7379409283991684235292)))) (node (node (node (node (lf 4630683653) (lf 7600833263271384809500) (lf 4630683653) (lf 4630683653)) (node (lf 8389107771) (lf 9371783757939645825076) (lf 8389107771) (lf 8389107771)) (node (lf 1056857) (lf 3355623438) (lf 1056857) (lf 1056857)) (lf 3359023)) (node (node (lf 32437673631771) (lf 7822194193255813709854) (lf 32437673631771) (lf 32437673631771)) (node (lf 116561924391109) (lf 88520082333708) (lf 116561924391109) (lf 116561924391109)) (node (lf 1135039063399415980) (lf 1062930883168059412) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3162479)) (node (node (lf 161631833538599) (lf 7379472340983537303592) (lf 161631833538599) (lf 161631833538599)) (node (lf 1071978771065200842) (lf 88521021112346) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16711868599) (lf 90164651409444) (lf 16711868599) (lf 16711868599)) (lf 7822131135164449013776)) (node (node (lf 7583703057) (lf 7527091331768779194412) (lf 7583703057) (lf 7583703057)) (node (lf 52232909905947) (lf 129753177489490) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195139) (lf 129749620408362) (lf 3195139) (lf 3195139)) (lf 6346382606463792283672))) (node (node (node (lf 42333143932933) (lf 7600869292068403839004) (lf 42333143932933) (lf 42333143932933)) (node (lf 1564735) (lf 7527172402059630149686) (lf 1564735) (lf 1564735)) (node (lf 9445732885817342951584) (lf 3355754510) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3547567)) (node (node (lf 51129237069845) (lf 7600869293167915466782) (lf 51129237069845) (lf 51129237069845)) (node (lf 1663051) (lf 1157532865769537548) (lf 1663051) (lf 1663051)) (node (lf 132507192090799) (lf 5503270934) (lf 132507192090799) (lf 132507192090799)) (lf 3473785)) (node (node (lf 163830319906859) (lf 7379517376979811090472) (lf 163830319906859) (lf 163830319906859)) (node (lf 14027448525) (lf 90162772344865) (lf 14027448525) (lf 14027448525)) (node (lf 8523849851) (lf 882795692421578788) (lf 8523849851) (lf 8523849851)) (lf 7379472327789397770256)) (node (node (lf 11363464596172608782372) (lf 7896125292435443646508) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1126021967399051466) (lf 76968364261388) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3211535) (lf 111055641034802) (lf 3211535) (lf 3211535)) (lf 8855148807692109463576))) (node (node (node (lf 1216014783430656015) (lf 9297996768450533867548) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12819292319) (lf 7600977394952135344186) (lf 12819292319) (lf 12819292319)) (node (lf 136905372803273) (lf 127550328553486) (lf 136905372803273) (lf 136905372803273)) (lf 3342667)) (node (node (lf 52228882915343) (lf 8855274911780210950174) (lf 52228882915343) (lf 52228882915343)) (node (lf 44535388872717) (lf 107760797122574) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 738675004102967322) (lf 1974385) (lf 1974385)) (lf 3473791)) (node (node (lf 103915460010125) (lf 7896125290236420390952) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544200349672429617172) (lf 130852689133606) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 68727732019293) (lf 107756703334438) (lf 68727732019293) (lf 68727732019293)) (lf 7379508356586416799760)) (node (node (lf 3825655833) (lf 8043591159733843034158) (lf 3825655833) (lf 3825655833)) (node (lf 14832853149) (lf 76970511908876) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 1071984262045827122) (lf 3277083) (lf 3277083)) (lf 9298086838244058185752))) (node (node (node (lf 98966516727957) (lf 9298122869240100470812) (lf 98966516727957) (lf 98966516727957)) (node (lf 2105535) (lf 9371909869724328706120) (lf 2105535) (lf 2105535)) (node (lf 68727060930605) (lf 1071984262045827086) (lf 68727060930605) (lf 68727060930605)) (lf 3318163)) (node (node (lf 1319057) (lf 7896161313535881281566) (lf 1319057) (lf 1319057)) (node (lf 130306960629901) (lf 88520618721300) (lf 130306960629901) (lf 130306960629901)) (node (lf 1007699) (lf 1062934181702942746) (lf 1007699) (lf 1007699)) (lf 6715317483540607893520)) (node (node (lf 91276186993368266130636814) (lf 6715398563727063498796) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5973385289) (lf 107762944622660) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711704186097745982) (lf 129749620506662) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 7527172381168909221904)) (node (node (lf 34638576050203) (lf 9298086850338686091310) (lf 34638576050203) (lf 34638576050203)) (node (lf 8523603999) (lf 909804096046317580) (lf 8523603999) (lf 8523603999)) (node (lf 3211559) (lf 130849266352198) (lf 3211559) (lf 3211559)) (lf 7895918118056491204636)))) (node (node (node (node (lf 1646737) (lf 6715398554930970476572) (lf 1646737) (lf 1646737)) (node (lf 4094009373) (lf 7896107282434980642868) (lf 4094009373) (lf 4094009373)) (node (lf 1827037) (lf 84665750994958) (lf 1827037) (lf 1827037)) (lf 3424567)) (node (node (lf 1270064574955225115) (lf 6715398556030482104350) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 47834058006599) (lf 10805583910) (lf 47834058006599) (lf 47834058006599)) (node (lf 1957999) (lf 81369363955732) (lf 1957999) (lf 1957999)) (lf 3309935)) (node (node (lf 57727112241189) (lf 8043555127638289121320) (lf 57727112241189) (lf 57727112241189)) (node (lf 130856783577295) (lf 84671052791834) (lf 130856783577295) (lf 130856783577295)) (node (lf 15503909047) (lf 882795691481841700) (lf 15503909047) (lf 15503909047)) (lf 9297870661063897497616)) (node (node (lf 11879686289) (lf 9371765739143089799212) (lf 11879686289) (lf 11879686289)) (node (lf 50033349713947) (lf 76967290454028) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260675) (lf 129749620506666) (lf 3260675) (lf 3260675)) (lf 7526974227183351070744))) (node (node (node (lf 112710479126669) (lf 7896026204447548293148) (lf 112710479126669) (lf 112710479126669)) (node (lf 8523341883) (lf 9371864823832450269238) (lf 8523341883) (lf 8523341883)) (node (lf 1908967) (lf 5503238158) (lf 1908967) (lf 1908967)) (lf 3293509)) (node (node (lf 85837127663781805736280076) (lf 7600878300367170224158) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 181425459019851) (lf 141296640081932) (lf 181425459019851) (lf 181425459019851)) (node (lf 140203907735759) (lf 5503336470) (lf 140203907735759) (lf 140203907735759)) (lf 3219847)) (node (node (lf 33538124898341) (lf 9297978760649094119464) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027432137) (lf 90170758578212) (lf 14027432137) (lf 14027432137)) (node (lf 8523833403) (lf 1062939679261245476) (lf 8523833403) (lf 8523833403)) (lf 7895981161854204739600)) (node (node (lf 12685058213) (lf 7822347323339725979692) (lf 12685058213) (lf 12685058213)) (node (lf 6241869901) (lf 693631311784656908) (lf 6241869901) (lf 6241869901)) (node (lf 3408145) (lf 130849266253874) (lf 3408145) (lf 3408145)) (lf 9297915701458217795608))) (node (node (node (lf 10035389090458612408334) (lf 7822338307344378200092) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 516153) (lf 7822347331036307374138) (lf 516153) (lf 516153)) (node (lf 1117024664621465768) (lf 107757643005966) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3359055)) (node (node (lf 86441664369572614550765582) (lf 7896107270340352737310) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 130306155323595) (lf 10805198862) (lf 130306155323595) (lf 130306155323595)) (node (lf 111225898279995991998988336) (lf 8560027925209495666714) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 5829855753602429288464)) (node (node (lf 1062952877965025444) (lf 7896134297435675148328) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14832804037) (lf 111061479538730) (lf 14832804037) (lf 14832804037)) (node (lf 14020102025499227422780) (lf 127550328553510) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 9371756716550672252944)) (node (node (lf 8120639529) (lf 7600878309163263246382) (lf 8120639529) (lf 8120639529)) (node (lf 14832738461) (lf 882782497342373900) (lf 14832738461) (lf 14832738461)) (node (lf 3473693) (lf 1126030756914511922) (lf 3473693) (lf 3473693)) (lf 9372026936926361485336))) (node (node (node (lf 30238650343447) (lf 9298140883638609985564) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515681) (lf 8043735292514105196622) (lf 1515681) (lf 1515681)) (node (lf 1639371844329504812) (lf 738671706104954900) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3473761)) (node (node (lf 29139809902597) (lf 8043744273325080887326) (lf 29139809902597) (lf 29139809902597)) (node (lf 8707854109071898083468) (lf 1071945231933227028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980582581) (lf 8560172040397571784730) (lf 16980582581) (lf 16980582581)) (lf 7895909104260166680592)) (node (node (lf 15973351599) (lf 7600842279266732589100) (lf 15973351599) (lf 15973351599)) (node (lf 14564384981) (lf 1071964472111644740) (lf 14564384981) (lf 14564384981)) (node (lf 17114816703) (lf 107756703334442) (lf 17114816703) (lf 17114816703)) (lf 7600977371862391160848)) (node (node (lf 67623924949019) (lf 9371900848231422787630) (lf 67623924949019) (lf 67623924949019)) (node (lf 14967070879) (lf 1071933684510769164) (lf 14967070879) (lf 14967070879)) (node (lf 3424553) (lf 1044946171204354122) (lf 3424553) (lf 3424553)) (lf 9297870667660967264284)))) (node (node (node (node (lf 109962438312080) (lf 7822203199355556839452) (lf 109962438312080) (lf 109962438312080)) (node (lf 12685107373) (lf 8043699249423435006004) (lf 12685107373) (lf 12685107373)) (node (lf 1826977) (lf 84667898478606) (lf 1826977) (lf 1826977)) (lf 3391803)) (node (node (lf 120409073901723) (lf 7895990176750040891422) (lf 120409073901723) (lf 120409073901723)) (node (lf 179226167328839) (lf 88520081457164) (lf 179226167328839) (lf 179226167328839)) (node (lf 69826438094895) (lf 1071938082557280276) (lf 69826438094895) (lf 69826438094895)) (lf 3482023)) (node (node (lf 11879653541) (lf 7822203205952626606120) (lf 11879653541) (lf 11879653541)) (node (lf 5436465225) (lf 88521021472794) (lf 5436465225) (lf 5436465225)) (node (lf 139653413519542) (lf 90164651507748) (lf 139653413519542) (lf 139653413519542)) (lf 7600815242275805528080)) (node (node (lf 32439284441139) (lf 8043618180232095678508) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357895706) (lf 882782497342078988) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3350935) (lf 1071986461069115434) (lf 3350935) (lf 3350935)) (lf 9371648634557661675544))) (node (node (node (lf 112160656195725) (lf 7379535384781250838556) (lf 112160656195725) (lf 112160656195725)) (node (lf 4228243487) (lf 7896161326730020814902) (lf 4228243487) (lf 4228243487)) (node (lf 66528037642281) (lf 4697964558) (lf 66528037642281) (lf 66528037642281)) (lf 3227975)) (node (node (lf 8117414157133615939732) (lf 9297978755151535980574) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 119860593524939) (lf 1125988426924900364) (lf 119860593524939) (lf 119860593524939)) (node (lf 140203773485231) (lf 137447141163030) (lf 140203773485231) (lf 140203773485231)) (lf 3441021)) (node (node (lf 33538124849165) (lf 8043618178033072422952) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174948497) (lf 10804871206) (lf 16174948497) (lf 16174948497)) (node (lf 139105067032763) (lf 1062939679261343780) (lf 139105067032763) (lf 139105067032763)) (lf 6641611572038928285712)) (node (node (lf 34638307680295) (lf 7896161321232462676012) (lf 34638307680295) (lf 34638307680295)) (node (lf 8389369941) (lf 738667308058443788) (lf 8389369941) (lf 8389369941)) (node (lf 3522833) (lf 1062960569982206002) (lf 3522833) (lf 3522833)) (lf 7822203197156533583896))) (node (node (node (lf 15944596496389) (lf 8043708243428550230044) (lf 15944596496389) (lf 15944596496389)) (node (lf 1056829) (lf 8855419042361449857082) (lf 1056829) (lf 1056829)) (node (lf 16040960235) (lf 127550328717326) (lf 16040960235) (lf 16040960235)) (lf 3539285)) (node (node (lf 1318945) (lf 7896125284738862252062) (lf 1318945) (lf 1318945)) (node (lf 130306960629963) (lf 137449758998542) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507192074417) (lf 84667898576922) (lf 132507192074417) (lf 132507192074417)) (lf 7600743184681767469072)) (node (node (lf 8707709976289488437388) (lf 7896161319033439420456) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1761367) (lf 130852689133610) (lf 1761367) (lf 1761367)) (node (lf 16980598973) (lf 107757643005990) (lf 16980598973) (lf 16980598973)) (lf 7896026197850478526480)) (node (node (lf 16711622837) (lf 8043618181331607306286) (lf 16711622837) (lf 16711622837)) (node (lf 6376087631) (lf 1044912086343630860) (lf 6376087631) (lf 6376087631)) (node (lf 3408159) (lf 1062957271447388228) (lf 3408159) (lf 3408159)) (lf 6420178592157042720796))) (node (node (node (lf 1252047977422454807) (lf 6862945487022662680606) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1613893) (lf 8855401042256591503444) (lf 1613893) (lf 1613893)) (node (lf 132507057873069) (lf 81369363726356) (lf 132507057873069) (lf 132507057873069)) (lf 3178857)) (node (node (lf 99517413531813) (lf 8855419026968287068190) (lf 99517413531813) (lf 99517413531813)) (node (lf 43435743043599) (lf 111061479538710) (lf 43435743043599) (lf 43435743043599)) (node (lf 16913465524) (lf 909811792627712026) (lf 16913465524) (lf 16913465524)) (lf 9297861653864642740240)) (node (node (lf 1450033) (lf 6862999537914772619308) (lf 1450033) (lf 1450033)) (node (lf 14564368537) (lf 130852689133638) (lf 14564368537) (lf 14564368537)) (node (lf 1056893) (lf 127550328553514) (lf 1056893) (lf 1056893)) (lf 7822347307946563190800)) (node (node (lf 138001394393243) (lf 7379517383576880857140) (lf 138001394393243) (lf 138001394393243)) (node (lf 17114587343) (lf 81367216062478) (lf 17114587343) (lf 17114587343)) (node (lf 3195179) (lf 8781713139655863271498) (lf 3195179) (lf 3195179)) (lf 7527028272577902870556))))) (node (node (node (node (node (lf 2483134469) (lf 6641602571436743295004) (lf 2483134469) (lf 2483134469)) (node (lf 4094124085) (lf 7527109350565335220276) (lf 4094124085) (lf 4094124085)) (node (lf 778321) (lf 1071938082556772366) (lf 778321) (lf 778321)) (node (lf 3457325) (lf 1126029657402867794) (lf 3457325) (lf 3457325))) (node (node (lf 14563877013) (lf 6862963501421172195358) (lf 14563877013) (lf 14563877013)) (node (lf 1459212463588810756) (lf 9298239994716249522262) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 132507057627309) (lf 909808493555761172) (lf 132507057627309) (lf 132507057627309)) (lf 3244397)) (node (node (lf 30239724216359) (lf 9372026940224896368670) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929432590) (lf 129753177489430) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114800311) (lf 8707908122574102265882) (lf 17114800311) (lf 17114800311)) (lf 6862900443329807499280)) (node (node (lf 3288702993) (lf 9371756731943835041836) (lf 3288702993) (lf 3288702993)) (node (lf 51133398278171) (lf 1062960573539254346) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105593) (lf 1071964470836232234) (lf 2105593) (lf 2105593)) (lf 9371927853336512643088))) (node (node (node (lf 24740957921293) (lf 9371729701549977747484) (lf 24740957921293) (lf 24740957921293)) (node (lf 12684992669) (lf 9371927873127721943092) (lf 12684992669) (lf 12684992669)) (node (lf 2105561) (lf 882795691481792526) (lf 2105561) (lf 2105561)) (lf 3473729)) (node (node (lf 119859250970779) (lf 9371729702649489375262) (lf 119859250970779) (lf 119859250970779)) (node (lf 14564270277) (lf 88520081621004) (lf 14564270277) (lf 14564270277)) (node (lf 1648386740299874350) (lf 90165456699414) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3408249)) (node (node (lf 1044936280432255140) (lf 7527082322370501181480) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 7583965257) (lf 1125988427864424474) (lf 7583965257) (lf 7583965257)) (node (lf 2040041) (lf 1071946878650040356) (lf 2040041) (lf 2040041)) (lf 6641602564839673528336)) (node (node (lf 33538661834789) (lf 9371846803936382615596) (lf 33538661834789) (lf 33538661834789)) (node (lf 122610245001371) (lf 1071933684510212108) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 1062957271447273522) (lf 3547567) (lf 3547567)) (lf 7822131139562495524888))) (node (node (node (lf 43432789811215) (lf 8043618171436002656284) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819325087) (lf 9298239977124063477814) (lf 12819325087) (lf 12819325087)) (node (lf 136905372803303) (lf 4698030094) (lf 136905372803303) (lf 136905372803303)) (lf 3195211)) (node (node (lf 34636696870935) (lf 7822257243650597011486) (lf 34636696870935) (lf 34636696870935)) (node (lf 59928551710789) (lf 10804871182) (lf 59928551710789) (lf 59928551710789)) (node (lf 9372026984762366017710) (lf 127550328815638) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3383707)) (node (node (lf 97318390243469) (lf 9371846801737359360040) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 10805100582) (lf 1744981) (lf 1744981)) (node (lf 1135045110511911098) (lf 107756703268902) (lf 1135045110511911098) (lf 1135045110511911098)) (lf 7822203192758487072784)) (node (node (lf 12752191671) (lf 7379508373079091216430) (lf 12752191671) (lf 12752191671)) (node (lf 14832853205) (lf 909804095509151756) (lf 14832853205) (lf 14832853205)) (node (lf 3473689) (lf 130849266352178) (lf 3473689) (lf 3473689)) (lf 7896125281440327368728))) (node (node (node (lf 46732801122309) (lf 9371900838335818137628) (lf 46732801122309) (lf 46732801122309)) (node (lf 1564861) (lf 9371864833728054919240) (lf 1564861) (lf 1564861)) (node (lf 16846250187) (lf 129749620506638) (lf 16846250187) (lf 16846250187)) (lf 3391835)) (node (node (lf 1319071) (lf 8855364983772758523934) (lf 1319071) (lf 1319071)) (node (lf 130306155323533) (lf 88520618491924) (lf 130306155323533) (lf 130306155323533)) (node (lf 9445818464107209818288) (lf 909811792090644506) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 6346382602065745772560)) (node (node (lf 61026049810471) (lf 9371927866530652176424) (lf 61026049810471) (lf 61026049810471)) (node (lf 5973401685) (lf 10805198898) (lf 5973401685) (lf 5973401685)) (node (lf 14093889002893577404510) (lf 111056177938470) (lf 14093889002893577404510) (lf 14093889002893577404510)) (lf 8043618164838932889616)) (node (node (lf 33539064487963) (lf 9371864819434403758126) (lf 33539064487963) (lf 33539064487963)) (node (lf 6376054815) (lf 76971317444620) (lf 6376054815) (lf 6376054815)) (node (lf 3227941) (lf 1044946171204288582) (lf 3227941) (lf 3227941)) (lf 7526983236581629083676)))) (node (node (node (node (lf 4630814725) (lf 8043555121041219354652) (lf 4630814725) (lf 4630814725)) (node (lf 4094074925) (lf 7527172400960118521908) (lf 4094074925) (lf 4094074925)) (node (lf 729121) (lf 4697800718) (lf 729121) (lf 729121)) (lf 3457327)) (node (node (lf 50029859676187) (lf 8043555122140730982430) (lf 50029859676187) (lf 50029859676187)) (node (lf 13691846853) (lf 10805583886) (lf 13691846853) (lf 13691846853)) (node (lf 1080994218401956012) (lf 1071938082557018132) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3211631)) (node (node (lf 1384489) (lf 7527046293573482151976) (lf 1384489) (lf 1384489)) (node (lf 122059751022794) (lf 88521021145114) (lf 122059751022794) (lf 122059751022794)) (node (lf 17114652887) (lf 90165456715812) (lf 17114652887) (lf 17114652887)) (lf 7895918111459421437968)) (node (node (lf 11879702701) (lf 7600878308063751618604) (lf 11879702701) (lf 11879702701)) (node (lf 52232909840411) (lf 130852689133650) (lf 52232909840411) (lf 52232909840411)) (node (lf 3219847) (lf 130849266253866) (lf 3219847) (lf 3219847)) (lf 6420169582758764707864))) (node (node (node (lf 42334217805837) (lf 8043591149838238384156) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228341815) (lf 9298059833138968330294) (lf 4228341815) (lf 4228341815)) (node (lf 1925351) (lf 107756703236110) (lf 1925351) (lf 1925351)) (lf 3178821)) (node (node (lf 33537051025421) (lf 8043591150937750011934) (lf 33537051025421) (lf 33537051025421)) (node (lf 50033081294923) (lf 88520081850380) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203907735783) (lf 127550328487958) (lf 140203907735783) (lf 140203907735783)) (lf 3506553)) (node (node (lf 163831125213227) (lf 7527091329569755938856) (lf 163831125213227) (lf 163831125213227)) (node (lf 14027448521) (lf 90170758414372) (lf 14027448521) (lf 14027448521)) (node (lf 69827377979483) (lf 8781532974780047196196) (lf 69827377979483) (lf 69827377979483)) (lf 7527046280379342618640)) (node (node (lf 11363464596172608667668) (lf 8043699245025388494892) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 999920078253801626) (lf 76968632696844) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244303) (lf 5503500338) (lf 3244303) (lf 3244303)) (lf 9297870665461944008728))) (node (node (node (lf 1216014783430770703) (lf 9371783744745506291740) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 17114325167) (lf 7822338323837052616762) (lf 17114325167) (lf 17114325167)) (node (lf 136905372803241) (lf 129749620244494) (lf 136905372803241) (lf 136905372803241)) (lf 3391821)) (node (node (lf 52231030431771) (lf 9150422816960100646942) (lf 52231030431771) (lf 52231030431771)) (node (lf 59928551661581) (lf 10805100558) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946281) (lf 738675004639838234) (lf 62129856946281) (lf 62129856946281)) (lf 3506559)) (node (node (lf 130304812884133) (lf 8043699242826365239336) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564368581) (lf 137449758998566) (lf 14564368581) (lf 14564368581)) (node (lf 68727731888189) (lf 4698030118) (lf 68727731888189) (lf 68727731888189)) (lf 7527082309176361648144)) (node (node (lf 3825639465) (lf 9371756733043346669614) (lf 3825639465) (lf 3825639465)) (node (lf 14832804045) (lf 909804095509184524) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 1126027458379579442) (lf 3375389) (lf 3375389)) (lf 9371873814539030609944))) (node (node (node (lf 116558702772373) (lf 9371909845535072895004) (lf 116558702772373) (lf 116558702772373)) (node (lf 1548473) (lf 8043735291414593568844) (lf 1548473) (lf 1548473)) (node (lf 62129722466349) (lf 81369363562516) (lf 62129722466349) (lf 62129722466349)) (lf 3375457)) (node (node (lf 1351717) (lf 8043735266125826129950) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132676) (lf 909815645347594260) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1007667) (lf 1071941381091901466) (lf 1007667) (lf 1007667)) (lf 6862891436130552741904)) (node (node (lf 91277957943850287122137102) (lf 6862972516317008347180) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5973385241) (lf 909834887673495620) (lf 5973385241) (lf 5973385241)) (node (lf 14093889002892771967038) (lf 130849266352166) (lf 14093889002892771967038) (lf 14093889002892771967038)) (lf 7822320286348798918672)) (node (node (lf 67624193450011) (lf 9371873826633658515502) (lf 67624193450011) (lf 67624193450011)) (node (lf 14967070935) (lf 8707773006888699510796) (lf 14967070935) (lf 14967070935)) (node (lf 3227943) (lf 137447141425222) (lf 3227943) (lf 3227943)) (lf 8043492070646436053020)))) (node (node (node (node (lf 1384601) (lf 6862972507520915324956) (lf 1384601) (lf 1384601)) (node (lf 8389107757) (lf 9371846808334429126708) (lf 8389107757) (lf 8389107757)) (node (lf 1827033) (lf 882790193923571726) (lf 1827033) (lf 1827033)) (lf 3506487)) (node (node (lf 1270064576834289691) (lf 6862972508620426952734) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1468220762757857351) (lf 137449759055994) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 69826572574799) (lf 909808494092828692) (lf 69826572574799) (lf 69826572574799)) (lf 3342703)) (node (node (lf 10920724719606218145828) (lf 9371720700947792756776) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 130856783569098) (lf 882794047985975322) (lf 130856783569098) (lf 130856783569098)) (node (lf 139654621610198) (lf 90164651442212) (lf 139654621610198) (lf 139654621610198)) (lf 6420223621556246741008)) (node (node (lf 16174686381) (lf 7600896322462261133356) (lf 16174686381) (lf 16174686381)) (node (lf 67626072694811) (lf 738667307118739468) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293443) (lf 130849266352170) (lf 3293443) (lf 3293443)) (lf 7600761203478323494936))) (node (node (node (lf 112711552868493) (lf 8043600157037493141532) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228309039) (lf 7822347328837284118582) (lf 4228309039) (lf 4228309039)) (node (lf 1958119) (lf 130849265991694) (lf 1958119) (lf 1958119)) (lf 3342661)) (node (node (lf 85837127663781805736230924) (lf 7822239229252087496734) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 120410416455883) (lf 1062926485121409036) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203907735727) (lf 127550328553494) (lf 140203907735727) (lf 140203907735727)) (lf 3375485)) (node (node (lf 24741897609229) (lf 9371765736944066543656) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174948557) (lf 909817295487451172) (lf 16174948557) (lf 16174948557)) (node (lf 69827243499579) (lf 909817290185850916) (lf 69827243499579) (lf 69827243499579)) (lf 8043555114444149587984)) (node (node (lf 12148056213) (lf 7896134299634698403884) (lf 12148056213) (lf 12148056213)) (node (lf 8389369947) (lf 7453178237092054122508) (lf 8389369947) (lf 8389369947)) (node (lf 3440913) (lf 137447141326898) (lf 3440913) (lf 3440913)) (lf 9371702677753190219800))) (node (node (node (lf 10035389090458612408332) (lf 8043699236229295472668) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 516145) (lf 8043708259921224646714) (lf 516145) (lf 516145)) (node (lf 1080992019110232232) (lf 1044942872669356046) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3457359)) (node (node (lf 104464343359642) (lf 8043681222930297585694) (lf 104464343359642) (lf 104464343359642)) (node (lf 114912724082829) (lf 8657715214) (lf 114912724082829) (lf 114912724082829)) (node (lf 111225898279995991730552880) (lf 8707601877799440515098) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 6346364587667236257808)) (node (node (lf 1062946280693858444) (lf 8043708250025619996712) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510330671253) (lf 10805198890) (lf 121510330671253) (lf 121510330671253)) (node (lf 114852675792889672121417788) (lf 129749620244518) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 7379517363785671557136)) (node (node (lf 8120639513) (lf 7822239238048180518958) (lf 8120639513) (lf 8120639513)) (node (lf 16980353181) (lf 76970511974412) (lf 16980353181) (lf 16980353181)) (node (lf 3490077) (lf 107757643022404) (lf 3490077) (lf 3490077)) (lf 9372080980121890029592))) (node (node (node (lf 47830836387863) (lf 9371927859933582409756) (lf 47830836387863) (lf 47830836387863)) (node (lf 2105529) (lf 9371900865823608832078) (lf 2105529) (lf 2105529)) (node (lf 1639378441399271468) (lf 81367216209940) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3490145)) (node (node (lf 1315075283132653572) (lf 8855401012569777553438) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1695823) (lf 1125988427461771284) (lf 1695823) (lf 1695823)) (node (lf 16711852213) (lf 8707745992987516633114) (lf 16711852213) (lf 16711852213)) (lf 8043483056850111528976)) (node (node (lf 130854635831471) (lf 7822203208151649861676) (lf 130854635831471) (lf 130854635831471)) (node (lf 16711885015) (lf 1126007669787672644) (lf 16711885015) (lf 16711885015)) (node (lf 140204578824383) (lf 4698030122) (lf 140204578824383) (lf 140204578824383)) (lf 7896125277042280857616)) (node (node (lf 67623924883483) (lf 9298122879135705120814) (lf 67623924883483) (lf 67623924883483)) (node (lf 14967038159) (lf 1125976880844521484) (lf 14967038159) (lf 14967038159)) (node (lf 3457321) (lf 1062960569982271562) (lf 3457321) (lf 3457321)) (lf 9371657643955939688476)))) (node (node (node (node (lf 1155085) (lf 7895990175650529263644) (lf 1155085) (lf 1155085)) (node (lf 12685107357) (lf 9371864822732938641460) (lf 12685107357) (lf 12685107357)) (node (lf 1810649) (lf 1044919782924828686) (lf 1810649) (lf 1810649)) (lf 3350935)) (node (node (lf 102265185861787) (lf 8043564129339985739806) (lf 102265185861787) (lf 102265185861787)) (node (lf 1646665) (lf 725164211797442572) (lf 1646665) (lf 1646665)) (node (lf 1648386740367253582) (lf 1125981278891032596) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3506545)) (node (node (lf 128104984289445) (lf 8043564134837543878696) (lf 128104984289445) (lf 128104984289445)) (node (lf 7583965263) (lf 141297579606042) (lf 7583965263) (lf 7583965263)) (node (lf 2039929) (lf 909817289648783396) (lf 2039929) (lf 2039929)) (lf 7822176171160722800656)) (node (node (lf 3691421747) (lf 7527172396562072010796) (lf 3691421747) (lf 3691421747)) (node (lf 138003542139083) (lf 76970511679500) (lf 138003542139083) (lf 138003542139083)) (node (lf 3416479) (lf 107756837699634) (lf 3416479) (lf 3416479)) (lf 6198817661073102192664))) (node (node (node (lf 112161729937549) (lf 7527109337371195686940) (lf 112161729937549) (lf 112161729937549)) (node (lf 8523341871) (lf 9298113876334496874550) (lf 8523341871) (lf 8523341871)) (node (lf 62129453998121) (lf 5503270926) (lf 62129453998121) (lf 62129453998121)) (lf 3260743)) (node (node (lf 8117414157133615939724) (lf 9371765731446508404766) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 128656686547147) (lf 88520618311694) (lf 128656686547147) (lf 128656686547147)) (node (lf 140203773452495) (lf 107757643005974) (lf 140203773452495) (lf 140203773452495)) (lf 3473789)) (node (node (lf 59926403915789) (lf 9371783751342576058408) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033618231379) (lf 17247322150) (lf 50033618231379) (lf 50033618231379)) (node (lf 138004481663163) (lf 1071946878650302500) (lf 138004481663163) (lf 138004481663163)) (lf 6715398548333900709904)) (node (node (lf 30239992635415) (lf 8043735273822407524396) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820701) (lf 738667309400621068) (lf 6241820701) (lf 6241820701)) (node (lf 3277079) (lf 1071967769371164722) (lf 3277079) (lf 3277079)) (lf 7895990173451506008088))) (node (node (node (lf 29139004497941) (lf 9298086840443081441308) (lf 29139004497941) (lf 29139004497941)) (node (lf 466993) (lf 9150566947541339553850) (lf 466993) (lf 466993)) (node (lf 16846266603) (lf 129749620408334) (lf 16846266603) (lf 16846266603)) (lf 3359063)) (node (node (lf 270367) (lf 8043699237328807100446) (lf 270367) (lf 270367)) (node (lf 121509793849485) (lf 88520618328084) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507191877809) (lf 84665751126042) (lf 132507191877809) (lf 132507191877809)) (lf 7822104113566684741648)) (node (node (lf 1433647) (lf 8043735271623384268840) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 137449758998570) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980484317) (lf 1071964470836232230) (lf 16980484317) (lf 16980484317)) (lf 9297978747454954586128)) (node (node (lf 16711622825) (lf 7527172397661583638574) (lf 16711622825) (lf 16711622825)) (node (lf 8523604059) (lf 1062926485121548300) (lf 8523604059) (lf 8523604059)) (node (lf 3440927) (lf 1071964470836346948) (lf 3440927) (lf 3440927)) (lf 6641539521041959993372))) (node (node (node (lf 1252047979033116695) (lf 7822176178857304195102) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 46734412161093) (lf 9298122900026426048596) (lf 46734412161093) (lf 46734412161093)) (node (lf 139104127639757) (lf 1044916484390076436) (lf 139104127639757) (lf 139104127639757)) (lf 3228009)) (node (node (lf 98967590600869) (lf 9150566932148176764958) (lf 98967590600869) (lf 98967590600869)) (node (lf 52232104534031) (lf 10805198870) (lf 52232104534031) (lf 52232104534031)) (node (lf 16644735156) (lf 1044919782925287450) (lf 16644735156) (lf 16644735156)) (lf 9371648630159615164432)) (node (node (lf 3288719401) (lf 7527082324569524437036) (lf 3288719401) (lf 3288719401)) (node (lf 16711885001) (lf 137449758998598) (lf 16711885001) (lf 16711885001)) (node (lf 1056889) (lf 129749620244522) (lf 1056889) (lf 1056889)) (lf 8043708236831480463376)) (node (node (lf 138001528610971) (lf 7527091336166825705524) (lf 138001528610971) (lf 138001528610971)) (node (lf 14966972575) (lf 81368558239758) (lf 14966972575) (lf 14966972575)) (node (lf 3244331) (lf 1062977062656868434) (lf 3244331) (lf 3244331)) (lf 7600815248872875294748))))) (node (node (node (node (node (lf 4630618117) (lf 6862963500321660567580) (lf 4630618117) (lf 4630618117)) (node (lf 4094124077) (lf 7600896326860307644468) (lf 4094124077) (lf 4094124077)) (node (lf 761945) (lf 2550317070) (lf 761945) (lf 761945)) (node (lf 3506477) (lf 1126030756914511954) (lf 3506477) (lf 3506477))) (node (node (lf 972878685320454292) (lf 7379472335485979164702) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1459212463857246212) (lf 9372081014206750490710) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 139104127393965) (lf 81369363791892) (lf 139104127393965) (lf 139104127393965)) (lf 3309933)) (node (node (lf 161631296618535) (lf 9372080983420424912926) (lf 161631296618535) (lf 161631296618535)) (node (lf 131405666967755) (lf 130852689133590) (lf 131405666967755) (lf 131405666967755)) (node (lf 16711999703) (lf 90163309232164) (lf 16711999703) (lf 16711999703)) (lf 7526983229984559317008)) (node (node (lf 3288670225) (lf 6863008545114027376684) (lf 3288670225) (lf 3288670225)) (node (lf 51133398212635) (lf 1071967772794011722) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105585) (lf 111055641034794) (lf 2105585) (lf 2105585)) (lf 9372080975723843518480))) (node (node (node (lf 42333143965709) (lf 6862999529118679597084) (lf 42333143965709) (lf 42333143965709)) (node (lf 16980091053) (lf 8043618185729653817398) (lf 16980091053) (lf 16980091053)) (node (lf 1777825) (lf 90165456699406) (lf 1777825) (lf 1777825)) (lf 3506497)) (node (node (lf 15944730714125) (lf 6862999530218191224862) (lf 15944730714125) (lf 15944730714125)) (node (lf 15638012101) (lf 88520081686540) (lf 15638012101) (lf 15638012101)) (node (lf 140203907735787) (lf 5503238166) (lf 140203907735787) (lf 140203907735787)) (lf 3424633)) (node (node (lf 32438747504683) (lf 7822230227550390878248) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436416017) (lf 90162503909409) (lf 5436416017) (lf 5436416017)) (node (lf 2040025) (lf 1125990074983792676) (lf 2040025) (lf 2040025)) (lf 6715389541134645952528)) (node (node (lf 29140480991253) (lf 7600977387255553949740) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003676356763) (lf 666609714020384780) (lf 138003676356763) (lf 138003676356763)) (node (lf 3178765) (lf 1071964470836232242) (lf 3178765) (lf 3178765)) (lf 7895918115857467949080))) (node (node (node (lf 43433863553039) (lf 8855274910680699322396) (lf 43433863553039) (lf 43433863553039)) (node (lf 17114325179) (lf 9372026953419035902006) (lf 17114325179) (lf 17114325179)) (node (lf 132506789404873) (lf 111055640870926) (lf 132506789404873) (lf 132506789404873)) (lf 3244363)) (node (node (lf 52228882915351) (lf 7896044219945569435678) (lf 52228882915351) (lf 52228882915351)) (node (lf 42336231399437) (lf 10804936718) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855513644349823500462) (lf 129749620506646) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408255)) (node (node (lf 130304007577765) (lf 7600977385056530694184) (lf 130304007577765) (lf 130304007577765)) (node (lf 46734814781461) (lf 111061479538726) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144052309766652090) (lf 5503270950) (lf 1144052309766652090) (lf 1144052309766652090)) (lf 9371729694952907980816)) (node (node (lf 3825655861) (lf 7527082325669036064814) (lf 3825655861) (lf 3825655861)) (node (lf 14832853197) (lf 76971317182476) (lf 14832853197) (lf 14832853197)) (node (lf 3490073) (lf 137447141425202) (lf 3490073) (lf 3490073)) (lf 7896134288639582126104))) (node (node (node (lf 117108525703317) (lf 8043744272225569259548) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564849) (lf 9371900862525073948744) (lf 1564849) (lf 1564849)) (node (lf 1941613) (lf 130849266352142) (lf 1941613) (lf 1941613)) (lf 3490139)) (node (node (lf 1319069) (lf 9298086841542593069086) (lf 1319069) (lf 1319069)) (node (lf 130306960629957) (lf 141297176625172) (lf 130306960629957) (lf 130306960629957)) (node (lf 9445818464106941382832) (lf 84667898675226) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 6420169578360718196752)) (node (node (lf 61026049810447) (lf 9372026945722454507560) (lf 61026049810447) (lf 61026049810447)) (node (lf 5973401673) (lf 127554154201138) (lf 5973401673) (lf 5973401673)) (node (lf 14093889002893577404478) (lf 1071967769371164710) (lf 14093889002893577404478) (lf 14093889002893577404478)) (lf 9297996761853464100880)) (node (node (lf 33539064422427) (lf 7822347324439237607470) (lf 33539064422427) (lf 33539064422427)) (node (lf 8523604047) (lf 1062926485121712140) (lf 8523604047) (lf 8523604047)) (node (lf 3309861) (lf 127550328815686) (lf 3309861) (lf 3309861)) (lf 7600770212876601507868)))) (node (node (node (node (lf 1253521) (lf 9297933718055750565916) (lf 1253521) (lf 1253521)) (node (lf 4094074909) (lf 7600959377255090946100) (lf 4094074909) (lf 4094074909)) (node (lf 1056849) (lf 111055640641550) (lf 1056849) (lf 1056849)) (lf 3424565)) (node (node (lf 50031738724379) (lf 9297933719155262193694) (lf 50031738724379) (lf 50031738724379)) (node (lf 14228717765) (lf 88520619204628) (lf 14228717765) (lf 14228717765)) (node (lf 1135037413930401964) (lf 1125981278890770452) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3244399)) (node (node (lf 26940786663461) (lf 7600833269868454576168) (lf 26940786663461) (lf 26940786663461)) (node (lf 130855844045002) (lf 84665751052314) (lf 130855844045002) (lf 130855844045002)) (node (lf 17114652855) (lf 1044925280483065892) (lf 17114652855) (lf 17114652855)) (lf 8043492064049366286352)) (node (node (lf 16174686383) (lf 7822239236948668891180) (lf 16174686383) (lf 16174686383)) (node (lf 67626341195803) (lf 137449758998610) (lf 67626341195803) (lf 67626341195803)) (node (lf 3227907) (lf 111056177938474) (lf 3227907) (lf 3227907)) (lf 6715317487938654404632))) (node (node (node (lf 9887797121270329483268) (lf 6863008536317934354460) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4228341807) (lf 9371846809433940754486) (lf 4228341807) (lf 4228341807)) (node (lf 1917158) (lf 4697931790) (lf 1917158) (lf 1917158)) (lf 3195205)) (node (node (lf 51129237069837) (lf 6863008537417445982238) (lf 51129237069837) (lf 51129237069837)) (node (lf 181424653697099) (lf 909815644810723340) (lf 181424653697099) (lf 181424653697099)) (node (lf 132507192058063) (lf 107756703334422) (lf 132507192058063) (lf 132507192058063)) (lf 3539321)) (node (node (lf 163831125229611) (lf 7822239234749645635624) (lf 163831125229611) (lf 163831125229611)) (node (lf 16174948559) (lf 882795691481792545) (lf 16174948559) (lf 16174948559)) (node (lf 69827377979451) (lf 9224254832549881741348) (lf 69827377979451) (lf 69827377979451)) (lf 7600833256674315042832)) (node (node (lf 12416622757) (lf 8855355984270085161004) (lf 12416622757) (lf 12416622757)) (node (lf 1126021967399051418) (lf 76971317051404) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3293455) (lf 127550328717362) (lf 3293455) (lf 3293455)) (lf 6715371531134182948888))) (node (node (node (lf 10035244966473436872716) (lf 7896107269240841109532) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 17114325151) (lf 8043699252721969889338) (lf 17114325151) (lf 17114325151)) (node (lf 132506789159081) (lf 130849266089998) (lf 132506789159081) (lf 132506789159081)) (lf 3457357)) (node (node (lf 86441664369572614550798358) (lf 9297996769550045495326) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 100344827939109294114947084) (lf 111061479538702) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856946257) (lf 738675005982015514) (lf 62129856946257) (lf 62129856946257)) (lf 3539327)) (node (node (lf 130303739076749) (lf 9371864816135868874792) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307415701) (lf 107762944606250) (lf 119311307415701) (lf 119311307415701)) (node (lf 14020102025499227553884) (lf 111055640870950) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 7822230214356251344912)) (node (node (lf 3825639449) (lf 7379517380278345973806) (lf 3825639449) (lf 3825639449)) (node (lf 14832803997) (lf 76971317215244) (lf 14832803997) (lf 14832803997)) (node (lf 3391773) (lf 1071986461069115442) (lf 3391773) (lf 3391773)) (lf 9371900836136794882072))) (node (node (node (lf 116560313385109) (lf 8855419025868775440412) (lf 116560313385109) (lf 116560313385109)) (node (lf 1548465) (lf 9371900864724097204300) (lf 1548465) (lf 1548465)) (node (lf 1639378441600868428) (lf 693635709831168020) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3408225)) (node (node (lf 29140078370853) (lf 8855392005370522796062) (lf 29140078370853) (lf 29140078370853)) (node (lf 8117504253868195217548) (lf 88520618819604) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 679987) (lf 1125984577425653786) (lf 679987) (lf 679987)) (lf 7600761199080276983824)) (node (node (lf 12752126127) (lf 7379481350381815316524) (lf 12752126127) (lf 12752126127)) (node (lf 5973286937) (lf 107762944720964) (lf 5973286937) (lf 5973286937)) (node (lf 17114816751) (lf 137447141425190) (lf 17114816751) (lf 17114816751)) (lf 7896107262643771342864)) (node (node (lf 32439015923739) (lf 7896161322331974303790) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967070927) (lf 1044912086343893004) (lf 14967070927) (lf 14967070927)) (node (lf 3309863) (lf 1071984262045827142) (lf 3309863) (lf 3309863)) (lf 8855148809891132719132)))) (node (node (node (node (lf 1646745) (lf 7527055294175667142684) (lf 1646745) (lf 1646745)) (node (lf 8389107741) (lf 7600977391653600460852) (lf 8389107741) (lf 8389107741)) (node (lf 1827025) (lf 84667093172238) (lf 1827025) (lf 1827025)) (lf 3522871)) (node (node (lf 102815008792731) (lf 7600842271570151194654) (lf 102815008792731) (lf 102815008792731)) (node (lf 179225630408775) (lf 88520081391628) (lf 179225630408775) (lf 179225630408775)) (node (lf 69826572574767) (lf 1044916484390404116) (lf 69826572574767) (lf 69826572574767)) (lf 3375473)) (node (node (lf 10920940896786848227366) (lf 6715398561528040243240) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1712209) (lf 88521021374490) (lf 1712209) (lf 1712209)) (node (lf 139654621610166) (lf 90165456748580) (lf 139654621610166) (lf 139654621610166)) (lf 7379454313390888255504)) (node (node (lf 16174686377) (lf 7822257251347178405932) (lf 16174686377) (lf 16174686377)) (node (lf 67626072629275) (lf 76968632631308) (lf 67626072629275) (lf 67626072629275)) (node (lf 3318163) (lf 137447141425194) (lf 3318163) (lf 3318163)) (lf 7895909108658213191704))) (node (node (node (lf 112711552966797) (lf 9297978754052024352796) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228309023) (lf 9298086854736732602422) (lf 4228309023) (lf 4228309023)) (node (lf 1908841) (lf 3355787278) (lf 1908841) (lf 1908841)) (lf 3162439)) (node (node (lf 86322065875085) (lf 7896026205547059920926) (lf 86322065875085) (lf 86322065875085)) (node (lf 129207314784459) (lf 1062938032141598732) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507191861423) (lf 129749620244502) (lf 132507191861423) (lf 132507191861423)) (lf 3391869)) (node (node (lf 59926403964965) (lf 7527109343968265453608) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027432081) (lf 90170758676516) (lf 14027432081) (lf 14027432081)) (node (lf 8255135803) (lf 9224281854147646013476) (lf 8255135803) (lf 8255135803)) (lf 9297933711458680799248)) (node (node (lf 846777897163456660) (lf 8043708252224643252268) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6241869853) (lf 693631313932140556) (lf 6241869853) (lf 6241869853)) (node (lf 3457297) (lf 111056177938482) (lf 3457297) (lf 3457297)) (lf 7527046284777389129752))) (node (node (node (lf 936845490254913676) (lf 9371864809538799108124) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 499769) (lf 8043735281518988918842) (lf 499769) (lf 499769)) (node (lf 1117020816129196200) (lf 1071964470836232206) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3391829)) (node (node (lf 999903581619609754) (lf 9298059819944828796958) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 130305886871749) (lf 129753177489422) (lf 130305886871749) (lf 130305886871749)) (node (lf 111225898279994892218925104) (lf 8781388854094412939290) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 6420151563962208682000)) (node (node (lf 1062952877965025420) (lf 9298086847040151207976) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14295802005) (lf 127554154201130) (lf 14295802005) (lf 14295802005)) (node (lf 14020102025498287898684) (lf 130849266090022) (lf 14020102025498287898684) (lf 14020102025498287898684)) (lf 7527091316375616405520)) (node (node (lf 12416639157) (lf 9297978763947629002798) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 909804095509250060) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 909834882371895364) (lf 3522845) (lf 3522845)) (lf 6198817663272125448220))) (node (node (node (lf 47832447000599) (lf 9372080982320913285148) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450145) (lf 9371909873022863589454) (lf 1450145) (lf 1450145)) (node (lf 139104396091627) (lf 81369363693588) (lf 139104396091627) (lf 139104396091627)) (lf 3514795)) (node (node (lf 1315079681179164676) (lf 9298122870339612098590) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 44535523106831) (lf 10804871190) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980287669) (lf 8781532969282489057306) (lf 16980287669) (lf 16980287669)) (lf 8855139796094808195088)) (node (node (lf 130854635831471) (lf 9371729710346070769708) (lf 130854635831471) (lf 130854635831471)) (node (lf 14564368585) (lf 111061479538758) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099197104318) (lf 111055640870954) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 8043699229632225706000)) (node (node (lf 94905178124558541550665754) (lf 9372026949020989390894) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114587351) (lf 8781695091172493295628) (lf 17114587351) (lf 17114587351)) (node (lf 3522857) (lf 1071967769371230282) (lf 3522857) (lf 3522857)) (lf 6346436651858344083484)))) (node (node (node (node (lf 15944059559941) (lf 8043564128240474112028) (lf 15944059559941) (lf 15944059559941)) (node (lf 12685058221) (lf 8043708256622689763380) (lf 12685058221) (lf 12685058221)) (node (lf 1810641) (lf 1071941381091704846) (lf 1810641) (lf 1810641)) (lf 3375425)) (node (node (lf 119857371906203) (lf 8855220868584682405918) (lf 119857371906203) (lf 119857371906203)) (node (lf 57729259987013) (lf 738667307118895116) (lf 57729259987013) (lf 57729259987013)) (node (lf 1648386740367253550) (lf 9224416953340374351892) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3539313)) (node (node (lf 12416524453) (lf 9297942731852075089960) (lf 12416524453) (lf 12416524453)) (node (lf 5436465169) (lf 1044923634571608090) (lf 5436465169) (lf 5436465169)) (node (lf 1693423836756377656) (lf 90165456814116) (lf 1693423836756377656) (lf 1693423836756377656)) (lf 8043537100045640073232)) (node (node (lf 3959857203) (lf 7600959372857044434988) (lf 3959857203) (lf 3959857203)) (node (lf 121510733373595) (lf 909804095508955148) (lf 121510733373595) (lf 121510733373595)) (node (lf 3449251) (lf 909834881834975282) (lf 3449251) (lf 3449251)) (lf 6420178589958019465240))) (node (node (node (lf 112161730035853) (lf 7600896313666168111132) (lf 112161730035853) (lf 112161730035853)) (node (lf 8523341855) (lf 9371900852629469298742) (lf 8523341855) (lf 8523341855)) (node (lf 1621361844068098120) (lf 127550328487950) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3293511)) (node (node (lf 8117414157133615890572) (lf 7379535385880762466334) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 128657491853515) (lf 10804707342) (lf 128657491853515) (lf 128657491853515)) (node (lf 140203773452463) (lf 5503500310) (lf 140203773452463) (lf 140203773452463)) (lf 3506557)) (node (node (lf 90673421238059478307651620) (lf 7527172394363048755240) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839167571) (lf 107756703236129) (lf 5839167571) (lf 5839167571)) (node (lf 1144052860663447770) (lf 1125990074984054820) (lf 1144052860663447770) (lf 1144052860663447770)) (lf 7379481334988652527632)) (node (node (lf 11437260579666835947558) (lf 9371900847131911159852) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 8389369933) (lf 7453223273088327909388) (lf 8389369933) (lf 8389369933)) (node (lf 3375385) (lf 1126010965704917042) (lf 3375385) (lf 3375385)) (lf 8855220865286147522584))) (node (node (node (lf 46731190542357) (lf 9371873816738053865500) (lf 46731190542357) (lf 46731190542357)) (node (lf 1056825) (lf 9298140900131284402234) (lf 1056825) (lf 1056825)) (node (lf 15906726091) (lf 130849266253838) (lf 15906726091) (lf 15906726091)) (lf 3424599)) (node (node (lf 270365) (lf 7822347315643144585246) (lf 270365) (lf 270365)) (node (lf 130305886871693) (lf 725164212334313492) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057856721) (lf 84667898609690) (lf 132507057856721) (lf 132507057856721)) (lf 7895891089861657165840)) (node (node (lf 26941189349391) (lf 9371900844932887904296) (lf 26941189349391) (lf 26941189349391)) (node (lf 12617996333166656897046) (lf 107762944606258) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 9445872513899808129212) (lf 111055641034790) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 9371765723749927010320)) (node (node (lf 16711622809) (lf 9371846805035894243374) (lf 16711622809) (lf 16711622809)) (node (lf 6376087583) (lf 1071933684510507020) (lf 6376087583) (lf 6376087583)) (node (lf 3490079) (lf 1126007667170099268) (lf 3490079) (lf 3490079)) (lf 6715326497336932417564))) (node (node (node (lf 84628054252200188107210772) (lf 7895963155152276619294) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 42336097181701) (lf 9371927890719907987540) (lf 42336097181701) (lf 42336097181701)) (node (lf 130307900154029) (lf 1071938082556952596) (lf 130307900154029) (lf 130307900154029)) (lf 3309929)) (node (node (lf 11544101029) (lf 9298140884738121613342) (lf 11544101029) (lf 11544101029)) (node (lf 61028197556239) (lf 8657715222) (lf 61028197556239) (lf 61028197556239)) (node (lf 16913170612) (lf 1062934181703204890) (lf 16913170612) (lf 16913170612)) (lf 6198817656675055681552)) (node (node (lf 3288719377) (lf 7600869300864496861228) (lf 3288719377) (lf 3288719377)) (node (lf 16711884953) (lf 111061479604298) (lf 16711884953) (lf 16711884953)) (node (lf 1056881) (lf 130849266090026) (lf 1056881) (lf 1056881)) (lf 9371900831738748370960)) (node (node (lf 104466222637210) (lf 7822239241346715402292) (lf 104466222637210) (lf 104466222637210)) (node (lf 17114587295) (lf 909808493555515406) (lf 17114587295) (lf 17114587295)) (node (lf 3309867) (lf 1071984262045827154) (lf 3309867) (lf 3309867)) (lf 7895963154052764991516))))))
set_option maxRecDepth 524288 in
private def p22578 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x187633b86668bbf19dc2ef458b8c3a162a32ac69b0ca9193e34d864e8c1b1a6c30646058d36181232fc6a90cbd196635486588c271aa430946658d721992326c6b90c99186e35c861a8cc71b1433145cb8d22172a338c6a10d0916a635085a88cdf1ac433d44118cf21042336c6730821189e33884108c4b19bc20845998cda1042131c62704c51626312826280031624000458b8b3200022c1c58b0001033e06e80ce81a30374068405381c6014a069c0dd01a5135e19284d68453160c114493581d63b822c3c0e31da516062bf8ebe8177039c05d405781d6015a06cc0e501b1035e07280d689cf161c27344e58b0e1392271c58709c513862c384e0810f03a404345778b0215da2afc5830abd00de11280368be71aa42f946298a92151230fc263082224d4314461984c607dc30c861e862b187c131430f84c618ac3144179862a105c187417382e6099c0bc460b8d8a182a2c9c59300013b1676282969e030034142466b83720d6c77645af8cd616ba77fc00d050d3bf670a85fa9df70a6c2508ef98d1e18ea730ce6102153bce779863a8d1f1a843474ef78216165600085950bdd3bd600280f49de71a8434784a49de30d74359c29b0c73000431c86b30b151a36359868c9ddf0bd41594eed9ca2042a775c35b053514ae2958a5e9dd30a7c1414e699cd204b2773c003005d3b963a0877300921c1a771c045008e227271ec0c30b5b01340008e3d0b59020e06f805f03a2020a26bc57f031210f426b4ee18326015a76fc4a1055e192434942298452157a76ec333078e10aa26ac57f09a93b6e0c084d2817f039c05f4ed9842e15522f8c45b0991178613e832105a116de20885b701a510960678399084a178205ac0df0426009405a45858822161403f41d38be2042208cc1d302313b5e16c803a8b7319dc2dc4ed383160ca402845d986ae0a3a2eac3c30bb217542ab4a618786085c2ab80b10bab1afc33b85d4909b298443a884d01221fd2530ced311a202345304ed585120bca2d2c5a50bc139b673684d69da7023c04589008d6f1adc37e802d0e711ade01380291021167610b83c30aa6167435b4ed1886610ba2fac69b0be9170e35485c28c47188c1314ecf8862114a766c0e101060154765c5c30d5216d230bc5a50c2d184636286109d93075428f80830d5a171e33b85c68bb3085c05a45b7883219b22d0c4110b0b170c35486708a4716842db44258b4a19a220cc6c50bb109d62088523122e19c200ac1b500d60054080426b84ea09ac0e285850b02109420c83630a313aee153828c8d4f3aec07b45bb8b4a16ea0d6c0df0359167e13186230b3e1a9c28f46998b421a622fbc5a50bed3b1e14c8ec5850a3b0e31686369d8303840414ebf83160ca426b46a5842e0f0c29185570d4a3af635c86b69d77179c319c66b0c653ae614482a88b9316942e44eb781f60492727c435098517c62f88e4f05313ad62c083fb0855085610a820b040e203a10ac807042a212a2e7c5cf016919d6208867506953ace2bc83b10a6a3abe2088eaf0ad13ac62088e751d5f1b0c3364ead9d2215b2755c35700dd3aa602380450f3d3a9e0c681569d330cb41f78ea31d3210ac15a8aab86ee0a42274c587067213a2554caa9155609e2752c58709d13a8e1e283c705213a863d180430f7118863108262976713bc5d94e9f899a128274ec0790f813a6e0b181069d330cb41864e978432080274ac5691d233a4413149358b4a19e248bc59f0d4d173e20885cf0d7219ba301c935047a245a05ec6b90c0500de07383d3006e02f233ac66f0caf1ae432b45a38b4619d420846518cee1942749c1c704c639d4748c61f0d871b14361459d8b3a1a9428f4e8f88ba123a2e8c45d091906b605a81ad0ba2183e354860e9d1b11742174b3d85f60a5a571cae115c609e259dcb3b167a09e2745c24103fd2b9e5728ae704f138d61578e3502593a2617d8dd481ab039412280d48b5716ac35986449d0f013473d863a9d0b118473f4e838bd61912740c2171ce539fe21a842e9cfb17b473dc6a10b59163614b86390b1a19141574e798ade10d428d46198d8a186273bc461085d15b62bc83e70ad939d62bc856c9ce715ec1e18263016a1884738c6b90b9d39be2bf84d51cdb098c34c869b0c491976362865c8ca71a5c36286529cd717e4341c6b10d0539a671a82b09ccf058c732ce3b0bf604aa731c1b5020516f634885bc9cc3191c14b463f8cd618fa72fce3f0565397672c812e8b1f163c0004e5b82c604ba300c5e30bd1166e2cd86009cb317fc2cbc0010b2b165c2ca4e57856638d40974e55856638ac14b4e538b3617c2728c5f10536393e2cd86409c9b1acc2d546478c7e19ac2f745fd8d42191a2c8c5fd01ea16442f24e4b85b20a42724c0f90bc617e270ec0011c3a03e2723c165025539160b4810a9c870a7c14b45e38d62178a2d3c6b10b4d39061588e3f8002191c71ec6a10b1d38ee2f581069c7319241594e379c4e0a0a71ac5ff0c9319ac3244e33858a0ac2718c2f91c5f0acc716c29b1c5738543224e2985620a1c713c6430c5b1ac43164e2580160a1a711c28905d9388607b8e1f800238762f186b10b11386e16282869c33042c706812e9c2f17fc0974e158d6618e2709c6a10bf938460b28e091c1f042c706c5fb0bd71acc2f54e0b85f20a6a704c165025d) (ReplayFast.packedGroup 6 0x9d62be81d506e209d2808c49301d6039406d80e701d223243b28a5f108a1f0c52e857b078607541b885210d561ab434c84d514b612cc52a83e9063e168a807c42904ee1134752452b81ca039c295884ca01b014c29185888a57108413885290abe402c804852a9e1301cc0e58f0901a5402e07280e70a6a14bc7cd500981ca039c2968f999f32233a803cb19153a0b24590500589e6145a801c24d097e05da1e5c3cb017508961e58224a00304d407a4fff82ce12821a9c005001a0b421a6c34d06a610aa7fec2d7057d16ae17f81690b553fee22e85590a8912be257832f09cd3fe67a683ef057d3fde214842105da3fca77ac13d1de93fd62778aa69fe703ac073803a9fe313bc5b04e4f8ade393a55dc4eb15753fbe07280e90f4601dc4704fed853a043422b4fe5884e03ac21480e905523f9400d46018c0203d27f5c52509f53fa60de8b449fcf02c406784190b993f96139827702493f8e2e186229fc3085c2a94fdf89d62bd22dac521122e16d27eec0eb01d23f6e086801a8d4f017c02e86a69fb310cc7ebc52508ad3f560a7810282b31c3403986de82ab055413781589fa70bec3594e438602390a26ac18b06521352765c1d506e2020476580529fa3010c11d80d29f9f0c8c1dc86269f9b075428f4fcb85b20a320a5c14d028e09e20a2c145029609e27e4c5590a813f1e1a2806c9f8b0b7c0a7803c9f8718ec14b4fc19f823f0c17f83011b553f0e6de82fb1b650f261e4855e9f83313c62282f9188d130e26184c9031e3a927dfc291057e0a341bb83ef078a0cb42154fbd899a11ca141c2c7050502fe1e980be879f0f3c05f4fbb8672139a7dcc0ff043e04021fdc3fb0aed3ede7d784429f6b0a7c14245ab856616ac0264fb3868e0a1a7d8c29d0035110614f8441052e3ebe31f867e9f5b10d42b7851481af09141f9809b01ad3d660de8f58844b089405d4fab88ca0afa7a0c4611e711036203840b081a14bc1198f409f5308b40e386209f4f0f0c75e8e71017a155405981f502813d3616b8f4c86ff0dfc04344ab88f612ac27244479d4a13942af84471ced3e961118fa3885e11842af4fa185d20a32135c43109b2131a05cc26b01713b661358ed89dbb09ac76e4e9984d63a62215c26b085509e613582789f3f174c0594f9d85860bd415e4f9b9f0a23fa7ccc08d10951a9e35382849f2f0fac11f8eae9f2b125424b8f0e9f271fac03987968f1f1f7c03a878e949f1b0c2b5488d90aa23740458a4e910b1f64446808f11093e4602280431e1d1bf640880350df93e3e05985870ba7148c2e94f8d85f216327c5c35b0372074a7c4c10d020d3e1e14e82969f0b297c04588729f0704e47874f81801a0a0a7bfc9170c4d3df62d186ad0a3d00fe05b803e9e2704bc789804c9ef7231c45780770f413de629688d09eef0b6415e4f7585f616327b9c00b1ee33c141424f6f847e15a27b6ced30c493dae36185689ed303ec0a94f678226041a7b2c1e11cad1a0672986809ec7116c2174f0f9e1e0aba7b0c0c300993d7e08981089ebb179c07a4f5b82d2041a34bcebd0c49199e71c85fe8a9b1b0c73a41818302199c34b869d0d3e1b0c18785a30a9a15aa7acc59502113d5e0a78e629eab117c16f82bc9ea70a7c1418f519d860a5a326c64d0b653d3e22d84c29e9b117c15e4f4b8d7e155a7a4c22502ad3d1e31c829688ab0a7422a4f4585f20aba7a1c3fb06152c0e5818b0104f13d062a98f3f9d7a188279ec68f0bfa384c17f816708da04aa79dce59025916a62d4858e9e7310c42174ee188720a0258ec1311dc1024e2c985cb01252ace5598ab104f12c6e58e8b1b04f1194e182865309a93cde27b85449e6b39640954f33866a3a92798c2c9058a2f4a70dc0010c5a386a797c37b010d3cb60ca84e49d233a442b54f2b8bfa0ac2274c4e9032e065407f4f29801638967828e2482430484793c1af020124d619b8934805f04e40174f0f9e1e192a236c2af08da1282792c59b0d293c8e70f80f49e433c8401d4e9385f63a4c14b4f21844a054a78fc3df08493c761a28f1b9e0a0a1a78ccd5b02c6314a78bcf0505053c5626684408173027c07380b908553c4e2d785fe9e230a9c1474f0f8b3604aa786c1d50c3d3c2e0b3812a9e13177c1314f0782c6042a707ce0f0255389e71382ae9e0b18b40004f038006165a07cc13701f13bbe0b1812a9db704c476d8ee1821a03fa76dc2c308da0a3414e84409c5b0bec71682ae9db307ec0fe82789da73af42a94e25858a0d1c7124ec9965e187a75fc1810c453ace10d81569d53168c3664ea182720b2423a4e93855e3a0614e82c3051939ce2c18e150531298605b80a28d8b13241c08eee8d730bec14d46b189a61aa634c866c8d4b0d5c14846a184723a4a212c0dd0849173e06f85ce8d3708cc759459d8af616722eac0df0ba906b610781ac8d2315ec35246858afa3b2233dc0df1ce519e606f8a608cef3aa4750467381be3a02041c36d0105199e2bf8eda8bc30ee42f0462b8af63b62290c57d0a4102ce06f80b28163037c05845698af215a22b5c5790ad515962bc85648acf15e42b3404f81c6013a28fc57d0a3d15462bd855080ab038c02a405181c6014203fc0e100fd020607080808aa715ec2a945578af6155a2a7c57b0a9d15562bd855489a715fc26946098c5618222ebc62b0bad)) (q (ReplayFast.packedGroup 6 0x20c0e881cb039e24ec5138a09201e141452d884d06520fac07487c301ce211407288c901b613d42798a571f0a0ef41b68f6c8817046407288c903d2039c21482770afe15e42bd8a9514b621347c281e58a721394256842e8107046443885f503ca03a43e180e7108a039446481e901b6098c31085c71d7a171449d80830816295a2e2c11910e217d40f280eb0eca07a480785c50652296a438c0e51192039c11f8237109a141451345f581ce046442280e51192083c10b8a0909e63e122e2c0e90f86039c42280e51192036c13186210b8e3af42058a57077a0db402f861f018e01fa2dac5c70b720dbc5b3440b89e23e141e1855283cb03ac3b28187031624ec8078a5a823307a407580e501b61ea40f2808b04121c3c08c840b080e0db41b7837111da235447e815b095616741878187031622047b488fa8b3b03940e784f5115912ae07286c109e23dea0adc0e501ce08b411988b90a0a213208cc0e503ca022c075870f04121ea40f480db01ce12ac440818703a21674426887111f615fc1948873045a22e428288fd087604642da8054823307440c380e501ce09c413b801d004a029c4428ec102b6171407685f5023121ce0e8818704c629642dc887290e303ac072870f01b610a413b84e509663aa4471889d063e3b8c1178a8d201916763d481d101d60394045870f030e082406d842904ee15e41198a59061e098c05386cf0b72015420283290ad623ec24984e4895703940f2808b01d61c3c3d481e901b6039c43884ab04a6072c0ea81cf117223f4456900f11f60ca4282884d0a1623cc1f185690d9a168c27990128957079404580e503d2039c255822d046622e44268f9911fe0394282859d11f9404613b826902e13e6613884210abe14e4287842e9d5310a413b84b509c912ae0f2808b10e203ac072870f03d2036c07382710852108413b8f99030a05fc0c58885113a23ec25584e51ed2124c25b84b511aa238c4268547064e0f9c2af856b20263aa27ccc1e50116039480888ad0f52036c43882090c46170c18786c11f3213dc7f188eca023036c0f2808b10e2082431185c30f5201747604fe380be3b027ccc1e50412022c0f480e520263dee2a988fe9ed310a413b844f1d492d9e1938a8f9d8221ce053805490e303942bf857d11f6403c47e41f388ca10ba0f2c7a901d6039406d80e701d21fb437a823103e621cc0f284f309e220b40388863040a073c030836d151e2964400900f10de062c4384a59830e21c67f18ec083cb039c0f9887301ca1fb411887a9085209dc43881d506e22964752886f1ef6081c10281e5101a20b47b4880108762d9a7b4c27104ee3da27bdc0e701d61bd40c5837103aa15f406d830f0d5e3f325abcb5b16ae13345ac4a5981ce21c42be842104e2157c07287ed046203ac37a80db085209dc21b8f410a421394357886f03160c3c1038205101a20b428f8547085a3da4229451f8a723b420f9c0e501ce1fb411887a9041607cc43881d506e2147a295c3711f99147e2bd80e701d61bd40f480e501b610a428f84370a421a8c35786c3061e06140bf818b101a207c4378f2d096a124c2b3884c8a3f15ec07380eb0dea036c21482771d4a147c43741f38a9207cc2a1852a8cc313d4431452b83d2039c07287ed09ab2b6c0618b08871f11842a241f3841615ec07280e70fda08c407586f50f5207a406d842904ee141441a807303962c242b784e510de2bdc0c581ef062a070630881c083d3039c29581e90a0a140c1c784d503e61ea4330808b10ce20d403c8af88cc3039445c88f300ee2be226ac0e501d2108413885290abe03ac06d80e7085209dc464876514be21143e18a59144e15ec1e1821706d20f940e582370a4a3a9452d818b0652187a1c7c529083609a42bb842104e2157c07280db01d20e241ca838f1f3207d4355857b0cc2023426a8f7b118e0da41afc6270cbe0d7a330c0e501ce1f84417884300e6072c1b4835f0cc217240404f9981ca039c80841e98a56108413885290abe039407381e91f324046048808f0a621fca7ccc529083609a42bb80eb01ce1e447cc84d5011a1bb4194831f108e12cc41f4f9983ea0dc40ea842104e214a42af86ab0af60e3c1c4884981b63df2409c0eb01ca1c140c588ca8f23039407388cd011a2122355c0e501ce3e6226ac0eb01ca1c14194831f119612cc46141f581ca039c0748791011a1e820f4c529084209c42af80eb01ca036c214827701d207d475286ab03d223243b28a5f0f86297452d857b042e07541b8818b09aa16ec2e4830f019203142cfc587014e01fa0f4c0eb01ca036c0f481ed0f52022c47e88ff0e1e167c47d46ab81d6036c07380e9108a21cc43886f50f3221bc0f481ed0b3f15ec0ea83710a3f062c2cf44d58d5e147a0fac529083609a42958577084209c42af80e501ce10dc80881f303d207b40fa84d50a9721c404588fc89ab1ea407580db01ce15f40ea83710a421a8c35586af0c221a64187854b04ea135404583e907ca031c37a885b10ce07040bf84c10a22204a26ac49301d6039438784d502fe23ec25a889c8a97124c07580e50a96022c38784d5063e23ec25988e28a97124c07580e70dea135418f886f0966216a0fac1f5084209c4294855f01ca039c80988730a962d62809c08b078623fa3d4c0e501ce03a43d4808b0f31) (q (ReplayFast.packedGroup 6 0x82c7b641e781ca039c04180c50122023c0f287ef01d21e240f3842d06de1434768850f0fd61f7c03b8b07160a1334580436f83ce10b410880e70106031404880eb01ca023c37081e50fde0ca40c5857f01d21e240f480db04e2108442685470466157c3f983b50416154c35f86c10b460c3c5a68b7d06d20dbc0e881cb03a50e2e07380e501d21e241b483710fd6140c3f841e78422039c04180c5012203ac072808f0dc207943f78329031615fc074878903d2036c0f387f3076a082c2a986bf0b460db41b483710fd21fac3f884f50a061f7442681cf0819079e10880e70106031404880eb01ca023c37081e50fde0ca40c5857f01d21e2406d82710842157c1c584f309ee1fc43f4842f03aa0dc41d885390c4e168c426891704661484131843703ce2d5a1c5c21101ce020c062809101d6039404786e103ca1fbc0c5857f01d21e240f480db04ee09a43ee8205039e0e2c4268233061e1b3c2b5849702ea1f6a1c5c42104e2157c29c842e8423020c062809101ce0394047841b04d20f641ee838d07161fac42684d501ce020c062808f012203941ed87e707ba213421084bd0422082c10287f31f4a1f72108c0c50106024404780e501ce0f7442683db0fce13043ed822f092603a43c483d90fd6140c3f881d5080603ac37081e50fde0ca40c5857f03d2036c7378263087216e42e3856f16fa01547608295000618e20f2c083018a023c04880e501ce10a413b84e503ca0f741ed884d09661f9a0f2c083018a0244047821103ca0394073842904ee139475285870fe6082c1da857b03d2036c7b6421181ca03a4073878906de0dc43f184bb0fe1079606280e50106024404780e7085209dc2728ea50b0e1fcc105857b092603ac37080e90f1207a406d8405063e0c9c3f387e3095a12dc25d884d0fb61fc4119817f03aa3a42062c08303d203ac07280db01ce09c4214842104ee07d406287e10e0a0794108879103aa17142028329063e0c9c46588c3117e139425684b7088e124c42688950d5608f40bf82171d21171607280c5010607d407387e104221e441b881e5076e036c2e2884d07ba1a8e2d186ad1f99171604181f504221e441b881d503ca039407380c50fc20edc06d85c51ef916ee2e485bb151d171604180e5018a0f641c6838b07b6231c46185c5097312e433dc4bd085d171620d826909ab15dc28681f316fd12b6214827709661392108c1e501ca031404180e709aa084425683d907ba231c281884c83cb039406281e901ce10a413b857f0af215ec54a88cb109a0794467421181ca031407387e1010607d41b6836906de231446388bf0a06213425d88130b8a13d428584f1114e22bc355821100ba073c11c867a8b8b0394075870501ce1f842148421003a009c76a88c0897710a413b84ba89ab03940758705085209dc1948327119622fc25dc44b1d4912b604180e501ce03143f083b701b6168c20886bf0b92020c07280e7018a1f841db81f503d2039407387e11fc2233c27884f3118a229c0e78fe2818b020c0fa80eb01ca036c0738271084203a404683df0dda12b44268579018a211c19484d50abe151c23284bb0f2213c42798841104e01c41d8836d00c21894576865707260d2225dc42104e213542af84ad0a8e119421680eb01ce020c04686ed018a211c19480e5109a15e41ef81f5085207541b886a3108610e441d85c501ce020c04680c50976211a421c0db170614841c38f7e8d47147407580e70dda211c19480db0852108421b84510a421ab42d185c587660ec441e8e231081135625681e90a8613522cfc4610a8d031607280e7095a213406280eb01060f7c0fa81e9085209dc07484e51d4a124c21b856b0d92245c2cf8791201e112c00d459f83aa0dc429044ad81d6039c041808d0dda07a42148277095a211c2728ea51d5220540218f4115b512b60738083011a07d40f4859f095a17143c88505105e01cc2b78b088b8b03ac073808d0dda20540218329031615fc1ef81f501b60dc42e285f5882216ec02945c5870a2b4a256c083011a039c2cf881501d61bb41ef81f5083609a42bb84ad0f220dc425d83b5109614e42178fcd0a1a143c3518843105e106403c8fd08b3f020c046841b01ce09dc134840b0aee12b43c884bb076a212c29c9003085d12ee04181f506e2075407580e7011a1bb4194857f07be2122256c26901ce02340fa827304e209dc282882f00e62c1458384cd0a4a2c0a205c4bb023312fc21740c581d6039c041808d0dda07d40728255047e0324062823b046e213440a882f1d521414423879106523b2a041c0e501ce046446484ad14b6020c11f823b109a3aa44ed408381ce046442280e5119210a413b84ad14b6139475285871f0a085c1e1849301d21f0c0418a5d06e2075420580eb0eca07a406d859f109a0fac2b586cd0d9e168c187831f02fe295425b89da8b3f10a413b84e501d61d9407288c901b63aa425989db14aa05fc1f4831f0c3d161e13884211e82157a256c0e902321f0c0418a5d06e2075420580e7108a03ac3b280e51192036c0c58329095a033405480ad1d9912b607487c301d61d9407288c90192031476540cd819a0ca40c5861f04c602ac05785b90b8e161c061807e819b062c06680cb018e098c2dc85c70b3d020e205811901d21f0c07380eb0eca039446481e90bea) (ReplayFast.packedGroup 6 0x34613882770106039407380a1161a09cc13481e301a20e0c58d41e383c62c42068c40b018a08c41ef852900ba0aec04180e501ce028458680eb071610941cc807500e619a430e86f30dd6169436680d10a220e3c2b286fc87170314118852901060e2c2ed861b09de07da1c5c08301ca039c0508b0d07160312205c0c504620f7c02e801d0106039407380a1161a0edc10480b30b9a10641c5c38b01a10fee2e684190cc603441cd838b871e2c8c058c56f0b3d017615d808301ca039c0508b0d164203ac1388429084209dc54e81570272017417890070e59017607280e70142020c15d827704e2055c5908b0d153a04e407587290e6a0e2c29486e504120edc06283df01d21b541558465073619a42eb80b100ba017c3928f370e610e2e07582710842157c59285310e6d0aee04180e501ce02841c5840b16320b0c138842104d20afc15d846508c6157c59283fb1fe62c3459080eb01ce09c413b8a9d02ae009c09c86b7101a14b4407440b858603ac07382ab0076401a1c5c0e501ce02840418b21161a03ac1c58131027200e454e438b8106039407380a1161a03141c58b191f222b021c5c0e501ce02840418b2104ee09c42058157003a2c34062826916162b040b780431dde17e4341847508e6062c19480550716207c4ed820b07863e7a1c5c0e501ce02840418b21161a09dc138840b02ae2c2c5608eef0bf21a0c23a801d018a0e2c5858b0d01ce09dc1348ac102de010c72d88150bf20edc341847508e6085c0c583290166174c02a440b81ca039c0508083161a03142238a9d081a102c09688070bfe007c2cb440d888e2a74073880d003e1034586444781d6039c01c440d9582010c79a440b81ca039c05080831582020c07280e701422c340628b21008604ac2fc868308ea0e2e298838b08ca2c92202c12301fd0e2e07280e7014218a459242759c7e0aba108c391163507a6292845083cf149422941e589da2c42062c0c503ca079c0f480e501ce0284041856f0a722c840bacb23099a3b4458f40c5818a084410481e703d2039407380a101062c8413a8b230a8a119458c8b0d02ea0e2c2348403871e2b021edc0e504e210a4210827705e2055c444438f85fe059c787438b883603ac0728271085209dc47f8713111e0edc0ab801d1f1e0bfc18888e682eb039413b826908d6049c0ba88a284eb0e3c0f3421183ce07942b780c501ca23241db80eb0e0a07940f381e901ce02840418b210852108459184cd163e3b44232853916322c34467821708d211ac4608e3505e20bfc00e8f8e83cb079c0f4808301ca039c050859f164607944688497202222520f2c0e501ce028404181e903ce167c591854708ca150c29480c504ee09a410881e502ea2c3407288a502ce2b020f2c3b716422c8c26684d1099e2a4407280db01d208cc1ee849720221e7c0f2889109e609d445042119646106c07284291202125418588e283cf020c07280e70142106c1348b250422079c2bb836f86de14c4297890086df3de446441e781ca039c0508083164a08440f3836f11922254296840b11a10dbe07285310a5e2274205890083cf039407380a101062c9410880eb06de14c4297870f1202079c25c88e286df039407380a101062c9410880eb11921c1429681e711a212e4461421181ca039c0508083164a1084138855f11fe14dc46741e98106039407380a101d609c4214842104ee07a42af8b25042213941b788ff119e1c4c29a89071d520f6c0f388a286df09dc21480e5084209c40f4855f0106039c0508b2504223a94272838b119214b41b788d087170394298852f12020dbe2538ed08423232c47d8531120507a61b7821101ca0e2c23081e907b619ec47243db81ca10a413b8ea50966161c473438b86de0844062808301ca039c050842904ee1394472838b0a9215142328f4287172c8459180e501d610a413b84e50e221584073849d0d161a0c23784710586009c098804115390dbe10880e5083610a413b859f0a8e1394232830b11c90846062808301ca039c050842904ee09a4108836f0b3e13945918905093605d444f436f885209dc1b784e51e823a921b7c0eb01ca1c44481853906de079c44f436f81ca03ac38888fb0ac22c840ae836f02322c8a1b7c2f501d6039c24f868b0d0611bc23882c3004e0ab409882b900822ed2108c08301ca039c050854903d22c8c2a2846507162c620f4c549071d031604180e501ce0284075842904ee1f843f686e1018a1fbc2728ea50b0e1fcc2988b250a863aa425981e8818b039407387ed0fc2028404180c5164608443f98531164a150c2a2846516320dbc1c5c2ff15810dbe07280e708523d0c3f3421181ca039c05080831642031459184cd163e03ac3708329031603a43c487ed0fc22a4406d82710842157c28f85290fea08cc1ee81e50fba13cc27b87f10fd20dc434d41e5840a073c0cf8618818b039c07580e50dc2020c0508271084203143f9855f0b3e079425f84bd03d31f6c3f381e7808e2b020f2c42104e23e8a062c0e501ce1fb43f080a101061524298838f1649020e07280e704e210840f48083018a0244047821103ce124c0f2884d0b3e08cc2af856b0fe61b1c1da820b1da5079604180c50122023c1c581e70422039c07580e50dc207943f783290afe07a406d8271084215bc2af87f3076a)))) (q (q (ReplayFast.packedGroup 6 0x121423c84810816085402d85550d820c3c0e881d51002100c22684be80b7020c20d80e501ce09a4294852f109a12cc2bb404f8106017423380eb01ca02a43d4808b0e1e02b410880ab04a607b4117815b08060dc40f2840b202618ac35d86bd0d82170c2918ec10b760204053805b063e38f402741e5810602a43d4808b015a0844055815b08060dc407280e704662134117889d03d603ac387820900ba119c20d80db0852097c234832905a2221424388dd004e0f040f2869d0b7219442d18051059e0bf415588e309820c420f2c0eb01ca1c3c194827704d20794181c49302e10b4619480250282181c2dc805484bf0394075870f01ce120424188dd0082009c552421181d6039404180a901161c3c02e80e70afe15ec23488ff0902120c46e8041004e2a2a057c4b50a8a15da056c0eb01ca020c054808b0e1e062c234805d01ce0614442847b02fe2274108842e8157039404180a9011608243d480db01ce02ac203836906da0dc447988ed0806140c2ce884d061e12ac278900a8157039404180a901161ea402e846701ce02ac0e581d5039e22e420188ad0a0a2134279840b2026402c31586b50d8615a41f1850b11e502ae07580e5010602a4045870f04121ea406d8589061e188413186050c9e1a643608e710b8e16d40568873015e097c30f80ab1d81097e04180a90116039444088d501d61c3c104805d08ce10a413b840104be134c234844f09ce0b44205855506de12cc25a8ee311c50b4607580e5010602a4045870f04121ea402e846701ce120c240888511ba00940a180b505a20d4c353425f81ca020c054808b083610a424983030626238a066ce8d0aed02be06d80a904121884056830f0d82162434c852301d60394041808b0e1e0174233841b01ce09a40578051080200940138885111a121c242840b08d215540f2852906de124c2bb40ad81d6039404180a901161c3c104805d08ce039c1918329111a11a42408485081622140128fa68153020c02e80eb01ca036c073842904ee03a446487c30eca02a4056825f080615f41b88ffb093a213411f80cd14b612dc21b84e708b612f452a84bf895e10ba25ec0db0106039446480eb0eca03a43e1825f080615f41b880ad0152039c02e8ffb093a213411f80cd14b60fac233831f008a02bc0c2899b0906102c1e185a31e9502be2c4861f0a4602bc02844bb8786155a25bc57d08ce1a442908a5f0d5e120c18781851335097e0418871015a02a4075876501d21f0c07288c900ba119c06d80e71ff61274426857904be296c0c580cd061e101c1b686c114ae155c2788a5e84bf109402e40ad815203ac3b280e90f860394464808300ba119c06d80e704be072c0ea81cf07f6100c5048505109a0fac27984f50816295c1e1836d00be155c2ea86bf004a009c2d1899b111a0ca42428a5a8153020c02e825704b2084c056820f0152085c4cd8a0914be120c52d80eb0eca0ca407487c31d9a0db41b88a5709ea100a258c55706461a5a256c18b065239b224fc0e701d61bd4422808300ba06140c5880d090611a224ec41b04d211c60f1857688df1204804440d86521aa42c0439581ca039c041805d1ff611bc030808d076e07d407484f109e601c446288a706da017c0e7839480c3020c23781f500ba3fec23380e501ce03a4206884d08e213c427980711082209c1d8836d039e01841cacaf5072a0d2432d85c91d8111c607280e70fc208fc1ef86ab20120ed4238854e88df01747fd808308ce0394073808f01221034426853507ba08cc23787f3041612562a884719ed61ad2237c0e501d2039c3c484f109e601c43f487dd08d7018457a446981ca039c437808b11f5109621482770a4a078c273440d883609a42bb85011ec5100e041840314b9102e04180e501ce3e6a201c0e501ce152a1fdc08301ca039c51388af011a20ba1c5c45d1e71020e02e8ffb01050e0e22d84d90862131215dc45b1e71084613b8269096205c20f2c18b09a5078e22d8e7e82eb062c19486b081a30dc478640c588be028616f82be8107039407380a103ca2c9202ec0e700ba03ac04181310071020e02e808305863fca041c05d1fe609c415d808301ca039c05080eb084203142af8b2501a205d40f185310a5a1da20f1c7670a6a1e1a0bac0d10106039407380a1164a106c1348577086a020c07280e7014209cc138827704d210bc23182111631034604180e501ce028459282bb161a03ac3b281f11621031606280d103c60aec07580e501ce02840418b2108ca0b04256878302ea119433d41e3818a034407280e70142020c5868b19080615bc59140d18576020c07280e701422c34075842904ee167c2a3878509ca2c8c23283830f05031602e801d0576039407380a101062c3406280d103c50e0e7ca8b1883c703ac07386ed0a522c8409685f90d06078c10b847483c703ac07386ed076e0f7c05985cd0cc60e642778b1081a303141ef852900ba007415d808301ca039c0508b0d01d603a411880d10da20edc10483fb0165034606283df0a52017400e82bb0106039407380a101d6034458c84651dae151c1608b15095a078c1db820901660e6c33185cc83c708c41ef852901d6039c37b81e3073619a42d280cf00ea01cc37985110dd5078e59080eb01ce0ed41d886fb08ea1bc434384f10a3e18cc37c8ee1163d) (q (ReplayFast.packedGroup 6 0x155405087f2818f039c07580e50dc2036c063841106460ca43f284850fdd031e07280e7018d02b602d8083009e018404780e501d2039c048878903aa03ac370857d00ba036c0668885015a031e1da83b30fe6121c3f240ad8106039c072804f00c2024406d805b0afa023c07586e101d21e240ea80cd110a0dc402e846704e609dc05687f3014219b434c84830fde062c20680c70c3e10dc3eb82051d6e1f72066c207030a0c3a056c05b0106013c030808f01ca03a407380910f1207541b880eb0dc215f402e846701b6082c2aa830f0d7e062c0c285a30fde221419184850fc902a602d8083009e018404780e501d2039c048878903aa0dc407586e10afa017423380db0a6a0f7411980a90fe60ed410585550d7e1b042d1830f06460ca40c287e50fde121444240a980c208cc02783dd0a6a016c041808f01ca03a407380910f12075407586e10afa017406d80a907661f9424084870fde22140c582071d2902a602e8083009e01840478091014208cc1ee853500b6039407480e70f120dc42be80db1d5d028607380eb01ca1b8419183290fca12043f7406180b615f4027808300ba119c07580e501b6039c0fa837103aa3fec054808d076e1c1424e884d07ba028419380ad00c2168c12c81850d7e155c44284830d55028602780e501ce020c02e8ffb0152023424e884d07ba03ac38283b700b607d41b8857d01b6028419186a28143013c04180a9011a039445f80e700ba3fec24e884d07ba0edc02d81f503aa0dc42be8467084e10a446080a104f6018424086ab0d2210dc154406181ca03ac38280db1196204c194806081430394073808300ba3fec02780a9011a127442680eb0e0a0edc02d81f503aa0dc4139827104ee09a406588c505122dd41cb900916da11f424380a1110a009455440cb80be3b041a586570b8102a607280e7010601747fd849d109a013c3f083df01d61bb402d81f503aa0dc42be846701b603340688847015209640c28807090a120c41e84b10d5502a607380db03ea03ac37680e50fc20f7c0688847047e02a419180cb08de20f2068c18b065202a2066c08300ba3fec0278389070a2e3a054c0a90be9032e07580e70dda119c06d8409064620f42428481042a1aac18786c10aa9031e21d8580815b0c9c030c5bb0821016e030804f0106016c04680e5011e23341db805d08ce039c21482771ff612741ca884d0d560f7480482170aae1ad436180ad04aa204c2b5844d0926139a056c05b0106013c047808d01ca23341ca86ab042e0edc02e84670aae1ad436180e71ff61274426900907ba02b41298568815b016c041804f011e023407288cd072a1aac10b83b700ba119c2ab86c101ce3fec24e884d0af2039406d827704d20c3c11e889503c605c2030c04f0106016c04680e5011e233407487a101d61c141db805d08ce09cc06d80e704d221ec0e881871ff612741ca884d0d5615e410b85570d820c3c11c81c507f5016e027808300c2016a055c0071e35016e07280e70f2202443f8404f8106017407580e7009e211437a805b031611a40558425080502ae02e804f00b6020c073884501d61bd40c58469030a203423d825d01ca1fb4074879906e202ac040807300ea20d44338513085d02ae027805b093e102c07380eb0dea0614406805d010621140c58469090a21541df832304b2098407287ed08ce036c2e085c31d7a189c2aa83e90156216a054c0c301961684040405b81ca039c02787ed01d21e6442280830152016c06180ad04ae081441684f308060dc4040805d01ce013c02d80e50fda03ac37a8043103e011442d80cd108a020c42680c7019608c47b585be819b106c13b82690982400c06640ad815a031e073804f01ca020c42280c700b9016e073804f108a020c072805d00b6031e294849d0a662132056c0e901ce013c3cc80a9015a100c0ea857d108a03943f6823101b6188c48b80e901ce013c3cc80ad0a56100a056c0e901ce013c3cc805d1ff613cc278882d10c601c4235405b81ce03ac02786f500b6014c2d886c30b72211407287ed046203a43cc8083015a100c765807300ea031c41a88670ad2144442640ad8152039c027884501ca1fb411880db01a207b41318205015907b6073808300ba03942bc8a95109a079622e815b8a0210ba068c0e901ce013c3cc81cf015b13cc41640a981ce013c07287ed0106034442680a9015a1004422840b041608c402e84670929034607380e5009e1fb407586f502b6216c0688043103e130480840d1809e039c20580a901ca1004422820b0af6016c3f6823101d21e6407586f501b603420adc0e7009e102c05480e508022114105857b00b61fb411880e90f3203ac37a80db008a034678488350a0a100c0ea900c815b102c07280e7009e2114041805d083609a4294852f08e22132054c0e7009e2114205820b0af6016c07287ed046203a43cc80eb0dea020c06d80a90a5e2134055885b008a0fa478480d1106a141420140ab8a52106c13480e501ce020c205804f108a14bc42684b90aed02a6073804f108a082c2bd805b01ca1fb411880e90f32020c02e846701b6155435f86c1061e072c0ea81cf106a100c4168505109a0fac2d1836d0cc1016e073804f108a03943f6823101d21e6407586f50106017423380db04ee103c204832306520c7c446846910b6) (ReplayFast.packedGroup 6 0x185e30b86ce8e4b073418a431188c20c42388c2c705611c3e19c84888e0b0804122809e8dfb350c2778d468df702dc04f46f989de350a37bcd8502d2351237ac16302ce35b2378c16302d235fa375c13509051aee0f086ba8d8306d4080425187c60942267c007099d032e1de80ca847f15fc11f42318af208c2105c57b041507ae22f81ea830315ec0c046bf816e0272052c1e10182029235dc3a914c1089e0c8822702ad1ac610d81fe8d5f156429f46ad86723cb2355c12302011aa62928fac8cd319a422a46a78ab23a3a228c4d908a11a8e74f8ef9052d1a862ac848a88ab38542f5829708aa041a2c3c4650b0d12e623284b88d3f13bc6bd469d8ae61502272c1e708af115c0cb84e48d37149427c469188c639fa201c2f908051a1e2ac84888d0b38ec2c1467b821a3f5a33cc3930565115608684548cd3132c250448d826212322cac5951c89198e2ca8f068b9b156427f437189da37e212ac4ed171d07d61b881f483e307c42e6420384d21084138820304a90d4e1a980f48b2705942dd4095818602542c94661800e165a32dc5250a2d19662758d588caf13ac6df465189de353a31cc4ef0c5713ac693462989de13ac6e945a59cea034c2d286ce8c3b13bc2758d8089fb149427e4609836a18247314619836a398c0b28609820204c40868e648c0f05940958b1d020d18166cb84ed1af118062768c9e8bef149428a45f58366040a25bc4b71b89176e0f781bd1c210e5e0b283970b0604c42f58f8901fd175e0b285d5837a3bda2e9c4ef1bc5168608985a0834f387c0d345cd9cb2396a2e5c6931d3d15462ab81690aa217b22e4c1631c79171e2cb81671c2d171673584728b83030c0f78f128b7704dc09545b585fe37aa2d0c5951eb5167e7138f808b3b0ea4062458982c63d9a2c3c3a9057d128e2b084a28b0313bc6d5457d8b2a3d9a2bbc4eb1b6915ae0b38f34812b172c04a456583de38220b7c24902dd155e0de8e448aab0e4c719443b858a10ea1cac2b11c560e522a9c2fb1cbd15463478e9e8a970bec201454382263c8a29cc2fb1c5d028626680a08a2304dc2884533853e0e521a4c659069114c62c582fb0c960aba297c64b1e8914b62778df28967001c259452b827200c2290c1390259147e00281351c39144e00281350a23165c70e819f8bfe067c096450f89da3322286c2f51dd5141608981ec8a07044c3008f6689ab0b0c78d43b5868e0ed2269c2cd1e2d13460ca8ea4822f045c2fb869e899f0b3477444c19d0e0a5a25fc30102d238f225ec3011c863be474f44b987520b020d3c009034e03da25bc4ed1c0d12d60f78f3a89670a7c78b4437858610da258cd1f095b13b469f44ab9b4213b46ef449f9b8213b4700449d801a0eba057c29f0c8218d414b8f9d015d125609b84838b2e17fc777447b826e3bba07cc009034e03e223cc1bd1ebd11c670a83de88df13bc674446b826e07bc096443b853e10ea234c00b08a70d1c78d443b80163c5a21cc2971f5e3c521a9c35308e510de17a8400884b3124208c4ed18d1103e27584ef18a110362778c2288130d3c204440b89de346a204c2a50515101e1a38f7088070e4c72f4401853e3d4405740a1894202847b343fb8d2a3a7a1efc35d05350a5631c8294872f059479a40cd853e0e5c06643d59e5618c2066c0cd1e2d0efe31c8394876b002c1428ec307290ebe14f8f05015e0b0c15e839785ea3d1a1cac35d05310e261a3835d053e002c763437386e60d621c2c413083a0d8a1bfc42706c50dbe05b806c86a719c42f2434b853e3d1a05dc09901750c7e1268516843b090413c40bb843a02ea188c56f0a7d0c0e60c8c1f05f2305a17ec0e901ce01aa168c1651ecd09ae0b28c3c84c30a7c14c425f8a3a3eb212ec35b1cf109661618efe84af05742644255875e013a129c2c3053a3c5a128c5790d41032e1b680ca847f038c256423181ba3e5a114c0e31f9d08561028fa884233efc15e420b842e17520fac0e10d09031e21880c6815b0cac056405b8436016a0f6c005200107ae16b8ff883d315ec33c41e7886607a20efc43303cd075622f8ffc830f1184727418588b609aa0bac139025505061e1862a8233077c1bf40d187aa08a2066c2c30579031e26c8452815f0a7c7c040ad865a0a32054c30102d23bb2050c68f0bd9020e0c6816e80c3053c07f405d820a02040e186110b7d016e29e8200809f039407380830152213402780610122023c02e80a100b60f643f5850d1d1a1272050c5290939016e07280e7010602a4426805b009e018404780e901221e241b880eb0dc215f402e84670836036c13480ad04a208b411787df0fb6034405087f30aaa1afc2d1832306521f943f78479015d028602e805b0afa020c0278061011e024407280e901ce1e241b880ad04a202a4426822d0fbe08bc3ed80d1019a18240f5825501d61b8423380db04ee09a4050866d0d32031c3f28119110a120c3f7830302e904660148140818f028423380e501ce120406387ee81a3039407383b507661fcc3f2847d0232106c13485770a1e3a32063c27704d20c0c26940ad81ca039c041805b009e018404780e901221e240ea837101d61b842be805d08ce109c06d8429015a031c4428207019a0ed41d983b10fe61f943f484810fde12b421b84391d721f8a066c6c108ce039406d80e70822))) (q (ReplayFast.packedGroup 6 0x3ac0738773134e0094428481381ce03a43c580270f6d203e7248eee8127030c04947f1961a0594591425584aa2d923f7c45f091d1f860f781288f3f1e7c57c47c389de2c6a3d4c4ef16dd1e7e2778afc86ff106c1bf42578ade10d412b479985fe19e23bac91f12ae0124441474381d603943f747338de61ccc0168774839f03ac07280e7039e3b943978971004a205a397c043008e2362384c00b0b15022e0458e5a8e070ea41ed4667858638a20c2c0eb01ce111c0c2803a8a7b2b345a2841b01d60394214827704d22dec0bb831302d21fba263c2d70519114e29e842e87b7080c07280e704e209a4100809c8407106c101430b884210a4178808301d60b24157864b061604e43968f9107b50c2e57280030b1508be16481631f05073e07580e5039e08bc185802d0e020124391430b81d6039407386e700921b82117c0e501ce00a402280270fb1073e0af8027098d057e07580e70e5e00b437740fb9d0a1f7206dc4cd010d02e603a86b2811b3bbc045ce0d1e0d020e0458acf06162d1c0b181310256022c567830b168e058c5bb8269010617ec70a85eb1e0e041c08680eb01ca03a400d829d05322bec03b80790f3d022e22982690106106c214830d06161fb409880eb01ca039c04582fb168a3bbc0b185ff0c9202e438186e701b60ac41c0808d013e2c5a06dc13105863fcc556802b090502e677785ff0c92058c17d80e501ce01143ed80b905620b0c0138ff3155902e61c08483003e02e4556408b8262022c26386671c6a3c3c1578f91041208bc0b1815f0c8a17f45a28e1501b6007c2c740db81ca03a433b8297152603ac07280db01d20a741938055003616e407d8263039e22aa333c4c702620b0c7f9802715462ab477781630bf638542f5880e898f0394073881900861f9a045c13101d6039407387430e121bbc0b18b4501160b0c7f98aa3058e00ac3d48b40811703940738e3503c2022c04e8b0a8617106c214830d04d2020c185827301d60394073827104ee03a45a98b3b16a22b1417d86670e121b6c3cc8b5105f6039c07586ef01ca09c413b8157154a131c77282c700562d3c3d4c28d053a3d1a263c45b098d199e33382fb01ca039c138827701d219dc02187e70f52055c552845b004e131c46c47a985f603ac07380e900760b0c7ba8e2d055e0a7432285eb0036043457b80770211199e17d80eb01ca039c07487b9112e199c3ccc03b058638b403a8af68ccf03ac3a180e7103209c413b8157154a116c01389e1098f1214263430b88a604c420d827301d6039c138842904ee09a418581710f32053c3d48b5316b62cec5628aa50cce05a440c8743004e1f0a3d4c4530f32053c20d8429061609dc1348171026203ac07387f10f521f845bd8b4b15b22ae417d816310251f863d4827704d205c407580e70cce1f845618a9702ca204e40c80270e851f8613b826902e203ac07387e1025620643a185fb004e38542f58aa3155a203e0838f871fb91fc620d842906161fc45c3479984ee09a40b8813101d6039c138815700760b0c3cc87c28f531ea4566838f16f51f0e13b826902e2106c214830b0f862d4a3ccc80f16f62e1c3cc8ad8901f106c214830b0fe20e3c3d48acc8fe303940748b77168e2b3c18081690f72225c707807315f51fbe4e9873d008a224a3f6cad309de2b1a3f1c1bd1c1d1f7620d842107561f722edcac515862b1c56085db157d1f86139827104ee09a40b3816916751f5e06180e51fde22ca333c2f905fe2b32281c6670255121e0b1850288a7114c13b82711fe6054223fc1e11e75114e15a827704e2054c0a882e9058604c45b68b4f1fca2b245b582bb0f31112659b84ef16590d567f88b78812b2a945538a9b153a07bc04a42b584f60614138827702ae121c23f815105860ad415b8f1d01d603a41aa878500350d562138429055210bc22484f8856f002c0038a98856b09dc13882fd02a1061613d8131058609a40c2814f1fee0adc04187e1056a09ec7fb842708360bf41b187d706aa114c3f1800b09723f7a1aac27304e209dc1348ae700160d523f1c27301ca09c413b826908a6002c55e8ae315ba2b7c575816306ba030c44d47d796aa2bbc00587d68fc309ec0a78ff70582106c2148e7f06251f76027827104d208023ebc4531692120c56944538b16163c31a8e131f6609cc138827704d22af47778ae286ab09cc138827704d22d542298ae685fb06d417e42b784e209a415b84650402013a0c2c18504e209dc0a982df06a902e6213841b01ca09c42148269009e02e40ff4185884210a413d82ab05de0bb40a782c30309131e21a84c6830b0aac13d8131083610a41348fe501060c340c287c38f862dec566838f16a11f0e13980e504e209dc13480e90f522d6c59d8ac515ee0bfc0b48e2d0f7201d444b47a98f322b6456187a182ca0be4787479985f60e3c787816316950d560988b3516a600345a38483159d0d3e1a7835508550dee1638e2880d30dec034479185220aa23c3cc31186a0be4617478581f613fa306c4e703c63a920b6c16d0c1a1b2c73a430585260c12216c42d09111e0e3c18b39026a2ad23c1c13702722a7a3b4c11b01fd1d9e0c88f48843b00341a541d783ae087239bc165020d17162ac845d1ff615041f883c50759021e2e2812a80d301a40434725840a1c9239ac33b09cd) (q (ReplayFast.packedGroup 6 0x91406c4429885210ac3d880790f5d10ae0398075126110a643f879d00ee21e2182c3e10609109e2bf8ebe88430f9403c8fe684070ca4101441b8842106c6c5813d179510866998bbd0272345220dc137026a2f9a1ecc0ef073b18841bfc0bd02850d5661986f51a8d0d3e10c824301510d362668f1508e619c433e41d589b23d3a073cf4d03aa039c263415f85b2057a1a4c2f902ca395a185c2090426083c4bd42fd81de06b2178c1371e1d0ade09a80051e690ad62e98daa85430e7415f4295843607fc133815084f32f1c13bc4ef178509ce2778bda84e313bc6aa41f99a1a13bc68340b3816607e409c81351a8109a61ec833d06ca0d2431342579a2e09562778d1084a713bc5dd421189de2f22101c18b00a507b6150828c83af164409641cf9ca2041a00fc01f069d071600f81d6830b007c1a64145803e05120a5c01f0295057e00f821081d7007c76c40e9803e3b72073c01f1d31039600f8eb48173007c21540a9803e09e204ac29f1ca9024e0ca8fba810715e411c862280e303fc080828d051e1214027c4f508b100be3478e130602059c7ff812b0996123200fc02f01ce03ac038804f0106024c00f858b0c960b0c05480e501ce13bc5b182b10702027a027c0830126007c2c5864b058602540f0804f07020ac45bf409581060b0c1aa8093084210a4178801f0b16192c04a845d16fe2d547a282af1cba2e3417a8256812b1f74049c0a901260784381804e812700bc04182d7003e165c2ff8093012a024c1aa802f01060b5c00f879f0b1619042cb85ff015202e425c82f507bd02e62758b5d0a422e4204acb8b0a422d52041c7ed003e1e7c0418aad15620d7404a8fd3155d025605485871575020e054802f084e106c07580e501ce09c413b80830b0e0d8c1aa809502ae3d3417a80b9030a236c3f580270e1902e6017828d053a03ac07480b9030a057c36f41858f3e0d7412a415f81ce03a43cb80270f8902e600f879f00ea0a5204ac355003e1e7c23f8095008a02e40c24083884e106c2148083061a11fc0af804506c602563cf847f012a01d407580e70e65025607580e90616073c04a4185861600a4409415f81ce1dcc0af8029004e202a0bbcf93106505c617d82ae82b30b5c22f8488815309cc13481c50f3e109c20d842904063a140b8836301520c4c0ac87d706022e342778b6882e309cc13481c50f3e2d847f4853c82b309dc134817104e607143cf8ac116162c443f881bd0e8502a62ed8ad8803f00bc07380eb003e01c676b80830071008e1ab8f10803f1e7c12980230126000c17e8aeb15c2007c1ad807115e62af40bb80730151007e001879f02b2007c03a807102ef2bcc575841b01d60394214827704d203a455e817706260c0433b86da803f09cc13481c501d6039c419801f0eb505663cf80eb01ca039c07480791f26007c0ac40fb8c923d12038c435085e118c07d4023804606140018070830b01c43cf842708360d8c0c2837f0bb200ba038c26904e609c413b8ab30f3e109c20d8363155a0d7415a402384a609cc138827704d20adc0f6802f0006008c144879f00e20dfe575835d15dd01c607380e9036a01c2011c0eb01ca039c1bf86e100461f921bfc0eb01ca00ac00f8706856f024c1bf8184856b1e7c13980e504d22a9c0e28aa3037a22da129c449000a024a0f6cff51565061607580e501ce1c3400f87ea81272a9c2778ab0805f00bc04982b5085210840c2844705e506160178093056a07b407f8185005e0b7c15b810d01262ab4003879f168a3d645b041ed856e09cc13b8b3303da1b5409241ed84a60adc0c2802f05be2ab431985e703da2d42129cfdd056e024c0c2802f05be2ab400382528c67024c01782c301d603a43198fb11f010ade0c286d1056d1b560c286d188be3b4215bc185005e0b7c04982b50da2003400382b71cc62a82368c02f01260b0c2c586351dd2024c01782c301ce03a478d834517120d1c0368af0830b00bc04984210852061417743db821a399a0e7c02d0da9025607580e701d20c2c3c580290da100be01780938f522d7a017c02f000e003400581cf1fe60bf4550402f87b61e7c138827704d200bc2c38095003a1b643c980c308fe05440ff804f0702024c05382fd039d1e4e1ed802f0b0e09a4138827304ee1eda36ccad30f3e13bc36c835d16c11c0603c810a8db300bc1ed8465057a0bd43598ff0812b0f6c0178185152e161c7d58381012900be36c802f07b609cc07580e704e209dc134808300822abc54c8ab31e52205236cc02f01d6039c074808300822abc036834501d6039c02083db0d4e386c55b402f805e1b6407380e91f8e3c6a36cc08307b60b1c16686a7170900be1ed802f058e0b345c280830d4d11fe40b87008617039c07486d90f25073e57784ef15d100be1ed847f005e2bb40418ae50b16192c0e7402f87b611fc04186a70106163c70980010b4e0c2c5a98b85027204ac01780430e010c2e041858b0c960c2c5ac81cf855e0ac417a8381039e013c0ae81e11cb90c2e00e8f2906160bec5bc47b78f862c4223fcacf010611fc56246d981d603a43db80250db111fe2c5864b05621a9c1c08ad7009e04e423f481781d6039407388170fca0094383481781d60394073802d00521b8240ac6a7156d1f661c88e408e0303ac07280e711121f6401387008ee7) (ReplayFast.packedGroup 6 0x1dac3a68741010703bc08280b280a708e42bc81c907ae038c05a80d1064e014c4e381050166020c109813b040e04cc4148055140a16c4305816b0086025c4544083864e0dac07183d704c6187c2dc83b10b0a286c1f988a880a70c9c07182390af2072410680ef0306020c1878621016616e430786cf017a015402981ab0ad204fc01081f081a3072450689dd041a03bc08280830be6045205ac0e307720c8c014808f016a0d94509820d07b102d6014832301c619b42d185230c9e060c02882cf138a011c1558179141d023e1dc836b011d01960328749140625e44fe8a0113f6038c2bc83b9064200a41b2808f8cda193c2f04065839a023c4c8898b1312264c393896b06ca0ee4190857901c608f4114866d1d620f0430f85f30a4601940d481150b2a014a047c1cd041a03bc05a8579011e27444e7873d07720c8413e836b01c6187c69685631a5d02d63af8a2f14660c9c01485e10c9a0152047c579047a023c3aa875706d60ee4190827d1d91023e11e857901c60c5431086c3017a39d409f814302ca00a40598a2a80ff01fc51f898f146227543ac89ff0af208340778029047a038c0e6839c80ff0f5c07e81c900fe023c4c08a19144627243a78321005208e408280550b621b0c308856909da06fa047c07f03920f5c04789bb137e26a44ba873106ce15e411c8321020a038c05980b5034a08140df89970c2a16e42d1817f0766222c06b89bc816b08e42bc83d70c3e09441d9849b137a0fbc4d9408f841a03bc059810513e6023c3a240b39a12343c14f8d0a811f08e42bc81c901c6020c31085f3017a04540a181050052278a03fc1c91342299c531876d142208342bc82390052038c1ec40738646187a031c4350ab21382020c77f0e161b743ac823d00e60faa012c0250ab23a14270402d80be01fa012c4f309e21834226842f04ce05ec1378195031e066423b83d101fa138406883c90926129c34884a90082049c2bc802d004a25c44be8809121a269c11e80df041e07347564025876e00941008063016500961db88551436253453680250eed018e04780628167281449b8a4d107a00943b0408f8af208cc29a856d0d8e1b0c738861b011e1fec185882880c7251c4288a17149607341198208805b01041db80fd040205b4031802d055a02cc3b18a0714a620fc17e893881670ab41ee8579046614d473a86c70d8639c430d808f04d20c2c415408f840e023c059402d8cf600b401486ed0dd21b8c29a80ef1a6d018e19e8063046608f44ed40638af215b436383191ce221145048a570eca018c05a433d8efa216c50f895514e60bf601482fc86331b2c29186c306320e6418588010e3e0cf448e4399863220b43a889cb067b00b40238050861703bc3928783165505b62bc816d101a266c4c18913136e037c11983e70a9a1c920b6c3dd0616142c0b6855f067905b63948995130e24244b68047047204140b6433d87ba08cc29a8e750d8e1b24332861307360ab44bf890f12e626340e68105033606fa185c3dd0af20c2c11985350abe39d4363866507360e6415689b5067a26ca185c9990e5225ec403899706ca0c8c185802700c6173a2afc3dd0a6a023c40287f70dca038c2af426990020ab43fe41ad87c6254a093c041076e19c428581ad0402049a0d6c94f10ae06b450e41278d6e049c1348984824f049c33d86a3055a21d453f82fd12c919ee33d8bcc824f282c51289cd1442049c34b41ad8ef226c45378025839a03bc0318025035909a639c8811138627044df89b901c60c8c031833d055a2e0413446a390be29d44ac82fd80c6073417e467b97da04dc5df4671840219c4020867b145228cc52189931472276409386b70d2f0ab45e6467b808219ec4a78915127a248435b819b024e2f2233dc041076e19ec52889b113ca066c09380ef1a2119ee0e386b70d2e04145e18bb90cf6066c077899a8d2f25dc41289f301de018c0d6467b978a2ee415680ef137119c60208929143a289450189cd14421adc08282ad1789157e2bc8233149e1c9223ec47d07660ee44ae447d929a0ec44a443d187a211f42af4363882e108c1b1465388ca0ae2319c46505133ddc7e58e4b065a0a22313c45d0d5d075621881d480d702dc03542258076089401e42e5829e0b94353428f851e079c19a81848c4710cc33d416f88c2061c264818f02dd17de0de81ef1c31092e120824b0139176e18086a2842b18fc3248e92839708140cd82150c3607da0c1c183041a098a03fc1cb00ee01fa0e2c219038916de1f7832b0171169621985f6851311940c2828907460afa2cfc2c70b3d13761748eba854310d415040ad818a3d541f782df098e02b414883771d4602e2261c56f08c2061c26184dd1e6510ae04f842b014516461628f748a433a2462944c587c615a2104c3dd0af2037c1048520889b065c226860c854315bc23084c481ab11941504097812e03520e1c1c9020a070a2c2c32702fd14f607083bd00be1612192c327064a1cb40cc89ae8a4314d4748411789ae10f408b43eb87d6012424d85a489770c74329448d846e0fa4069447f89d613bc67741dd83ba02a2227c21709750f0e06f83c30d2e0502224c197089e3eea1e0c36b04fa19d20bfc04302fe014a1dbc3b70782214c1d8885487830ecc1dc8862876f0ef41e083b714d9111e1f485b68857))))) (q (q (q (ReplayFast.packedGroup 6 0x37c3e587cd0f721f043e48217092e05f40314077863a1f4c01487be80eb06a411887d480af01d43d340418b9a156427c8115043e076c22e84890a4e017c02380a90ae6189c2a083ed082e0d3c1508041006a015a03ac7ad0f561e8c18e809a80870c740d44041822a173410f855909f2076c054845d0a8207f401b8245038a01dc31383c70b6e0d3c02180750f0a018421482ef04f6010203ac151024a0ba40c1801a808717342ac84f903b611742a0834f022a087c054824503fa00dc3138381038a0b0c03681e1026206ac0218bff1cd22fe202fc2d305b602e41d18126808f0454133855909f2149c22e848901320b9c17080b90ae2150431383a70d6101160898c02808305b402081d10195010e03a813f02da0104021805f008e011203ac07700ea033c1818787014e2e945cf8b9d06922e5a03ac0750f8e3a743d1407580ea017c538404382da010402f87e70dde010c40c40458fb6011437340cf82da017c020404782da0104024804700be1b8204cc55909f2117404c815b0a81026e1b281a881331174217809b019e04540c8818d028e05242ac84f90a4e117424485cd043e076c23385290a0214242838627030607941d080990b6e022417781b7062e01640748a7d14d22a1c09d836b046103a606e81e90ffe213c42c883310c221a440e886d03920dac1f482370932060204dc0cf022a05242ac84f90a4e117424484670a523a3428085070c4e060c0f283a1013602642db82ef11ea23843f588f911a623dc47583170afe0f9c1b583c2819f156427c845d03ca056c2e68115043e156427c81db028e06dc02c8089032606440c6817b0a4e117424484670a52189c0cb83a1074e026405c85b701d20c5c0678509085d033e0f58365019e08140f881430472131436386cb1d7a19540ff88d71146239c389804709360c12102c36501ba0f9403c81a9145a24cc51b89d7148a1d7452482930936010c21e84ba819f0d94067814301ba0f940d48a3713ae00a4524414382861f7a067c0cf03e208e426283e306ca1b1c3648ebd0cbe0d840ff88d70526239a0ffc3bb0a9d07c648381e90fe9033e1b280dd07ca08dc0d480cf02fe10641de842104b616620f5c1eb07ca07c403c8237019e17742ef86130d9a13144af81c313e507c641881e9147907ae3f481e911e106a62bd83bb0351079608a82670d61076620e842305dd07360ca84e68307060c199870e838f13bc5e941bf89de33820d5c21f029e06da0d4c6251d7a153a016c3650059045e0e48105022d069622e8559032a03ac34e80a8832f11742ac85410c4e0f1c1f9809b0759063e1e383ed0171060e1be82a8822b156434d811482ef13bc6154041808205dc46f804313cd05de0228047113101063bd80410e8905b633b86db0da6012436b413f981e30446038c0d0692302203bc1770f1e01e403b8788822b1a9c0b68627078e04fc22e855909160cd405c85cd074e3a142a08219022905fe42e88770fe6208c41b823907d505b62ac81e509f105ae280854080eb017c03a4143916622c445d83e1063615ec1e1413f8ab2149c27c40638392018a09dc3bd077621aa08ac11509cd049e2b88626822b099c0ff40fd972a04e461440ef85ae2aac263401f85ae3d340f58291051a0cb400f40d79d763c4415384050d56048c01a80698036076403440d182ce176a008c06100223f12038c123054e01c201cc0b7007102f67ad8e0d1e1502d639b8e0d1c8d02ce2778c3c805f0c0422f84c705ae0a740178fc28127156414686a70126122204bc16905f613342ed8e811dbd023e2758bd88107059c7858f251d3d01d603a8077116901fe2778dd880e736d4032c4eb1b5900a611d83ea804b00a401240638af23a42029c3e107c62562014c5010a0e10d428484e709c205ec0ca818f0332065c233848100c613cc29384f10aba1e4414880b907ae006c01480530106019448589231282251449589430e2e071c10683b90af20d94071807280cb020c02983d706420194488895b125e257c48d871d124e0d9c2bc80e3038e083430f825108fa126c1f7895080cb09f403f808f00c9020e0418602811f15e45a18b73124205a45654083847208d4490407f81ba038c5b886ff0e2a1c8424d83fd0e3501961dc832107ae023a029c3d7127e252438c89251232253c496894b121a0dac0718327038e083411a85790c3e094423e849b07de251a014c3d701fa05ec03f8065039200a402985790472020c4ce897d0e5a26ac192897106d6038c08280b3012e0ec44d683f307de1cbc4d38293185d025e2d1861f0c2a06940df4083847215e41eb83b901061cac4d1896f01c60c8c1b28eb10b46126c30a899f03860ff403c888681070ee4190827d0106023e1e080590231020e0718b3f020a1c8a029c1c9138225dc4d289b10e7226141b28235020a0c8413e83b901c602cc5a186750352187a014c3d700a600a453289e501062872014c1c9012e09f401480ef139a1d4c11a8105168602d2014c27d064202cc5988b2f020a023c0148746812f0ee40e48771142a29ac4ef80e3064608340778365046a0414594861e80a707241eb85790472014c04b83b9017a1cfc3a5876f020a083407783651a122c9c30f862105960dfa05ec3b903920dac190827d017a1cec08280b3167e023c09d861e817b08340778ec8812f) (q (ReplayFast.packedGroup 6 0x5a42ed420b853e16420e1c2a503850826005834a840f0d6c28e8fb704c108161028299067e0d0c1ea8280840b18dc31d862d0bfa0a041a082b083ff394408441f188fe339a0f5c2e90d4907a609a8e6683cf13a4146415b88c60ae4183815a83cb0ce426341dd89260d540b4826a83b713340b2808683a3087c0ab41cb81823c4a0cac19508b104f609e8bf1026a34ea09ec139027a2f020e4c1911d65071609b8e6683870a8c05c40db82ca036a0dbcf451c56382a0d6c35d0a7106ae27784eb1b5106a6003800b1751069e70284ed1b8504f609e8137179d06962318ed0833b13bc60940bb9ae6310c0b18d4a813302ec5cb80991841065e1388d6a831f06cc054418d858a11d20c5c55b09f506260c881dc83070674084418187663c7a0bfc1690aae39f47b0412d826a04b20bec2191d1505ee19b818e806b00d449a417789fe123c1a2825882db058c34240878272021a053c2c9014e000c295415b861202e20aac4ef1b1105460898009034d051e2778d82828704d42a14141826e020a09fc2d11c1a164a09dc1e1070202c2033c13b00ce30b209dc6f702c6059c6ae4127868a009a092c4db1d9d04665d08135184d045e2e28026822b10d426140fd88621142075c52509f2088c27e40e385d2053c0718fd481d305540c88f2081cb058c17d81071d060aba071c0ff05220a3427b8491091e116c22440e1851a10cc14781e70a4a105c22b40df89de35ca069c51b0a2e0e141b183f906ea02e2067c4ef1a95032e2778ccc817b0b243ec40bb81fa026409b8ba281370fd41fb84c8813304d409e8c40810307bc72e4079865e132203bc13d026a366a033c06718ad01d60de808a80cf059461c406384920c7a02fc4ef1a79017601382f280b30d44013405781d60eb2029c4ef1bed014617d8f46808f044c09a80b4806f08b40e5402d89de319a014c067079609b479740278ab2117427c811500520654013842f088a12ba013c5cd022a00a40ca855909f2076c10f80a900be0714122802d004e0cec01b84450c1900de01485cd022a06542ac84f903b6087c054805f038a09140168027048e117402c85f10d361cd2016c5cd022a087c2ac84f903b600a40ca80a900be091c22e80590896015c7dd4027822a00a42e6821f0ab213e40ed81950152017c123845d00b2015c2ac845d0b9a045410f84f903b600a40ca80a900b20144031805f048e189c11581a5090a04c4233852909ce107c18b84171d6e00dc2178507008e06ac05d8119085201740168075004e014c2b38569093606b2029c96312d2014c04d402792321fe4013871480eb2ec45d68b93017a2eaa031c5cd022a087c2ac84f903b600a40ca80a900be091c313844508a5017e22e85590d39016612682430a81014608a80290b9a087c2ac84f903b6065405480510aea015e21a85f080a3045401485cd043e156427c81db032a02a40d2845d085e1114273841f082e15cc313804702323f6a024c1771865011e10f81b502a23d541d640298ab21a6c01440438a8a0fc42a04041865616dc0728626806f037407186fe8053156422e84890b9a045410f84f903b6149c02f8047015215cc2a0862703fa0f1c1d685cd0ab213e40ed811508ba1224293805f008e3adc10f80a90ae615040fe80370c4e0f1c2db8245069e071411584670a520f5c1f6804100ae00a40288043009204640da8151006a005c02c85690d96148c34c806311ae135c481406380f2275c51685850eb901665248079120d01261b2817f01be0ef402c8063120e27e454480490afe0c7422340638af215a436486cd0cbe177c2d1836105ee0c74069890280b328dc53c89eb0ad2185c0e1404386ca07fc35a86c30832184432e856900b2010c06e807901a606a41b081c305ee27b2021c57b0fea241402188e880b315ec51c88390086291a028c21f023201640da8151003a00d400b80510f0227d45348a851482062c08b405183fe082c35e8859103a1bcc3f5884f0a4601240be832700a100a610f81db015208ac014806311d629f453d8a3b10c203742bd844f0312072410b8f3e805300a40e480750ad221944f98a831502085c0e1861301be109a03ac6c70d923af430981c3103605044f84029947e22d44ea80291469018e10f81db015208ac08c8059036a054400e803500c620c41058a3c80c701e40e4870b0fd223c4477818b0ce5015e02b895b125e21f403c805c80af015c2b486c70d9a3af42ef81ff12c224cc441877512ae01e4246405792c625a44ac896710060d942bd8043863a0f0a020c5cd0ab213e408a821f03b61174244852700be011c05485730c4e15040fe83ed07ae3adc01b83c70b6e09141a781c50456119c294804100ae0174016856912c61ed44b4895912ce0da40708042805b1b1c3648ebd0b8607fc4b0817f0f6600b4499405d92be21f448d802912a1015e294805703a2018c03a80810b7e1b0c2b488bd00ba229203ac36906da23aa031c1d100c601d47b786c90b8602041b4836d14e101d60e88a7713da28e41b4805c80c7074403180750092034c2ee85c30c2602040e1836906da28ea03ac82513f227cc4fb857b06da0c7429e40639ede00a436485c301020da41b689ee80af015c3c4878d0f2a00a43cd405780c6015c3dd87cf00521e9202bc0df077a015c03b807506ca1f4401487bc80c7) (ReplayFast.packedGroup 6 0x3ffa01ec2930066006c6908c2317760a7c00384d31e8e348c18081e31a4900ce68d801b828600f4019814901aa02241498075001a039c0f781150036314a08ac08b037a32f4662801f0226071466340e78036360a03ac29300ea060c63140758b160a4c06a846500ea068c1128caa80eb02bc6c8807519890356149846501aa05440f7808b01ce06f40048c6c81cf054406a85970bfe04540b6846b022637f40738dd882a331ec0a88d90822b165c2ff858b022a02bc0f785c708d637fc0f18dfc81ab30040a88c628037119416c8f77003e0afc06a84090746070c05c83310035089665e801f198a00a46634149828600f40198293029211941448da08347165c2f78465034617240b182f51ece3ddc6ec41a388ca057c6c14149801a11942c580af1b81045663d8d910e1202ba07bc25f088502167428da680df0b7c7aa81491d1900ce277803d0c6600ca022cf670b763722019c045007a050c232829300de0d74019800d1b46310c05d8113039e088c17a82251b4d00ce08a835d08ca162c1df85970d6618d414e85e705ea0af416082c305ba0b541d18eff01720d14019406f80de0034657406f8526050c12684650b1602bc65a4033810a01bc03681a300663f6c07b4045807a18cc022411598860d7423284bf0d660bd47aa82bd022a019c2be8de0844b3d5408a82bc808b0a4c01e804500120894126cc430b2e17bc6b981631ece368a112c009068e3a1423280891e360b0c15f82bd07460c4c1988224808b0a4c0a18c81001a093421a8c790b0617ac11e826b00890936006825b0b0617ac1358c03049a3012135c1631ece322212dcbf918fa168463f421f82c617fc2dd41779da22f6a03bced117dd00f601e829300ee087c12d81771741096e12d8465000a165c09a85e70bfe14147238e7f18d5096e61b8b97187e0014089859702a2179c5fc8ef504d6310210fcc5518722e6c0e3c505000a387a03bc293028601dc0e3816304de2fbc7b385ed1c26098c0f78e5a838f2f3c002825a80ef0a4c01e8143038e01dc0b1826f04e63d9c2f68e130b763a142778bdd005e2f7a03bc143007a0a4c0e380770421071e06f81c702c6001410f81350b2e368c2ff87e082b70e8c0ad4077800a3a1407480771b3212fc65640e988ca0b5c049403d807a0a4c14c800d0286098c2cb85e70bfe0a8c2b280e9054b3a146ff42a398c614145d04299852600f4006814304b730f46c880e98226160c2d0825b013310d411e403d88ca0a4c01e80e90226026201ec293001a165c2ff85ef05323a6c0898e8502c600f409a8bf70aca2f6a14cc293001a050c2c18299054610d411e81130d3d0a8e00680770d3d0a661498143001a162c31a8027068a3c0414f869e85271194768428b824e3c6a0bbc4ef173103a62778c4a80ef044c2d0859717a201dc7ae4099801a165c2c58e210bce18d40d180f5026202642ac8176807b3c2c09481ef1b9500a609b848680370b641458ed7007a00a4074801a80eb07bc03a428f89de09f66d88d75026e08b20a1c465028610ba116cd75090631120a1c22d051e050c002829282870a3c13e8433086a36345f481431bdd0a4e2778bd484fb09f4116428f845a1194147800d02be09c2147c433051b13bc6d78c451aea0a06089816c84fb10cc2778daf0b42311213dc4ef1b6509c62778d9c84df00143754269801a3682131cdc117b2312410f8d7884b72fcc6ca821f18cd08b66d681f304c607cc1348465057a10cc6f381491bd2044c3198dd5001a08b412d41498ab21a9c2168149095d09a61318433086a379c08986331baa003416f8de9058637ac266822d06a5098e5f280050866379c0898f59197d096e07a85e51c2611ac6c4422d826e3622020c04105e5087e0028135090d066e0cd821d845a087410f84ef086a33b210fc4351a01087610f826304de087413884ef05f2124c674826919c208cc12d8c6e846b0be411a4271843e098c13780cb043b334466d8cfd043a33c40898ce704e20544638427186ae1764013829d04b233fa137ccf904db13bc671426b86ae009a134cced043a338a04ac62707020252131c43304590986163825084b70be400482359cbe0d0c35941f18262391a0cdc19b03e108ce1ab85d905220a74161858c833713bc119403783362c4c5878036845b096c11a822c84b708d466d423d8bd638542b784610212041c0dc815d1cf214342644235846a08f410f847f1d1a39dc237826109de096a130ccd3199e33546658cd7099a059417c84a11df61a4c1a18e38846b08f466882350465096e6758cdd027e33b212cc2f9087108d67468234847b096410f823d08fd03ae76886a506ae03ac1e8869a847b3a1474680cb09de338c6758cdd047a33b212cc233043e3a147468cd119be340467f823d19f109462c5852e849b00340b2857c8493059417c8238848b13bc66e4243853e08120c1c1130b2e38842f78182843b0be410e41d5800e3d4a09dc56f09b207541c182f502ba11542fd8645025e04ec15942138372084a11ec16505f216ec11c85fa8477160c11cc68d0cd108d667e8cff022639dc6808cdf02ca1cdc70685ba8467340c2768ce6845b13bc66c422b858e12ca114c2c7015500660da85d900323aaa111c30102d2073a10fccfb09de3392109ce150bd60a647f68108841f382c17c8ef2841b))) (q (ReplayFast.packedGroup 6 0xe4c0d68cb8815713bc74280370102006c6bb80ab1b7a0c04111829b01e218ec7098f0a81570d7400d8cb08123140c15980f10c8a17ac74d40819d0a00dc00d8581009609ea02ace8d1be1012e2778393000a1e640b482ff0b56191406180c91c9a17ac346804b1eb6391425083290222043c02a81c10b6100de00d8081006e02446308c490b06163c70980ab18ce10d411e811318c630f421a846b02763192055c5830bd6162c3208ad115aa0be41288e0b1e8e397c1b3829d06420e341c3835f08f23d643118c628123020400d803701560bec04880cb018100960dc810b02ba0a84264832f004a0c341f783108183160c2948d91020a0302065c0ab05f602447e9835b0a521aa4060c0511fa60d9c2c18e4d0b161a5417d8d950aa614c40b4804d094a0c841c382308123058c72f803301223972055c0ab0b0610cc0608df701be188c11e40378102006c065803701f204562c184ef046a312c0828c4e81f300dc2c5864b0cf20be42778f41189d032e04080cb0a96160c00d80f909de36e46de81058226026207cc4bf0b42330a073cdb90b1235da065c01b0102152c06540df853a3d1c73982f506b6061c2258fac8197160c21985250182032c2b780d59f5a145c1ad8212819713bc6de40c18866165c3498583060205a42ca86b308aa06e41ad84cb0946146a057c301011305a411c40818102022462c404582c617bc2ff80448103022404040ab9be60a046c740819b12058c0408dac814b11741748e7f01250226147805d051901ee6f2811302da361a02ec45d1da101060138d92807b3a145ef403789de311a010c2c7068e02aa00dc0410036008461382931a720224668859d1a7634c401e80368083017403d80410036008461381631782022466884b90b0e0bd416180a51a72075469582d7194a04f43f140a59e82008400d808919a2161c16184b905ea017403d8c27178234f41498d3903aa34ac16b8ca50aa234ea044c05d00360084613804103de022c0de8ca480f7006c0108d3080bb006c0108d1e8083006c0108d16807b083414e829f1f9634aa01bce851a79006e01b801b0042119401e8c1b0972161c17a82c305b2314c0068c591ea63b44631403d8042006c01b805d007a12e42c3859d07520bd416c80411bb6360c09b8163025617ec2fc8e4d0bc6013407c80c10df63242020c021003600dc01e8041001a161c16184b905ea11946c48f5300ef3b446c8403d88ca337c01e807680bb312402e80770b0e0b646d0407788ca057c678405d9af20034673859d092a370a01eccf9001a058c2c5807d0b1e02bc6808e1319fa0aec2dd8cfe806f008402e807b006e04645d080050b2e067c28f4037804200f401b807b0b0e11940b1808917c60b5c5f885bb0bf617ac7b3807681130084137807b80ba30f45e78005195606f42ca806f9d0a365201ec021001a00dc25c858705ea0b0c01e805d00de3d4c03d829318c501ee0b185d50dd62eba037c021006e003401e8c59008312e41d482f5001a022201ecd79195606f42cb85ef1ebe010201bc01b004200f45db803718350176149826280830a4c6c8403d8042006c66f402180ba010401e80210b0e0b6425c82f500de344c6128d1902c601ec651406f89de0104010803d04aa017425c82f5184632841ef8ef10c76002c7098c730d76396a02ec4ef1a36010601e80210082161c16c82c309720bd42ce805d01be13bc65780bb1b4a0f7c77e85ba80bb119402e84ef080201bc7688c4a80df00347788495196d0176200805c808300f4010858705b209c42ce800d051d008601080cb007a18cc0108041001a06fa020c041004200f4136806f182a160c2cb816302da01f42ff811319ee16ec6798cf508623d5426c82f508a901be0208021007a09b40ce846502c6162c2cb80af0bfe16ec149806f1a0901f62418301026e01d60b284830066162c0b685830b42165409982370d2a04447268fff047e012a01ec03d04a600f420680a500ea161c16b84b905ea01f406a803d02c613bc69181750bf611c465040d5807a102a052c03d04a601f401e807509720ea427782f518463464003808982c63974052803280fb00f412a4075804200f4065405d85261a7a020c021048900f6232804100ba161c01e82d7042213bc5cc8bdd038a044c0bb403d80ba161c16184b905ea010401e846509de01d203dc1bd06ba3bb203acbd3080205da02ec021176601062778005007a119402084b905ea01742cb86b30bce0d742828ed11969017625c82f5000a1acc1ae8ca88083008402e8005026a165c2f385ff0a0a391c01b8c1f1e82307201bc0050b2e17fc2f781350a52058c0b68f070252043c01b851e807b13bc020803d0b0e0b5c5ea841b000a08b202ec02119b90106277803d1b3a00342c382c309720cac1d48f1b068a010421583d300b901061958413082a010201ec02119c500ce0b185ac804313bc00d8c23052600cc010801b08ca347c01e815f1a3100f600d8d21053e32841ae80c3071214cc31b863d0cde16f403e807b03ea10fc22184cb020a130417a8301030e3492010c03d052600cc00d8d2118462eec68c8d1100ea02240b18301004217fc34981751e163ffc691813109960b5c2e84075803601d4044ce851a4901d625f8ca080430c040b1863f0b5e0a5c0258021016a391c21e85fb0d1a) (q (ReplayFast.packedGroup 6 0x39e2b780e6820b0f141b9401980321b0207cc2d70fdd03d622e86a0802703b400940e7886a05ba049c45d0125038631a833f0509035614f80d3858e081204ac0131a62034c695829f012a34f417c8f8d052e0b0c162863b1a76384c35381f11a2d025600980d31a5634c461382fb041634ec2b7809481a7004c6988d1f1d0a34f468b80130187309c10a85ef0bfe39140d08e5a80db1cdc3408f14802f02dc1ab85d9002e01b2060ce8517e502960f18bde8123078c6d940898c7e1924040c2f91e8a3a0414b407d9fb21ab40ef407b80ba36c203ac2f902ca3bb202ac3cd06b1012e163858b1e36192c01bc3410e2100ce22e80270ab20d1426a8488805315bc29280d480470a9c0704013803600dc10e802900660024025805500ea01ec05b8023014a318c0098c3d18ca04fc0654023805200cc004804b00ea008c03dc4ef180101d600680e680ab012c0198005005213bc5d0404b8066006c01b821d00aa012c052807b00fa02040b18089016e01d46f98f67002617b46fa8e1308f5022600480c119290206025801b005200cc02a80a500f6363c17d82330012325c636810508f101f60028bcf01822faa03dc0a500960154019801b006e087403d809102c6020405b8de71ece17b4709847b002637a203dc00517c9012e0198009001a006c01b821d014a01ec044804a80f7029403e803280ab00cc00280290036015406184ef00f603045f582a709ba3d0407040c182c60854060407b9b1e0bec75d82c302e201ec32240c380aa00cc004800d003600dc10e80a500fa02260448c9100ea375a044c005001a2f8a03ec00d1b050156019801b014a012c6c48163000a3aec1618de317ca3a1426e8de91bd60bfc178404b814a00cc0068dd4806700a401980f9009600cc014801b09de30f4630858309de10cc742824918cd012e01980a518b100ce014801b006e14a40258055006613bc03e816301a501f603e85970bfe11ec7688e8508ba37ea02ac055014a3a146c885a11b290156014804b09de015417d858300f73a1404440558036363a025c0290036024402a81630b2e17bc7b3807b0096030a02ac01b0ba6120c025813708663a1402a404b8b2e17fc23d804a81cf13bc629403382c60bec27785d50cc606ec72f8033030209d2069c685022637ca055c1b100d5029627780288143058c72e81a10cc502460aa8028811b13bc6c7408b89de325a014c01b006e087401480050012022c0468b9917f602dc61b80231896004c626813f0155023600d8037043a00a40458009000a023405080a501a6008c0738075816e058c17d8091070201d453040e79b5e044c73381c5026236c4174803e81a7058c00280d317b63d9c2f7821517a9034e0b180051d760b0c5ea80e505f603c478740a582c62f5c05b802301ce17b470985bb1b76004e7d082e9002600ea050cc85174e320c05081050149028626e8215043e322a046c08b001231e46bb808d014235ec08980b7195235d417d8d7906ba06b40e781ff07021bc40dc809f086a15bc06940a19af23aec6548d7505860d74716408d800a2f22045c009000a00346218d9f17a6320405b8d9d05f635cc05d80910702028c03ac09f03c2072a014c029186e006c03a808b0052311c6268c4b022604fc09b8c4f01ea075c2f385e503c21924709812b02ba011623084350ade1b1405840298116006c0228029022605b46be8e850de235fc17f80a0805336ec0148d76808b01d40458d7b0b2e0112045c0750116023462481151889046622e86a70d420b0c2658ede811b04640f1808c8233022c03a8d7b02c604642b7845d0ab2189c6d7854107020bec7b2411988ce012c6e5408d8de215f2045c0750036022a03acf4100ba023400d81191f8201d46278c37189a059417882c3058a3aec62140758252125403a8dce825310cc378823b1afd046602e827c8223132c7ff408d80360234623410f818e13d4013408d821e006c046406f886601ba046cd77022202341c58dba811b10c409b808d037215bc32d41119aee01f46de410b82ca042a087c01b1b55041610a85ee81f3060c06fc4ef18c503767428db28117022c62340cb9d0a319a064c2ff055d01e6230856f086a01e415040c39d0a37ba052c26b18f1022e2c185eb01cd012e17f8074806f006c01b800d0012012c0458c6118a6300462c82331d0a0be4633408b89de012c01b8009001a006c052808a81573a1462740a598862fec62383930bb20d5c14e829118160b0c1ca408b809600dc004800d0116310c0028b9d18b630ec0528c5d027e3a1462f408b98860a9c2ec8bfc80df14942d2866b0a2d012e055804b006e006c04580c300de058c0f78091025e0e341c380c90bfd01be00d804b0156022c06182fb00de05fc65540c3806e012c055800d018602046c4816303de04bc2fd85eb1ece008c6f3408b9b1e07bc04581bd1981030e6c18f190bee32f2055c01b006e012c0558db70186058c048838d070e0324060c5ef0bfe030474d40c985f618fc2d786490d722cf47b0804d02e20c841b380dd15fe0d7a061c04b1af10306078812a81133654219808881573a1400d8037009609a46f58de302d20bfc65f8f611cf639342f685fb0c8a3d6c7b382af01e20b0c7858ebb1b2102060048c92809713bc01b80810156012c74280c081230bec0b180908183) (ReplayFast.packedGroup 6 0x156421a83110ade0f1408280c306b1023e0478be080ab076402a41098b2e17bc0b281770215034e20384ef190a034c5d3410798f22f240108d7680833dcc78b8345059a010207bc4f50a3100de01b81b503be070c00f814901ee03ac21286c11cc600dc27584ef0382048c6e6829f040a0b1c1628be1029e08ea07bc037036a077c0e18691081e186425b40d58966370204dc0b70e0a298203bc391027d01b614f8f8c808f06f46d6403780da00dc0da8e851afe070c6274037836a01b401b8d750386311201bc0370d8201b430c84651da2043400f8d731af6011c61b406d89de01b40da8e851b2a070c633406d80da06d42778d8903863162036c4ef00da1b040868e63026200dc232809b002218646c98077099a0a7c2208f9d0699026e01b846509de01b4360810d036a398c217809b0ab2077427d81070a0217bc2f685411c260784330812f179d026e0c88465085e055c11381c902d6062a036c01f00d900de06a809b006e037206ac037013618646ba409b813613bc01b8e851bd5026e01b861902a901b630c8d82806f00dc73186c1029e043404d80d503a601b408480f70c12057403c8dc51b9e372c162824281ef35ec07b8d7e82131b0408686191afa04246bd406d9b7235dc6dd829f01ee01b46de41d39cc6007c6b9860902ba059403c8da681ab026c360810d006e398c0a781b509de074c06a81eb03de070c304815d00f200b20f7c4ef1b2203dc6ca41eb8d82043430c8d930212364206acd8f1bea37cc06a829f00d9074e731801f1b0618240ae816500f23772084c29f04b103566f980f71bed00de04d8e630d8204c4086810903a607ac05a80d501ee02646e08db917b618bc3228007058e00dc14340d59b7a37146e580d517bd07ae6bd8d771af22f2407b8007046a35fa0e9c1090d8204347318131003e35cc05a808482131b04086809b09de04240e9861903d213bc07b809917de001c2c141e99bee37fc1158bf283a713bc6c88d8f179e0a7c07b82c71f1a3652084c6c1021a398c098801f1b0602d408441c785f204cc07d863f0c920b1c14d82b306862f6207dc0fb0265070e0808239020506e60a280fe808f011c72141099d0a377207bc29f086a15bc07b81b91cf2081c28b40f78212074c2f4835b0cde03da03cc2a100f2134204dc1230d8101be21884610ade149403785a50a2e057404d80e700f20c320d5c007072d067e729859b0c0d007e00f80130032067c00f80130032070a0d3c4eb0c5213bc11d840f038208346e640eb83de088a023c6471eb5007e0ef81a7003e06ac0d3804701d607ac2ec86a5053a0b0c0e3849f09da044c5ec81e91891071e6fc8ded1eea31a2023c1ab034e03ac0e381eb0c5213ac2778be1008e37320e3c1e3034f077c0d380eb047a06ac09b823f093e0d5c2ec86a50d22044c725829d05860d340e38bf2847f06ac11e80eb026e13bc27585d90d4a1a446e68dd3053a0b0c089834c847b077c07581ab047a069e11d81a6847b08f424f8113038a109211ec5d90d4a0a7416181c109de088c7ba840e847713ac2778dd08113022409941ed85c207b20d5c019035508e609883da83cb1174343405f833e079468684b100be006c69a8f410129079631c81c39d0a017a012c56f086a118417d82ab056614e4322835b0bd63eb473c85a500490566005823080df10c42b7852500de145c17a80e681fb0de407e40d987e6036207cc15903ca03e20adc15b0385061e0c38c8682830c040a042378ab20c42118c2fb1cbe0d0c7e9422d846a369a112c6291b89088e32b8db6843f13bc6c8421d83c636f2109cdd109d6370a108c4ed038237b2107cc5109d6312208cc4ef0821044622e82ff02ce04640988f0b071e17ec161868d02221a1a0ffc2d70b0d07e62778c9483eb16d462c41f1875212e404f83fd0855010e22e80270ab2010c0c241cd853e37ca07cc0f9039a05620f7c4ef06e1077e30e860483af13bc25b41cf8382072e6d684ed1bd907062778576837b37046d08dc3099e2f620dbc50f1965067e68d84ef1a61030e1bc851480eb0b8c0f6405f80be030c03a8d171a56067c17c8ca51a3e34340b281bd0bae042c73085ef04fe03ea0cfcd350382347a03ac255018601d40cf84ef1942341c1ae84eb02ca06da03acca31a3234241ae81bd09da01d4697801b1a5106de0db8e31041e349c16283810ac2189c69141c19a1a006c256419f89de067a0d5c6390961030e02f80c31a2206ac0618d1f05f2341c0b28ca109d60d741ef8d271c62083c31d83810ac2384c2fe868f0c4e391c2368d228357030c0cf40818b1619043258080818706ac2778d351a1a030c68b41bf9cf6393431d86451d2506ee17c82150d263ffa0d6cf471d0209d202fc05f1a4906ae0fc82ab033e006c0d584ef1a7d06ae15584ed033d068e1808ffe833f067c68e41a186023d1a0cfcd07003618ac68f41759e0617fc0ba4183830635e20cec4eb1b99061e2758c8e830713ac68880131b0106060f18dc482ff02846314177834239720b8c4ed1add05be2778d5a82bf002c09440c9819219240994095812a004c69c4087899a021a0a8c007050505260d584aa8287001c0018c80827b001c09e413f800e0dea09ec2c71c6e1c42053c5a9014d04ee5cc800317f504ce2f785ff0c0d04a62418b1d02d9045608087670205)))) (q (q (ReplayFast.packedGroup 6 0x3a7c34586950cde166c76d812a804b013c012802d043e051c005829f00a202ca016c025009e00840188e85043e038c2778d931b2a025c61e4025809e00c4010802d004a01d4037800b0252165c099806518d501be03f806700dd01d622e855900c2053c172848b0236139a037c4ef0a42314c6ee8111033e0fec6ed4065887613bc701402580ca0094005812901bd0196012800b04120a7c17a8e7301ce0972012c46101b613bc62984350ade00940e183810366151c29f80cb03fa05f4802404d80160e5a01ec19f0d2900b602780210062038c0448e85005a058c277804d1c0600f4032402d811200b2032c4ef0549013e010803100ee01bc0278d9d080a053c032406f804201dc202814f02b600c40378076805310c4014404f81c63d0403a840502461aac78882a71e5a013a03bc0770106367400580791ae9020e03b8daf0042038c6d880311aea3a1404180dc80ef01dc0528d7b1ae6002c14f84071af1029603b80210062029c0528fc1041202ec6d38c4302223694058c19f07f5029e6e08c4b02b2368a052c0a500160a7c094858b1ce6038462440a581b6368462181c3004a06cc1c08393019602c40fe8ce080ef008401880e300ee35f46bd8c37012e029203bc0e31d0a02246278dcf1b961bc403b40a59d0a35fa040ce850063020410880308103077c0408031012305240af8118810300c4010803503be038c27784ed093e0464702816300ef00f4026403180e601dc018407b82c6013203bc1df001601da018c0310292035c01040778252083a018c0310291013617d80808063008401884eb03be3734071823b09d632ec1ae804d007a103a026ce2d18a100c66bc8dc10062038c6e18c49007b085405340319af206dc21282fb037e08540b18e2d009a17bc380402180420ad40208077006200f40108d9d1b5a3ca403d4077804200f41088bd51b3a36d403b8dac806301040184077868e01da032cdb11e5236b2018c021007a2f546d58d9d00ca36d406d8031004e0d1409f83810c4e3fec1238047829617d40664031804235d46d7803d1b3a36ac5ea82c71b6200c40ed8db2806301947428db48043010401080311b7a00f46cf8bd7035635da018c03d004200c46cf8bd7006e011c0618dba808f0b342348db6806303ac010c041008e00c401b8021068e041c0e3822917bd00860238031006e00f4060802101220b1c1458031006e00f4060804701220b1c6bc80fb096d02465e4839717bd011e0188037007a03040108047068e00dc0698229053e023c0878bda808f011c018408181ca2c74787404797b20b1c06380d4806300dc01e80c100423684116803701860522010c041008e00f40188da500422f72018c037007a03047988081017a3ca40188d72810338945e94047807a00dc060858b0c6a055c023403d810200f40208dbb1aee2f5c001839704390206020803d010202940978d75072e0242052c0411b6102060208109014a000c040858b0c82192c0f18e93189d029602080a5179104260208109007a35f40448dcf1d0a08ea084c0411b5a00f40848003010206046e1410997922f545ee80a581120292034cf0302d201a206dc11f1e4d00f60208071021213ac0b0803d02ea35d46d78dab01b6050a0bac16102ea05dc6bb83971b7905de1648081006235fa0bac17502ee3a146df4177859200c20bace8503bd00f65ea8bd717c2020401e4161800604bc5e48bd717c2022401e4109808235e46d68bd91b6e0424624414381ba36d2097c00317a904960ce8dc0822b002c05040c989c627a2041cc451f8203240418f3d0cfa3b6a053c5ff0cfe3b6c77740318272120c2c580a7000205d479d86890b4e0584750847300623b9c10b820303ee186c2d9410985f608ba082c4651cfd02fe08a8221079e02fc14840ef82ca1282066c0a902961da2065c0a9028a1da2060c143174e002c5e9407982523112020c07909de00dc0208c7b00062f3a020c04100e2030403c84ef1b1236447428d950102363c07781dd187a364c2cb80698602172a020c0c100f213bc01b8d8318f62f3c6c480690132364414f804080d32f3c6c782c7025e12cc03440c180f2077a04cc6d102ad01e627684ef006e01e403880990182032c09280cd0926067c0748695020a000c5f78bf1099a068c5d04105992e326426681a31801032e01b8bf500063272060c09909de028408480cb0209026603c84ed09de026401b80cd02ee000c5f58bf5011203020bbc037192a32740448124819b2f940018c928133026474284ef0142042463340998142046203cc4ef006e01e404c8177021213bc08284651d0a3b446ee80cd1bfd0416348810482ef13bc0b5c12918b1036e09c82c901b50546093822880f313bc01b8079013306a4648800317c501e627784ed014231646298ba10212162c2c18c670c6a031c0b5815103d2026408680ff1f723a9c03c416b82a2009c1a28229039a0a120a8cdf91c020a7c0a8407180e2048c20286ab054e3c440e884f50329056e091807d80fa10120abc123080a031c03e410f8246043c355412f979e363c1308d9480d3031c6c840358246101435582a71d763c4401a8068824b0304001810b9d0a326a077c07101d203bc16b84c7053a056c7a38ea305ea194a063c123080a14947dc8125018e055a082c4ed09de042470340c3804e) (q (ReplayFast.packedGroup 6 0xe9c0758e6903bd00ee02d801507da0fc405b824b007601a407b800f00d501a605b8068802b02dc00a83c5078e01a61b7800f00750056032801500b60994133815300fa07f422e86bf049e3f22032c01500b609941338153016e031416f8f55073e0e9401d8331001e01ec05c405b816e01a410d820103e2005c05b813100d2078410d8201008a0194161806300fe0e042158413013e0ffc02d862705d9019605b8069043600ec03b80a9001e02aa02dc015016e01a410d8201008a0784098841708560e0402d853b0752018c03f82c3007601dc19d806480ff39a437e407d8756026a00ac0b7002901ee1a8836e80f300e419b803e80ef02dc01d8193007d01d6007803880e700a46a6406f83ca137c02140698146036404e404b80963592033cc751e523552032c48902a5018e3288d6480c301846af82ff1ac5018618082fb1acd015e0678d5a80a3008c0c1404d8026077a025c2c51ad5011e6ad8d61053e35a2015c02d00550116010801300bd01066b28021002634d201ec37706b100de0ff8d5a803f327400f8dde806313bc011402989de3582012c4ef02e1008e0118029004900be003804a804b008468d40238046009401b800d002600bc0b68583022600c201bc0250046004c00680eb005e058c17d82311cba397c29b8dc6806304940d28433015e0892017c40f08490096010805e8047008c010802500bd008e010805f004600a60098072804700bc0b1802100be004c0148691056e023c0568023042500a6017802100be004c07582fb042a17bc2ff8028805f008402f8013041d008e00f8137038a120c0798023002604dc0e2880f022600240184029835a3a6c0788eee804b004c0a44021804a00a401080110d22056a014c037005200f401b8021004a00443488029005e01042778c991926326c64881dd097a3002020c03700420094319806e805f00a40108691004a004401b8c8b191a320c0178c81053e08345fd402f804a0084319806080530104014821f1af500a60208021004a00a4319804509de00bc0058dd8808b368c0058044805301040148124808b04a4625404180421a440128011008a0104023863309de30f46c48d831b2636540ee84bc808f077c020c04500420094023863300ae0084012863300a201342778165004200940088c530082376a02bc0210d2213bc63381151bb9011e02280210d2202440eb8021004a3f2c14e8021004a004427784ed042204641068e04808b00843488025002201146be8d751afe30dc106829d053e3f2c6b940458042009434880470c660114005807902520a7c62483b51815011e0108691008e0184022800b00f20a7c02b406180421a4402380251f960a7402bc021004a00440d38425039608346e1404780421a441124045804200940088c431b3a019c6d28da700830c04058403d81163222018c601191100be277817e805313bc24f40258082009401b8029190631e401e8037174e009401081ab026632042cb802f027500b631382471ff500ae06d80468053008401280290da21a44074802b004e0d1401b80c1006235d46bf8d7b053e3b141808c36805700dc060802b010900a601086910052077a015c3971ae5009601580210d22056c0128037008231e46458ba7191200b4646402b80421a440ad8037004a010463c8c8b174e32046468c89027202d405f8165099a043404380ff1f720e5c1618ea70056079c41040258082008404c8024805b0b340ed4025804a2f546ba800300f10096012802d1af62f246be8d7f00d230da016c025005a000c018c129072e313a016cbdb17ba2f7c5cc84cd060200b2014c08f00060e5c11240258d22008601b8021006200a4012814f080a00a401280370042014c0378037004200940148053030d009602080370042320c5d38c79004a01c42028c8102620b1c3d080c71919009601b802119062e9c64480250456320201ec1e3191900a601b8021005200c60fc8c848053018402b8031004213bc01b8c9309da13bc01e8037193a1494219857300ca018c28b80290482191402240618062008403a803700c101d601884ef006e008403a8c911926325c1058c0080cb0194086807c80df13bc03740758062008401b84ef09da324c63d8c9d0112042a037c4ed193901862778c9880af0104018c021006e322c0128037004232046418037058a31e403d8bfa804b00dc0108c79004200dc6418089191a10d473b8186804300840188061024600840188025006e03ac029c0e300ae01d2018c025056a0084029803d00de01f4086803100cb1494219806500ee0a741b184e480ef1494219857300ca3e2c28b4053804a0ad40378021004a01dc0468021004a01bc03b8173009e099c271852d02f20094029816509de37d463084cd060227a203bcdbb1b7236f46bb84cd02ca013c13384e302f205cc7e089e880df10d473b8030809f036c0a285f5019500c607580258042009401e8031006e013c071845d0ab2009c0a7848f079a0dcc032c5730b49013e012808102b500f609081450372040c08e818e805b00f40774025804a013c016815480af11842ac80271faa01840a7848f079a06cc0d7811b06b2032c20a85750c4e015c2a0402d805a0094027805189de3754005816a805b0094027815501020084027802509de038c6f38deb1bd2059426681f51dbe) (ReplayFast.packedGroup 5 0x42888d6a804f354415580ed033612d428881311ad61a9c01382c305d20d1478d8d5a80130aac00d800d0012356c0288c76808313bc275803700823364155801b008600340048d4b18ea014674280510465010e27580370806010a020c0410036016400484eb046a00dc021ce851aad010600d800509de13ac01b8e85046a008a00dc01b00e500c674280410ab2010c07c401b80ca006c68a80311a61019601080728047008c6ab4061801a017a02ec0231a95004e0098c690026002401e8d9680b7001c0018d5b003231da02ccbc3001e31d2014ce85005101565e3800f18ed00b67a0802c80a73a14074405180c21e1a020c001022d00f60508022807700840314037804a3562019c02100a100b602e815a8057144c5e3402989de196200dc013039d005e00b801b000e09da00dc027068a3a3400d858b0c6a10cc7da8d70803713bc0248597060200cc34984cb1ffe350a000c05d000201cc01080130816006a000c029005a00dc00083a9005500de02c8d4b1aa600dc25c85870b3a0bd416181d5178500de02c8d4b1aa60a7c0318037178604f41c0802a806f003c029402d8052016402f802d1aa2352c6a9800d053e00dc031803b1786003c2038c7480770a7c2cf813d05f20e0411b8d56806f01646a5805f097210dc2c3402d89de00a40008587058612e417a805f006e10046b44029802600a4277801b8042006c04a80408053008401d400180c600b403484ef00aa3fec0f0800f005201646a38c770016009c79d858f000204c42fe862d0d4e0b0c1758ee91e8a00f41ac8d6901fa35b202ac00f070200a42778c770016397c17d8048805b019402c805b0ab20154016814d029606bc27d81890201019603280630702049c09f806980b205ba02dc05b00cb13bc5e3405b80c6016c02c816f004e0d142ac8029058e3bfc09f86310702384c2fe8ffb1e8a078409683111a91016e031805902a2342202ac0270d4e398c02a404380860b84037405988ba01640138559030a0e9c2b8853e80b307b41708e85012500fe01084ef18e900e62768d50802f10d47464015875e35a2007c01500d2005403a80b7002e016400a8079001e00fc1e380b907e61afc74b824b07e200e40bd80f706dd003e00a803906a2003c1b74059802e298410c809a802f005c00a803f00b60ea403c83c7074e02e402c82ec80b701ac00a805b06ae0192035c01500d301d4035405b802a016c032c07506dd016e53081fd03f602dc04f801500f200fc01c83cd036202a40cc835101ea02e417683fd097100ee0118d10802b016c132801514c207f404d4015826201941c0801507e61afc0f0803b0586))) (q (ReplayFast.packedGroup 4 0x13bc2328d5500463b4400d8d53053e0344024400b804200dc01d80070022005c00d400180be00540038021006e003c000812709de33641c9813f1786053c7ab803f0d4e002c333400f80be0054003800f004213bc033400f80be005400380250042003c277802f17850096004805f002a001c01080371cc606d409884ef19b235542aa82c50c86192c341859b031a11cc0958549099605747f582a11aa63ef40114007804200dc003802100c60094161804b058e1a9c0a78bc6804b006c01080631d0a35b4036802d1ad1001e010803708ca01240128bc7000e0084768842f008e10d400d81a11ad900960108465003a009402a858700160b0c78b8ed1008d00960048021194e006c0248cdb020a35b41aa83010b82354200ac05f004213ac01c4009804a00540048256804b002468b80211a8d005601086f880130134002c6fd0036001400484ef000a018c00a805d00360024275803708ca3b4424e8d52802b006c002800900c6009407684eb006e1a442328633002a008c7688d551aa605040244025803600142778008802b0b5c2c38031052a1a9a004c0631aa2002400a8633004900560768d5b00c213b401b84651da20052004c02b1aa100160208d51004a0aac0768009178e001409a84b50086066a004c0411aa2009400480270087) (q (ReplayFast.packedGroup 3 0x322005c05f006a0002001c05f004200040058bc701ae000a005c05f0002000c00e807080070024000805f004235a40018d6b0036001c01d8d5109da00dc7428d6d099a06ec024400380be0084000801b000e00ec0718bc7001631dc00181ad05f2078c6b6400b80be006400040078002017c01080350016001c00a8053006d001e004805f0042003c34880070272065a003c00900be00840088049000e15ac1aa84ef00450046000805f0032008402d8003007d003e02f802104f1002e02f8021000218cc00a8036800f3cd400440018002017c01080568003017c0108015006e001c000803b0016002401081f3086a) (ReplayFast.packedGroup 2 0x2c0028009000e000c00084ed0232004c01e800d003d002e2778004800f011400140058066000e002800180120004001805f000e00ec01084ef00522f0c0118011046a006a000c01b0006017c01080290012000402f80e30016000c003803b004213bc6a98d550046133417c804f009205cc0bc826702ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22578 : (runProg 6 (evenMask 217) (s22578,get4 s22578 0) p22578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h66 h67 h68 h85 h89 h105 h114 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u71 := (R u68 (R u67 (R u65 Z115 65) 67) 68)
  have u75 := (R u68 (R u67 (R u65 Z116 65) 67) 68)
  have u83 := (R u68 (R u67 (R u65 Z117 65) 67) 68)
  have u99 := (R u68 (R u67 (R u65 Z118 65) 67) 68)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s22578 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z5083,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5592,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2456 48),(R (R Z7046 u71 71) u105 105),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3525,(R Z7822 u105 105),Z3525,Z3525⟩⟩,⟨⟨(R Z590 u4 4),Z5203,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5849,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2774,(R Z7238 u89 89),Z2774,Z2774⟩,Z3800⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5306,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1996,(R Z6270 u75 75),Z1996,Z1996⟩,⟨(R u123 Z3030 123),(R Z7470 u105 105),(R u123 Z3030 123),(R u123 Z3030 123)⟩,Z4769⟩,⟨⟨(R u32 Z1210 32),Z5436,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2295,(R Z6603 u105 105),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7642 u85 85) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z4892⟩⟩,⟨⟨⟨Z259,Z5111,Z259,Z259⟩,⟨(R u96 Z1557 96),Z5631,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2480 112),(R (R Z7083 u71 71) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3615⟩,⟨⟨(R Z668 u69 69),Z5232,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1856,Z6046,Z1856,Z1856⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7309 u75 75) u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3854⟩,⟨⟨Z1030,Z5339,Z1030,Z1030⟩,⟨(R u48 Z2041 48),Z6330,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3077 u59 59),(R Z7516 u89 89),(R Z3077 u59 59),(R Z3077 u59 59)⟩,Z4798⟩,⟨⟨(R u57 Z1267 57),Z5466,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2331,(R (R Z6894 u71 71) u105 105),Z2331,Z2331⟩,⟨Z3335,(R (R Z7690 u89 89) u105 105),Z3335,Z3335⟩,Z4926⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5141,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1599 96),Z5696,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7113 u71 71) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3651⟩,⟨⟨Z724,Z5259,Z724,Z724⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6110 u71 71),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2833,(R (R Z7370 u75 75) u105 105),Z2833,Z2833⟩,Z3879⟩,⟨⟨Z1119,Z5375,Z1119,Z1119⟩,⟨(R u57 Z2089 57),(R Z6410 u83 83),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3153 u121 121),Z7560,(R Z3153 u121 121),(R Z3153 u121 121)⟩,Z4817⟩,⟨⟨(R Z1383 u59 59),Z5498,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u48 Z2363 48),(R Z6952 u105 105),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3433,(R (R Z7712 u89 89) u105 105),Z3433,Z3433⟩,Z4994⟩⟩,⟨⟨⟨Z475,Z5172,Z475,Z475⟩,⟨(R u32 Z1640 32),Z5746,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u113 Z2718 113),(R (R Z7145 u71 71) u105 105),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3724⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5286,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1962,(R Z6182 u83 83),Z1962,Z1962⟩,⟨Z2887,(R Z7434 u89 89),Z2887,Z2887⟩,Z4751⟩,⟨⟨Z1159,Z5406,Z1159,Z1159⟩,⟨(R Z2214 u59 59),(R (R Z6498 u89 89) u99 99),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3211,(R (R (R Z7598 u83 83) u99 99) u105 105),Z3211,Z3211⟩,Z4850⟩,⟨⟨Z1466,Z5551,Z1466,Z1466⟩,⟨(R u48 Z2406 48),(R Z6991 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3467,Z7755,Z3467,Z3467⟩,Z5062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5093,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1522 32),Z5603,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2462 48),(R (R (R Z7056 u71 71) u75 75) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3534⟩,⟨⟨Z618,Z5213,Z618,Z618⟩,⟨Z1749,Z5871,Z1749,Z1749⟩,⟨(R Z2781 u114 114),(R Z7242 u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3817⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5316,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2017,(R Z6290 u75 75),Z2017,Z2017⟩,⟨(R u123 Z3034 123),(R Z7491 u83 83),(R u123 Z3034 123),(R u123 Z3034 123)⟩,Z4776⟩,⟨⟨(R u32 Z1219 32),Z5444,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2305,(R Z6630 u105 105),Z2305,Z2305⟩,⟨Z3317,(R (R (R Z7653 u85 85) u99 99) u105 105),Z3317,Z3317⟩,Z4904⟩⟩,⟨⟨⟨Z263,Z5118,Z263,Z263⟩,⟨(R u96 Z1561 96),Z5662,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2485 112),(R Z7090 u71 71),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3619⟩,⟨⟨Z677,Z5238,Z677,Z677⟩,⟨(R Z1865 u99 99),Z6062,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2816,(R (R (R Z7332 u75 75) u85 85) u89 89),Z2816,Z2816⟩,Z3861⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5351,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u48 Z2050 48),(R Z6351 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3105,Z7523,Z3105,Z3105⟩,Z4802⟩,⟨⟨Z1324,Z5474,Z1324,Z1324⟩,⟨Z2341,(R Z6910 u105 105),Z2341,Z2341⟩,⟨Z3375,(R Z7696 u89 89),Z3375,Z3375⟩,Z4932⟩⟩,⟨⟨⟨Z320,Z5145,Z320,Z320⟩,⟨(R u96 Z1603 96),Z5707,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2662,(R (R (R Z7121 u71 71) u89 89) u105 105),Z2662,Z2662⟩,Z3668⟩,⟨⟨Z738,Z5263,Z738,Z738⟩,⟨Z1934,(R Z6130 u71 71),Z1934,Z1934⟩,⟨Z2839,(R (R Z7382 u75 75) u105 105),Z2839,Z2839⟩,Z3883⟩,⟨⟨Z1137,Z5383,Z1137,Z1137⟩,⟨(R Z2159 u58 58),(R (R Z6422 u83 83) u105 105),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3158,(R (R Z7574 u83 83) u85 85),Z3158,Z3158⟩,Z4826⟩,⟨⟨(R u32 Z1418 32),Z5514,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2377 112),(R (R Z6971 u85 85) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3439,(R Z7718 u89 89),Z3439,Z3439⟩,Z5032⟩⟩,⟨⟨⟨Z501,Z5179,Z501,Z501⟩,⟨(R u96 Z1646 96),Z5777,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2748,(R (R Z7157 u71 71) u105 105),Z2748,Z2748⟩,Z3741⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5291,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1969,(R Z6190 u89 89),Z1969,Z1969⟩,⟨Z2892,(R Z7438 u89 89),Z2892,Z2892⟩,Z4755⟩,⟨⟨Z1167,Z5417,Z1167,Z1167⟩,⟨(R u48 Z2249 48),(R Z6518 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3234 u59 59),(R (R Z7612 u83 83) u105 105),(R Z3234 u59 59),(R Z3234 u59 59)⟩,Z4858⟩,⟨⟨Z1476,Z5562,Z1476,Z1476⟩,⟨(R u48 Z2410 48),(R Z7005 u99 99),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3498,(R (R Z7777 u99 99) u105 105),Z3498,Z3498⟩,Z5066⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z173 67) 68),Z5101,(R u68 (R u67 Z173 67) 68),(R u68 (R u67 Z173 67) 68)⟩,⟨(R u32 Z1532 32),Z5610,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2471 48),(R (R Z7064 u71 71) u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3572⟩,⟨⟨Z634,Z5222,Z634,Z634⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5895,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R Z2786 u114 114),(R Z7250 u105 105),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3823⟩,⟨⟨Z991,Z5320,Z991,Z991⟩,⟨(R Z2027 u71 71),(R Z6306 u89 89),(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨(R u123 Z3044 123),(R (R Z7501 u85 85) u89 89),(R u123 Z3044 123),(R u123 Z3044 123)⟩,Z4780⟩,⟨⟨(R u96 Z1238 96),Z5448,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2312,Z6686,Z2312,Z2312⟩,⟨Z3322,(R (R Z7667 u85 85) u105 105),Z3322,Z3322⟩,Z4910⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5131,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u32 Z1575 32),Z5673,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2602 113),(R (R Z7099 u71 71) u83 83),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3635⟩,⟨⟨Z694,Z5248,Z694,Z694⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6074 u105 105),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2820,(R (R Z7345 u75 75) u89 89),Z2820,Z2820⟩,Z3866⟩,⟨⟨Z1095,Z5357,Z1095,Z1095⟩,⟨(R u112 Z2065 112),Z6363,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3115,(R (R Z7532 u99 99) u105 105),Z3115,Z3115⟩,Z4806⟩,⟨⟨(R u122 Z1349 122),Z5480,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u48 Z2349 48),(R Z6928 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3392,(R (R Z7700 u89 89) u99 99),Z3392,Z3392⟩,Z4946⟩⟩,⟨⟨⟨Z377,Z5157,Z377,Z377⟩,⟨(R u32 Z1627 32),Z5724,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2675 u114 114),(R (R Z7127 u71 71) u89 89),(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3677⟩,⟨⟨Z748,Z5267,Z748,Z748⟩,⟨Z1950,(R (R Z6141 u71 71) u105 105),Z1950,Z1950⟩,⟨Z2844,(R Z7404 u105 105),Z2844,Z2844⟩,Z4733⟩,⟨⟨(R Z1142 u85 85),Z5390,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u122 Z2178 122),(R (R Z6458 u85 85) u99 99),(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R Z3180 u58 58),(R (R (R Z7581 u83 83) u89 89) u105 105),(R Z3180 u58 58),(R Z3180 u58 58)⟩,Z4833⟩,⟨⟨(R u32 Z1430 32),Z5523,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2388 112),(R Z6978 u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3454,(R Z7726 u89 89),Z3454,Z3454⟩,Z5046⟩⟩,⟨⟨⟨(R Z511 u66 66),Z5184,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1650 96),Z5817,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7195 u105 105),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3760⟩,⟨⟨Z895,Z5296,Z895,Z895⟩,⟨Z1974,Z6210,Z1974,Z1974⟩,⟨(R u122 Z2984 122),(R Z7446 u105 105),(R u122 Z2984 122),(R u122 Z2984 122)⟩,Z4761⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5422,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2261 48),Z6553,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u123 Z3249 123),(R Z7619 u83 83),(R u123 Z3249 123),(R u123 Z3249 123)⟩,Z4867⟩,⟨⟨Z1484,Z5570,Z1484,Z1484⟩,⟨(R u112 Z2430 112),(R Z7017 u105 105),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3506,(R Z7787 u99 99),Z3506,Z3506⟩,Z5070⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5107,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u96 Z1546 96),Z5618,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2475 112),(R Z7074 u71 71),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3589⟩,⟨⟨Z654,Z5228,Z654,Z654⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6034,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2797,(R Z7273 u105 105),Z2797,Z2797⟩,Z3829⟩,⟨⟨(R Z1015 u4 4),Z5331,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u48 Z2032 48),Z6318,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u123 (R Z3048 u121 121) 123),(R Z7512 u89 89),(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩,Z4790⟩,⟨⟨(R u96 Z1247 96),Z5458,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2318,(R (R Z6890 u71 71) u89 89),Z2318,Z2318⟩,⟨Z3327,(R Z7674 u85 85),Z3327,Z3327⟩,Z4916⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5137,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1579 32),Z5686,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2645,(R (R Z7108 u71 71) u85 85),Z2645,Z2645⟩,Z3644⟩,⟨⟨Z706,Z5253,Z706,Z706⟩,⟨(R Z1918 u97 97),Z6086,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2827,(R (R Z7349 u75 75) u89 89),Z2827,Z2827⟩,Z3875⟩,⟨⟨Z1105,Z5365,Z1105,Z1105⟩,⟨(R u112 Z2073 112),Z6381,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3133,(R Z7546 u105 105),Z3133,Z3133⟩,Z4812⟩,⟨⟨Z1360,Z5487,Z1360,Z1360⟩,⟨(R u48 Z2359 48),(R Z6946 u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3397,(R Z7706 u89 89),Z3397,Z3397⟩,Z4971⟩⟩,⟨⟨⟨Z459,Z5166,Z459,Z459⟩,⟨(R u32 Z1633 32),Z5738,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2680 u114 114),(R (R (R Z7138 u71 71) u99 99) u105 105),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3710⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z5277,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨Z1957,(R Z6154 u71 71),Z1957,Z1957⟩,⟨Z2867,(R (R Z7412 u83 83) u89 89),Z2867,Z2867⟩,Z4742⟩,⟨⟨(R Z1146 u85 85),Z5396,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2184 u105 105),(R Z6474 u85 85),(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨(R u122 Z3189 122),(R (R Z7587 u83 83) u89 89),(R u122 Z3189 122),(R u122 Z3189 122)⟩,Z4842⟩,⟨⟨(R u96 Z1451 96),Z5531,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2402 48),(R (R Z6985 u89 89) u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3460,(R Z7748 u105 105),Z3460,Z3460⟩,Z5058⟩⟩,⟨⟨⟨Z531,Z5196,Z531,Z531⟩,⟨(R u96 Z1658 96),Z5837,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2763,(R (R Z7227 u85 85) u89 89),Z2763,Z2763⟩,Z3764⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5302,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1989,(R (R Z6250 u75 75) u89 89),Z1989,Z1989⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),(R (R Z7454 u99 99) u105 105),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩,Z4765⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),Z5431,(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨(R u112 Z2280 112),(R (R Z6574 u99 99) u105 105),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7636 u85 85) u89 89) u105 105),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4875⟩,⟨⟨Z1490,Z5586,Z1490,Z1490⟩,⟨(R u112 Z2434 112),(R (R Z7041 u71 71) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3517,(R Z7802 u105 105),Z3517,Z3517⟩,Z5074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z40 1),Z5087,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1515 u89 89),Z5597,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2457 48),(R Z7047 u71 71),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3528,(R Z7823 u105 105),Z3528,Z3528⟩⟩,⟨⟨(R Z591 u4 4),Z5206,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5852,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2775,(R (R Z7239 u89 89) u99 99),Z2775,Z2775⟩,Z3810⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5308,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1997,(R Z6272 u75 75),Z1997,Z1997⟩,⟨(R u123 Z3031 123),(R Z7473 u105 105),(R u123 Z3031 123),(R u123 Z3031 123)⟩,Z4770⟩,⟨⟨(R u32 Z1212 32),Z5438,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2300,Z6606,Z2300,Z2300⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7645 u85 85) u105 105),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z4894⟩⟩,⟨⟨⟨Z260,Z5113,Z260,Z260⟩,⟨(R u96 Z1558 96),Z5637,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2481 112),(R (R Z7084 u71 71) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3616⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5233,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u68 Z1857 68),(R Z6050 u83 83),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2812 u51 51),(R Z7310 u75 75),(R Z2812 u51 51),(R Z2812 u51 51)⟩,Z3858⟩,⟨⟨(R u68 Z1031 68),Z5342,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u48 Z2045 48),Z6334,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3078 u58 58),(R Z7517 u89 89),(R Z3078 u58 58),(R Z3078 u58 58)⟩,Z4799⟩,⟨⟨Z1307,Z5467,Z1307,Z1307⟩,⟨Z2335,(R Z6896 u71 71),Z2335,Z2335⟩,⟨Z3337,(R Z7691 u89 89),Z3337,Z3337⟩,Z4929⟩⟩,⟨⟨⟨Z308,Z5142,Z308,Z308⟩,⟨(R u96 Z1600 96),Z5701,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7118 u71 71) u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3661⟩,⟨⟨Z735,Z5260,Z735,Z735⟩,⟨Z1924,(R (R Z6118 u71 71) u83 83),Z1924,Z1924⟩,⟨Z2834,(R Z7371 u75 75),Z2834,Z2834⟩,Z3880⟩,⟨⟨Z1121,Z5376,Z1121,Z1121⟩,⟨(R u57 Z2095 57),(R Z6411 u83 83),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3154 u121 121),(R (R (R Z7567 u83 83) u85 85) u89 89),(R Z3154 u121 121),(R Z3154 u121 121)⟩,Z4818⟩,⟨⟨(R Z1385 u59 59),Z5502,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u48 Z2364 48),(R (R Z6960 u83 83) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3434,(R (R Z7713 u89 89) u105 105),Z3434,Z3434⟩,Z5007⟩⟩,⟨⟨⟨Z478,Z5173,Z478,Z478⟩,⟨(R u32 Z1642 32),Z5754,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2719 113),(R (R Z7152 u71 71) u105 105),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3733⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5287,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1963,(R Z6184 u83 83),Z1963,Z1963⟩,⟨Z2888,(R (R Z7435 u89 89) u99 99),Z2888,Z2888⟩,Z4752⟩,⟨⟨Z1160,Z5407,Z1160,Z1160⟩,⟨(R (R (R Z2237 u75 75) u99 99) u105 105),(R Z6502 u89 89),(R (R (R Z2237 u75 75) u99 99) u105 105),(R (R (R Z2237 u75 75) u99 99) u105 105)⟩,⟨Z3226,(R (R Z7601 u83 83) u99 99),Z3226,Z3226⟩,Z4851⟩,⟨⟨Z1471,Z5552,Z1471,Z1471⟩,⟨(R u48 Z2407 48),(R Z6994 u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3488,(R (R Z7769 u99 99) u105 105),Z3488,Z3488⟩,Z5063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5094,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z1523 32),Z5607,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2466 48),(R (R (R Z7057 u71 71) u75 75) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3536⟩,⟨⟨Z621,Z5215,Z621,Z621⟩,⟨(R (R Z1759 u97 97) u114 114),Z5879,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R Z2782 u114 114),(R Z7243 u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3818⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5317,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z2024 u99 99),(R Z6298 u83 83),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u123 Z3035 123),(R (R Z7492 u83 83) u99 99),(R u123 Z3035 123),(R u123 Z3035 123)⟩,Z4777⟩,⟨⟨(R u32 Z1221 32),Z5445,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2308,(R Z6634 u105 105),Z2308,Z2308⟩,⟨Z3319,(R (R Z7655 u85 85) u99 99),Z3319,Z3319⟩,Z4906⟩⟩,⟨⟨⟨Z265,Z5119,Z265,Z265⟩,⟨Z1572,Z5663,Z1572,Z1572⟩,⟨(R u112 Z2487 112),(R (R (R Z7096 u71 71) u83 83) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3620⟩,⟨⟨Z678,Z5239,Z678,Z678⟩,⟨Z1871,Z6064,Z1871,Z1871⟩,⟨Z2817,(R (R (R Z7336 u75 75) u85 85) u105 105),Z2817,Z2817⟩,Z3862⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5353,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u112 Z2058 112),(R Z6353 u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z3106 57),(R Z7524 u105 105),(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z4803⟩,⟨⟨(R Z1329 u58 58),Z5475,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R Z2342 u105 105),(R (R Z6919 u75 75) u83 83),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3384,(R (R Z7697 u89 89) u99 99),Z3384,Z3384⟩,Z4933⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5146,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1604 96),Z5717,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2671,(R (R Z7122 u71 71) u89 89),Z2671,Z2671⟩,Z3670⟩,⟨⟨Z739,Z5264,Z739,Z739⟩,⟨Z1937,(R Z6131 u71 71),Z1937,Z1937⟩,⟨Z2840,(R Z7399 u85 85),Z2840,Z2840⟩,Z3884⟩,⟨⟨Z1138,Z5384,Z1138,Z1138⟩,⟨(R Z2162 u58 58),(R Z6434 u83 83),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3166,(R (R Z7578 u83 83) u89 89),Z3166,Z3166⟩,Z4828⟩,⟨⟨(R u32 Z1419 32),Z5516,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2378 112),(R (R Z6973 u85 85) u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3446,(R Z7719 u89 89),Z3446,Z3446⟩,Z5034⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),Z5181,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1647 96),Z5778,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2749,(R Z7159 u71 71),Z2749,Z2749⟩,Z3756⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5292,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1970,(R Z6198 u99 99),Z1970,Z1970⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7439 u89 89),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩,Z4756⟩,⟨⟨Z1169,Z5419,Z1169,Z1169⟩,⟨(R u48 Z2253 48),(R Z6534 u99 99),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3235,(R (R Z7613 u83 83) u105 105),Z3235,Z3235⟩,Z4859⟩,⟨⟨Z1480,Z5564,Z1480,Z1480⟩,⟨(R u48 Z2411 48),(R Z7009 u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3500,(R (R Z7778 u99 99) u105 105),Z3500,Z3500⟩,Z5067⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z174 67) 68),Z5103,(R u68 (R u67 Z174 67) 68),(R u68 (R u67 Z174 67) 68)⟩,⟨(R u32 Z1533 32),Z5611,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2472 112),(R (R Z7071 u71 71) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3575⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5223,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1770,(R Z5903 u83 83),Z1770,Z1770⟩,⟨Z2787,(R (R Z7258 u99 99) u105 105),Z2787,Z2787⟩,Z3824⟩,⟨⟨Z993,Z5322,Z993,Z993⟩,⟨(R (R Z2028 u71 71) u99 99),(R Z6307 u89 89),(R (R Z2028 u71 71) u99 99),(R (R Z2028 u71 71) u99 99)⟩,⟨(R u123 Z3045 123),(R Z7502 u85 85),(R u123 Z3045 123),(R u123 Z3045 123)⟩,Z4782⟩,⟨⟨(R u96 Z1241 96),Z5453,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2313,(R (R Z6885 u71 71) u75 75),Z2313,Z2313⟩,⟨Z3323,(R (R Z7668 u85 85) u105 105),Z3323,Z3323⟩,Z4912⟩⟩,⟨⟨⟨Z288,Z5132,Z288,Z288⟩,⟨(R u32 Z1576 32),Z5679,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u123 (R u113 Z2603 113) 123),(R (R (R Z7100 u71 71) u83 83) u105 105),(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,Z3639⟩,⟨⟨Z695,Z5250,Z695,Z695⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6076 u105 105),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2821,(R (R (R Z7346 u75 75) u89 89) u105 105),Z2821,Z2821⟩,Z3868⟩,⟨⟨Z1100,Z5361,Z1100,Z1100⟩,⟨(R u112 Z2067 112),(R Z6366 u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z3118 57),(R Z7534 u99 99),(R u57 Z3118 57),(R u57 Z3118 57)⟩,Z4807⟩,⟨⟨(R u122 Z1351 122),Z5481,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u48 Z2350 48),(R Z6935 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3393,(R (R Z7701 u89 89) u99 99),Z3393,Z3393⟩,Z4950⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5158,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1628 32),Z5725,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2676 u114 114),(R (R Z7130 u71 71) u105 105),(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3680⟩,⟨⟨Z749,Z5271,Z749,Z749⟩,⟨Z1953,(R (R Z6142 u71 71) u105 105),Z1953,Z1953⟩,⟨Z2864,Z7405,Z2864,Z2864⟩,Z4734⟩,⟨⟨(R Z1143 u85 85),Z5391,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u122 Z2179 122),(R Z6462 u85 85),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R Z3181 u58 58),(R (R Z7582 u83 83) u89 89),(R Z3181 u58 58),(R Z3181 u58 58)⟩,Z4837⟩,⟨⟨(R u32 Z1431 32),Z5524,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2389 112),(R Z6982 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3455,(R Z7729 u89 89),Z3455,Z3455⟩,Z5053⟩⟩,⟨⟨⟨Z518,Z5185,Z518,Z518⟩,⟨(R u96 Z1653 96),Z5818,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7204 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3761⟩,⟨⟨Z897,Z5298,Z897,Z897⟩,⟨Z1976,Z6218,Z1976,Z1976⟩,⟨(R u122 Z2985 122),Z7447,(R u122 Z2985 122),(R u122 Z2985 122)⟩,Z4762⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),Z5423,(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨(R u112 Z2269 112),Z6555,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u123 Z3250 123),(R (R Z7633 u85 85) u89 89),(R u123 Z3250 123),(R u123 Z3250 123)⟩,Z4868⟩,⟨⟨Z1485,Z5571,Z1485,Z1485⟩,⟨(R u112 Z2431 112),(R Z7018 u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3510,(R Z7797 u105 105),Z3510,Z3510⟩,Z5071⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z5108,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u96 Z1547 96),Z5620,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2476 112),(R (R Z7075 u71 71) u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3591⟩,⟨⟨Z660,Z5229,Z660,Z660⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6038 u75 75),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2807,(R Z7274 u105 105),Z2807,Z2807⟩,Z3830⟩,⟨⟨(R u68 Z1027 68),Z5333,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u48 Z2035 48),(R Z6322 u105 105),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u123 (R Z3051 u121 121) 123),(R (R Z7513 u89 89) u99 99),(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩,Z4791⟩,⟨⟨Z1255,Z5459,Z1255,Z1255⟩,⟨Z2319,(R Z6891 u71 71),Z2319,Z2319⟩,⟨Z3328,(R Z7678 u85 85),Z3328,Z3328⟩,Z4920⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5138,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1580 32),Z5687,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2646,(R (R (R Z7109 u71 71) u85 85) u99 99),Z2646,Z2646⟩,Z3645⟩,⟨⟨Z720,Z5256,Z720,Z720⟩,⟨(R (R Z1919 u69 69) u97 97),Z6098,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2828,(R (R Z7352 u75 75) u89 89),Z2828,Z2828⟩,Z3876⟩,⟨⟨Z1112,Z5368,Z1112,Z1112⟩,⟨(R u112 Z2076 112),(R (R Z6402 u83 83) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3141,(R Z7547 u105 105),Z3141,Z3141⟩,Z4813⟩,⟨⟨Z1371,Z5488,Z1371,Z1371⟩,⟨(R u48 Z2360 48),(R Z6948 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3399,(R Z7707 u89 89),Z3399,Z3399⟩,Z4972⟩⟩,⟨⟨⟨Z470,Z5167,Z470,Z470⟩,⟨(R u32 Z1635 32),Z5743,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u113 Z2708 113),(R (R Z7139 u71 71) u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3715⟩,⟨⟨Z777,Z5279,Z777,Z777⟩,⟨Z1958,(R Z6166 u71 71),Z1958,Z1958⟩,⟨Z2873,(R (R Z7416 u83 83) u105 105),Z2873,Z2873⟩,Z4743⟩,⟨⟨Z1147,Z5397,Z1147,Z1147⟩,⟨Z2189,(R Z6478 u85 85),Z2189,Z2189⟩,⟨(R u122 Z3191 122),(R (R Z7590 u83 83) u105 105),(R u122 Z3191 122),(R u122 Z3191 122)⟩,Z4843⟩,⟨⟨(R u96 Z1452 96),Z5537,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2403 48),(R Z6986 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3462,(R Z7749 u105 105),Z3462,Z3462⟩,Z5059⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),Z5197,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1712,Z5839,Z1712,Z1712⟩,⟨Z2764,(R (R Z7231 u85 85) u105 105),Z2764,Z2764⟩,Z3793⟩,⟨⟨Z920,Z5303,Z920,Z920⟩,⟨Z1990,(R Z6262 u75 75),Z1990,Z1990⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),(R Z7461 u105 105),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩,Z4766⟩,⟨⟨Z1201,Z5432,Z1201,Z1201⟩,⟨(R u112 Z2281 112),(R Z6586 u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7637 u85 85) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4876⟩,⟨⟨Z1502,Z5588,Z1502,Z1502⟩,⟨(R u112 Z2435 112),(R (R Z7042 u71 71) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3519,Z7808,Z3519,Z3519⟩,Z5079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z41 1),Z5089,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1520 32),Z5599,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2458 48),(R Z7049 u71 71),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3531,(R Z7826 u105 105),Z3531,Z3531⟩⟩,⟨⟨(R u68 Z606 68),Z5211,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5858,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2776,(R Z7240 u89 89),Z2776,Z2776⟩,Z3813⟩,⟨⟨Z941,Z5309,Z941,Z941⟩,⟨Z2002,(R Z6274 u75 75),Z2002,Z2002⟩,⟨(R u123 Z3032 123),Z7474,(R u123 Z3032 123),(R u123 Z3032 123)⟩,Z4773⟩,⟨⟨(R u32 Z1215 32),Z5442,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2302,Z6610,Z2302,Z2302⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7648 u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z4897⟩⟩,⟨⟨⟨Z261,Z5114,Z261,Z261⟩,⟨(R u96 Z1559 96),Z5646,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2482 112),(R Z7085 u71 71),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3617⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5234,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u68 Z1859 68),(R Z6054 u85 85),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7313 u75 75) u105 105),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3859⟩,⟨⟨(R Z1037 u83 83),Z5343,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u48 Z2047 48),Z6346,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u123 (R u122 Z3080 122) 123),(R Z7518 u89 89),(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩,Z4800⟩,⟨⟨Z1312,Z5472,Z1312,Z1312⟩,⟨Z2336,(R Z6897 u71 71),Z2336,Z2336⟩,⟨Z3339,(R Z7692 u89 89),Z3339,Z3339⟩,Z4930⟩⟩,⟨⟨⟨Z309,Z5143,Z309,Z309⟩,⟨(R u96 Z1601 96),Z5703,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2659,(R (R (R Z7119 u71 71) u89 89) u99 99),Z2659,Z2659⟩,Z3663⟩,⟨⟨Z736,Z5261,Z736,Z736⟩,⟨Z1930,(R (R Z6122 u71 71) u85 85),Z1930,Z1930⟩,⟨Z2835,(R (R Z7377 u75 75) u105 105),Z2835,Z2835⟩,Z3881⟩,⟨⟨Z1133,Z5381,Z1133,Z1133⟩,⟨Z2136,(R (R Z6414 u83 83) u99 99),Z2136,Z2136⟩,⟨(R Z3156 u121 121),(R (R Z7568 u83 83) u85 85),(R Z3156 u121 121),(R Z3156 u121 121)⟩,Z4819⟩,⟨⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z5511,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨(R u112 Z2375 112),(R Z6963 u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3436,(R (R Z7714 u89 89) u105 105),Z3436,Z3436⟩,Z5023⟩⟩,⟨⟨⟨Z479,Z5177,Z479,Z479⟩,⟨(R u96 Z1643 96),Z5760,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2724 113),(R (R Z7153 u71 71) u105 105),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3735⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5288,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1966,(R Z6186 u85 85),Z1966,Z1966⟩,⟨Z2890,(R Z7436 u89 89),Z2890,Z2890⟩,Z4753⟩,⟨⟨Z1161,Z5411,Z1161,Z1161⟩,⟨(R u48 Z2243 48),(R (R Z6506 u89 89) u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3232 u59 59),(R (R Z7605 u83 83) u105 105),(R Z3232 u59 59),(R Z3232 u59 59)⟩,Z4854⟩,⟨⟨Z1472,Z5558,Z1472,Z1472⟩,⟨(R u48 Z2408 48),(R (R Z7002 u99 99) u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3491,(R Z7770 u99 99),Z3491,Z3491⟩,Z5064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5097,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1530 32),Z5608,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2467 48),(R (R (R Z7059 u71 71) u75 75) u99 99),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3540⟩,⟨⟨Z622,Z5217,Z622,Z622⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z5883 u71 71),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R Z2783 u114 114),(R Z7244 u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3820⟩,⟨⟨Z989,Z5318,Z989,Z989⟩,⟨(R (R Z2025 u71 71) u99 99),(R Z6302 u85 85),(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,⟨(R u123 Z3042 123),(R (R Z7494 u83 83) u105 105),(R u123 Z3042 123),(R u123 Z3042 123)⟩,Z4778⟩,⟨⟨(R u96 Z1229 96),Z5446,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2310,(R Z6638 u105 105),Z2310,Z2310⟩,⟨Z3320,(R (R Z7656 u85 85) u99 99),Z3320,Z3320⟩,Z4907⟩⟩,⟨⟨⟨Z267,Z5122,Z267,Z267⟩,⟨(R u32 Z1573 32),Z5670,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2511 113),(R (R Z7097 u71 71) u83 83),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3632⟩,⟨⟨Z679,Z5242,Z679,Z679⟩,⟨Z1873,(R Z6066 u99 99),Z1873,Z1873⟩,⟨Z2818,(R (R Z7337 u75 75) u85 85),Z2818,Z2818⟩,Z3863⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5354,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u112 Z2061 112),(R Z6358 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3108,Z7527,Z3108,Z3108⟩,Z4804⟩,⟨⟨(R Z1333 u58 58),Z5476,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R Z2343 u105 105),(R (R Z6920 u75 75) u85 85),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3385,(R (R (R Z7698 u89 89) u99 99) u105 105),Z3385,Z3385⟩,Z4935⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5147,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1607 96),Z5718,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2672,(R (R Z7123 u71 71) u89 89),Z2672,Z2672⟩,Z3672⟩,⟨⟨Z740,Z5265,Z740,Z740⟩,⟨Z1943,(R (R Z6134 u71 71) u99 99),Z1943,Z1943⟩,⟨Z2841,(R Z7400 u89 89),Z2841,Z2841⟩,Z3885⟩,⟨⟨Z1139,Z5385,Z1139,Z1139⟩,⟨(R u122 Z2176 122),(R Z6446 u83 83),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z3168,(R (R (R Z7579 u83 83) u89 89) u99 99),Z3168,Z3168⟩,Z4829⟩,⟨⟨(R u32 Z1424 32),Z5520,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2385 112),(R Z6974 u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3451,(R Z7722 u89 89),Z3451,Z3451⟩,Z5035⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),Z5182,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1648 96),Z5797,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2750,(R (R Z7181 u75 75) u105 105),Z2750,Z2750⟩,Z3758⟩,⟨⟨Z883,Z5293,Z883,Z883⟩,⟨Z1971,Z6202,Z1971,Z1971⟩,⟨(R u57 (R u49 Z2911 49) 57),(R Z7440 u89 89),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩,Z4757⟩,⟨⟨Z1173,Z5420,Z1173,Z1173⟩,⟨(R u48 Z2255 48),Z6538,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3236 u59 59),(R (R Z7614 u83 83) u105 105),(R Z3236 u59 59),(R Z3236 u59 59)⟩,Z4861⟩,⟨⟨Z1482,Z5565,Z1482,Z1482⟩,⟨(R u112 Z2428 112),Z7011,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3501,(R (R Z7781 u99 99) u105 105),Z3501,Z3501⟩,Z5068⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z175 67) 68),Z5104,(R u68 (R u67 Z175 67) 68),(R u68 (R u67 Z175 67) 68)⟩,⟨(R u32 Z1534 32),Z5616,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2473 112),(R Z7072 u71 71),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3578⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5224,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5951,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2795,(R Z7265 u105 105),Z2795,Z2795⟩,Z3825⟩,⟨⟨(R Z1010 u4 4),Z5326,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R (R Z2029 u71 71) u99 99),Z6310,(R (R Z2029 u71 71) u99 99),(R (R Z2029 u71 71) u99 99)⟩,⟨(R u123 (R Z3046 u121 121) 123),(R (R Z7503 u85 85) u99 99),(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩,Z4785⟩,⟨⟨(R u96 Z1242 96),Z5456,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2314,(R Z6887 u71 71),Z2314,Z2314⟩,⟨Z3325,(R (R Z7669 u85 85) u105 105),Z3325,Z3325⟩,Z4913⟩⟩,⟨⟨⟨Z289,Z5133,Z289,Z289⟩,⟨(R u32 Z1577 32),Z5680,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u123 (R u113 Z2612 113) 123),(R (R Z7103 u71 71) u83 83),(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,Z3641⟩,⟨⟨Z697,Z5251,Z697,Z697⟩,⟨Z1899,Z6081,Z1899,Z1899⟩,⟨Z2822,(R (R Z7347 u75 75) u89 89),Z2822,Z2822⟩,Z3873⟩,⟨⟨Z1101,Z5362,Z1101,Z1101⟩,⟨(R u112 Z2070 112),Z6370,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3121,(R Z7539 u105 105),Z3121,Z3121⟩,Z4808⟩,⟨⟨(R u122 Z1353 122),Z5482,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u48 Z2351 48),Z6938,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3394,(R (R Z7704 u89 89) u99 99),Z3394,Z3394⟩,Z4951⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5160,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1629 32),Z5727,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2677 u114 114),(R Z7131 u71 71),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3684⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z5272,(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨Z1954,(R (R Z6143 u71 71) u105 105),Z1954,Z1954⟩,⟨Z2865,Z7406,Z2865,Z2865⟩,Z4736⟩,⟨⟨(R Z1144 u85 85),Z5392,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2180,(R (R Z6466 u85 85) u105 105),Z2180,Z2180⟩,⟨Z3182,(R (R Z7583 u83 83) u89 89),Z3182,Z3182⟩,Z4839⟩,⟨⟨(R u32 Z1432 32),Z5525,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2390 112),(R (R Z6983 u89 89) u99 99),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3456,(R (R Z7734 u99 99) u105 105),Z3456,Z3456⟩,Z5056⟩⟩,⟨⟨⟨Z519,Z5186,Z519,Z519⟩,⟨(R u96 Z1654 96),Z5822,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7216 u83 83) u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3762⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5299,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1977,Z6230,Z1977,Z1977⟩,⟨(R u122 Z2988 122),Z7448,(R u122 Z2988 122),(R u122 Z2988 122)⟩,Z4763⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z5424,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u112 Z2274 112),Z6566,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3252,(R (R (R Z7634 u85 85) u89 89) u99 99),Z3252,Z3252⟩,Z4870⟩,⟨⟨Z1486,Z5575,Z1486,Z1486⟩,⟨(R u112 Z2432 112),(R Z7021 u105 105),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3512,(R Z7798 u105 105),Z3512,Z3512⟩,Z5072⟩⟩⟩,⟨⟨⟨⟨Z247,Z5109,Z247,Z247⟩,⟨(R u96 Z1548 96),Z5624,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2477 112),(R Z7076 u71 71),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3613⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5230,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1818,Z6042,Z1818,Z1818⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7277 u105 105),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3831⟩,⟨⟨Z1028,Z5335,Z1028,Z1028⟩,⟨(R u48 Z2038 48),(R Z6324 u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3052,(R Z7514 u89 89),Z3052,Z3052⟩,Z4792⟩,⟨⟨(R u57 Z1258 57),Z5464,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2329,(R (R Z6892 u71 71) u99 99),Z2329,Z2329⟩,⟨Z3331,(R (R Z7688 u89 89) u99 99),Z3331,Z3331⟩,Z4921⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5139,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1581 32),Z5691,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2647,(R (R (R Z7111 u71 71) u85 85) u105 105),Z2647,Z2647⟩,Z3647⟩,⟨⟨Z721,Z5257,Z721,Z721⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6102 u71 71),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2830,(R (R Z7355 u75 75) u105 105),Z2830,Z2830⟩,Z3877⟩,⟨⟨Z1114,Z5372,Z1114,Z1114⟩,⟨Z2084,(R (R Z6404 u83 83) u85 85),Z2084,Z2084⟩,⟨Z3151,(R Z7548 u105 105),Z3151,Z3151⟩,Z4814⟩,⟨⟨Z1374,Z5489,Z1374,Z1374⟩,⟨(R u48 Z2361 48),(R Z6950 u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3427,(R Z7708 u89 89),Z3427,Z3427⟩,Z4973⟩⟩,⟨⟨⟨Z471,Z5170,Z471,Z471⟩,⟨(R u32 Z1636 32),Z5744,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2712 113),(R (R Z7140 u71 71) u99 99),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3716⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5280,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1959,(R Z6170 u75 75),Z1959,Z1959⟩,⟨Z2876,(R (R Z7423 u85 85) u89 89),Z2876,Z2876⟩,Z4744⟩,⟨⟨Z1148,Z5398,Z1148,Z1148⟩,⟨Z2204,(R Z6490 u85 85),Z2204,Z2204⟩,⟨(R u122 Z3201 122),(R Z7593 u83 83),(R u122 Z3201 122),(R u122 Z3201 122)⟩,Z4847⟩,⟨⟨(R u96 Z1457 96),Z5542,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2404 48),(R Z6987 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3463,(R Z7750 u105 105),Z3463,Z3463⟩,Z5060⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),Z5201,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1723,Z5841,Z1723,Z1723⟩,⟨Z2768,(R Z7232 u85 85),Z2768,Z2768⟩,Z3795⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5304,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1992,(R (R Z6266 u75 75) u105 105),Z1992,Z1992⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R Z7468 u105 105),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩,Z4767⟩,⟨⟨(R u32 Z1206 32),Z5434,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2285 112),(R Z6598 u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7638 u85 85) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4878⟩,⟨⟨Z1508,Z5589,Z1508,Z1508⟩,⟨(R u112 Z2436 112),(R (R Z7044 u71 71) u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3521,(R Z7818 u105 105),Z3521,Z3521⟩,Z5080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z42 1),Z5091,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1521 32),Z5600,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2461 48),(R (R (R Z7055 u71 71) u75 75) u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3533,(R Z7829 u105 105),Z3533,Z3533⟩⟩,⟨⟨(R Z614 u75 75),Z5212,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5862,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2780,(R (R Z7241 u89 89) u105 105),Z2780,Z2780⟩,Z3816⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5312,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2006,(R Z6278 u75 75),Z2006,Z2006⟩,⟨(R u123 Z3033 123),(R (R Z7490 u83 83) u89 89),(R u123 Z3033 123),(R u123 Z3033 123)⟩,Z4775⟩,⟨⟨(R u32 Z1218 32),Z5443,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2304,Z6614,Z2304,Z2304⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7652 u85 85) u99 99),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z4903⟩⟩,⟨⟨⟨Z262,Z5116,Z262,Z262⟩,⟨(R u96 Z1560 96),Z5658,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2483 112),(R (R Z7088 u71 71) u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3618⟩,⟨⟨Z676,Z5236,Z676,Z676⟩,⟨(R u68 Z1860 68),(R Z6058 u89 89),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2815,(R (R (R Z7325 u75 75) u83 83) u105 105),Z2815,Z2815⟩,Z3860⟩,⟨⟨Z1044,Z5345,Z1044,Z1044⟩,⟨(R u48 Z2048 48),(R Z6349 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u123 (R u122 Z3081 122) 123),(R Z7521 u89 89),(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩,Z4801⟩,⟨⟨Z1315,Z5473,Z1315,Z1315⟩,⟨Z2337,(R Z6906 u89 89),Z2337,Z2337⟩,⟨Z3372,(R Z7693 u89 89),Z3372,Z3372⟩,Z4931⟩⟩,⟨⟨⟨Z310,Z5144,Z310,Z310⟩,⟨(R u96 Z1602 96),Z5704,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2660,(R (R Z7120 u71 71) u89 89),Z2660,Z2660⟩,Z3665⟩,⟨⟨Z737,Z5262,Z737,Z737⟩,⟨Z1931,(R (R Z6126 u71 71) u89 89),Z1931,Z1931⟩,⟨Z2836,(R (R Z7378 u75 75) u105 105),Z2836,Z2836⟩,Z3882⟩,⟨⟨Z1134,Z5382,Z1134,Z1134⟩,⟨Z2145,(R Z6418 u83 83),Z2145,Z2145⟩,⟨(R Z3157 u121 121),(R (R (R Z7571 u83 83) u85 85) u105 105),(R Z3157 u121 121),(R Z3157 u121 121)⟩,Z4825⟩,⟨⟨(R u32 Z1414 32),Z5512,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2376 112),(R (R Z6964 u83 83) u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3437,(R (R Z7717 u89 89) u105 105),Z3437,Z3437⟩,Z5030⟩⟩,⟨⟨⟨Z498,Z5178,Z498,Z498⟩,⟨(R u96 Z1645 96),Z5773,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2734,(R (R Z7154 u71 71) u105 105),Z2734,Z2734⟩,Z3739⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5290,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1967,(R Z6188 u85 85),Z1967,Z1967⟩,⟨Z2891,(R (R Z7437 u89 89) u105 105),Z2891,Z2891⟩,Z4754⟩,⟨⟨Z1164,Z5414,Z1164,Z1164⟩,⟨(R u48 Z2247 48),(R Z6510 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3233 u59 59),(R Z7608 u83 83),(R Z3233 u59 59),(R Z3233 u59 59)⟩,Z4857⟩,⟨⟨Z1474,Z5559,Z1474,Z1474⟩,⟨(R u48 Z2409 48),(R Z7004 u99 99),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3495,(R (R Z7776 u99 99) u105 105),Z3495,Z3495⟩,Z5065⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z172 67) 68),Z5100,(R u68 (R u67 Z172 67) 68),(R u68 (R u67 Z172 67) 68)⟩,⟨(R u32 Z1531 32),Z5609,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2468 48),(R (R Z7060 u71 71) u75 75),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3566⟩,⟨⟨Z628,Z5220,Z628,Z628⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5887,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R Z2785 u114 114),(R Z7247 u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3821⟩,⟨⟨Z990,Z5319,Z990,Z990⟩,⟨(R (R Z2026 u71 71) u99 99),(R Z6305 u89 89),(R (R Z2026 u71 71) u99 99),(R (R Z2026 u71 71) u99 99)⟩,⟨(R u123 Z3043 123),(R Z7495 u83 83),(R u123 Z3043 123),(R u123 Z3043 123)⟩,Z4779⟩,⟨⟨(R u96 Z1236 96),Z5447,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2311,(R Z6650 u105 105),Z2311,Z2311⟩,⟨Z3321,(R (R Z7660 u85 85) u105 105),Z3321,Z3321⟩,Z4909⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5127,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1574 32),Z5671,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R Z7098 u71 71) u83 83) u99 99),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩,Z3633⟩,⟨⟨Z680,Z5247,Z680,Z680⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6070,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2819,(R (R Z7343 u75 75) u89 89),Z2819,Z2819⟩,Z3864⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5356,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u112 Z2064 112),Z6361,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3109,Z7530,Z3109,Z3109⟩,Z4805⟩,⟨⟨(R u122 Z1348 122),Z5477,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R Z2344 u105 105),(R (R Z6925 u75 75) u105 105),(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3388,(R (R Z7699 u89 89) u99 99),Z3388,Z3388⟩,Z4940⟩⟩,⟨⟨⟨(R Z374 u4 4),Z5151,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u96 Z1608 96),Z5720,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2673,(R (R Z7124 u71 71) u89 89),Z2673,Z2673⟩,Z3675⟩,⟨⟨Z747,Z5266,Z747,Z747⟩,⟨Z1948,(R Z6138 u71 71),Z1948,Z1948⟩,⟨Z2843,(R Z7402 u99 99),Z2843,Z2843⟩,Z3886⟩,⟨⟨Z1140,Z5389,Z1140,Z1140⟩,⟨Z2177,(R Z6454 u85 85),Z2177,Z2177⟩,⟨(R Z3179 u58 58),(R (R Z7580 u83 83) u89 89),(R Z3179 u58 58),(R Z3179 u58 58)⟩,Z4831⟩,⟨⟨(R u32 Z1425 32),Z5522,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2387 112),(R (R Z6975 u85 85) u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3452,(R Z7723 u89 89),Z3452,Z3452⟩,Z5041⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z5183,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1649 96),Z5801,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7191 u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3759⟩,⟨⟨Z894,Z5294,Z894,Z894⟩,⟨Z1972,(R Z6206 u105 105),Z1972,Z1972⟩,⟨(R u57 (R u49 Z2913 49) 57),(R Z7443 u89 89),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩,Z4760⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),Z5421,(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨(R u48 Z2260 48),(R Z6542 u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u123 Z3248 123),(R (R Z7617 u83 83) u105 105),(R u123 Z3248 123),(R u123 Z3248 123)⟩,Z4862⟩,⟨⟨Z1483,Z5566,Z1483,Z1483⟩,⟨(R u112 Z2429 112),(R Z7016 u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3505,(R Z7783 u99 99),Z3505,Z3505⟩,Z5069⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z176 67) 68),Z5106,(R u68 (R u67 Z176 67) 68),(R u68 (R u67 Z176 67) 68)⟩,⟨(R u32 Z1535 32),Z5617,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2474 112),(R (R Z7073 u71 71) u99 99),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3579⟩,⟨⟨Z647,Z5227,Z647,Z647⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6030 u71 71),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2796,(R Z7272 u105 105),Z2796,Z2796⟩,Z3826⟩,⟨⟨(R Z1014 u4 4),Z5328,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z2030,(R Z6314 u99 99),Z2030,Z2030⟩,⟨(R u123 (R Z3047 u121 121) 123),(R (R Z7505 u85 85) u105 105),(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩,Z4789⟩,⟨⟨(R u96 Z1245 96),Z5457,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2315,(R (R Z6889 u71 71) u85 85),Z2315,Z2315⟩,⟨Z3326,(R (R Z7672 u85 85) u105 105),Z3326,Z3326⟩,Z4915⟩⟩,⟨⟨⟨Z293,Z5136,Z293,Z293⟩,⟨(R u32 Z1578 32),Z5685,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2628,(R (R (R Z7107 u71 71) u85 85) u89 89),Z2628,Z2628⟩,Z3642⟩,⟨⟨Z702,Z5252,Z702,Z702⟩,⟨Z1905,Z6082,Z1905,Z1905⟩,⟨Z2823,(R (R Z7348 u75 75) u89 89),Z2823,Z2823⟩,Z3874⟩,⟨⟨Z1102,Z5364,Z1102,Z1102⟩,⟨(R u112 Z2071 112),(R Z6374 u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z3124 57),Z7545,(R u57 Z3124 57),(R u57 Z3124 57)⟩,Z4811⟩,⟨⟨(R Z1354 u89 89),Z5483,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2352 48),(R Z6939 u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3395,(R (R Z7705 u89 89) u105 105),Z3395,Z3395⟩,Z4957⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5164,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u32 Z1632 32),Z5733,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R Z2678 u114 114),(R Z7133 u71 71),(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3708⟩,⟨⟨(R Z773 u75 75),Z5275,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1956,(R Z6150 u71 71),Z1956,Z1956⟩,⟨Z2866,Z7407,Z2866,Z2866⟩,Z4737⟩,⟨⟨(R Z1145 u85 85),Z5395,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u122 Z2182 122),(R Z6470 u85 85),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R Z3184 u58 58),(R (R Z7584 u83 83) u89 89),(R Z3184 u58 58),(R Z3184 u58 58)⟩,Z4840⟩,⟨⟨(R u96 Z1440 96),Z5530,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2401,(R Z6984 u89 89),Z2401,Z2401⟩,⟨Z3458,(R Z7741 u105 105),Z3458,Z3458⟩,Z5057⟩⟩,⟨⟨⟨Z522,Z5192,Z522,Z522⟩,⟨(R u96 Z1655 96),Z5827,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2762,(R (R Z7220 u83 83) u105 105),Z2762,Z2762⟩,Z3763⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5301,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1984,(R (R Z6246 u75 75) u85 85),Z1984,Z1984⟩,⟨(R u122 Z2991 122),Z7449,(R u122 Z2991 122),(R u122 Z2991 122)⟩,Z4764⟩,⟨⟨(R (R Z1199 u71 71) u83 83),Z5430,(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨(R u112 Z2279 112),(R Z6570 u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3261,(R (R Z7635 u85 85) u89 89),Z3261,Z3261⟩,Z4871⟩,⟨⟨Z1489,Z5583,Z1489,Z1489⟩,⟨(R u112 Z2433 112),Z7023,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3515,(R Z7799 u105 105),Z3515,Z3515⟩,Z5073⟩⟩⟩,⟨⟨⟨⟨Z258,Z5110,Z258,Z258⟩,⟨(R u96 Z1556 96),Z5627,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2478 112),(R Z7078 u71 71),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3614⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5231,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1821,Z6045,Z1821,Z1821⟩,⟨(R (R Z2809 u51 51) u53 53),Z7282,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3832⟩,⟨⟨(R u68 Z1029 68),Z5338,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u48 Z2039 48),Z6326,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3075 u58 58) u59 59),(R (R Z7515 u89 89) u105 105),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩,Z4794⟩,⟨⟨(R u57 Z1261 57),Z5465,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨Z2330,(R Z6893 u71 71),Z2330,Z2330⟩,⟨Z3333,(R Z7689 u89 89),Z3333,Z3333⟩,Z4923⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5140,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1582 32),Z5692,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7112 u71 71) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3649⟩,⟨⟨Z723,Z5258,Z723,Z723⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z6106 u71 71) u75 75),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2831,(R (R (R Z7363 u75 75) u99 99) u105 105),Z2831,Z2831⟩,Z3878⟩,⟨⟨Z1117,Z5373,Z1117,Z1117⟩,⟨(R u57 Z2086 57),(R Z6409 u83 83),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3152 u121 121),(R Z7551 u105 105),(R Z3152 u121 121),(R Z3152 u121 121)⟩,Z4816⟩,⟨⟨(R Z1382 u59 59),Z5493,(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨(R u48 Z2362 48),Z6951,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3432,(R Z7711 u89 89),Z3432,Z3432⟩,Z4975⟩⟩,⟨⟨⟨Z472,Z5171,Z472,Z472⟩,⟨(R u32 Z1638 32),Z5745,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2713 113),(R (R Z7141 u71 71) u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3719⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5285,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1960,Z6174,Z1960,Z1960⟩,⟨Z2878,(R (R Z7427 u85 85) u105 105),Z2878,Z2878⟩,Z4745⟩,⟨⟨Z1151,Z5402,Z1151,Z1151⟩,⟨(R Z2212 u59 59),(R Z6494 u89 89),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3208,(R (R Z7597 u83 83) u99 99),Z3208,Z3208⟩,Z4848⟩,⟨⟨(R u96 Z1458 96),Z5550,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2405 48),(R Z6988 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3465,(R Z7753 u105 105),Z3465,Z3465⟩,Z5061⟩⟩,⟨⟨⟨Z588,Z5202,Z588,Z588⟩,⟨Z1725,Z5846,Z1725,Z1725⟩,⟨Z2770,(R Z7234 u85 85),Z2770,Z2770⟩,Z3799⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5305,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1993,(R (R Z6267 u75 75) u105 105),Z1993,Z1993⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),(R Z7469 u105 105),(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩,Z4768⟩,⟨⟨(R u32 Z1209 32),Z5435,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2287 112),(R Z6602 u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7639 u85 85) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4888⟩,⟨⟨(R (R Z1513 u85 85) u89 89),Z5591,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2437 112),(R Z7045 u71 71),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3524,(R Z7819 u105 105),Z3524,Z3524⟩,Z5082⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22578 ok22578)
