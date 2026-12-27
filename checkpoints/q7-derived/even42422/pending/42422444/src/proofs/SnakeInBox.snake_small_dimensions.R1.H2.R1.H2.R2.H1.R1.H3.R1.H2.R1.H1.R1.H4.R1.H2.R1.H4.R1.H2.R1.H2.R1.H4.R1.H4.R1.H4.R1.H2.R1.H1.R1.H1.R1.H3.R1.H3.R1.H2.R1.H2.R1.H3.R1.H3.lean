import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s24767 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 9372081028500401651824) (lf 1597579) (lf 1597579)) (node (lf 12819292327) (lf 1071972167417741320) (lf 12819292327) (lf 12819292327)) (lf 121510330671253) (lf 9372081034555501134042)) (node (node (lf 1220629) (lf 1107974028549603342) (lf 1220629) (lf 1220629)) (node (lf 17114325179) (lf 8781695091172493295628) (lf 17114325179) (lf 17114325179)) (lf 6241869909) (lf 3424565)) (node (node (lf 270361) (lf 945863684692525124) (lf 270361) (lf 270361)) (node (lf 114912455614661) (lf 7748380189865518874644) (lf 114912455614661) (lf 114912455614661)) (lf 1876165) (lf 9298239962830412316700)) (node (node (lf 1071961176731410598) (lf 1044912086343319560) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131406606491851) (lf 8781560004074392862770) (lf 131406606491851) (lf 131406606491851)) (lf 16846348531) (lf 9372080995515052818484))) (node (node (node (lf 13624254603) (lf 108862456250376) (lf 13624254603) (lf 13624254603)) (node (lf 16711622837) (lf 7453124193896525578252) (lf 16711622837) (lf 16711622837)) (lf 14564384967) (lf 1153060609606779068)) (node (node (lf 14429905049) (lf 801732003941990438) (lf 14429905049) (lf 14429905049)) (node (lf 1548449) (lf 7748380186566983991310) (lf 1548449) (lf 1548449)) (lf 14832738461) (lf 3408215)) (node (node (lf 30239724216359) (lf 945864784204152902) (lf 30239724216359) (lf 30239724216359)) (node (lf 6040436811) (lf 8781541973183208931348) (lf 6040436811) (lf 6040436811)) (lf 1080992018976014504) (lf 8855355982071061905448)) (node (node (lf 11879686289) (lf 747678904554258440) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 9076707919149887209540) (lf 14027448521) (lf 14027448521)) (lf 139104664330421) (lf 8855419042361449857082))) (node (node (node (lf 774704907479523466) (lf 801729253753634828) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16845856947) (lf 7748380185467472363532) (lf 16845856947) (lf 16845856947)) (lf 14564384969) (lf 9445881518900173848766)) (node (node (lf 14698127499) (lf 1071947978161569825) (lf 14698127499) (lf 14698127499)) (node (lf 5100863557) (lf 8560172033800502018062) (lf 5100863557) (lf 5100863557)) (lf 17114587343) (lf 3506553)) (node (node (lf 15637815465) (lf 1157559258209747018) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082885) (lf 7748515307749944885286) (lf 114912724082885) (lf 114912724082885)) (lf 69826572574799) (lf 9371729710346070769708)) (node (node (lf 133053390684339) (lf 1044926379994693640) (lf 133053390684339) (lf 133053390684339)) (node (lf 133605092925651) (lf 9002920943954426413126) (lf 133605092925651) (lf 133605092925651)) (lf 140204310421687) (lf 9372081006510169096264))) (node (node (node (lf 927837190414786698) (lf 1157562552583929868) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16980091061) (lf 7453376395475658784780) (lf 16980091061) (lf 16980091061)) (lf 121510733439179) (lf 3440913)) (node (node (lf 10537312397) (lf 945853783786012705) (lf 10537312397) (lf 10537312397)) (node (lf 963883583378350274) (lf 9076707889463073259534) (lf 963883583378350274) (lf 963883583378350274)) (lf 1777825) (lf 1144046259834699888)) (node (node (lf 3288719375) (lf 1099009161767583854) (lf 3288719375) (lf 3288719375)) (node (lf 61028197556295) (lf 9003083055948826001446) (lf 61028197556295) (lf 61028197556295)) (lf 1144045712696787118) (lf 8855337970971087274030)) (node (node (lf 16443220149) (lf 1071964470836232200) (lf 16443220149) (lf 16443220149)) (node (lf 64327672045637) (lf 9224471024023693590598) (lf 64327672045637) (lf 64327672045637)) (lf 9445854497302812360888) (lf 9298239993616737894484)))) (node (node (node (node (lf 581641) (lf 141303619682337) (lf 581641) (lf 581641)) (node (lf 9076653869361651925158) (lf 1071984262045827080) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8117540287063797563540) (lf 9298289549712696230074)) (node (node (lf 46732801187861) (lf 882786895388745748) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226783) (lf 9224470992137856385036) (lf 12819226783) (lf 12819226783)) (lf 8389369941) (lf 3375425)) (node (node (lf 1319065) (lf 1071964470836232225) (lf 1319065) (lf 1319065)) (node (lf 128107668906183) (lf 9224119715764967358484) (lf 128107668906183) (lf 128107668906183)) (lf 62129453998121) (lf 7379481342685233922078)) (node (node (lf 1071961176664227982) (lf 666610811518697480) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092566125297862) (lf 9003083062545895768114) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16846315699) (lf 9298086854736732602422))) (node (node (node (lf 1155085) (lf 141302814277640) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 9002650696090946486284) (lf 1531963) (lf 1531963)) (lf 16577650899) (lf 69827243728959)) (node (node (lf 14362787992) (lf 1157532867514368038) (lf 14362787992) (lf 14362787992)) (node (lf 2105529) (lf 9076545759876487626766) (lf 2105529) (lf 2105529)) (lf 6376087631) (lf 3490139)) (node (node (lf 100067236446375) (lf 1044943973859000390) (lf 100067236446375) (lf 100067236446375)) (node (lf 120410416439435) (lf 8560199058696801173524) (lf 120410416439435) (lf 120410416439435)) (lf 16040943819) (lf 9150512894450206359592)) (node (node (lf 16174686353) (lf 909808493555515400) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 9002956971651933814852) (lf 16174948557) (lf 16174948557)) (lf 9150688575524852891828) (lf 9298276008120105762874))) (node (node (node (lf 918828892453732493) (lf 945844441829752844) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8389107771) (lf 7231925394598193938444) (lf 8389107771) (lf 8389107771)) (lf 16711885013) (lf 1056889)) (node (node (lf 14698373279) (lf 1098969579348983846) (lf 14698373279) (lf 14698373279)) (node (lf 125908377215173) (lf 9224254820455253835790) (lf 125908377215173) (lf 125908377215173)) (lf 106390194915959185433296928) (lf 3473789)) (node (node (lf 3892690988) (lf 1157552661676752978) (lf 3892690988) (lf 3892690988)) (node (lf 121509793849485) (lf 7453376409769309945894) (lf 121509793849485) (lf 121509793849485)) (lf 69276749652046) (lf 7600977387255553949740)) (node (node (lf 64325524299797) (lf 1125991174495322120) (lf 64325524299797) (lf 64325524299797)) (node (lf 981902380739748034) (lf 8781596043866528170054) (lf 981902380739748034) (lf 981902380739748034)) (lf 1117028513516011702) (lf 8855419052257054507084))) (node (node (node (lf 9346855575561) (lf 747675612126429198) (lf 9346855575561) (lf 9346855575561)) (node (lf 9298010295745849426076) (lf 9002902897670079692812) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16846135515) (lf 3408153)) (node (node (lf 14832345229) (lf 1071954575231434785) (lf 14832345229) (lf 14832345229)) (node (lf 1646665) (lf 9002956941965119864846) (lf 1646665) (lf 1646665)) (lf 1925349) (lf 7527046280379342618640)) (node (node (lf 7449600047) (lf 1157562559160598638) (lf 7449600047) (lf 7449600047)) (node (lf 61028197556239) (lf 8560172053591711318066) (lf 61028197556239) (lf 61028197556239)) (lf 7584161841) (lf 9298086850338686091310)) (node (node (lf 65424767508531) (lf 909835981346619400) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704738771155) (lf 9076743951245441122378) (lf 134704738771155) (lf 134704738771155)) (lf 2056315) (lf 9298140915524447191126)))) (node (node (node (node (lf 4899086345) (lf 141297176444936) (lf 4899086345) (lf 4899086345)) (node (lf 8120639529) (lf 1099009158747635720) (lf 8120639529) (lf 8120639529)) (lf 9003002018649834291348) (lf 8389615709)) (node (node (lf 117110136348821) (lf 909815645347594260) (lf 117110136348821) (lf 117110136348821)) (node (lf 96718788214909369626001440) (lf 7453151216593801478158) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 8389369885) (lf 3522881)) (node (node (lf 15369412777) (lf 1107993271278157892) (lf 15369412777) (lf 15369412777)) (node (lf 972891882211819716) (lf 7305793440084505690132) (lf 972891882211819716) (lf 972891882211819716)) (lf 61579698176040) (lf 9372026940224896368670)) (node (node (lf 3288702993) (lf 891790796242665480) (lf 3288702993) (lf 3288702993)) (node (lf 5436465229) (lf 8781541999571487998020) (lf 5436465229) (lf 5436465229)) (lf 68727597867061) (lf 9150503897146556252218))) (node (node (node (lf 41784394776589) (lf 141303619682312) (lf 41784394776589) (lf 41784394776589)) (node (lf 8254873651) (lf 7748299120674179547148) (lf 8254873651) (lf 8254873651)) (lf 9076798002144061571270) (lf 115457138711701987074490430)) (node (node (lf 10330573028833030774804) (lf 1157533967026012198) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 9445588753034933305504) (lf 7453286324582622838798) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 4649007398023202455582) (lf 3490145)) (node (node (lf 1384489) (lf 1157555959406379078) (lf 1384489) (lf 1384489)) (node (lf 8634058124478159274122) (lf 8781695095570539806740) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8389533741) (lf 9371927866530652176424)) (node (node (lf 3624304691) (lf 1098959680723648520) (lf 3624304691) (lf 3624304691)) (node (lf 16174948497) (lf 9224416979728653418564) (lf 16174948497) (lf 16174948497)) (lf 69827109511255) (lf 9150503904843137646664))) (node (node (node (lf 43432789811215) (lf 1044912088021794828) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107757) (lf 9002812825677532119052) (lf 8389107757) (lf 8389107757)) (lf 16711884953) (lf 2105593)) (node (node (lf 119859250970780) (lf 1157562554328760358) (lf 119859250970780) (lf 119859250970780)) (node (lf 1026937276696404162) (lf 8781541969884674048014) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 2105567) (lf 3408255)) (node (node (lf 1417261) (lf 1157555960211685458) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 9002902911963730853926) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507191861423) (lf 8855364991469339918380)) (node (node (lf 103915996995733) (lf 945853783786012680) (lf 103915996995733) (lf 103915996995733)) (node (lf 1744981) (lf 8781695123058330501190) (lf 1744981) (lf 1744981)) (lf 66528440393833) (lf 9298276018015710412876))) (node (node (node (lf 82209907429036952849072136) (lf 1157533965415399438) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8523341883) (lf 8560199054298754662412) (lf 8523341883) (lf 8523341883)) (lf 138003676356811) (lf 3440925)) (node (node (lf 1288081174635479071) (lf 891820489163980868) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 57729796874311) (lf 9003056021156922195982) (lf 57729796874311) (lf 57729796874311)) (lf 1925315) (lf 7527172381168909221904)) (node (node (lf 97318524477583) (lf 639588113840177160) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300615) (lf 9224254840246463135794) (lf 114912858300615) (lf 114912858300615)) (lf 132507191877809) (lf 9372062977818008420398)) (node (node (lf 65425170161703) (lf 1107994367903711240) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510330785941) (lf 8781695129655400267858) (lf 121510330785941) (lf 121510330785941)) (lf 69827243499579) (lf 9372081014206750490710)))) (node (node (node (node (lf 40134926082057) (lf 97867339808776) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416639129) (lf 6124958620587021942796) (lf 12416639129) (lf 12416639129)) (lf 65426781003847) (lf 139105067245757)) (node (node (lf 116560313417877) (lf 1071938082556878868) (lf 116560313417877) (lf 116560313417877)) (node (lf 1564833) (lf 6567788565847425204238) (lf 1564833) (lf 1564833)) (lf 14832853149) (lf 3359055)) (node (node (lf 15302230184) (lf 909835987185123398) (lf 15302230184) (lf 15302230184)) (node (lf 50033081294923) (lf 9224254823753788719124) (lf 50033081294923) (lf 50033081294923)) (lf 132506789159081) (lf 9371783751342576058408)) (node (node (lf 11879702697) (lf 1071934784021839880) (lf 11879702697) (lf 11879702697)) (node (lf 7583965257) (lf 7748542345840383574084) (lf 7583965257) (lf 7583965257)) (lf 68177774944308) (lf 8043744288718243676218))) (node (node (node (lf 112710479093899) (lf 639588115115261964) (lf 112710479093899) (lf 112710479093899)) (node (lf 16845873339) (lf 9224038646573628030988) (lf 16845873339) (lf 16845873339)) (lf 8120901717) (lf 140204578824415)) (node (node (lf 972878685320454292) (lf 1157540564095877158) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1728707) (lf 9076599803072016171022) (lf 1728707) (lf 1728707)) (lf 14967070879) (lf 3482023)) (node (node (lf 11879653543) (lf 1157562556476244038) (lf 11879653543) (lf 11879653543)) (node (lf 42336231399437) (lf 8560090982201348735014) (lf 42336231399437) (lf 42336231399437)) (lf 8322416684) (lf 7527055302971760164908)) (node (node (lf 133603213615283) (lf 882796790993436680) (lf 133603213615283) (lf 133603213615283)) (node (lf 5772050515) (lf 9224480030123436720196) (lf 5772050515) (lf 5772050515)) (lf 69277286588470) (lf 9371873840927309676616))) (node (node (node (lf 113810124972175) (lf 1098955282677243916) (lf 113810124972175) (lf 113810124972175)) (node (lf 12685107357) (lf 8560172032700990390284) (lf 12685107357) (lf 12685107357)) (lf 52232909905995) (lf 3482023)) (node (node (lf 10478164982626875768844) (lf 891810593559330866) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5302198343) (lf 7748542316153569624078) (lf 5302198343) (lf 5302198343)) (lf 2105565) (lf 1144021519950659638)) (node (node (lf 11879686285) (lf 1157559260223012968) (lf 11879686285) (lf 11879686285)) (node (lf 44535523139655) (lf 8781596026274342125606) (lf 44535523139655) (lf 44535523139655)) (lf 1144046262788374734) (lf 9372026947921477763116)) (node (node (lf 12416622741) (lf 891820483057057800) (lf 12416622741) (lf 12416622741)) (node (lf 64327672045651) (lf 9003083073541012045894) (lf 64327672045651) (lf 64327672045651)) (lf 66528440295481) (lf 9298239990318203011150))) (node (node (node (lf 792721505079378060) (lf 1157552657113350158) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 8523341855) (lf 8560235083095773691916) (lf 8523341855) (lf 8523341855)) (lf 16846119123) (lf 3359007)) (node (node (lf 12819095695) (lf 909834887673495620) (lf 12819095695) (lf 12819095695)) (node (lf 57729259970569) (lf 9224470993237368012814) (lf 57729259970569) (lf 57729259970569)) (lf 15638241477) (lf 9372026936926361485336)) (node (node (lf 131404458746023) (lf 882782497342062600) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405666967695) (lf 8781541989675883348018) (lf 131405666967695) (lf 131405666967695)) (lf 16577896691) (lf 9150503893848021368884)) (node (node (lf 12819292339) (lf 1098989367538040840) (lf 12819292339) (lf 12819292339)) (node (lf 134704738771141) (lf 9224471030620763357266) (lf 134704738771141) (lf 134704738771141)) (lf 140204578857179) (lf 9372063002007264231514))))) (node (node (node (node (node (lf 1589386) (lf 9372081032898448162936) (lf 1589386) (lf 1589386)) (node (lf 135802505322663) (lf 1098993765584617480) (lf 135802505322663) (lf 135802505322663)) (lf 134705007206549) (lf 9372081034555501134010)) (node (node (lf 29139004497941) (lf 1157560353694859278) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819292335) (lf 9003056020057410568204) (lf 12819292335) (lf 12819292335)) (lf 6241869901) (lf 3359035)) (node (node (lf 270353) (lf 945863682545041476) (lf 270353) (lf 270353)) (node (lf 119310502125765) (lf 8560036929110215540756) (lf 119310502125765) (lf 119310502125765)) (lf 1908841) (lf 9372026939125384740892)) (node (node (lf 1071953480082833550) (lf 1098955282677071880) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131405532717199) (lf 9002920932959310135346) (lf 131405532717199) (lf 131405532717199)) (lf 16577880275) (lf 9298077847537477845046))) (node (node (node (lf 1171595) (lf 141300532297736) (lf 1171595) (lf 1171595)) (node (lf 12416524441) (lf 7748272099076415275020) (lf 12416524441) (lf 12416524441)) (lf 14967038163) (lf 1153060609204125884)) (node (node (lf 14429905055) (lf 882796790993436705) (lf 14429905055) (lf 14429905055)) (node (lf 2105533) (lf 8560036925811680657422) (lf 2105533) (lf 2105533)) (lf 16980353181) (lf 3359067)) (node (node (lf 3691372583) (lf 945864782056669254) (lf 3691372583) (lf 3691372583)) (node (lf 120410416455883) (lf 9002902902068126203924) (lf 120410416455883) (lf 120410416455883)) (lf 1117020815994978472) (lf 9150503887250951602216)) (node (node (lf 16174686381) (lf 801722100888010760) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 9224281871739832057924) (lf 16174948559) (lf 16174948559)) (lf 9298276040563618513108) (lf 9150566947541339553850))) (node (node (node (lf 918820095555379338) (lf 882794047046451212) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1126004373065261234) (lf 8560036924712169029644) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 16711885015) (lf 2105473)) (node (node (lf 14698373277) (lf 1071947981584711718) (lf 14698373277) (lf 14698373277)) (node (lf 5637734469) (lf 8781532962685419290638) (lf 5637734469) (lf 5637734469)) (lf 14966972575) (lf 3375485)) (node (node (lf 15637881001) (lf 1157560357721391178) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082829) (lf 8560172046994641551398) (lf 114912724082829) (lf 114912724082829)) (lf 69826572574767) (lf 9371765739143089799212)) (node (node (lf 133053390700723) (lf 1071947978161569800) (lf 133053390700723) (lf 133053390700723)) (node (lf 133605361361107) (lf 9076707920249398837318) (lf 133605361361107) (lf 133605361361107)) (lf 140204310192311) (lf 8855365009061525962828))) (node (node (node (lf 927837191354318991) (lf 1157506477624295438) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12684992669) (lf 7748524300655548481548) (lf 12684992669) (lf 12684992669)) (lf 138003542139091) (lf 3457297)) (node (node (lf 12684861589) (lf 945853789087875122) (lf 12684861589) (lf 12684861589)) (node (lf 113263121064130) (lf 9224281842053018107918) (lf 113263121064130) (lf 113263121064130)) (lf 2105553) (lf 1144052856904466556)) (node (node (lf 7449485359) (lf 1099009159620100206) (lf 7449485359) (lf 7449485359)) (node (lf 43435743043599) (lf 7305793456577180106802) (lf 43435743043599) (lf 43435743043599)) (lf 1974385) (lf 9371846805035894243374)) (node (node (lf 16443154581) (lf 1098986069003108360) (lf 16443154581) (lf 16443154581)) (node (lf 64327135043605) (lf 9224480031222948347974) (lf 64327135043605) (lf 64327135043605)) (lf 9445854497302812229816) (lf 9372026969911710318676)))) (node (node (node (node (lf 319503) (lf 141296639508488) (lf 319503) (lf 319503)) (node (lf 8120639543) (lf 1099005860212703240) (lf 8120639543) (lf 8120639543)) (lf 9003002018649834406036) (lf 9372076526007534436538)) (node (node (lf 46181367611413) (lf 882794047583322132) (lf 46181367611413) (lf 46181367611413)) (node (lf 17114325167) (lf 6124985643284297842702) (lf 17114325167) (lf 17114325167)) (lf 6241820701) (lf 3408193)) (node (node (lf 1319057) (lf 1071964474259128388) (lf 1319057) (lf 1319057)) (node (lf 128107132035269) (lf 7305712375291212873748) (lf 128107132035269) (lf 128107132035269)) (lf 66527500509225) (lf 7600959365160463040542)) (node (node (lf 3288719377) (lf 747675606019325960) (lf 3288719377) (lf 3288719377)) (node (lf 8191291231262545068174) (lf 7453376426261984362564) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16309182643) (lf 9372026953419035902006))) (node (node (node (lf 24740957921293) (lf 130849265950728) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094124083) (lf 6124985642184786214924) (lf 4094124083) (lf 4094124083)) (lf 135804653068487) (lf 69826975227999)) (node (node (lf 117659959279768) (lf 891803990382395425) (lf 117659959279768) (lf 117659959279768)) (node (lf 1450145) (lf 9224119712466432475150) (lf 1450145) (lf 1450145)) (lf 8523604059) (lf 3375457)) (node (node (lf 11678318759) (lf 1157552660871446598) (lf 11678318759) (lf 11678318759)) (node (lf 8043708269824413548682) (lf 9002920916466635718676) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16846250187) (lf 8855419032465845207080)) (node (node (lf 1466419) (lf 945837291111350280) (lf 1466419) (lf 1466419)) (node (lf 14027432081) (lf 9224317900536851087428) (lf 14027432081) (lf 14027432081)) (lf 9298262528114529304756) (lf 9372062984415078187066))) (node (node (node (lf 1171471) (lf 1157540562351046668) (lf 1171471) (lf 1171471)) (node (lf 4094074925) (lf 7305712370893166362636) (lf 4094074925) (lf 4094074925)) (lf 14564368537) (lf 1056881)) (node (node (lf 14698373259) (lf 1098969577201500198) (lf 14698373259) (lf 14698373259)) (node (lf 8412670172896167502018) (lf 7453376396575170412558) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1827037) (lf 3506557)) (node (node (lf 376876) (lf 1071972167417741345) (lf 376876) (lf 376876)) (node (lf 114912724033677) (lf 7748524314949199642662) (lf 114912724033677) (lf 114912724033677)) (lf 69276749652014) (lf 9150503889449974857772)) (node (node (lf 11363716799950966136852) (lf 882803388063301640) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1089988771796639938) (lf 9002956972751445442630) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 1144050661371592886) (lf 9150666036628746534988))) (node (node (node (lf 44531361898509) (lf 1157516373229092878) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564735) (lf 9076689873965052117004) (lf 1564735) (lf 1564735)) (lf 122610245066955) (lf 3424537)) (node (node (lf 8117414157133615890572) (lf 1157559256599134258) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 48933166964805) (lf 9076743918260092289038) (lf 48933166964805) (lf 48933166964805)) (lf 1990885) (lf 9297933711458680799248)) (node (node (lf 7449468943) (lf 1157560360539963508) (lf 7449468943) (lf 7449468943)) (node (lf 61028197523471) (lf 8781532982476628590642) (lf 61028197523471) (lf 61028197523471)) (lf 111225898279995991730552880) (lf 9371873826633658515502)) (node (node (lf 65424767508519) (lf 945864778902454280) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311307530389) (lf 9224317903835385970762) (lf 119311307530389) (lf 119311307530389)) (lf 69827377979483) (lf 9371927891819419615318)))) (node (node (node (node (lf 22541666230281) (lf 91270269943816) (lf 22541666230281) (lf 22541666230281)) (node (lf 8120639513) (lf 1108019656671526920) (lf 8120639513) (lf 8120639513)) (lf 1761367) (lf 8389615677)) (node (node (lf 98966516727957) (lf 1157536164841340948) (lf 98966516727957) (lf 98966516727957)) (node (lf 1564861) (lf 8559955861018387841038) (lf 1564861) (lf 1564861)) (lf 14832853205) (lf 3547567)) (node (node (lf 15369412781) (lf 1157560357318737988) (lf 15369412781) (lf 15369412781)) (node (lf 1044953874766045382) (lf 7453367392674450538516) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 65977744687144) (lf 9372080983420424912926)) (node (node (lf 3288670225) (lf 909805195020582920) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 9002902928456405270596) (lf 5436465225) (lf 5436465225)) (lf 66528305913909) (lf 9298077849736501100602))) (node (node (node (lf 41784394874893) (lf 141303753916424) (lf 41784394874893) (lf 41784394874893)) (node (lf 11585104751533025091634) (lf 8559955859918876213260) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 5973401673) (lf 140204578889967)) (node (node (lf 10330573028833030774792) (lf 909818394999078950) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1614019) (lf 7748434229762512535566) (lf 1614019) (lf 1614019)) (lf 14967070935) (lf 3514795)) (node (node (lf 57727112241161) (lf 1098987171535028294) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 7231925408891845099558) (lf 1679437) (lf 1679437)) (lf 7583932461) (lf 9298239969427482083368)) (node (node (lf 3892740147) (lf 1107966880112607240) (lf 3892740147) (lf 3892740147)) (node (lf 1728595) (lf 9003083072441500418116) (lf 1728595) (lf 1728595)) (lf 69827109511223) (lf 9298077857433082495048))) (node (node (node (lf 43433863553039) (lf 1157552656979132428) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107741) (lf 7305793435686459179020) (lf 8389107741) (lf 8389107741)) (lf 1794139) (lf 2105585)) (node (node (lf 119859250954378) (lf 882803388063301665) (lf 119859250954378) (lf 119859250954378)) (node (lf 1026937276964839618) (lf 9002902898769591320590) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1826977) (lf 3506559)) (node (node (lf 401453) (lf 1157560358258262098) (lf 401453) (lf 401453)) (node (lf 990906280989769868) (lf 9076689888258703278118) (lf 990906280989769868) (lf 990906280989769868)) (lf 140203773485263) (lf 9371873825534146887724)) (node (node (lf 12148170901) (lf 1044932977064558600) (lf 12148170901) (lf 12148170901)) (node (lf 48933972369477) (lf 9003056051943247773766) (lf 48933972369477) (lf 48933972369477)) (lf 66528440393817) (lf 9372081008709192351820))) (node (node (node (lf 82209907429036952849055752) (lf 909815644944941070) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228309023) (lf 8781559983183671934988) (lf 4228309023) (lf 4228309023)) (lf 16846151899) (lf 3473693)) (node (node (lf 10551960982613844549646) (lf 891820487016497220) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 57729259986953) (lf 9003083042754686468110) (lf 57729259986953) (lf 57729259986953)) (lf 1990851) (lf 7600959357463881646096)) (node (node (lf 131403519221927) (lf 666609712007053320) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967755) (lf 7453376416366379712562) (lf 131405666967755) (lf 131405666967755)) (lf 132506789224625) (lf 9372080992216517935150)) (node (node (lf 101717107957927) (lf 1126008766681628680) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319301) (lf 9003056058540317540434) (lf 134704470319301) (lf 134704470319301)) (lf 69277555056730) (lf 9150666044325327929434)))) (node (node (node (node (lf 324281165013975049) (lf 97865192325128) (lf 324281165013975049) (lf 324281165013975049)) (node (lf 16711622839) (lf 6567680478356856487948) (lf 16711622839) (lf 16711622839)) (lf 12617996333166656897094) (lf 1153060609606975708)) (node (node (lf 954862087519273109) (lf 1098966829697499156) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 2105535) (lf 7231871352502177021966) (lf 2105535) (lf 2105535)) (lf 14832804045) (lf 3457359)) (node (node (lf 15302295720) (lf 909835985037639750) (lf 15302295720) (lf 15302295720)) (node (lf 49483258363979) (lf 7453376399873705295892) (lf 49483258363979) (lf 49483258363979)) (lf 136904835670185) (lf 7527172394363048755240)) (node (node (lf 11879702673) (lf 1098956382188716040) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 8560199085085080240196) (lf 5436416017) (lf 5436416017)) (lf 65978550091828) (lf 8855401027962940342330))) (node (node (node (lf 112711552835723) (lf 1157503178955145228) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819325107) (lf 6567788564747913576460) (lf 12819325107) (lf 12819325107)) (lf 8120901705) (lf 140204578824383)) (node (node (lf 10671595659) (lf 1044926379994693665) (lf 10671595659) (lf 10671595659)) (node (lf 1613893) (lf 7305793436785970806798) (lf 1613893) (lf 1613893)) (lf 14967038159) (lf 3506545)) (node (node (lf 12416524455) (lf 1157540566511796298) (lf 12416524455) (lf 12416524455)) (node (lf 6241755211) (lf 8781451911086266007590) (lf 6241755211) (lf 6241755211)) (lf 7516815404) (lf 7600842279266732589100)) (node (node (lf 102266796671155) (lf 891803990382395400) (lf 102266796671155) (lf 102266796671155)) (node (lf 6040485971) (lf 7748542346939895201862) (lf 6040485971) (lf 6040485971)) (lf 567519531733008438) (lf 8855419050058031251528))) (node (node (node (lf 113811198697611) (lf 1098966829160628236) (lf 113811198697611) (lf 113811198697611)) (node (lf 16980091067) (lf 8781532961585907662860) (lf 16980091067) (lf 16980091067)) (lf 67626341195859) (lf 3514795)) (node (node (lf 10478164998020239958036) (lf 1157533967831318578) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 5839069255) (lf 8560199055398266290190) (lf 5839069255) (lf 5839069255)) (lf 1810593) (lf 918844288233209928)) (node (node (lf 12684992653) (lf 1157560359734657128) (lf 12684992653) (lf 12684992653)) (node (lf 61028331806795) (lf 9002956955159259398182) (lf 61028331806795) (lf 61028331806795)) (lf 1144046262788374702) (lf 9372062976718496792620)) (node (node (lf 16443187381) (lf 909834881834975240) (lf 16443187381) (lf 16443187381)) (node (lf 64327135158341) (lf 9076870049835984470086) (lf 64327135158341) (lf 64327135158341)) (lf 113643749955258445950812216) (lf 9298276019115222040654))) (node (node (node (lf 7674638256168252850316) (lf 1157555955648282638) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819325111) (lf 8781596011980690964492) (lf 12819325111) (lf 12819325111)) (lf 16846119115) (lf 3408159)) (node (node (lf 14966579343) (lf 909834885526011972) (lf 14966579343) (lf 14966579343)) (node (lf 57730333745161) (lf 6567788569145960087572) (lf 57730333745161) (lf 57730333745161)) (lf 1908965) (lf 9372080980121890029592)) (node (node (lf 131403384938639) (lf 891789696731021320) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439695047) (lf 9002902918560800620594) (lf 122609439695047) (lf 122609439695047)) (lf 16846332147) (lf 8855364995867386429492)) (node (node (lf 12282388647) (lf 1107996566926999560) (lf 12282388647) (lf 12282388647)) (node (lf 119311307415701) (lf 9003083092232709718120) (lf 119311307415701) (lf 119311307415701)) (lf 140204578857147) (lf 9372081016405773746266))))) (node (node (node (node (node (lf 122889) (lf 141300398063649) (lf 122889) (lf 122889)) (node (lf 16577454263) (lf 1108000964973576200) (lf 16577454263) (lf 16577454263)) (lf 134704470204565) (lf 9372081034555501002938)) (node (node (lf 46731190542357) (lf 1157562552718147598) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819292319) (lf 9224416948942327840780) (lf 12819292319) (lf 12819292319)) (lf 8389369947) (lf 3391803)) (node (node (lf 1319071) (lf 1157540566109143108) (lf 1319071) (lf 1319071)) (node (lf 128106595147973) (lf 9002758786880050085908) (lf 128106595147973) (lf 128106595147973)) (lf 66528037642313) (lf 9372062967922403770396)) (node (node (lf 1071961176731410574) (lf 1107962482066030600) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609439662223) (lf 8560235103986494619698) (lf 122609439662223) (lf 122609439662223)) (lf 16577880243) (lf 9371864823832450269238))) (node (node (node (lf 13624270987) (lf 141300800765960) (lf 13624270987) (lf 13624270987)) (node (lf 16711622825) (lf 8559928838321111941132) (lf 16711622825) (lf 16711622825)) (lf 135804116164807) (lf 2089087)) (node (node (lf 12215107736) (lf 882796797234806822) (lf 12215107736) (lf 12215107736)) (node (lf 1515697) (lf 8781397854696597929998) (lf 1515697) (lf 1515697)) (lf 1826911) (lf 3391835)) (node (node (lf 29689901285415) (lf 1157540566243360838) (lf 29689901285415) (lf 29689901285415)) (node (lf 113813212455051) (lf 9224263830953043476500) (lf 113813212455051) (lf 113813212455051)) (lf 1117024664621220008) (lf 9298077839840896450600)) (node (node (lf 11879653521) (lf 882786895388639240) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 8560235113882099269700) (lf 14027448465) (lf 14027448465)) (lf 9298276040563618513076) (lf 9150666026733141884986))) (node (node (node (lf 918828891648401546) (lf 1157532865769537548) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1548349) (lf 8781397853597086302220) (lf 1548349) (lf 1548349)) (lf 14564384921) (lf 1056895)) (node (node (lf 12550660235) (lf 1157555957258895398) (lf 12550660235) (lf 12550660235)) (node (lf 5637767237) (lf 9002893891570336563214) (lf 5637767237) (lf 5637767237)) (lf 17114587295) (lf 3391869)) (node (node (lf 1044936280432255142) (lf 1157562556744679498) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 121509793849541) (lf 8781532975879558823974) (lf 121509793849541) (lf 121509793849541)) (lf 62129856700463) (lf 8043618180232095678508)) (node (node (lf 1482805) (lf 1098969576328445960) (lf 1482805) (lf 1482805)) (node (lf 133605361377491) (lf 9224281872839343685702) (lf 133605361377491) (lf 133605361377491)) (lf 1144050661371822294) (lf 8855392030659290234956))) (node (node (node (lf 927837191354310794) (lf 747675606019481614) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16980091053) (lf 8560181039900245147660) (lf 16980091053) (lf 16980091053)) (lf 14832853203) (lf 3490065)) (node (node (lf 14832345237) (lf 1044932977064558625) (lf 14832345237) (lf 14832345237)) (node (lf 117661167575234) (lf 8560235084195285319694) (lf 117661167575234) (lf 117661167575234)) (lf 1712289) (lf 5756068777307456864272)) (node (node (lf 3154436111) (lf 1157559260625666158) (lf 3154436111) (lf 3154436111)) (node (lf 61029271330891) (lf 7453367409167124955186) (lf 61029271330891) (lf 61029271330891)) (lf 7584211049) (lf 8855364992568851546158)) (node (node (lf 9002857885867424759956) (lf 1107993268392067080) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400518164) (lf 8560235117180634153034) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9445854497302006923448) (lf 9372081013107238862932)))) (node (node (node (node (lf 581647) (lf 88520215609352) (lf 581647) (lf 581647)) (node (lf 3825639465) (lf 1108013059601661960) (lf 3825639465) (lf 3825639465)) (lf 9002984002601856041108) (lf 2072701)) (node (node (lf 99516339658901) (lf 891794094777704468) (lf 99516339658901) (lf 99516339658901)) (node (lf 17114325151) (lf 6567707501054132387854) (lf 17114325151) (lf 17114325151)) (lf 8389369933) (lf 3473729)) (node (node (lf 12148121769) (lf 1157555959272161348) (lf 12148121769) (lf 12148121769)) (node (lf 128107668906181) (lf 7453286327881157722132) (lf 128107668906181) (lf 128107668906181)) (lf 65978214719560) (lf 8855419026968287068190)) (node (node (lf 7583703087) (lf 801718802353078280) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297806) (lf 7748524331441874059332) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2007157) (lf 9372080996614564446262))) (node (node (node (lf 42333143965709) (lf 141303216979976) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228341811) (lf 6567707499954620760076) (lf 4228341811) (lf 4228341811)) (lf 14967038151) (lf 69826975227967)) (node (node (lf 14362787998) (lf 891803996489564198) (lf 14362787998) (lf 14362787998)) (node (lf 2105521) (lf 7231925395697705566222) (lf 2105521) (lf 2105521)) (lf 6376054815) (lf 3408225)) (node (node (lf 12215189671) (lf 1071965570347876385) (lf 12215189671) (lf 12215189671)) (node (lf 8634004080183119200394) (lf 8560235087493820203028) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 137454927306954) (lf 9150566937645734903848)) (node (node (lf 32439284441139) (lf 1044916484389896200) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948553) (lf 8781695121958818873412) (lf 16174948553) (lf 16174948553)) (lf 9298276040562678857908) (lf 9372080998813587701818))) (node (node (node (lf 3154255887) (lf 1044912086343491596) (lf 3154255887) (lf 3154255887)) (node (lf 4094074909) (lf 8560090967907697573900) (lf 4094074909) (lf 4094074909)) (lf 16711885001) (lf 2105599)) (node (node (lf 102265185861770) (lf 1107976778603741222) (lf 102265185861770) (lf 102265185861770)) (node (lf 954875284611965122) (lf 7748524301755060109326) (lf 954875284611965122) (lf 954875284611965122)) (lf 1827033) (lf 3359103)) (node (node (lf 475180) (lf 1071972170840522834) (lf 475180) (lf 475180)) (node (lf 121509793800333) (lf 8560181054193896308774) (lf 121509793800333) (lf 121509793800333)) (lf 61580100878382) (lf 9298077842039919706156)) (node (node (lf 12416622771) (lf 891810587452260360) (lf 12416622771) (lf 12416622771)) (node (lf 1089990970819895490) (lf 9076743949046417866822) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 1144050111280234678) (lf 9298239989218691383372))) (node (node (node (lf 44531361898505) (lf 801729253887852558) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228341815) (lf 9224263826554996965388) (lf 4228341815) (lf 4228341815)) (lf 138003676356819) (lf 3490073)) (node (node (lf 1288063580436160526) (lf 1107983375673507890) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 57729259987013) (lf 9224317870850037137422) (lf 57729259987013) (lf 57729259987013)) (lf 1876163) (lf 7379481334988652527632)) (node (node (lf 61026049777679) (lf 1157562559563251828) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465358) (lf 9002893911361545863218) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507192074449) (lf 9150666020136072118318)) (node (node (lf 65425170161715) (lf 1071965570347876360) (lf 65425170161715) (lf 65425170161715)) (node (lf 121510330785989) (lf 9003056054142271029322) (lf 121510330785989) (lf 121510330785989)) (lf 69827377979451) (lf 9298239994716249522262)))) (node (node (node (node (lf 40133852274697) (lf 141298384551944) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416639157) (lf 1126034055449444360) (lf 12416639157) (lf 12416639157)) (lf 65426915254355) (lf 8389566525)) (node (node (lf 116558702772373) (lf 1157540562887917588) (lf 116558702772373) (lf 116558702772373)) (node (lf 1564857) (lf 9076464695083194810382) (lf 1564857) (lf 1564857)) (lf 14832853197) (lf 3457353)) (node (node (lf 12081004712) (lf 1157562556342026308) (lf 12081004712) (lf 12081004712)) (node (lf 1044953874766045380) (lf 9002893894868871446548) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 136904835899593) (lf 8043618178033072422952)) (node (node (lf 7583703057) (lf 945833992576417800) (lf 7583703057) (lf 7583703057)) (node (lf 7583965263) (lf 9076689904751377694788) (lf 7583965263) (lf 7583965263)) (lf 68727329169461) (lf 8855364999165921312826))) (node (node (node (lf 95117487743115) (lf 137449758998536) (lf 95117487743115) (lf 95117487743115)) (node (lf 12685107379) (lf 8781316788803793485836) (lf 12685107379) (lf 12685107379)) (lf 8120901719) (lf 140204578889951)) (node (node (lf 12416393365) (lf 1157536166049300518) (lf 12416393365) (lf 12416393365)) (node (lf 1630403) (lf 8560090969007209201678) (lf 1630403) (lf 1630403)) (lf 14967070927) (lf 3539297)) (node (node (lf 57727649128457) (lf 1157559257941311558) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436448843) (lf 7305712385186817523750) (lf 5436448843) (lf 5436448843)) (lf 8389238829) (lf 9372026945722454507560)) (node (node (lf 3892756531) (lf 1125981278890524680) (lf 3892756531) (lf 3892756531)) (node (lf 50033618231379) (lf 9076870048736472842308) (lf 50033618231379) (lf 50033618231379)) (lf 66528440148023) (lf 8855365006862502707272))) (node (node (node (lf 43433863667727) (lf 1071933684510367756) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685107381) (lf 7453367388276404027404) (lf 12685107381) (lf 12685107381)) (lf 51133398278219) (lf 3416479)) (node (node (lf 119859250970762) (lf 882803394304573490) (lf 119859250970762) (lf 119859250970762)) (node (lf 1630279) (lf 9076689875064563744782) (lf 1630279) (lf 1630279)) (lf 1810649) (lf 3539327)) (node (node (lf 499757) (lf 1157562557281550418) (lf 499757) (lf 499757)) (node (lf 990906280989720716) (lf 9224263840848648126502) (lf 990906280989720716) (lf 990906280989720716)) (lf 131407411798191) (lf 8855419034664868462636)) (node (node (lf 16443154611) (lf 1098976173398310920) (lf 16443154611) (lf 16443154611)) (node (lf 64327403610195) (lf 9076843028238220197958) (lf 64327403610195) (lf 64327403610195)) (lf 66528440393785) (lf 8855392031758801862734))) (node (node (node (lf 97316511015053) (lf 1157536164438687758) (lf 97316511015053) (lf 97316511015053)) (node (lf 8523341879) (lf 9002920912068589207564) (lf 8523341879) (lf 8523341879)) (lf 138003407855819) (lf 3490077)) (node (node (lf 1302671) (lf 1157533969039278148) (lf 1302671) (lf 1302671)) (node (lf 44535120437257) (lf 9224443971639603740686) (lf 44535120437257) (lf 44535120437257)) (lf 133056612303042) (lf 9372026932528314974224)) (node (node (lf 131403519221903) (lf 747674506507681800) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967751) (lf 7748524321546269409330) (lf 131405666967751) (lf 131405666967751)) (lf 1153054011731607728) (lf 7527172400960118521908)) (node (node (lf 12416639143) (lf 945866977925742600) (lf 12416639143) (lf 12416639143)) (node (lf 117112149942421) (lf 9224416987425234813010) (lf 117112149942421) (lf 117112149942421)) (lf 69277555056698) (lf 9298239996915272777818)))) (node (node (node (node (lf 9597722763) (lf 107756703195144) (lf 9597722763) (lf 9597722763)) (node (lf 12416622761) (lf 7231763265011608305676) (lf 12416622761) (lf 12416622761)) (lf 119311441748167) (lf 1153060609606975676)) (node (node (lf 12282224793) (lf 1107974028952256532) (lf 12282224793) (lf 12282224793)) (node (lf 1548473) (lf 7305658328797149446158) (lf 1548473) (lf 1548473)) (lf 16980353237) (lf 3490127)) (node (node (lf 15302295724) (lf 1157536168196784198) (lf 15302295724) (lf 15302295724)) (node (lf 5235114059) (lf 7748524305053594992660) (lf 5235114059) (lf 5235114059)) (lf 1117024664621449416) (lf 7600959370658021179432)) (node (node (lf 16174686383) (lf 1107963581577674760) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 8781560013969997512772) (lf 7583965201) (lf 7583965201)) (lf 68177573347380) (lf 9298122885732774887482))) (node (node (node (lf 112711552868493) (lf 1157506477490077708) (lf 112711552868493) (lf 112711552868493)) (node (lf 138001528610995) (lf 7231871351402665394188) (lf 138001528610995) (lf 138001528610995)) (lf 8120901657) (lf 9445881521099733975230)) (node (node (lf 12550660253) (lf 1044926381672955942) (lf 12550660253) (lf 12550660253)) (node (lf 46734412161093) (lf 7453367389375915655182) (lf 46734412161093) (lf 46734412161093)) (lf 17114587351) (lf 3408249)) (node (node (lf 15637749927) (lf 1157552661139882058) (lf 15637749927) (lf 15637749927)) (node (lf 5167996941) (lf 9002812839971183280166) (lf 5167996941) (lf 5167996941)) (lf 8322121772) (lf 8855220876281263800364)) (node (node (lf 1089973376620331187) (lf 909818389160312840) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 6040502355) (lf 8560199086184591867974) (lf 6040502355) (lf 6040502355)) (lf 65978684325942) (lf 9298239987019668127816))) (node (node (node (lf 783713206245908618) (lf 1157559254048997388) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12685058221) (lf 9002893890470824935436) (lf 12685058221) (lf 12685058221)) (lf 67626072694859) (lf 3547567)) (node (node (lf 10478164998020239958028) (lf 909824992068845618) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 47284235075655) (lf 8781559984283183562766) (lf 47284235075655) (lf 47284235075655)) (lf 1777873) (lf 1144026468625399884)) (node (node (lf 103365905588364) (lf 1157562558757945448) (lf 103365905588364) (lf 103365905588364)) (node (lf 44535523139599) (lf 8781695105466144456742) (lf 44535523139599) (lf 44535523139599)) (lf 1080995317913600174) (lf 9372080991117006307372)) (node (node (lf 134702591025301) (lf 945863679390810120) (lf 134702591025301) (lf 134702591025301)) (node (lf 46734814781461) (lf 9224444002425929318470) (lf 46734814781461) (lf 46734814781461)) (lf 113643749955257345633878072) (lf 9372062995410194464846))) (node (node (node (lf 936845490254913678) (lf 1098966829294845966) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12819325103) (lf 9002956940865608237068) (lf 12819325103) (lf 12819325103)) (lf 9224371956933029675210) (lf 3522847)) (node (node (lf 270367) (lf 1157536168062566468) (lf 270367) (lf 270367)) (node (lf 99135164195684672269221896) (lf 7231871355800711905300) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16443547845) (lf 8855401011470265925660)) (node (node (lf 131404458745999) (lf 909804095508938760) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532717255) (lf 9076689894855773044786) (lf 131405532717255) (lf 131405532717255)) (lf 16443662547) (lf 8855419039062914973748)) (node (node (lf 135801968418983) (lf 1126010965704917000) (lf 135801968418983) (lf 135801968418983)) (lf 134704738771093) (lf 140204578791611) (lf 9298276037806919712880))))) (node (node (node (node (node (lf 319497) (lf 141300800765985) (lf 319497) (lf 319497)) (node (lf 16577388711) (lf 1126015363751493640) (lf 16577388711) (lf 16577388711)) (lf 9003002018649834406084) (lf 9372081034554964132026)) (node (node (lf 46732801155093) (lf 747686058761961492) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114325175) (lf 9003083041655174840332) (lf 17114325175) (lf 17114325175)) (lf 6241869853) (lf 3506491)) (node (node (lf 1319069) (lf 1157552660737228868) (lf 1319069) (lf 1319069)) (node (lf 128107132035271) (lf 9076545763175022510100) (lf 128107132035271) (lf 128107132035271)) (lf 66528037642281) (lf 9372080982320913285148)) (node (node (lf 8781505959783715618958) (lf 1125976880843948040) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532684431) (lf 8781596032871411892274) (lf 131405532684431) (lf 131405532684431)) (lf 16846315731) (lf 8043708257722201391158))) (node (node (node (lf 1663115) (lf 115459526115336) (lf 1663115) (lf 1663115)) (node (lf 16711622809) (lf 8781289767206029213708) (lf 16711622809) (lf 16711622809)) (lf 14430134471) (lf 69827243729007)) (node (node (lf 14362591384) (lf 882796795087323174) (lf 14362591384) (lf 14362591384)) (node (lf 1515681) (lf 9002758783581515202574) (lf 1515681) (lf 1515681)) (lf 6376087639) (lf 3473755)) (node (node (lf 100617059377319) (lf 1044943972181000225) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410282221707) (lf 7748542319452104507412) (lf 120410282221707) (lf 120410282221707)) (lf 16846282987) (lf 8855364989270316662824)) (node (node (lf 16174686377) (lf 891794094777597960) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 8781596042767016542276) (lf 14027432137) (lf 14027432137)) (lf 9298276040563618382004) (lf 9298239979323086733370))) (node (node (node (lf 918828892453707914) (lf 1157536164304470028) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4094124061) (lf 9002758782482003574796) (lf 4094124061) (lf 4094124061)) (lf 14564368585) (lf 1056893)) (node (node (lf 14698143883) (lf 1098969576328445985) (lf 14698143883) (lf 14698143883)) (node (lf 117111747322053) (lf 9076680867865308987406) (lf 117111747322053) (lf 117111747322053)) (lf 778273) (lf 3416479)) (node (node (lf 3959808045) (lf 1044950573076250706) (lf 3959808045) (lf 3959808045)) (node (lf 112713566560397) (lf 9002893904764476096550) (lf 112713566560397) (lf 112713566560397)) (lf 69826438094895) (lf 7527172396562072010796)) (node (node (lf 64324987412501) (lf 1107976775717404680) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929206034056162730178) (lf 8560235114981610897478) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1144050661371822262) (lf 8855401037858544992332))) (node (node (node (lf 1187857) (lf 747686058359308302) (lf 1187857) (lf 1187857)) (node (lf 16980091037) (lf 8781541968785162420236) (lf 16980091037) (lf 16980091037)) (lf 138003542139083) (lf 3522833)) (node (node (lf 12684861581) (lf 1044932980890206258) (lf 12684861581) (lf 12684861581)) (node (lf 117661570228418) (lf 8781596013080202592270) (lf 117661570228418) (lf 117661570228418)) (lf 9445732885817342951584) (lf 7379409277394614468624)) (node (node (lf 7449468967) (lf 1157560360137310318) (lf 7449468967) (lf 7449468967)) (node (lf 52232104534031) (lf 7748515314347014651954) (lf 52232104534031) (lf 52232104534031)) (lf 7584161873) (lf 9150512897748741242926)) (node (node (lf 1499191) (lf 1126007667169984520) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 9002956974950468698186) (lf 119311307530437) (lf 119311307530437)) (lf 9445854496202495295672) (lf 8855419057754612645974)))) (node (node (node (node (lf 581671) (lf 141296773742600) (lf 581671) (lf 581671)) (node (lf 8120639541) (lf 1126027458379579400) (lf 8120639541) (lf 8120639541)) (lf 9003002017000365523092) (lf 8389615733)) (node (node (lf 117110136316053) (lf 891801246838079508) (lf 117110136316053) (lf 117110136316053)) (node (lf 516153) (lf 7305577264003856629774) (lf 516153) (lf 516153)) (lf 6241755165) (lf 3506497)) (node (node (lf 15369347241) (lf 1157559257807093828) (lf 15369347241) (lf 15369347241)) (node (lf 8560262142083443769540) (lf 8781451901190661357588) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 65978214719528) (lf 9298239963929923944478)) (node (node (lf 3288703017) (lf 882783596853706760) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125265038) (lf 8560181070686570725444) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 68727597867093) (lf 8043699252721969889338))) (node (node (node (lf 42334217805837) (lf 134151224066056) (lf 42334217805837) (lf 42334217805837)) (node (lf 8254906427) (lf 7305577262904345001996) (lf 8254906427) (lf 8254906427)) (lf 16577650887) (lf 115457138711704186097745982)) (node (node (lf 1253401) (lf 891803994342080550) (lf 1253401) (lf 1253401)) (node (lf 2105505) (lf 7305712371992677990414) (lf 2105505) (lf 2105505)) (lf 8523604047) (lf 3473761)) (node (node (lf 12215238823) (lf 1071965573770756166) (lf 12215238823) (lf 12215238823)) (node (lf 8634058123378647646346) (lf 8781596016378737475604) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8389533773) (lf 9298140890235679752232)) (node (node (lf 31889461510195) (lf 1071938082556772360) (lf 31889461510195) (lf 31889461510195)) (node (lf 14027399313) (lf 9076843027138708570180) (lf 14027399313) (lf 14027399313)) (lf 2023543) (lf 8855355999663247949896))) (node (node (node (lf 25840603766799) (lf 1044923633632083980) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094009373) (lf 8781451896792614846476) (lf 4094009373) (lf 4094009373)) (lf 14564270233) (lf 2105597)) (node (node (lf 119857371906186) (lf 1157560355305472038) (lf 119857371906186) (lf 119857371906186)) (node (lf 1026932878649893058) (lf 8560181040999756775438) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1827025) (lf 3383707)) (node (node (lf 475182) (lf 1071972168693039186) (lf 475182) (lf 475182)) (node (lf 990906280989769924) (lf 8781541983078813581350) (lf 990906280989769924) (lf 990906280989769924)) (lf 69276682272814) (lf 9371864818334892130348)) (node (node (lf 12685058227) (lf 909824986230177800) (lf 12685058227) (lf 12685058227)) (node (lf 1089990970954113218) (lf 9224317901636362715206) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 2039929) (lf 9372026965513663807564))) (node (node (node (lf 82209907429036952849072140) (lf 891801246435426318) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341807) (lf 7748542315054057996300) (lf 4228341807) (lf 4228341807)) (lf 14967070931) (lf 3391773)) (node (node (lf 1288081172622204942) (lf 891820483057057825) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 40136939708425) (lf 8781695092272004923406) (lf 40136939708425) (lf 40136939708425)) (lf 1990891) (lf 7600842263873569800208)) (node (node (lf 91277957943850287122137102) (lf 1157562559697469558) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929432590) (lf 9076680887656518287410) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507192074417) (lf 9298239972726016966702)) (node (node (lf 65424633258023) (lf 1098987168514752520) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206611) (lf 9224471026222716846154) (lf 134705007206611) (lf 134705007206611)) (lf 68727731871803) (lf 9372026971011221946454)))) (node (node (node (node (lf 40134926016521) (lf 97859890585608) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416639145) (lf 5460875833932270125068) (lf 12416639145) (lf 12416639145)) (lf 65427317907539) (lf 114852675792889672658288700)) (node (node (lf 116560313385109) (lf 1157552657516003348) (lf 116560313385109) (lf 116560313385109)) (node (lf 1564849) (lf 9224038647673139658766) (lf 1564849) (lf 1564849)) (lf 16980353243) (lf 3539273)) (node (node (lf 125356406571176) (lf 909835981346619425) (lf 125356406571176) (lf 125356406571176)) (node (lf 1663051) (lf 9076680871163843870740) (lf 1663051) (lf 1663051)) (lf 128108474212521) (lf 9297996775047603634216)) (node (node (lf 11879702701) (lf 1044913185854963720) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 9224263857341322543172) (lf 5436448841) (lf 5436448841)) (lf 68177774944340) (lf 8855392020763685584954))) (node (node (node (lf 95118293049483) (lf 141304022384648) (lf 95118293049483) (lf 95118293049483)) (node (lf 138001394393267) (lf 9002677717688710758412) (lf 138001394393267) (lf 138001394393267)) (lf 5973385289) (lf 140204578889919)) (node (node (lf 14563877013) (lf 945847192018108454) (lf 14563877013) (lf 14563877013)) (node (lf 1663171) (lf 8781451897892126474254) (lf 1663171) (lf 1663171)) (lf 17114587355) (lf 3457393)) (node (node (lf 57728185999369) (lf 1157560357452955718) (lf 57728185999369) (lf 57728185999369)) (node (lf 5167996997) (lf 7748434242956652068902) (lf 5167996997) (lf 5167996997)) (lf 8322416716) (lf 9372080988917983051816)) (node (node (lf 102816619602099) (lf 801731996492808200) (lf 102816619602099) (lf 102816619602099)) (node (lf 49483795300435) (lf 9224444001326417690692) (lf 49483795300435) (lf 49483795300435)) (lf 69277286588502) (lf 9150512912042392404040))) (node (node (node (lf 96217938927759) (lf 1157555955514064908) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685107373) (lf 7748515293456293724172) (lf 12685107373) (lf 12685107373)) (lf 67626206978131) (lf 3449251)) (node (node (lf 1286173) (lf 882803392157089842) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 9224263827654508593166) (lf 47834058006599) (lf 47834058006599)) (lf 1810641) (lf 1116999920441557020)) (node (node (lf 368653) (lf 1157555961688080488) (lf 368653) (lf 368653)) (node (lf 1695823) (lf 8560235097389424853030) (lf 1695823) (lf 1695823)) (lf 140203773255855) (lf 9298140892434703007788)) (node (node (lf 134702322573461) (lf 1107983372787269640) (lf 134702322573461) (lf 134702322573461)) (node (lf 51132995625029) (lf 9224416980828165046342) (lf 51132995625029) (lf 51132995625029)) (lf 66528440295513) (lf 9150666037728258162766))) (node (node (node (lf 114908697059469) (lf 945844441963970574) (lf 114908697059469) (lf 114908697059469)) (node (lf 8523341871) (lf 9076707888363561631756) (lf 8523341871) (lf 8523341871)) (lf 14698569931) (lf 3522845)) (node (node (lf 1564831) (lf 909834881834975265) (lf 1564831) (lf 1564831)) (node (lf 57730333745221) (lf 9076897040647423164430) (lf 57730333745221) (lf 57730333745221)) (lf 16443580645) (lf 9372080975723843518480)) (node (node (lf 105015105872015) (lf 801717702841434120) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858267791) (lf 8560181060790966075442) (lf 114912858267791) (lf 114912858267791)) (lf 1153054011328954544) (lf 8855355988668131672116)) (node (node (lf 105015642841255) (lf 1044946171204288520) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704470319253) (lf 9003083080138081812562) (lf 134704470319253) (lf 134704470319253)) (lf 68177976049722) (lf 9298276025712291807322)))) (node (node (node (node (lf 1155211) (lf 141300398063624) (lf 1155211) (lf 1155211)) (node (lf 12416622745) (lf 7305550241306580729868) (lf 12416622745) (lf 12416622745)) (lf 14564384979) (lf 9445872513900345000124)) (node (node (lf 14429708441) (lf 1157562553120800788) (lf 14429708441) (lf 14429708441)) (node (lf 1548465) (lf 7453232281387094294542) (lf 1548465) (lf 1548465)) (lf 14832803997) (lf 3391829)) (node (node (lf 1368103) (lf 945864778902454305) (lf 1368103) (lf 1368103)) (node (lf 6040420427) (lf 8560181044298291658772) (lf 6040420427) (lf 6040420427)) (lf 1117024664621449384) (lf 8043681228427855724584)) (node (node (lf 11879686313) (lf 1125977980355592200) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 9002920942854914785348) (lf 14027448525) (lf 14027448525)) (lf 136905641205941) (lf 9371909862027747311674))) (node (node (node (lf 112711552966797) (lf 1157516373094875148) (lf 112711552966797) (lf 112711552966797)) (node (lf 16845889723) (lf 7305658327697637818380) (lf 16845889723) (lf 16845889723)) (lf 14564384981) (lf 9445881521099197104318)) (node (node (lf 12550643851) (lf 1157552658723962918) (lf 12550643851) (lf 12550643851)) (node (lf 46184589230149) (lf 7748515294555805351950) (lf 46184589230149) (lf 46184589230149)) (lf 14967038111) (lf 3449251)) (node (node (lf 128104984289447) (lf 1157555959674814538) (lf 128104984289447) (lf 128104984289447)) (node (lf 5167947789) (lf 7305793449980110340134) (lf 5167947789) (lf 5167947789)) (lf 1957999) (lf 9297942734051098345516)) (node (node (lf 133053122248883) (lf 945847186716147720) (lf 133053122248883) (lf 133053122248883)) (node (lf 120410953392339) (lf 8781560015069509140550) (lf 120410953392339) (lf 120410953392339)) (lf 69277219209270) (lf 9372026963314640552008))) (node (node (node (lf 927828394321764490) (lf 1157560353560641548) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685058205) (lf 9224254819355742208012) (lf 12685058205) (lf 12685058205)) (lf 12765696389844770185298) (lf 3375377)) (node (node (lf 85837127663781805736230924) (lf 1157536166854606898) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118211393167559) (lf 9002920913168100835342) (lf 118211393167559) (lf 118211393167559)) (lf 2105561) (lf 1080977173353726030)) (node (node (lf 1433647) (lf 1099009158747635745) (lf 1433647) (lf 1433647)) (node (lf 52232104534087) (lf 9003056034351061729318) (lf 52232104534087) (lf 52232104534087)) (lf 1144046262788145326) (lf 7600959373956556062766)) (node (node (lf 12685058197) (lf 1044942872669356040) (lf 12685058197) (lf 12685058197)) (node (lf 64327135158293) (lf 9076897071433748742214) (lf 64327135158293) (lf 64327135158293)) (lf 136905775554793) (lf 9372081009808703979598))) (node (node (node (lf 936845490254913676) (lf 1157559254183215118) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819325087) (lf 9224317869750525509644) (lf 12819325087) (lf 12819325087)) (lf 1810525) (lf 3457327)) (node (node (lf 270365) (lf 945863679390810145) (lf 270365) (lf 270365)) (node (lf 99135754527527676485861384) (lf 7305658332095684329492) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 2007269) (lf 8855419025868775440412)) (node (node (lf 855780697969049742) (lf 945832893064773640) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 113813078204559) (lf 9224263847445717893170) (lf 113813078204559) (lf 113813078204559)) (lf 16443662515) (lf 9372026952319524274228)) (node (node (lf 16577388723) (lf 1044950569250865160) (lf 16577388723) (lf 16577388723)) (lf 134705007206597) (lf 140204578660539) (lf 9372063014101892137072))))))
set_option maxRecDepth 524288 in
private def p24767 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x124407f806b058e1b7401680dc80d71e34326865309c60ab41578cd100fe1bd402586550cde193c40082530922137c26c831100d600b4036c3550e9d01ae07f84df09b20abc15480df010202e42048411084e1dbc65880a88097193c3268653100203fc66886510ffe190c27184df09b20abc15686690d7a01ec3bf804b0df210f410980b301620204042807f0fc61bd400980150e6a1efc086875900da0c54035841080db0b1c672406b8b1a140c2ee404b99a2193432984e3055e0ab465a864d0ca2194c3ff81910fde10d4356867b0c9e200424880ff19a2190c025828f04161b6404e8711095a1324079806d00d6202a025c6bd0c9a194c32887ff03221fbc21a86ad0cf6193c400849101fe334432181cb19a6176c2da86d9013a1c4425684c9009603bc036880a83231934329807b0efe1a2c327880104a603fc66886510ffe190c27182af055a027c05087110db2082c139829100fe1bd40c981910e6a04343ac41cb89be0abc15480b880f7193432986510ffe19a467386f909be0abc15481cb010202e2025c6ad0cf6193c32686531002124407f8cd10ca21ffc32184e3055e0ab42da86d9013a1c4425684c901de012c035807b0de9072e32686510ca61ffc107864f10021644129849101fe072c34086570ce2036a673c20f01fe10f404180b099cb14d436e4ce38ca219340fe85850b8d3386602807c98df19443268c6e99bf194432783f319bb15f42d14cdb994e1b7266cc4f90a3931a6329864d09c631a42af4cd78fc602443bf4cd589f61472669c64f0c9a194c40086510ffe163c2c887e3011e1dfa668c6530c9a1b8442248c582d62312358c6b101b9333e36086b30cd92ffe6678cd105da22fe5ff88be99a322c40b38930999f24340b388a8999b009400140178a12005a665c6530c9a05ec2ad4cc7925624f41b089569943094c06f46958d2a331a331c5071941196632c86628cf31b3c33c4cc9818e000a663c8f5120e0bcc40f4785994a1e12662c0bb0149330e0f385be998302ec0534cbf8ca219342bc85c5197b104c1dc4cab8ca219346554cbb8ca2193c0f18cb989fe1692658c6510c9a0aa414d82090af232ae21785c499530b6c1614ca5856632923c2c6dd19621e1465c869509be138c1888caa8d2b1a5417c8ca8997332c43c284df09c60c4436e881f11ea241c1798caa8f0b137c27183110f0932ae329864f0c9a1f0429787be994f194c327864d194e32ac4004cb788ba0ef265ac07f0de932ce27f811a99630ab415182b503c613fc08e884502b932be48983371285005e00b8828995b193c32686511006194c40084e309be0c543e08505002a20a2655c5330eb9329e329864d194d32a6177892a8033194c32885250c9a1ffc37c87350f7e142c00c8828994f14bc29a8758994b101464e4ca3840e172a650c0131051327e114814c9047194432784df09b216942d3857d08111f3e27182af055a0124023801d00f91b76326874f0dba21123c6c4fb0ca6194409e851e8e9f0a8c156864d0ca61f3c32787d30a6205743a7478b8cde1b1c33446b78cb21ada34ac823103e0bb441445ad8d721a522d3c5ad09d6169a3c2c6530ca213dc28e46d98c9a194c3c5864f0f1a1b643c24c9d89fa0b4a3a1c02100051b66327864d0f1a194c3c585310e861b6415682a302ba00ec0014c9b804e000a3c2c52f0f091b1636386c499331944329851e992f162412081c2992b13ac0e14c9392720d844b4476f89fe15fc3b74c9180460352647c2410199323607a80ce98db194c328864d18da1562645c339063d32262138c84990f008c0014c8382a2052a243c487094e320a642c2b505cd320e35880de98d313443268c68817f02fc00146cd899218c436686aa84b3041c12c827b0561320627d811a98ff065c0ae4845803e000a191c2b3074212d463c870b09ce0c8c22382d28aef194c1d685769087210c42282b098fb134426982b098f7194c2bb4c79892612541694c7786460e2a63ac68b052131ce2b2854c98db13bc2e2470b874231b427347098e16014c02887088e171c2c027875e98e30acc1684c5d98ba0a42637c5790b8d31b6181838a98d70ad40014c6987160e3c294855a98cf14b427a4c6589e6000a631c01f0081318632e86b48d63132433786c70d59196e32d86b10991317e266838a98bb1a24366c6cf0d99316e22685e498b313e41684c57852e0a4c0ae4c55847a07dc629c5890385314628d85e6989f160427a4c4d8a020d3a625c63b0ab531260ec813b023530e61598c38988f07dc1584c458b1213d2621c6330b991a0e36786829883149c27a4c3f856a0b82318c6450c6130f6363866e9877191c325853898730fd41e64c3789921a8c36786aa986b13fc27a46998d9e1a62619c1e3023930c61ab8320985f0bcc4194c2d8af6168a615c5271853194c3268558984f0ccc1624c258b12308e28084f498430adc1a382d2983f0f6c1dd4c1d860a147260dc167029530661ed82c4982f003c48e4c15867a0c7a609c1ef036930460e381b2981f05440a64c0d803a0182605c333063d1dbe328864f03aa169239fc6530c9e1dbc39f4c09866e0c7a212c6510c9a10942e2476f8ca6193c29985350edd1cfe39f852f0e79301e1b0854c980b00740014c03884e0f3a600c167029d2ffe0b3895697fb138c26f82df061d) (q (ReplayFast.packedGroup 6 0xccc18e4247982e22d2109c2ed0581061e0ab885682db0cf442b40eb8e8a17b43ab40db867a2182062c5470a8a006205dc75f0f72150c3da40b18e121bca042c4b70c81020e25e843080e707e40e1827f014901be1cf8c7680d70e9c24a84e680a3192c2b5404f8b42127430f404b820e03aa01cc585079d00d626584cf06a500b622084bb0742139a00bc57d05720fdc1e640138026197400e802509c6136415682a3009500563298651060a3362009c64f0c9a194440186e300320abc27182ad00fa1bdc03980130f8200b4282887900d22114429401380e6004c00a800710d5005600280728027004c327864d0dc6005c00180730032138c15682af00fa1bdc1ce8103010200e401a86511006190c26f878d062a014416f87f1086a013c05d80c5013a031c38387ad0b961fec123801500d2121a027c5010f1a004c327864d0dc6005c001807309c60ab4157807d0dee00d4328880300321c4c0568207002a01a40278773024e1cdc08d81190a0e023c429803b05a501463c680390026193432784e3055a0abc03e86f7006a194440186e30fbe0b9c04f842f0e26014400ac87f10f2174444140138c9e19343718017000601cc27182ad055e01f437b80390df6005400987c10e6e01ac09e8cad01060b7c1268127198a01ba041ccc100df025406d809280d7193432784e3055a0abc03e86f70206005c0408651100610f410980b10cd61afc330866d0d661aec03980130e6e1b8c0018019073a065432184d105520a6c0a285030ad601ac29f806f030e1dcc126816d071a008441f40738072203c039878d00162052039c0351062193c32686511006006415682a91052141c2e88737106605142178ca280d700a4327864d0dc601aa016c6530ca2335200bc64f0c9a0abc27182ad002e01f437b40178c9e19343718845002d00ae2c18424802f193432782af0552137c05c86fb006a006426c82a301d60bfc383808501061f943c084110a0201cc015802d0eba1f4c08682c70e6e326400b40738576193c326865110060064405807300261f0439b80db858e0b4201cc64d0c9e138c15682af00fa1bdc26f829b00720c4c3c683e502fe31a201cc0db0c9a193c27182ad055e01f437b8651100600643e08505007221e4414806910a500e624785010071123e326864f09c6194c32884df06221f0466a869485ff20f4408806910c501ce21e839d032a040c282801500e60bfc33386930d2d01ae035800287cb138c26882ad05360e3c0c3824d8c9e19343ef80190ee61514327864d0fbe194c3b9855f00a621ea059c6bb0d661992037c195073a01ba01cc651049900d627184df091e00d418880db07c900d6327864d0ca2200c15782a90cd2137c05c86fb087a084c2c680350a06190c2ee86c10d6619b408080b3091e138c26c82ad054600e416380db01d601fc38386f719ce004c3c0873705a3043466d40db8c9e193406d40398c9e193437186430b1a00d428182af055219a426f80b90df6194440182d109fe136415187e505a6021438380eb0072000a32bc5790b89123e328803509fe0936329851c806b193c32682af0cd20a8c26c803501d6036e00f8656806b193432786690dc60abc27184df055a0aa401a80b9062a1bec3e08cad0d2a1bdc67083e4806b19343278669006a1f0400c864f0c9a194440185050dc60abc27184df055a0aa405c88290df6005437b8ce100fd00d6326864f01b61e0438386690ca2200c3718019055e138c26f82a901720c4c37d83e5049a1f3c08687370cc61bdc01a8002849b12b427f86690ca2193c32684d909a20b1c1a387e50b4602142bd8895113e224c23e845d0ff5036e327864d0e0e19a415784df0552036c05c86fa81b713fc328864f038a19a441185a7049a1934401820f01fe006421e8083112e14143e082c70fa6123c06d80b08ce3225c48383dd129119a632a86690f0a138c26c8671080a0d52338c6510c9e078c2d3466f89ee13d2334c78500761976327864d0caf1b8c0014017802e1f0232ac4ff186516d621380a6895b13f466f43e580d631aa168c101042610f40588ccf0bb909ce36586b30ce9072e27e84f483270ad427a41918c9e19342bd860481e70ad42be8c0281df197433e40df8032194432687ab0a0e1c6200cc64d0ca6334426c80190dc2138c64d83528033193432984e3055a0abc668807f0dea037c26c82a300321c0c07586e10f0a20c442e8069190e21fa06fc2a319a21364157864d0ca6006438180eb0c9e200432887ff0b1e164466b40db8f16036a036c50105a101ae27184d9055a0a8c013804b82ba0d4c66d40198ca61934025865500da1f8c27182ad055e334403f86f50cde137c15480ef010202e437c80830efe00640358315058e1b740168ca71016043400987348033193432982af0552137c04080b90df2020c3bf84e3055a334403f86f50f7e006406f810d00561d62077c64d0ca6193c4008253092201ee07f80da80db193432984e3055a0abc668807f0dea1a7c337864f1002124407f86510ffe13642c7843900f632841f2802d057601b203dc6530c9a137c15782a90102021403d40df8c9a194c27182ad055e334403f86f50c9e2004129849101fe137c15480df1016020400a807b81721be2035c64d0ca6138c15682af19a201fc37a804b0caa19bc327880104a6) (ReplayFast.packedGroup 6 0x325c59982b30a02321c3c9836315311a3619b833307721a341e88241167a1d5c599468d87720f443f4424b8a4e0ad43c2878904960c7c18e845306ae0b8c17487e30ba22cf4523858904821d143d0424b867a0cdc51d8c25147905be293879507720ef422c84550ee61fac18e83570fde06d40d9814d029e07b40f481c5049605440a9815f0cba05bc1b1835d115e22ac3f9867f8e6e0f54264416f90d221940b7867f0d191fce5a887f189fe04723f7c31d077a114c114822b045a1bd43f785d10b7a16dc0d686250b32183430347ef877a115422c84530fe20d8c1ac886910ca2a9c2bd87ee8fe30ef422a845908a622bc4558b51153a15ec1ae87ef8c12182c359860d0c4a07a429b85b70ad2175c34847eb87720f4419983370fbe007c3f48229036605340e28151023a011c27f850101c22d1c6088afc8fd30ef418c83370666114c3dd86f505ba0ba400682cd15351dce1de845508a60ee41e88527056a1e143c487df063a0d5c17182e90fc6174452381570f4205341248229045a1bd43b947e38b6e143431285630ab11dce2f488cb148e2a9c463815702961dcc0af81e90e751f7e199833d066e28f43cec50105a51e5620984190f3a2d3c3c2879514891e7e1ab8c848f3b10643cf879d0fa51f761da831e8fa72cd43c081c503aa074c5a88aff0ba21f3e1ef859a8f3f1e7c0d9814d038a05440ab84190f3a28fc3e0c11d0f7f13b4422479f8452149c20c879d0f3e2d442e887bb063e114c1da85970b3618340d686070c4a16e23ddc33d066e28fc3dccb3f0f6f0acc422479f8af613fc3cf8453076a182430687a1147e21141598b3f0f5b0cdc16247a182ae0cf429e479f863e0eec199833707a20b4c59f479d8a4e104c15a8789190a0b941ab82e906420c741da833d0f0a291c3ccc5d10b2e14bc2864795867a32143b5c35706391d9e5ae876b16721d9c3c0c589048207023b3c1d503a62d7c58183df0ece0ee23b5c78116ba1d9c1dc83bd08b222f445d85e9036a07b40f4814d0366054c0aa876b0e6e16dc36a862e8f270b7418e82e90f170ccc167478196ba1d9c1de845304521e045a686f5001a2a8a3c0cb5d0f161e040a54767882610645a68c85070e1d9c551478f8b2a06ca3c5c1570f0a290a3c4c57b18691e1e00f80e101a51e1615a88448f03057c3b3871d15451dfe19e831c8ee7052c0b08c750d8a185c29e476b838a0f442e7859316be15ec27f85a88ecf00144e0475f866e0b02395c2410d9f325c0f386b28d8f18942db46b9992e2cea35ac5270e5615842298c308d6716fc1de862508a6182a357c4530e891a4e3288c5081bb03fc06e40d981fe0362317c6450c5d176e32485da8c2f191c30b46778d2619da354c6b30d511a76359869c8d371ae434d467f8d7219fa352c6c70d491a1636386848d471b3c35144c98d6a1322356c6af09911aae35684c88d1f1aac26442918d1e0a42346c68d05211d761598c0481e303f407840ed81fa03b2038c10300e101be25a806e810b1934042404f8c9e013a3acc65118b500e615c80388eaf0acc64e474f856631e23a4c2b318b101fe085807e80f3042c03c407d821601f2167c2b3059d0cb615b832c8aeb194c2ba42cd85660b32169c2b305a50f2e15c83ca87930ae41e443c785720f1a165c2b305950b9615a82e485c70ad417143cd85720f321e7c2b9079d0cc615b83308173042405c432b856e0caa197c2b7065d188e32786228bcf19442f346418c9a19022f2c6510bc9178e32885e28bc319442f0463f8c9a18fa31ec64d0c79188632786208c3b193c30e461b8c9e186a170c2b50aba0b842b182e90a191d1630686088e7b158c1ab855c8d230a442648c610d211cee2df83bd0c4a114c39546898d120a4239bc2910d261a4239ac0f500bd1cc6398873388a61bd2398c3210e5b0d5c32e472b8a4e181c30685390e53158c2ad42e7856a0b9a393c5110e3f158c2ae42e7870e0b9a38ec3870cbb008c32e471988ba0c820c4c5651699060e0c1829703111b6632786d90f1217ac3c34713801220b2388c33711e91c1e00488148e07003443a46fb8c02114c19046f98032194c32787950bda1f6237bc931126e24ac49c86f30c4e006237ac0f519210b2627184df05920c3a157c2af09c60ab403e46f38aca24c2365c5d10b79198e32986630d96142c28387b48d97194c32887d70a121eda35ec6bd12cd198e32986510cc51afe49c86bf12dd19f6328867c8d771b2c35d89308cfb19f439685050e3d1b8e329864f0eca14c43b446e182ca2312365c36906d6247235fc41912a91af6498841912a11aee1b1893e8d3f194432680190ff2141c39846978ca6193c00c87f50bda1e82345c45307791a0630785f68177194c32680ba8bbb193c32685dd090e1e7c2f5879c8bbb193c32685dd0f3119f632986510f761fcc285872a8cf71f743b385430fad19d60af814e8cdb0d5c0af855e891f194c328864f091d19ae07a80ac8cd3079c0da46678c9e19343b587690ccb17ac19046638e4e1ca4282871c8cc3189c2a7465d81ea019230fc96b12a612b448945dd8fd217b43f5456b8452053a247c7fd0e66142c3de44878be217bc009443d8c9e1b743c985eb0f1d109600788d087cb1cf42a0873a85ff19343a984e3062e13641a986530e921d4439d854302d90b462988792849b))) (q (ReplayFast.packedGroup 6 0xc0420283ff01cd064628081510bc204c408c40e7856a0c5c0a680e7190e0e32073c3570642114c114857b0982130c30280d10c321e1402540d982c2149c06c8b0302be052c0a7815704521a6429387990ba20544581817b02f2318407381910dae0cdc18f84530f82000427684f301a61824251811d04be188a3e0c89f001a211451447998b7a2cec0f3813102591b5e5c9800d158906460a8852709fe1e2400081db023a04640f081310dae0c7c229819101a6041c42646d782a20ccc19b853310861444022869502160ac2073c1510a4e2c0c0bd817918c20c5c07346998a4e2c0c0af814f029605ec46886490ba2175c2ec8767045205540ab81530d321b5c19b831f063a116422a87851006294442c8a29045a327236bc767107d1a663b382b502aa055c0a981510a4e140427a81190b1204c42f0831f063a116422a835705c60ba43c2851114a221642b3822d0d2117861998533059e0ba428844178a020ccc3ce82cf07a20ba43cc40d998c21f7420b84150832104c293869910a2036418f831d076a0d5c38f815102ae178452982bf05f225ea2f0c5e10ba2166c0e287c08bc32e4c15f82f913dd03662d7833d06760cdc19a8a53172623d447888f311de13242e88c35108a19dc5b180d907be21e206cc4ed14a62c4406c8c4901c2178436b48518832149c159850110a20c7c18e83b506ae211438f815102ae047453481c5112f17442cd4879838e166a428c50105660ccc19e879d059e0f441748799113d1a66630852703b61a6418f831d08a60d5c614884d02120414053484d847219c234cc52703b6072c630833b066e0cd447a88f111e623bc11c868f0ce2276434c8453064200141b747dd8826149c3b382e5190a0ba41ab838706420c741da833d066e1e643ee883f8f0a29723eec2b5108a28a4002889682c305843ee8bd1083221345fd83b907b62eb4280883e909b10642d7857b1099213e14182b0909b13fc1dc83d1107e2eb41ee8b3103c6312404b85a908a2179241fc2b30f260d8c6438aee8fbb058415a8c8715de0014504473b80461ad607a805c8ba70cdc60c40e781ce0d9e1e883b886bb08dc0e0416186ce05842e9836718c2149c18b873b02a22c0c1dc817902f60f44073835d063a0cdc5c7800d15810d761ae83db0d6a2e3a1aecbd306c62bc2073c2b30a020b4c0368119074e04ec03e831309be135427083530562007c073804082c3106420a84171252249c1ec884f05661edc18f8c8714ca115418e8acf02ae0d740a5853b0d5a058435b80508ba7149c0e5836707b2174a35ac363158108e611c8c308ce315ec293860b0c1218ec30c82b083b7076c09d8cb28ba7149c3c48001039613fc63083b30e76054458183b9077a195408c811d02be05e42298671027607840a782b10452041406a43d988322e3c42787dc86cf0d9c1ec85d302ae1ad21ecc413190a21e43b5436798661d9c15a8c9902a6055c0aa836703ce07b40f4812f18d205ec1dc83bd07a20f541ec8459107e0c743c28851109a289464ec35d0d2120fe199879d107d3266619873a98f3071c0d84c778a020472634c785150530d664b878103e607dc0e782b0986308fc158484f867a0cdc53287b7171d175622880968ba70ad43c2884e8b77077c08e436782aa055c0a9876718c2149c61882e30aee1e142ae855910a22134541817b0c4a06d4512822d0b76174c2ea8c3506ba0d9c348845506760c7a61ac31d06420cec19a84590d2130c60ab83870f0a30c2427c853109e30d45264879867a21e2630c17318b704e40954c59869a0b4a628c1c5022930d62938589192e1e040f981f709ea073c08882b102e604aa619c413190a0e1c1ab8785063a0cf4618ca25000a2602612c33707b60afa60bc1c5036530461dc81b107a207142d44c038062014c18e4b3b8b6e143c31285630a662ce63b58558960704bc09581e70b7e18942b0855b12a70e8c46348d18b7a079c09681310a26143c174853311971dac17144c78b7e16f432282710bb208cc34186850d121b44263862e918f069c63d46b5829a052c114815f0d69231619b88bd87ba0b1235ac6b5025e22ee3128cc28e5316e428786250e51227e4228a68912f072c4c1473b829a052c114815f0e7622560f3812e91270cdc3eec7dd05891e7e19084130f3d220e229860890f31e143fd8a4c90d305ec0954863870e0b8a39ec14b063a14ec0af873c90bb0994311483f867a0cdc4228a58907b0f7c1dc4833825e208e0af814a902b079c0a7815f025d2046174880f86ae0b8a38fc14b0a76057c38f480b87ba0ee2401c58903f6070a400c33706391ffe5b487fb83f6325a3f9c2b30005072e159857b03951fbe0d9814d038a1e523b3c527056a1e220b7c16f0ecd1fae12b815c8f2b054408e46b987b60ee22b4c56902a614ea0b7c79502de1fac59d86b90f02079c0ea85bd0ba22d823f5c16f0f2a0ef422983b907a21fbc3c28b4f0fd60c741ab83630fc62a923f7ca450fbe055c18e814b06ae1f8c552805300611f4e32d86d28ee70ba4171472b8b121caa346c2e900d9092e29381b50b7e08a431286070ab218342b1853682df1e540b7824b0fa61a3418f831d08a60d5c1b187e315321dcc64b85d10fd3079c2de47e38cba1bd40af856a8ee72a64553875783aa1e02346c7d3066e1a342e885bd03ce) (q (ReplayFast.packedGroup 6 0x17441ab82e10ac2104c36344358a02348419982cf1a5215741c38ae5082e2ba220dc7670a4e106c696833710020d5c1718c850aba158417484130ac6189415f85b7160614dc2c78b5a88371d9c29382d50bd21404690833306760b3c694855d0ab60d5c31283211a6e04bc58181e7094e16e421a841b0d421a9422f4d3796b6105c5ab4d2d96822e946738ba89a4b34b400d8d249a6b0be43af4d33823a07040a88c9e9a630474697c21d0289006e00d81609a5b0364692cd2502dd34ae293838705c632142ae8441075a0c52694c5010aee069c0d181189a4b0594692884d02be34a4561869901ce0ef418e845306ae1f8a694c2b50e3a3364693c845143934960b2815f1a360ad464380071331348e577841715e5346e2938d1b1a43140418e873d06ae0544171855d0232347e0d385769a3b149c0b28cd90e7a286c0a38c129a370cf43b382b5000621140118a29082e289268cc7bb0e5a0c7268bc2b3190d345627d87870472050c0ec811a9a270f4422983ba9a2300144dd4d0f908a28fa686c33d066e342e51e8c05153534261f187ac8063055c0184d07948e28f41ed82bf1a0b0ee4681c2e908260b92680c31d0a661532668ccd11a02052a315c33705aa1594634850f05d210ec171890906ae18ac2a44d018a66333c2a64cff86ae151c67ecc85082616fa3b9c5d70ee6143267dc3d10f5933e62138cb099ef0dd45fd4cf58c12180c143808484b7182c300825b0c4533ce130862299e3086c2f1430786ea0c1c1714cef86ae0dd416f8321062a114c22383c699db0bbc3af4ceb85da1d7a660c4f9060a33041714ce9990a0b941ab82e9063a14cc2864ce78ba21ca6095812f0262079c3944ce583ce06c2670c62503ce16e266ac58719a9302e2298c0a99bf08a46094cd98a4e055c19e873c99af0cdc18f845319ab0f341e882c499a7109c1724cd1863a333e1ab8c8887e30fc41e6471f86ae1c7a662c00f1719330e00489be88db118c23684e699830d5c12682ce996b2d040b28abe9963161c1e74cad83ea04b2653c1c50361328e120878691a317444684c99829605340af8229025e079c2df86250a8e150c64c8320994304c463448bb863e052c0a6853d08a6057c114860d025e22ec3024c9d8a4e072a64cc4530c0a183429c4c698aca144209fc173027e04aa619c0cf020e03a4273466f8af619ba618c639071530461e883ba980715942a5831f029e14dc3128453045218343024bfb86020b8a5d6c30505c52cc629b854b0c0f183431286058c0e13bc3024a098046197437a80f508e601741d2838888d3108437a846909cd24b60b5814a92530e7c167492788b20d9419049098aca058c2d6815302aa0bf619d82fc8b5b05a4316854a82c715940a6814b0a7214ec1378163091a092417ec3350d221ab42ec85ad0a1a143c09b82fc91d30d8416e489f863a151429d48998e5a200236ac5890da9224e0f881eb0d211cc63988aba8d371a6c3564879860a0b9239bc80106422cfc229800d0e6d216618c83bc8fd30ccc3e9c3d105a51d2627c8749059e10fc24d84e68f33110c2f146858d0a31d23a2c00513711cde37a8a9a8dab0acc27c84f48da3182c30480d30c9a041c25184e6898f055c19e874504eb114c18f41038bd2131c13a85d10ad206b4081427597b2084c5d941ad82aa16f42db81e70c8a09d4317812f025a1b4436a815f02621a140a7850f046614c40f481ad0e6e16644af4103829614ec081815f0a0a1fa409744c78bd215ec27f85690f32054432a811d023207140ea813107720f4442c84c7072610dc3e985cf0a0a168c30685368fa716f42db864504ea1f4c31744c78a22144c32585cf0bae1764263485991320f744844855866e2e441de831905ba0bcc4f0482b8832224c5c847c186660c643ce83d1076d1a360b082b301b2006c42a86d7063e116422a868d0a021f040a88119026221642e88bd9001228423e0c53b0206141428488588d1b17a42bd868c8e8b053429e82290e891a362b4850105661e640a8811d023207140ea813110b2173c32485d90772175c1e8868d098f055428885670f82053c263826d0d2224b4004882a90b30acc28982e906cf0d9c0364855883221146438a6715a2055c19e8c030295213619b883f863a200e1ab87dd85c609ae174875e8037006c34c82b501ce0c7c18e845908aa0d5c17182e904d6040c0ab88d10ba22114543426b8bd2006c34c80e7063a0d5c1718c85063e115422c85690af613fc3cc815102ae055446886490bae176427f82e90882076c08e811903c204c409c8511062a159c27184e505621e1413588550d211a662098c8506ae0c74073c33d066e1e1452d401b8036039c36b831f063a116422a835705c60ba4081815711a2174434c41038ad230ec0a5814d0a7614f40af826f0ace092409581310a2604062e885d70bb2257c348401b81ce17a42bd86d703b614042d7831f063a15a422c845506ae1e64171815102aa23441748759023a046432485d70bb207140ea81310a22159c3e0814f098e09b434881030202006c41544c79822131a3e0c15f028e04bc0f385bf035e09dc47486908f3315a40a5814d02be04bc0f385bd0b9e304429e8249098d1b5e19983670f39039e2098c8506ae0c7419e841701ce1a663c28a8681cf104c6428357063a064417283330f3a) (ReplayFast.packedGroup 6 0x5441ab87c1023230a418f813d0282114c04188a1167a28ec68a883d15f5020e09e82b308320b5429385af0772092c1e881e700da0c3428c85590012020c335898a84ef058413b86831a0e34cc42880071a7727642e989ee90a3052c0a884fb10a134ce29384fb056a13d42c487670296054408c8131024a001c0f789d50ba6272a683c5270daa330427d814b02a20464098894f18a3001c4e648d782960544428c65510a2231431787570262253c58548518c5e047409881d5024a07bc5b1468390a209dc0b08d070d06052c0a78cd904521a2418f845300161bd438e47cf87b61672350cb8f14a62e4c2e88787022a2c440e287ce8d13054419b85350a662e3c5c985d10a1e16640988c508d07058413b88511a0e17a40a5814f19b2054c0aa8229001634cc098812503ce07c40f781eb0d420c741ab82e304660ba462986830582235c46986888d430cdc29986a105c60ba4629851116d134ce0aa81510a4e34cc18e831f06ae114c22c8c8508261a1c27581188d0f08a42f4860b0c12189430685bf0a6e07c40f7839504660dbc34e86869a67054466c8527066e14d43508c8508261cac6288d331a7307bc0d84d3396da2da4698c5d10b31341e2bd84ff0ece18bc098814b029e04940a8822903ce07bc32a81c3161623145b1494f83de0492428c27702c2341c29381cb0566140427a8589129e04c40a5812503de2ddc5bd88511a5b174459d4d298a0234a40d382cf1a570ea463d4d07929e047c6838d258332346e280814b02a234c2683c00b1a35253e280862f9906046213bc52702c20c5c06c84fb0c5e253c13b813f027a1e341aec179025a349408d811906ba073412e858918fe0ac427a84db09ca041c08580011a0d34963c6813d09f619bc000811b0232076c12e8c7f0562136c27281070216341e1a780428f77055c0a5427784ee1eec59f814f063e3364462822908a631f651f878715fd09de15a884d19b209da4a7c62f09f616bc4a78cc1027e04f43c68179025a046c08c825d042a31f41588109020a13845f8c431014d18be170894f0c5e34445f8494f9982253a4a5c33d066e29223efc3db16090d9e19e833714790d7608d8119042a09740f282b10212136c08384e1080e0252183c589039e0d72122c7df1a0d036606c816e82c30584122830706ce057c1708b59001e2f221b3c15f06ce003c170894b168233b44df494b85c20acc66c894a86cf057c1708ae7169505860af830705c209141b38161001e0b84690c009138505860af8b4f02ca058468ccd1715a130c6653811a88d30754699436782be0c1c170824506ce11a4007800d19b2149c0af8c5d06ae30a42ae856f0cba286454d8867066e231418f8c311515317640088c7801226e2234c245060e0d9c0af846917e23364463871c9863114c68a4bf185c2346454e446982be0b840b28d1086cf149c27d815f056611a420c879306ae1f042ae873d02a2046428c836688d333640af82e1129e05941598d1708d1253e6888d1715390c1e122815f060e253c5f885271862003c65a8c5d0e4f2c0c09581310e4e34764008cdf80122772618cbc718622e325f8cbf1179233ac5d34c37986e117a393c35705ae1c9a65acba519da27fa651cae519d62afa62ecb4119d62d5a618cd3513d52fde00389d0970f12143484ae7800e27aa4a7c2b3048a0c1c4a78bc9108a321c53d8ae7067a0d8c18e494f99b21d24159815f10aa253c007894a929f149c15987290f1217444228a7c929721145204855908a29e23a4c2b3108a298a183c749060e057c4a5810302de0594007816197222264568410382c2215418e831f08b21154081494d97222314590494b8e920c1c4154749860e1a340b781650d1a05bc159800f190e2b42183c30701b205bc0b2815f0e92003c463c94b0a4e1cac44c88c69297106444c873104821064463c73119be2d8a3a4ccd9060e03640b78165001e1c7650f8abb066e231418f8a8f08a6328c3c38cdf155d0c1e06c830702dd1b1e0f381ef192e2ad22fdc3330f3a0f4415983b9083211a64228a1e860f345c2808527056613d42c4815f062e0c1c1678333063a347439e8357069605442ae88c702310c1e2938d290aba156c1d08c30848b057c12282e1060e11a44a6895116b2059457385fb109a2e9a2fdcbad10f20c141bb83850e9111a6660852702be11a40b2884d0e3a2afa234c2e109f62d0419b88010e7a0d5c0a8855d05c6146408c430782be09141708307198211a40b285fa8d4b0e8c17145fb9982039c18e831f06ae114c17182e90ebe1f8c5614469909a2d12183c15f05c23304317816509f60b8415a852709ea3304317830719b221342c485270d4232142b08c290826189431c85fb0b7e07bc46a846915591a8615a83871a4d18be15a876719b209dc19b88451a0d0b8609e812a84ef211451e42459a4a0b841228b59000e2802122cd2505c2253c5f8894b02be04ac0978131027204ec13b8337048a2e9a13bc15f025e079c09581310bd20c7c18e856909520d5c1718c8505d2104c28988bb0b7e17640aa8277094b317431742458a0225444a7894b129a0ccc19d8335082e06443ce82cf17ee053422383ff05d20c0413784e70a26144425285d90bae06343488245045631f40fb8b8685c3057c29387670836047c0b284351a5632d45728ae91002)))) (q (q (ReplayFast.packedGroup 6 0x29941f8c47919f10eb600d813f19b211fa0b0c01b02c20fc21bac795029905860b0836f866e0c7c0f5c45319a905860b0816503d507c60078aba83d704fc66c836e82c305840af85270b0e07ac19b8801063e0d5c229856119620f34312841307a22c0c2db82bf0ba20ba417682e316a107ae15c81f100060c1c09f816119b2057c29381eb06ea31840958729027631542e88843003a2b121baca3d003a2a6a0f5c1f1027e05840af8527001a07ac1d68ce7172507ae15c85270b0e13d409f8375168e17440f582290c9107ae0f58ce1192907c609f8cd903e20dbc69a810302de25c231cc2b91a150dbe081816f143907c60af813f02c207c466c852706de20041b1816f14d2339c51f436f99b20dba1d6c00d167d0dbe0b7800d14a507c666c813f0a4e161c1ba8671066e200439e831f06ae05442298c290ac2157464282e303e218e420e8577075a045414f82a505560dba338c16f147919260a6842719d11786081816f143111a627f846887e3006c2f083f08c5f067c0ae45e182ca33642ccc10302de289221acccf10010fc600d85870a4e04fc0af816107e2336415c84f5086a04ac0978b030222104c2cc81470bc2070465884530bfe0c841ab85608bc3079c2f08337063e114c65845e1836a2da22ccc73d066e11fe0b78a58886b2d0c5a68a4310020d8c1ab8aa30aba30341d8807518f50fc61ba8b4316be0cdc40083570ac2157464282e30c4a158c20982e90a6e16dc2c782be86eb04ac58181f1082633bc172436f89ce0fc40f241f18aba347c17141eb8a4e161c2b0855b0c16180c1ba846318f60a7c311416f857221120b0c52705721e2209fc5270b0e0ae461141038572321a073c1ef156a1d74526408384ba065c158401b8106006c0b0814b1402039c0048bc881cf055c3c28a7a8107006c0b0808301ce13ec0a5814f02a208a408c8131024a001c0f381ef18a62742073c08300360584073814b029e054c0aa8229020604c4092800b001e079c0f881ef03d604fc19b8801063e0b041ab84a905d20e4c171836f123e248c34e82908207006c073808302c2053c114814b02a2149c08c8115020613ac27f81c5198a0cdc18f84530c1218340b78d3106bb003c5e5416f801e2f1a09fcc5316cd040e3b3815502a605442938119022a13ac186862502060cdc400831f06ae114c2548c8505c6182420982e90c1a098431185b70b7e0afc29b847f0c92082c0f381f103de314c21c839511c21a42081cba51752174467484130b6d039e07381310106047c00d81610016003c0a781250452079c0f7810318a62dd2081c5270ece349421a40e78a0204640a8816e8107149c00d83170106039c27d8103027e04f43c6835d05c1106e51883e314f9040e5a0880106ae26fc3af82e905de0b8c5a540e78106149c00d816101ce04c40a58103083616642f088011a6a27ac393836302f6328a2f0c599171a1c9c68e836302f62afa2ccccb5178d106e3b382d70ce22ea469a8a0285af21345d2410396ae2d0419b880106ae040c1098b4a8207149c3b38c8516b6104c69640e78106006c0b0814b029e054411485270232045427584ff038a039c630812b025a05ec0bc81e7042a040c186862505ae16e42e88ba915d22f2c1b18800861b182c301849719e50b5e312855719f9040e5d2894712920cdc158831f04c2220a073cb5716b62d042e883370b321abc18f40838a02006c0b080831982052c66c81510e92046409e8cc28107006c0b0816f02ae020c3a48501001a054408c8d290262055c29381cb05ae039c2f0831d06ae15740bd8ae90206265216bc50102a204640988b5716b634dc2e8831d16760b5c2894083829e08a428081510232047410e8d2902ae0acc2938767083633dc27a81990b12346c041817b00fa0c340f282a30542098412f862f14f229f4338c8d10ba2104c674462f99ee0124199834d063e0c7422983570c0a321417186390882139a186c1df108a092e4258849056105be0b0814a81cf0acc42a40838a4e05e4625401b82c2020c0b7801b001e052c0a781570452092c15a80e7029605540ab815302a2046408e800b026204940f7830d0c5e0cdc40082c505820c7c1ed83d307ae0e4c22c895f12c6224a317ca5b180a2b0a186c1d503c62dac4628b0e81cf05bc00d814b02ae003c0a782290496055427484eb0d32039c18f831d08a61164005868682df140400d800f0016052c0a78d1902a2055c11481190262253c09281e718a61e14527401b803613ec186816f0296054408c813d168a33b44e1416f803605bc15a8359027a052c0ab884514890d6627d862e861b13ec660816f0296054408c813d1a4105be27d892f12622d3c09e82e10232046c096819704ba0854427401b803605ba081c5d105e6144a00dc68d003620ac08142778ba2144a125cb91129a299c19b82750f0d020e13b800f010503662bd85a10c11020e13b816101b2020c16a85270296053c66c815102a60554114824b027a050c0a0873706ae0d7c1ac8c290452106427d8527023a071418686710cfe1624367467f936e33b45994671877208b40d881e9077a114c22a8671114e228c33f8b468ce323141ed8a47160a232468a430d8a4e15ec3378001077a114c30586710c72139427086d0849713ec08c40838a4e1b540e584fb0832052c0068cd90f26) (q (ReplayFast.packedGroup 6 0xf1c0ab82b5003606340af82f70255091644f814a83db00244bc41478312006c493818d02c6091413784c702a2054c0aa8119023a04c40e281b1036607b411481471a020d8417d831f1806114c37a8ace85f70cdc29988f3171e23bc4ec8c6905f60bf2137c01b09fe131c1378d0106c21a2460183d9171e1ae45e944c7803606340a5814d1932057c44f822908320cdc39842458312006c0c68163056a09141e3815102ae09bc08c8d0102620d5c17182e918d2321c3c28a24878f0ad400d818d029632640af889f082604ac19b82e502620ba46348c871581091600d853f0b5e13a4275824504de053c680822906ae321420983bd0d66114c0f3860b025e12f4145864084df057c0a3826e848b006c27584e9098e0ad40c6814b113e0cdc6438d268313062400d818d02c609140b3814b02a2055c6808361078e1c7401184150232235c0988689024a300c0f38c9716ed10562768002878f006c0b3814b1a020d5c0a7822902ae05440c682b5078e13a42758c8508261054345860a882b104c29f85af0c4a12f4320854b0b7e0a2c2b2865d0d8d091600d8245082a0d8459a8b3f0f02074c4628afe882b200459982410e6d091600d818d05aa0ad43438245082a05440ab83c782320bde09885670005091600d818d056a09120c4c01b02c60f1c0c481671a72052c4a781c502a204c408a41898036249c2cc868d02621a641b0835b169a2cfc45588af03121054634850f066e14dc2d6815302aa0bdc2ec8b87063d1a664938c5d0d391a360c6853f062e04640a8814b029a057c44f8229066e282454d45998036063427484eb09da131c34383611a1d0f1e00d81630d1a04c42cc82b505aa006c493818d0d321a7420a815102ae04740e281b3028e000c686801f18060f1a20ac927029630ec44f83370632228c5a183bd082a242234ec801063a228c4538b430aca31a4287843b12111a6615a84ff0d0e0d5c64282e308260ba41dc8c6916860f6c5af468d80361a340b38d39029607140a881148d1b0ad400d818d02c61a3408c81510296343444f468d856a006c0c68163048b13a427584ff098e1a1c1ab8c8508260ee41e8884504891a1e686831c8d072abc3ab8ad28cff303c08c467185d20b92324c0f902ee01922fdc0a508bf111405c416382c6006c159845f000516660b3894e88bf0634280801f0046117c0a88157023204f450c800712e1117e0a5815f02ce227c170833d1431058e22f801b031a1404159800302c605440ab81190262159e00f8023078e286c2b2850f0eae174451441638566000c0b1801a88bf0acc22f800288d3185c3628c7488bf006c22f81638296059c0b1445f803e06340ab8291078f008c5124163803e006c0a5889f067a30ec0c682bb00460f1c5118a25143220e416a8162878f0cf401185fb14450a4628081510322047460181c5028e06ca0b1c01b124e058c20a8c98831b0da40b5813f9a02052a080c13d0259006e0808503027e006c1d985e905220634005810302de289a148c2910a060ecc2f4818d0c910a4627d813d05c204b41488118831b055c19e831d031a0c7a1d6c51b0b510e560ab814c831b12a40a5853d0a7612140c6839508be014435b86a685230a0c0cb8103030906b627d82b9175a21e418284bb00da0b3c1f6839f06a61d741c64101835a0402137c669025d07ae0e981c0835b0cdc18f81eb0035040609f801b057204040a7814d02be05440ab81ad04de242c4868b6b14b60eb40018b45003a0594561426f82be0f1c09f801b0b0e1404148811d02320c7c0e2821d08a611a4097858704de0f3412a81b707ea0fcc0f24469879a0f441f9889716c22a1c0b2875d15e506b60a68157035a05bc52d41ad829a05442808c17023904061e3813f0036161c11481ad02022dac23481c103862ecc0e281e70ba216f42cd8413082f0f441e54101878e0a4418f84530a0208a409f801b0202052c0a8811d04df161c1e68cb107da0fcc2098cf30c0a18942db85bf0ba2079c0e18b8882030c7418f84a908a615a4114813f0036051c1378c3b0a7a14ec30684850492159c30286250b0e0f3465883f3082604042db4291878e04fc00d8333067a064420b879d02960fcc0af8a8712ca25845c483ad0eba2d840b28d22835b04fc00d81ad08f2040c0b78cb11586296c2098157067a052c45d8165168906b609f801b0a0216642b4831d063e114c25482910ce2052c0ab85870bd205bc1e68cb107e6104c54385d1035919c618f8453028e22ec2098cb0852315a4116822b04520ecc148815102ae051c08c8131129e19260b78a448523114c2f48c3b0a7a1834242860508be189435186a90d86185c2e885b903de07a446082908b330ccc19e84170f3a0fcc0b78a86875b04ac097813b07590f1e1e3813f003616640a543c7827e006c1e3814d0b33055c0b78a80878f051c1e343ad82720eb21e3c13f003611e4081816f19622bbc540841302ca0cf445d8b5c875b0c1c623413f8036161c15c8527027e058627d84f4827f058400d83ad029e08a42938587027e0cdc18f84530c161824312860d0a6e161c65883cd08260f442db8505057d04fe15c85270f1208a466c813f0b32174423c85870c161824312860d0b6e165c20983d1078d16660b78a5c88ff11e465843ad80360eb44008cd908fe0d8c2cc447f82de) (ReplayFast.packedGroup 6 0xe6400c85eb0bd20ba432984d909a203bc061847d0d2e0b3c05e8caf0e1a18a407840c3805e0e6400c85eb0ca603f405e80c30e1a09e407840fd866600bc3078399003217ac2f685e905d2194c328864f0d2e0b3c65785b10f360f1435085a30f2e0af448740ef8d821b4c00c85e909b213442d785db051e083c318853f01de11f415c858318cd03be329867d0eaa04343be402f873200642f486530ca2193c32184d909a21ff421d868d08fa1fd424384ab0f4e14dc29c8397090600bc38080bd01de1c3a017c0ff049e00bc35840ef81fa09e407880ef09911a664a08337121d1a361cc82e90a6e14e4669850303221a521ccc3990d8614142b285310c1e14bc34685ed0bd61b3c2f482a305361a643b782428d3317a432884e309b213443c88699069e12b423e468d8bd2138c26c84d105460a6c36e834f0d9e1dbc256824308fa1a32367c5ad12c91b0e1cc85050bd20ba4328864f09c6136426886c30aca14cc3e8834f0d8e1b3c23e87f708ba19d44a846cf87a2138c26c864f0ca21f441a784ad0b2e259433ac6530c9a0c7418f8357090e19d42af46c38aca14f41998337059e24342d6c5ad08b7194c326814b0cda0c821ccc6b7100e14141cc85e905d21944326864309c6136426886cf0a621844309860f0a5e1b0c4a0875b0dba12b43638353127611f41e88029007e1fe4382845b01ba0ee461e84330d551b3e28285e905d2194432784d909a21b1c1e88597128212b423e87f7090e0b3c199853d02a204743b781c50366237a363c2b300d91b0e2f5860f128212b449d8c1118e11ade47e86b385f22092354c231029d1a9e327864d0df51a8e179882c8d43136426883bf08f91a7e65f89548d3b17444a040df8d3a037c243869e8d3b194c328864f0d3a121c2f587a70f52141c38b469d8c9e1a5c34c85070e5e17b438a46998ca2193c3fb85ed0f451a36328864d0ff2121c3d545b78ba216da344c427079d1a1e15b80028d0b0ccc16046838256233a33dc4df09b20efc203463987b60eda315c487029d189636286aa8bc31b5c18e45d785f6237a2dfcd030a250d961b286530ca2193433d45ad890e05322ccc94907b625622b3c42f1909151e21782e48a872574313895a898f08c460940638146018a22ac36906c221c21f2c16b02ce21aa17ec6530c9a0bf21ecc00f11690f1e18982ce86cf114c114860481770c4c05d40cb8196000a1b2c0c50ca61944326876d0a821dc21acc93d123a0bb447e433592722454176895c85fb0bf41f2874085fb0314329864d0ea2150c3a940bb8ca6193405d80c50ec215043b142fb846206d217bc92b001220a216bc58903d509be131815c835b06742ba4183830606140cc812c8267088c05c41258aca14ea073c0e7003606340308133024a059c09f836102062aea092cb3f06c2049409f413381ce018400d8cd1024b06340b38125113e055c31c4125867a18e2073c0610b0e006c099813f06c20da407385010296053c0a881570452046409885e1024a253c00381e703862732073c01b00c214fc18b81ad003604cc09f83690a0201842c3814b029e05440ab8229023204c4137812503ce070c0738191180509be099801b0296055c09f83690bc20182136c58708f20f32119cb51041700244e2413380c2006c0b581670266227c0ab85e0831317442874133867a1782030c061026605a609e82e102be0d620b1c06500be066c03f4133803604cc0b1880106ae0d840b487dd15cd05a63ee8b4a82c704cc0b18b41028f001c4ee4133803606340b18133066e2004462831f06ae0d842298147109a052c0ab814f045231f43f1871c828f04cc19b801b063e114c400836106ae23140c6806102be059c44f80c502ae200c4568a9d147e2bfc60680751a2904ce00d81630266052c6808361028e055659f8153800e27620a3c01b0266052c680835702c63214209801b029634041ad814f045205540a9892710b20c7c22984551662192c2a085bf0b6e079c136820b192e0ee421c8691114607bc4694133803606340b1815f02ce2a6c396813318ba2cfa099c31d0f0a0d9a030c163003601840998169066e20041b08147180606220a3c80106c2062469a814713d5062616b8bc682d304cc00d816300c22e9448188ff0aca05a42a68c0306ae0d841b289090ee62e320b4c8ff120605a45c683611a3905a60af812f0256079c0988cff0c560c72099c01b02c601840c48133066e20041b0816918062f1a099cba5168204cc2b28167180d062600d816300c20b5415a8133066e05a4601814b02ae21520b4c16716ae34d44df4133974a240c47f8b410aca059c2a68c0306ca24242eb850f026627720a3ccff02be2252030c18902c6051c00d818d0466131c0308d0106c205a46018b7707b22b3c395802309e2000a0b4c33705ed018611984c702aa055c0a98151003606340af816904de0c7418f835706c203142a3845300c2225400d818d0b7e16e41ec85d111321a0a030cb63157623c43ab82410046018461a81a50d4109be19b826f06c20bde5b187570d1109be29989270a92191419a8337067604ac097813103ce0bec20c88e90b7a10ec3ff80090bb220743484233803617a41e3815302aa09bc0a78d0104520d5c642841310b20c7c60184531662192c2a085bf0b6e079c136820b192e08cc472868484df))) (q (ReplayFast.packedGroup 6 0x15e42bd857d0afe10c412181af0ab2156c1ab815f063a0c840a785330a6a121c35f87ec835f1364268847d0a06138c1c486f701fa15941b088e90df21afa07ec4d109be10c40d740bb81ce194c32684e309be136426882a3053603f427785790af615f42bf843108fa090c0a5815f0ab60e2405d81af8d7a17744b440fd81be039c07e82b9095a13d427184d10296057c0d783890176335c48641af8ca6193429385ad0abe083c3b540fd8ca2193c2d183d101be039c329864d01fa16b40a5814d08b6057c11484530abe18141ab8939063a0b7410781af0d7d03f6328864f0b460f4406f80e709c613441c480bb12a2053411480fd121a091e19b82be81fb194432785a307a2193415984f50a5a0aec1dd40bb8a06138c26f814b02be02ea078c10d0e35037e073891d01be250c078835701fa091c49f86530c9a157c00788b5001a05ec43a424781ce1944327856518d2006428681310b6617440078941116a16940968121838a06c40fd88de81fb194c32684ef0ab224fc2b2850d0032174431389410af6251206fc0f106ae247407386530c9a136426882a3053603f427785810b0a160c2ac8945048611f449f8ca101bd03f6328864d0b8e003c10388b481e3247407385030ca61944327864d09c6137c26880fd071224fc2b280190f6a1f5c36f87d9061e048407884ef048e250c2e2841305b909e60af81670731091e2d882dc81e313d40e580f0824324fc4a2852d0c4e183c27a89430af2250207ec91d0e0603f44a2800f116a05ec09781e703f6175a07ec52719960f62073c6530c9a138c268802f01ce03f4293855b0ab2057c1ab838b19960cd412340fd805e02f427184d10712048407380fd06ca057c32986510c9e15943fe8c030a6a052a090c02f0d4624c207ec91d05e62092073c279005f0ba401780e701fa232c4a240fd86660b3c10740e785d2039c329864d0a4e156c172841318520d5c0af8121066a0bc449d40e78242039c4a883c505d20b8c1ab82e5082620042f0890c81cf02f41748565101e039c639850f02be04c4095816701fa233a1e2c2e9017a24fc407856518e6143c0af816702620e6609588b48243161c1e180bd05d20e64073801b127d039e2b2880f05ca31cc287841302be04c42de812b024222d440080e68733161c1e1802b073215944b343c3856a31021ccc2b50b0e00ac05e82e90a1e13d4098852712ce203c639815f02ce1a0a1b3c6e110f50d660af83358c9e19340a7836706410bc6327864d029e0d9c1de42bb88a6181207ec581195502f607e82e905c60d5c15a80bd08a600bc27184d1066a057c15d838d0aaa13d417889450ece03c62c080f085e3193c32682f10ad61812178c2e905e10cd607e82e905c6138c268833505760e3219ac0fd05d20b8c1ab802f0ca619342ad8527128a0bc641b82f9063a1e2c48a42bb81fa0a3e15a8c8680b7138c268855500b60e3207ec2790c9a193c05e845301fa160430085270ca2171c30282290a060ba427184d9040e0a3c3db8353059d0a3e5ff814e84f300bc49c82f3106d06be256869e81fb141400c802f05d2140c07e833512de31c42e885b107a225b425683b912a903f605e84530a0a0064327864d0c0a08a40d7857b0b1203f42e885b3036a23aa0d7c64f017a114c32686050452141400c86510c0203f42e885b304f224d42d281c50ede06bc46d42798a4e03f417982f10a0a176405e843b05d2140c13c82cf0d2909e600c84ab0c860ccc13c8807127e14dc2b4853b0c5a1214128869084f30c741b0882c81fb30bc49b40bd8a0a00bc174850301fa14dc19982cf041e02f4190835705c61a5205ec50305d20ccc16786530c9e1fd41ac88fd057a1f841728413077e02f449d40fd85d203f41998535059e1adc127c33702960c8422d80c51219083e4a28337122903f618f802f128a141417484e309b203f41a78c7107a2083c4a084ad077624ea107c3d10ca219342c685d10b22250c2c085c70b8a104c10783b71275083e329864f0c9a0aa415183bf07ea18143be81b703c903f601789450a0a0ba428186530ca2193c3e482cf06b223f41728413017a24ec2c3802b077e168c078c69d128502f6328864f076e18e41e88c2d128100be17486530ca2193c27184d909a217a41cc8019005e17ac30780bd01e203f41a787c908fa083c18f8cdd1281083e32984e309b20d3c26887c908fa0064328864d07a20f0c35085c50f8e16c4162891281fb31c410780fd07a20aec256824f08260edc18f893a849f006432986510c9a1f9c2d886570776187a107c5e909b2134423e84ad01fb0c7c4a040f18ca6194427184d90f960d4c077c7b7069d02f6017860f073200642f685e905d2194c3288333017a1e9416782a30536090c3b78698817b0ba41cc8333005e0b3c00c80bd095e03bc00c866511f903be28182e906660b3c19b833f06b2030e3c28846817b0ba4199802f059e03bc21d83970c22190c35580bd187a030a077c805066e201a061c4d90bd213441748399003200bc2f586110c26030c23e860f0a06194432780ef066e0d644a0857d0b461a8417240ef89b2134423e80190ca61944327864d11fa243c19e857d0b46037435085c50dfa16c465740c38666194c37f82cf01ba0cfc19e88fc817b00bc308843b0c860e5c34786790cb6142c29a83330c1e) (q (ReplayFast.packedGroup 6 0x55c0614251803216041e142118f1a06ba107c0230e6906be45a8007104902ee217820880330b4405d80190c9a13a4329855b02be052c0ab87bf108d02ee3df80ba81d714cc07540bb835e02ec27c864d09d2194c00c855906ae0cf415d8852835f193427486531672006205dc2ad05520a8c14d833d066e210a00cc01909be02ec28b84e30a020c520c7c1fb014902ee16880bb127e0064098850109f623f449e85650d6614420a4c4e309a20ab414d838d030a0bf205dc4fb09fe006416884e309b2140462681110176255c4ac8907066e083c36e8251031e052205dc0190222138c16884d9189a043c28082110176243419b825104f214140d742798ca2193c3e885310e9502ee10880190222138c16884d9189a140427684d1055a0aa4151829b0aca02ec171838d04a20cdc19e8c051085094632986510c9e1f343e585910eed084627182d109b2313428089650ca6243c4188565066e0be43d741498422150a089cccf0641006616884fb09fe14040898019127a15940a4893d128223f432986510c9e138c26f84d90ffa123c2e8830f128600ac49d840707b61f820a4c2d10a0223f427184d9189a13fc4a084fb127a159412884eb09d2193c32685350c1e2514301822904f20522128c6530ca20f643e587210b1e142c15f401989c60b4426c8c4d09f613fc280811309d613a432986510c9e193400c8959120e0cdc36e820f031e256c313895d0c0208443e687cb081216c433d87c68423193432784eb09d2180422985410635083e16884fb198e0c720c7c4eb0c9a19442e284130a0213ec48384ff005625242cc83b8803313fc28082d10ca6194432784d909a2159400c8337121e02ec10787fd0ba232bc015818f120a245423e845d0fe9083e19b850109fe243c16884eb09d2193c32685350c1e083c3008453049d063e326864f09d213ac30084530ca217140158413077a241200cc5650032138c16884d9189a13ec27f850109d6194c328864d0c86137c1ec87cb0e42084428587af061e0d9440484250f8a10e4244818f12d6176c2e286c117fa1f0c257835b0cb5063e10886270c5a0494128818f08d1109648783d1057d0d9632986510f96137c26c85d10812163c203802b057e244a089c2d109d613a4328864f0c9a138c26c893f06ca255c08989670b8a140427f8c4d121a259419b83d90c1e25a430086030cf608a420485310299102632986510f96163c3e243d98ca6194432787cd0e4a141c3e843c5803e038402341138a020d944ab82d1127e194c328864f09c61364486834f066e13fc4b285d10fa21c8c3e585310a121d2c15f81130b2a1de20d7c1af0e8d0d9627c890d0ca6194429282e905a21d7c49f435981c2026217fc16b029d0bc60138477065d0b462768c9a859314cc1684187862a0b9207ec0270d0d02ee29f84e309b2134418b83890176061c1b08c4d0a021c4407e41878a7e0c5c05d84e309a20e242b285030ca6194432787d90fae163c2c887d50ef60b24088866281e30ab4151815d05fe1b8c0ab816b10ad014e15682a302ba0da40c386e900a61ce206fc50309c6137c06f80f101760bc41b283590c9a194c2ac85270abe057c1e2800d018a22121e2c64d0ca61564293855f02be05ec062842486cb03c406f850306ae093427184df078d0bc6078850309c6137c178835986660f1a178c0bb01be194c32682f10ab2149c33a893885e31dac06f42bb8ca6193419e82bb10c2149c1ac855a857706442d640c58c560c7a05dc4e309a20e2405d80f101be039c281865309be0c4c1678333018a0aec38940c58ca6193c37989310f7a03143da40fd8ca6193c37989310f9a1f0c062c60f018a300c64940bb8a06138c26f8313017603c406f878b01fa24d215dc56506c21ed207ec6530c9a0c741ab836112ca19d42ac852712d903c606f80bb01ce140c329865109c6137c26c834f061e03f420980f1121e0cdc3d786dd0f6215942d8896512d61dac63640f189c613641a784df0a060c3c07882bb0c9e19341278453029a08a42438605041d03f607384e309b20d3c26f8503061e02ec06f80fd05e203c419b88f506ca0aee329864f05750d96127831905b903c632986510c9e1ebc3d987b1035e1644283874701e21dd2178c4df09c6140c18782ad0546243c19b81af0e8e05bc0ae40fd89be138c281830f055a0a8c07e8935121e0cdc36d81af001a1d1c43f8c0502b903f626f84e30a060c3c07e8925184a23d207ec2dd01fa1d7c48240fd8ca2193c1de83b906321ecc2c787b08177039c28186530c9e138c26f84d9017603f4256834f061e06bc15dc5330a6a1ef20d7c6530c9e1ebc29887b281fb194432780e701be02ec0d785a307a203f46378207197e249400788b881fb039c06f80bb035e194432785a30ede03f2148c419077103f60d783d10a06194c32784e309be1344178838901fa0aec2b282910fb21ed429a830f058e1f0a15dc9510d7a0ee2148c4df09b20d8446d82911976102207ec4d909a20a8c14d847d04860aec37b836101f90bc6329864d09b21344151829b05e20d5c2af8c2902be149c23e8243029e0d942438675073314cc34b436592aa1afc1dc42f18576149c35342bb89a2137c21886530c9e0a8c14d8243063a14cc29a83210fda1e9c24386be835f194c327864d09be1344151829b09de) (ReplayFast.packedGroup 6 0x161c65882bf07990fae1f5841f079116ce29483308b630c1427c85208b5b04f429040bb854e041414c8109014a02ec05345a38c6615622ccc413014d16460828109040e02922c7c10b020a0dfc02f4577820a04242da45698c1e14f22aac2530c2d150e0db80a48a6b17f431f4533843a08540964499804603d437a80cd0932012a298c2a5053a08540ae811480a306541ce80508a2f085c0cc8127028914460058d108a17111c21f82e48a1305640ad80de88d30a1c25e85c30c81013e130804e85bf00941bf832c80db0ad416f8469059e126c0364507990a15742af852704a114162bb86a518f5140e29483830659139e100812e80f3318403c44e3825a0a0c10a801289bf140408d44d98c3a188c26584970c82182a255c4ab09b20da41b58b7289b32e041b18b7889a3125c31044ad874a01fa255cab7155e0d84558448f827a086c0964489889a11240364487850e18f2242c559033b15840ce8c7a88db12cc0788441087e01b2234c02d097601b421f80f088b70b8c642806b896601aa22ac33905811146307859c8887189430b443d88ba0eea21dc4a1009510e624f804a884b047410e811888130be416043e582f604ba1eccb7705de2da21e1c49b01e10ede21780a88733171c2e684430bcd0d9e260863e86cb0bbc160435b844602921a2c4b509760f3a19ac26501bd01ae220806a86470d1418180f08637085c187c19f04ae037a17ec3e305850bde09e8522831f0414084818e85a3090c06642c98b160f2a15fc43f057712ec07842b18c661712157c55b0ac2254c09542ad88ea0cba154c589038106f60ea81bc854716240df429b804a14ac197427988861792135c4290b060f2a12cc2250d25094625e82870b8618f2127c451044e02e2125c441089e02a211cc4510bcd084624a849b0799020e0238043034201f2009c013010506e60098c32835f004c236416d802608e2035c01300d500b6009802c8293004c191412180260962089c0130e1503c600984e681bf004c15840db88f60cc2061c2b7190d02f6229868080a70f8c2ce402f856e1d0a009c0fd0025006611881b2802b0dfc198401381be138c26c80130f0a0d4a009c0530026037c00a80c30f0a036a00ac053002600bc00c8015017900be029802f002a004c02982e9017b0b0448a401580a6004c06f801502ae1e14430401580a6004c06f801512ba030c329864d0a7615944b4814b0cda0c7200cc05300260064329865105d202f428e895c80a7037c15a80030046037c061801900a630ac1e1825106ae161c3c2877f0186018442f4053855a0a6c0c280df01860a8c3c282af02ba014c19e873f02da05ac41d40eb87be0eea017c01301be006432986510a3a1ec4017895c81cf104c41e40c588f2033a029c2ad0546057427184d105360e340c28053107621ec0ab814880a7138c26c83530186014c078405b8262144a009c0130f1a016c00980c30032194c328826b0a39016e00980df002a207c00388a880270314243814d01d6004c06284e309b20d4c00c8113055a0a8c0ae82a90232051466d82ad0546057400c811d01860c6427184d906a6121c22985e901be0ad4328864f053617ac0908243036e06e40738003025e13d402d87da8243194c32782c90f4d039e15682a302ba006408e85e901be0ad414d8243036e06e40018ce3025e13d4073805b0b661b62089c2ad0546057424384530bd20064328864f05520a6c36e843d0bd6090c1ec87d10e9a051408e8ce3036e039c2d9878281d71e1406f40c5818617a406f84d909a20314089847c818b030c18f80c5018600ac12782290731031606280eb045200aa075c2ad018a0ccc09082a302ba193c34b80eb19b50486062816f00320ccc3e980c3055a0aa4151829b067a04843db824a8243030c06f879f076d00ae0a685350bed004e06f801902420d5c6428413002600ac0d7833305a60f4410883b71291084664480de835f004c062c31f018500ae00980c31812241a009c0df02420d5c17180c309c6137c18c845d129200ac18a85e90ca6193425689590c1e004c2a189570abe057c062412181860c74190833d08ba214c0b7894881bf194c0d7815f0c9a084408f801901be0aec45f855f06ae030c0908279063906be00c80df035e0aec4ae8211023e030c27184d1055a0a6c15f83890302331c33342bf8186006406f82bb035e257409082790ce90aee15d81218422047c06186530c9a138c26882ad05360e2c0bf855f024106be06186530c9a06bc61585270ab6057c1ab8334835f06bc108811f09c61344156829b0712060432e41af8422030c27184d1071630ac090c2bf023e0ab414d817f0ca6193c09081af0ed10afe06184550d7621ea15dc0190ca6194427184df0a3a345c188427981860cdc19e89070eba214a108c2110032037c17b42118f1a1c1c45841af863a14bc3b2412187ca0d9a073c15710bd030e00c81af0186037c09040c3818624fc108893d0032039c0d7827911be31a4098812d03ce30c213cc2790ede250213cc0c3127e084449e85650032039c0d78c690a1a04c42e8812d1286079c671811b194e237a061c1af018604863c6893c8187194c32680c30ab6149c4a2801901ce13bc0d7812f03ce04ac09885130242250c67185d6824300640f381af0ca2193c2e8894102421692061c15f0296))))) (q (q (q (ReplayFast.packedGroup 6 0xa64121847d0c590316082810705420a6406282d08e131384269810502120ad415c80a5014e081c21846018b021802376c827000a21da373c00710190606002800b10250156085810500a902c61c1818080ab1c2405886ed00aa1b9a058c10b020a02c22dac4e109a6041427281b888030fec62c85b501e10fee1fd840101e11ace1128489833e051211cc48904720c1435984de8f2704ec096433589be047409c83348eef12242f2449d89f61272310c5ab025e0a2406f427f8b1609fc3bb449d893a320230ec4df093b0c3c08e44638c3a188c231849d0aa111262f2827908920f2a2d5c12d033204ba25ec61d09a20fbc31040858c82021425e866c8aff04f4640407f834a01fa154c10d021e16aa11bc2370551030606080028947140408c431b8946188a0eac57f03aa0c6a137c19f04dd1e460d081a502291e3605180d08097097c02543ef87de1dba355c2150d551e2e0b88c5a8f0705e4273477d8afe0702208c4110aa3162c1e642bb8d220aea0d6c3a30aa206b23bdc42903fe02b23bcc77916822d1c1ef8afc8ef31de43ef8b008ef30f8c1ee8b5a8eef0a140e147758b1606fa3b9c58503851dc60fd812886370c6c0e0476f8afa0f3215dc43f05751806293860080d701ac63845d58baa16a23b6c24304fe033a035c2d300d60f321e1cc71059e10fc1e1476b83c632ca3b4c37f01b51d961ee86e8894317f425083548c730adc31c4725856e1c9238bc2b70e2d0ab629582ac88db11b43ce46958b061a52381c0270e05036e01380da86e714a41b947638212041c04a88868ec303840664505856a30120d3c1a70a091d6e19c8a6c8eaf001c4f4475586aa0caa337c2b70a5619ba3a9c37f05c50afe01282be8ea3106440542bd86c20ee447482bd06391d36004899c8e970cc42fc85588e93106435c47038a561c0a06dc52b01b5138e41a84e28e8f046c08e813b0a111d0e1018177025d1d0622e8c088a47148c0d3857489c7138c507473f8c4e17ca39ec1a500f91ce6003898c8e6f002c4ca4735800a2812146c28d0c811cc609e81188e5f11743cf8cb68e5b117460f472b800a2722394c2310d491c9e1e885cf0b511c8e2bc87228c530f74314468586fe0b8c64282e908260ef4229868506551c962958c4e8e47177c2d447218bbe171238ec58918811c6e0058ad88ca704742d486530b491c5e2958c4489c70b8409e811b09c6046238ac5330025141e1c3817b0a0e0f921bec52906f918e629586388e27002c569471180162b2a387c4eb085e17221b3c28b0aae0d9a386c3db081d1c2e0058ade8e0f09540f24705990a0d5c4004385902231a21bbc38506ee03c21b4c36906411c0e23d832e8b1f0cfc0ab812484cb099430143b38766018215fc58f057d179e1ee8d050bc10afe16f837f057d086e10d85e68e0300244ed46ff801a2af237ec4fb09fe2fb237dc2d905811be617789f68def13fc2808ba88c1718cc30546f382be1eea374c33f05891b8e1ee86e199520ee236fc1a318f51b761ee83db146d1b6e19f82128db30cfc50b46d7801e330a36ac00713c51b4e006800f15351b4631e82ae8d9f183c3e746c389d21212360c2ed13a51afe004898e8d7b081c09642fd85de0bf235dc3e3058906762748633033a168a35bc3db07ba2c8a26cc4d919e906a60708094808b068c0d480448d6708842f3417382e604a2208c43f08211ac600489948d5709ec06f434986860d22353c27b0d451076275841d0a160f2a352c81503690aee19885fd05750d6e0fa835b02591a8e13e812e8d43132c26684108d3f135c26e84108c0318cc300469d95aa1744567469987960f3c24984108c7f0a2c31f461b892e186a34bc2ef05da265a34ac1fd037d1a4e0fd81be8a2b14542e4468d801e1a32210c41d05c90c26184842105c91a46249849b065d1a3e00389948d1b001c4c8437380420dcc1a1832c8d0f107c1e5468385da09da22dc0091315103e65e840e857f116c19842ad88ea0ab415f83308ce3124c078440f8ce20b0a206c40f09aa103212dc02109d613a412d832e86930d24078467d833601021bec37d05c63214196806b0661096e1a4825a837b13fc0de41b9803e06e2236c2b308d90c6e27f831a80db1404036432386020c8a298c2170a6119ee2938c4e8aab12442aa45db89fe176a33ac4fd080a31c2336c58b079d144600685108b47149c2d145bd804216f2156c52b05590bde27d82f68ccf160462142b18b020ac22ffc58b03d5177614085fe8b1f00942c74259851a177211cc44d04b1089e113823889130acc2444665889e04ca331c58b0385196e28082ce86eb162c0e041bd8afe07540de822906e9195e17c82c28ca7099424e86208ca313fc0f081168c9f081c097464d832e05fa321c1990506049c0bf45ff8bfe12dc31f46398b0e13d2318c58308520f3a2d9c3830b6518b6082810701a1170e22e831e807316140e185c3007118ae2178207015518a665e8c848c4b08d40e041878c22061a047c21f011e187e22580b88c2705ac2a643ff834201fa1fcc3f907fe03c2308c2e5074232122fec32f073e0cc22f5c50107ea0b4a2f4c3d1013117861ee82c28bbb131431e446d892a1b1c1d3846c8bb707542bf85aa8baf13bc1e745bd868e0caa12dc52b04b50c6e13d811d063632ca2dac30318e10afe1cf85870422) (q (ReplayFast.packedGroup 6 0x168c24285711a55172e11181448b6b0b3c638839f061d01b617182e5073e01b20c9c52b0af6064a2d9c2e5014e02dc18a45b189ce080414480a48517157414585588b330cfc160459185da16422cac6db12fd164617c89ea805708c401542ad89d611dc15683ce812b030404a42ad89d613a423b8027055a0f322bbc475079911861e584610059155e33682ad0aa1152e31985270ab51506149829f0309065e63f819705260612145c28b0c7912be1f6879c88db13e460e85b1044a02ce3cc887880a30144059846c80ab01540de44a5874e03c201ec3ab007909c632582710a8217b425784a488db0e742364543825e0a2429980a5015a11140e980b88a37095413e80de870f047408d81bb0d460522173c1b3077616542fb4063870e018c1734509825604b426f84a3066b0a0c19a450387ce03c2272c1570f4217bc0a6407f874a01fa270c0f50149136e4e582ed13990f661ec84d393961b044e643d987b20db617982f916c509ce139807a86330e4418c836c893b03d4066446d832a01c220ec29f054a0792200c3f500d50ffe15c8583040e10a40568cc9079d08666428611096a03c2083c4b509260f9c10c80f1020e24a204dc0a7015a112c04d43fb81ea029a064c77b0852039c064866c861332243448427061212d4308846501e10d9e103842f190a0b94097812d07f6061c28d808706ce172a1fdc4cd089a021c2e585570c7d0fe62b2854a87e71604293860a87870e7c18582ce86fb12ec167839f06450dde2be83f300d50d4663281c280d701ac1e5434986e6119c07841d5838606fc353825501bd03ee2758689084e03ea02ac05503a901ae02a806a866b015438a432380aa0f0a187c05507f50b4602a83348577015420042ad80aa0aea155c0550d550a9e02a861c8543015424e429980aa188213ac0550e8d086602a83768373015415641b780aa0d220d7c05506f9063e02a83f883030154284416d80aa11b2036c05500d9052602a830e82270154191401380aa004a085c055035d042602a816c805b0154016410780aa0522082c055022503c602a80f081bf015406f40fb80aa321425a86110796107433840e783fe1dca062c0250b6500f601e83fe8177008c07d81628163029c04dc219017102260128502810f16042e44055816206e4044808709c2042c082810709ca136c02a80bb031e23742da881911aa2104067802306a20ce4436809b00d20c5447382f90de102ee08281070112033c05881b9011218b415381050556042400080bb014a06dc08e811509f6051202ac0b103720224316810502120acc2808119023a015409e8543017702c4044808709a6042c27282ab053223742da88a101762064643884107162364436817f06c6059403486ee80ab02c40dc8501023a046415980890c5a021c08282a10532042405281b7048623744738c870c8621b4062864f11da206402a88d90aee0ecc47140c5810e228405d87a6816302240828107004e033a044c10b020a0aac14c8089031e03140588089031e039c0c0886681cf002c37340c58112063c2698105020e136c062847d191e325c01181ff0f2a039c45b83b31199039e005887707662202062c0c50aee1e7c00780c58112063c2bb88ad031e1e92044c089010e23740dc80870216041c6318841067a09d2044c47708f60b42043c089010e15dc0628005104103160d5886f00460312058c02500be02c402e409b89f61cc2044c08900461ea2044c0870572000a043c0870112026c2c887a28113021c2cc80e70136041408480a5040e003c04487628b33021c2cc809b0b22003c464409b810e0b5404d4599810e0b5404d81ab05a213fc2c880870f46041408480a70826164427284db0d16000400f80270cf60d4c2cc808905a5166600788a511860af4459409b89c2134c082810917e1021e04386ed020a04242cc868a810f026c315888f010e1bb40d584e109a6041408482d1014e104c21880fd12321b9440588f08dcb000427e867b004624bc0c6886e8c57021c37681ab020a042405d80a70c56104c372879b05a21ebc07e879711f11ebe0d580bb0dda026c08281090c56029c209880b03560b4444e80fd00c22242345c105020e1a2a3cdc105020e1edc3cd868b8d16033a3cdc4fd09ca136c013835305a51b9604486ec81371bb40828109014a079c04481070212329c04d40878dda041c0848087012a02261e88105021232f405340878dda021c44d81ab05420a9c0f281050212029c2098105020e0ee41de83db08a6222c06785010f360472043c6ed020a04243d781c712661e1415a885b014e104c41783b90216041c084808701121b940348c8710f91ebe082810919ca0292073c1050212039c05346ed92420ad400180230dd90b46082810705420a641688243004e0332384c33d02ae15a2315c105021218aa0dcc79b03721c2400147ab82be320a3d4c00d0012203202ac4e109a6139416a82f307160c4c02a47a7801e23623d1c00f116d06e60dc87a3115a1e9600488128f4706e4007879f800e20823cdc2a10556007c0ae47958f2a22ca38ec2b50e391e5e48883b312011e56005887283730a84155879502ba1384269810b020a041c272801f0a0a010c0dc8c0b10e51e5627084d30216041408382a109ca0aac00588b302ba007c0218c0b03710b4626982a109b6) (ReplayFast.packedGroup 6 0x269a3ecc00f18a11f5e00389ce8c07267433d8998844b08942e3426586b2344c3c342378762010a0ebc5270b0218cc1328430807311fc23c80390482075c11b43a38a4e18cc1d1854a886318cc2c0852707e610c430147c987ba2ca2158c7c905611f56003899c8fa7002c00389928fa30f741ed8b2a8f9f003c5ba473980161ce20cec37303391f3604483830bed1f2e003800b131d1a3e003897e8d13002c55d45e380161a3a2cfc00b0a0f287c3748aba86c30f743e042218bc633c411081be857b0d8415e86e1076a0c820d3c8630a0e069c434458586c204fa28ac59f0d1103662c281ff085e151c28a80d88b3f10bc0ff859f01b11f262e785968f8f170c3f4843c8f8b0f4444b47c382ce1aa22f8c419196d153e1b08167029e0c842f8854e8f830ce416247bd8afa335a079c42701e501b6036865a8b3b15a430783330fa61672344c42f0d120362338c405012d03ce2be867101e51a2e2c584270d151ed60fd81bc8f67106436547b1884e0f223d7c9bb0f5300344c547a7846205322ebc4c10a31173600c8b648437171410d85cc8b7b109c05842ad8bae0bc2016c3ed08ee0ab4336802d0b790d1616682d307420d123d2c65b0f3a05a422383128e63109c1fa873105a51e8e26584cd08151e7e0e38018858f13bc2ae40b1816202b2140c503074e0b1c181828107911d1e1fa87468a07125424d83c8859319b4164846f0a051e3e20e825d02b91a861e783c90afa1a82383cc77084a1c1a21fc43f0f1d1e6e5ee860f17b11e5e0cf87ea89f30d2c32d42cb89ae1374205830105960e7c5fd4305860a13e4238476196e2189c5b541638046058a3aac77502920dd22e0c00d143114662e08486834f14640d341af804e06ba3a5c3e30dd11d163a28a9a894b0b8c642842d09491c8e0038a068e4304e409d80de8e2b04e409d84ff04ea078406f470f866e14f230cc0e3013116962bd86190b491a46641811c88c3001c4e5434589d613a41a283890d2211841e6434589d60d12348c691088e03c21fcc62707f11a260ff82268c47024421c450b800e25ea24fc00f14d111a604b80930a16127a113c3b7044e1c3a231c00b001e287a11bc58903861824302852708d1075e2318261046d02fe0eb80be8373009c0dc451b87b61b82222c339107d066e222819a843b087428d45d5804601922dfc9eb000a2b322dcc01f0ec116ae2e885b883ab16ac27581d50a6606fa291c2e906ae30fa210c3030841147600389d4870b04bc096815f02620e14639431b800e280a133c2670635136e00289da892f00144ee449182ae1a22238c5230a3905960b28491153505960b2816b168909c62e885bf0d95092612482708863125c311439b87fa17521b6c36d09b502ee26780ba85a314041684273899e10c2129c25304e502fe20280be869311c41a442a78a020a9a02cc4c300b100461cd80108c9715e439045778b0e15da305c4f90c1513de27b8722898b1254325428d898a0a3237dc5290e951b361d7873c8d271c54275869285130a2414180a480a30bbc17680508d370cfc01843a38746158234ac633073118860078b228863137410284308923059c561448382ae306a18cc4a90632120c34d42738aaa124413945a181360f2a1a8cc511669042e0858cb0850f09f4009419b892a12cc078405f8002019402f819b0a350a0623780f0834b07fc07384290bba069211ac69503fa1e5a0d2c58b0b99036615a81ff0b0a039c14084f4810b07ec01180f506b602141a8823b01be18840b881a500b902160718235019900e623c826d0f02090464b85a101b21814143852700720212344c33d024919160b586a88a6f159429b45b586721bec18e454383c6026220ac41502390dee0fd85ab0a86037a1b8c0e118c5044e1bd8371061e16d408982d287870c141e145e989fa0dda06bc033058a035c2f44059856a0adc02c838a8317191436640118022062c02680708613162c0fd879a805b00b416742a381e21334267810b0b0e1d52083c2d703a6052415140fb8ace10bc2c1826b01f61a2408383088eab108c1e7446b88d6133c265866d09761d52359c37117f516a60f186550ed61acc2d4479b837e1e5e331877384aa1a9c2d5877283a3074411b479581c2024a3c9c02503711e3e1f680f08efb14040e9877b829206fa3b9c53301bd18fe1d083af00bd172630685270b0218cc300860308a608a43c783ba8b3f13ac2e4859f037d0f0e27c82e505c60f0c27c863e8613142c18481868ec7161c200432d98420d1c01084e906591d1e638873189d60f2a38acc4903f6074c1c3424f8152093c2e4449f893e101a378c2b7056a27a2377c4eb025a046c095833502311bb63a185ab01bd139e0bb84e68dcb3124372469383a61a4a13dc27b050a0332373c179055e0a1c09746e584ea077c06f46c18b0e0ae462046ab958e2af41d98abe83e707cc3c946a389ba317a00ac02500291a2e1e78671879614d66428611096a124c28580f0850313bc64285cd09820a042a9853485570954155464b896a0e7c078444d889a178a31fc4bb064518b601081b8829309ec08e811b042e05220e5c52b039518ae0e38d388c4305c4094429f85260a7c0bf461d867e055c29e460b90f22eb418284bb0b6902fe159877d017e02621b2c33f06c905160cc817f052a05122fbc6330a4e))) (q (ReplayFast.packedGroup 6 0x1bec2b0856f0ada05f41aa80df030216ea0bac21b011a003c35881d70a7e0a1c0ba8007003627a20bac35f17863024229802310020d5c186817d02ea0664150430d8a4e15742b0856f0c7618a2150c5d501bd0a1e5c5801b1729075e1af84fb03ae06642a5856f0211075e31985810a4e0c340eb811c83330d7c27d827d054206641438118811b1ac40078ae7047e11ec5ec86b9183e104c229808c88f7001c4f78c1f0e66300211fc21b02a5023601183fb01ea1bd4067823f011a0a8206dc52b08f61c0c01380db0bfa0e3c26184cb019e03841aa42cd84360b34007871300162b342e98aba859b003c388421b859a10d468b842b059a140410d811301b5086e10d82cd0016001c03089928437086c31ac00b0fa910be00389f08857345c35843ad80162b3456583b315a9086e166821b0a021c9210dc2cd0a02160408f83ad085e201c40484f90576133421586350435202615986de900f10bc159860b0dbf301435844c19792120c531442f9a2e0acc16685010cf6160408f83ad001e08e40058a1f09062b4211cc2b30a0213d42a38567085e08e418084c08747152c1d186de884305640c0810901ee16e21d6c57b075a101421043ad8a02101433a876b03c60eb23a3c29303be0a823a2c5890381147e0798756859b345c28f419b87ea03cc3a2874718e20b34275819b1871147e28f880581e61ac2401c0b5012d1cc63988ad6897f12fc642477d8016264a358c00b0d1907060e981c08a3f002c07e851e83831df40e0464984461e5228fc51f0566321c346451f823e0acc1e186490d62321c5598aed04620e5428f46b18566321c08f83c30c921a8c28086b10f8e08c41ca878514411ac63978ab08d47001c4cf46718caa1dac221819f0b95192628081d3023a137c244819f04460a743ca815c8be7003c5e045e58a021f1a1adc00f17c10b2e07982ca868f13741ad432d81e60cb2016c34700590a861af82a08b67008c324444383c619c21afc1430b650cee32384428317183c340831f064217cc117833b06be062a2e4c45d05cd0ac61dc85c908260ac2075c45d01d50e0626e86a309090d2600686b0866312e423e432f8bca16920dbc0210a560d241978331070206da2b4c33f0ad11ffe1798b9a8b5b00242d647c5801226323d8c2b70f1b14a427a476f8012266a3b0c00d0012267a3a2c44f06251cc600289f28e5700144c24707840e2ae2225c35908961e52250c52b08f61c0c01384a101a51c160028aca89b7136c55e46f9800a27d2375c00513d1156e2ad85d70ab91aa631382310c1e17d2345cbe917ce09c45f246878b222f1a314c0df0212175607180d282f71d845b7407f82f603d403f40bb896a02ea03fc0230baa017403f812a889b1134290440b89ae1374205451585da1be2090c0d50242033a06cc0d90a290a6e199829a8bf70dfc31444bb87b61ba2058c4cd0976130c05844c5857233321f4c57d07d21a1a238c3d108a61dba188c31108e10d6e1d584c5041d093e2c182070852093a042c08503f603d4335835b0bf519a60ab892c8cc3055c3d340698c1e055c03486ea8c270dac309432d80420cb2085c3e702150d160ff866a865b0d1c0168345065906962c58429034a0f3a308c207076d16f61ed87c080cf0d5c033820e8a3f1edc68b8a22898f048c503431587be0c52026c04d0061094e1298032888f078c2de4427867a170a1f8c45d19150c9607280d0862b071c44b41238d52048c17d42ad885e1c12079c28f01e50a0600389e6849708a41ca421d8f16037a0c3c1870cc231cc5d7418798e62ec2079c0f3084e0c9415640fb843a09ba079c68b01e60c540c380fb15c1061e140831501e62ac40c38a9f07e2131c571418781e60c541f88ae30462109c0b482e5030e19a412543158502002c18a816901e6147a18ac2b5084e0b943088315088e113c1e48cc9014d0c96642832518d5155e23b80270aad147e00289bc889b113428f462380162af20a2cc7f028a128a2e2c78d038513e618084f88b5b26744cd8897132d10d6280876281e71a2c07d83f10b5a0c5c07982810b8a10d456484c7155917162d68435158d122608d84890239130626085c48b7b0264137c11b04de04722d9c1d9190116b600580f28b5307143e240f38d1603ca2a9c12f0256079c098827081e70fc407944c18982154c1c640f38b5203cc2d68317050210d455645ad862e16b41408435159116b618b84270c22334c1408315049614be0f382fa81e70c5c00280f3050210d44e540f3800a03cc18b843505020dde39489e6850332241408cd281e703ec07985a915462aa421a8a9b0a020ddc2978aa681e703ec2d48005138203cc00289c7138a14be2e88c8906ae334c1748321063a114c28687b107a214bc2cb45a982d210d41e18744895f1404383431987220c621d2c6110b6507560f981d486830d0416942ad88ee0ab21c3c4fb0b59087612f86228333066410e4059874a01620eac1d5070d108627f85a88503109c21082810e6216f426184ae88cb1cac55543ef88ca0fba257c4af02091ff600389768ff3001c4d247f7801e2e2a3fac00f15cd1fb600389f48fd7003c3ab416381ea058a399c2290e651fa61208781004603d424c825f191d1abe11486ae8fcf001c4fc47e3892a0d3a3f0c3b313c91f7e00781528fbb001c4ed47db800e) (q (ReplayFast.packedGroup 6 0xce406b40bb82a6041c015865502a2047c05d845d02b21e9c3b581e309fe1224111809707a2322c526865712ed056605d802b0caa05443d381d6817700ac27f800b020e078c010811f09120a5414e8243000e02ec4cf410782a600ac32a8151020e1e9c0ac83f10ff90566015821b0caa054408387a708c1041e010800b000e041c4cf41538fa60a3c3f5402b82a61efc0a9802b03a604740a8811b029a08a40ac402b805606dc0a9814f0042067460441d184621fba0dbc7ed005607440db872d024614720dbc153036e1c2c28285f2836f00ac0a983db029e00840db41d183a2008439141d182a600ac0f580210ba607420f5c02117de00840058c1f15c6114c07081bf803e32320dbc3bb033b114c0bfc0e1003e1db43c3414f83be056c08e402b82fe054c0a781b70436002c0158abf003a31ac662402b8436002c08f845d0b8600ac0e9811b023a05440a682290376085c244402b866600ac0ce81d90c92046a0dbc21b028e05fc0a78153036e074c21e83d106b106de0bf814f08ba0d7c10d81530016170c199819d005700ac5b6419d837e2ab434082290b720f1407c81808333003c5cb4159837605640ad821703f2037a0bfc153043600845d1811f00162af40bf811b023a1e540cc81590b9506661ac879501c200741af818101f202dc2038493019d05fe0e281d30b99054e010815309f605fc0cc8337036e067453c8d3512fd06762e18a89150a0f6c12382ed033a29b20dbc4fb004206dc0f581f189ca0c7a0f5cbf519d611145e741b78b86008400782c5088a0f6c5f0419989f606645378a7514e20f6c32b897c833300840cc8beb17ce055c2b44199804206dc25d8157067e198406b81d3170505fe10d802102a605fc0cc8bab0dee1c2452b419989d6008410d819914ba297c22e8681063e08a411881eb1295066627d84e90042086c2138198837f08c417341999762055c19e8491063a1c7c5db417f89d6008410d8a5517460e54114823103d62d920a9c15302fe06fc0cc81f10d1d06fe102819902fe00840df872d000e260a102c19902fe054c0f8c1d3023a054419c81d301ad06660a98021000e06643be41b789762fba0bfc153004205fc0ccc1d3190e02ec279877a82a7066428e819902a62fdc3eb85bd0ff906660a98021036e06640918bf8833300843f381990672170c01081d1800e28520dbc153001e06dc01081230e4506de01083db036e16f421e81bf800e261a0dbc7d3000e0a3c4f4419982462a220a9c1d704361b5410d8147029e08c42e4821b0fb9053e10d80210501041e05d80f500461d1c0cc824300ca017414b84ac81771bd4011849d01ca02ec23e40218042041c2bb83d10f2618b4079814f001e002c3748a1e829f0084083879301e6086c0db4107801e041c010821b06de03cc0a941078042003c28f406387ee150a010c20500c600845fb40db96e60034558406381b607c4083858903a6074416b8229047a06fc02a800b044a14142988c01029e037c0af879100c6001c3868a10844b001c386899a820f036c01082b5190e1ce206dc1f1044a003c08384ed00aa002c003800313de26442e9801d004a036a11fc0df021208de07c85b8844b00843ec41f183e208160e9878083e300840ebc21b08c106de00581f0818b03145b1419f96ca06bc5b540c5801a2ab2010c0210f0a03120cec3db0d72104c4008523048d031601082b5190e0084062819d0016001c2228970833b0084147817f84361f2a0b3c1810231031601080fd056a022664387d280df15940b340458b021a52010c00f004219543b5819f02a2078c27f857b011201bc0058c1b018a0e6c02281b702ba0a741974045804213fc0f1865502a2003c044806f001605fc60d80c50a4e15ec1d680450e1e3024357814c808b2f0c0228c1280df19540a881e309fe002c60d80c500de052a062c0c515a105fe10d800b1576031664f80c482cf14e4287860d0b9e32e2037c15f074500860078089004208fc0378bcd01fa01845dd406f80de07bc0058d3918260714114816702fe2b4c13280c300c2036a0bfc3db0ba2307c2d5859708a6181a0b3cbd309760994532406f97be2f541ed865713e1011611480c48043003c0108089008a149c31987cd047e059c00e806f17760cdc604831d08a60d5c30085f70b461214133823680df1f340378bd3178234d44f7416782ce2eec66c8a6282cf036c0378cd914d101be1ed82b0808b011404480210b0201bc046c4ed180901be070801d01ea127406782290bba0232022c0210186086c044800f0042130402280db00de03d40b3406f94ca01bc533416799160ce422982c519220f6c1148c0117b1036e5e084bb14c101165c78b8b172212445294021801e022410d811f059a0adc06d86330cf6059c0bf802106e6096c0ce854b008a31ea06dc2cd0436036a0b3c00b15a62b3455d84bb143d01be19b816718050116037804482ff0a7c218827d003e0384326867d02fd02360d981b5038a079c08d822507310226044866f001e023400389e9076627aa046c21b011a10ba0bac0611729031601180f5093a16e4137408d8ed605040f1857b06be13ec2ef808d0b4a18cc06f82050b8d02362bd84f70bbe0ff42d280df0c6e192c2e38273062102261af84fb0436023429386b102ea0adc01280890706031427a84670bf2) (ReplayFast.packedGroup 6 0x8400787df0dbe06720cccc7709be122414e862e81cf022c0d7802a811701540738089011607340c583070332037a0a0c58909b2314a073c089011613ec0e680e703160c1c11480df028219fa0ccc4fb028204640d1844c8117015401081f90156022c280819903921f4416183b905d2104c17287ea83f3066404585010fb907265f38be5164e08445cc4199811606640e4808909da321c1d98634839302ac0448199000e018450241998156022c0cc80070a0213b406c800f0fbe1b7c4f784bb12f5066606c87f4831708f40fc8c528117001c04540af8c6e0e62045c0af0116007c00787b700060ad469d86f0815f022401080af0e3a001c00587e91332120c4b840af811200843f486b0811702bc0458007056a02ac0058c05132902be044808b0e3a02ba0a3c0091349037601080dc828b17445f040eb8016001c4c4408981fa022206ec00f0fb502be055800712fe120c500408b81561fd2044c05501121e140454089815e1f9c0a280890e1a022a044c0af01121f72057c145004202bc46280dd0042001c4d840dd87b61f0421e8a38815f051404480af00421fe2057c6d501d60a02045c145011200840c581990fa2022c58d82c305de26a2045c1450112051c0c5802103321f440ff8bc1122e246c5e280290d72307c35d82c30826129c219845700160e5c56584c90cee1b3c0e480dd011602bc1fd41ff83321b8c0a24199811205140c5802117162c4c5cf83df05220ee45d08413068a188a0c5c02103162314110418b80420664588802111122c6458a81ff07aa11742a785c30e320e4465b8419031507fe21e8b18833307fc0cc420581f201720ffc3df03fe10f45cb41ff87be03ac14883b91772104c00581ff0cd62b220a3c089028a051c2f981450112051c102851b0ead081604481450fee051e0108147040a0886310872d001e2c92102c20506b60fc424f42058a360f7421e875b0589051e0108147001e2c420a3c1470333003c5c9414787be10f40cc4145815600840a28007135505160448205028a051c05585050e35051e0a380ab1a120c6a108c3e30cae27d20a3c0ab028d08160558089004208145cc8bbb17ce2c9c17e89f4840b02ac010821101560d74684820483df0f8c161859103de27fa108c00f163908160558cc4839b13ec0e68143023507be5e382fd174902260f782b3011107be0f782b30bca002c64386a283df0acc055800b000e096a0a2c0ab0fda02ac003897f14061c24503410598ee1e5c26f40c98a0209bc12f80c8819f1e8c01a82d2819310e421d82d2815700842c581ef053e02ac2c5824104da11e423f84390b8902ae2c5829f03de008405580c908ee009c2a8846b0872084406740c9820a1544229858b053e12f42ed800f015607bc01080f3040a03246048bc0819303cc102814507c6032424c82290f5a0e545304205972e2e2c5298709172505161028b24820b0f4400780ab03de040c064c0f30b3d02ae07e858b0a0201ac1f38055019208843aa829f03de008421c811f011e04142808755039a162c03583ed053e02aa082c5010b160ae4633858b0a0201ac1f383ed0eaa0a7c07982b90542091c07882970ae218f464381450abe0e7c08282ce81570a6c164830b059e0ea4292814101be09fc0fc80aa853714043aa81cd0b1601ac1f383ed053e0efc21185c501e208ec185829b01bd0a862678035078d084623b85510cda155c29480270b1603cc26280a3037a089c34f8211071e0caa0f8c33d03e10a7e0e78624853715cc0a0852484e7299444b8a6a84cb0ce435d42638ffe276a0cec19d12f5091e0ae8d2f023100b62c58501005a01aa113c4110cd9086e34e859a83df0ae407986de82a7008c131849c8247001c0a9812313960acc0058c871319048e00381530042048c28084ff09f626944f18c79001e079c0f789d9044e2792091c123000e054c10d82470566002c6438970848f091c13282b301fa0222132c2b30042002c1328267990e2622132c2b30786321c4cb84910c06266431587671335096e64389948247001c0a9821b0016048c1598c87133d091e00782b30016089664389908437002c4c7800f051e276210bcaf30cf62bda102cb1b0e1228ba0dbcc87144d067600789a70e9627ba0b0c33f0811054e0a98007001e0584010819d040a06dc005876912e108160058769131106de3b280f30ed21cda0cec021033a06dc0f5c973118a25f20dbc021036e075e22289a8836f179c0cec0f312fe11144fa41618042269c0b0819d13d60f741dd82c508a60a6c358419d8f261ac20b0c97b0042269c4f48339117a27ac08186b082a7001c007802102a625dc4d189cd01e61d944e84153801e001c0b08153033a261c118800b12e20dfc2b38c1313090676010819d024626d20cec0f3035e1d9450387c31401054e007800702c2054c091898682a703cc01084c7024626d41b089fc8043054c081802082c3048c4f94063931a0024557401787ee19543b5801700c615f4154826309a1056615c858302c1054e4028020820f076440140d7814202741d240bb88a6307a010c0fd004100ae15b8ccd0d6100860158055004200ac32a80bb09fe053c0a881e3029a08a41ac817f0b72100c19840bb8176002c06b8ab3051e1f3a06bc02b0caa05443d380210176054c015865502a2078c10d8bab14fe)))) (q (q (ReplayFast.packedGroup 6 0x38400f80b500fa318c021815b02fe02dc24a84cf068611f205bc01f01c201f4021811b016a318c0ad817f092a1edc017834e80fb00bc03e80b50236082c24a83ab01dd01f605a816f02360f140d0815b02fe01f426b84cf005e11f205ac0b508420dc4124873d0f7e046205ac0b503b21e52041c01f01c2020c18780f1016e06a2041c34b00860ebc32d402b834205bc070801f0b72127407b808301be135c26e80b503ba00aa124c37107560f1211dc00703650686070801f008606841e2420b803e082c0bf4239801a02f2105c29d052606040ef841480cf0cf401880670efd06960d28b5280bb271402e820b051e2d42119c18d0165088e079823280b70f4436382e9038a164c02d41c9800a06ee14780b2836726f402e8009051e2d220ccc50500b9046e00f80e103a61efc08d8795023a088c0c0823b04f606ea0c8c60f0a6e064429c4189980a02ca02ec005016500060008283050a01720a0c007137d04de0f98137039e0dea09bc1fb03a9044e13c875905c9041e0fd810081b31a5c135898e817f1e0c0b340b381662a6c07e8a9f066e0c74160835705d20b641718a9c8167042c55080bf155602cc27e80fd0f8e2a7a05fc0fd153e02fc55180b3193a2a940a084910f0a2862059c0b3042e2a2c0858aa107be02fc07e8a9f0332050205fc3c3028102ce0a080b3017e036410b40b3953202cc2b3835702262a7c0838217049a3292089c0b30ace140408940b38c162a8c55480b30ce2085a06cc60b01b22a8c55480b38b5e17440a080b3153e041c54c81370a260ba40858aa10cb61d1419985c3155504de09881d309bd02ce0a08aa90b1a06bc55280b31546174409b82e90aca143209bc565031204c436385a909bd02ce35981af0165041e2c681c915360f0c2c681c915360664083858d062e042c55082390ace16041ab87191555041e0858aa107be2a2c1e88aa31316219455485d10a021e74363810706660ba4244831f063a09dc28681c5076a04dc09a8d31036609242db4199954616340e48a9b0f0a0a6c5548897038a066214dc58d062e042c550843d1556160411c41c9842e042c3868aa081cf07e414d8007021603cc55d8991066e1d7c3d68409063e0ba41e880e7159e114c17b81c90792123c3cc429b83f2140405e80f3155e0414146c1d115ad0a060ef826683f307e4003810b043704140fec7290ec107e63e280bd850205a407980bd0d62042a05ec235017a14043aa81c50b1601ac1e8828d042e03cc10d80bd0a021d542c5806b07a2071414685ac817b0a3410b80bd03f21dd40e981fd0d2e002416183e3131107f635f80bc83f30a6c0fd810a817b0a6c085828d042e162c08280f315762b5c567829f03ce07f456a86cb082607e405e83ce853f0a3410b80f30eea074c4c88a8f07c6195a14dc0f30d190a363da8281800e042a135c2ef05e62b0210bc21715e2001c0b48aa6842f266c140827f04d602ac0038aa700da0ba428481310a022ba415985e515f20184634821685030024569427f81e61dbc56940ab815609fc51440ab8ede02aa13fc76f15a62b14222826b81fa2b7a0fcc22906ea198c0e281e71a6217b42d5410b81e60502082c00701e605040b0863902c20ffc135804b82de161c03583ed0216133c2f487630d8211e401c810518ee12bc212804b01a2079414682610c09041662b81f90f1e1904082860482c314040b0862d04d7161c1358009131e335c4c9426b8b0e03cc55d8cd71595058627d84ff0a0203cc135812b0262193c13f89911576287c0b08ace84ff00244ce899b132e1a0c4c7426b82be03cc13f800904d509fe3dd897084d71eec50f410b8546107c08540bb814a02b422f821f0175099e630878301be07d43c187210259096e0028ad6848f002438242418cba12b435a423d82f20b84373416789fe076c38a8166844b170451f4221827632b2108c0f30a2107fe006898e8217161c08583ca816711b41828575054a02ca0fcc85d19e631da02dc05b09bd07361768419077200341e983bd05ba0c6416041c98b060f320d1cd111539067600487a8831700244d0414188b62a72091c8c7167d03ae5aa80dd80122722015c4070351008636e841a802b09ac21480f50135003e15b84ff0f19001e00a802f000d002e5888b1f1a6a269a003c02b001e0ad4010800b000e099a015c0dd001f00543c287eb0856003c091800f085603ac01580890f7a1a22091cae7000e23144ec40eb8fd6048c00780eb0a160ce4162800707ba27aa091c00f01d6142c19c80e7005503ae21587de81cf0b14238831e8177088c08b40ab8f0a2b4a015c02b005e0052043c4130b9e021a045c15118ed00ae00a802b0fa614143f5408985723012015c0150112002c007808b000e00840158505134d00ae282802a8113022400a408b800e1e144c84089801e0acc00580070f0a0892015c9d91a1227ba00ac1230112022c29582b70f12068c044808b0a56067401580210156001c07589a5136202ec00a40ab805606740d180e7011600bc003800b01560f742fd82c5067e25c2055c9e1090625e2015c19d034600ac0738089011614ac055802103922cbc6008229060e062c0a041c981560224045852b000e178c4ee8a0305be0f8c613419d833a068e04580890a021c5a0ccc501033100ae06c802b01150676003808b056e) (q (ReplayFast.packedGroup 6 0xce0798017006217a40218b7917a22f64028811f07fe018c5ed8bdd0f361744019801880870ae4021800701fa321c11981b2808703cc00b80310bd2010c5bb8bd307fe2f54354804b17ad010e2b28043009617a407983ff00a605442518c77026207142878019028a2f8a029c0f3057224b40a68231190e2b5a021c5650bd203cc5bd804303222dfa018c01701e600c4029807b00e62ddc0798b790aca0ae4602827902d6025431684ab0a99025615c8c0504f205ac0798b7f07f20ffc5be407b8062005c079807316c6292c5bc858f16ed01ce18480538062001c00b80f302aa2d345a7856500e602240798007169e09ec13c80550446063417f823b045218b407583750bfe183c0e2805315fd00c600b80f300f60ae40188c05023e026c04a806314ce19845ee409b81e62e3c53286e90cc20f441368bd6812b03cc15c8c05012a294c04d8a6101b734d44bd409b81e60ae460287930e5229b204ac56501e6055c24886610a760cfc5cb8793171501ee018801701e6001c5a68b4f167e15940448073947e08140ab853a8063005c018800700c604140b580f3057206343dd81b9108a2982031c01701e62d3c1ff8bdb003606e45df4031802e03cc0188bdd0e5201460038b4e8063005c01880f30c8a2aec5678661143e00bc5658d35132100c60798730802f00c40288103002e15f42c1858700f6050c08180170b0e07f4081801709d6161c2be858b01e601cc06d87f3012a0fd4031409581e61b1c3ce8341064e042c1894073801a039a025c50107fe012a00bc103012a050c0818051006201cc112801707fe01ee03d80bd042e2b243548ac680e7050c1ff810300a200c415c80730bd201ec05e8ac90cc2349a03dc16b06d6061a039c1030472018e08180f3001a085c03180090ec21e7c4c440718136031c1e7405b8b1607cc28081c100d61d5430f81cf01ea1dc4039872080a3016c02885e90572003407e8c8715ba041413f870915e9016e15c816f001a06da028c031001a040c561403380b6165a018c033006203cc15c8c05001a082a019c031002200244c0403180220bb4018803309de15f42c18ceb04260ccc028856505e229ca028c50d05e229dc2e88a74806700c4008800919d625f417682c307a211dc1e64031811200340fc401182ae0cfc02886e9058214f41f083e30c2a00c4019807b0ce619640084051867e055c01986e90c3a0cfc02882c10aaa1b2432c869b002300443dd405182ae0cfc018853b072a17b42f7822f067e0b041758365073a0654323848b01fe1eec006807100a2197c32c85450cf21ab407682db0961066e1398a6882fb087c5c14177800a07444f9417182d2050e0038103033904ce17782ed1301048e18984cf07420a2a085c441079103d60b8817701bd0256006810480cb14bc080404d81e60ae42f583f50d8e0e9c189819b012a0faa00ac295002a099c09e82e10f56194200ac0070bd203cc09180070476005408582b9108a0cdc0264015852a0fbc1f4857d050a03c42b6828309fe015407a802306f2005431f80650a4204cc0be81430412138214ac4ff0afa0a5413386c1053a07841ff84490ca5077637f8b8a809b03cc0ee804d0f750a5600382118572084464380b2850b108c23783ce82ab03cc0aa428389fe1b0400b427b81e60d4205ec0bd155909e607980bd155d0526155814884d704342d3424f95c22b6c5588a91062a2b62126c005049327d44e789a913ee27e418a89fa83eb07d410080de848700340314241848225f43b289f4848323144bf89ff08aa11142c8423f801226b211bc13b0a660452113c4cf18f508962808400843f273c5b282fd1619083e160800505d21d4c059420b83f22b3a102c33f147d0766520802b1601037606e8b55051e0762075c0eb0a0a0762101c023048102be14a80ae83bb118c11241d9800e11920d0c4ff034102d614a80b4837f03cc3454197820a1aaa01ec979007a263a086c10d025a0cd40954185830a065c09c84a283530a9414e815d084906860f085a48317130c25f417f82a220ca027c375009e1542074c01f00560354069825901d2089c3bc840d0fc9058e09285650a72123430b403781e60ad401b89b90a020f0c2f289c1139201844e3867b138612444228974806f0ad43d683d107b60f7402e89a109fe19540f18003013200dc223415b95ca00144ff411b96ee292c5b18b7306da1152084c20f05c60ebc0b140f793f211144c140ef97262e3c5888b8d062a2e52057c581040602ba070c2c505821adc34340b796f62df444b8b76816b0a4c14282988107008c0bb820480fb008c24e407585aa0ab45838aff01e62c0415a89a1000a02cc6028a2b191611740308b0880bf001c0c54043886a140400380f3166a093c025403d8e86059a015c02b01c206fc03e402b805e01f405a802b099612e425a85b9007a0f14626811d084a017c602403d805612e42dc84b308e601f408d80e1003e056c121827b0cd500ae229802f00fa001c01e83c502b6010c24981a906b21e7410f8c87005603d40c0805f0d4e0d5c19081b2808700f41e2807d008601d405a802f02de11f4078844b03b2042411b8180807b01f40218075016a00bc0b78495189a00f423e814f084a08fa021c0b5005e038400f8043092a020c1a740b580fa038400f8077068e010a03ec16f0236) (ReplayFast.packedGroup 6 0x1c0388023010a2732011c06900c6030c01189fb139e01544fc87b303ce0a440ea83df03a626a2011c08500c601a44eb88171036008c3f989cb057a0732034c063000e01a4038c9bb136e01c468b89b880e3271c3a4806b80aa0172034c08502d2274a031c003000e26fc04289d080b7151c35e86650c21014e0018abf157a1cbc0cb8ac880a304f409582e3035a0e1a027c367162d013609e86bc8003301407a8001025d00b60bc802c80970a740ae82368087077c30c403989fe111a019c02b14a5005e2808405088d00565308a630bca29b2008c38d01e20c3c07282810131003e280814f0a1213e439082bb016a10b410080ac8007001c10883ff02d2000c007800d02060412007c003002e1b0400780110a02005401980f303722982019c6e907a209b200ac0f303722e2a008c01700061b042808587062e335c008400f801e0ae400180170d8230140b0862d01e61bac00b86c101e60ae460281610a7e001400d89f08023005c29f80f3050d003e00180170d820ae4602800d02c1000e01c84230006004427583cd0a02005c3c1863d0206003c07980150d3e1b0c07e838a802b00e4211800309d200540af801704ce00440ef80e30126027c2b580d0800700cc02680fd000500ce07e8032807300441e783c909d61bbc01c815f024e02a40478690807313bc00b8c610096089c00a401188ee000c026801108ee11bc00a84e90065004600b826703be0ae4007861b02be032c0608010802b005c11e86d08023320c13440038572000c422801718c2004400a815102ba0a4c01c850109be34a402784cf0c7a052c0af804b00d6010c038404f81e61e941a9803509aa140c18983228097005c09784ef058e175c1574039802a05440a5815f0256043c019c2b9190e0c244228033001a0024028898c806703cc029811a802b0ae40018c87001e005c630801118ee045408e823709d213ac11e8015006618f463d82af009e1a7c32180b9079a031c0524033802e004408e84e9047a13ac11b811518ee0ae46438003001e03cc00a863d055e013c2ac864301720e2c052869f018e0f32008c01701e600441f280330d82012c2778101021a14cc09680bb04b203f402780b901520f0401c8d2902461b1a01cc01700220f94019810d01fa0ae4422826704c20404360803900a2014e07981770519013e00b80f30701012e184800f038a005c00883e50066012c03583d102d204bc0af87f3003e013c0798243001e071400b801107ca00cc025806b07a205a4097815f0fe6007c0278051802e1b040fe404f81e61eec0cd404b802e00cc3d8801107ca0ae41338101021a02ec1308003108a031c1e683d10072012c006821a8097005c36080f302ee141a01cc309002e00cc00883e501e6014408d4033802204440964011861200cc00b811110d2079c0e2801102c20034079800503622732008c0170612003c01981110572000c43484eb0a02005427d84e9042a079412f826104ba079c20e81c5090e013c01c86c30ab20ec469580490362004201cc35700720f3c209804a80730d5c0798453018e0ca42d08413007100ce184800f042a079412e80170d8200cc277805302d2128c69485170ab5014e01984ef002e1b040b486ef0a2e0abc28c8251096e1a82028c01700f20c2400786c1002301440088a2d14a20bf44bb4051939629245b680bd00d22dc2027c0f303622dec5858b6307c602da025c2dd001a0362019c0170f620c2400786c1042a079412e841d03ce071407982b902d2046428b8033079e0f3420982510846010c34f8c7b0abe0d5c1c58c0500960b740d8800909a5012e18480170f6203cc0274043802e34a421f855f07420df2019c2b9000600cc03583bf00e100ce00b8309001e05a410a81e504ba046428b82b900061ec436081e7083a07140798015090e010c2af8c7b076200cc00f873b0096013e0d8811a80970c2400781b102fa0d8c073404386ae00ce007816908a60ae400180170f621b0400f807f018e16842098043064200ca021c0f300730c840ee851505b9005626684230d31003e00b857d001e0052019c0f3177a2f0c5e08bc50d9617443078413082e165a016c72102e6037a00bc01702e200b40b48016806312d41c4402d81e60144003802d036600c415c818d031100b601880f3005a18b400380dd16a6189c01982230c1e1aa439f85f504f6114c114832d009e03a2019c03300aa09ea019c645011202ca018c031000e03cc51f8157125a13140594031800e03cc0d98a3f02ae0cf4122402d802e18c401684770a5a0562016c63108a611d411d802d011218c423a823b08a6001c0798c15147d00b61b48104802f03cc00b80310bd200cc2c580070a021d5403581c507a200b45a68223112e0692016c017006606ac0218279046a162c018850100d60f443aa81c50bd203cc01c819b005a014c0258bd9031a2f02029c031006603cc00b85010eaa07142f482350b1601ac1e88039033600b40d5804304f22f440c68bbc809700c401980f3002e14043aa81c50bd208d42c5806b07a200e40cd802d0356010c13c889717b606345e14039802e00cc0d5804304f200e40798017006217a43348bd8808700cc02d80308073055c00b80310bd200cc2c585010eaa071403583d101e608d401c859d112e1fec5f1403981e62f4c228803917ad))) (q (q (ReplayFast.packedGroup 6 0x42402e8bb480a70d9c15a8023062e21140028053034e1e2c0848bb700bb080c1ab815f027d00f6011803d00161cbc1b3805c807b017c01180670c9e081c0af803d0b0a104c4f087290cce279a033c0230fc227942f889e680bf04dc4e58003026e008c004800500162ab415a8367180a2dbc4a580610b862dc201ec1370046272c02689df107a278c39486a513ce08a41de845307e627840c68491007901763f089e6804704dc038802300ba017c033800b0012030c0ff406789fe06bc0c9802f14b619845db405f80ba017c5ce405d804601c40b4805d00ce2e8403a89da80cf2e6c2b2807300de079c1c2806680df2e6c47b88fb05f606d40d88ba3045608b40e2857b13b601fc634806f04c6055c005878514a901fe27f858d026204d408b8c7502a21b140b140738bb207a4287820d03610176017805d0e5201ca02ec4ff0326002c02e81ec80e7297c0ab892d01862b22011c07102d22da45b280730046272c03ac3670029008e2b2853f09fe2dbc0118193005e2dc40bd83f90a9205ac1ab81091559008e00586130012008c556407396ca067c06180c480e303f40b48b9b173e019c1b38ba10aa61e140af87bb14a9017e02f80678e02002a02fc1a709b5007e0028abe8033006400f823b000e00bc51e8157056e052c66681650da601c200fc003000e00645a088c700160ad401b80050166019c6028a3c8033006400f405d8496128200cc01900e60174462800700ea017c005405d803201cc003802b066e3064162805d07a200e2039c07300fe02040018007036611140cc8a408103000c0a0407f800601ea039c003000e0374039807b8dae002a039c003000e26fc2958007000a02cc16f8333041d01c60d7800a80ab0bbc00540198032007e07e823a80331d040018071000e2c0400f8b370032071c02e84ff03a1007e001800700e2015402e8b0104ca29043c2801f001501c600180070e8202040f881d880d71b84005405b8a1201b4035866502760c0402d85b10eee1c840f08c7705a209ac0c7818b085a029a035c00f002d00ce284813b02721a9c0a48773054d00960128684803f0bf44df40158012002e00a8003003e002c0038a3f0066294c0388a6d0a02298c07e87c714c100ce00f800b000e28fc0198693145d00ce001800b000e007c51f897b14c60f7432b810714c9007e00180fd003e01cc035803317762dd419c89eb0812041c5e3403380d6007c07e807b00fe00cc5b9407f80e60ce400a8083183201fa041c06b002a1ed4041806b002a01ec04287fb1649021600a8073067201ac0e98409183215fc5e9408387e201ca03fc05513dd01ee00a807b010201ac3da8107000601cc19c80e080f701cc1ee806b003e03f44f48b730cae041c5de406b800601cc00f80fd000e06cc5a583510b7a01aa039c00700e62cfc1598c87000e01cc0d140798772104c0544073826e0052038cc55060e1c8428440338d262c6a00fc1ab002b000c0058015003e00cc5ba8a4b16c601c446284bb0dd22c2c0398b7a80e300cc0058a4b003e13a427580788067007c00a800b00e200cc27484eb09f601e452980db14c901e60ab833d03e20e543dd877f0f4214ec18f822902be227c1ab860d0ac6114c2ae860917b901c6001800b1246247c5318b8d067a1ba46048801058207c424084a9072610dc61b4033803e0054005803314a6231419b8a2f183229a467d84468067007c00a803300e2001403c8067157501e619e80070976102402e816917a501c64ec84bb13dd00ce00f833d02ae00542c6803313b223140f882530a7900ce00f8015006601c42138491172e33645c840338b1a002c3d6803300e70f4422340718006001c59f8b8f00ca01340ba8b9680670cf40ab88c50f5a3024160888d07a60f5c0f8814d0a7a116417a822b0675007e0018015001603f45dd89e914c22e2c19f84bb0dd210245e086fd07a20f742238b1a802b03f4159801513d2321c1234015802a007c00380331a2e02cc0c68cd9169d00ce1598c87002a007c0198991031a33644f64033802a007c0028cd915a212440b48ace803f000c28082b30016321c50f818d14ce19ec0308a6a802b000c00580fd002a007c07e80330cc22f12019c01f0566321c019800300e2179412d4033800627ac2f289f2803f000c00580fd16ea2dcc525833d003e170c5bf401f800e2cd400f816916ed007e0058a4b01fa2dcc2488cd916f1002e001800b003e1d742df401f8006002c2df800300162e3403c8073011a1e2c27386e502ce2c740f78bca801701e403980fd001627a45de82470eba02345c584e70f16195c0b386e50fa1002e3db800b026e01e2005c00b003e01cc462800301022d8c5c980ef0f3e0f7c63c81c7107a2e5c0f380870b35002e03987b70056002a00fc07300fe007c3ae8033151e17940c68b25193a2c82019c443194a19d4227834b0625007e03f805500e601ec00f8b7716f22c2c3b5813107b231a200fc07f00f2059c27f80290fde00cc1148c0908a602d400f80d480ff01e405f87b700f2059c14b829303b603f44628b91031a007c55d80f5010603e42d9812f00ee00c4090407b817e01e60018007169603f40d9802b15fe23143dc4073800603f400387b702d206cc5a58b3f118a00ac57f40718cc22f3a019c033162101a601387f280c7073c0ea402380c6) (ReplayFast.packedGroup 6 0x26544c48997131a1e7c18a899f133a19ec0578185025d008e3f9802700060024005806d05d2005409785010f6e06a4096802102620c0c16580330192085c0b480cf01e21d3c0688299076e02a42a0824f0826008c0148a8d07be01e2014c6a5046220f450b8cd9152d008e001815b04ee2baa010c6650c3e1b1a00fc101025e1ca44d989b5015e19ec0c140158566321c0fd80150a1204e403686cd040207d400f8509027601b418083030a02003c13a818104be01241a680f10162129200fc003002a14040b4805b004231ac0368301060600cc01180c9003e009c06780f10e9e03440518c8506ae00144c1877f13f1007e001802301920054280816900b6007c103802118d61424098806d06020c0c01981e7004e033c078874f01a2028c6428357005209c40da8231000a00ae00184e300c20922014c02900060932014c77f0e55008e00a85010a1204e40fa80330045008600f80150a1204e4098806d05d205a4280803303ce016c10381f5042e1edc010802383be09bc04980990142027429a80d0804331e454982771529007e00a8509026201b41748169003e2ad4010821704ee1c1a010c16900b5007e00a81690a1204c403682e900b6081c002801993a6275413b89d6802b04dc0218015003208040b3401983ce006465384de803304f400a800b0032072c64e801d801a00244cc899712e212444c9401983ce0bec3b0401583ce329c00a84df18ee04f43f980190076007c36383a70626135400e401f80061fcc01d840b0936007601383528033000c3ce840b0f4900562808ce5038a00541008274802b002c2808ce5038a081c00a800d04de02641e882910e99005600183488003006400a80010042002c00f800d0016008c0048003003a2652011c0030d2e0bbc026899513121d444ce40218032005400080030042007c01582e900a200bc011802902ae0cfc00289ab13fe049450081af048100be001899505f22b92011c02100560ba40288031005e0b8c1ab8801004500c6001897f05f229e2015c00300421664015875f004600bc002897e8057000c511802f0ebe2b62011c0030df2008600f802b004200bc01185e7131200c45494023805e008c170402182d20082011c15f0045008600f802b0042179c549402180560ad400f88450042179c018c6d9081100ae15a88450056007c01885e7035e001433489ae8063179c018402b8056007c2f382e102be1eec018c00512e500ae00f800503d6000c12081d6804b000c39a40238296179c0ab8a168043000c1208988803b17844c4400180320054010801d025e057c3dd802b0046009417c801d025a04c41f28001003e17846348a348057000c011801d07ca0004018838514f500960018023003a0f94012838514010096000801f081e00941ee89a9088a25ca011c003003a040401189ff003e179c4d64023803a0404000801f004600ac00e81010046007c22280250f9200e2015c5e71465008e1b38003003e00740808b2d000229e4011874b17e5008e001801d02020884089812f01ea06f40d08b850e522fd2010c019002a007408080010042002c00480230015008600a8019003e000400e81010042002c01582ed0bc2002436d89728057002c01583dd047d00ae161829105de2832010c01d025e057c096813104421bb40058101000200ac27f81e10af2002401082ed0a261c9c161402b803e00740808001005600c6379812e80431eec4c0401d803a00840f0878b03e9008600e8221004207dc0e7821c80430074110801f03ca095412f807c803b15fc00e87f10062081c00e81e70042047201cc2c3081e0152010c1310002007c2748021018600e400580090b6a008c28d89f88063007c00e8001022e04ac27486f30043000c010802b0062002c38682bf0f5a29ba01cc445037e1f442074031800600844c186571505007600e825702a50076000878b02b90006046800109ce09d2000c221021a000400e8773025e03d412f804100ae0332000c08d021a04643c5801d005e049c0a48001181a16cc03b872104be011c3f180d280030234602810d02320074000825f008201640664001980a13c4282802f0e42000405a823d00ee00c4648402b8006008409982c2803f05a400f802b008a195401c815107a201ac411803c808b00ac00f8169008a002c38680fd01ee001414780aa808b146c07e8009141633ac4fc404380160024006898c803f00ac00f403d800604ac09780d7027207d40ef8042803f000c0b4801f025604e409781f503be00f400580d7008711a404b809309fe03ea01ec0090047000c2ca89fe803f057c0b4801f0f76000c4bf8005000629e44bf8a230cae03d41e88042803f0a940254015803200f40b48693002a007c0118b690056252c52485c309222dc466c8b6a802b007c022804f0d4a0054004805d0015005611880530029013e01187e106ed01160b480230d7a0d9c32782070276002c0af804f0e5200244f38585008a2782027c64f02be320c32a401f80062774001801f051e005201ec0030032008c09b803d16ce013c00582b513ba017c55f81a7180a2e9c52b8491174a019402e8baa80bf000c24b404f8006337a01ec019004600f400181470016013c3978061163100f600c803d002a00f4011872f00a601760018367056a008c18b8061108a00140cb81a70f16)) (q (ReplayFast.packedGroup 4 0x3f411d8b59031a001c000800d03750026000806900020024006823b00160044003800d0bca0374007800300c10046001800d000e07244df400f8392271a004c001000e0acc64382d5001a00243d7400d8022128c0068c7703c21c8400781db004216c2008c01502fd003e0068ca5080a19540f18017007e0262006c501001a312400a8013001604bc0af814b02a231dc0ef829901ea01b41808303006603f40078011061e03c4642816d0649003e07e800d0a023124009800b002a04bc0af814b02a231dc0ef829900da003c18180330996006c10c8018803703f400685011892004c0058015025e057c0a5815118ee077c14c800f006612cc00cc0d1012200d43ce401385662114006801302d20acc64380fd0039004e2808c49002a04bc0af802d0296077c045400d802a00340f98013004204bc00a806300260a243904013802a07540f984a302521bbc009827d0385003668b800302d200542808023001a0014005812d0276008401381af003227fc4fb83b70bca00ac50640198006008c006800b004e06bc29f806d05d20054096813b004204c400281690a020acc1db80a904920064209801f1426280c00d85e51429007e096813104ee009441e801e804f0054096813b004204bc2d881828047000c3db8169002a140415982170046) (ReplayFast.packedGroup 2 0x18001001a03f411d8007001600dc000800d000e001400480b280170004006800b000e0674004cd170001000e0018001001a01ec0038001001a002428082b3001e19ec06e8003000e000400680fd047607c43c28a40801f000c0038001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24767 : (runProg 6 (evenMask 217) (s24767,get4 s24767 0) p24767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 54] [15] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h75 h77 h82 h85 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u175 := (R Z3752 u196 196)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s24767 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z5871,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u75 Z1403 75),(R Z6865 u68 68),(R u75 Z1403 75),(R u75 Z1403 75)⟩,Z2180,Z3152⟩,⟨⟨Z459,Z6162,Z459,Z459⟩,⟨(R u96 Z1602 96),Z7023,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2349 48),Z3566⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6542,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1845,Z7220,Z1845,Z1845⟩,(R u113 (R u82 Z2558 82) 113),Z5188⟩,⟨⟨(R Z1196 u85 85),(R Z6725 u68 68),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2017,Z7708,Z2017,Z2017⟩,(R u113 Z2930 113),Z5652⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5994 u68 68),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1452 96),Z6893,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u75 Z2224 75),(R Z3208 u118 118)⟩,⟨⟨(R u75 Z548 75),Z6406,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1650 96),Z7100,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2389 112),Z3718⟩,⟨⟨Z941,Z6574,Z941,Z941⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z7261,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R Z2677 u115 115),Z5386⟩,⟨⟨(R u96 Z1241 96),(R Z6751 u68 68),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),Z7746,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2991,Z5743⟩⟩,⟨⟨⟨(R Z294 u66 66),Z6058,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u77 Z1511 77),Z6964,(R u77 Z1511 77),(R u77 Z1511 77)⟩,(R u112 Z2273 112),Z3262⟩,⟨⟨(R u77 Z653 77),Z6433,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z7131,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2435 112),Z3863⟩,⟨⟨(R u82 Z1028 82),Z6620,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1951,Z7590,Z1951,Z1951⟩,Z2795,Z5430⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R Z6812 u68 68),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2112,Z7773,Z2112,Z2112⟩,Z3038,Z5788⟩⟩,⟨⟨⟨(R Z349 u67 67),Z6100,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1558 96),Z7001,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2326,Z3394⟩,⟨⟨(R u77 Z702 77),Z6505,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R Z1812 u115 115),Z7150,(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R u112 Z2483 112),Z4720⟩,⟨⟨(R u21 Z1151 21),Z6690,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1989,Z7627,Z1989,Z1989⟩,(R Z2839 u115 115),Z5547⟩,⟨⟨(R u82 Z1351 82),(R Z6844 u68 68),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2153,Z7795,Z2153,Z2153⟩,Z3100,Z5848⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5942,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1408,(R Z6870 u68 68),Z1408,Z1408⟩,Z2184,Z3156⟩,⟨⟨Z478,Z6193,Z478,Z478⟩,⟨(R u96 Z1606 96),Z7035,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u48 Z2360 48),Z3614⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6553,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1852,Z7226,Z1852,Z1852⟩,Z2647,Z5225⟩,⟨⟨(R Z1200 u85 85),(R Z6731 u68 68),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2024,Z7727,Z2024,Z2024⟩,(R u113 Z2937 113),Z5685⟩⟩,⟨⟨⟨Z247,(R Z6008 u68 68),Z247,Z247⟩,⟨Z1466,Z6898,Z1466,Z1466⟩,(R u75 Z2231 75),Z3224⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z6412,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1654 96),Z7105,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u48 Z2403 48),Z3739⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6579,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1912,Z7266,Z1912,Z1912⟩,(R u113 Z2719 113),Z5394⟩,⟨⟨(R u96 Z1247 96),(R Z6756 u68 68),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),Z7751,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2996,Z5750⟩⟩,⟨⟨⟨(R Z299 u66 66),Z6074,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1523 32),Z6982,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2280 112),(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u77 Z660 77),Z6438,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1752,Z7136,Z1752,Z1752⟩,(R u48 Z2471 48),Z3877⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z6632,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1959,Z7597,Z1959,Z1959⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z5473⟩,⟨⟨Z1326,(R Z6817 u68 68),Z1326,Z1326⟩,⟨(R Z2131 u73 73),Z7778,(R Z2131 u73 73),(R Z2131 u73 73)⟩,(R Z3049 u115 115),Z5807⟩⟩,⟨⟨⟨Z354,Z6119,Z354,Z354⟩,⟨Z1570,Z7006,Z1570,Z1570⟩,(R u77 Z2331 77),Z3433⟩,⟨⟨(R u77 Z706 77),Z6517,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1818,Z7155,Z1818,Z1818⟩,(R u113 Z2507 113),Z4804⟩,⟨⟨(R u21 Z1163 21),Z6700,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1993,Z7691,Z1993,Z1993⟩,(R u54 Z2853 54),Z5564⟩,⟨⟨Z1364,(R Z6848 u68 68),Z1364,Z1364⟩,⟨Z2165,Z7801,Z2165,Z2165⟩,Z3105,Z5855⟩⟩⟩,⟨⟨⟨⟨(R u3 Z148 3),(R Z5964 u68 68),(R u3 Z148 3),(R u3 Z148 3)⟩,⟨(R u32 Z1431 32),(R Z6878 u68 68),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2188,(R u54 Z3166 54)⟩,⟨⟨Z504,Z6202,Z504,Z504⟩,⟨(R u32 Z1642 32),Z7045,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u48 Z2364 48),Z3619⟩,⟨⟨(R u82 Z924 82),Z6562,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1866 u68 68),Z7248,(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z5309⟩,⟨⟨(R u32 Z1215 32),(R Z6739 u68 68),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2032 48),Z7737,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2959,Z5722⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),(R Z6020 u68 68),(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u21 Z1484 21),Z6910,(R u21 Z1484 21),(R u21 Z1484 21)⟩,Z2236,Z3236⟩,⟨⟨(R Z588 u11 11),Z6416,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1658 96),Z7120,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R Z2427 u175 175),Z3762⟩,⟨⟨Z989,Z6588,Z989,Z989⟩,⟨Z1923,Z7279,Z1923,Z1923⟩,(R u54 Z2749 54),Z5411⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z6761 u68 68),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u112 Z2076 112),Z7758,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3005,Z5758⟩⟩,⟨⟨⟨Z309,Z6079,Z309,Z309⟩,⟨(R u32 Z1534 32),Z6989,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2287 112),(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z6448,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R Z1762 u66 66),Z7141,(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R u112 Z2475 112),Z3882⟩,⟨⟨Z1095,Z6640,Z1095,Z1095⟩,⟨Z1972,Z7602,Z1972,Z1972⟩,Z2823,Z5484⟩,⟨⟨Z1339,(R Z6832 u68 68),Z1339,Z1339⟩,⟨Z2136,Z7783,Z2136,Z2136⟩,Z3054,Z5814⟩⟩,⟨⟨⟨Z378,Z6136,Z378,Z378⟩,⟨(R u32 Z1576 32),Z7010,(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2335,Z3454⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z6534,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨Z1824,Z7160,Z1824,Z1824⟩,(R u113 Z2516 113),Z4859⟩,⟨⟨Z1180,(R Z6713 u68 68),Z1180,Z1180⟩,⟨Z2004,Z7696,Z2004,Z2004⟩,Z2876,Z5585⟩,⟨⟨Z1378,(R Z6854 u68 68),Z1378,Z1378⟩,⟨Z2169,Z7819,Z2169,Z2169⟩,Z3121,Z5862⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z5986 u68 68),Z161,Z161⟩,⟨(R u96 Z1445 96),Z6888,(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2203,Z3191⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z6217,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1646 96),Z7096,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2378 112),Z3680⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z6570,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1873,Z7256,Z1873,Z1873⟩,Z2673,Z5372⟩,⟨⟨(R u96 Z1232 96),(R Z6744 u68 68),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2047 48),Z7741,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z5738⟩⟩,⟨⟨⟨Z282,Z6029,Z282,Z282⟩,⟨(R u77 Z1502 77),Z6916,(R u77 Z1502 77),(R u77 Z1502 77)⟩,(R u48 Z2254 48),Z3251⟩,⟨⟨(R Z617 u68 68),Z6424,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7126,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u112 Z2431 112),Z3830⟩,⟨⟨(R u82 Z1016 82),Z6600,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1931,Z7582,Z1931,Z1931⟩,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z5422⟩,⟨⟨Z1287,(R Z6808 u68 68),Z1287,Z1287⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7768,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5767⟩⟩,⟨⟨⟨Z335,Z6089,Z335,Z335⟩,⟨(R u96 Z1548 96),Z6995,(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2306,Z3335⟩,⟨⟨(R Z693 u13 13),Z6498,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u3 Z1772 3),Z7145,(R u3 Z1772 3),(R u3 Z1772 3)⟩,(R u112 Z2479 112),Z4512⟩,⟨⟨(R u82 Z1133 82),Z6664,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1978,Z7614,Z1978,Z1978⟩,(R Z2834 u115 115),Z5505⟩,⟨⟨(R u82 Z1347 82),(R Z6839 u68 68),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2142,Z7791,Z2142,Z2142⟩,Z3061,Z5833⟩⟩,⟨⟨⟨(R Z400 u68 68),Z6148,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u32 Z1582 32),Z7016,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u77 Z2340 77),Z3460⟩,⟨⟨(R u77 Z764 77),Z6538,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1834,Z7171,Z1834,Z1834⟩,(R u113 Z2551 113),Z5053⟩,⟨⟨Z1192,(R Z6721 u68 68),Z1192,Z1192⟩,⟨Z2013,Z7701,Z2013,Z2013⟩,(R u113 Z2921 113),Z5622⟩,⟨⟨(R u75 Z1398 75),(R Z6860 u68 68),(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2176,Z7831,Z2176,Z2176⟩,Z3143,Z5867⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z5872,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨Z1404,(R Z6866 u68 68),Z1404,Z1404⟩,Z2181,Z3153⟩,⟨⟨Z471,Z6164,Z471,Z471⟩,⟨(R u96 Z1603 96),Z7024,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2350 48),Z3589⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6543,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1846,Z7221,Z1846,Z1846⟩,Z2628,Z5189⟩,⟨⟨(R Z1197 u85 85),(R Z6728 u68 68),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2019,Z7709,Z2019,Z2019⟩,(R u113 Z2933 113),Z5678⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),(R Z5996 u68 68),(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u96 Z1456 96),Z6894,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u75 Z2228 75),(R Z3210 u118 118)⟩,⟨⟨(R u75 Z557 75),Z6409,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1651 96),Z7101,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2390 112),Z3733⟩,⟨⟨(R u3 Z953 3),Z6575,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1899,Z7262,Z1899,Z1899⟩,(R Z2678 u115 115),Z5387⟩,⟨⟨(R u96 Z1242 96),(R Z6753 u68 68),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),Z7747,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2993,Z5744⟩⟩,⟨⟨⟨(R Z295 u66 66),Z6062,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1514 u85 85),Z6965,(R Z1514 u85 85),(R Z1514 u85 85)⟩,(R u112 Z2274 112),Z3264⟩,⟨⟨(R u77 Z654 77),Z6434,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z7133,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2436 112),Z3873⟩,⟨⟨(R u82 Z1030 82),Z6624,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1954,Z7591,Z1954,Z1954⟩,Z2796,Z5453⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R Z6814 u68 68),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2115,Z7774,Z2115,Z2115⟩,Z3044,Z5792⟩⟩,⟨⟨⟨(R Z351 u67 67),Z6104,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1559 96),Z7002,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2327,Z3395⟩,⟨⟨(R u77 Z703 77),Z6506,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R (R Z1814 u67 67) u115 115),Z7151,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u112 Z2484 112),Z4732⟩,⟨⟨(R u21 Z1152 21),Z6691,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1990,Z7688,Z1990,Z1990⟩,Z2840,Z5550⟩,⟨⟨(R u82 Z1353 82),(R Z6845 u68 68),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2156,Z7796,Z2156,Z2156⟩,Z3101,Z5849⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z5956 u68 68),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1420 32),(R Z6871 u68 68),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2185,Z3157⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z6194,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1607 96),Z7040,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u48 Z2361 48),Z3615⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6554,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1856,Z7239,Z1856,Z1856⟩,Z2648,Z5269⟩,⟨⟨(R u32 Z1209 32),(R Z6735 u68 68),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2025,Z7733,Z2025,Z2025⟩,(R u113 Z2939 113),Z5704⟩⟩,⟨⟨⟨Z261,(R Z6013 u68 68),Z261,Z261⟩,⟨(R u21 Z1471 21),Z6904,(R u21 Z1471 21),(R u21 Z1471 21)⟩,Z2232,Z3228⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z6413,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1655 96),Z7106,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u48 Z2404 48),Z3758⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6580,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1919,Z7269,Z1919,Z1919⟩,(R u113 Z2724 113),Z5408⟩,⟨⟨Z1254,(R Z6757 u68 68),Z1254,Z1254⟩,⟨(R u112 Z2071 112),Z7753,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2997,Z5751⟩⟩,⟨⟨⟨Z300,Z6076,Z300,Z300⟩,⟨(R u32 Z1530 32),Z6983,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2281 112),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u77 Z664 77),Z6439,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨Z1759,Z7137,Z1759,Z1759⟩,(R u112 Z2472 112),Z3878⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z6637,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1963,Z7598,Z1963,Z1963⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z5478⟩,⟨⟨(R Z1333 u18 18),(R Z6829 u68 68),(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R Z2133 u73 73),Z7779,(R Z2133 u73 73),(R Z2133 u73 73)⟩,(R Z3050 u115 115),Z5811⟩⟩,⟨⟨⟨Z357,Z6120,Z357,Z357⟩,⟨Z1572,Z7007,Z1572,Z1572⟩,Z2332,Z3434⟩,⟨⟨Z723,Z6524,Z723,Z723⟩,⟨Z1820,Z7156,Z1820,Z1820⟩,(R u113 Z2508 113),Z4811⟩,⟨⟨(R u21 Z1164 21),Z6704,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1996,Z7693,Z1996,Z1996⟩,Z2865,Z5565⟩,⟨⟨Z1369,(R Z6849 u68 68),Z1369,Z1369⟩,⟨Z2166,Z7802,Z2166,Z2166⟩,Z3108,Z5856⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z5978 u68 68),Z158,Z158⟩,⟨(R u32 Z1432 32),(R Z6881 u68 68),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2189,(R u54 Z3167 54)⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z6204,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1643 96),Z7047,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2375 112),Z3620⟩,⟨⟨(R u82 Z927 82),Z6564,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R Z1869 u68 68),Z7249,(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z5312⟩,⟨⟨(R u32 Z1218 32),(R Z6740 u68 68),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),Z7738,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2962,Z5723⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),(R Z6024 u68 68),(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R Z1489 u13 13),Z6911,(R Z1489 u13 13),(R Z1489 u13 13)⟩,(R u48 Z2247 48),Z3248⟩,⟨⟨(R Z590 u11 11),Z6418,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7121,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u112 Z2428 112),Z3763⟩,⟨⟨Z999,Z6590,Z999,Z999⟩,⟨Z1924,Z7578,Z1924,Z1924⟩,(R u54 Z2750 54),Z5413⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z6762 u68 68),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2083,Z7763,Z2083,Z2083⟩,Z3006,Z5759⟩⟩,⟨⟨⟨Z310,Z6080,Z310,Z310⟩,⟨(R u32 Z1535 32),Z6992,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2295,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z6493,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R Z1763 u66 66),Z7142,(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u112 Z2476 112),Z3885⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z6648,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R Z1974 u118 118),Z7603,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2827,Z5487⟩,⟨⟨(R u82 Z1341 82),(R Z6833 u68 68),(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨Z2138,Z7784,Z2138,Z2138⟩,Z3055,Z5816⟩⟩,⟨⟨⟨Z379,Z6138,Z379,Z379⟩,⟨(R u32 Z1578 32),Z7012,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u77 Z2337 77),Z3455⟩,⟨⟨(R Z749 u11 11),Z6535,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1828,Z7167,Z1828,Z1828⟩,(R u113 Z2518 113),Z4860⟩,⟨⟨Z1181,(R Z6714 u68 68),Z1181,Z1181⟩,⟨Z2006,Z7697,Z2006,Z2006⟩,Z2885,Z5586⟩,⟨⟨Z1388,(R Z6855 u68 68),Z1388,Z1388⟩,⟨Z2170,Z7820,Z2170,Z2170⟩,(R (R (R Z3126 u53 53) u57 57) u189 189),Z5863⟩⟩⟩,⟨⟨⟨⟨(R (R Z167 u2 2) u132 132),(R Z5987 u68 68),(R (R Z167 u2 2) u132 132),(R (R Z167 u2 2) u132 132)⟩,⟨(R u96 Z1446 96),Z6890,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R Z2211 u11 11),(R Z3205 u118 118)⟩,⟨⟨(R Z511 u66 66),Z6222,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1647 96),Z7097,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2385 112),Z3684⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z6571,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z7257,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,Z2674,Z5373⟩,⟨⟨(R u96 Z1235 96),(R Z6745 u68 68),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),Z7742,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5739⟩⟩,⟨⟨⟨Z283,Z6032,Z283,Z283⟩,⟨(R u77 Z1504 77),Z6960,(R u77 Z1504 77),(R u77 Z1504 77)⟩,(R u48 Z2259 48),Z3252⟩,⟨⟨(R u77 Z646 77),Z6425,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨Z1712,Z7128,Z1712,Z1712⟩,(R u112 Z2432 112),Z3831⟩,⟨⟨(R u82 Z1017 82),Z6604,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u54 Z1932 54),Z7584,(R u54 Z1932 54),(R u54 Z1932 54)⟩,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z5423⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z6809 u68 68),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7769,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,(R (R Z3022 u57 57) u187 187),Z5779⟩⟩,⟨⟨⟨Z342,Z6090,Z342,Z342⟩,⟨(R u96 Z1549 96),Z6997,(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2307,Z3337⟩,⟨⟨(R Z694 u13 13),Z6500,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u3 Z1774 3),Z7146,(R u3 Z1774 3),(R u3 Z1774 3)⟩,(R u112 Z2480 112),Z4556⟩,⟨⟨(R u82 Z1138 82),Z6668,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1980,Z7615,Z1980,Z1980⟩,(R Z2835 u115 115),Z5507⟩,⟨⟨(R u82 Z1348 82),(R Z6840 u68 68),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2144,Z7792,Z2144,Z2144⟩,Z3075,Z5835⟩⟩,⟨⟨⟨Z403,Z6156,Z403,Z403⟩,⟨(R u96 Z1599 96),Z7018,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u77 Z2341 77),Z3462⟩,⟨⟨(R u77 Z765 77),Z6539,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1838,Z7216,Z1838,Z1838⟩,(R u113 (R u82 Z2552 82) 113),Z5056⟩,⟨⟨Z1193,(R Z6722 u68 68),Z1193,Z1193⟩,⟨Z2014,Z7702,Z2014,Z2014⟩,(R u113 Z2924 113),Z5628⟩,⟨⟨(R u75 Z1400 75),(R Z6861 u68 68),(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2177,Z7837,Z2177,Z2177⟩,Z3144,Z5868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5914,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u75 Z1405 75),(R Z6867 u68 68),(R u75 Z1405 75),(R u75 Z1405 75)⟩,Z2182,Z3154⟩,⟨⟨Z472,Z6168,Z472,Z472⟩,⟨(R u96 Z1604 96),Z7026,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2351 48),Z3591⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6544,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1847,Z7224,Z1847,Z1847⟩,Z2645,Z5191⟩,⟨⟨(R Z1198 u85 85),(R Z6729 u68 68),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2021,Z7712,Z2021,Z2021⟩,(R u113 Z2934 113),Z5679⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6000 u68 68),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1457 96),Z6895,(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2229,Z3211⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z6410,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1652 96),Z7103,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2401,Z3735⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z6576,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1901,Z7264,Z1901,Z1901⟩,(R Z2679 u115 115),Z5388⟩,⟨⟨(R u96 Z1244 96),(R Z6754 u68 68),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),Z7748,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2994,Z5747⟩⟩,⟨⟨⟨(R Z296 u66 66),Z6064,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1519,Z6967,Z1519,Z1519⟩,(R u112 Z2275 112),(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u77 Z658 77),Z6436,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z7134,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2437 112),Z3874⟩,⟨⟨(R Z1040 u68 68),Z6628,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1955,Z7593,Z1955,Z1955⟩,Z2797,Z5459⟩,⟨⟨Z1307,(R Z6815 u68 68),Z1307,Z1307⟩,⟨Z2121,Z7775,Z2121,Z2121⟩,(R Z3046 u115 115),Z5798⟩⟩,⟨⟨⟨(R Z352 u67 67),Z6117,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1560 96),Z7003,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u77 Z2328 77),Z3397⟩,⟨⟨(R u77 Z704 77),Z6509,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R (R Z1815 u67 67) u115 115),Z7152,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u112 Z2485 112),Z4733⟩,⟨⟨(R u21 Z1160 21),Z6692,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1991,Z7689,Z1991,Z1991⟩,(R u54 Z2841 54),Z5562⟩,⟨⟨Z1356,(R Z6846 u68 68),Z1356,Z1356⟩,⟨Z2162,Z7797,Z2162,Z2162⟩,Z3103,Z5852⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R Z5958 u68 68),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1424 32),(R Z6872 u68 68),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2186,Z3158⟩,⟨⟨Z497,Z6197,Z497,Z497⟩,⟨(R u96 Z1608 96),Z7042,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u48 Z2362 48),Z3617⟩,⟨⟨(R u82 Z920 82),Z6556,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1858,Z7240,Z1858,Z1858⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z5303⟩,⟨⟨(R u32 Z1210 32),(R Z6737 u68 68),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2027,Z7734,Z2027,Z2027⟩,Z2946,Z5707⟩⟩,⟨⟨⟨Z262,(R Z6016 u68 68),Z262,Z262⟩,⟨(R u21 Z1477 21),Z6906,(R u21 Z1477 21),(R u21 Z1477 21)⟩,(R u75 Z2233 75),Z3229⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z6414,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1656 96),Z7118,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u48 Z2408 48),Z3759⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6585,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1920,Z7272,Z1920,Z1920⟩,(R (R Z2731 u85 85) u118 118),Z5409⟩,⟨⟨Z1255,(R Z6758 u68 68),Z1255,Z1255⟩,⟨(R u112 Z2073 112),Z7755,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2998,Z5752⟩⟩,⟨⟨⟨(R u3 Z306 3),Z6077,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨(R u32 Z1531 32),Z6986,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2285 112),(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z6442,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R Z1760 u66 66),Z7138,(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u112 Z2473 112),Z3880⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z6638,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1968,Z7599,Z1968,Z1968⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z5479⟩,⟨⟨(R u82 Z1335 82),(R Z6830 u68 68),(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨(R Z2134 u73 73),Z7780,(R Z2134 u73 73),(R Z2134 u73 73)⟩,(R Z3051 u115 115),Z5812⟩⟩,⟨⟨⟨Z360,Z6126,Z360,Z360⟩,⟨(R u32 Z1573 32),Z7008,(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2333,Z3437⟩,⟨⟨(R (R Z745 u11 11) u13 13),Z6526,(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,⟨Z1821,Z7157,Z1821,Z1821⟩,(R u113 Z2509 113),Z4816⟩,⟨⟨Z1167,Z6708,Z1167,Z1167⟩,⟨Z2001,Z7694,Z2001,Z2001⟩,Z2872,Z5581⟩,⟨⟨Z1373,(R Z6852 u68 68),Z1373,Z1373⟩,⟨Z2167,Z7805,Z2167,Z2167⟩,Z3109,Z5858⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z5980 u68 68),Z159,Z159⟩,⟨(R u96 Z1440 96),(R Z6882 u68 68),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2192,(R u54 Z3176 54)⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z6208,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1644 96),Z7051,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2376 112),Z3656⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z6568,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R Z1870 u68 68),Z7254,(R Z1870 u68 68),(R Z1870 u68 68)⟩,Z2668,Z5368⟩,⟨⟨(R u32 Z1221 32),(R Z6741 u68 68),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2038 48),Z7739,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2965,Z5728⟩⟩,⟨⟨⟨Z276,(R Z6026 u68 68),Z276,Z276⟩,⟨(R u77 Z1498 77),Z6913,(R u77 Z1498 77),(R u77 Z1498 77)⟩,(R u48 Z2248 48),Z3249⟩,⟨⟨(R u75 Z594 75),Z6420,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7122,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u112 Z2429 112),Z3764⟩,⟨⟨Z1008,Z6592,Z1008,Z1008⟩,⟨(R u54 Z1927 54),Z7579,(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u54 Z2754 54),Z5414⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z6763 u68 68),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2084,Z7764,Z2084,Z2084⟩,Z3009,Z5764⟩⟩,⟨⟨⟨Z320,Z6085,Z320,Z320⟩,⟨(R u96 Z1546 96),Z6993,(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2300,Z3331⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z6494,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨Z1765,Z7143,Z1765,Z1765⟩,(R u112 Z2477 112),Z3886⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z6652,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R Z1976 u118 118),Z7604,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z2829,Z5499⟩,⟨⟨(R u82 Z1342 82),(R Z6836 u68 68),(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨Z2139,Z7785,Z2139,Z2139⟩,Z3056,Z5819⟩⟩,⟨⟨⟨Z382,Z6140,Z382,Z382⟩,⟨(R u32 Z1579 32),Z7013,(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2338,Z3456⟩,⟨⟨(R u77 (R u75 Z761 75) 77),Z6536,(R u77 (R u75 Z761 75) 77),(R u77 (R u75 Z761 75) 77)⟩,⟨Z1831,Z7169,Z1831,Z1831⟩,(R (R u113 (R Z2521 u81 81) 113) u115 115),Z4900⟩,⟨⟨Z1184,(R Z6718 u68 68),Z1184,Z1184⟩,⟨Z2009,Z7698,Z2009,Z2009⟩,(R Z2890 u118 118),Z5608⟩,⟨⟨(R u75 Z1394 75),(R Z6856 u68 68),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2171,Z7822,Z2171,Z2171⟩,(R (R (R Z3127 u53 53) u57 57) u189 189),Z5864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),(R Z5989 u68 68),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1450 96),Z6891,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2217,(R Z3206 u118 118)⟩,⟨⟨(R u75 Z544 75),Z6226,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1648 96),Z7098,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2386 112),Z3686⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z6572,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z7258,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R Z2675 u115 115),Z5374⟩,⟨⟨(R u96 Z1236 96),(R Z6746 u68 68),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),Z7744,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5741⟩⟩,⟨⟨⟨Z289,Z6036,Z289,Z289⟩,⟨Z1505,Z6961,Z1505,Z1505⟩,(R u48 Z2261 48),Z3260⟩,⟨⟨(R u77 Z647 77),Z6427,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1723,Z7129,Z1723,Z1723⟩,(R u112 Z2433 112),Z3859⟩,⟨⟨(R u82 Z1019 82),Z6608,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u54 Z1934 54),Z7585,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z5427⟩,⟨⟨(R Z1302 u81 81),(R Z6810 u68 68),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7770,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5784⟩⟩,⟨⟨⟨(R Z347 u67 67),Z6092,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1556 96),Z6998,(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2312,Z3339⟩,⟨⟨(R Z695 u13 13),Z6502,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z7148,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,(R u112 Z2481 112),Z4620⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z6672,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1981,Z7619,Z1981,Z1981⟩,(R Z2836 u115 115),Z5508⟩,⟨⟨Z1349,(R Z6841 u68 68),Z1349,Z1349⟩,⟨Z2145,Z7793,Z2145,Z2145⟩,Z3078,Z5836⟩⟩,⟨⟨⟨(R Z404 u68 68),Z6158,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1600 96),Z7019,(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2342,Z3467⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6540,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1840,Z7217,Z1840,Z1840⟩,(R u113 Z2556 113),Z5179⟩,⟨⟨Z1194,(R Z6723 u68 68),Z1194,Z1194⟩,⟨Z2015,Z7703,Z2015,Z2015⟩,(R u113 Z2927 113),Z5643⟩,⟨⟨Z1401,(R Z6862 u68 68),Z1401,Z1401⟩,Z2178,Z3146,Z5869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5922,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u75 Z1406 75),(R Z6868 u68 68),(R u75 Z1406 75),(R u75 Z1406 75)⟩,Z2183,Z3155⟩,⟨⟨Z475,Z6182,Z475,Z475⟩,⟨(R u96 Z1605 96),Z7031,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u48 Z2352 48),Z3595⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6548,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1850,Z7225,Z1850,Z1850⟩,Z2646,Z5192⟩,⟨⟨Z1199,(R Z6730 u68 68),Z1199,Z1199⟩,⟨Z2022,Z7714,Z2022,Z2022⟩,(R u113 Z2936 113),Z5682⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),(R Z6002 u68 68),(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u96 Z1458 96),Z6897,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u75 Z2230 75),Z3222⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z6411,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1653 96),Z7104,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u48 Z2402 48),Z3738⟩,⟨⟨Z967,Z6577,Z967,Z967⟩,⟨Z1906,Z7265,Z1906,Z1906⟩,(R u113 Z2718 113),Z5393⟩,⟨⟨(R u96 Z1245 96),(R Z6755 u68 68),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),Z7750,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2995,Z5748⟩⟩,⟨⟨⟨(R Z298 u66 66),Z6072,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1522 32),Z6968,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2279 112),(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u77 Z659 77),Z6437,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨Z1749,Z7135,Z1749,Z1749⟩,(R u48 Z2460 48),Z3875⟩,⟨⟨(R u21 Z1044 21),Z6630,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1957,Z7594,Z1957,Z1957⟩,Z2807,Z5464⟩,⟨⟨Z1317,(R Z6816 u68 68),Z1317,Z1317⟩,⟨Z2130,Z7776,Z2130,Z2130⟩,(R Z3047 u115 115),Z5803⟩⟩,⟨⟨⟨Z353,Z6118,Z353,Z353⟩,⟨(R u96 Z1561 96),Z7005,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2329,Z3399⟩,⟨⟨(R u77 Z705 77),Z6510,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R (R Z1817 u67 67) u115 115),Z7154,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R u112 Z2487 112),Z4774⟩,⟨⟨(R u21 Z1161 21),Z6696,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1992,Z7690,Z1992,Z1992⟩,(R u54 Z2852 54),Z5563⟩,⟨⟨Z1360,(R Z6847 u68 68),Z1360,Z1360⟩,⟨Z2164,Z7800,Z2164,Z2164⟩,Z3104,Z5853⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R Z5960 u68 68),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1426 32),(R Z6873 u68 68),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2187,(R u54 Z3163 54)⟩,⟨⟨Z501,Z6198,Z501,Z501⟩,⟨(R u32 Z1628 32),Z7044,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u48 Z2363 48),Z3618⟩,⟨⟨(R u82 Z922 82),Z6560,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1865,Z7244,Z1865,Z1865⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z5308⟩,⟨⟨(R u32 Z1212 32),(R Z6738 u68 68),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2028,Z7735,Z2028,Z2028⟩,Z2958,Z5720⟩⟩,⟨⟨⟨Z267,(R Z6018 u68 68),Z267,Z267⟩,⟨(R u21 Z1481 21),Z6908,(R u21 Z1481 21),(R u21 Z1481 21)⟩,(R u75 Z2235 75),Z3235⟩,⟨⟨Z565,Z6415,Z565,Z565⟩,⟨(R u96 Z1657 96),Z7119,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u48 Z2409 48),Z3761⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6586,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1922,Z7274,Z1922,Z1922⟩,(R u54 Z2748 54),Z5410⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R Z6760 u68 68),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u112 Z2074 112),Z7757,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2999,Z5757⟩⟩,⟨⟨⟨Z308,Z6078,Z308,Z308⟩,⟨(R u32 Z1533 32),Z6988,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2286 112),(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z6444,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R Z1761 u66 66),Z7139,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u112 Z2474 112),Z3881⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z6639,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R Z1971 u118 118),Z7601,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z5480⟩,⟨⟨(R u82 Z1338 82),(R Z6831 u68 68),(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨(R Z2135 u73 73),Z7781,(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3052,Z5813⟩⟩,⟨⟨⟨Z377,Z6134,Z377,Z377⟩,⟨(R u32 Z1574 32),Z7009,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u77 Z2334 77),Z3452⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z6533,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨Z1822,Z7159,Z1822,Z1822⟩,(R u113 Z2515 113),Z4818⟩,⟨⟨Z1173,Z6712,Z1173,Z1173⟩,⟨Z2002,Z7695,Z2002,Z2002⟩,Z2873,Z5582⟩,⟨⟨Z1375,(R Z6853 u68 68),Z1375,Z1375⟩,⟨Z2168,Z7816,Z2168,Z2168⟩,Z3115,Z5859⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z5985 u68 68),Z160,Z160⟩,⟨(R u96 Z1444 96),Z6884,(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2201,Z3181⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z6212,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1645 96),Z7052,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2377 112),Z3660⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z6569,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1871,Z7255,Z1871,Z1871⟩,Z2670,Z5371⟩,⟨⟨(R u96 Z1229 96),(R Z6742 u68 68),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),Z7740,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5734⟩⟩,⟨⟨⟨Z281,(R Z6028 u68 68),Z281,Z281⟩,⟨Z1499,Z6914,Z1499,Z1499⟩,(R u48 Z2253 48),Z3250⟩,⟨⟨(R u75 Z595 75),Z6422,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7124,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u112 Z2430 112),Z3829⟩,⟨⟨Z1009,Z6596,Z1009,Z1009⟩,⟨(R u54 Z1930 54),Z7581,(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z5417⟩,⟨⟨Z1281,(R Z6807 u68 68),Z1281,Z1281⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z7765,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5765⟩⟩,⟨⟨⟨Z334,Z6088,Z334,Z334⟩,⟨(R u96 Z1547 96),Z6994,(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2301,Z3333⟩,⟨⟨Z671,Z6495,Z671,Z671⟩,⟨Z1770,Z7144,Z1770,Z1770⟩,(R u112 Z2478 112),Z4180⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z6660,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1977,Z7612,Z1977,Z1977⟩,Z2833,Z5501⟩,⟨⟨Z1343,(R Z6837 u68 68),Z1343,Z1343⟩,⟨Z2141,Z7786,Z2141,Z2141⟩,Z3060,Z5832⟩⟩,⟨⟨⟨Z383,Z6142,Z383,Z383⟩,⟨(R u32 Z1581 32),Z7014,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u77 Z2339 77),Z3458⟩,⟨⟨(R u77 (R u75 Z762 75) 77),Z6537,(R u77 (R u75 Z762 75) 77),(R u77 (R u75 Z762 75) 77)⟩,⟨Z1832,Z7170,Z1832,Z1832⟩,(R u113 Z2550 113),Z4903⟩,⟨⟨Z1191,(R Z6720 u68 68),Z1191,Z1191⟩,⟨Z2010,Z7699,Z2010,Z2010⟩,(R Z2892 u118 118),Z5621⟩,⟨⟨Z1397,(R Z6857 u68 68),Z1397,Z1397⟩,⟨Z2172,Z7827,Z2172,Z2172⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5866⟩⟩⟩,⟨⟨⟨⟨(R u77 (R u65 Z225 65) 77),(R Z5992 u68 68),(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨(R u96 Z1451 96),Z6892,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u75 Z2219 75),Z3207⟩,⟨⟨(R u75 Z545 75),Z6232,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1649 96),Z7099,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2387 112),Z3708⟩,⟨⟨Z936,Z6573,Z936,Z936⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z7259,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R Z2676 u115 115),Z5377⟩,⟨⟨(R u96 Z1238 96),(R Z6747 u68 68),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),Z7745,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2987,Z5742⟩⟩,⟨⟨⟨Z293,Z6052,Z293,Z293⟩,⟨(R u77 Z1508 77),Z6962,(R u77 Z1508 77),(R u77 Z1508 77)⟩,(R u112 Z2269 112),Z3261⟩,⟨⟨(R u77 Z652 77),Z6428,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z7130,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,(R u112 Z2434 112),Z3861⟩,⟨⟨Z1022,Z6616,Z1022,Z1022⟩,⟨(R u54 Z1943 54),Z7588,(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z2787,Z5429⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z6811 u68 68),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2110,Z7772,Z2110,Z2110⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5785⟩⟩,⟨⟨⟨(R Z348 u67 67),Z6096,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1557 96),Z7000,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R Z2318 u13 13),Z3392⟩,⟨⟨Z697,Z6504,Z697,Z697⟩,⟨Z1796,Z7149,Z1796,Z1796⟩,(R u112 Z2482 112),Z4636⟩,⟨⟨Z1148,Z6689,Z1148,Z1148⟩,⟨Z1988,Z7620,Z1988,Z1988⟩,(R Z2838 u115 115),Z5543⟩,⟨⟨(R u82 Z1350 82),(R Z6842 u68 68),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2146,Z7794,Z2146,Z2146⟩,Z3080,Z5837⟩⟩,⟨⟨⟨(R Z405 u68 68),Z6160,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1601 96),Z7021,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2348,Z3540⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6541,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1844,Z7218,Z1844,Z1844⟩,(R u113 (R u82 Z2557 82) 113),Z5183⟩,⟨⟨(R Z1195 u85 85),(R Z6724 u68 68),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2016,Z7704,Z2016,Z2016⟩,(R u113 Z2928 113),Z5649⟩,⟨⟨(R u75 Z1402 75),(R Z6863 u68 68),(R u75 Z1402 75),(R u75 Z1402 75)⟩,Z2179,Z3147,Z5870⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24767 ok24767)
