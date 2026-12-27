import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s39108 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 57349) (lf 57349)) (node (lf 101716168335525) (lf 6862891440528599253016) (lf 101716168335525) (lf 101716168335525)) (node (lf 4899528711) (lf 9002812823478508863496) (lf 4899528711) (lf 4899528711)) (node (lf 139653681889454) (lf 9002893903664964468772) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 95117487743115) (lf 756694357796782104) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686377) (lf 7600896311467144855576) (lf 16174686377) (lf 16174686377)) (node (lf 1504246261309030414) (lf 7453367388276404027404) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 1702428837122097210) (lf 129755526299716) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 116560313417880) (lf 927833893154439208) (lf 116560313417880) (lf 116560313417880)) (node (lf 7010591510958326464662) (lf 8043591156435308150824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901719) (lf 9076599803072016171022) (lf 8120901719) (lf 8120901719)) (node (lf 3293449) (lf 9224471024023693590598) (lf 3293449) (lf 3293449))) (node (node (lf 12684861595) (lf 1135009371618508858) (lf 12684861595) (lf 12684861595)) (node (lf 12684992669) (lf 76974940848136) (lf 12684992669) (lf 12684992669)) (node (lf 2007269) (lf 9076897045045469675542) (lf 2007269) (lf 2007269)) (lf 3326259))) (node (node (node (lf 2617368583) (lf 3408249) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 7895918115857467949080) (lf 1417261) (lf 1417261)) (node (lf 12101460473106039095304) (lf 78074720927756) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1675407238955171892) (lf 9224434976534976888868) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 43432789811215) (lf 981874339165716504) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538661834789) (lf 9371909843336049639448) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448785) (lf 6051207674188580175886) (lf 5436448785) (lf 5436448785)) (node (lf 139105067245805) (lf 134154512400466) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 118209782161559) (lf 1135001675037114412) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639145) (lf 7896161319033439420456) (lf 12416639145) (lf 12416639145)) (node (lf 67626072629275) (lf 9076897040647423164430) (lf 67626072629275) (lf 67626072629275)) (lf 3277079)) (node (node (lf 12819095707) (lf 1135019267223158860) (lf 12819095707) (lf 12819095707)) (node (lf 12819325087) (lf 9002650693891923230728) (lf 12819325087) (lf 12819325087)) (node (lf 16711983273) (lf 97866870046746) (lf 16711983273) (lf 16711983273)) (lf 3260741))) (node (node (node (lf 79791760605869319544422404) (lf 3441021) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1062952877965025420) (lf 8043537104443686584344) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8634058124478226456770) (lf 7231862344203410636812) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 69827109511223) (lf 7305793449980110340134) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 113811198828687) (lf 954852741669879836) (lf 113811198828687) (lf 113811198828687)) (node (lf 16443220149) (lf 7896017197248293535772) (lf 16443220149) (lf 16443220149)) (node (lf 51132995625029) (lf 8707556835206096961550) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204578889919) (lf 7748524321546269409330) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 32437673631771) (lf 927840490224205876) (lf 32437673631771) (lf 32437673631771)) (node (lf 67623924949019) (lf 9395511308) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241869901) (lf 91269531746326) (lf 6241869901) (lf 6241869901)) (lf 3440925)) (node (node (lf 1315075283132653572) (lf 1135023665269669972) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1564857) (lf 6125057697579801018376) (lf 1564857) (lf 1564857)) (node (lf 16846250187) (lf 9224254827052323602458) (lf 16846250187) (lf 16846250187)) (lf 3391821))) (node (node (node (lf 13624270987) (lf 810737552788455440) (lf 13624270987) (lf 13624270987)) (node (lf 3288719405) (lf 9150368770466037219352) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114897932) (lf 9224119711366920847372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139654554370230) (lf 9224317884044176670758) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 97316511015053) (lf 927831144039825438) (lf 97316511015053) (lf 97316511015053)) (node (lf 101717107957927) (lf 6715425577628246376478) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104419557713788998) (lf 9002758783581515202574) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3260675) (lf 9002902928456405270596) (lf 3260675) (lf 3260675))) (node (node (lf 120407194820747) (lf 963877534855512118) (lf 120407194820747) (lf 120407194820747)) (node (lf 4094124085) (lf 13556596769) (lf 4094124085) (lf 4094124085)) (node (lf 2089167) (lf 137449020801046) (lf 2089167) (lf 2089167)) (lf 3260711)) (node (node (lf 10846928735012546469894) (lf 1144046257687216240) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1459212463588810756) (lf 8707610875103090622472) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 139104127590573) (lf 9224119724561060380708) (lf 139104127590573) (lf 139104127590573)) (lf 3473751)))) (node (node (node (node (lf 13020446858) (lf 3408241) (lf 13020446858) (lf 13020446858)) (node (lf 11879653543) (lf 8043483061248158040088) (lf 11879653543) (lf 11879653543)) (node (lf 5839052807) (lf 7453367386077380771848) (lf 5839052807) (lf 5839052807)) (node (lf 1657395039200477232) (lf 7748524313849688014884) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 112711552835723) (lf 810737553325326360) (lf 112711552835723) (lf 112711552835723)) (node (lf 32439284441139) (lf 8043681219631762702360) (lf 32439284441139) (lf 32439284441139)) (node (lf 1695947) (lf 7453376395475658784780) (lf 1695947) (lf 1695947)) (node (lf 139105067163835) (lf 111063962566726) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 47832447000599) (lf 1080956280485314600) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 7822239234749645635624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385241) (lf 9002902898769591320590) (lf 5973385241) (lf 5973385241)) (node (lf 3293453) (lf 9076897073632771997770) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 954873083104755784) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 8707493781512778776584) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 7305649328194964455450) (lf 15906676933) (lf 15906676933)) (lf 3359035))) (node (node (node (lf 4765048839) (lf 3506553) (lf 4765048839) (lf 4765048839)) (node (lf 11068316686594672459788) (lf 9297870665461944008728) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 13490495625) (lf 9076473701182937939980) (lf 13490495625) (lf 13490495625)) (node (lf 139104664461525) (lf 97867675353126) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9961448981879765196806) (lf 734173611149213724) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11363716799950966136882) (lf 6346391615862070296604) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1522266157846528083) (lf 7305586271203111387150) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139105000128748) (lf 135255768875116) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 117659959230615) (lf 837765199141748782) (lf 117659959230615) (lf 117659959230615)) (node (lf 12416622745) (lf 9372062974519473537064) (lf 12416622745) (lf 12416622745)) (node (lf 14698569931) (lf 9002704744784033169430) (lf 14698569931) (lf 14698569931)) (lf 3424537)) (node (node (lf 855771350710796430) (lf 963883583041880142) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325175) (lf 6124994647185017716744) (lf 17114325175) (lf 17114325175)) (node (lf 16174882985) (lf 115459056353306) (lf 16174882985) (lf 16174882985)) (lf 3211591))) (node (node (node (lf 110511187435657) (lf 3408255) (lf 110511187435657) (lf 110511187435657)) (node (lf 1360121175547961358) (lf 6420241640352802766872) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 8634058124478159274122) (lf 8707601870102859120652) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8523800663) (lf 7453376409769309945894) (lf 8523800663) (lf 8523800663))) (node (node (lf 927837191354318991) (lf 1144003926019784732) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 31339772796951) (lf 6641584558137745408030) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704470319301) (lf 7231862345302922264590) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783935) (lf 7748542335944778924082) (lf 17114783935) (lf 17114783935))) (node (node (lf 1270046982769180699) (lf 981891933230809140) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 138001394393267) (lf 10335035418) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369941) (lf 7453232285785140805654) (lf 8389369941) (lf 8389369941)) (lf 3408159)) (node (node (lf 125906229469349) (lf 1080981569252753494) (lf 125906229469349) (lf 125906229469349)) (node (lf 1515697) (lf 7305649318299359805448) (lf 1515697) (lf 1515697)) (node (lf 62129722466349) (lf 9224263834251578359834) (lf 62129722466349) (lf 62129722466349)) (lf 3408207))) (node (node (node (lf 15944059559941) (lf 918823943845543952) (lf 15944059559941) (lf 15944059559941)) (node (lf 3288702993) (lf 7600869289869380583448) (lf 3288702993) (lf 3288702993)) (node (lf 130305886822541) (lf 111060070252556) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130805) (lf 9224480013630762303526) (lf 16712130805) (lf 16712130805))) (node (node (lf 96766755192972) (lf 981874339568369694) (lf 96766755192972) (lf 96766755192972)) (node (lf 135802102669479) (lf 8043735266125826129950) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650899) (lf 107761669537806) (lf 16577650899) (lf 16577650899)) (node (lf 3326211) (lf 9224317900536851087428) (lf 3326211) (lf 3326211))) (node (node (lf 981871590655615114) (lf 1116992774085738550) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4094074909) (lf 15838576673) (lf 4094074909) (lf 4094074909)) (node (lf 1056861) (lf 8707664925995200561174) (lf 1056861) (lf 1056861)) (lf 3522857)) (node (node (lf 95668787273890) (lf 5756068777307456864272) (lf 95668787273890) (lf 95668787273890)) (node (lf 125908377215173) (lf 97865662087176) (lf 125908377215173) (lf 125908377215173)) (node (lf 8855504637150434525356) (lf 111061680865316) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3440987)))) (node (node (node (node (lf 2483134469) (lf 3506545) (lf 2483134469) (lf 2483134469)) (node (lf 97318121808009) (lf 6420178589958019465240) (lf 97318121808009) (lf 97318121808009)) (node (lf 113263121064130) (lf 8707754990291166740488) (lf 113263121064130) (lf 113263121064130)) (node (lf 2007157) (lf 9224263839749136498724) (lf 2007157) (lf 2007157))) (node (node (lf 112711552966797) (lf 837759151089598488) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816619602099) (lf 7822347312344609701912) (lf 102816619602099) (lf 102816619602099)) (node (lf 13893165199) (lf 9224263826554996965388) (lf 13893165199) (lf 13893165199)) (node (lf 1144052860663316666) (lf 135253218738246) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 47832446984199) (lf 837764099630121004) (lf 47832446984199) (lf 47832446984199)) (node (lf 3825655833) (lf 9371765736944066543656) (lf 3825655833) (lf 3825655833)) (node (lf 1794139) (lf 9002920913168100835342) (lf 1794139) (lf 1794139)) (lf 3244303)) (node (node (lf 10551816850933027127318) (lf 1135017068199903304) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4228309039) (lf 6124958618387998687240) (lf 4228309039) (lf 4228309039)) (node (lf 15369543845) (lf 9076536759274302636058) (lf 15369543845) (lf 15369543845)) (lf 3440961))) (node (node (node (lf 40133315338245) (lf 3219847) (lf 40133315338245) (lf 40133315338245)) (node (lf 130304007577741) (lf 6641584554839210524696) (lf 130304007577741) (lf 130304007577741)) (node (lf 1486237360290627659) (lf 6567734521552385032204) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1135043461982748852) (lf 115459861659686) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 9961593105864873598982) (lf 783715955829489692) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12685058227) (lf 9297870667660967264284) (lf 12685058227) (lf 12685058227)) (node (lf 120410953392339) (lf 9002686725987477143566) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104597409980) (lf 137455463252086) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 84628054252200188107210760) (lf 963877534318641198) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622809) (lf 9298086849239174463532) (lf 16711622809) (lf 16711622809)) (node (lf 14698504347) (lf 90170020102166) (lf 14698504347) (lf 14698504347)) (lf 3162395)) (node (node (lf 270353) (lf 1117005968225271886) (lf 270353) (lf 270353)) (node (lf 9371806279240076607646) (lf 7305586267904576503816) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 131956697792680) (lf 137449289236506) (lf 131956697792680) (lf 131956697792680)) (lf 3539273))) (node (node (node (lf 109961364504713) (lf 3539327) (lf 109961364504713) (lf 109961364504713)) (node (lf 11879702695) (lf 6641611576436974796824) (lf 11879702695) (lf 11879702695)) (node (lf 59928551710789) (lf 91268860657676) (lf 59928551710789) (lf 59928551710789)) (node (lf 140204444672215) (lf 9076689888258703278118) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 26939175854089) (lf 783715955963707422) (lf 26939175854089) (lf 26939175854089)) (node (lf 34638307680279) (lf 7527028273677414498334) (lf 34638307680279) (lf 34638307680279)) (node (lf 134154714497220) (lf 8707601871202370748430) (lf 134154714497220) (lf 134154714497220)) (node (lf 1056889) (lf 9224281861844227407922) (lf 1056889) (lf 1056889))) (node (node (lf 1270064576834289691) (lf 1144013272338382900) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 138001528610971) (lf 891803990382395425) (lf 138001528610971) (lf 138001528610971)) (node (lf 8389369885) (lf 97866601611286) (lf 8389369885) (lf 8389369885)) (lf 3522847)) (node (node (lf 1026919682362613922) (lf 1135024766928781398) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1663171) (lf 9076536749378697986056) (lf 1663171) (lf 1663171)) (node (lf 1639371844329504812) (lf 91270471270436) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3227987))) (node (node (node (lf 42334217707533) (lf 981874338628845584) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702701) (lf 7600878297068635340824) (lf 11879702701) (lf 11879702701)) (node (lf 1062962225558880396) (lf 135249326424076) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056315) (lf 115460666966066) (lf 2056315) (lf 2056315))) (node (node (lf 14295474329) (lf 1134996726899245086) (lf 14295474329) (lf 14295474329)) (node (lf 135802505322675) (lf 6715398561528040243240) (lf 135802505322675) (lf 135802505322675)) (node (lf 135804116164759) (lf 129751902421006) (lf 135804116164759) (lf 135804116164759)) (node (lf 3482023) (lf 9002920943954426413126) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 918836589504331834) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 16509837430) (lf 8389107741) (lf 8389107741)) (node (lf 12987084339227268874272) (lf 7453367393773962166294) (lf 12987084339227268874272) (lf 12987084339227268874272)) (lf 3506477)) (node (node (lf 22542605918217) (lf 7895891089861657165840) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026937276696404162) (lf 115457848393736) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16174932143) (lf 135250937036836) (lf 16174932143) (lf 16174932143)) (lf 3440993)))) (node (node (node (node (lf 1543577607) (lf 3277173) (lf 1543577607) (lf 1543577607)) (node (lf 11342749833) (lf 7379409281792660979736) (lf 11342749833) (lf 11342749833)) (node (lf 40136939708425) (lf 9002920909869565952008) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727329169461) (lf 9224281854147646013476) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 918828892453707914) (lf 927831143637172248) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 102266796662946) (lf 9371873814539030609944) (lf 102266796662946) (lf 102266796662946)) (node (lf 5436465225) (lf 9003074034455920082956) (lf 5436465225) (lf 5436465225)) (node (lf 68727732084845) (lf 134153975529546) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10256777044238889312262) (lf 927836092177694764) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8120639541) (lf 7896044225443127574568) (lf 8120639541) (lf 8120639541)) (node (lf 51133398212635) (lf 9076743918260092289038) (lf 51133398212635) (lf 51133398212635)) (lf 3490065)) (node (node (lf 105014032031895) (lf 963882483530252364) (lf 105014032031895) (lf 105014032031895)) (node (lf 8523341871) (lf 7305550239107557474312) (lf 8523341871) (lf 8523341871)) (node (lf 196820500791334) (lf 7453232287984164061210) (lf 196820500791334) (lf 196820500791334)) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 3342715) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812884109) (lf 7527028270378879615000) (lf 130304812884109) (lf 130304812884109)) (node (lf 181425459019851) (lf 9076491715581447454732) (lf 181425459019851) (lf 181425459019851)) (node (lf 9298276040562678857908) (lf 137450094542886) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 96217938927759) (lf 900827138327379996) (lf 96217938927759) (lf 96217938927759)) (node (lf 16443154611) (lf 6715371533333206204444) (lf 16443154611) (lf 16443154611)) (node (lf 119860996235458) (lf 6125012664882062114830) (lf 119860996235458) (lf 119860996235458)) (node (lf 1720445434923532350) (lf 8707746006181656166450) (lf 1720445434923532350) (lf 1720445434923532350))) (node (node (lf 101715094462601) (lf 819754099167117364) (lf 101715094462601) (lf 101715094462601)) (node (lf 67624059232283) (lf 9298140900131284402234) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003407855771) (lf 7453223278585886048278) (lf 138003407855771) (lf 138003407855771)) (lf 3293467)) (node (node (lf 1351717) (lf 963886879429279828) (lf 1351717) (lf 1351717)) (node (lf 1056829) (lf 9224047651573859532808) (lf 1056829) (lf 1056829)) (node (lf 16846266603) (lf 9224173762259030786074) (lf 16846266603) (lf 16846266603)) (lf 3260747))) (node (node (node (lf 9597722763) (lf 734173610343907344) (lf 9597722763) (lf 9597722763)) (node (lf 11745419407) (lf 7600842268271616311320) (lf 11745419407) (lf 11745419407)) (node (lf 44535388872717) (lf 7748380185467472363532) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654621749462) (lf 9076707902657212792870) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 82209907356971112272592904) (lf 878304192522305566) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 34638307581975) (lf 8043537107742221467678) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426781003847) (lf 7305658328797149446158) (lf 65426781003847) (lf 65426781003847)) (node (lf 3195139) (lf 9076897060438632464434) (lf 3195139) (lf 3195139))) (node (node (lf 102814874558603) (lf 927841589735833654) (lf 102814874558603) (lf 102814874558603)) (node (lf 1126004373065261210) (lf 13153894433) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1794207) (lf 115458787917846) (lf 1794207) (lf 1794207)) (lf 3260709)) (node (node (lf 3691323431) (lf 1117012565295038554) (lf 3691323431) (lf 3691323431)) (node (lf 42336097181701) (lf 7231871349203642138632) (lf 42336097181701) (lf 42336097181701)) (node (lf 139104396091621) (lf 7748380198661611896868) (lf 139104396091621) (lf 139104396091621)) (lf 3391829))) (node (node (node (lf 9887797112474236461060) (lf 734172511369134104) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11879686313) (lf 9150404799263056248856) (lf 11879686313) (lf 11879686313)) (node (lf 44535523106831) (lf 7453286323483111211020) (lf 44535523106831) (lf 44535523106831)) (node (lf 69827243499579) (lf 137450899849266) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14228357272) (lf 819747502097350696) (lf 14228357272) (lf 14228357272)) (node (lf 105015642742935) (lf 6715425583125804515368) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 7305712371992677990414) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178761) (lf 9224317901636362715206) (lf 3178761) (lf 3178761))) (node (node (lf 10478164998020239958042) (lf 981886984287633466) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16980091067) (lf 1126034055919255668) (lf 16980091067) (lf 16980091067)) (node (lf 1925315) (lf 9002920917566147346454) (lf 1925315) (lf 1925315)) (lf 3195187)) (node (node (lf 10920724719606218145828) (lf 8855247882485865283600) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 5302198343) (lf 137448081276936) (lf 5302198343) (lf 5302198343)) (node (lf 139654084772046) (lf 7748434241857140441124) (lf 139654084772046) (lf 139654084772046)) (lf 3539297))))) (node (node (node (node (node (lf 17314136068) (lf 3342701) (lf 17314136068) (lf 17314136068)) (node (lf 92919941079177) (lf 7379400274593406222360) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839118407) (lf 9076599799773481287688) (lf 5839118407) (lf 5839118407)) (node (lf 1974385) (lf 9076680879959936892964) (lf 1974385) (lf 1974385))) (node (node (lf 112709673787531) (lf 878294296514854936) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174686353) (lf 7896044216647034552344) (lf 16174686353) (lf 16174686353)) (node (lf 13893198023) (lf 7748515293456293724172) (lf 13893198023) (lf 13893198023)) (node (lf 1702429936633724986) (lf 134153572876356) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1237015) (lf 963862690173468712) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 9150395800859894513704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401625) (lf 7305793436785970806798) (lf 5973401625) (lf 5973401625)) (node (lf 3326217) (lf 9224480031222948347974) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186381) (lf 1144016570873266234) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091053) (lf 6567671468958578475016) (lf 16980091053) (lf 16980091053)) (node (lf 1876165) (lf 9224480004834669281302) (lf 1876165) (lf 1876165)) (lf 3391797))) (node (node (node (lf 4764852231) (lf 3424633) (lf 4764852231) (lf 4764852231)) (node (lf 26941055082509) (lf 8043492068447412797464) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512069) (lf 8707502790911056789516) (lf 13490512069) (lf 13490512069)) (node (lf 139104933028053) (lf 9076897052742051069988) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 43433863553039) (lf 1080953530968047640) (lf 43433863553039) (lf 43433863553039)) (node (lf 64325524299827) (lf 9371927857734559154200) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583965201) (lf 6124994650483552600078) (lf 7583965201) (lf 7583965201)) (node (lf 139105067245757) (lf 135254024044626) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 118209782210711) (lf 1144008874291871788) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 8043744278822639026216) (lf 12416639129) (lf 12416639129)) (node (lf 12765696388745191374922) (lf 9224480000436622770190) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3326231)) (node (node (lf 105014031999119) (lf 1144026466477916236) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325179) (lf 9076437670186895654920) (lf 17114325179) (lf 17114325179)) (node (lf 15369576617) (lf 107762474844186) (lf 15369576617) (lf 15369576617)) (lf 3293509))) (node (node (node (lf 79791760605869320014209030) (lf 3506557) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1062952877763625100) (lf 9150341748868272947224) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8043708269824413548682) (lf 7305649320498383061004) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147479) (lf 7453367402570055188518) (lf 8121147479) (lf 8121147479))) (node (node (lf 783713206245908618) (lf 963859940924637212) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16443154597) (lf 9297996768450533867548) (lf 16443154597) (lf 16443154597)) (node (lf 64327135158341) (lf 9002704740385986658318) (lf 64327135158341) (lf 64327135158341)) (node (lf 2089211) (lf 8707755013380910923826) (lf 2089211) (lf 2089211))) (node (node (lf 50029859676187) (lf 954862087988478004) (lf 50029859676187) (lf 50029859676187)) (node (lf 11585104751533025091634) (lf 9529729038) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8389369947) (lf 6567788570245471715350) (lf 8389369947) (lf 8389369947)) (lf 3473693)) (node (node (lf 1315079681179164676) (lf 1144030864524427348) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1564849) (lf 90169080578056) (lf 1564849) (lf 1564849)) (node (lf 1941613) (lf 7453376403172240179226) (lf 1941613) (lf 1941613)) (lf 3457357))) (node (node (node (lf 13624369291) (lf 819744752043212816) (lf 13624369291) (lf 13624369291)) (node (lf 3288719377) (lf 9371729699350954491928) (lf 3288719377) (lf 3288719377)) (node (lf 130305886871749) (lf 97865930522636) (lf 130305886871749) (lf 130305886871749)) (node (lf 2039929) (lf 9003074048749571244070) (lf 2039929) (lf 2039929))) (node (node (lf 97316511015049) (lf 954852741804097566) (lf 97316511015049) (lf 97316511015049)) (node (lf 101717107957911) (lf 7896017198347805163550) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104419557713788950) (lf 9076545759876487626766) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3285391) (lf 9076689904751377694788) (lf 3285391) (lf 3285391))) (node (node (lf 120409073901723) (lf 981884785264377910) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094124077) (lf 13557047370) (lf 4094124077) (lf 4094124077)) (node (lf 1695903) (lf 7305712376390724501526) (lf 1695903) (lf 1695903)) (lf 3309863)) (node (node (lf 100617059377319) (lf 1135043456478969976) (lf 100617059377319) (lf 100617059377319)) (node (lf 1459212463857246212) (lf 9002758780282980319240) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 139104127393965) (lf 97867541135396) (lf 139104127393965) (lf 139104127393965)) (lf 3178841)))) (node (node (node (node (lf 872488965) (lf 3441009) (lf 872488965) (lf 872488965)) (node (lf 101716168335497) (lf 9297861658262689251352) (lf 101716168335497) (lf 101716168335497)) (node (lf 12027664488512367419398) (lf 7748515291257270468616) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1974509) (lf 8707755005684329529380) (lf 1974509) (lf 1974509))) (node (node (lf 95118293082253) (lf 878300893584719896) (lf 95118293082253) (lf 95118293082253)) (node (lf 168228903354419) (lf 9150485864056349065240) (lf 168228903354419) (lf 168228903354419)) (node (lf 13893197967) (lf 7748524300655548481548) (lf 13893197967) (lf 13893197967)) (node (lf 139105067032763) (lf 115462009143366) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 30238650327047) (lf 1144006675268616232) (lf 30238650327047) (lf 30238650327047)) (node (lf 9076653868811560468630) (lf 7896026211044618059816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973286937) (lf 9076689875064563744782) (lf 5973286937) (lf 5973286937)) (node (lf 3326221) (lf 9224471026222716846154) (lf 3326221) (lf 3326221))) (node (node (lf 17044242358287) (lf 963880282359513160) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341815) (lf 5534662808028219293704) (lf 4228341815) (lf 4228341815)) (node (lf 15906676901) (lf 7453223280784909303834) (lf 15906676901) (lf 15906676901)) (lf 3350935))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307602444) (lf 9371657641756916432920) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 110514207752328) (lf 6051225687487578062860) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104664330421) (lf 107763280150566) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9961593097067841052678) (lf 756694358065217564) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 11363716799950966136868) (lf 6641539521041959993372) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 185823237144659) (lf 7453160223793056235534) (lf 185823237144659) (lf 185823237144659)) (node (lf 1139548161054703804) (lf 137454792163436) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 117659959279767) (lf 900815593925050414) (lf 117659959279767) (lf 117659959279767)) (node (lf 16711622837) (lf 9298059827641410191404) (lf 16711622837) (lf 16711622837)) (node (lf 16846119123) (lf 9076491721079005593622) (lf 16846119123) (lf 16846119123)) (lf 3473689)) (node (node (lf 270367) (lf 981897979403911246) (lf 270367) (lf 270367)) (node (lf 12819226783) (lf 82472499068936) (lf 12819226783) (lf 12819226783)) (node (lf 16711753897) (lf 129752707727386) (lf 16711753897) (lf 16711753897)) (lf 3260743))) (node (node (node (lf 110512261177481) (lf 3441023) (lf 110512261177481) (lf 110512261177481)) (node (lf 11142112670088899641358) (lf 7379472332187444281368) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1679437) (lf 9002749775282748817420) (lf 1679437) (lf 1679437)) (node (lf 8523800631) (lf 7748524314949199642662) (lf 8523800631) (lf 8523800631))) (node (node (lf 927837191354310794) (lf 756694358199435294) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 31339772698647) (lf 6715371534432717832222) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916741) (lf 7305649321597894688782) (lf 14295916741) (lf 14295916741)) (node (lf 17114783935) (lf 8707773027779420438578) (lf 17114783935) (lf 17114783935))) (node (node (lf 1270064574955225115) (lf 1080962877555081268) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 138001394393243) (lf 11006148641) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241820701) (lf 7748380190965030502422) (lf 6241820701) (lf 6241820701)) (lf 3440927)) (node (node (lf 125906229502117) (lf 1080981571400237142) (lf 125906229502117) (lf 125906229502117)) (node (lf 104466222612656) (lf 7453223270889304653832) (lf 104466222612656) (lf 104466222612656)) (node (lf 68726792233005) (lf 9003074042152501477402) (lf 68726792233005) (lf 68726792233005)) (lf 3457359))) (node (node (node (lf 42332338626565) (lf 927831143100301328) (lf 42332338626565) (lf 42332338626565)) (node (lf 3288670225) (lf 7896017195049270280216) (lf 3288670225) (lf 3288670225)) (node (lf 129756131049668) (lf 115458116829196) (lf 129756131049668) (lf 129756131049668)) (node (lf 16712130745) (lf 107764085456946) (lf 16712130745) (lf 16712130745))) (node (node (lf 96766755192968) (lf 981891931754414110) (lf 96766755192968) (lf 96766755192968)) (node (lf 135802102669463) (lf 9298140884738121613342) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134423) (lf 108861181181966) (lf 14430134423) (lf 14430134423)) (node (lf 3350935) (lf 9003074065242245660740) (lf 3350935) (lf 3350935))) (node (node (lf 981886983952629915) (lf 1135007172595253302) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8389107765) (lf 15838748780) (lf 8389107765) (lf 8389107765)) (node (lf 761889) (lf 9002812831175090257942) (lf 761889) (lf 761889)) (lf 3375405)) (node (node (lf 100066833784994) (lf 5829855753602429288464) (lf 100066833784994) (lf 100066833784994)) (node (lf 125908377247941) (lf 107761266884616) (lf 125908377247941) (lf 125908377247941)) (node (lf 9298226494919463764140) (lf 115459727441956) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3318163)))) (node (node (node (node (lf 4630618117) (lf 3539313) (lf 4630618117) (lf 4630618117)) (node (lf 11879653541) (lf 6641539518842936737816) (lf 11879653541) (lf 11879653541)) (node (lf 117661167575234) (lf 9002902895471056437256) (lf 117661167575234) (lf 117661167575234)) (node (lf 68727597867093) (lf 7748542328248197529636) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 774704907479523466) (lf 878304192119652376) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 837769598330101922) (lf 7896134288639582126104) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 13893165199) (lf 8707773006888699510796) (lf 13893165199) (lf 13893165199)) (node (lf 1135045110511911098) (lf 137452242026566) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 10256632915856673923078) (lf 900814494413422636) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8120639543) (lf 7527109343968265453608) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978131) (lf 9076707889463073259534) (lf 67626206978131) (lf 67626206978131)) (lf 3375377)) (node (node (lf 10551816850933027127310) (lf 1135017070347386952) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4228309023) (lf 78074452492296) (lf 4228309023) (lf 4228309023)) (node (lf 974919) (lf 9224110711864247484442) (lf 974919) (lf 974919)) (lf 3473729))) (node (node (node (lf 22541666230281) (lf 3244411) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915460010125) (lf 6715371531134182948888) (lf 103915460010125) (lf 103915460010125)) (node (lf 1486237360290627659) (lf 7231817308207136849932) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1135043461982617780) (lf 129753513033766) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 87420906365067) (lf 819744752848519196) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702859460787) (lf 9371657643955939688476) (lf 134702859460787) (lf 134702859460787)) (node (lf 981902380739748034) (lf 9076473702282449567758) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 2089087) (lf 7305793456577180106802) (lf 2089087) (lf 2089087))) (node (node (lf 10330573028833030774792) (lf 981880387217866798) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 9150418326558640242840) (lf 9298122878036193493036) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16846119067) (lf 6567779563046216957974) (lf 16846119067) (lf 16846119067)) (lf 3195163)) (node (node (lf 1351843) (lf 1135020366734786638) (lf 1351843) (lf 1351843)) (node (lf 516145) (lf 7453160220494521352200) (lf 516145) (lf 516145)) (node (lf 136354744303784) (lf 7305712378589747757082) (lf 136354744303784) (lf 136354744303784)) (lf 3162443))) (node (node (node (lf 109962438246537) (lf 734170311808974864) (lf 109962438246537) (lf 109962438246537)) (node (lf 11879702671) (lf 6715398552731947221016) (lf 11879702671) (lf 11879702671)) (node (lf 42336231399437) (lf 6567788564747913576460) (lf 42336231399437) (lf 42336231399437)) (node (lf 140204444672183) (lf 9224263840848648126502) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 44531361898505) (lf 810737553727979550) (lf 44531361898505) (lf 44531361898505)) (node (lf 30239992635415) (lf 7600815249972386922526) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 9002749776382260445198) (lf 1761367) (lf 1761367)) (node (lf 1056881) (lf 8707809056576439468082) (lf 1056881) (lf 1056881))) (node (node (lf 87421711769739) (lf 837769597188259894) (lf 87421711769739) (lf 87421711769739)) (node (lf 138001260109979) (lf 891803994342080550) (lf 138001260109979) (lf 138001260109979)) (node (lf 1794263) (lf 107762206408726) (lf 1794263) (lf 1794263)) (lf 3178789)) (node (node (lf 1026919682631049378) (lf 1144031964036055126) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1728707) (lf 9224110701968642834440) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314162220) (lf 7231871364596804927524) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3277139))) (node (node (node (lf 24740957888517) (lf 981891930814890000) (lf 24740957888517) (lf 24740957888517)) (node (lf 11879702697) (lf 7822239225953552613400) (lf 11879702697) (lf 11879702697)) (node (lf 129756131000460) (lf 137448349712396) (lf 129756131000460) (lf 129756131000460)) (node (lf 69827377979483) (lf 129754318340146) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14295670937) (lf 1144003926154002462) (lf 14295670937) (lf 14295670937)) (node (lf 100617327796375) (lf 7600842277067709333544) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577650887) (lf 134149948997646) (lf 16577650887) (lf 16577650887)) (node (lf 3514795) (lf 9076707920249398837318) (lf 3514795) (lf 3514795))) (node (node (lf 51131384569883) (lf 927843788759089210) (lf 51131384569883) (lf 51131384569883)) (node (lf 12685107381) (lf 16778215457) (lf 12685107381) (lf 12685107381)) (node (lf 1925349) (lf 9076680872263355498518) (lf 1925349) (lf 1925349)) (lf 3359023)) (node (node (lf 26940786663433) (lf 8043465042451602014224) (lf 26940786663433) (lf 26940786663433)) (node (lf 1026937276964839618) (lf 129751499767816) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 17114685647) (lf 137449960325156) (lf 17114685647) (lf 17114685647)) (lf 3473761)))) (node (node (node (node (lf 2617319431) (lf 3309941) (lf 2617319431) (lf 2617319431)) (node (lf 11879653513) (lf 7526983234382605828120) (lf 11879653513) (lf 11879653513)) (node (lf 44535120453641) (lf 9003074032256896827400) (lf 44535120453641) (lf 44535120453641)) (node (lf 1675407239156768852) (lf 8707809048879858073636) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 918828892453732493) (lf 927848735823216664) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1482805) (lf 7896161310237346398232) (lf 1482805) (lf 1482805)) (node (lf 7583965263) (lf 9076897039547911536652) (lf 7583965263) (lf 7583965263)) (node (lf 68727329366109) (lf 135253487173706) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10256777044239291965446) (lf 963864889196724268) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8120639529) (lf 8043618178033072422952) (lf 8120639529) (lf 8120639529)) (node (lf 67626072694859) (lf 9003074035555431710734) (lf 67626072694859) (lf 67626072694859)) (lf 3162391)) (node (node (lf 10671579287) (lf 981896879892283468) (lf 10671579287) (lf 10671579287)) (node (lf 8523341855) (lf 7453124191697502322696) (lf 8523341855) (lf 8523341855)) (node (lf 16175112393) (lf 7748380193164053757978) (lf 16175112393) (lf 16175112393)) (lf 3178821))) (node (node (node (lf 79790579942186610048679940) (lf 3375485) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 846773498580074636) (lf 7600815246673852039192) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120410416455883) (lf 6125057699778824273932) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023543) (lf 7305712385186817523750) (lf 2023543) (lf 2023543))) (node (node (lf 113810124972175) (lf 918823944650850332) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416622757) (lf 7600815248872875294748) (lf 12416622757) (lf 12416622757)) (node (lf 119861130453186) (lf 84671925010446) (lf 119861130453186) (lf 119861130453186)) (node (lf 1720445434923499582) (lf 9076680887656518287410) (lf 1720445434923499582) (lf 1720445434923499582))) (node (node (lf 12416393353) (lf 837768497676632116) (lf 12416393353) (lf 12416393353)) (node (lf 34638576115739) (lf 9127075848) (lf 34638576115739) (lf 34638576115739)) (node (lf 138003407790235) (lf 9002749780780306956310) (lf 138003407790235) (lf 138003407790235)) (lf 3326235)) (node (node (lf 29140078370853) (lf 963886881576763476) (lf 29140078370853) (lf 29140078370853)) (node (lf 401441) (lf 6125012661583527231496) (lf 401441) (lf 401441)) (node (lf 15906726091) (lf 7453367395972985421850) (lf 15906726091) (lf 15906726091)) (lf 3293515))) (node (node (node (lf 10403029131) (lf 756694357259911184) (lf 10403029131) (lf 10403029131)) (node (lf 12819226767) (lf 7822203197156533583896) (lf 12819226767) (lf 12819226767)) (node (lf 59929625468997) (lf 8707610877302113878028) (lf 59929625468997) (lf 59929625468997)) (node (lf 139654621749430) (lf 9224281855247157641254) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 82209907429036952849072136) (lf 900809546275553310) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65425170161687) (lf 9150341752166807830558) (lf 65425170161687) (lf 65425170161687)) (node (lf 47834326425623) (lf 7453232281387094294542) (lf 47834326425623) (lf 47834326425623)) (node (lf 3219847) (lf 9224480020227832070194) (lf 3219847) (lf 3219847))) (node (node (lf 120407060603019) (lf 927848737836482614) (lf 120407060603019) (lf 120407060603019)) (node (lf 1126003273486450842) (lf 13154394180) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1761487) (lf 129752439291926) (lf 1761487) (lf 1761487)) (lf 3309861)) (node (node (lf 2751782919) (lf 1135026963804553306) (lf 2751782919) (lf 2751782919)) (node (lf 46734412128261) (lf 7305658325498614562824) (lf 46734412128261) (lf 46734412128261)) (node (lf 139104396091597) (lf 8707610890496253411364) (lf 139104396091597) (lf 139104396091597)) (lf 3490133))) (node (node (node (lf 9887797121270329483268) (lf 878287699444989976) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879686289) (lf 9297978751853001097240) (lf 11879686289) (lf 11879686289)) (node (lf 43435743043599) (lf 8707664920497642422284) (lf 43435743043599) (lf 43435743043599)) (node (lf 1702429936701104218) (lf 108864805060676) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 116560313417880) (lf 837761900606865448) (lf 116560313417880) (lf 116560313417880)) (node (lf 135802505322663) (lf 7600869298665473605672) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108003719927611542) (lf 7453286324582622838798) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211529) (lf 9003074066341757288518) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280076) (lf 981891933633462330) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058221) (lf 5239505895649074839560) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 9076707893861119770646) (lf 1925283) (lf 1925283)) (lf 3227955)) (node (node (lf 10920724719606218145800) (lf 5829873772398985314328) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 43435608825863) (lf 7231925392399170682888) (lf 43435608825863) (lf 43435608825863)) (node (lf 139654084772014) (lf 7305793448880598712356) (lf 139654084772014) (lf 139654084772014)) (lf 3424615))))) (node (node (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 7600761203478323494936) (lf 11342766245) (lf 11342766245)) (node (lf 47834057990151) (lf 9224173752363426136072) (lf 47834057990151) (lf 47834057990151)) (node (lf 1657395039200706608) (lf 9224254832549881741348) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 95118293049483) (lf 774708756306296856) (lf 95118293049483) (lf 95118293049483)) (node (lf 8855234388183685070992) (lf 7600959361861928157208) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 13893198023) (lf 9076680866765797359628) (lf 13893198023) (lf 13893198023)) (node (lf 140204713140411) (lf 135253084520516) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 30238650343447) (lf 981877088682983464) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 9371756729744811786280) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385289) (lf 7453376396575170412558) (lf 5973385289) (lf 5973385289)) (node (lf 3178765) (lf 9002956974950468698186) (lf 3178765) (lf 3178765))) (node (node (lf 12684861581) (lf 918844286085726280) (lf 12684861581) (lf 12684861581)) (node (lf 16980091037) (lf 7231754255613330292744) (lf 16980091037) (lf 16980091037)) (node (lf 1876133) (lf 90170288537626) (lf 1876133) (lf 1876133)) (lf 3424565))) (node (node (node (lf 2617434119) (lf 3449251) (lf 2617434119) (lf 2617434119)) (node (lf 33538124849165) (lf 8855148807692109463576) (lf 33538124849165) (lf 33538124849165)) (node (lf 110514274869385) (lf 82472767504396) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104933028021) (lf 9224471005331995918372) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 43432789794823) (lf 1134996726496591896) (lf 43432789794823) (lf 43432789794823)) (node (lf 64324987412517) (lf 9372062965723380514840) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 82472901722126) (lf 1728595) (lf 1728595)) (node (lf 139105067180221) (lf 137453047332946) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 100066162573463) (lf 810743601377476654) (lf 100066162573463) (lf 100066162573463)) (node (lf 16711622839) (lf 9150548923247225389096) (lf 16711622839) (lf 16711622839)) (node (lf 12765696388745191374874) (lf 84672461881366) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3375385)) (node (node (lf 10671546511) (lf 954876381639639118) (lf 10671546511) (lf 10671546511)) (node (lf 12819292335) (lf 5682272789415183171592) (lf 12819292335) (lf 12819292335)) (node (lf 16712081609) (lf 108861986488346) (lf 16712081609) (lf 16712081609)) (lf 3342661))) (node (node (node (lf 79791760605869320014209028) (lf 3359103) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1433647) (lf 9297915701458217795608) (lf 1433647) (lf 1433647)) (node (lf 8634004080183119200394) (lf 7453223273088327909388) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121147447) (lf 7748515307749944885286) (lf 8121147447) (lf 8121147447))) (node (node (lf 927828394321764490) (lf 963877533110681628) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9002857885867424759972) (lf 6346436652957855711262) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544200349672429731908) (lf 6125057700878335901710) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 17114816703) (lf 9002902918560800620594) (lf 17114816703) (lf 17114816703))) (node (node (lf 50031738724379) (lf 963869287243235380) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124558541550665754) (lf 10066599958) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869853) (lf 7231871356900223533078) (lf 6241869853) (lf 6241869853)) (lf 3490077)) (node (node (lf 1315079681447600132) (lf 981902377450422358) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1548473) (lf 6567779555349635563528) (lf 1548473) (lf 1548473)) (node (lf 68727060930637) (lf 7748524308352129875994) (lf 68727060930637) (lf 68727060930637)) (lf 3490125))) (node (node (node (lf 909811796654784651) (lf 837759150552727568) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 7583703087) (lf 6715425574329711493144) (lf 7583703087) (lf 7583703087)) (node (lf 112713566560397) (lf 107761535320076) (lf 112713566560397) (lf 112713566560397)) (node (lf 113643749955258445950812216) (lf 9076897053841562697766) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 97316510998665) (lf 963859941058854942) (lf 97316510998665) (lf 97316510998665)) (node (lf 135802102669491) (lf 8043591150937750011934) (lf 135802102669491) (lf 135802102669491)) (node (lf 12618104419557713690646) (lf 9224119712466432475150) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3293443) (lf 7748542345840383574084) (lf 3293443) (lf 3293443))) (node (node (lf 120409073868939) (lf 981891933365026870) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094124061) (lf 14093533217) (lf 4094124061) (lf 4094124061)) (node (lf 2089119) (lf 7453286328980669349910) (lf 2089119) (lf 2089119)) (lf 3424553)) (node (node (lf 819750800968704162) (lf 1144050655733727352) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 117111747322053) (lf 9076545756577952743432) (lf 117111747322053) (lf 117111747322053)) (node (lf 9298240007368016167116) (lf 107763145932836) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3359067)))) (node (node (node (node (lf 2483101701) (lf 3457393) (lf 2483101701) (lf 2483101701)) (node (lf 12416524455) (lf 6198817661073102192664) (lf 12416524455) (lf 12416524455)) (node (lf 118211393167559) (lf 9076680864566774104072) (lf 118211393167559) (lf 118211393167559)) (node (lf 1974449) (lf 9002902910864219226148) (lf 1974449) (lf 1974449))) (node (node (lf 112710479126669) (lf 819744752580083736) (lf 112710479126669) (lf 112710479126669)) (node (lf 168229171789875) (lf 9298059816646293913624) (lf 168229171789875) (lf 168229171789875)) (node (lf 13893197967) (lf 8707754992490189996044) (lf 13893197967) (lf 13893197967)) (node (lf 1144052860663447770) (lf 129755660517446) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 47830836371463) (lf 783720904101576748) (lf 47830836371463) (lf 47830836371463)) (node (lf 1515577) (lf 8043600163634562908200) (lf 1515577) (lf 1515577)) (node (lf 8120901657) (lf 7748542316153569624078) (lf 8120901657) (lf 8120901657)) (node (lf 3162383) (lf 9224480033421971603530) (lf 3162383) (lf 3162383))) (node (node (lf 34636696838159) (lf 963880284506996808) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228341791) (lf 5682236760618164142088) (lf 4228341791) (lf 4228341791)) (node (lf 16443547845) (lf 7748371185964799000602) (lf 16443547845) (lf 16443547845)) (lf 3375425))) (node (node (node (lf 13745036271621) (lf 3162491) (lf 13745036271621) (lf 13745036271621)) (node (lf 97318390243469) (lf 6346436649659320827928) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 6125012663782550487052) (lf 1663051) (lf 1663051)) (node (lf 134705544077493) (lf 108862791794726) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9961593105863934074886) (lf 878294296783290396) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12416622771) (lf 6862900449926877265948) (lf 12416622771) (lf 12416622771)) (node (lf 185823505580115) (lf 7748308128972945932302) (lf 185823505580115) (lf 185823505580115)) (node (lf 139105000128700) (lf 135256305746036) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1253401) (lf 927837191689322542) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 8043699245025388494892) (lf 12416524441) (lf 12416524441)) (node (lf 14698569883) (lf 9224065673668950442006) (lf 14698569883) (lf 14698569883)) (lf 3490073)) (node (node (lf 270365) (lf 981897981551394894) (lf 270365) (lf 270365)) (node (lf 17114325167) (lf 6567716504954852261896) (lf 17114325167) (lf 17114325167)) (node (lf 136355549839560) (lf 134150754304026) (lf 136355549839560) (lf 136355549839560)) (lf 3342663))) (node (node (node (lf 110512261243017) (lf 3473791) (lf 110512261243017) (lf 110512261243017)) (node (lf 1360121175480778766) (lf 7600833261072361553944) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 44535388921925) (lf 9076536751577721241612) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826975031351) (lf 8707755006783841157158) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1187857) (lf 774708756708950046) (lf 1187857) (lf 1187857)) (node (lf 65424767508503) (lf 6862945487022662680606) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443416787) (lf 7453223274187839537166) (lf 16443416787) (lf 16443416787)) (node (lf 1056895) (lf 9002920932959310135346) (lf 1056895) (lf 1056895))) (node (node (lf 10404369013426501156891) (lf 1116991674574110772) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 105015911276699) (lf 11140382753) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389369933) (lf 9002758787979561713686) (lf 8389369933) (lf 8389369933)) (lf 3473695)) (node (node (lf 810742502202319010) (lf 1117010366271782998) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1614019) (lf 7748371176069194350600) (lf 1614019) (lf 1614019)) (node (lf 1639378441600868428) (lf 9224434971037418749978) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3162451))) (node (node (node (lf 24740957921293) (lf 963859940119330832) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703081) (lf 6863008534118911098904) (lf 7583703081) (lf 7583703081)) (node (lf 112713499443340) (lf 129751768203276) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712114361) (lf 108863597101106) (lf 16712114361) (lf 16712114361))) (node (node (lf 96766755176584) (lf 1080953531370700830) (lf 96766755176584) (lf 96766755176584)) (node (lf 105015642841255) (lf 7600833269868454576168) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804116164807) (lf 111060204470286) (lf 135804116164807) (lf 135804116164807)) (node (lf 3416479) (lf 9224480030123436720196) (lf 3416479) (lf 3416479))) (node (node (lf 981886983818403978) (lf 1144014371850010678) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4094009373) (lf 16375513121) (lf 4094009373) (lf 4094009373)) (node (lf 1056857) (lf 9076599807470062682134) (lf 1056857) (lf 1056857)) (lf 3391789)) (node (node (lf 100067236438178) (lf 6641512492847125954576) (lf 100067236438178) (lf 100067236438178)) (node (lf 954875284611965122) (lf 108860778528776) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 17114734799) (lf 129753378816036) (lf 17114734799) (lf 17114734799)) (lf 3375457)))) (node (node (node (node (lf 4630814725) (lf 3178869) (lf 4630814725) (lf 4630814725)) (node (lf 101716168319113) (lf 6715326495137909162008) (lf 101716168319113) (lf 101716168319113)) (node (lf 117661570228418) (lf 9224263824355973709832) (lf 117661570228418) (lf 117661570228418)) (node (lf 68727597867061) (lf 9002920925262728740900) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 918820095555379338) (lf 900809545872900120) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 100067639189666) (lf 8043708241229526974488) (lf 100067639189666) (lf 100067639189666)) (node (lf 1695887) (lf 9076707888363561631756) (lf 1695887) (lf 1695887)) (node (lf 1144052309766652090) (lf 115462277578826) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 10256777031044749778950) (lf 918828892922937388) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 3825639465) (lf 7600896320263237877800) (lf 3825639465) (lf 3825639465)) (node (lf 51133398278171) (lf 8707809036785230168078) (lf 51133398278171) (lf 51133398278171)) (lf 3440913)) (node (node (lf 10551816850933027094542) (lf 1144024267454660680) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 8523341879) (lf 6567680476157833232392) (lf 8523341879) (lf 8523341879)) (node (lf 974887) (lf 91269800181786) (lf 974887) (lf 974887)) (lf 3506497))) (node (node (node (lf 40133852274697) (lf 3277179) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304812884133) (lf 6862945483724127797272) (lf 130304812884133) (lf 130304812884133)) (node (lf 181424653697099) (lf 7748326142271943819276) (lf 181424653697099) (lf 181424653697099)) (node (lf 1117027413064843444) (lf 134151559610406) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 96216999387275) (lf 837759151358033948) (lf 96216999387275) (lf 96216999387275)) (node (lf 12148170917) (lf 6420223628153316507676) (lf 12148170917) (lf 12148170917)) (node (lf 981902380739748034) (lf 9224047654872394416142) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 14093889002893577470014) (lf 7453367409167124955186) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 10268893321) (lf 981891932828155950) (lf 10268893321) (lf 10268893321)) (node (lf 1531963) (lf 8043618181331607306286) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 7231862349700968775702) (lf 138003407855819) (lf 138003407855819)) (lf 3244315)) (node (node (lf 1368227) (lf 1135020368882270286) (lf 1368227) (lf 1368227)) (node (lf 516129) (lf 9002686722688942260232) (lf 516129) (lf 516129)) (node (lf 136355549610152) (lf 7748434236359582302234) (lf 136355549610152) (lf 136355549610152)) (lf 3195211))) (node (node (node (lf 109962438312073) (lf 878285499884830736) (lf 109962438312073) (lf 109962438312073)) (node (lf 105015105872015) (lf 6862972505321892069400) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551710733) (lf 7231871351402665394188) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905775308983) (lf 7748542329347709157414) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 44531361882121) (lf 819744752982736926) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633258023) (lf 7822176178857304195102) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106587207) (lf 9076536752677232869390) (lf 48934106587207) (lf 48934106587207)) (node (lf 3162371) (lf 9076743938051301589042) (lf 3162371) (lf 3162371))) (node (node (lf 102815008792731) (lf 900819991971561526) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844221082) (lf 11945787425) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1794255) (lf 108861718052886) (lf 1794255) (lf 1794255)) (lf 3195173)) (node (node (lf 1368103) (lf 1144031966183538774) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 91268592222216) (lf 1613893) (lf 1613893)) (node (lf 1639378441399271468) (lf 7305658340891777351716) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3293523))) (node (node (node (lf 42334217805837) (lf 1080953530431176720) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702673) (lf 7896026202248525037592) (lf 11879702673) (lf 11879702673)) (node (lf 1695823) (lf 7231925394598193938444) (lf 1695823) (lf 1695823)) (node (lf 69827377979451) (lf 134152364916786) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14295670941) (lf 783718705078321192) (lf 14295670941) (lf 14295670941)) (node (lf 135801968418983) (lf 7895990182247599030312) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430036119) (lf 135249460641806) (lf 14430036119) (lf 14430036119)) (node (lf 3547567) (lf 9224281872839343685702) (lf 3547567) (lf 3547567))) (node (node (lf 10478020867438799962124) (lf 954865386523361338) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12685107373) (lf 1062958370958917665) (lf 12685107373) (lf 12685107373)) (node (lf 1876163) (lf 8707754997987748134934) (lf 1876163) (lf 1876163)) (lf 3506479)) (node (node (lf 31338833174537) (lf 5829873768000938803216) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 134149546344456) (lf 1630279) (lf 1630279)) (node (lf 15772278959) (lf 7231925407792333471780) (lf 15772278959) (lf 15772278959)) (lf 3490145)))) (node (node (node (node (lf 4764803079) (lf 3342709) (lf 4764803079) (lf 4764803079)) (node (lf 12416524425) (lf 7600770210677578252312) (lf 12416524425) (lf 12416524425)) (node (lf 44535120437257) (lf 9224470989938833129480) (lf 44535120437257) (lf 44535120437257)) (node (lf 1675407239156768820) (lf 9076743930354720194596) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1171471) (lf 963859940656201752) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 8043744270026546003992) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465169) (lf 9224479999337111142412) (lf 5436465169) (lf 5436465169)) (node (lf 114852675792889672658288700) (lf 137452510462026) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 100615985504407) (lf 981891932693938220) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639513) (lf 7822347321140702724136) (lf 8120639513) (lf 8120639513)) (node (lf 50033349713947) (lf 9076861011850404134926) (lf 50033349713947) (lf 50033349713947)) (lf 3211543)) (node (node (lf 105014032031887) (lf 1080976071694614604) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325111) (lf 7748272096877392019464) (lf 12819325111) (lf 12819325111)) (node (lf 16175112361) (lf 9076545766473557393434) (lf 16175112361) (lf 16175112361)) (lf 3195205))) (node (node (node (lf 79791760533807327459983364) (lf 3391869) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062952877965025444) (lf 7822176175558769311768) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 113813212455051) (lf 90169349013516) (lf 113813212455051) (lf 113813212455051)) (node (lf 8523817079) (lf 7453286337776762372134) (lf 8523817079) (lf 8523817079))) (node (node (lf 113811198713999) (lf 927831143905607708) (lf 113811198713999) (lf 113811198713999)) (node (lf 16443187381) (lf 7895963154052764991516) (lf 16443187381) (lf 16443187381)) (node (lf 1744981) (lf 6567734522651896659982) (lf 1744981) (lf 1744981)) (node (lf 17114816759) (lf 9224254840246463135794) (lf 17114816759) (lf 17114816759))) (node (node (lf 101165338640520) (lf 900818892459933748) (lf 101165338640520) (lf 101165338640520)) (node (lf 67624193450035) (lf 675616918576742412) (lf 67624193450035) (lf 67624193450035)) (node (lf 1126020317460381850) (lf 9076536757075279380502) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3375389)) (node (node (lf 24741763391493) (lf 981901277938794580) (lf 24741763391493) (lf 24741763391493)) (node (lf 96718788214909369626001440) (lf 84671522357256) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2056427) (lf 7748515301152875118618) (lf 2056427) (lf 2056427)) (lf 3342667))) (node (node (node (lf 13624254603) (lf 774708755769425936) (lf 13624254603) (lf 13624254603)) (node (lf 855780697969049742) (lf 7895990173451506008088) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 59928551661581) (lf 9002758782482003574796) (lf 59928551661581) (lf 59928551661581)) (node (lf 136356019486902) (lf 8707809049979369701414) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 82209907429036952849055752) (lf 900827138461597726) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65424633159703) (lf 9297915704756752678942) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 7748380186566983991310) (lf 65426781003799) (lf 65426781003799)) (node (lf 3227907) (lf 7453376426261984362564) (lf 3227907) (lf 3227907))) (node (node (lf 120409073885339) (lf 954863187500105782) (lf 120409073885339) (lf 120409073885339)) (node (lf 1126004372998078618) (lf 13288128545) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2089175) (lf 134150485868566) (lf 2089175) (lf 2089175)) (lf 3326245)) (node (node (lf 3691372583) (lf 1144034163059310682) (lf 3691372583) (lf 3691372583)) (node (lf 1459212463857270853) (lf 7453232278088559411208) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 139104396091565) (lf 9002758795676143108132) (lf 139104396091565) (lf 139104396091565)) (lf 3359063))) (node (node (node (lf 9887797121271134789636) (lf 734173610880778264) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16174686381) (lf 9371765728147973521432) (lf 16174686381) (lf 16174686381)) (node (lf 1504246261309063238) (lf 9076599801972504543244) (lf 1504246261309063238) (lf 1504246261309063238)) (node (lf 1702429936701104186) (lf 111063828348996) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 14228553880) (lf 900812295390167080) (lf 14228553880) (lf 14228553880)) (node (lf 135802505322647) (lf 7822230227550390878248) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401685) (lf 7748434229762512535566) (lf 5973401685) (lf 5973401685)) (node (lf 3227913) (lf 9224434995226674561094) (lf 3227913) (lf 3227913))) (node (node (lf 10478164998020239958028) (lf 1080966176089964602) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685058205) (lf 6051162634893771505672) (lf 12685058205) (lf 12685058205)) (node (lf 128658162860194) (lf 9076743922658138800150) (lf 128658162860194) (lf 128658162860194)) (lf 3277107)) (node (node (lf 10920724719606218129416) (lf 6198808653873847435288) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 5839069255) (lf 7748434226463977652232) (lf 5839069255) (lf 5839069255)) (node (lf 131957100495022) (lf 7453367401470543560740) (lf 131957100495022) (lf 131957100495022)) (lf 3178861))))) (node (node (node (node (node (lf 1597579) (lf 3375473) (lf 1597579) (lf 1597579)) (node (lf 97318121824393) (lf 7895909108658213191704) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302181895) (lf 7305793433487435923464) (lf 5302181895) (lf 5302181895)) (node (lf 13577380161132188794928) (lf 7453376408669798318116) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 112710479093899) (lf 783715955561054232) (lf 112710479093899) (lf 112710479093899)) (node (lf 1466419) (lf 7896107267041817853976) (lf 1466419) (lf 1466419)) (node (lf 113813078204559) (lf 9224254819355742208012) (lf 113813078204559) (lf 113813078204559)) (node (lf 139105067163867) (lf 137452107808836) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 47830836387863) (lf 981891932425502760) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076626847213796245654) (lf 7600878305864728363048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901717) (lf 8707754993589701623822) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 9076743951245441122378) (lf 3244301) (lf 3244301))) (node (node (lf 103364630364300) (lf 918844288233209928) (lf 103364630364300) (lf 103364630364300)) (node (lf 9298010295745849426076) (lf 7305541231908302716936) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16443613413) (lf 7231862351899992031258) (lf 16443613413) (lf 16443613413)) (lf 3522871))) (node (node (node (lf 4764917767) (lf 3473785) (lf 4764917767) (lf 4764917767)) (node (lf 59926403915789) (lf 9150296712871999160344) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512009) (lf 8707538819708075819020) (lf 13490512009) (lf 13490512009)) (node (lf 136905641074869) (lf 9224480012531250675748) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 43433863667727) (lf 1144003925751349272) (lf 43433863667727) (lf 43433863667727)) (node (lf 11363464596172608782372) (lf 6198817663272125448220) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 50033618231379) (lf 6567716508253387145230) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664527037) (lf 134156257230956) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 117658348617879) (lf 819750800632234030) (lf 117658348617879) (lf 117658348617879)) (node (lf 12416622761) (lf 9298140890235679752232) (lf 12416622761) (lf 12416622761)) (node (lf 12765696388745191309338) (lf 8707556839604143472662) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3408153)) (node (node (lf 12819095703) (lf 963883580894396494) (lf 12819095703) (lf 12819095703)) (node (lf 12819292319) (lf 6051207670890045292552) (lf 12819292319) (lf 12819292319)) (node (lf 16712081577) (lf 111061009776666) (lf 16712081577) (lf 16712081577)) (lf 3162439))) (node (node (node (lf 92919001391241) (lf 3383707) (lf 92919001391241) (lf 92919001391241)) (node (lf 34637770711055) (lf 9371702677753190219800) (lf 34637770711055) (lf 34637770711055)) (node (lf 8634058123378647646346) (lf 7748371178268217606156) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528440148023) (lf 9076680881059448520742) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 927837190414786698) (lf 981874339434151964) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1499191) (lf 6420223629252828135454) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711230532) (lf 90169483231246) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2089207) (lf 9076689894855773044786) (lf 2089207) (lf 2089207))) (node (node (lf 50031738740763) (lf 981883685752750132) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399648923) (lf 1107967980363235350) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241820749) (lf 7305658333195195957270) (lf 6241820749) (lf 6241820749)) (lf 3359007)) (node (node (lf 99517413531813) (lf 981902379597906006) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548465) (lf 7231862342004387381256) (lf 1548465) (lf 1548465)) (node (lf 68727060930605) (lf 9002902905366661087258) (lf 68727060930605) (lf 68727060930605)) (lf 3359055))) (node (node (node (lf 1155085) (lf 900809545336029200) (lf 1155085) (lf 1155085)) (node (lf 3288703017) (lf 7379508360984463310872) (lf 3288703017) (lf 3288703017)) (node (lf 130305886871693) (lf 108861046964236) (lf 130305886871693) (lf 130305886871693)) (node (lf 13872528070710259286072) (lf 9224471006431507546150) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 79724123619464) (lf 963877533244899358) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107859607) (lf 9297996769550045495326) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134471) (lf 97866064740366) (lf 14430134471) (lf 14430134471)) (node (lf 3318163) (lf 9224281871739832057924) (lf 3318163) (lf 3318163))) (node (node (lf 837756402579759242) (lf 1080963977066709046) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4094074925) (lf 14093918290) (lf 4094074925) (lf 4094074925)) (node (lf 761945) (lf 7748434234160559046678) (lf 761945) (lf 761945)) (lf 3457321)) (node (node (lf 819750800968704162) (lf 1144052854756982908) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 125907840344261) (lf 9224119709167897591816) (lf 125907840344261) (lf 125907840344261)) (node (lf 9298240007368016167084) (lf 108862657576996) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3391835)))) (node (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (node (lf 11342766217) (lf 6346391613663047041048) (lf 11342766217) (lf 11342766217)) (node (lf 963883583378350274) (lf 7453376393276635529224) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16175177905) (lf 9076689887159191650340) (lf 16175177905) (lf 16175177905))) (node (node (lf 112711552868493) (lf 878301993096364056) (lf 112711552868493) (lf 112711552868493)) (node (lf 168229171806259) (lf 9371846792941266337816) (lf 168229171806259) (lf 168229171806259)) (node (lf 1695943) (lf 9002902897670079692812) (lf 1695943) (lf 1695943)) (node (lf 1144052860663447738) (lf 134153707094086) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 47832447049751) (lf 819749701120606252) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 9150404808059149271080) (lf 3825655861) (lf 3825655861)) (node (lf 103972048106303450790821912) (lf 8707773007988211138574) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3211535) (lf 9224480052113669275756) (lf 3211535) (lf 3211535))) (node (node (lf 10551681742394114621454) (lf 981894680869027912) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 8523341883) (lf 6051171642093026263048) (lf 8523341883) (lf 8523341883)) (node (lf 16443547813) (lf 9002749782979330211866) (lf 16443547813) (lf 16443547813)) (lf 3408193))) (node (node (node (lf 22541129293829) (lf 3187075) (lf 22541129293829) (lf 22541129293829)) (node (lf 130304007577765) (lf 6420223625954293252120) (lf 130304007577765) (lf 130304007577765)) (node (lf 50033081294923) (lf 84671790792716) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135043461982748884) (lf 111061815083046) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 81605370723245044590043142) (lf 774708756574732316) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 134702591025331) (lf 9150296715071022415900) (lf 134702591025331) (lf 134702591025331)) (node (lf 185823505596499) (lf 8707538820807587446798) (lf 185823505596499) (lf 185823505596499)) (node (lf 139105000063164) (lf 137455329034356) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 10330573028833030774806) (lf 963865988708352046) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16711622825) (lf 9298077842039919706156) (lf 16711622825) (lf 16711622825)) (node (lf 16846119115) (lf 6125057705276382412822) (lf 16846119115) (lf 16846119115)) (lf 3522841)) (node (node (lf 270361) (lf 1080977171206242382) (lf 270361) (lf 270361)) (node (lf 17114325151) (lf 7231799291609604079624) (lf 17114325151) (lf 17114325151)) (node (lf 136355549839528) (lf 135250265948186) (lf 136355549839528) (lf 136355549839528)) (lf 3457353))) (node (node (node (lf 92369178460297) (lf 3506559) (lf 92369178460297) (lf 92369178460297)) (node (lf 97318524477583) (lf 7895981166252251250712) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132458688581) (lf 9224110704167666089996) (lf 51132458688581) (lf 51132458688581)) (node (lf 7986667575) (lf 9002902911963730853926) (lf 7986667575) (lf 7986667575))) (node (node (lf 9346855575561) (lf 878296495940796446) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638307680295) (lf 7379454321087469649950) (lf 34638307680295) (lf 34638307680295)) (node (lf 16443416773) (lf 7748371179367729233934) (lf 16443416773) (lf 16443416773)) (node (lf 1056893) (lf 9076707909254282559538) (lf 1056893) (lf 1056893))) (node (node (lf 1270064576834273307) (lf 1135006073083625524) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 138001528610995) (lf 11141128230) (lf 138001528610995) (lf 138001528610995)) (node (lf 6241755165) (lf 9076545764274534137878) (lf 6241755165) (lf 6241755165)) (lf 3490079)) (node (node (lf 1026915284316102818) (lf 1135024764781297750) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1630403) (lf 9002749773083725561864) (lf 1630403) (lf 1630403)) (node (lf 1639378441600868396) (lf 9224470999834437779482) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3195219))) (node (node (node (lf 42333143965709) (lf 963877532305375248) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703057) (lf 7379517368183718068248) (lf 7583703057) (lf 7583703057)) (node (lf 129756131049612) (lf 134149814779916) (lf 129756131049612) (lf 129756131049612)) (node (lf 136905708437688) (lf 111062620389426) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12147990681) (lf 1116982328389730334) (lf 12147990681) (lf 12147990681)) (node (lf 105015642841239) (lf 6641611585233067819048) (lf 105015642841239) (lf 105015642841239)) (node (lf 118211661586583) (lf 115458251046926) (lf 118211661586583) (lf 118211661586583)) (node (lf 3449251) (lf 7748542346939895201862) (lf 3449251) (lf 3449251))) (node (node (lf 981886983952621706) (lf 900822190994817082) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8389107757) (lf 16509747233) (lf 8389107757) (lf 8389107757)) (node (lf 663585) (lf 7305793441184017317910) (lf 663585) (lf 663585)) (lf 3457325)) (node (node (lf 1384489) (lf 7822104113566684741648) (lf 1384489) (lf 1384489)) (node (lf 1026932878649893058) (lf 111059801817096) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 17114734767) (lf 134151425392676) (lf 17114734767) (lf 17114734767)) (lf 3408225)))) (node (node (node (node (lf 1006706695) (lf 3228021) (lf 1006706695) (lf 1006706695)) (node (lf 12416524453) (lf 6862900447727854010392) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 7748542312855034740744) (lf 1646665) (lf 1646665)) (node (lf 66528305913909) (lf 9076707901557701165092) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 918828891648401546) (lf 918823944382414872) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 102266662445218) (lf 9150512885654113337368) (lf 102266662445218) (lf 102266662445218)) (node (lf 5436465229) (lf 8707809035685718540300) (lf 5436465229) (lf 5436465229)) (node (lf 2072701) (lf 129755928952906) (lf 2072701) (lf 2072701))) (node (node (lf 10256777044239291973655) (lf 918841537910636588) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 3825639449) (lf 7822257249148155150376) (lf 3825639449) (lf 3825639449)) (node (lf 67626206978123) (lf 9002956941965119864846) (lf 67626206978123) (lf 67626206978123)) (lf 3457297)) (node (node (lf 87421577519247) (lf 963882481382768716) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228243487) (lf 7231763262812585050120) (lf 4228243487) (lf 4228243487)) (node (lf 581671) (lf 7231871359099246788634) (lf 581671) (lf 581671)) (lf 3522881))) (node (node (node (lf 40134926016521) (lf 3309947) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739076749) (lf 7379454317788934766616) (lf 130303739076749) (lf 130303739076749)) (node (lf 181425459003467) (lf 8707556834106585333772) (lf 181425459003467) (lf 181425459003467)) (node (lf 1135041811574325428) (lf 135251071254566) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 113809185431691) (lf 900809546141335580) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702322573477) (lf 6641584557038233780252) (lf 134702322573477) (lf 134702322573477)) (node (lf 117661972979906) (lf 6051225688587089690638) (lf 117661972979906) (lf 117661972979906)) (node (lf 14093889002893577470014) (lf 7748515314347014651954) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 12416393367) (lf 1144009973803499566) (lf 12416393367) (lf 12416393367)) (node (lf 33539064487963) (lf 7896026217641687826484) (lf 33539064487963) (lf 33539064487963)) (node (lf 120410684874907) (lf 7305649325995941199894) (lf 120410684874907) (lf 120410684874907)) (lf 3277083)) (node (node (lf 1466531) (lf 1144027565989544014) (lf 1466531) (lf 1466531)) (node (lf 1056831) (lf 9076473698983914684424) (lf 1056831) (lf 1056831)) (node (lf 1941739) (lf 8707664928194223816730) (lf 1941739) (lf 1941739)) (lf 3244363))) (node (node (node (lf 900812294652559497) (lf 734172510832263184) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12819226791) (lf 7379481339386699038744) (lf 12819226791) (lf 12819226791)) (node (lf 59928820162629) (lf 7305658327697637818380) (lf 59928820162629) (lf 59928820162629)) (node (lf 140204310192311) (lf 9002920926362240368678) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 82208726765350394861289480) (lf 837759151492251678) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 65424633258007) (lf 7895963155152276619294) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106587159) (lf 91268994875406) (lf 48934106587159) (lf 48934106587159)) (node (lf 3187075) (lf 9076861031641613434930) (lf 3187075) (lf 3187075))) (node (node (lf 120407194837147) (lf 918834390481076278) (lf 120407194837147) (lf 120407194837147)) (node (lf 1126004373065261234) (lf 11946434610) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 2089179) (lf 111060741341206) (lf 2089179) (lf 2089179)) (lf 3227941)) (node (node (lf 30239724216359) (lf 1080983770423492698) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 6567788562548890320904) (lf 46734412161093) (lf 46734412161093)) (node (lf 139104127639757) (lf 7453232293481722200100) (lf 139104127639757) (lf 139104127639757)) (lf 3342675))) (node (node (node (lf 9887652997286160605188) (lf 1144003925214478352) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16174686383) (lf 8043600154838469885976) (lf 16174686383) (lf 16174686383)) (node (lf 44535523139599) (lf 7305712370893166362636) (lf 44535523139599) (lf 44535523139599)) (node (lf 68727731871803) (lf 135251876560946) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12080873624) (lf 810740302842593320) (lf 12080873624) (lf 12080873624)) (node (lf 135801968418967) (lf 9150368779262130241576) (lf 135801968418967) (lf 135801968418967)) (node (lf 16577650839) (lf 137448483930126) (lf 16577650839) (lf 16577650839)) (node (lf 3383707) (lf 9076743949046417866822) (lf 3383707) (lf 3383707))) (node (node (lf 10478164982626875817996) (lf 963872585778118714) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12685107357) (lf 1126034055449444385) (lf 12685107357) (lf 12685107357)) (node (lf 1876131) (lf 9076689879462610255894) (lf 1876131) (lf 1876131)) (lf 3162419)) (node (node (lf 31338833158153) (lf 7895909104260166680592) (lf 31338833158153) (lf 31338833158153)) (node (lf 47834058006599) (lf 135249057988616) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114456239) (lf 7305712384087305895972) (lf 17114456239) (lf 17114456239)) (lf 3514795)))) (node (node (node (node (lf 1543626759) (lf 3252619) (lf 1543626759) (lf 1543626759)) (node (lf 6789194545579406164104) (lf 7822131139562495524888) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 48933166948361) (lf 6051171644292049518604) (lf 48933166948361) (lf 48933166948361)) (node (lf 1675405039931916340) (lf 9224317882944665042980) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 25840603766799) (lf 963877532842246168) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864371) (lf 9150548914451132366872) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436448841) (lf 5682272792713718054926) (lf 5436448841) (lf 5436448841)) (node (lf 114852675792886373586534460) (lf 129756465823826) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 118208171548823) (lf 1080958479508570156) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639157) (lf 9150512894450206359592) (lf 12416639157) (lf 12416639157)) (node (lf 67626072694811) (lf 9224434964440348983310) (lf 67626072694811) (lf 67626072694811)) (lf 3227927)) (node (node (lf 10671579279) (lf 1117004868713644108) (lf 10671579279) (lf 10671579279)) (node (lf 12819325103) (lf 8707502788712033533960) (lf 12819325103) (lf 12819325103)) (node (lf 16711983305) (lf 9224119719063502241818) (lf 16711983305) (lf 16711983305)) (lf 3227973))) (node (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062946280693858444) (lf 7895963151853741735960) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 129207314784459) (lf 6567779557548658819084) (lf 129207314784459) (lf 129207314784459)) (node (lf 69827109511255) (lf 9076599816266155704358) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 96217938911371) (lf 927848736091652124) (lf 96217938911371) (lf 96217938911371)) (node (lf 12685058213) (lf 9371702679952213475356) (lf 12685058213) (lf 12685058213)) (node (lf 48933972369477) (lf 7305604285601620901902) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114816759) (lf 7453376416366379712562) (lf 17114816759) (lf 17114816759))) (node (node (lf 1269787) (lf 918833290969448500) (lf 1269787) (lf 1269787)) (node (lf 67624193450011) (lf 693631317086257164) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241869909) (lf 9224110709665224228886) (lf 6241869909) (lf 6241869909)) (lf 3391773)) (node (node (lf 1315079681447624741) (lf 1117009266760155220) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1564861) (lf 9224065665972369047560) (lf 1564861) (lf 1564861)) (node (lf 1925323) (lf 9076680874462378754074) (lf 1925323) (lf 1925323)) (lf 3375437))) (node (node (node (lf 10403045515) (lf 783715955024183312) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 8043564126041450856472) (lf 1450033) (lf 1450033)) (node (lf 100344237589254090412032012) (lf 9076545758776975998988) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144050661371592886) (lf 9076743931454231822374) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 79724190736521) (lf 918823944785068062) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 7527055295275178770462) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 8707610878401625505806) (lf 65426780905495) (lf 65426780905495)) (node (lf 3252619) (lf 7748524331441874059332) (lf 3252619) (lf 3252619))) (node (node (lf 102815008776331) (lf 963870386754863158) (lf 102815008776331) (lf 102815008776331)) (node (lf 1548349) (lf 13288611910) (lf 1548349) (lf 1548349)) (node (lf 1761439) (lf 135249997512726) (lf 1761439) (lf 1761439)) (lf 3211559)) (node (node (lf 3691307015) (lf 1135039058432458864) (lf 3691307015) (lf 3691307015)) (node (lf 1459208065542299652) (lf 7748380183268449107976) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 132507057627309) (lf 9076545771971115532324) (lf 132507057627309) (lf 132507057627309)) (lf 3424599))) (node (node (node (lf 86321394720907) (lf 878288798956634136) (lf 86321394720907) (lf 86321394720907)) (node (lf 11879653521) (lf 7379535382582227583000) (lf 11879653521) (lf 11879653521)) (node (lf 1504246261309063182) (lf 7305793435686459179020) (lf 1504246261309063182) (lf 1504246261309063182)) (node (lf 13946306041455445753914) (lf 115461874925636) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 14228553884) (lf 918826693899681832) (lf 14228553884) (lf 14228553884)) (node (lf 135801968320663) (lf 7896017203845363302440) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401673) (lf 8707664921597154050062) (lf 5973401673) (lf 5973401673)) (node (lf 3260681) (lf 9076897071433748742214) (lf 3260681) (lf 3260681))) (node (node (lf 10537361549) (lf 1116994973108994106) (lf 10537361549) (lf 10537361549)) (node (lf 16980091061) (lf 6124949611188743929864) (lf 16980091061) (lf 16980091061)) (node (lf 1941733) (lf 9076861016248450646038) (lf 1941733) (lf 1941733)) (lf 3309875)) (node (node (lf 97318121824421) (lf 6420169582758764707864) (lf 97318121824421) (lf 97318121824421)) (node (lf 47833655336967) (lf 8707664918298619166728) (lf 47833655336967) (lf 47833655336967)) (node (lf 139654084542638) (lf 8707745998485074772004) (lf 139654084542638) (lf 139654084542638)) (lf 3244397))))))
set_option maxRecDepth 524288 in
private def p39108 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb6416e82c701a606c400085d30ffa1b5c38d882d022a134c2cb847d0a42148e7b88e910f823a4a23ec47d0f8e1f243e586f70dda1bc43f687e7109a15c435d84d70cfa148a2e9c45f06e20ee4373800d001606c4068802f005a062c7ab84330ba610bc2ea47dd800e12ec7528ea30f831af433045d3801a002c0d880d1005e00b47ab843301a6003c3db456d88ca11242e08e8689c339ec2328e8888bf1b9c2a2800d001606c4068802f005a062c7ab843305b20b2c0b981711eb207740be86f70e7e1d0c3e387dd0dda1bc43c787c31efe1b4c2b6802f005a062c7ab82dd019a003c006800108be02c438687110dae1b7c3fe871f022a165c2e784e10a3a202222fc6d30ada00bc016818b1eae0b7406980cd001e002c006847508be1f0436b87fd0ba6202423d851d0a422d9c04a8b5b08d22daa5b3cf8716e22d9c2768b5e8f833d5c16e80010e3604542cb84e10a3a11f222fc42f08bd1b9e006800b03620344017802d03163d5c219817302e2034c066800f00021b9c058870d0e1e1b5c36d87fd0e661ed40a8843906ca1f04404cf5f00ba202479ec2b51bd11b9e23a800d001606c4068802f005a062c7ab843305ba05c4066800f00023ddc1b2837102a21cc439987370e721b5c36d86e30dce1ff438e87b9106e045426985970d023e147c38093012a112c21b8f3c881f0f3c2074f87800e10547468e911d26182c7c14f858baa173c2258603012a001c20a8e911d263e0e35e85bd0bf13dde006800b03620344017802d03163d5c21982d9059605cc069800f1eb2077437b87890f8e21147bb8f8302a21cdc37187b90b2e11f421b854f08c205f43e1880f0e853e0e017802d066a3d5c1638f689f03112c21b4f779eae0b641658f7702a21cc436b87fd0eda173a7bbcf5705b20a1c1a18f5705b20b2c16e876d0b9e1ff436b882d0cf63dae36686ba83bb1cf43c681dc9ed306dc14c4f598d9e15441de817d0f1e1e4e41f873e8edb1b4c30483bd101a203c3c9443386da08a43b6876f0dda1bc43c7874303bb3d647bf417382e2062c01680d101a606c4066800f00160034000843302e6028c0ee82d302261c6c38e86d70db61ff43bc87b5051e0a2c19b8145053610e43e088091ebf024c04a8f3d9e7a08dc2338de89e7b3a5c2328e809013001402e8de91cfa3a5c2c8823703a51f063e087bf8d9e1b4c2e741dd82e200b40d880cd001e07741b28371101220cc288851d001a003c06687bf10123cf404a844b086a3d767b487b29e7b001c7358e7116af132c25c483382a21cdc37187b90871202640480951cd61194737480980ba39ba0eec00d001e05c43df8b57001600040ee81130e361c7436b86db0ffa1ed42cb87c1086a112c04a80071cd6378c736859108460fba3e0c7b70aa205f439f87430dda1bc440487c30c12117c2e847b78baa173c2a7845f0c121f0441f88088ad31f442b3c81f106505ce0c5843302e200b401780cd001e00347ab82d316ae159c1b2836906e205cc2b481510f6e1efe3df809b1cd611a473947bf9bc608dc73947b7801a00bc0168f5705a62d5c16e80d30362003c00085970f7e02c438687110dae1b7c3fe88150e3e173c08a86031eee39ac6f185910f6d1efe007800b000211d479e84d3022a1c6c36b87fd0baa10bc22f847d1ee61efa79ece6b1cda37de1e68423081d1ede7358e771cda39d43348f3c8ad300bc0168f5705a6033400680010e621ccc36b86db0ffa1c3c38e80b1022a11d420184d30ad2024c04a8df7089617522b4c007082a39b22b3c02f005a062c7ab82dd05a610cc0b880d101a606c4066800f001600047bf878d0f1e1e4c37b86ed0de21f7439f880d02fa159c2a2854b0a9e15442cb85691ed639bc21b87b50f6e1b6c36f871d0fa23d7c08a456980023d742ea81150ffa20bc38d443382e200b401780d103620334007800b001a0004110836d0136024c114844b000a01743b6876f0dda1bc43c7874302fa15a42a28f7f02263d5c38e80a30db61de43da84331bd239f4737859105160a6c0e94f7f85960b641de4f7d856a0ae46254f7b8b1e15f27bcc00708293dde30e86210a02129c2b884e10fda3dd642387dc9ee7211c3e34df79bee3dc61e784149bef3b0c11b8df69edf12b43eac7d50c421b9c40d4f6d905e1ff27b5c05d012a11942338eb89ec716147b14f698dae1ff42ea4f678b223d9615a81d29ec70b0c0e94f618cba31f27afc4ad09c13d762cb860909c2173425687fd105e1f327adc7830f0a1bb4377878f0e820ef47acc56902f93d5e00081e102261d84390c8050e413d5679684388dbb1b740014f539e561cd2372c0030dce1b927a8c18b02a202c43998f4f90621c3a7a6c8310f9d3d2e40f87b68f371e6c41787768ebb00540e246eb8dd61d727a4c3d108ca0fca7a3cf230f993c6e0018f1b03893d161468f439e7212b27a0c7eb0fa93cfe40287d29e7b108c2d64f3b895e0a3c79cc7d50fd61dfa79bc8310ef13cd616a828e9e671ddc3a9c82f0ea53cc6152828c8e0b20bc382477d900a1df2797c4371e5b000c3db8f2b903e1b72794c01503813c9679283de8f771fac3dd4f2788a210da792c7b31e4720bc3cd4f2180b2037c0634f1f83863c760018f1b8ea620bc36a4f1980b200223d4c8310f513c5e27784ba9e2b037c2374f1390621d7a788c1b504b9) (ReplayFast.packedGroup 6 0x2d5c36f8f6506852d5e0d982bb01ee0cb40e88b278b2211aa1a1c0cd02e20254225802b013a00bc0168103027e062c16c82330f6e05141b281e5045a08dc11080d10362002c36f82c3038e0f2c1c486b10686040c59387fd1eb20b242ac8aca8ffb04f4522434386ca002c73983430f1210dc37b87b30e7a1b5c0be87fd0aa21752371c6c50bf507961168233036605cc0b8818b020600b4017802b0dc601747178b5703ca08040f541e596ae06cc36f83cb038e07941d58b6a8dc700ac017802d0206062c0b882d9046608b479e86e316af2d5c36f8f658796071c7a6c3a716d53cf60d982ca8dc700ac04e802f005a040c09f818b02e208cc3db8173001e38bc79e83c105761b8c10081a90b222b2456582891d693cf60b9802b020605c471781b30dbe071c0f54b27964e2c341648f588f6f3cf43db83c1057606a407b832d15993cf61aa8b5b07821b7c0e38b6b827a28325abc2bb064603da589c39d06a920261e780088f6f1b7c0e3813d14691b8e0d982bb0402074236fc13d01ed174e09e8a108adb0f345ab44b3895e3d3438e443f865a04f216cc2d9036e05cc0b8818b005a02740008b13096615b4051843e8adb06dc09f8103005a00bc066800d00021b7c16381130e3a1b6c39987b502a20cd414b85d3063e0dec6e882ed035215b41e546df836e04fc01780cd05320a5419a8b5b02a21cdc37187b90ba60dcc006856d1be60d3c15683ca8ba73e0404d456d84e209e456344b385b2062c0db802d0002077416381130e3a1b6c3998151066a0ad414b42d99626147436f80a3048a051428881b702e605c40c5813f020600b404e800f001a00ac16c8007096615b46e981ed05c20bb409e81a901ee0a4450b456d801a1eda259c17102e61444589851d0206003c006802b03ba174c01584b310110b66081800f001a00ac2b685d305b21eda2b6c0cd012a112c016800103ba0b1c089856d0e392c4e0db817302e2040c007800d00562dac003805d16263cf470c8dfd0b7a3d7e2c1857c9e7b077479e85911c8612ce15a84b29e7b06dc7b24b13801a3dfc7af4adf8b1215f236fcf3d0a3a2dac00381450a2206dc0b98171031604fc081802d005e0274007800d005600047b382c702261c7c36f8711016210bc2e988090f6e16447b2808915be0a440e38b1295bf06dc14b81d116b6078c56f4f679e7a14745b580070a2205cc0b88103001e003401581dd0f6e174a79ecb6b00ba05cc79e800d1efe37a40078e7d036e3d9a7bfce2f1bd20b841768f77846608b41e54f3d96d601740db800d1e7a0a527afc1b705320a541b981dd1bae38641a782ad079609c413c81e496d705cc0b8810316d52dc60db800883bb06dc0ee4b6b836e003c006802b0ba62d9e1e6800896b70e840d44809879a2d5c71845d3836e38ac6f282b5052a12ce07b82e102790b661e683d31cfd05ce0c5802d001605cc16c84b30ba6318a3eec4ad0f8f10dc35dcf4b0fa1174e1a085d2896705cc25945d380020b4c270c1130e3a1b6c3bc828e8967003c005800d18e6319461e847d879a06cc23e42d982e616540b881030016003401582d8887f10e441987b5066a1b6c14c871d058e044a219c3711eb10b660db8c71187a0ad414a80f705ca04f2165c3d10011091e40f871083bb0ad414a4173805a062c2ca817101a206c4066817305b2091c0518433087e12cc0058001106610e41b287b50f721b6c371871d106a044c16581dd1eb21bdc33d88451ed512ce143802d036212cc21c44d789ae15c2259c00b00021ed43dc86db0dc61c7439b86ba887f00b42ca80cd001e0034288851d0a4212cc00385d3013610fc7438e851bca39fc35e85bd046e08cc25c84cd0d621a3221fc00d09c21edc2c8843e8f6f2d5c6f545d3800e174a387c5bd0dcf16142be45d3889606dc0068001086a1ed436d871d022a044c26982c709760a5415a8dea896700b42ca80cd012a165c259456d8db61ed421a44b3801e12cc7428e7b1cfe148e1e784ed097512ce225800d000210d43da86db0e3a045426984e1087e0f341f58591096637aa270c3cd16ae3a9221fc3cd087706dc22f4433848a05c409f800f001a148c33884e1012602542cb8433036e15b421f846508763a146f2860104660ad43648359052d13860db805d1bd239f42b68f668867024c04a84e1079e15b423284328adb06dc74d8de904660ad414b829505e20d62291c171001e00342cb85d30ada025427083cf0a4610fc232843b1d0e3a1435e86008d7705440898365068607744238788886710cc2df84488adb174c2b680948cfb0f3c24284488adb174c27083cf0a4612142b64523836e148a2e9c1b7000e0174291cde91cfa3a7423ec59108bf16f42be4433890a39f216cc45f06e20ee43738511001a002c0d880d1005e00b40c58f5708660b74163817302e2034c066800f00020b64058870d0e1e1c4436b86db0dbe1ff43da871f022a134c23e84350a3a148422587dd012911f60b887b710110b663738511031605cc0b880cd001e003423a82d9101211ec28e8521005e00b47ab82dd058e0334007800d0a46001c7c3847d01361aec20884230ba511f623e867d1cf5148e04980950a4619f435dcde7046e3a3233ec3cf08fa174e74284ed1cfd11f62348b571d3d0b66373847508be0dc41dc8545028a00bc016818b1eae)) (q (ReplayFast.packedGroup 6 0xeb450a8a2b0ed71b3456e43e79c1e136c70e422d831600b4015800d0016003c06980d1005e04fc0448f7f0f6e27ec1f3837d141a21f443f809d01ea287c5ab8a0f07960a04512822d0d0a286c31cc639030d1a162a385c90ee118e60438008845b00ac0168103005e28344fd837d079609cc1408b57141e04fc1b1836f142e28a411682b90d621ab42dc86850bf50f9e0c5802d00560034005800f01a60344017803101123dfc3db8a131432283443e89fb0ed60d7c1c08385030a283c514854d14361f141f283e7143e074c30c8c4b0b5618e23e2cc410b46074a2a6c54d0b961dc611584610ee21fdc3e2476b83620344016818b011200ac0178f7f0f6e284c5068103079609e41408273141e28942e980a3143a08a636983670016003400085550ac2156c5118a2b14420e647d981130e3a1b6c39981490cf208a435c8fad0ed53ece187864d1f630ef47b58faf8f1a3eb642388449f571ccc7c6c8310e391ede015800d03620344017802d006204fc0448f7f020602740d483a707560ebc3db8389077e157c2b189ff030e3cf47ac86cd15ba28147ce8f8d145e028c51d4f9d94ae028c5424f8d878600ac7c6821f1f3706d40f64f998c82193454f4e1f9c3e147470c4f8d81ea00ac0e48f671ee210aa7b3c3cd187e021c1f94add86c20c3c14483bd15ba0a9a7acca6301462a6279eca53014629c261fc1b316cd281652880a314d127fe4ff80a314092dae15583bd15bb1e0c41f878e959b1b440b9c4c70fb21bb4080c7ef0ae102260c5813f020600b401780d103620274005800d011219c4080830d07820f140d48173141a0c9c1908a13142a2dac1ac81e482e70f141e0832d1e7a0d645664101811205cc0c58103006200b401780d3036200ac7ac8f7f141a3d9c50c867102e2003c005800d187e04046208f9b01f10406080887d0ce205c415a80f91f3631d462a8341142e0e741cf81ec82030efc338817102022b747cd8f9c987f002c0068f991f1a0ac41b982bf142e0d0461f4fa9895a3e9e0a887d10e6b207c39a4f67805600b40818f59031600c4006800b001e06c4069802f01123dfc50c8a0d1ece3e641df8fa70ce205c407c8de51f370efc2678f9b0d5a0dc45144fa78ce205c409f81c7056a283c1ad836d142e03e47cd8c5a9ecf00ac0168f59006228640178171019a0274007800d01ee3d9c7d382b106e6285c1a08de29f4f19c40b880f91bca05c409f83e50996025402e83590a7a285c0a28a229ecf28645068171038e026c09f82bf056a03e411683e518b70d047354acf8b060fc2044c18b027e040c018802d005e03440d8809d001e002c006808918b60f040d48ace95bb284c1b4817118aa3e6c0804acf82e23d9c1e483c502e20ca4196833111962b3c56d8ac906d203fc7d281cd158a31041f284cf15a2312c2a7861502fa2b743a186b10de2170c3b7822a9f4b08ec0e88fa38b1609027cec20518813e6e1f284cf1436153c0be87430de21f0c23085c30d6228a42e28f8f8b52289262dc02b001a002c007802f005a00c40b9808902063d647c783bf02e2062c7bf887d141a28647cd80f71f3a316a7d0c5b90bd5316e0b880f701f2316c62084cf0589316e0e4820518b53e7e1b683e51436153c0be87430de21dbc11585c30b961ac45144c5b941e315463083e50b52286c51285c91f16316a7cec2b5189e3e5c61d4f9b805a00ac0818f59031600bc006800b001e02240b98f8f1efe283443e81711f36071c6208c4f187603e47cb84cf05b13e6e0158f7f1f3305c407b4f97869e0bb414c4f8f83163e3a7cac5ab144d3e4e5148615144d3e3e0b88f7f141a3e3c07b4f91840a31527c7cf8d057e30f27c6cc51079607fc61e4f8b8b7217a27c4c37b07953e1e13c837b038e08ea5b5c36916d53e160be82ab0e823e0641287849eb304fc04e81a90f6e05147ac42d9838e0dec162408985b205c40c5813f020600b401780d103620274005800d01120f041e281a906aa079479e8f67941a3d6e19380f69e7b0d941868329065a0c8c5648acb16d70a241c58f5b054d022604482d902e2062c0818031005a00bc066809d001e00340158b6b0136024c002800700ba3d9c1df8f3d1eff040c09e4f6782e204fc0d4813d01f228641f28e0508d63d962dc8f4d8afe15f25b5c13f013a2dac1df813d1e7b03e407b82c5099e37925b5c1a9027a03e407b887f141a21f41bd8279058a08f42bf84cf0afa16e47024b5786f609e41e5408985b205cc0b88031005a00bc066800f0056022404d809300ba2dac0d98b570576162c0e94b6b82e20334049805d000e2dac04d4b278b162c9a5b5c1710316040c04e8f3d028a3d345b58f59875615642b1813d14be028c54a4f4d827e06a45b5cb6b027a03e450c83e5040a38aa79ec1030dbe0afc0c5813f013a08b43db8b6b02061b7c15f81b3039204f407c8a1714320d6c1f2846b0b7215f23dbc3a10756158c09e83439502028c52a422d86aa06a409e8a1683cb2b341968a1683971d141de86f30f290226116823303660b640b98171031600b4017809d001e00ac0f280070112072c15d80f7065a0c8c0e8859103d638aa0e5c103027e05c43db814503661b7c0e381cb07960d0c7158f4d03d50d0e1f980f31482156450641e583ca10b41168237046605c40c58103005a00bc066802b012a) (q (ReplayFast.packedGroup 6 0x7b410f4343879a0fc2114c089020600c4016802f01a2034c0d8809d001e002c006802b04520d1418683c1035215642af85630aca135c0aa81530686291c5208a3f146a1b341c786790f0a0c9418f8a43146218fc1b087ef8d6e1f967d783bc8f0b291c3668a3f039628f4519836301ea28c21a1c3c9078206c404e832706420cbc36b882106861bbc78880088ddf0f341e7842a868706c45028f3d06c60d0a26bc5650abe15641e281b11eb627f45238a41147e1b342a281cb02ee28f439e873f0dee1bb43f287ef0ae2135c2808525148619c4339878514891a460af8008868b08a4016802f0d220eac1a286ee949b054c00443458ac60d1434883af07560e9c1d083bf04520224018802d01a206c4007800d1e7a3e747ac83430d9a0d8c502855f034216ac7cc865f030e03d40e4cdbf1b2207247b34a25836606d410f478981ea05fc6428c4d079a2aea1a2c691075608a4016802f068a1bbe51780a30ac628ea1a2c69104520224018802d01a2002c2b183af07560e9c1d083890ddd0b265018a8f14fe29bc366836502ea1cf439f86f70dda1e243c783bd06260b2454583450ce219d454686250d5922b626e82d714e91bbe0d88f3d1f3a3d641a189ff0d9a0d940ba873f0dda1e3c1de83130b562a5c0518a608daf1bbc54746918452040c018802d005e034406981b1013a003c005800d035215642af85630aca1a440a981550dae22b45238a41147e1b340e580f5147922b61be83cb020609cc7ce88ad0b56196450dc209061122b61398f591e7a16ac7cc8f6902fe197c63e8c4d05a607fc62f46d78dae1ede440888300111b5e36b81b10f6e3e7415388ab09891ede0d885ab0f6e09cc502834306c63cf445688ab836e0a5a3dbc18107951a462b2855f0ab208a4044802d005e034c0d8800f00161edc34889fd148e290451f86cd0a8a072c0bb8a3d0e7a1cfc37b86ed0fca1fbc2b884d70a02149452186710cf219cc3138a35148a0dcc35646918aca08a4018802d0d221b5e36688210b562a3a348c1030f6e15942b1855f0ab208a40448031005a06c40058a1b0d223e745448a248d232934006800b01a200b40188103011208a43db8a1b019a02740d48b5714ce15942b1855f0ab206240d8800f000222ac16381130e361c7436b86db102a1f3c55b82731eb227fc411836d02ea1d0c378876f04560f1c0b680070d222ae255dc1c907e51a4607c84bd0d212ae610483008d23170c14d800b001a3df415c82b509761ac46238691189e188433984ac956f003c005800d156d22ae5ab81b1157209cc7ac89ff10463cf41b681750e7a1bdc42288aa957303345ab8a67156f0f2c0b68063154b03e415f8c41188a108c2658c43188e136c23d8a92949b002c01680310206022411487b7143615942b1855f0ab206c452685ab1f3a2a2613984c505620f2a533c05b012529362d58a25950e280c5448a8f14fe29bc3268545071e19e40bb86b71f5a1cf250dc5650ac6157c0d88373079609e41398f9d1eb227fc2d5882306da05d439e86f7108a22ac79e8291115b196418248ab872a3e647b548239492028c52648218d9a1b4455247f98dea1fe23dbc22901ed1e1631186ac8ddf1b3415344c583c60c02153ca6f14ce0d8c53f42298312040c01780d101a606c404e800f001a00ac7bf830d07820f24194832d06460cc40d485590abe158c2b284c50452055407882a70dde0d8c5868b0b03962c22377cb191636072c58b42a796022bf40e58afe845300bc262808901a20274005800d04521bbc153816c8ddf0014270c1eb04b9131636686d116510a9e19a8089005a00bc06880d30362002c26282a702ea2afc55e8ab715720b461ca8fb2854f0034000873f0e821bb4377878f0f0a0ef43db82a705a213823e2cf370e391ede582839515f1131626288ab115a0022342c6ef104513161b48b0116062bfc2a2850102ee0ee62b8873f107e1fba114c1b104520ee41b481750e7e1d0437686ef0f1e1e141de82a705a22c441cc8af087732aec0518ab484532bbc0518afa839714fc2624091839605d2044c1b101a60344017802d03160224114809d020604fc1e081a9012228341978a27001a0c9c5098321142a1b441b181e510fa0f1414a835486c70e2c56e42db810a21f443f800881230f14186813f001e0034194832d06460cc45538acb15922b6c0788ad50c2e141c1168367158a02445688547159908b636882ab0f061bb43c78821077a0b6c3324229845208b41df818b005a00ac006800b001e034c068802f006202247bf87b713f6286450680f5143e1f145078a2514360d8c3428f8e86c72894015800d0016003c01680310362034c017818b01123dfc3db89fb141a08b41df82290f8a03d450f8a1b0a8e283c081800107720d8c50b8149073e1ccc2e986db01461c7450e8115098a38762aa8a22944b062c016802b027e02247bf87b713f608b41df887d10fe18e23e2c0f50316286443e887f027e071c2d1809107e61f1462040918122061a114c02b001a06c4068802f005a00c40c580891efe1edc50c8103045a284c3b885d3014628745068e1d141e16a41148a24898b13f42538571098a1fbc3ecc83f0fb11fd637987f50ae11dc61cf8771142d387611683bf031600b4015813f01123dfc3db89fb10fa21fc0c387c5810a00223b8c389074a) (ReplayFast.packedGroup 6 0x7240c347718ae23dac115cfad0fd905de0d8875f0ab628842d58a270da2155451181cb01ea287a042c02b001a0344016822901223dfc0d8809d010a0634050822b02ed1bb654987ef151508ae1398771045616ac2ad87ef0dda29d454f86d106c62a0c1bb876b873e0f2a376c10f14f21bb41e583ad073e29f4536863f0ba6155453b46ed86321b441af8385077a29ec3c786150dda1e0c155422b84e61fbc538876b0b562a5c368836304562a023b5c3ad073e2a643b58a808ee309cc512888b0ee229a23f7c3a514051dc62d185f50af905de04f81030ebe294404f818d036216ac530855b14ba043c52983190da215542b08a5f14c618fc2e98a55108a09e40bb8a488ba70c6436887ee810b00ac006800b001e034c068802d045202447bf808903620274509808504e61dc45018a151f2a0244114802d01a206c400685d2940709cc4fec1e304b9174e3688363142e08ae1bb83ca810b040c0d8875f0ba6284c2d58a270ab6288404283190da215542b08a23145618fc1cc822b108a285c3f7c3610cf21fba422c37709c30e741e5422b87320c643688279141e05de1b38fb0810b284c2d58a270da228541b18a171442021450f81cb1c3902165138a151442191c43e85610cbe0ddc042809b82fe05646268c3f190902160c38d911b7e30fc1f4808503a5024604d83c907820c341148089005a00bc06881b1013a002c0bb822b141a22044fe809f031a02845178a3b0f6e02441b48a31063e13823dbc6cd0bee291a115c30d013a0ca4191833104561dbc1e483c109c11dbe1e483c11e211bde2c281d089af0f241e283c104ba0d540da8294845706c426b809f031a2bbc55a822b15ed135e5538ac915b62b2c56383690da20e44048422b86d21b4404841c781460284508417781360cb47ad409b820600c4016802f0056071c04d813d146d026e0e382290112040c016802f01a2034c0d880cd001e002c006802b027a283404f818d014228bc51d8103027a27f44408a0d013608ac07b80f90f6e018c4ff8a390a9e05dc3a186f10f8611842e184d718820afc2c28415039d135e07c80f713fa133c5028415145a0db42a686b1148910561388240845722046158c33167e16440e881cf0aaa0afc15a827114820f2c6188545075a0e7c1d28177148e28d4519873d0cf20b5c37b88450d6d026e081813d110208ac04d805b082a03e2115c3a51466043c2ad8a3e8137040c09e89fd01ee135c51a836502ea1d0c378876f020604f44fe888101ee135c51a836501f2105402e8823145a026c11583e50b8611aa411c2711f11135e1b980f906aa0ad46c383cb07ca09c404d441590120254164c3e50855071e1148089006200b406881b1013a002c26b81c71432027c0c680a114ae2a1450180f714960efc1d6839f074a0b220f6c05b0011071e41181c709ae08a4081802d001600ac52c805b03da0e7c0b5855509ae071c07c8229104600ac005800f005a040c5478a5900b607b41cf816b1f0e0efc06881b1001a105462084230996133c53f8c43188e02842a98a88882b135c0e380f90452208c015800b001e00b40818a8f14b2016c0f6839f02d60e941228f87077e00bc068800d056a287463a84151f21287616181b10aa6287453fc9fb1f3e283a50ec0a114e2043c54941ed82061d7c53f83c3144a0d341ce83a314a607b42d582050ab6197c50e82d705a6317a50eca1d1ec129660b38169073e15543afc75f0e3928161b98a7e90472a3c0e384d7045200b4066800f00160034015882314b228140b5816700c6155413983cb0aa62a92502c27314090d161e6827306892966081875f0e3a296453fc55502d5296606680f910460dcc456806302ca28141098c41188a132c2678c47058a16ac2b0855b05220d4c32f8a53189e313428d8f991545287616e8c52940b0dcc1e549ff87ca11b2456c55502d1208e5ab8a668ebf028c05085d28daf0eb41cf83a50dad1c7650e809f14b11b6e3c783bc838f135c1148089006200b406881b1001600345028389077e071c50c809f14ae0eb41cf83a505921b5a20ac2d31eae028453841c7951e0a6c50284d7011200b401780cd001e002c006802b01f2071c20a8c2b18660ad426585ab186230d42b0855b0db6197c4568c388db70004163828b0ef21b6c38e875f0232044c26e809f1872078417d8c2c882b03e420a839f074a2aec247842a882b2adc07c41c789ae03e45478a05078608a4044802d01a2003c005800d005610546158c33038e0b0c41183ad13fe29fc2d485bf0bf129fe04e806493ff0f341a24823877e06c44ff88231f3e027c53f441581f2033455c839f074a2aec6c381c70586024c003842b09a2139c20a4abb8786289426783e501360a6416c4ab9819a2ade6d183c3144a133c1f2809b038e0b6410f82ed03d92a3e26b80f69517043c5384a0589ae08a40448031005a03440d8809d0016281450c8a03013e06340508a57150a03dc525ca8b16ae292a545c27306da05d439e873f0dee1bb4422878f04ba078c2fb8a6f151e1b347b582cd0779281626b8229011200b4007800b001a03dc08180cd01f2281461582bf056a0f2c618827303fe30b418082d314a7285404f8a52940b2d5c502809a9513136c5494a7f81422962502c3e51b0e1e1615f82130795135e081802b02790d16512800883db)))) (q (q (ReplayFast.packedGroup 6 0xf4c25b44b587a612d2209c3cf082510461e7841089730f4c25c44bb87a612ea220c3d1088111261e8844883d306d40f4444387a2110a223c3d1088d07ae0da81ea83cf06d40f341cf8366073a0e8c1b303a107360d981cc83a706cc0e94295836e0a52149c1b705251c9e1e687268f2307ec1de87910ecb20943b247f98d2e1a4a3cbc3bd0ae21fe43cb478d8f1a0ef2519c197018928c62498f70908f016406f80968397065c0e5471180be1c423b9c8470ee528be1a086828dc31b8400140ad819e02b20dfc2a5037d1f863e5880f0fc128b629b8448906b201441a4a2b8a4210e23ccc1970255012e02580c48e23065c06540b18316007c05880031e561c42397c13308421e6439746298c5215f2510c27b01d1287609d80fc853306dc17782990742049250cc28301d528561c286ae8c131b4c3044a118c561ab2506c27b048115ae2b581070d3e06443a387248e4f160c3934a058b4a169c029446187ae127c23047178ae21c5c0ca469f8a06041c097417d835a0db4036817c8a931b3c2a486190d3d280e0018f5302911ec61e984cd09711e663cc87b08daf152c36b471990221fdc38c488f8b0215f23dbc5510f6e223c34f49fd8366002244dc55106e21a7c0bc888f90861d163fb8744911716342be4883879e15f214bc1b705720a5a3a8c3cf1e2d1bd637a8750907b161c2f3482b86823cea414c42500a10fc62c883f0904306b40be480d863206b4286812e8ecf203c3b346d7835e1b5a394c8250e511f6e3c883bc8f0f06bc09980dd0e2b1ca441287148de71bcc3ed42df90560b7c37a8786877306b40a1817b877205ea403c31d0cca04cc396c8290fee1cb23fec06100111f4e2db85f88f6f0dc40be47178e8e1fb2378c6f10e2d1ebe4038747908e1d1a3d1c16100111e3e1e6858907e51b5e09986d702f91e26101875e8f073ce41454769826a04a21ffc3ff07c10e261e683888ebf06cc2c781d08713133c1c4473f845a0f7a393c42907dd1c761f1822d845a070a37cc2c705151bb60d68f848daf1cfc41f87268d6f1bc440645d3810200222a6c80f0f5d135e37a8768871316341f94363801e0f7a1a2c05d00110b6e41f883c854f00541f187a50dd60712116c75b04531fac3d141e5836e0d4c14c41cb80be05ba0e3c35702dd0636257817780061f4c40286e081a7000c02086d501a320bc37c409b89de3dc2048c05f0011022628d84ac810b056c0c34031877a199c3428790805f0ee40be402d806200b401780d101a606c404e800f001600340448229012202140bb809b141a027c0c680a1145e28ec44188810aaa15842ad8a41148e28fc0878a33064a0c7c5218a310c7e174c51a815907920f141e0825d05c22c4a04dc1770362027404d81cb031a02843b7832f06420c9c0f2822d0ab6227c53a8a6b153e1b441b181c7150508b63b7832f06420c9c44d8a6914e22a5c3688363038e2a020f2c76f065e0c84193810f14e2223c5328a790aaa29dc2b08a7d0c7e174c0e38a6c83970cbc19083270362284c50a8a270da20d8c0f2887f013a1dbc0e3c1c702b3056400441c786420c9c26b409b864205dc0e38a530e3a026c04f810f0ab6297204dc177038e1c741908a53065e0c9c0d88a191426289c368836303ca026c50f855b0aaa28840e58a228137071c38e832114a60cbc2ad8561144228ac32f864d013621f419383c5030e36fc6c883e905b6074a0bbc1b1013a0cb4191833102ee0d14050833106460cb419480f1045a15541c4855b15fe2c9459082a716450e260878b0d15f22c2458782a78a7e141c30b8acc845b1dbc1e483c5061a2c7c57d8b07163a1b44283861706c608b458a8367054e2bb21a2c76f06620c8c196832907920f141868ac915962b6c368836301e2079456a85070c2e08b41b38ac5054f135c0bf8fa482ef05dc0d880f1054e027c578810f0ab62bd2153c55515b62b5456c855b0da2072c56b417782ee027c0508af282ef2b1c0518ad2810b02441148089006200b401780d101a606c4007800b001a00ac0428f7f141a027c0508a2f147605dc3db80f5054d05de3db8177054f28f42aa855b1482072c51f41c98b060fca0bbca371102040c2ad8a3f021e28cc1d28177079609c40e681c902fe31042658c470846136c62141c99b0e132c6c684db084636220bbc881146e0d7c1c08385039a28b43fe854d14720f940c08d86810b02441148031005a03440d8809d001a00ac7bf80851432027c0508a57150a07240bb422b82b600220e4c37d04e60f2c1d28a6f021e156c543417784e61b5c1e586d704e60ddc1c28a8d0d9e27f4153408580560034005800f01a600b411480911efe0224081808502ee02840c681b1013a0724139837d07960eb41cf83a50b560d142ad8a99150229c454b864101ea2a44283822b0aa62a521a2c37d04e60f2c1d6839f074a16ac41086ed0aaa03d41a28a75153e2a845418a9b153a141c7cc822a868b043c53981cb14ed072604f810303621d7c2ad8a5d01ea296c2aa8a5f03961b442d58a6082ef06c404e81770fde2854139837d07960e241d6839f1456285c0e485ab144e190407a8a1f0a0e08ac2a98a2284571b3429f86790ae208ac35b41c986fa09cc1e583ad14561b343f78a15144219342d5865f01ea287c0e58a230392056c2988789068a05fc23641c986fa) (q (ReplayFast.packedGroup 6 0x130c412501b81be01423a1c8430e8a05e2378c6f10e8540667b8879f08ea3ef280bc31d0a1a199c413c6090d6e209a80acf410959404e169828a9467017c51950118aea15dc0f6500f9eda1eca806c7530385402e28e84aca01300541ef500789860f82802c77d0515400e02d817f013140063a981c49057147c4154fff85361fda7fec7ed0ba13fee0c5801f02a23eac08d4ff98aee15d40044f51803e3d427fbcf2307c50db602e846508890b2e03182ca82f706b41b6807502f53fd600a83e29fe7080c0e74ff19e8e12aa7f7c01114a53fb600a8f249fd7161c2be4fe98b6e15f27f3cf2307c13f960da857c9fc70a947f0c0150e391e0e15287829fbf134c51e4fdd898612a27edc1b30b1615f27ecc51b095d3d0e7a1828a9faf146c5824fd5840607a20b2c16500113f4e2dc88189fa316ec2224fcf830e0df407e4fcd86ee061a7e5c38104813f261aa83cb05c208340f54fc78a7212e27e2c3a51f870c8c1814fc18196031413a80ec94ef091453b4fbf863e0c127decf4b08693eee20b84129f73067412a80ca8e171c2c3de4fb7858e2bf27dac45107c610dc7d9c4bd0a2212e27d8c2c703d53ebe2d586349f4b0ad44554f9f802630ca7cec53909753e6610082e103d53e5e1e981ec9f2b0f4c0484f918dc21cdc0a54f8f802e30ca7c4cb290d1d1b8e2de82570dc53e162618620960f0b5414543dd87ba1e7c7a5843508ea2c1c7b84f7f80063c8c6294f7d843207427bdc13501f93d9e10c842715891f963f286b89ec33d2c21b4f5f856e0a527adc4d31ee13d662fe8283018d3d5e25e851109593d4e16186f687bb0f7420b8413160f134c5834f3d801e2c0a79bc5850432109c2d84f3389563cae20b8f1789a6104a788c20503d1387620b8a349b7f003c5e04d9189de30e26c4c00f00321b726c3c5bd15a5314e22883e2987314ac25d4c35803230ce36e8b031e96295a3cdc79b051930c61478b578efa1b8259fc6950d1a0de43584b2986fe1ac2592c5f10b692c8e192866e96430b5c1474b1f836a2b4a185c42508250c1e18583c1060d2c762c1842307dd2c6e28884b9163312f458bcacb07c52c56265852b0971295e52b843496230b545d64b0f8b6216b4197866e961b164c2ca8e4a81c303840494b0b841a07a2524c17f102a03e407f834b06a22922584cf2307bd2c1e25587d10f9a3d2c791843514ae0f72582c7c7095d2c0e56583de960316f44474aff841a0b9c0f54afd85360a2a57dc4390d7612b2445c5bd11152be61288af7841207a2534c51d14d12bd616b8ace95e710a451a4af182ee12aa577c4bd09592bb6792843495bb108c2084a7983e229e256dc74f07792b660db8ad295af1f2c2b84ad58846104a569c3cd1ebd2b4600a800d17b12b3e152828a959b16942fd4acb9e46000a564c303158f0c8c0934ac581be014a55fc13500a92af616b828a957707bc0f54ab9802e1ba255bc119156b1c843704aa5826a013a551c0170dc92a86372877f05152a7e37487bd08692a76145878110052a660cb80c2952f0d244554a959f3607a40ce8a9386420c12548c6b70c112a2e1a58a8a951f16f434a86930d8a153635183ca884315c42a68420951b16440e94a8b86a20f2a544c28b150f187c3f18776950b1e041454a8384a207a21b1c45106c52a06067807a94ff2e9c0078d3494fb0ae44184a7b89b2137469b4a79801a070253bc2c71f3529ce253843694e31fec537c43909a611d47b84a6d8a3a1044209847509a629a621c86bb0ff520be28e882e94c710443e884751e9610e2530c0190dc9297e12c81e894bb104420b83de94b7124c2084a5987061ac252bc41708ea1042388c2590e21295600b80cf00161b74383807a94a70a94528c28b14973ccc0e24a4986520f2a523c79f148b1fb42ea4a4380220702520c05b16cd222e1e6888a947f16f41e78818947b130c2554a3b826a03e2516c6970c06173244dc3cf107f06cc0f6483186a622aa417c7c70ff520962558f4707c5207e30c828c903306cc7bd481580b605fc0b6480f879e07b2403c4550869201614787ff8f021ef23fdc51d095d1fde0bf80fe8fe71adc2b8472f8a161cba017c1ad005d1ede0d687b68ddb0da437646d78da2201a1dcc5450771142628486d68fd706b444d4433835a10ca3c5c06314591a7e0d7869e88c3151c23044c586421312333c6d10ccd05e60d6817882eb06b40ba46b98d9a1ae235ac6cd0d69035e0d880d681b306c406c46658da2199206ec1b101b918163698604826706bc099412f835e04ba098c1af02611a76367869c8c0f1b4c303474f8fee1d3a374c78b0dd11e063c587808e771e2c39d47238f161c8a385c78b0e151c0e3c587028e731fac39c47098fd61c22380c7eb0e011f2e40787ca8f87203c3e14599904a16623efc8250fbd1f9e41f87e68fe3201440c4737900a1cda3f6c81f0ffd1c1e40f87068df720c437d450f905e143a3f1c82f102916663fd85988ae31fcc2b847958fe215c236ac7ed0ae1143e3f1850e877b1e541de40038daa000a374c6e900051b6636c800294730f3478c418f8356063a0c8c1ab0321064e0d5819281b706c406d41958356065237bc1b30ded15261b5854883930f340e44a37836a3e5a51ac3cd159d0b6619382d887df0f341f7444587a211121f6c3cd07d90fce1e683f2896f) (ReplayFast.packedGroup 6 0x463e650918b998a165466a51858a6a40668358448994315fc6504fbb84523fd2650d16d22e2328480c8fbb097a33ac8c28cee9f77406466b8ced2316345468384ed232e2e7c00d80150dd21e947dd518b802a1144629879f1e9633ac67784ed086e45ce28884baa03345bc679801519ae33b480c8d0722e633fc152918f195e13e489791930b3e45de8bb828aa2e744e465780250dc23cfc256851b0a3a347c4188cc0a03300542288c530f4a1e843c08f3f2032462c6735019a27232940129195095a32ec28d883119ed32866628ccd1996334c6688ca1199e13b48cb8b8f001e45cc80c5197884e104a650c5770aea130c650800f171e109c53681ed196d3286629879f1e96411c23a903f194200947bf51958a3a3cba8c9c0150efe08a47ddcfbb07c1464601286e8a31f00548c6c02516ae404a8c5c2a50e3a07641455013854a404a8c4d00d0eed461e20b8427045a07c45cd518589da12da80cc4512032314a8c1ccfb08a233fa8c0ccab08a232ba8bfc51b22fb314c2288f619ec21e7a8bdc0150e3a07c45c951798afe337a8bbc2c70cb945d626982c70cc619728b9c4bd096d45c602e8ff8a2df130c67950e388ce438a8b6c59719ad45ae3bf85110452111c8b4c44b1fe9459e26d882aa2cb0a948b1c3410a3e3d128b0c60d04b9457e24290baa2bb1ba43eb90aca2a714448a9515b99b245662429089a11211228abc4852211455601384db15e1454e2258446a2a3088404c514f8896105c581514d82ee12b2885c1af22150b4636682d0806306bc01850bd873a42f20bdc54f02f51cbe0d7872e8ebf163c3af508ba11611123dbc3710f6d1b5e0d786d6a207009c8814fa386423e8a7e8c4631fa1439e0d990e69503002c54047eb8d9e1faa898c50d2261433e2a890cea29716342678342a163008c85850b38a1a42ca819c5b7206540de2db9036a0b3161482c478b87a61e2a262c3a5098944d62c59134a187162c86151498b220fba8a3c51109a612ea8a2c3830d5d450e1e78fe4a283182c2d7513f87860f24180513d84a23e6a89dc2ff1f3544e617b8294a26f09c412e46db835e0c5c36d5135846e073a899c2650c1144c618e8666a25f13e4209512d80262c5a895c5b71fd51f5615287d5095544a602e8446a24f15fc892c60b0b59448e35e8694a243176c2fc511f8b6e182c2fd511d836e3d362db8f4ca23712342245119836e3d327b1c74f109e3daa233c5bb00ba119c22346f183663d8a06ec6f101b9445e10c81cea22b160433485aca227160433485ae80630c74286803095231ae4548884ca2231e54887c7df09c5442e082831115b60652864c2f5052a0bd435e865b065607ac17a86bd0b7a442c1a790c9221b08241e5510b85ea3da2864c34921920dfc149510988223dc420b84d3214d441e2138a6ca20b0d1c4555103835e06ac26d8114a20306b40d58f90a1ff015407550fd80521ba287dc2ff20f543e600090f78316044a87ac38304e208ea879c5b90d291e9e3d3840a9f4f42fc28f8fa6a1e316e43508692a0e7003c83950ef8f7a10e2876c77b0fa20a3425690eb853643a625e80fea1cf08fc48a50e591560c7c7b450e38b822cfa3afc39d03a641843af50e18b7e11221f8c3cd07e115a625685690d013f468458fd0a1bf089c5214fdd89863d1c7ee50dd89ba3cea86dc6991edd436626d82d31e75435e525828ca1ab19a431850d382f206443a3873ca1a30e6c0c950cf86e21a72866c5810cd216ca3d3cfe70f4d432e37d86d8a1930d2434750c78416424402b50c5864e0c7c0f550c3846e074a860c2b50ded42fe28f84aea17b0f2c1a38304a177109c20842439442013a11fc23f078e090a85cc023216f11ec54f4fa387920f1418f81d11f46073285ac26f0946182238ac31d0a1a04c438a80da889f11342278794a1670c7433250b18042005c5ed50af8abe156425d50ad8a3e12b2855cf9b03d60a547b4839f04e60c9c159c2b3079542a629e855509ce3dc2117c235045e0f2a853c4ab1e8f3d1c1f04a1186fe2842852c061090e1112851cf710aba17fa850c5c10af9427e2df848d088942762f781e6a1370be47cd509989b612aa84bc2030b0a3c440e88ff3212b07ac1d2831f1045424e2c881d0a1230c8c0f5508f81d2013a846c4c320ad422e2aa8446a113154c7b8508788a60f7a842c51b15f5420e37d879d07c142060e98327039d41fe10a81d0a0fb080c83c507b84b23e6a83bd077007d41e60e7837b03a141de38187a4a0eb0344386507388320f7a838c32d024941be28d9062a0db1554835c55b097541a626c8a68a0cf14d425d5065841e07a2831c4390d7612ba830c32120b5417e2b1905d8aca180282dc27906ea0f2a82cc2050b65415e1f190559e8e12b2829c5e706fe1ab2828c4cb209f12dc826c5530971412e35e8658a0930b1c094504788a210d2822c5f9017a17ea32ac6551645410e27884b69fa3118c7e845e38706178c3575041830a03da81fc4f91ee140f62ba85aea07715dc2d750398a6a12e281bc60b206640d61d685f8a067182c2fe50318132025413d80eaa05f03fc816c0f920570ca409e49758c1617a21aec20d05d207aa1adc35b077e0d72460c8c1137a05144ba50298efa3cc2813c08f00a540961f190238452206a810c781051908b600a822d07c1407e1cd86b8a03b))) (q (ReplayFast.packedGroup 6 0x45ec27c909d0b2a337c2288cdaa2f700548bd9180a30733146688b8f199a003c00d8cb788a230ca38ed197084e32dc8ea801509a61c740f78055026a45b48c08d1522f712ac3eb86e9004a335a38ec01509a61c740e1875b1e8212ac68acd1508a2343265bcccf196e29b46664d1fa2f6335a66ed0230c3d2af666e85951a3d16863ac877d0eb608a400a8ff50b42460455e9182a2df09f41418096a2db3fd4886c7a11e7e12ac677509da342347e8e98d189a2f154c2244cdd99c2130c66e4d0f81d6024a67fc37b04792a16162837d01f116d6218916d0b6a2a1425e904e950b15fc5424caf82e2053a542cceb19e6164c8b8829b1ff2016c6578cc719fe472c542919299ff00546878d1f19fe3304542834103d63cc40f79188995f431414d82b1213a32bc51b8fbc995f2be46878d1707960bd46578f689a1f343c67b509d99aa2be417a8d1ba3a20f2a688cccd19a22e3c228800f162d343e00a86990c4233b440d822918a532d610682e103cd32be2b982570746079c2ce85fa995b1c043ad4cab804e1b922daccef22de15fc2da4ca786e60b122dacceb22e20a6c84e85b5194e33c46738d0f19d9329e57f82b105e63da47cd81eb073e44322dac015195a00542da8d111a3632c48d58c528b6b00542da91b3194d16d62c980150b6a32bc6558cb318a60bd4864879f1ed232d42b383350a36477284ec5770aea333c6668cd108a207b47bfccb719a714743ee4cad9a2a32b468680271efd16d62c980152132334c3e6875b10363c8c0e1861f07c216840f78663082e0bd432d909d0b69436e28d90daa3bb1a6434051db838a1d5e2ea87ed0ead3ce679c84aaa3af1064116516da2da33aa218d1d7086147665ab828ca3af12f482791d5a2de33ba8e9c4c31a41474612b8f9a8caf15cc32b86950d1a0de458951cf875a196a549cf9b152607a28e6c20f03d532f61ce8cbca38f156c224507185ce41c40f54cbd873e3e6a59bc6bd0d192b8e10581ea8bb315cc2fc85d90d192b861d5860094cb2cdc570810714c929ae65e8ae3020a29aa65ec10f0212284a218ccbd086247162738f7119fb155425d4b2584ea03aa206c40d1649168668e8c531a2510c62bf8cc7002a10c468485a11a3533ee16381e68b4315dc2ba800900ba33f46884431886232f42d08cc699f307bc0f345a1a39615d42bb800900ba47341ae8a8503d63e6c10485a1041e197432d84f1075a04f482083ca950b00541638cf9054a47143108a85002a0f8414591c70efe341c20086e499f333e467f8cfd19f547368d291cb99d647262c98cf4a38f00541458a510efe172c7dd5005838640143ac4a85950a1e928e2c81b103a08a43c08ff50516460a8e0c23904620f2a7decaf90795345e68385931a3933f62288c531efe1e7c2038fbc997f1acc32d4cbd886232fc2bf8cbd198e470c6868d1707aa34548e08cfd054a343a8e1c57300ba45628abc6eb0f0246ba65eccc7002a15dc2ba9157197a34440f68cc3234f147453684ad082e3d1a687c01518a611443d291a70e3932f68ab8cc707aa15dc2ba857f03da470468787a50f421e0479f84ad0956134c20985a303d60b1c5678cfb0a3a32f2687c0151fea0f848c184170826104426984752352343c5348cc0a383463c14a82e1237a109c09e91bf89a203f28dec4132377156c2085157998e00548ab51b9854a46ba8dbc2ff03d6168432e51a78f02469a65fccef0862331c8b88cbea35b1af432d4cbf802a15dc2ba857f235a3414683845118a61e7c7a581ed197e46d628e8436a35b15fc00a85770aea46b46888d1b18a61e8479f84ad0a3a07b466151ad802a15fc2c991ad19ce0a948d9ccd323631d6c3bf91afa34e070a653d183194e46ac7fa51ada34a0a5468e8d1305e6314c65991ab8f423cfc84c50018ae6112c8948511095a3dbc3e685cb200146a6152801509561f543e687531e4607142e58ff499a708a47a08cd2a34f07bc7d8828a95772aec0e151a585ea0a528cfc2ff23271af40f585a10cb5463e1798294a1c71af487151798b3e19728adc7d70f4a334e25583fd07c132e600786e89943334c2618cce8ea3198c30f44319942463c00a919308621d442ca8cb89a031ba43eb87fa997312f46708cd90986337427384b68ea312f46908ce31a16130c68c84b701fa134c277812d1966009455b82c705a60a5468044319942463c8ad9193233e32e421885950ea2026c651475199b600542bf8cdf08a2314c3cf87a51e961ba421a801908ea42ec5c8443199c615fc218409b891e026a218cd13002a34742288c530f3e1e947a591911966026c3a884750a2210c265cd17919ea165426980150aee15d466d8cdd1ee2104c23a841707c21e7c7a581ed1972468e28e8438a2f346842ca8cdb19ba12ac00a87cd1e46314c8bc51a19a26346400a84ab0f9a3c8c629857f1a39467e66c91998b2a342a8add1931942456c8cc85950ae601746708cd9098612148ce8cdca3333484685919f0986139c68c515ba326463c650915b2332134c2ca919e960f0a94583519f8ae6017468584850892103c2cd85570bf146668ad91990b2a15cc02e8d0b090a46762948448a33301742b985951a1634642428449088a144422591990951456e2b9805d22b5464e6509192a33704b402051938b2e464a8ccc7cd1e463fd28c9c59319c5) (q (ReplayFast.packedGroup 6 0x7c66f52bd89862bea932c02524c948fe1a0851f1b1144261a08eaa9b1300646c486e1031a1cd43be923e95f72bec88443dd88a60f7295dc51b14df1ba40c687bd14dd1e5e2268796957b130c55e4f759eea1392929c5ab0cbd459626191649e8f494c7a352b989a60a6c8bb4f4789863d1c80552b78a3a396a95ac6970bcd3f9e20b8fe695f7146c23a8afa977f07c45df52b38b2a39da958c341255f2c8400f8b56a55b350416b8e36a5570a3414583411ac20b4c71c4a5d8f4a1ef452e52a98b2a3652953c2d305ae397a952c29b1e3d4a8e0868150a543121c7b8529f803e062c94ad2950dc14a7601282d318614a6e14d85d0a5331a5c34052978a3e0d0491ec01f031648f437051a185364682823c49314be411c2d48410a52b1c8408d52938cd2196a948c6610be63dc2936c2c724d94a3e00f885189ba063241dc4dd1e722c823dfc341051d1dce7b586f5832a1b6e37a88508ba319a431a424985a60a3c1a0824884cb0b0c37881d10442175434b85ab0c65092601282d3051e0a2c19b833b053607440e981ef044207843df85d10baa099434e883b05b61dcc36d90f904914a362ca8e9aa517004c8f852898cd21962943c7bb250b148421b4c31868230c28a2c66903a64514318507d804a32da7ead07d1faa080c7f981eb03a209c41d29283a18a0f2a940c01b186549fe24990baa12b121c85d4f119e2208140e89095039d49f60a8810b051d428e1d48300a08f124c12c90a294bb411c2288a5c8cfb170433e527b8b7e456293cc5bf0af949d634b9274a4ef0d046f95275853618da939c02123e148a62c29228a2fb14748be527189f228c2937c2e715c549b619a828ea4d70084374526985a62a82933c0e5079549961698c3094bb11d452e5263830a0f2a930c6eb0f0246e2018c6210c3e1b3c018525f8afe3a32806c1ef201949762769196a40b15fc902525b8896402277dc57f1df549662428f70a4af13cc51844678a76119a92ac01f0dc9494e20b8a6ca4a3124c66b402f86ca00ba088c111051547868f0828e9ec33d841f14a718a3a29c2927c51d0dd229c63eb87bd14e14936279924b891e3dc2924c53b088d03ee0b880faa48f130c919524585a6393277dc5811df5490e0128b168e3b1c741f1524187061a3a91dc451247519f6297867c881b10348cb523f82a2043c147523d8e6e054291dd1b514da1ecc584c417161148e65368019084e2f8a91bc3a504b948d60c58fa8a2a7454c1f152338dd248c63eb87a5157948be7fa9153a2a612b2916c3411d2548ae045804ea453160470652278b0238d2912c5811d1d488e00f86e8a443117490fc22714a9422624390889e4f1474793521d82ee47ca90dc2830502014a90cc4510f8d43be23d917121dd485e2c08e74a42b136c80e52138896211a6ffc5851bfd48462cb8d40a41f165c719520d89b61fea905c47b0161092e3b9824a880b10143fd52098d0a44c2903cf41236148162c08ea6a40715fc74f5201898645528ffc5811bdd1f1e28e87c72017130c8054c45802a004c62251fd80fa1c243ad51fb8b023a628fcc20f14bd47de1138f1aa3eb160c73f519388ba089c03e407ba32601ea8f9c4c3213147c622e8b16a3df102420090a6a3db30f40098de4a3d709fc07451e989b634c28f3c2a523614796719822718a1478e7a780aaa3c3054439c877ea3bf0b1c83d51d5803a009c5da51d38b2e36528e8c02323871b948d851b3a02635628d5c12d022546a629d8448a3431a5c8ed509d803a42728c9c1ef019a014a3fcc5110ff218828c5c0230dc94626169828ea30f136c8c1c027031946061a08fa6a2f7037c0494215842a0aec0e6517180461ba28b6c6991f0944362618b16a153083c7fe4ff19fe23fd279ec01d08323cf284ec027175937fe2c1857f1bfd40b626191a89ffb0bfc0f54fc98ac219627bfc20f1f613cce3c088389e5b009c26d8d009a2b106426191ab07c1344e2618cd18a3a4532667c51d1ea9330620586e90f592aee26d8a688e3b3ff43cf45b584ea0f2a2d0c449088a1444218c44b20ad08b621885b5045a15fc38e8cc106fa168425e84b709de103481645a18e3a33041df90c5053615dc2ba8ccf00120174663801519a2026c2d08305157533462ba8577001201740f684ed097614ac8544ccf8562330686285770aea0b140f68cc105da43147de4cc183d63da41048cbd1f911c762bf91d50e39295e3ad82290f76295c804471da2e23fe402d871d002a33b466784131ee2105c23a83e10f3e3d2c21a84391a2a114428e8cc0999f1c748b88ff900b633b42698015221a45b41f08c531a2a105c5368cc0881b42ec10781e903d619542064ccd84523d0455ecf3307c11c766688ca1199e470c66684511ff2016c7bf422d8b6a10c42bf871d045a12f425b84b909da13bc28891712316344c23a90bb1579344e00a8cd70b2a344c65984391a3f00947964d1182fe03e255ec01505362af42ca8ba31a2634740f881c30eb608a43dd8fb4957b005425e84b90a22337c66d8b911946114400c8f2e845b1c748b88abd053634448cb822c9a2313b466b859519e92af6662859519aa13b48cb8b8f00363442116c22d08251c767fc805d00b60a6c38e9183157a104c8ea822d882e347c1168cd7230e07c42288b9e957b0a6c84e84f3157942762698d1f1a2a) (ReplayFast.packedGroup 6 0x304c007933106820f649148cbf1d1d0f6628e83410986402c3e38569265e458c7d487cd07b21b3c30a882b035604142878599089d304e33e851d246648a46099245097a17448f882c31c21491633f8cd100324cc2919c51d0986402c66887d10fae006439a8781264e4cc233ec51d0cfa003c77e858122d648be33f84bd23e145ae2c093031c213bf60098e8f1ca7130c90c900b0fae1e04729828f05160d0414d932b1dfa430c6484e5382060b4c9228e532686375233ec51d22d619f4261900b19a21f443eb80250e6a1e049938e52a3f7168c28e801523f648bc6099233097a3a4c8f8c58123e148ce2c0867f1d2545de269877f22ed48be8b28e9298273c041a08d891826083c0f582c710560a3c3bf873925461b928fdc01522ea19f48b5c5810a3a45ac25e85d1053649a472991f186824ce28b5c67f22d545d600a84c322ca45ae66880251ca519f6780929d1c9d168e2d1867d22ea45aa8d6c019246545d68ba91ad0b0a37a28d6d175079e37a40d9845ea2eb45d493091fb22ea0f3c0da845ea2eb00548ba85811d32130c95f91aca2eb00548ba9231097a130c74c85d1053649a47175175802a45d28d6d0131c5d45d68c88e2ea2d7168c33e8e8894a316e45285169853646ba8a9c4c3054a187c255917505153d6e3eb87a522a519f67ad867d090a3e0c2cd84108cfb19f47ad515987a242242be467d8b820f442be80050cf94226002927aa00300148444f5b8b820f447ad8669111e001482585531fbb12248704a518cd2160435090d5053629447bcc2c72359294600a828b14a21dfc110822922d217aa7adcfdd0b0a1af474784c31eb601846f384c31ef13f7635e85c107a215f40d980051d1e130c7adce8f1bce17041528f5b066a1a5434785110d2e3dba7d8c55b0cc13de6152801524be33ac00f91f1162e40046334f5b854a3d148b58f3099431f5c3d2922e8b47168c6508e9c99b70b0c665c2190ded32861e885bf1942223c00291591d2532867498485217632842618eae994316fc9948ccb0fae33dc6508bf89997121425684ab0a22134c662cf7921c1328600792228b4733142c285810b46493499a45a38afe16042c285731996121465084111ee2168c2698fb099970d0428f8ccb268e42b42619224998b0d0428f8cc519b632fe7ad867f8cd20d0428f90ad22c61f443eb829b0ace1e0486a828f0d2e0b1c65f867e9eb712f499c4ce5831623aa66dcce117ba336c2618e9899b70d0485692350fae1e0414782c720f633b25eec34117ba130c72b82d310560a3c269877f232e298460c4bdd8682147c85692350fae1e0414782d31cae336c2498a31217610442698bdd082e003c7ee4ce186823bc499a84c3215a458c3eb829b0f020a3c37b82d3040a3922662c3410a3e04fc66283d10b7e15f4143835b12f219a42a985570cb133162df92f12286121485d85bf265233142618ce105a638d2670c4851eb620aa662c341215a48d43eb8f3f0f020a3c1698b91001e00643704ca1a1764ca41a0851f198a32840c5918102a2134c39a8ce50ef64622662c341215a48d43eb8781051e0b4c662916519c14bc61a0851f267e332c84b8205268a130c9788c12a68b458c14d86f699974c341a090ad246a1f5c3c0828f058e41ec66591651a114cfe1e883410a3e4cfc9a29347215a130c7279349267a323a9a4c01324c94d1e08187d10fae159c3c0828f05a649148ee8e4ea68b4c349a1c3410a3e42b48b187d10fae0a6c39a878121860a3c1698c57268349f497b533f86824cfc169828f0efe3d0485684c31c1a005493253359c0e45947784ca189861294650801526694cfe6ea91651c9d4cf602e89fca46b0d0428f9234a677040c370877d25554ce62e892ed05361a5c99bc28d1e661a0299ac3410a3e36245d05333836a1ff61e887fca14719a42e8865d0cb20c7c8514ce58986393c8cb92f117c5121e67284871ca54cc6708909718294cbe28f8341215a1f5c3c0828f021e3ea2996c00f17f14cae7298e1120263c027d8cfb110554ca60309088a64f0d0493e53258b2639da991c4d9214d4c860108ca8a63f164c74d531d8b263aa298dc5971ba1429e00a90a6a493170492451a98b8246a298cc2c31ef90cce10e8332a62f009c59053158b2637c2989c5930b2e38da988cde71faa2fb2987c01916414c362618e8ea6170bec12a8f9aa6133a342dd8e88a60f06ac0d781129cc7009c3744ddd98ba37748618e62a60b377c7be8be4a0ab4154629530385863df460a53019be63f545fc52ff8b263ac297ecd011d394bee2cb8e2882ef05dc85f52f9802a1ba297bc0130dd14bd628f9186a5e7069406252f1801e3622977d1651d1d4bb6334862ea5d716547635245a48a35d293ac77d106a49d414652e9821e42fa93ad2750d0129ee7078a7b05ae20aa86ec2d721b94b9e2df888ea5cb086489a52e38a3a3a72970c5b70bd54b7e28f851d1de94b7628f8ef4a5b709fc075500da01a1f3296cc60b0b614b5e1908302a5ab003c5e84f3989ba130c79c8af49643137416b86e1031a1c843be811b028e2c82969c2d709ba20aa968c01f2575498600a84c324c248c2967c6a10c6d4b362af9258a597130c75652c98b2a38ba963c205039d4b1600b924ea4d300949344a61801e2982961c18b02a14b062298c32a57f1e049184cdf804a))))) (q (q (q (ReplayFast.packedGroup 6 0xa1c08183071c6e160401285691d36143c37484bd24d249943de829b06823c9c75892cf1d5115a616983cf0ad23ac42e0888f20024b3467a818b11a915a6169851f068220ac91e84d3254233d2124cf1d14f104460858249098609940888013002a003c1ec84dd05ae12ac3eb878105160a6c2ca8dd119962f521eccdf10b0a06cc5fb8c71084e086440481cf0102014a088c2650492130c088810b234e0f64964850f1cb10f6626185c107b2137416b8825253e112c85283db19ad143e0128cd11d350f661ec8e37079e130c0128df10a1e4cf463843d987b238da287d2f724610f6626192bf202509960858e910b2a38b2124c10b04920f64132800f0a1e3ab42ca85691cad143e00780130b4619f40d985950a1e317233ed15f179d0f6e0128b2087b30054132cead07b2099459043d989ba0b5c94f930f17ea42546794265804a0f6472b4261804a493a124c10b1dfe16547274111821604441328013002a003c12484c304c23ac42ca8e3884c3147c1a09235215a43743eb8781051e0b4c6718ddf18be3d9c5f2424984ca0054009811102160f6c12482610b47388c64d81b30a1f0174404426582220f3c085850f04ca130c7a385a3036616142be85bf17ba3a722d1d277107637c2287c10b04ca459479c8eb084cb042c756826189ba0b5c4158eae84933c249698f0a82230444085826109864b7c12484ad22ea394c3e68efd08a63fda088c10b022209940d9844f8b0a0cde1e8927884cb040c53d8e1084c33bfc9698f008493338477a4111a5de3a4a085c5a304c2042c0da82490222005400785990cd2160428e844f08a23c9c19b8cd30f662f2425e8f6d04ca4162088c249021606d413085a30a3a0444287844f0b330f3c580450f8cd2160400c8a611a0233443bf84d3097a19747db85d0889f113c19b8c108223160428e84511e4e41548ca87b9097a1df479f85d10ff60a6c0884337841e07a40f5911306ba0b1c17d82770a9a0cda227c5810d424bb419b84bd058e29440f5820f0b31092608581b504c2168c1248015001e113c1e78f65081a19f45e7850f1e21113e22793108b333c445e44249821609842d182490b3200649274599836a0f3c7b2840d0b3219f690c8bf28b3348ec60d42498216168c2cc8249089e4c442ccc019261a3342124c10b0b462fb410781eb058e3a3c3c1900a821709842d1810b002a003c12485810cd2166433e867f08a23c9c66987b9097a1df479f85d125721fea33fc67f147e376a33fc3cf1fa6441c5e0467d8b020b4c33e851d05a60cdc3508a3f1bd916662cc82d31baa336c5ed45998b02147419b86a10b3219f62288f2719a61ee425e877d15fa17422ccc5811c164c6460843378b024bb486a84bd05363d0a124c10b001e005413085a3066e09241e785692432374419d8e328493003c00a82490b0a15fc28792191bd9143e2c29107179d0926169800f002a004c00082492432402c3e787d71f1a1e04145829b0a1e37b47be8bf28a1f0f3c2dc8fdb187a2f0c8cb842709a6046c08c818b025a406c6634249802a143c75384511e4e334c3da87b30f7213047c68f131eda1df41248dee8a1f0f3c2dc8fdb1bdd0cde085800f002a004c2d183371c9e315c6ea8bdb2432086489a8e4c889f16142bf92292432382a19bc2d3002a004c2d18e8f2432402c3eb878105160a6c6338e8d2186379a085c2610b46040c0858581089e0cdc8d384bd25da1a8491d8019004a337c93f8be0866f040c2d1826102160cdc227c6690b020a1c6808cd109a612f432c865d0ba21b0418f8300866f0094716410b84c2168c19b810b1e8e0f3c1ec86e90f7a3c9c6f78ea7067706cc7b2410b8a3a113c261900b054a33443e887cd0fae3d147b787350ea63c8c3f187810676070c0e28ff50c3e0a2c18d826708a6042c219814a889f493c1ecc02524710cde2d183371d1e130c90c900b19a21f3401280191e4637547268bdb07c60864229913518ad0cde28e8e8f0986402c1528cd10f9a3d1493480190ea61f8c19d833716a22d4c0e181c50c3e0c6c133879084c3168c22782610b32143c00783d90b021e5c98043d9889e09842d1850f001e16641ec8eaf243219f498043d98b46113c287800f0c760f64536842717e9166600a850f8a1e29b453884270dd200645fc450f8a3a0d04538873b0f0249f43744261889e168c130850f001e19fc1ed87970b321e5c2c0851d0ff612b426984bd232e17441618bd28b331f447a5851d0b311e5e2c0851d245d19fe2d1844f0a1e147431d900b0fa23d2c1ec85988cfb16142bf8e208b3310e423a90bb26590f6680587d70f020d048c483d887b73abc009851d068216641ed91b50f721cdc3be8f3f02a24ba41474599a65e458c669882b053611441698ddc8a1f098428e8f470a1e160433e84bd0ba247c414d926905863782287c5991d5d098628e80150a1e09842c086690cfa12f42e891f1053649a433f8be7003229848bb8d008cff465c21384d30b6640343fd467d8b0219fc66880250032441c5f3450f802a3d1a130c0150a1e130425f859916f22ddc733802505a649949348d010dca0cec19b829d09a61d6c3b19197183a07c453c81e104c21e5c8ca45998a3a0d049328d890ad3441c5f1450f8a3a12b466887d10fae009439a8781264e399a227c5a30a3a18ec8fd867d03aa) (ReplayFast.packedGroup 6 0x2e8c34b914b0b9a38ac7dd8800983706d42bb85931c6e1d4433485b303de1be44d281b31ba23f842678e2a8ea306d40db8e290366374471a82a50ea224f41fc83fd1282156c4a247518aee06d40d98dd10df238d40db8e29054a1d4471589a50b2638dc002857b01ea132c7188c1b064e0b141bf83730d8e1a3c71c91631b2a30760b3855902d9306e0da81b71c5206cc4d285771ba21be471a82a50ea238ac2658e310b2638dc2bd85b30b62198c33586030c16187c1628e331652206c40b881d06e61b1c7a087ed0f021a3c25685cd1e6219dc71c49a598361be44c483f907fa26942ad89b88ea33fd47f087a103de1fc43a885b2983706d4397d1bd1c591be639781b50aee12f41a18e2b0b2638dc37c8e35098613a471846f9836a164c71b81b31ba215dc1a18e2b002a06dc7148b79222a1744334837f0c1a0a6c2d981ef064e070c1e587590d921df437c865a8e5f06d42bb84bd068638ac0db84b7082638c471684c30b2638d471b8b790e5e44542e8866906fe183415e865d05fa0f2a609c46507dd30460da8008815b091c0564be785721fda40cc219218107d62df8c1117ce06cc0fa800f00260b4c1e88597068a06cc5c385850432206422f81d1191e324414d84c305161ddc3f1861f0c42198c34c8b53191930460fa848517ce06cc007801307a20d1485d8b8097cf165c0fa80150026042c6f3927b00ba018c6154be189863d6a0fac5bf03e9123624685a083eb07d42c281f503660f442be4bdd82fe343a0fac1d50b2e07d25e9c39322152f461e890a0979f17048c247b78d9e1eda5d1c58121a92de62c092ec96ef06d47cb4b6b893644ca5a9c57f22812d462dd8fd09577018c924440f80c646a218bc0631b2907d618b801916a22aec2df83d10216103c00280630dd248c426181f4881f121422484450a22112c20741f5911e363a0f9c1f503e62daa5a8c31716a22aea207c18d1606134c20b840e96a316fc16981f1200a0a941e8810b24f60014031888f1b592aee1e8810b062e2d4400485770b7e006453086e90efe165455d4b5180c63692590c17f02cd0c5e18b8063021636948af8bbc862f0c5c93d8de6862f0f44004927b062d0f6614d9268823304641ec828a862f38b42bd8103050e00948c6831709a613743748ca1097a3a3c3978e90862f0b4c0128317097a0b4c012926907b22ada397c57721451c8e0bf80f6862f32848538ff10e461e0424f811905160c5c3974afd8a62112255dcde71c5a3a448098ca124d23a3c25e929a94f700547964a51879e3c6251fc5b90b0e450a41dc37506a91e5e350868c8f23105c92d478380e200fa33fc06124f515a623d8aba860b164c70b41118b262fda085c305001e0054088850f0ad20c1400a80130222042c01384db212e083c8e682c70cfe48346f4467f8f9e3e3408d8119025a013c61e80df0316331a2b4c111060a004c00a856926660f4400781b50cfe42842c28bc28cff0c14007810b09b619fc0c5918117f119fe182800f172515a61e881b5212e002402e8c3c860b042c98b8f2d060a19fc74d43058f06042c18286690b0232ac8aa877f097a174414d85688f07042c33f8f2d004e136c0c6851f1d390c1633f810b1e5a0c1233fc10b0cfe16043c1920117ea15cc01384db08321ba40c68b030f5a1444225840b08ea11023c1c5810222042c8e682c72402136c94f933319e519fe1e88111036a042c85092e7240219fa360c4750b7e110233fd2f51d5d04460858111262519f62c98e368b47164c6ef41118216044400785970cfa168c2c28bd504320744161801318a238d47179135243238ca33ec10b02220f4433e85a303664b9a2d1c5970b4519f608581110b2e003c5ea83d1021604442cb85a30366161410c90a103a20a6c33e84c31c6919f68b18e388b4700546e84111821604443348581004e32ac8aa877f097a174414d933b0ad33de414543d9853604b407e411182163cb40888305a4023a62088d1550986136c013818d0a22044471a82d3253e33ca088c3d100c200242bd911a8217042c0888305002a003c1ec83db0b4619f42b445a3890e2f421ecc305001e00540888bed212e379a182c11107b20c142d183db261e19f61e781b509ba0b5c4158b0117f1168e182811107b21034987856997ea4984287cbc3090f1614788430587b2042c18283db17ee00649278e9a87b742ec2ad9196860b0c14085811107b209948af933307b64a5c758430587b2042c1829223259648c2182c3d90222042c0818287090e143c00c8bf7212e0c1466a92611a41143e7568d131d350c1685d8427041e07a48e680bd074a431c1824487821604441ec915f266634845d184c323590f6e691923f17450f66088810b07b2137416b929f164200641ed8bed0b0213740818287212e083c0f491cd074a0c14862866d0b66105c31a84bd214e379a1edc3db17d909961e881b504c90f6e0889097041e0f6c79c8de687b7297c68443d982163a42132c5c1111d0446085811104ca005400783db07b2137416b882b0b2a38e451f8dd087b3003c00a801307b10f6e1438103060e129427d8e9109ba0b5c4b0895f10562c048b542658222042c132850f09ba0b5c94f83db090e38bc6809251003242ec5ea4487879e121c2e09089111d121e1ed84dd05ae4a7c415848721762c8400c8be68a1f)) (q (ReplayFast.packedGroup 6 0x156c2ae86950696448435848c18aba1a323eac553238d19463ea81b5028a154c0db8e290366374471a82a50af60cd446089471836276c34986131c72276433a832b13ba19443374c1b86fe1ab457ac55d0d29230619a81b5028a154c3ac8e31000a15ec2ad855d08921a54717851b1c711cbe19a81b50af61a5c39747d5836a051416c8553036e38a43ac8e3109a638d40d98dd10af612ac3ea89bd0fae1a5c3c08f31066a1cbe33b86931c710b660da87591c6212c4715814509a60b640d98dd1097a0f9425587cd0e5e00342148bd48eb306d42588e2b028a132c82644b185b205142698417036a38d40d98dd10df238c425884bd209912c60da81b31ba206dc7148e3505b2105c0a284d30df238c400a82a507c21e943d087810fe218844608f31028a12c434b81b5036e38a40d98dd11c6a0a942bd83350d2638e433b8759128d230682681448eb30cd40da81b71c5200142bd80f5096205b43498c1a8df3130c853414585b2105c0da81b31ba238d40db8e29054a051471580150df238c426190a707c21e943d087811e7e1fc43ac861e8df306cc0db86f9036a37440a28e2b002a0b6420b8e351c520a9425b84bb097a03cc29583e10ab214b43d281271b2a1e0495546f9836a06cc6e881451c56005416c84171c6a06dc71482a5128a1be425e83e10f4a1e843c08f3f0fe2187c33187591c6212ec2ab89510cb218fc71b4759836a06cc6e881b71c520a948a9828b0c8e38da37cc1b5036e38a40d98dd1054a12dc4a184c31c61051637c8145036a06dc71481b31ba238d41528759128a15547b88941080638b23acc6f9028a06d425b8e31036e06cc3ac82c5063e0cac1948af5025219746a084dd1c6d1d662bb83f3036a06dc71481b31ba200142bd837b06fa0dfc1b985570ab21a3c0b38e390a7a36545a88465068238cc6288227122105160da84b71c6206dc71481b31ba238d415280050af623040a289470eb20b141be837f06e605b43498979183736541a08e388eb306d40db8e29063e0cac19481290eb2258a0a2c4a7028923060da81b71c5206cc6e88e35054a250c46082c5063e0cac19481290eb22572460c1b5000a0df41b9816d118236520a2c1b5036e38a40d98dd11c6a0a94002894515ea0b141be8373118605b44bb81451b292bd60da81b71c520c7c195832912be04a43acc65d25591be616c842905b20f940da81b71c5206cc6e88e35054a00145ea800d0e5e1ddc37c82c70eb24ab43308f310aca1afc2ab833502de4aac6ca4759836a00142bd812b0252158c2ac80f3128211244a3893f085e38ba397c4bd036a06cc6e88e35036e38a41528577000a15ec3a987e3038a188411086970bd638cc2e58227127e314407a80988df306d40db8e2903662b3c6e842d9836a06cc6e88e35036e38a4152857705b224f43978bd50df2104c4a28e2d185610647158343097a1d6237cc1b50df246ec71646f9836a06cc6e8872f17aa06dc7148e35054a0b6449e857708321be4715472f85b206d40db8e290366374471a82a50aee00142bd872f1c560fbc57a855d0ab6157c2a98411128211247168e2f08f6335c2fc80c50c163c5257ac577036a1cbc7158343097a0b640d98dd11c6a06dc71482a5082625147168c2b0eb333f471884db09b2350471b8c1b058e0a2c3bb87e30c3e198c7e4472f85b206d40d98dd11c6a06dc71482a50e5e104c7168c2b0eb233f47184759836a1cbc2098e2d05b206dc71481b31ba238d41528945002a136c6a08769026a0b1c02a81ef20091cbe0da81b71c5206cc6e88e35054a0b64397894307aa13440da81b71c5206cc6e88e35054a0b643978943002a15dc002857b09622bd402a81ef03863f843ac844b0fe2111c30f8e2f0cc611442d6860b1c652bd60da81b71c5206cc6e88e35054a04d42748307255a24e2397c1b51c6a12f4261904f1c610b660da872f036606dc0da8c8f058a0f1c6e88e351c520a942bb82d9144a16cc3318af51c560d0c25e80f30996187c718881b103a3d043c0909909560a2c6a084d320912bd60da8577191e0b640d981b7058a0f1c51285b30cc637445ea800d06fa38d471482a508322bd407c84bd19ba0f82647c577064e0cac2d94af5836606dc0da8e350aee0ca407982c513120f1c2618a251c6216cc337904320550b660d981b7036a374471a8e29054a15dc6478e2b002a2bd40d981b7036a38a46e88e35054a15dc002857b00aa07bc16c821d058a0df41bf80f9097a3f8422580990bd6314422e8e32991f15dc37cc3ef08961be257ac329026a03cc57a87530fc6070c0f785b30cc619bc30f84c318ae38c257ac1b5036e38a46a081b31ba238d43bb87cd23e62bd47188e3718af13a425b4c2b927a25041fb89449837158c0954b0f8aee2c3a2e6c1b50b2638dc2bb86690b9a12f42e881b50af606dc36386590cb6156c27b831f183517360da85931c6e19a42bb857b036e173426785d1057a1b1c32c865b0ab613dc60dc601074a0c02412c6c70cb517360da8e2b0aee06d42c98e370cd206cc6e88ff50f3e1fb46158fe103de40ec3018b531c66173434b862f002a13347188c1b104930ae0da85931c6e19a437c8417036637442bb829b0ba213342678e311c56429c60dc4d30ea31b1c32c46f9836a164c71b81b31ba21be43a891150c06182c7198c1b0536) (q (ReplayFast.packedGroup 6 0xb1c4558335029a12dc25c80ff01fa134c2888377030e04d478c8b451ff62d0a0a6c165215e22ac1ce8b49035a06c40d582c7099613345ac8b6d029a12ec2698655155e0de435886910e623f3453589f5027604d41e58b4501c64a7c5a14731836e0f4c0d781b103561cc40788a2793d61cce03f80088e6306b40d881ab01ee27d409d92668d23004c00a8b4121862d2a0a6c4cb16b222ac19a81b7169206bc0d681ab0a22053439987311f1a1c143488b43156203dc513813521f22d12558c3770a560d62513c8ab066a03dc09a923d16891a461e981ad03623c640048b4100c2004c03c8cbf16c105960db83d3144e22ac882883102ca1ec425d84b916da19543568691155f06b40d58aad01e22aac5588615155d2ab60d781ab1f26284a513c3d3035e06ac15882b905222db466a85390d5a2dcc66e8aad01ea03bc25b8a1f145219543098a26955b06bc0d681ab13f62ab455880f30cea12dc2ae8ab299bb06dc3d14cd5852212ec25c80f50abe05aa65fc45320a22d62650c51d2201326e02f80f7070229aa270c31f09c1323e35085b921e2306e2ab868e966f0b94156829484af095c84d4243826a090a544c4cd209d1f1614587c5022529ae0c380f694cb0bcc0f549db94d629924dec2d3151126964d289bd0a3a147c77349bd9dd2148477249a59b8236f428d8dba933f267c6c98d8d0a36362a4cfce1f0a42147c709499d933a39846cd85211ca926764ce851f0a3636624ced2b71b3d266e27882f7025512ce259811a931f0ca4092497182ce0e9c7b448c78186158c063489786c20c543c64843850603a23cdc75f11551cbe1d2869d84ee0f2a328c57f0c1617a42f283830d59190e2de8b368c57114c62845eb868249d22e6c9a121ce171c4ce429d88a610da0a2c1b5053a154c2aa8f711c5a155c0a28593251238da14ec145036a06cc6e88577000a15ec32884471c5e0a7434e84bd0e5e133c2668e2b1c62146c71c85eb053618c43508e3308a23fc44cf85cd09a6190c7168f711f9238da2f5c1b5000a15ec32884471c5e1cbc0a2869d099a38c428d8e39036e38a40d98dd1099e38ac00a829d0aee18ac318869301ea0cd42f590d68c5706d4002857b0ca2111c717872f028a1a742668e310a3638e42678e2b0c561a844d2893e8bd706d40d98dd10aee00142bd8221013217ac8f2472f8ca2266c34e84bd036a00142bd84471c5e05140d98dd1099e13347158e31002a11442568e330f9a3c8c1f08417053a15dc892469d853a06d4002857b0ca2111c71781450aee06dc1f9862f0c6a38ac1bf869d08a611446288e330d421cbc40a84b107420d5a397c1b5000a15ec32884471c5e12e471881450aee0a7431783f31c561a742288e330d4238e428d81b7108638a234ec1b503663744328857707e638ac00a829d028a18d414d862f0d2e12e471880050af6111c717899b0a36147471c8d950d4238cc8ed8221044e400c628429d8ca205140da81b71c5206cc6e88577118e105c14e83f31c561a7414d8625112e266c4d090090e5e1e6a44bc69d028a18940da86510aee0a741f98e2b118e00142bd8447137a38ba34ec1b5053a12e471886510aee0fcc71580050af6111c7178145036e38a431b869d08a611446288e330d4238e428d87f7108736541ad8cbe8d3b06d414e84b91c621944002857b088e38bc4cd851b0a3a38e44c78d94853b06d4002857b0ca2111c71781450c2206dc71481b31ba212f4311862713b6266c4d0893f0e5e150c14e82a112e2133c2668e2b1c623fc428d851d0d3a365442088430e521d140bc88bb01e2055444b869f11bd276e0a28623118e06d4002857b0ca2111c7178577099e38ac4dec4511c6616942f248c7836a051446387b11c6126962288e32931f05140da81b31ba2189435087f71c66314411390e6918f26940da80050af619442238e2f118e146c71c8c1b028a188c46048c7836a306c26981b31ba219442bb83ef1c560054002857b088e38bc0a28611095e266c4c787cd07ae114c2288753137a314471986230bd6276c11081c10f6e07bc463808b00a621c401b8bd4983706d40a284131c5a164c3348e368ca306d432884bb1c62323c71b8c1b193638bc65081b5193638bc32884bb1c62323c60d81b71c5200142bd812b024e0c8c18183a9073a05bc34a8d951c72147465fc34112f132860da8563034a3dc466b8e2d08f613644d34c9b800a15ec244844899230e9c1814c8f828a194436392888cf7146c33d4c2b863e0c943184c1b836a35040db8e291c6e0c1c95684dd12bd27661ad87d586ae0e840b44651836a19440a287d5229638aa3eac1b5089619443ea8e3109a606cc6e88ff1097a26923eac7b102891946269844b036a06cc6e88651097a0f947158ff50f423cfc2558e3109ce13a43acc67d1c5919460da80050af6156c2248e2f0aba134c0a281b71c5215dc25c8e310ca218dc346829b1c72146c25789dd13b61f5c33a90208ca306d4002857b0ab61124717855f09a6112c34b86511c72146c257882f0fa236542b3816f066a1a02328c1b5000a15ec2ad84491c5e157c269844b028a1a84237882f1b2a12c600282d982fe05a20a2c1b5036e38a40d98dd10aee00142bd8e35028a134c2588e2b0eb238c416c83f30aa61944798877f1e8212bc3ea8e2f0a361fec71c8d951182) (ReplayFast.packedGroup 6 0x6bc0d881ab13d6215400481ed00ba2d245b085590a3a27ca33bc07f022e2d140d781ad0362195417382f9026a0fb402789e9040e498a32ac15f16de10f62ca8b4c87d306bc0d681ab10fa21fc39989fa842b06bc0d881ab13d6013c0dec3a725ad057e03f8117168a02145b281af03620b1c17b82ff05d60bf45aa8b4d026a057c5a581bd042a2d0c01083ed13de0fa4267869087db03941f682c107950fa60d781b110a6215400481ed00ba2d246508b60842b04d40d781b101be01644298855001106f65a6813502be2d2c0d781ad03622d0400881bd05360b0414583cb0efe07345a180e313de03d44f441cd80421b920dec13502be2d2c5a08011169a03f407b84cf16b206f41e58385174506f609a80f7035e06c40d583c714d606f413f885313d6215452641bd80aa013c20b80e307c22d0c93587a482cb0e041e582790379057e2c782c30de2074407b822f1eee054e13c8fca80ff2db40428b6500fe12f42618af316b101fe08b8b45010a2d940d781ad035601fc17b8b6f02ca057c0a981cd0246287c07a89fa839b06bc0d6919716ba136450380f51535059608b8b45026a045c5a2807f05ee2dbc0428b65035e06c40d589eb13de048c26889f1105213645ae415f822e2d1403f82f705de0b8c5b6815301ee0fb40af818710621ab4591819b1559057e1e388451155054e08b8135168901fe5b68117168a06bc0d881ab16aa04d40a9829b054a03dc5a5816510fe27ac4fe81cd02be017c03f80e882cb045c5a28b6d16aa021409a8153053603dc1528b4b042a03f40b28b4d074e10f4028804f042213441e583e90702074a21ec0f707da2d040e683cb0702074c2ba85910b1627f45ac8b690166004c9398b42839b09ec13f81cc87db4104933421586423e8c915821482a7045c5a282c716aa02145b2813502ca2d34145877f1e8212ac25684d3024e0b1c5aa828b0ef23d3c0d781ad036206ac0a9887b13d221e400480b31686008405480ab048a11d47b88b5d08f62d842df905c82a714441638b5505161df41f6843d039605fc0a98b4316820084370801300222d6461f8b4a887b14445a4851d0a3e2d845b985c1084b159434a43ed82aa0ddc5894165822e2d140428b65058e0bcc17382ff05f22dbc5aa8b6d026a0fb40b284d309b2465c5ae416582ca12aa1f6cb6d097a130c07e80f916b20df416283cb0b22080c7f981bd84f6013a0b2c7d70f020a2c152814d890e2d2a08bc08516ca0b1c0a6811716b205941f681bd002a004c5a58b410b1e162c02d805d16da2da45a4921916c10fb60038005035a06c400083ec82cb045c5ac8007000a06b40d88165037a0fb6012801f169a2d0c9998f1900be2d845a08b4908a6147421b870b00f106f655a930682cb045c5ac801500262d2c5a08f7d00b60ad45a4810b16a9045e08b8b5d0852440c7c687cf213212f451a4117835e06ac2128f17022e1c7c7c68f4b0f9e12ac25e83ed0896104423a843d086a2d820a6c08516ca06bc163814d036a30444048575079a2d747ea8b59004e136c5a58015156d05360428b65058e2d340a68b6d037a05945aa41bd804a4c1c7c687cf0ef20a2c809829b169606cc7be88090b222d748f98b58829b0b1c5a68025260e3e343bc814d05360ae41458b54829b2d340b282c7010a2d945a68025260e3e343e7877902062d540a6828f01fe03dc19a84bd099e04ec2568b590602144408583a702d62d220b2c1b7101205862cb8b5c829b0b1c0428b65169a00949838f8d0f9e06bc0d5814d02c212f407884ab2132134c5ae88091ee2158c43e4161858e2d3401293071f1a1de4147833502060a1c89f8a1d06020e9c0b78b4906822a3c5b9414d8a2212bc26984db16ba05262aa8f70810b05345aa8149010a2d2c1528a8916d9056e28881ad0356056c0a58b48810b0214665415f81ee03f40d781b1035627ac093807f0caa29ac1c28aae82930b1c0a68b55010a0f4c0d681ab05161dfc39c815f16e605845a28731029105860d781ad035604d444480f7142600240a9814996920d040a4415f858e05345aa808507a606bc0d881ab02be2d1409a888901ee284c4f68009016601fc091815320ce01920afc28b0efe1ce43bc8f8d035e06b40d58731022e2d2426981bc810b0a6c0a68b5507a606bc0d681ab058e05943e2808501ea21e44fd8731168a0024091815f02c23e745008a0916e6284433b8a0a810b0b1c0a68b5502ca1f1418f829b1f8e03e45b9837d010a1cc45a2408581f23f1c0d781ab208602140da8c9110f902160bf83d3035e06ac004815902a6021450b8a230f6219dc3568a288e6306bc0d587308f8b0a6c0d781ab026a2d14398c7c5004a007c0a28f951685059614d814d16aa06b40d582c71692059407984b90a22052c39a877b051505960a68b5516920a6c0d781ad03560b1c0b289fb0abe0a2c3bf8739037b45cc0a5416587a603d41be818702ca157c25b4165835e06c40d5887d144d053616381651692053415881bd0e62061c0d781ad035642bc4fd4731835e06b40d580f3026a12dc25c8b4509a6144408b8fab029506f615a8b4b169206dc1e981af035a06c40d58f19168642bc39889fb13ea03cc09a8047096e2d14553800909a64a7c04081bd15511cc60db83d3035e06c40d580ef144d1a4600a8b58829b05945a481b707a6)))) (q (q (ReplayFast.packedGroup 6 0xa946c04fc9806a23f25f2c2d705a62f927e2c0371129251e4b18947051225e27e0c59717912f6e5f2859317b53efe1a08bf890cf00cc01c8866921b1dbc2fe48f591ea06ec4864fbb87ee16d27dbc8f9007225527d5c8f90212240a7d4c91907ee246a7d1cfa312be04144724fa3820e042446a4fa1916e230c1fb88bc9f2702f43b7407f836623e47b3807f12c53e462ad8d889efb351c6a784d91a953de644081d7110d3d9e487808b11653d0e0da81b725ad1b6e0c886db0d69185e30b83190cc93ce61ce8fc29e2f165c7634ef78b2e3bda78ac005036e0d6c1cf8d0e9e2715ec3004f11a2c217e277acef5028a165c9258e909deb06dc73b8f111d4605140da85531e2614742cb8e9109ea3bd2789c55f0aa606dc73b8145000a36bc0b783351e2649946af859709ea3a42789c1b31be200442588c709e2305142cb91c51d213c2e0da857b036e049c777812b0c020c8c1d483029e03257c1fb89549dff3a4477ec59702893be6139825c9deb0c1c6af82d312c53bbe0da81b7024e3f140954d2b836a353c6958ee98b2e35da695cd2b238a35f2695c1b51a9e34ac00d8427176d34ae20b8423084e35cc5db800f1606123c37484531ee229c4614855f0aa612c46954ee7806a00cc49e85ab11ed253e4f189c10c2e253a733c279144939861bc83569c3f00140d9823f06ea387a729c27d0bf9393e00a8c529c3f025413d823c9c2f39cc1528ea69bc306cc13c8de09c1706cc6f0c375047517761c181b30bba09f411e49d9800a06dc4ec4ddd892e10bc23f4dc586ea05b26e1d2371265370601281129b7b4b8c7524dbb9b4e146c6d44d9f800a06dc1b989d89b373ae42298eca9b3331942288c689b27165c2da4d8d809a2892037c06d00de24526c5c57b0bf9199e2bb857b036608fc2f2827d04750c6e1ab83ec84df0c6c33340db84de036a66ac53903ca33544184d898aba18023d1c1b507a60bfc278812b0f4612ea040c135048602040274d2180c201746114d15832e049a687c16906ee0d5a684c2ff09f233f67b884131f3607ac2d585f70cbd338609a81268417081c10583ca99bf16f489144c98992413a66ec3d31ec9174e1e781b30cee08642e98cbf884e014a650d3151bcd256e4ac895b00110ffe00083fe99371704994498788f641ba4c2c985130e15f261fc4c31ec11f7626187dc96d3374458cc5971bcd2b7e276924a956f13c48db4ab5801e3452559c2f71ed11f6e36683950fb505960b285852292177c2d84ab180be067c7e04aaf879a16347f24aad8b723f92554c47b08692a9e2428adc90f306dc43c4a9b8a3610da548c86303ae217a420c5bf108129de30585e6949f06dc4474a4d816229dc94f4a35854a280219dc3d3067528a658c8fc6944f0a6c8ec4a2388a62c5a50fc3d31e992876290923c942f018484f4a138a362142508c01f03163e42507c6e917c102b605686dc80e701cc3724a0b836e2f42504c5b9079a2b7a500c0111e3527f60db809093e70a9480249f1a19600ea4f7d0cb007d27b600581cc93d7002c37448558b7621524f4c015038523762c292c691b300340f88f1e91af130c8eb48cf9e6200345ab48938b723faa448c16906a921fe2118a3490f710bc0c646e783661b9a43cc3cf08bd1c3e1e781b30e1d092600d824890ab0f447ed4841836e15f216fc2df0ccd1f162c287c4905344f47cd83ab07951f9e2298f608f8b1bdc82d81d28f3714443d8473385ea44f2398c37906b11c2610286f68d2309fc07646778b0a445a32ac2911f7d16d62da8dc325ba3bba2dac56f1df214846e2456f8a3a146c6e445278fce149a1ddc3f709010ed62b783bb076a2a4221ec1b7036a0c021f6c891112600221f4c3a50b690c2e13d823a8557236c46e8008842b21047c082aa82cb16440e7415f919a233c004415b91ae236400441238702022c0c3411784ea17fa07cc08d08dd021628e814a80ff06ec4cf4077822e2d1409a807f024612f40d781ad036206ac16380fd05360b0c15c8b4b16aa0a2c3bf8709010a21f443f89eb00120fa45a0801100f201dc2258221044e2da42c3878f16b2114c5b085bb00c2210c2f44085858e02145b2807f024612f408b8b4501fa0ae45aa829b05161dfc11482c316960b0418f80f9074e05941e5815b16b2005480281ef00aa013c20b83ed05060f7c5a0844b08ba114c5b48b610b0e16ec2f4415b81f216341f981af0362066c7e7808d10a61a42091c15f16de045c5a2843d042a2d2c33b808516ca01fc08b8b45026a0c2c07e84cf16b2195417382f9024629ac1e5820700aa105c85384d30336049a091c117168a195417382c716aa02145b2815f16de08545a58135061603dc17c816500fe03f42678b590e621dfc14783350cee2d041c2818116920d045b987330246056c26c8b5d0f13158c7b8415b835e293c44f84ab044e30443e88b690e6a056c8784733835e06ac0938a0f09a6089c7f88b690896161c7d04731969602145b2815f16de19dc5a0801104523d041f084ab082e134c26c871f88262d72185c2c716aa02145b2815f16de08545a586771682004414d828b0efe08a47a084ab09a613645ae84130616105c1f08b58842b01fc161807f056e163c0d9878903a62d342cb8b5d079e002433b815f022e2d1409a8c9b1442085215bc2b70f3510f6179843c8d23) (q (ReplayFast.packedGroup 6 0xdcc3b543b98efa3cfc41a828d095a18643404369a18a0bcc15881fd905204920fdc60b0fa507e62df8465211504ce007801316f900de2bf92d8806b0cbc1958325066219b401a80370aaa158c2b0855b086612ec09981fb111a3edc2d281f883f719840fd8fa310fa043c44e41fb836e06cc0fd81fd006622244538fcd113907f60db81b310ee21b47e6886083f700ac0d983c91f2603ac24881fb03e2075c69e89370c9a24ba0fdc1b5036e06cc7be8d2f1a863534152894483f300ac2bd83c9111a00cc431904501d504ce3368325006e15842ad8661066210cc2b1857b065e0cac099804f00aa3e4c5664133836a06dc0d9813305a214644ed8ba8826706dc0d9888d12723e8c5d640ed90ce3f1442940c78af61b1c2fc4037806e00d4197832b064a0cc418683c90cd6031c21981f903f6169402a80ed05a2223449c89550a1603dc09981710e563d9c3b381bb04ce07f2168c1b705a107ee0fc8331064a10cc33580370cda06dc195836903f60b461688b11176d07ee1e480c706620c94195866d006a00dc335836901d603b418683c5111a24e44ac896703f602e41dc4369961e15ec21485f90aba1e1a0fdc1b31272259c493826d16d62044409874509ae07f40dd890f0476023c0338f6712ae0da42a7882083f300dc01a866d036a06dc0d9832f06560c94198830d03f224e44ac851900aa16944b3826d093607ec3b2880b0c1107e6063866b006e19b42bd832f06560c9419883c903f2015421485a51fa215ec2fc87878aae12ec8df4433824a157c09441f9836a06dc0758bd717ca2ea40d28124818f19ac01b80350cda06d400281b703660cbc19583250662013c0fc8bd70a3224e40638be50ede4bcc5d441f986620cbc027866b006e00142bd81b7064a0f141e081f9018a0c6c2af8565034a067c2ac85a51ee20d5422484bb0d2a2eac168895912aa257c7dd896285a306d40db8be505ba300a0fcc035064a1dbc5488325006a1dbc0fc8331065e01fc02780370cda06dc0d9832b061a0f141e4849d1b1616941688939124e028c5d08b8f054a2e52168c26b0366031c0eb892b0a1604cc3c3872b00ce1d9c11d88f503f907e64ac81d7125901fe7bc888c806f00d4198807f03f2214c01b88950b4a0b4418dc0050af603142b285f885a315ec48641f980fe1ebc01a866d0af60c9419888670cd616947e8803310c606d400281b703663dc4094886d02123f2c32688770aae159425d80c51efa1dbc0eb888680ff0f2401580eb0f5e00d4002857b036e0cbc1928331061a0f141e081f90c0601fc446889909360b4443e81ab0bf210cc361831a886709b41c583610ed90b462b288f680ff0f2401580eb03f2180c7e9803504da03b43d7866d036a00142bd81b703660cbc192830d078a0f040d783b90aca067c2ac80b906aa112425d86950d5a0dac03f8433138a0b444ee4433933a07c44cf407f80ce25b4493896b00fe0e6421943b98c063f4c01a826d0da60274033866d000a15ec0db832f064a0c341e283c10bf21b0c2ab86ad06ae112425d816f06d61f6c4ac895f11aa258c03f849b0a060ee23edc1af0da600145e988e102b6126c1c5876c86d70d841b589808557213c3a790d083f30f2401580eb013a1ebc01a866d03660cbc1928331061a0f141e082ab111a228c48288a70d9a0e5447b887d0356182c358823d114a22141b581bb04ce1f6c3c687651f5a1d1c0fc8f6b05ba065247bc1b5000a15ec0db855f033e156405c8355089212ec4508f790d2a2672155c66b079200ac07587af006a19b41978325066206bc01c88f70b4a3edc1558109020a262c2af88da855724144ca83950d9a10440da80050556032c495855f034a15640eb898b09763df2155c09d000a06cc18683c5079202e430582ab0d6208f40ca899112261d1c1b582670f19241600285650bde032a47bc1b5036e06cc4b38fd31ee204a44e481091f9619344f0855709763df40f882d51a651ebe015803506560c9419883c911123b9c01c8861127a03ac3d785a512951ebe4a08889127215ec301826d09363f4c4a281090bfa027405c88d30c120e4c3d78194818f21844a081b5000a249406381d701462e42443c8870066217a28ccbd717c60a945e04035865e3ec4480866b0cda00d41988881035e0cac47b832511f200142bd81b703660c341e48bb50b4a2424369849b1fa604a44818fab0a063f2c098864d0e4a1ca448587470f2a155c2b28449120a232c6b28519072606427e9c57b1fa315742fc4bb5910223e402a88fd176a142c2ae855f0266242c4658fd10e4a0e5408290ff0e8e02740ca4fb186560cbc47b866d064a0cc47d84d659af234e41528d649fa3216c0278901110223e400281251196031408280a117152ed644081b7036604a47d58bad974e2eb41528bb49f9f15ec2fc403586560cbc47b833111020c9447c866d036a06dc0d98fb10cd600d47b8812912063eac7e5864d1216155c25d8f7d05aa145e6b184d91acd00d6336832f06620c9419588f71f62220447c857b0abe15742a988cb121624140828393006a23f423fc5a50bf100d636688cb120200ac0d78577082e142c01a84990b62216c50c809d032a1d343a3874f0f961b54427901f0a2e11fa7d8c5611f62220447c81b7036615842b1855b121604947d189031f9b19347e5cd6d1a7a) (ReplayFast.packedGroup 6 0x10e00e81af036206ac1a1841701662d047a48b61017e045438d872101a21eac0218597081607bc5a6847b14be2d0a05fc0af16ca134c25b40b3835e06c40058202815f07f45ae80b3168a33f40d780b3168a02fc0d581fd16ba009c08a8f8d0f9e02bc5ac83cd02c205145a69099097a160c04181c908be2cec2258b7300163f5c5a0846516c102ce0fe8b5d01663f32042c1ad03560212059c1dd01661da409a822a816702cc59d814d03fa2d7400e80af16b206bc0d886d90df6387401e41dd83fa2d7417f811f8b262dba059c0af16b207f45ae84cf16da121c5a580b3058e01dc1798b3b16aa007400682a5154102ce0fc8487169602bc5ac84cf16da0f340da8009017e07f45ae81ad035610cc09a80f11676007400680b315560a945aa829303ba0cd45018b48816706b40d8811f158227dc15280b316aa4b6c532422b8abe04920fcc0bf035e06b40d580f301ea281c2af89fa817f07f45ae84d916de136c5a281f91ffa07bc89d824505fe06d426980af16b20f340d781b103561da40958009167602fc00e8b4301521c34068803b029b00340a6416183fa05820fcc1fd1f9a2d72022c05d03f1010e0228001008507f60578b7d16b107764188b73015e2d640db8a41079a06ac09a82cb13fa2d8428d81dd01e2060411581590d5a2bac5748ae50c322db20eeca41035a06c40d580e713e902be0fe8b3b001e06bc0d881dd13e205145a68cdb16ba0f3c2098f71082e11d405780450dfa091c7a58fdb16864a845b091a301222d227edc1b10356005c05540af88ea2cec0d781b1035607bc0f4824509222d0c00b803d20ea02ba4f8c1fd16763f6c5b68feb169606bc007801b036207c44f84feb8036003c0d781b11ea607bc4f84fdb83fa2cec00d800f035e06c42618fdb16ba1064841803c9fb707f459d800f248d3f4e3d28abc83bb07745a28cdb09ea2d7266dc1fd16761bfe00781af0362007420c8203a19600f20fec1dd168a01dc66d8b5d040612f42618b6d1f9a04d407e82c1057a07f2101c1dd168a01dc3b484d319b62d7425587cd1e463f4c5a582030b2e1bfa101c2031f993f4e00a81dd168a04d466d8b5d07c2105c02a820f1f9b165c5a64dc1857244e266dc1dd168a01dc09a81250ac642ea37fc1eb169907760d681ab0dfe2d2c0d981dd00263f345a08b6119b62d741e781ed16921474085814b16aa1cd415b87d120162db266dc1dd001e2cec00086ff169606bc0d584db022a3e343e791f319b62db20eec6ff1696370459d80190db200640d781b103561bec7c6803b022607bc16381dd03d62d541698b4c99fb06bc0d5802709b61d5636c8f8d02291bfe37f8fd316751c7e15c82948dff00540d781b10356006438f87551fb62d7467e8b4d03e200ec0e186ff05361c8408982c705a60a545aa4fdb803206bc0d881ab09b6106408a803d01a21c6a67ec015003206bc0d881ab19fa045438d80d1007a105c8de4cfd803206bc0d884d309ba104c5b7841719fa00f416386ff0e424c1a38fc019002a06bc0d881ab0df63e3401e8115082e1064269871e9fa700546e0c1af035601dc7e980250db21ba47c687d70f4a370408a82d309b62d545ae8abd052a0ae45b64fd380ee47345a64fcd87a200540098b4b267a2d027e2d07904813eee2de8f830c0209dc91b4fb187a20f3c6074fab83660ad47d28009052a15d45db4f93830a1b7a287c00f002a143a12ac25521353de615a918e9ecf0e741d381669ebf135c1d58166973b0afc1e54b95973a2e2c5ca810b17193b9e17f87c081c301640704d8b8426073a6b2c3d308bd353628f85211d29350e2c98ea29a673a347448e8b1b4a3a3c90c8e7a8107083c0414d2f802e033c8f186d88e670624269812a877b102c253843885eb2cdc8d282f50e663da426b8f9a86cf099c1b383bc82130c44084812e995b050c0bc4be380922c92270c37309c1085630c82150a912f4e26180150df20a941f092310f421e043f8828b0c8e187a08cc7210efa04625e0c05d179d2ede1ce81d320c20742433c5911fa902d62cb8e8c810707a41e684290e4e014c60880b50106219a0f3c24f03cd2ed61df83c704b92eb666f899c868b0f441a24b7d95aa156c56e4b6b8316136c7d341598b1a18dc0db83cd115603fc1bc8159030d2c4622e9072961f09cc10f83c104b92b36849805501e60fc2548ccad007d2a163ef884a93b700d4175865c85f3426c17c83ab024927263ad89e893372a1407e496788ba089c8ed494b8a223d82495c3c707920b1239fc41903e21cfa486c4cd1f8d24262b08f7086d304d41b4918e920b002c37048f7a15e266a3a3c8ab21ca208a392c7250e8e06420bec28106420f2a06ec17d00da0372452c6bd0b7a17ea451c04902790eee24c83ba912b029c3b94889865a087a443c34f0d2a0ea47b4488587260652433c27501d121862f290f50bd1214e1a088ce90530b545504813873a416a408c3d3079a1c6626880fe81b742d438c80da9017158c2ad8126856f0adc7af45ad8aea16c42d682730fb70cbc1e547af899a12da0b9c50507ae05ca08bc283022d1e1e518842a82eb019c0ba476b8c7e1ad230bc6230cdd141e28386168ecf129c8884765866204f23a2c059108e0e0404a472b866219ba304c64d0d69036e25180da8a33379c746822718cd142e27484ba89af))) (q (ReplayFast.packedGroup 6 0x97c2e3863b000a06cc4db89511192242c1c28f830bba1cbc49b80cb0fca029c663425f84da085432c86610ce2097c464838506dd097e3308035087a040c31d839b0eaa213442786b70e9e065404e87ef0f860e141e5817d04be09fc33486b10b86181443a80a1135d09b60db81b30cb2085431280350cc218ec002867102b623cc45488d3071e0e1435a83cb1f5a09b4465836f82fa3e0a136c25f0d9a0e3c44b81b1076a216414188ec82eb198432c8035087a049c08182150d1606dc0d986250c7600143388171035a0dbc0ba86cd0932056c1c786b51f5a09b407f44998c7606d433885c684db03cc2d585a511a6232c476826d112d05d631d82150d16198432c8035087a040c338836f11e626dc345898302820e341b286610cb200d421e810303221d243a686b70f2605d44d1854f21a505d632c803502ea0f2c12f92890d6216942e1860713c105d6345898306ca1a940ba852e86df0dbc4e988f3130626dc4ca838d02820fdc27f819109ca1f7c3a5436f8b960dbc4b7849911b5172e4728977093305042b8436f800a13fc1b7815b11c20e3c1fb89f70d690dbe27f85710eaa050442589730fbe0fdc27242158cb200d4330863b0af619c4347868d073a10f40818555042a172c1b78667093226444e788f1136613fc1fb89f70ea9199e45488c31f4222dc3aa84ff13ed172e0db815d0dfd126632c857b0d1e1a34330839d006a10f42aa836f0aa206b410a86cd020618ec0da86710932171e1cd8755109e1d3c0ca809d1f75126647288e10932236a1b7c5550b4a3e0a10ac57b0d1a196433080350d1e0e7421e812706de1554081863b036e274c47989e7136e06ac367853306aa20ec1e3835f06e60ddc49189511192154424c89951b1a14ac48583150376171c10a89c307ca4a2426845c78b8e16944f0449989fe0fdc24c85c99eea1b522b8c39b0db514162e485cb13bd0dbe2bd868d0a5619c432c857b0d1e19841ce8035087a040c34686670e320dbc94480350af61a3c346866711fe24fc28289c10b4a26244898991127a15541bb88b700ea172c30c8570927f06dc0d98ca691ff15dc26883ef0b4a15540634505806a06dc0d982c5127d0dbe01a85770af606dc0d9898511be24544d0836f11fe18442d58ca70a0924fe1aa815d01fd1c662bb841707de196401a857b0d1e1a343309289127e138429588450e3127062aa8f82927f15dc30685b104e62292333c1b710760dd40ae86672382387a47fc1b7134626841cd901f1092213c16d874f219e064445d813f0dff0ddc1aa450591be268c47f893f122a06ac1cd831504ce14122b8c1ad0f6e27044c889b3134215c44f3432b8d4216e42c3862f16da1bfc5a6832b16de2d648194b6f98361a4a303c49b0c0d2db62aa856109ed2d861ce830296b30e7c41148b18312134c7d1810f11191f0e46488b10f8622f237ac6f50d692d5600380cb018a09d426b4b4d8b72161c3508a768f5735dc6bd847b19651e5e32687970f551cb6898850d0e5a04ba516cb79145a4452525c2a5044e3cc40088a4a80af10a45798ccb0432015a5a5c3cf036e0bdc948857c83cf0bcc02f819720e22d2c7b4834d0796079c127827f01852d2e0c0834702cd0ef637487ad0f7a0ef48ad42e985f60ba41e542b3855e0aca02bc0f300ad2d2639384290cee08648134b4588a21f725a1c4c3168347bc374915a9677114c61f482d802a17445d19115097a1a5c20b868107c23c8c4164aeb803a41cc007907695cb0164560c0df118d2aae13e911282cb08642148164950b05fc533483d8d4220f2540c13500a129968cf845e940f003455149fd8e0a3c8c03e83e302e243a24fdc22708aa2a024fbc84b0fbe13923d5c64d0f5527d61a5868e93e3001c60e48f58aaa180244ac01524151dc636687708c4b0dfc31247e591ea06ec466892312321f0e1cb88948ae31264366846082e7127c2a381728a0b1b343f244618a8e14142b887c308c1207e6f58def098637923d5c3951ed51e5e54284e28baf175c357478b8d161aba312c32b0c4a0b123aac39b0d6914be297846e8e430bcc134471b836616146b2470d8b2e05142be46ff8b0e4b3a0eec1dd1f491bf60108b9289ef16e43cb4269852a09a47b4444380c614a43c584430b7611ca277cbab003e2e4a25ac5770ae62b4a134c373197a44f4941424785622a5a115c45d044e291c1f1420380c22f3a0fec4511fda10da0fcc59103bb0ad45db829481bb09a406e41618cd213dc32e414d8d2e3cfc3be85bd0d7a190c3478511066a207c25640bf8846109c5f5407780ee010c5ae80af16ca02fc0a484b4817f058420b804316ba02fc5ac814d1676003c03b81af036212f41f0879d0df600f400b8a31168505860218b5d00ee104a0a6c04316ba465c03bc07716b202fe0218b7d16b901de0218b5d00ee0054007801316962cec2e98b4080ef02fc59d814d00862d7403b80af16ca13bc5a28025003e2d3483d8b42829b010c5ae80af16ca13bc0b08b44817f010c5ae80af16ca13bc5a284d300320532021c043167601dc05f404380861bfc5ac41c98832003c00e840b0872134c28883e1097a12d20b0c4d3029b06bc0d58754823f04d409240bfa39a3f32021c04315e602bc2658b648087160c59d80af16ca132c02140b38a5a142a021c0af16ca010c5a29043023d) (q (ReplayFast.packedGroup 6 0x3be2155c0770af6156c410883b0fe9064e0c988df13460aac80f439380ee156c2ae8755104207ec3584193876e0e4c0c9874d0e9e1f2c42786b9136e37744ee43b791c223a42a08ddd085e149c3e4439383560edc1cd8393136e27944ee896d092e172c191850d114d186630c894e909b243c0dd89388feb1cb403b8005036e154c3fa483b873e1802410c75506f21fa23fac8910fd301dc2bd855315e91f962ad8fd08fbf00142ad80ca8f8715ec3b5c5fd0ac217ea3b3c49501891d5603b857b0aa6230229fc53f11c221ac04f892c8a2f06d428b4749854a235a3a1c27d0b611cb62af80768dff1bfc28347198c4a03f238ac6a313e91bfe27186db98520b4c63e46b585a6171a2eec0050af6094c7ac4425836a06dc64840778d6a01dc0da80050af606dc0d985630ab2159421284490d1a0e841bc835502aa0f2c0cd83010cc2177408486d58cde189431180fe8bbb15ec2fc80050506177404986d500da176c23746d59dea3252076c0ed10b63f2444046d38d4218c2212c57b0ab2109235ac3c507920f0403b81b50af606dc35a46b78aee16ca35ac5590aca1a541aa819f04ba417a345c1b5036e251449c806f89c6141a036c06d00de24520bac1b5036e0e9c7e1410982ea04244e6417582ea274c320895e8ccf0e9c7a14665863a1cb22e2cfa912251416019871480df01b403788ae80db171403685048b8b215c03888ba8a0b01bc43440758a0a1712037c06f00ea2172302c1b3047e18144d94609836a06cc13f8047043d181e0d988af1f421462302c1b3139e248430289908b8b247c2e289208c0b0fdc28c45cb9bba150456b45c79d8e136c76a4571a19e15443a1454f924e043c468453f8a7e234405188588a7f029c050885e8a5f352423d8ca28a4b23e408788ca8a2f09d412e45079efa141c72884db1cbd141e26e84df1c95138e16a82dd0a2d12666958d7a876b35f416a8d6680ef1b0c03b439991623e8c43e436f828a0b546af436184be257a18cc0ef01e218da03bc0770b2a0512144c9830c7e25fa0bac63f0c8e25b2084c9e50c9a25a203bc175036a06dc03b8e3f02123c5a136c0f1116507ce0db81491d8e06d42cb8e3e80ef05d403b828904da07cc25b81b5036e0c1c6af895d12be3a8c26d84a712c60524748426d82ea0b1c095826c85433bd46bd42898af60a2203bc57b00ee0a2634a817502923bfa03bc17500ee07ce0f9812a80ef0a2403b8175036a00140db830712be357c45882a11dea36bc74d853b01e205a2150c28902ea06dc0da830700ee257c0c58ef519ea3a6c8338c9b1d46136c748428980ee05d4163812b0512274c0878d5e851319c43aa88490f26357c25e81b50366041408782d3113a377c0798945054a0a8473284cd099e03c49538e471186042c7f8854f02f106b61cf8bb506a901de0ba88f300ee06b447281b7036a0c1c46a864d04db357c12fc2d3028906b647281b7036a0c1c46a864d1ada042476384db187206b2084c1b71ee23bd42418ece80ef01dc47188f311ca05d42bd81b70ce2040c777812b024e234416383230732085434786950c2e1444477863f0a021dac42586850fbe138c73b81b3095a1f5c3c0828b063219941528df080ef23cc4728175036a15ec0db84bd096e042403b869511d2129c0d6830703e72b1c10a41ad91ca06d40db812b11aa193476a8e5f05a635f2084c8f311ca05d42bd86710d1e23c40d68035042a04ac46a83950c9a1824424884b05b61ca408486110c3224fc4694109842a235447884fd097a15dc0f98637219e22a4077810910f908560da81b716c106b647884bd11ca15dc0da81b70c5e23bc309863f035a07cc79c812a83e706dc76c81b51cca0c1c6c082d311a906b60da81b7024e21f41838fa31b0101de47284fd11e61b340ba81b5000a06dc338868b02b60e3c03b88ef0c7e1dac424884b109e1e4c3ec86850e52141c46981ad024e21f41838fa3063a04ba0d6c37f036e06cc19480ef058a22a430886a1035a0d942a587f51042131c033845907aa11cc46f407791e60014345815b071e1b344728175036a06dc0d980350c4a234c1b082150c9a23541838303024e0efc1e1872b0c221a8411e88cd00ee04d40a28035036a06cc10f88cb037607cc5e14215836e06cc31288d3000a1a2c0ad84bd096e23940ba8215025623541448d6d1daa3e8c26d887d1d8e465c3b24215836e05d40da83070aaa3c2a0bac63b0cc2196401a821502ea097c472826d11c6155427e857b036e19c434a88e906f20e741aa853f094e10f409f85250206443c3f4426d82ea085432c80350cc200142bd81b70aaa1a541bc839d06aa10f40b480f1024d097e0ba85550c76198432c8035042a05d413683a5087a049c1da836f020600142bd81b70ce21a541bc8355027e05a42b8825e876b0e9421e81030af606dc33885550d2a0de41aa83e90e5e04fc2b889e1094621da1b7c6610cb200d413683a5087a040c0d582150c7615ec0db867106de1a541bc83550e5e04fc2b889d313ba278427e853f0da61d9a1b7c55502e909b60ba82150af609b41bc85550d2909b610a8659114a19a430586b084bf03c44e141758cb2085401a86610af605d434a83790c021cbc7c141758cc215ec0ba83a50c0105d610a868b036e06cc32c8625006a198431d81b50ce210f4081817504da) (ReplayFast.packedGroup 6 0x3f3c2d28c5b0bb61aa450a86690da9316e7b88077036e0d6c62d81b700ee2e14649867518fa273a649c9d307ee265236ac035036e06cc36a492d836e01dc6468c911ee22e144968403125d32462aa89b0991b154c4d84c498aae26c631f80051dfa49ec31f89b1186e01dc0db835b1b662e14760851f12f126c6002857b203118fe31f855513623bf461b8077036e0d6c2ad84bb189225e42478b848c7f01dc31f853d136205142cb8c3700ee06dc1ad8145189225e45c28f7109e6165477a463f986e01dc0db835b0c7e3bf44d88c8d12f214848e28db2991b01dc0db8c53a38a2e124d8c1b71cdd18fe0db81b50aae154c8e2904f0c7e38f42cb8ebe8c7f30dc03b81b706b618fc4e98977170a19d44e789b12512164c77a463f98a618fa63ec077036e0d6c4c0899107ee2e12629cc3700ee06dc1ad92891362316c63e8c53130131f603b81b706b630dc62d84031d8a1a640fd8ec298b725cc4db8675136526c603b81fb0d5118fe61b8077036e0d6c77a8c5b12e626dc33a864d0c7e26cc4ac89b1064a185a62dc1b5036e100c2ca8e3a98a7100c5c24c498a3614846da4c418b2e2e1261cc0031e360a6c4fe4c37836e01dc73c4c29836a44aa613ce73221236aa611c51b08460fbc43f86bb889612f421b86bb011122a615288a898372b5456e84d308ea41ba584c51b0a1e11447eb843709a61ecc584841297bf08dc46f44418b7e12242204bcd86f21aba5dbc6970bc92e461a0828c971701dc6b24b899da21a6476545e38bc61abc1bf8a8c970b39b49168da496e732bc07f4b6f80ee223a5b6c07719b913ae29584eb0975252e82184f1097a252c25d4aeb8f7a1e9421a83f907bd23fe3de88fe95cf15943a64249801a0922531ccf1002e2fca2cdcbf91be631cc67b92211d5512162df84850822298c2cd9158952f007c00c8b9289cf16546064415839e41e420a444f89ce49ec002844e8cff3da41b9829489cf49ec57384e7090a017433f8a9721762bac74f845d18d52d961138c6a96bb3a9434c8ea094c712142df8a630bf12b9e2738b5c958714a425c414395ce2b0c0a18b3889cf139c92c4b619d0e316c6d14b5d954e39fa16ec2dd253d2d36239855308812cfe59f801100162f1a59fcc41001a2e12590c015001e2f3257acba917be042c5dd40d3802e034a575cbf11d3e33bc635921f1bd52b5e0f889e8892f308424b8cc6958f13d47b84a978afe0f4493d80051fd1298e24285bf0fca155c6624415882a394c12042018cd608745a941ff83fe08041e54a478846296a3a2c0df0e8928b62e891a116f1288622885d4863b3ccc1474131863a04c23edc2790fb527de94f91472479279e00f89e08417262410549e5848e3ef24f0c4c309ba2bc24efc4c3264527762bb87fc93872ed42fe49af8afe31b23e6c4c30f9925464d7802512a200544e18c990dd21f5c3d291f3157a32324d7c9af192e3fe44ee801b004200a45c48c231a423234213805f192629b461b49dd938632644d78c970986254400a8597191a27744e18c99135e325c2618951002a105c56583e093bb104c2698af0935f165c4d749c38c2248124d7cc27013632324d0ce4f08a2291a0acc2b902b12626158910492eb018c5e747cd895a1f347f38a6292e301dc22f4967976a10524a8c5850afe3122189c61f07160b7e18982de8da31b3c368861a929b0ef41eb915a87f70fec21a493982e21b7a49bc51d20ad24860318f5a923f005448ac6dd0dd23d2c47fc7a51f6923c61968047027923be19384d691db023c51048e380be032a0f1c32103c5237e2db857f12e9234610581e8919b016c59048c78ae62cfa460c6a50bcd22ee54b829505c20f2a45bcf690d2622ac1bf831f079522c612383cb055a0b8c14a48af8aca155c0b748a986821a642909336914f09fc4634881801a00445c1487d9102009443e48819102328c00d8b8a9103008400f88808f13157c3c44897865a4242448c0172385220600b8ba890fb007c00c8b908ff315cc3fc84ac90eb29c41a0902090d70b5c94f4869801a2eba2cfc59f2095217e1138a0087430e84061485d803e2a8242dc44b19a521662288c5307be12f420b8a2c8f0f01dc1e78f6483c709cc0f1821e87cb0f943c348578b0a0772420c3c31ebd1bd61cd86f490771064575422b802208aa1b3c31506cd208600989668ca3002c69745718b6e1942217c4bd085d0dc61b885708a8b15146564159899e0562409c34d12e11fd62c291fe841b160410647e9873606523e5c3d1267904ce00a81328ebf0b0c3af47c987a221021f0c01507c119561ce86548ba316042e8478b8642204a3aac3790f1502be0578b648087010c5ae466d8cd21604317837f0ba10836106866d0b5d1d362af86608e5b164c7234619844e29e22eec4550b97146c797412587560e9409245278b2e39ea1c9c5970557165474840f9919a2464050885c80ef172c07c809d00ee15ec3f48f91032706d429340f980ee156c1c9872d00ee06d4002857b0326172c2a9855d0fd20aac7c891c709ee0e7c07c82770ece09722e5c0770af61f920c9c0770af61f94002872d0b96032c12d85dd00ee06dc33885ef0aa61fa44108355079604fc01a81928b9701dc0da857b0fd21f947c88527873e458224bc22719e106be0d581af10f910be30c894f0c2625321dbc1b5073e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1acc07c857b048a02e624a8600806715ec019905f006603e40f98077036e0d6c0da80b902060c1c4a9855f0ab20b4c4bb8a310976141a05cc077036e0d6c01980f9018225cc05c8865093a0274002812102ea109433383ed006a23ec4bf826b0a09048603b81b706b600cc07c80c112a601dc0db835b006615944c180f9000a157c2ac81a512ee438432682a0806707cc03b81b706b606d4002815b0066260c09085f7075a15742ab890912ee0e6477784bb21c2254c283810f05aa0a82090c005024203e2019c00501f200cc090c495019500ce0028077036e0d6c0ad80f9013a06d412f84f512a60c1c08187e90e961ca43a7839b0d9a06ac0d983a51dde094c1818f4302420f1401a831f11f60fb44bf893b0a1a04c41b3880d0066244445a8865011608ea27ac00500ee06dc1ad815b073603e404e81f305ae193432087e912ee25fc3a78035109e1f7c3b380bd0aa6438430b425f800a01dc0db835b02b60e6c07c809d03e606d47b5884f0e9e1fa4081830704be254a1ccc1b5036e2b24183436f836a06dc1838565074e196401a830086d71d3c3f44141800a05041f643619f460e6444e414192ee041c0ad40f981f212240a041498b2e36920a0c0f900ee06dc0a0848f028f3bf45c2414181f241b453a40f980ee03e40a4836106d60dbc0a3853d0ab2413c470814101e222f21b7c36b06c203e403b836f0a7a24b44d5436f836636140f9904f06de03cc4a0436f854a13346d6436b829206dc03b836b170a0d840f9836f092f32ec224c47b1b4d0dbe03b83411d3a11ec67b436b86c247147b8855f09ea125a0a3c9ab06c205240a3892d215e23821b0c57b000a11240a48077036e154c7b885290aae15645c285c503e61984095852f06c2136c26f8ea282bf001448d890f021e057a0a4c149000a15ec224847f0af600140a484490aae154c03b81b706b625dc002857b029211242ac815b03e6145c4a986610256043c1b7414980ee06dc1ad8973000a1b540ad836b0aa605242ab89771306151428b89530cc204ac087864d0f5515161b585571e250dae3cb855d01f201dc0db835b12f225cc00286d502b606d42bd89831e260e6c5da876f0a2e17e44a986171092213c3c9874f10e2125c25c87b101e603c4356893b116a0dac2a2461780ee06dc1ad897903e606d435c8f6b0ce618ec16a8641130226744bf8617097121c6081876f00ee06dc1ad87e9014221945f18a190c122afa3cbc6d50976125c09587970a2e3c4a3cbc6c701f21b5425d849702560c8c0db81b51dde0c0c1d48f128dab01dc0db835b0ab225e4857892c81f315ec07c86d5024b18040da857b024a3c4236ac5650aba049a2e2c6010a2f06d42bd8bb50ede1cbc2fc40f981f201dc0db835b000a15ec4d884a5215e145c1f6815b0b8a25e42a9855712ee260c08385030c021b543cb89528b8b001403b81b706b642bc0ad89730b8a24a40538cf71976148467645c5800a01dc0db835b215e056c36a8953020a01dc6ab8d250a42358228bc9b1215e03e40f98077036e145c29785c50daa0514169895911aa051c6d38cbb08f6314a36ac1b5036e2b822e2c511097615ec6c4452f83e601dc69283411ac1145e4d890af0b8a32942978553135623a405088710a2e029c49945178af61b5481a85168dab1dbc0da8bb503e601dc0db835b03661cbc4a387b1058914be0db89b1094a03e403b81b50af612ec7b88b850aae3c4c5da876f0bf21cbc36a85970a5d1b5600289a712b626dc44c85030f2d17164d890af03e606d42bd81b71142155c2a981450daa1712570d13f246d22864d890af036a15ec0db84bb114223a40828963227e157431f49b181f215ec24b856515c206a224bc0770a7a06dc1ad8497136129d603b81b706b614f44d8c979125b01dc4968dbb1b6124b66a680771b79125e03b853d03e6125c1a08e9d1d4a358467b851d031623a224bc14500ee14f40f981b5036e36a46d88d251b4e32ec28d82d3135623a44b180a7227e370a07cc145125a03e4002857b1a2e11242ac812703e6171424b492d800a15ec68b84490ab2049c2ab81b5036e1b5689f863fa46e180224bc0050af6345c7b884490aae06d47898bb50ede17e439785a50cc2042477440f9800a15ec22485570bf200142bd8445092e0144224863f01f209fc07484651a2e15640938f710aae07cc0da81b70b4e196418381090daa391c72f8d4f0216367236ac127036a06dc18381f31dd217167d182d3073229d224bc0f9000a15ec2248557036a06cc587860081f300142bd84490aae015407c8b251e2503e602a80050af618fc68b84490ab2049c7b885570a2215dc0d980ed0b6616c401a860b125a1b54609823f01f2125c2e28b9881f306cc11f8f71036a14fc07c8bb50e5e14640a2866105a2176a496cf7103e601dc0db835b036a2e5457a853f176a1cbc33082d112a6176c5c246d583e601dc0da81b716c2301c5ec8baf21b2302a31fc57b000a46722edcf0112b107ce2bd89b103e60914648847f8aae18020f9c9b10aa607ca144c5971d6507ce4d88555189207cc2bd847f0bb601dc0db835b12e625dc4d8814912de0fdc73641f39362155c03b81b706b6176c4bb89b10cb20a240f945db936206d40db8c49191a32442ac892d0bb619647778307021239da2edc0050c7e15ec2228c3700ee) (ReplayFast.packedGroup 6 0x16942aa85630ac202f2026c071009a156c0da8563011a0d840ec8d4e811b05040db8077000a158c019855502d20ddc1ab83c31e2a01c40468577036603bc25880f10c6a382c05d854f1f96249205dc04d011a156c0da81b31abe075c087815f1bbe06ec4694071811a01b40198077000a02ec2aa856320da0504038896302d23c5446a804902e2249c0618863028e027c2538d18817702ec038c55b0ac601c205dc0bb02790136036855b02f623e42d58561021206442b1814106c2012c026813c82f7158c0bd41af836a06dc35a8506832301b40da8d4f0932120c774417b811a01b42ad803300ee00140db85550ac205040b4837706ae0f0c0bd8d5f021219342d5890a82f70d841378524811b156c046856113a50236036855b00ee15ec3598555011a042406ec5a50ac602f60a08f150bf50236036855b011a240c2aa86b30cc2257c03b81b5000a037405e81410ac6012c78a88e5114624bc43680c303ae027c67140dd938a00cc03b8005036605b46cf89d9128a0dd41bc891b139e06ec3398e26811b1554036855b0d6602342d58109017a013421f40bd938a1acc330895f00ee06d40db80bd12ee19e476d8e6905a6360a05ec95f072a00cc09f815506c223947b18190811b00cc00280758ac605a2038c3611abd01b62bb855b00ea158404680bd028206bc6f081e107de01b44c589d312361554196860910da265c03886cd094206c4002857b088e27146cc854108c226e421f80f100560374461406d9bc219841968609082606d40db806d12da268c4ca88771246127c27f807102f612ec37f417b806604fc0b1815d11e623240878b3d02f501b66f08661065a18242098033036a06dc0f9864d043e057403686db18bd087e32681b5000a15ec0db84bb088e141c35a82a083e71b342bb83ef006604fc002857b12aa218c4ab890f09fe127c0d8807102f622cc0a3815d08c2111c6cc41e1828206bc2b08075006601dc2bb80050aaa158c0b48f1501e20d0c88f8472835f00cc2aa85630961051e136895c817b02342b0855b036a15ec0db8307098a19642d385fa811b1adc03a80330aee1d9402985b1243615542b184b1092a03a203fc323087901d62b0814101f206cc0da807f017602f413f821f0ab6104c01980770aee00142bd86610aaa158c0b48361011a406c2458de1054204242d3866f229611b42f48a1500ea164c6ba408d828203e42ad856306c201dc2aa8f15000a00cc0b48661017a01fc2bd91eb011a111c2fd85a7028b042415040bd817601fc03b81b700a2051451240bb8096050203fc1a50ab6051c0f080bb06c206bc05e809d00aa104c019813f036a06dc0d981e303e604c483680390a0e01fc27183110a062d1c6bb8d6d1a7a0b3c0f888fd1196106c2b587168073240c44e8039131507ce1b08baa83c7158433041e1828e15dc00285b103c217c406141e1833e00ca0a3c055028e03b42ad8413036a06942b183611762165c5d441a581f205020adc0f90cc1051e03b81b701d605161e183c706ae050601980050aaa158c0b740758af615dc2f480750b9904c67db888c824306d40db82d117ae06d41688be5175103e6025839d0879012e03b81b707820f141ab4033828a00cc07c8131028a00cc0db807704be05040a2803300ee06dc02581f102b642ec0a3404b824203e400281b7036609ac0f084c503c6069402541e184d60484139826f028209140a2803303e610cc297802505a6078444687610efa404c11d803512d2143415185950dad0a8e0a281f3006609ac090827304de10cc29782d3048a00940f087630e02105c0a080f9001a16a401f80cd063508ee019826b024209cc0a28077036e08ec512426f865a3632135c145006603e404e81f304d6232c1c6826f058e0b4c16a88850a5e1d3c095884f0aba3dac485426f828a00cc03b81b711f209bc2978ac7188109be0a2803300ee06d40db8103060e4934620426b828a00cc07c81f3034a157c297836f05a623e20adc03303e601dc0ad425f8822310211dd0bb1881056e7df8bbc828300cc0f98077036649dc6c2413180ee06dc2498c40824303e40198077000a06dc06080cb0922051a060c57b20bd00ce01986c7018200cc330855f00ee06dc1ad8983018200cc4a983950c7603e404e81f3000a056c7b5884f0e9e05141698884818300cc31d80f9013a01dc0db835b036a001409883b3024225fc0a0855d0abe260c0ad80c112523dac12d884b109e1d3c3f4810306020c8c90483ec824300cc03b81b706b6194c0908982828300cc3318750826301dc0db835b0262260c2b2814082eb0fdc1dd87e109c9050603b81b706b600cc09889830ca625fc2ae89770a0203e43648005028210f409381750196030c2f68609207505d6019863b01f201dc0db835b000a17dc2f78973018a25f4304849b11f6209c1374141800a01dc0db835b02b600cc09889830ca625fc2ae89770c7603e404e830d06460fb40a08175072e24a42fb85ef12e625f424d901682eb06543a587290d3d04c6019863b01f202740f98077036e0d6c0da80050d661b34060892904b604844bf86590abe056c0d5839b1ed6212c4278fad0d0a1d3c3f4810306020c34191831f0f1a0fb449d82a32165048607c8077036e0d6c060892904b600cc31d809d000a00d421e8103034a056c1cd87728183)) (q (ReplayFast.packedGroup 6 0xe4046813d0aee037401c808d0eca18bc0da81b7060e0124025832901f201b40848eac811b0124026857b011a3bbc095860107520e62046c19b00650126026803300ee00142bd855f0aa615740b78f150c0100d6026803300ee001401a855f0aa6238c78a816e806b00e40268033000a3dc401a819f02be238c0248275156202343cc8eef13b60fa408788cd02fe03fc1ba82c901310236019813d0096233201ac03901ba00cc2bb8005011a03a401a8141033e057c0b786090aae031c18c872a818f013401988e3024a02740da81b70c7619841d283e906020d7c1be8103018e1b3c07680f50146236c4ca896f0cea1bd2074c08d007200cc0da81b701d2197432c832307520c042ab81ca81d301340198005024203a40ce80ca81d304841d283ad01d10486046803901f203a41918425073103a608480e881f300cc00288ae81d30374019879901d200e42bb80f9139a0484079862f1372184c7564121939a15dc318814481f300cc3cc808d009a3dc401c8005036606440a0819f02be0a8409280ef02de23c42968525035e21341f340e9809a3dc44d989cf132225ac4f183f70c8e097a046c033033e0134046804b007215dc00280c50c1216ca046c06f0096027406e804d006604fc03b81b70362067c2d388e3073e3c542f784d706ae05741af8375011a03e410a81030c76031c36780ed01ea028c49e88db132a23f4074891281eb0134019813f136e23844a0890101d22462076c033027e23944e989451236240c074c1ab031e0e6c18a826715b5031e02689b31322273c051c4ff02e9023601980390a5a01347b8809d01ba04fc3cc86610eca19bc56281fb0c221814303855102f21cf43a08f731f02028c0d2804d1ee21a2c187808d0551028e026895912aa0eec4af408d85ae0b540eb4039811a03a401c85a70362023401c80e9009a169c2bd83b70bf901be03b81b7017500e60d08055009a1044074808d006a15dc2bd80c7042a10cc2d8803903262864076812112b2218c49380a317323e442ed403981d2023401a80c7042a10cc0c881a100aa0134208803300ee06d40db819f11c63c542a9852d06c205ec150803900de04c2063c0e9011a00d4026803300ee09ac06388e303623c542f78553024e056a063c08d006a09ac0d0805501d203d402680c703262864076853f0cd22e820d0c0e9011a16940d081b1809a00cc03b80050af6067c06288e31e2a155c82241a1811a03a42d2804d00ee06d42bd81b70342270c1ab41a181d201341d1839f1e2503a60468033000a06c40b7826d0aca03a402a85a5047503a604681b104da00d4019800502de067c0d0816d0b56086c02883cb030603a2136c08d006a09b42d38a2504e61f0a136c033000a06c40b7804d011a00d403b819b0342067c2b2855f04d610f47b8823b0b4a2864076812112da258c4a985db0cf2305211dc04d1f9d06c62ac808d0aa600d40268033000a15ec0b38127036210f42ab86010bf2169c13b85a500aa0f2c11d81831561075e0da8d40836300cc02681b10aae0f0c2a98127009a15ec0eb83a50bf208ee04685a70cc20d842d290ff00aa03b40bd41d7809a3c4a07ac08d006a08ec308866f04d600cc07a80f70302013403b8005036e09b40b78f1503ae0d5a136c08d0c2200d4337826b009a06d40db85530aae049c3308301074a3c4a135c26b006503d607a893f028109ae0cd81a1087a2b9a11dc611011a00d40db81b31335078e2ab8660828b251430a8eac824b06cc1c0808b06150236019808d024a055c2a98557028904960f18033000a05bc2b2803303c600140b781250476157c32c41258066078c0e5804d0af6049211dc1e303e706d40db8307006600140b7855f03e5078e019808d0302013403b857b036e05540ae83571e2a0e8c300408d806601dc07b8141011a367c1d181a10aa605120a0c033000a307206ec14101ba15942ab81e283e704240d240dd847603740f9855f0212196c0d2425f836a06dc6bb8e5105a63b1a11dc1f301ba00cc0da81b70abe19640cd8306843f0b4c77441f380ee0014019814103e6059c1c286ad03c603742bb8553028a03bc078863483e701dc0db8e6083c700cc03b8005036e05a40b7838506ad05160da81b7024e1964183814483c300cc0028557074605ba0a2c825086606441b0814483af0e8c78941b184b6238a087c033000a03bc0b3816909c206c206ec1b701ba01dc357810f0b4a0134019800502820d5c45787d2828301dc06e81410d5d06c62a9812a8283013481b40c7809a031a087c07701ba1abc0878141006d06960c88ef51d35050601a804d028106460268033000a15ec57e410f821e188c0c881b700ee15dc1a180dd0d5e06cc3128035006606d4002857b0eca066c3fb81a51112169c73383c30bd20d5c236853102dd069603b80370d5d06460878623036e06cc38c417b809a104409085db1761057e0268033000a051e0cf80c48283086c81b83ca81bb00cc00280dc821f00cc03b80050d5a03761c28379183901362ad814101ba0ddc0268033000a066c45640dd809a00cc03b81b703360504095839d06ad01b6217806d128502f6687816e81770f0c1e38356811b01dc0db807186e60d5a036c42f129e18544df404d834a156c0f1804d00da156c03b857b0ac204242aa80dc809b01b403b857b009a) (q (ReplayFast.packedGroup 6 0x146c7aa44c588a22baa239cda51b4e11cc1f784250a823612239c3ef0366109429f8d85094a14f46d384c50ade0bd41ad8db3170a25ec23981f31b8d131617a815d098915163de829c8a7f361421283ef1b4e14fc6d28541802a342469290471976007c61984511b5514fe3c38da48a5f112c7f04425884a14962c98dae8a2f093c57b450d80460ef2282c419077910966c28da5084a368a281c01714dd1386152800d112110960d984e107de109403b8db11b4e2c246d5450185620a4a27ac51b0033137400c818c89cb114490f44e183660fbc1e78da709c2368493081af1b59138651b8721002a063c6d685bd15f209a445d8655116e14443e644c59b4249846d641b3836636a2258c451216d06ce0d98da2894300745d241b383660fbc6d380e91b0a128400a83d31a4a009c48a836f1b55128656f8da4893f0a948e1449b804e008c64f44998b3a2292074c4f101d1124e15291d0836706cc2308dae891f123c56341b38366368a248c017119d06ce1f78d85084a369c00a8dab0366114403b8c351779122e16b885c88ff112c46f44618b263692223c3d3185110be30587e48823393c811862087df05246ca43ed8996315a1ecc01b11b105262cb81491b490c2e57986bb0e4d05260a4830b1b4e08242c18c231b610c361e683190712133c33685d716f10c2e0a482a3a0a236a20c9c429157d05266d182a30616064c1f68d851b4e0f642088149002a0fbc28d8461061a10bc2234411884a104428d85971b662e146e38473854a130c7a24461802a40fc8978475082e49c421c87b30f7a3c8c803926b1985117e0f8815487df00546dc8dcf054a49a469684f9232e2efc0aa43d99b0a129429e8da707de05246d38db1002a10f4223917f097a17446d083d91a49111e6138db724ca349a21ec06f207e13e42f9928887df0d6c1f7851b02ba165c5c2897b06dd0fbe2cb84251b910fb66c28da707de0fb428d8db087db00541f6843d1b5636b4261917e887b37346e7842f88a230fa1f7cda707de10bc2cb856e885f00541f685971b8e30fc2258570884b0f3c1b7441b844e1d5c521441385ee13e48979179169510462cb8dc8881b008416841b7853606dc82943ef879e44721f6c29705721c7c5d182f10e610c2e6d182a31b0a0c2c0a44005800a2d9a1f3c00514c90eee0028882866f001419b42cb800a0b2a1dbc00514a10ece0028808873700143fe4399800a2f421c6c0051fd10df60028f1886df00147a64367800a3e5a1b0c0051f290d7e0028ad2868b00145204091800a02421a1c005101d0c6e00286288633001444741ed800a07b218ac005147100260028008862300142be430d802a372c83e8d288617064c1858da7031e00141e780151b5636b4228845f0552130c9218d24861700142dc857f110605220efc1db03be4012168c0151e3e076455042cf8afe19a43508c8f0c620d3c0d242c985720a5c3448ba2855f12f41f042a3854636a2154c4f90b3e44ba151c14915be064a150c451002a28b425e89a1054e1a5c137c29b174509b600285811ac909ae002858107a615f426687b10d0e2de212fc6fb233508ee00283cd0b123fa210ac005111508260028d86840f001450441f9a066158488f41f3800a44aa0f0c1ef0442075e01b879111bd071e2288aa8836f08843ae41b5800a287a0d9cda9013634920d8c05916e106be0028b008357198c89341a58b720cac15782b30c4e183c41e903d23823e1a0d0c4d30ed1064e9548dae8323114c896418f800a16620c3c4bd023104a609481ef233505ee7fe913b22722acc10488ee82f313cc56a4175800a3d920afc2e90796473c7cd415d800a161c1e78fe882b7182c8894155898600541528ccd139105165918b5282830acc4554131897a198c4de412783f23e9201cc0050b1a0f3409a8009099e0fcc51d80fd06fa00e2092c005079a163415c8297099e03fc1bb863907e50486072821b009d02de10c90bb0ba63cdc65f80b71085043e1e286de821312f42e840f9979a2e8a07ac4bd01e30ae42e840ed8832277a037c00500dd03a617f81e3097503763938165169211ba063c55919c1030620c83e0810f13342e8407f840a430202ac0550e5616ca03bc0052176419420685f500df1604441406d857641fa026c0050689012e0028892809311cc2234039810e061a01aca1b079500ce0728207009d0016019804900de00140cd812a800b012c01a8039009a06d42bd813b000a2ed4036856507561a742fc406d836a00d40028bb500720644037804901ba01342bb857b00ee19842fc8193028203bc07886370e5604240368ef51e1100160268033000a15ec03f80c108fe05a2046c2d505a635ea03fc04b007204ec06e80330aee03bc0c080f10c6e01fc0aa856504d6156439581f280ff01342bd860100ef00cc03b8005036e07842ab81c680df00d4026857b0b8a00e41918033036a00140db83a9060204742ab816f02d201bc422404b809200e4025808d0eca196432e83a900fd0236025804d009200d401980050af6276c046826b025605bc2ab85c4811b01bc04680490096276c01c826b0256043c42280fe811b012402589db009a00d401c8033036a00142bd80f104d605040b4812b00de155c31f404b809200e4019808d0096066c0958323042a03c40a0404b81e204f40258140811b) (ReplayFast.packedGroup 6 0xa220d2c3ef013606cc0988209002200540d285950b2e32141a18ee28ae7165c7364523a40a130c3fc443b8b7a1af492085f48263165c098414586be39aa098c14519ce05141f7809b036604c47368e711f3a13b49594131887605140988e6d1ce60f3c0d780210b7a39d41af8e6b08a2443221dc597028a15fc2dc83bb1cd90fce944855309ed0abe2dc832b0d4207964ff85e4834b0d4c2998cde828b026c1f781b3106207941a981450b7a0fbc04d81b306a620c414b82ae828b15fc21d860b034a05144e08cde828b05141f941a58b72069435083a90d1d04c62cb8130828b1fbc0a242dd882e16b2098c13107de026c0d98e6f0b0215fc2b9883106a60abe3618f8882630fbc0988ebf079e25c2098c8791d11026e2cb83ef055e04c404d82dd16da0824006801b19da33a448a85951a3a14ac29142dd9a0a003400d83d305ba24540ba8d06813704c4157809b002a16cc58a8b968b6704c415783db002a340c1f6919885bb4144681409b82620abc1f782dd173207545cd820916da026c5cb8b9f10fa245216ec2af02620fbc1ed84eb20a2340c6828ca9004a24545b68d0682630b7409882af002a0034211d05117d50b762cb82dd004204c415783ef20a2108c2d98b6d050e0f4c0d783d9054a385c48a8e828b6700841f784230b2a1b943ad86e10efa0f4c2d9809b07de06bc30b45b3a0a23bcc76e826b15ae0a947784423a0a20084370877d0846303c04d8bb30b66404c26987af18310b762cb82af02620fbc010905105ba18543038b6d0c09181e16e860716da026c01083d905360a5445582c7066a27dc6a989151ab5185682882dd0042108e5b68beb122a2fca16ece6f17de3a2404d83d905360a5445582c7066a27dc6ab4131855e0b742118597002a165427583db20a200843108d6f1dc61de40c582d304d63e34770811b0d7a0a942698659026212da211c2af05ba108c2cb859520a20084370877d09d6185448a8621232e134c27685b31ae518868288d6f1dc6404c1358ee08c2b18545b6925d1d19185601086e10efa0f4c30a85b32026134c8cb84588c2b49ac1e985bd06de0d7c2ca8d771ae629746bf44238b2e108c16e82af07de165c275861509a616cc6ab46179aae404c74c4615a32e3a2216ec59707b60b7400a82af0c27414473d4609878e24ac53542dd84120b72303c0210dd2181c5b68e8c8c0f23fc73d42dd87de0abc1ed82dc8c0b39ac48a8e7285bb0b747368e7b00420f4c48a925f08750b76744809b232e134c2768d5705ba3a6a2e9c5971dbd0abe2e982af001a2fc42cb85d307b63a2a2e9c5970ba5176e39385db15e517d635e85bd0d621a3a211c00d07de108a2e9c3ef055e005400684230ba602fe05f8a6c8ba716f41af8515802a39ea211ce8907b62fba157c597055d0fce361911e859f1474877404b859e012a157c3f3055e33ba1f9c3ef055e0fcc2118e8b079e008473886e50efe14540d78971055246cc75044239d163a5401086e91d3e21e452e91f487e70abc2dc857f07763a2a090c1350532048445842af87e60abc1f78ced19d6108c0c78ce919e2486467943f3855e1e1c67542af855e0fbc1f985d30be917ee15283d917d517d65be83ef00421b8479f80031e4639f42f9c18f157a3a621f9c0210be6160c7448cd1097a0fcc22591948be73a2401086e90f7a17c67468f271cf50abe1f78787055d175e73a900b1cd50abe2bf85d700421b8479f80031e461b943ad8e890b7239ec157900b0c1607bc7478f29044220f2157ce7b201600dc7478417055d17b678e90de8bd33e244554423884629b22edc4bd10b5175e2dc83cd0621174e010924e8b9b11548ca45c5879e2dba2a2c6e90a8916ce169929e8b4b165c704444f889e167e2cb8e8a8b330f440f6458d89863f8a1f7c59707dd11660d78e8e87df0fbc22c8063090a36921f7c59707dd15f6701801318990fbe1f785768af730f40058bc28aef12146f34515850e06bc28a456f8afe0c42253c4bd094e2dca178c2f1069e3da22b5c02900221b6437d81f1083209243c18f3c8aa3164c75d454f85360f621f7c59707dd14567388ea3160e3a8227fc5951d090fbe24283ee8843006c37e43ef87de005427f85c1084113fe1f7801118cd128615283d888cb006c5cc44219cf60db6232836d0aaa44a21f7c04d07a217045b783ef06be0e640ba89dd0a3209247478e7b0842319a22cc3d10011108626184a10fae1e9440e8a3d095a3fd480386d10a2a116422e84ff16ea1082250d2f7004233aa24dc3d102e9125e00a801118c90fbe1f78461890a3a2a1f7c5c107320d7c242820319d62f0481c84bd24be319c73d801124e50fae1f58440855f0abc19542a389b6146c8c141b39b4e126c6c2849708c206cc1f78d251b6249346d284a11b420a8c26d8fd9130e1f5c65d878120f60b1c567830d1b5912861f782f508c1126e10481b2892f0fbc23080e90366369c6c28da9041236c428d84970936020c5de449b9a123694006801d1ea9125e6848da521f6125a239c4d9031911866d7846116fa06ce0d98da2884b0f3c1c641b39b0a005423981b3084a0fbc24d801521f609642a79065004e128224dc5510936153e1ae8af90a9e0ba468d45519ffa44ec57f825704e6083c1e5854f003a008c5c6454f8dd2456c25e84c30cda36b22a0c0230a7f)))) (q (q (ReplayFast.packedGroup 6 0x38e07d809b01c6165c2e940e38bae038c2cb85f48bf707c400d817f2006025411080cd152229e22fac04b0136006c2fa8e6d076e4b0463145f583e2006c95288308be31af488f45d78bae165c025809b17da2fa43c383b710622fcc5c0829b057211441138bf509860a9a2ebc3ef17dd174e745859524ae3a8a2a7c29b10610ece2a7883081f7026c02580fb00be0ecc29340fb8136012c07d805f0766167a07dc59701c6026c025805f00120ecc07d8c6702fe10c207dc09b07de019c22985d309da170c07d45d3a4863fc46aa84d3026a3452276c4bd098616ca218c05f0a66067c0b441e1897a3ffa07dc22703c1038e025809b07de165c02f80fa8097038c025809b09da414404d804b01c613b40068011002a165c1e9843106fa49fc63f44ed802213b41e68b7d0b2e0df464544ed8022005464183b70ba5038e07185831716165c04d804b01c6291c74540e38b2e038a0f0c471047e245a090c6e90f4a3c6c0f08f1e81c713b48e284ed01c604840258e7f0136012c5f8801b14b6105c374824916062974110844b08a6237c1db8c9689db038c09084ed1cf62e2c5f6925f0036247a276c04b1d15038e04d927f1cf6026c09080e324fe012c04d8e8b07a60df41e98b8b06de497c912851911fe0a94375875c81c7026c93f81210096026c276802501c513b67458b6d122a3a32071ce6d01c63552239c6e90f7a114c58d829c82430fbc0258e891d2a492c276928c80970fbc0d9809b00960484239859716fa003400885db062a2e1a239c5970096026c22fc0151cf60edc24b4431967e0edc60341218096004400a83ef0136165c090404b8412165c0254309854a077a037c4bd2029012e184804b07de06cc04d85bd00de10c473d8e8324fe17ea218c51d086228c493f8a5b09a6105c68086f907ed10c62528e8f1a660a94261908d0afe182c7b7844b176d01be2de851d0b0201bc73d845f0c160cac350843088bf39ec2f88e8d0f663c8c7b6859510b23a421fbc01b17e90f8625e85b28613165c02583ef01360c2473e8e8905930f3c0d782c8861349fc74442c99d32117c5f742ab8c1a2292130c4d909b635ca0a2c253079504860908edd062a3222090cb7d076e3202071c135053222c410d80e3009d02fe10d8aaa80970fbc0d9809b009600340088015024202fc2cb82aa824339f418a8c6880970fbc0d9809b02420c240258d51004a1ba43eb87bd028a14741ea900b1e4e175c90b8e730b720cac1dd84bd07c239b2025c309009609841558f2d0412354a130cb7d04c2354a025c51d0592012c01483e121fa11cc25e84c3098a0fdc7968d5c87ef0ae419585d11d510b260ea878705920fdc8c88d5b243235721fbc7d714ba402c753404b87aa14746aa80250dd221443eb87bd1d22402c2f8804b1d1d0c2673783f71aae00940ea82890f0e3a5c1648e9909864a2c1db8c6885931c7c14b858100de0d3c34482c918560c222e6cf2d1aa50fde1048e7c82430fbc0d9809b07ee048428e814507aa173473690fd07c21f5c26284bd0bae0cac73945cd828a14740c78e75211a114c1db8c62824304842cb82ab16fa104c27f42ab841239ea090c5970a3a0aac2e68787082617d490c84c3211a3344229801b17e604844a888788beb165475645cd8a3a3a3c261908d19a2114c00d8c6702422fb2155c71f0b020bdc43c82aa886312f421885e487ef0fdc73744a9844e117461c44278036241497b8f3f1fa50fde14484132519051628e8e6b062a318c1fb8e6d005217340a285b91ce50fde1ed8add17d211d41fb440d9d0a0c5463843f780363d521f0c02921fa3d543eb87a509520fdc1f041d98b2e4baa07dc3b31d11026e2cb820901f600541f7809b036639ec1a1849681f7082407d41a58dd21b9414d87d70f4a1d6c3bf81d882634be491840fb881a03ec67483ef013606cc0988597034a0d9c67741a5834a00946108cef08a628a20d2cceb19de3644652413182620fbc04d81b30b2e06941a18cea834b33ac0d2801b004a2e4c2138ca4834b0f3c33881a500fa05d4678440d81f60fbc67640fb87de026c0d980fb081a0d0c293440d81f604c41f7809b036617d42068597054a0d0c745890d1d1d17d601086e90f4a1f5c0e6877f0eb60b4414d81d980b605fc2f987f7066a12f41478ff503b2112c8a88f288be71fdc7ab8814884f109c54091eb157d03ee1f780fb18ca31a401085f318d624545b68c6c8be700840d2859718cd069637487a50fae063c55e8c6e81f7008409883ef013606cc33881a500fa03ea2d9ce8f06563a3207dc0fb1d020dc63c3852680fb000c38286e91006115411385d51e3601f4152837081f70fbc04d81b30262069401080030e0a03442298b17097a165c2d981f1019e236401d8079053604b407d45b387de026c0d98453162e12f47e385b317e22fb42de84c3079e2dbc5fa45b387de026c0d98453162e12f47e38131187216cc6198e8a8b672c5c25e86e90f4a402420b87bd0dc2130c2d982d314e604622d9c5b31e3e0a6c07e813507b635522d9c1ef03762afc4148d5f219a35720d2c1cd0efe008473e85b3034a3a522d9cf9d121a3a6430b82a509e220a474d41a580420694144c5971d11069637487a50fae17ca098c3ef013606cc09881a505120d14440801107b6165c63b42898022005463a805b0766) (q (ReplayFast.packedGroup 6 0x164c6bd47e181be013a3efc01d004e2ee23e9c2ed05c2050685e81408967009c26d84b2828705a41bb81428f9b078470947c3803629ba056c01701591eae1e9876e8f2f451c7aa47938a6e4062069c41901a51e4670c8e21100e313a3c6c00b1ea91e0e37481c98f5a1ef43d281c88ee70df409944438a6e12ec2ad84428edf01840044763848a33ea3b0c2b3052904a617f81291ff91cee1e885bb22311cce27884ba8d4f0b1c39940ad801602b231ac01d004e2e9a273c37d188503360668094828732f41ab408596fa02140f0859502860054273801b2576165400d80150096092461982210896114446f8f0e89cf0f6c5fb4143810a165402581e107b6139c6068eed01c7006c95d408581c60f6c0428667028607841ed8bd50c6a0edc71c874b18a118d666b86190a0618d4229851b18c118d621691c5079e140c0f6899c8287038c1ed80850cce050c71b81e1079e06bc52d841717a638d20c7c4c307b9050e66b814303c210b41e780170c32140c37484530a3a1f5c3d281b3157a07b40d78c5c82870f6c5ea40e39c5602163b081e1031e411c04280e3002a050c28d874b0a0630820a1cc730ee633da071d047010a019c8238af903c2498400a842d050e0f6c8e283cf0ec6038c28d850303da06cc1ad853d021629c4536834114de329439d8417029e2bfc12b815103fa05c43db83cb0312298c353814281c710b41e780e319ed02160f083db010a2fe43a58b80810b078421683db079e2fe45c980850c691d860f0818f24c20f3c0d790470ec21dbc3bccc6f19e61dce22986188edf0f3c0d78761208e1d8e0f09261002a10b41e78cf301c707b407185028ec3078493083db17e9186600a8f8e831f07841ed818f17d600348238e8719d211b628d8502831f11b40c784e1208e33a20c7c18f1d0511b61ed8bea85af05d4740426f88da237a0f0d1c51bd6471416b8e3103c23a7c8e283db17e247141e784a103e63a820f0d1c505ae38c413781e10b2a05e475141e1a38a0f6c5f88e7f08a207846358a570c3107868e28e7f08a20f6c5f8800d00360f640f08b1685af07545be82d68ebb138475042d7885a0b5a137d1c51bd6471421683db03661d747188bf10942012c00d800d1d423a9437486e10a420d0441c877d0d023cd45c8869704de3a8a3aecb7d085a07543ae42d7a38a0f6c3ae82d71c621d8c8e28bf11642005c8e283cf1866114c0f68c6a8ebb0f6c16b91c5164206cc7188bf10eba31ac3b08763a08e33ba3b0c4531f1d1d768e28deb00ce1d741db8cee8ebb47141e78a07002e138455c88370dba297439a8e9f02ea3a9429083410d021edc0a742d7a38a39fa0c3c2d709ba007c370818715e1194e16186528eaf11b47c54545802615123a8c9711c711d2e28d84530e2e3cac7eb464fa38a31aa0d0c2c703411306543828c814b004c8434085802a0d04085851d07ea29b453884170e761e04374808502a20294147444da38a3a921dad2a7076a352a052c2c703120054052906f210a2bb4269864f098212fc226812b168e172232ec2d30cb91d060098b3a80670be401983ca8e7f00540098c3a8c7b18f4341473d890a39f238bc0130e2d1cc600984728e57004c3f342118422073a392ceaf159e37ca38cc29d0f721ef439b877d26811c5e2298f2505391c062c283ba8dff15940d483a70cc11bf644b813c8deb013424b46db890a39ba36bc0151cf91b56152869910411b466228c81002237f2367c0650011139e00684e68d9b165433946899ae6005469e46878d121a1a35fcdd30022315235dc86914fd19d633a8bd90016315235ac6b5002a003c5e246b78d6e1ae65f5800d1bc91ade00a800f17851ad66fa800d17f5199e56886668d3f1a7c5c78015172d1a7e006800f19911a7634e800d00222dea34ecb8f0016307a345c4871a811a26007801317051a1e5fd800b18e91a165c0801317d519e65dd800b185919d600780130a1e2dfa339d2d51c05199e6df8dd28cbb062c32ac3410a424782329c0ff02a707440a981d28c9b0aec37b46478d322882320c27903d118fe1e5825111a118e65ce81d28c6b07b40d940818102073a318c45115d918a62299284816f0f3c05b8008845b08b45c546278b0e0c42312c01323250abe2c382ae806b0c8401a4623873e0d5a310c887116d185e13988a68c2b016c5ee460787822102302c01324e517ee00091ee892f125c8f6413382662cfa2fac5b91079175e27c8b4a8ba709cc477404b8372012a083c1070e4a1a7a2b5c5811059117e00989fc882316148a243b38682201451542c98a423d5212fc69908210696750832b1d3d05562398e6a81f7017c00240e38a3a06ca04dc6bf2511012e025809b06c2026c025805f000a026c071859708bd038e04d804b07de03ec07183b302aa006c09f8e7d0a4e19c41db8c6500fa1e1c74041558096026c1f782c902aa07c400d805f034a3a2c20c856b18d617ec225873f20120a6c3ce825f0e4506961db8c6b00364b020aac04b013605542cb81a482ab07c400d83cf076e055496081af18dd069600d813f0ba6319c00d81a507b1174e338845300fa13b62768b1685933a54164828887672fac1d9859717da0edc5c084530b2a30cc5fb802524e22eaa1d9cc170b2e303c7d88a3114b606bc26984170df23062071c0fb01c6012c5f583b31cd5) (ReplayFast.packedGroup 6 0x173601a91c51941167612c9065101e00d42bec3d306f9159e0cb81668a9b4c7c7444517a6663a6c2c98035238a3a22259c4c91cf900d68238034880b3b940f08eb6837f105c0fe417d802a06fa05cc011001a2e1a01cc2bd0da500d601c80b920f60bb439090c914be091c01a40b9817239c452f81ef20f60b1c05c80391bd63a2c6a182091cfe05f400a89f31d4106fe0068c0a817300e405c81bf09664c9473641bf81724ccc01c8e6d1cde39cc6f181bf1cea0824735801508a248542c98d5121f639da0dfd32502fb16f452f907b04b24c2c45286bd02fa2034351868c821b07bc7fe40b9807206fc05c907b14be0b1c0f784051bce3a3c1529005002a00444018e7a817306fc99980b9007206cc83d82c71d12297c0f782591616379c746810d1a6639ec3088015021645f48028d55097a0a6c12b92250c6e145c2a6410da0f60b1c18a82150a32319c7f78e8e817300e412c85bd01720432259c2590be112661a58a8b05d22b8a202c5b9191e161c350878b14ed0dae35289f484ff164c78441bf837e4ccc01c82590b7a09fc05cc6bd017109fe12c810d03664c7c83282618b2609545fb410d84b2043483282591616017c52f80c304fe2a2c0b3817f10110956006801d1a02093e2018cce80e70034039424d82fe1c8c44b86de837f09340df410d84b20432126c2590072447c35e9314837f4ccc6f48ded007216f452f825920ca2f0c2c98df1114a08242ce85a91bca1064228846b130906c62de84991fc90656152915717c104360cb8a948073411c01c406f9ce2078474a4039821a01bc01c93330366065417a8d431d15065629e835b03620df40ca8ea4836341ec1638259013a07547528e711d1631ac74a83410caa0044290828f166a1dfc3bd83971956159c126868306d61dd20cace711d2a0d04290897a821b37ac01cd047007201bc999819505ea096483d8a5f196a06cc17982ed021a06c40df8e931aaa3a24748824f18cd06fe00a81bf0a3e461c3f441bf802a3a747968d6083630164572861707960ac47c9410d89f606cc29e899f1bce06c42c9837d021a34f20d8c3d50362164c69e857d1e5906c636891871a71065603793330a7a00e483d835b058e06542da8b8512f60df47448e6d18ce0a3c3ff829c832b00e412a933300de06cc83d82c7032a06c487d851f002a461c6a88341051e1dfc2028d56836300540d88593080a1dfc3df8e76836339bc3f78e9a832b00e412a933300de06cc97f90fb1d3a06540858d60832b00547968d5080e700743724039a08e00e417a806f266614f403981b320f60bcc27d8195134a39ec17982f504c2271c0d882f3037e12cc00885cc8967164c64241bf8da2461c6b84195a0f60bcc17a8315032a147c0df8e911aaa319c0088019081b020c5f641bf837e164c20687f91abd06fe28f8593192a06fc6bd4195832a3a4a0dfc011230d06563208593193a1fe46c1410d89b6271a039c03905ea328201cd047007201bc25993330a7a02740ea835b0e22096483d8a5f03660b1c0f780731cda39bc63180111e5a354489d932480e7147c1a0828f1056478459a877f0eee0e5c12687391e821d4c3ba814f215a1d3c379854b09fa065426384db021a06fc0398c66807301bc25993330e223a1c7498db11d3a39e4639851d00223cb46b0907b21f60b1c75884d9031a12bc79d801d0fae3efc3c080390e491c461ad853d00b20c540048b61134a25ea320c5931e1912ce823825580de328499981b30ffa379a127c4dd03cd082e0998dfd1a6a2f1c70184f51c09079e2298fd682af164c742406f80de055c83d8a5f05da082a0b6c05f02fe204c134898905c20f2c127864101c1055e037907b05da297c0f382f5006a0ac40c0825482871f346fc406fa08e47e40378e71266601bc02f800502ae050c12c907b14be2c2c16381ef02da05fc36f829b1cfe143c802416d9cfe31ac74a8e8b17e2114c79e41579bd601be82391f902ae4c2c259815700be00140378e6d0d6a0964404818921f6427483d82c71aa2136c94a4157907a096428b88270287050c2aa871080df47e40b6806f2616055c259c1ed02fe43ec41641578a22017c00290fb04b241ec52f8809058e07bc0c4815704aa0a6c145877f0eee1d4c259884113d239ea420cdfb1792298469b44b3826612cc8028d3084ab096458586de80df05b4288883d0aa601bc2aa81ed02fe017c7dc882c80df065c12a8799119a0b1c19a835706e60a3c3fb806f0efd20f612c880f901e065c404416d80be00140a18841026620f44248de704b241ec52f8b0b058e07bc802829b054a3a3c985805f0a2e2e8c1e58379070a05b2424c143108220f4424805f261600140a188410266145c1ae83cb030205b419a837306f22e8c83d8a5f058e07bc14790050efe0a948ea86e49093017c0028143108204cc31a907b058e2d5c147833502da0604421caf905d121060bf8815197a20a241ec14304b2203a416c9f110530d5c1b9810e904f3e6c5858a93217a0e9c466480f9f362a4c1d38808901b154c944480980be030c34881e8900b4c2c28b835d0cda0f2a401c31518cd050657c8140880b1eec7a086e5080a28aa3fecdf31bc641ec87d82c722ce34c23fcc0111e591fbe26c882a8fd3164c6af41cb8b263c1a0a1c19700be050c0e547e785ea1f4e3e990aa8fcb))) (q (ReplayFast.packedGroup 6 0x13421e44a78dba1cd428f915d094e063228bc5170c2a08f467f810e8a2f0f2449586de89232fb42488e8e887b10f4277c581066d10f603c843d01060b5c8e682c7041e3a3c73d82a514a6455c11085190f4a075a21ec07918ce01e421683d117da10f473d922126123a3427086271d1d10f61e884e11d1e16fc3138e8d243e112c1c441878b7e17c20afc07900fa3a4a03cc07919ce01e48e2815f090a0f6c5f48e6f1ce20034236415f80f201f473c407980fa01e424283db030e13bc9308cf719da33cc57c80850e9610f4334835d18421bf4160815e89df061c67b8ce9183633b20c3d1c5030d101679f815080f301f42428405002a13bc00b807903c202142708a070dd21d6c3bf9231235e12f414d85d108da3aba03cd1c500de3a7428b807918d1145e00b8015079e07b40d9810b1572281c3708d570fae1dfc39b815080f3005c00a80cf140e1ba436e80030eb61dfc918870701a246bc14d807882a30d0428f90bf02a20a3a277c01507b613ac5f781e1010a146c68484ef14dd13b6269882a89d70f6c5fc4405890a0f6c5be91c500fa10145f5800d1d0e11b473e42e7802e0b9a0a8c6a702a1139603180048953182c371857f0b722bfc57c83cb23822302220c4ad0a221102245c0e504e22a1222cc6e51e3e206c0f7861d0cc62d4a1b5c5b906d50fae1a5863e87c30a9478d42f9971614d41f5903885cf033c4f742d7802a004463f424d83de1d8a0c3c1e11a1901f603e8e6d00fa2df46f18e6b19ce00542428e6f07b62fa400b8187147e32dc739418787b62fa400b8de31cd600548e28e71248e39d20aac44b10c104de00a800d180d01f603e8de7198e47146f581371bca15dc6f483db1786143c00b86e90fae1e9455e8def147e32dc6f6413780fa2df46f3407d80fa2df403e813702aa0854747415597da13846754137810601f60aa807d026e0f3c0c383db049a07b402681b305ae33a45f586b9258a39f216bc3cf009a07b40d99261021606bc22c424d98ca30845c0926118de28fc636824d090a31a2126c4510c31061e037804d18d504de0aa807d1cf633ac7458c67030e04da03ac53b00ea103a09bcbed026e35540858da5002a2a8c3ad877f22d2093209bc017002a01347448aa309c21b74374875b0efe3d2c3eb82e71b4a46bc14d87230be604dc19a82d715150b9e6688f2707c1061e0aa8e8b002a33ac0d88d550216007c92a81871b4a1ba43ad877f1d221f5c8d7829b0be60cd424c82d7851e0b1c89e41b1809a3a2409a81b11d1e00cc160c2c1208106c609a8611098606c451e900b095a134c6d285110ed21c8c40a82e7194d06c61528015240d00ce09a926f006501f60aa801103620f3c17c807d19d22fac00b84e10dba3a0c16b870713f6099473e407d890a0044338806f24c2122c0858a9709ca28fc2548ced00fa33c2254c01100061ba4372875324621dfc25e91af053613ac2548bee89d7174404244e580ce3a643bc8bf48917116451f848b1a1202145f78ced0953488474b448b9aae32945d584e51ab5116674c8d5d1a12021217cc3db0363055473d8ceb1d1606c45f682f91d1209942708e8e85f3004400b86dd0e0e114c4fd84ec836305547458e7b03620f441658da50216355422c8e8f026a0044033926f05f205d4746851908ba18fc1e382c1211e03dc0f7817123fa437a22cc1350022019c30882a50c12423c0f789e9200a1d6c1638f411fbe1da20d8cceb00223a2422981b11aaa007c1f684ec83633a24229801100ce04d412b926f0c7e0f1c84781ef0b1a3a3c16080f701fa060425e8937036501e625e80ff01fa05c4096807907ae00f20aad05102aa47140d88c6717823a220d8c155238a0f4c73d8e892072170425e84cd1d1e0a94008831122ae1e947fa845d24bd05568e2815501d2355482891c507a639ec6758015003e000c37289150ea61dfc7468aad23723bea0aac155238a13ac6aa415584122e2c8e28e911cf633ac00a848b003e0a9448a8efa810f021c01a83d302aa0df46314155806a070407480871aa2009c9998e6f08b200440aa801114be07bc11d85ed1ce5021e0e080350362021a1f6c011095106c61e982590362297a043c25920ca0fb401a81c108b20f4c28b861706fa00d4074933320f60b1c52f81ef07a61dcc043802704b218d44048189006a009c2e68403252918d661881b28c2f00d41e985170ee6070422c8a5f03de41ec1639333200a0a9474c84cd1009021e802829b054a021c6ae43ed84b2419401a81c108b203a43ef933307a63a741f6837d0c2e3a1c2398c728c2f00540088c868b9b1e5c94a445984b241940e0803507a6145c3b98de508b216761b78dec88b343ec31a8459122a00d228bc1c107da00d222cd3331bd1070601a91c5038239b499281c184b2419401a81c114be07bc83d82c70a2e47141e9859d1bce401415284588a2f0964832803503822e2c52f81ef20f60b1c2de85170b3a4c5480282a507a62c7c5b7920517ea3a0c00e89148b3b00d45c583d30b061dca0e0c1c1006a47147369325038300d48e2859d1d26297c0f782590b9a145c21683d303f241947468bed001a0df428c8c67101e070422a81b3250e1d6a2ceca5f03de41ec16382590b9a145c216803507a607e42ce81b306fa4bfc1a0828f0eee164c3a98ea921be31c22f8c3d30631) (q (ReplayFast.packedGroup 6 0x16ec63784190046033c17380030dd23cf40fb80d10f5a112c01e844508ea1944056840b072e041a086c5c3071e008c0864049849a01e401982610a76012413684671d3e3a045f990e301da3aa2136cabb0896103c23a85c100c60a94011826d1e7a071601181c518c909b65f58a0f17e10656152889117e5012629d85c10092438c6a18063032a055a024c5c30a76018c2e0804884c301e412680331576112c5fa8f3d1d0509362728078838b02b4550824d1e3d0436001875317ea0a940e28227170101e60868079001a2fa2116c529203106c623d84190c61061e20c817280f304346d0810d19ce043401981870362008c737847b045a39ac5f48419077a39c48b8826d0f7a01e473c422da2e21ef403c82151cf107860d78ebc8363061c0198023021a39bc5f48e7508f606c4735841902e639c48b881c8836304340c38033036239c473791710f7a01e42c18b8b1cf106c61678e6e830f04340c3861107a216fc90b8fe4830f04345f48033026e39ac0118e75083205cc73891710f4a030425e8ac282e72b2c8034161a2e22f82086c10d001a05cc0b08b9282e704340068bbc82c304340198173001a00545f786b9030e13245f882610ad22eac17f8160830f2fbc23d842317ea2fbc5f891a304121ee47df902882e7005435c81378b7e0d7a086c137197604dc019810d19da2e4c00e86e100063cfc41a8f2300e633cc0b98cef030e1324674418788320d8c2238cf082e733b4680920d0a3a134c26c8ca519ea0bfc3e0866119ee1acc517410d89de00cc09b810d172633cc00e82a502e633a40c3822d1842217c5b68cf082e72e4c00e82f9030d04366778b9319e60a940b98ce9021603b446b8ca5021a33d20b9c01d02e6061e4298cf682e70a9400e85c102e633c442f836d184105ce1e88589155904de0198137036605cc0c380230dd21e943de81b104da078403c8bf908320d8c2238eaa83c3008c374826d23161dfc3d283f517de3a740608b91097a0a6c2e8854c8363008c37487bd04da12cc03c84c91d0d061e0b98033026e008c0d986e10e6e462c3bf86e90f7a1f5c0d881e1030e3a5474e810b02a2355a0f0c1b30362184401186e90f4a07841678bf1083203041b181a5897a06920f0c1b31d2a164c0858e9b1aae1af417f92928363462c3bf80230dd21ef40d881e1030f01e40c341e19d2a3a741a08b910536129a0d8c0230dd21ef40d8847b042a468c73f41b1842a39f20b9c033026e06cc0b980230dd206c42498e9917ea11ec0e441b180461ba43de84931d323a0c03c82091d5d01f60118e991d4201f45fa4173806604dc0b981b2830f0b3c7524173a3161dfc3ad91b91d320b3c750415f8b02078209bc15f030e04dc0b98bbc826f00cc0af81b1030e04dc01186e90f4a030425e90390832462c3bf875b23723abc1a0828f058e07ac02681ef05ce31ba0d8c033030e462c3bf875b20a246e47414137830e04da0afc15f1b5200cc0d8815f1b462ef41e884051a4a16fc2c98daf1ffa0c640f787491b59101620c802309b63cf48c38cc10896144436042db89860302160cbab02162faa0afc03303620b040af83d10eba39fc2df804d18d648843138e9e82bf0f440af82db0b76161c7f242db80461b8439b918b0efe1ba43eb82db009a054420282650b3510161328e8685b7474414d82db02163cf46ad804d08ba309216dcd530b2645540848e8482bf008c370873723161dfc37487d7080a170c16d815109c248140af4405809a13841c7ce831d4e488463742db89c23a0c0858d5c85832fc4019918b0efe1d6c01186e90fae06c4370873717d6042c5d5815117f246e41328bf483c316fc18841b18b7e2c7a0b9c4e11b59057e1cc8eae826f008c8e182a517e901ce03991e680fb11ec282407988f628aa019c0331bce01e40198de280f30f6c03e83cf03da00cc24281b316fa37a403c80b99786003c6f2407d87b64714019807d090a050c5e18cc70172002c61e40b988da37a203ec03300fa37ca044c503178501e60f08a71198e2ae45e1403380f200cc73640658e6e1df4202403380f233ac03c843d011202e4744803316ee17345bb8c6700ca0a948ab81730f7a1e94229829d1f663fd2032ce8f0a5a1ec2019c08907a602e403e8079087a3a240af8c11170a06cc03281b10a4228746aa80e9026a00cc74881850582410451d8e8f053612f48ab84c1107218f205cc08907a601e409b82db03da02e216dc079011210f474482db002e000c3828137071e3a3422385b71d1e0a9478d925f0442182c95a8458871f0f4c03c89fb03da319a16dc07917d904de03e8079087a02247498e89170a06cc16d81370992124216dc521143a2fb4551877f106e0a3c341864b1d2203a46aa41fd900e1c2c4fd410183da05fc4f88cbd06ae0dd41e38614811301e474580790112057c08081b1802a05ce0418e7a820301e421e8e89010639ec0808c67036216346aa41018a360a7439587bd097a1ba48ab801f05363dec6aa408980f23a2c0af8079087a3a24044800d17d902265f680170dd21f5c044851b0f7a10dc2a3818d09fa3d5423b8aa3106e010c5af810105b61f641c7854715461dfc3ad84e1235e05cc26381fd0a910e3e28d867b0d020e3c32487708b9b020c16b458d803e495494b86e90eb61dfc0d987d7235e05fc8758088887b) (ReplayFast.packedGroup 6 0x8c37487a50b6e09fc2c3820f239a41943058af9006e075c1d2820d07960e0c8e081e50c6d07168c5875b0efe46e42c98e851d06056e107815a8243008c374894d2171043607e80330b86462c3ad877f2372481419b40fd821a03f40198023018204840e28ecb08f62a7c7aa8d9b0a2231ec5bb81b30976134c2c98a4d1dae03a46b441c580461ba43de8e6b038e39ba090ce731cd6013401183ed18c5043607e803301820434090802323161d6c3bf91b91d2e11ec7aa85110f623a9a090c1c50046462c374875b0efe1ef48dc81c71d32133409041c58046462c3ad877f237239f423d8f550a221ec4741417d88f6201a086c03301fa04348c5875b0efe16fc8dc85f11d4d0436019803d018203f4086802323161d6c3bf85bf237201341f685f118dd0436086918b0eb61dfc2df91b90be23baa086c02323161d6c02686d91f1a0b2c0be81ef03d20944086417da1be3192086c1eb211e0b1c09681351aa643dc6d140fd81fa03040198e71021a39ac01186e90f7a07140be8eca838b1ba42628e6e821b39ac0268e730046000c631822723ee117414d845e81fb00cc06080fd021a3a5401186e90f7a2aa473f84511d3d0436011918b0dd21ef4086915b097a04840bec47b129a2aa2090c75b0efe46bc14d91b90b263a642e88e9a821b008c8c5877f0eb646e473e847b1eaa146c741810d1d0d03f607e85bf07a200cc8c5875b0efe46e418c8ea081fb03f4080c3d100c6304207ec033007a16fc1e880230182462c37486dd0eb61dfc38391b9235e0a6c080915b009a12f407f80fd02e204d4090810b185e18946d54121984a18946ad410186323a0a060c0830079026e0f98e9880f3118c3c784bd088100f603c803d01361a741a2869e813701e404d803d06ce030204dc03d001a005403c8033024205f40e28c090136040423d859303923032080c1010265072609986bd095204cc0bf805b0d76136c831851102d2158c0fd409b8066048401e8015001a01e40be81c5181211ec0998593181a0404099817f0b7a1af404d825703da0bfc7fe913d0cb618543ed8cff0e2a204204dc13302fe016c35d84db20c6144440a81690c860d2c2af809b0d6107162cc8132824300f406083cd03da01e2060c00d00222e0201ec03d19ce04840da803d1ce200cc01e80c1038a2fa423d84190a19030601981c508f604840608023007a01e475b81c90a7e3af20e4c0330b263aec35e836b0c160dbc88f86e30dde16b20e2c03d1cde04841e8836e824303040198023007a01e40e2847b039207dc09087831d7104860198079007a03040e281c903ee06c40fe81e1024215420f0c3d30ce207820fec079018200f401981c5039207dc0d8847b03fa31d42a887a302fe145a0fbcbfb17fe114455487b31e463db472784bd1f8e30142c98c0310b23004323822716ee2e0a0e4c47b004607240fb8eb90a0a3b4a0fbc1b11cd507265fd8bff17fa11442c98aa918061ecc7918f6d1c9e21642618c00838b00f473784ef007a01e40e280431cdd07160198079007a03045f481c503923b3475a8ecb1d922e24261822b020231e20e4c5bf1cd639c473985930832008c73c81c903ee39d426190070d321e743d086fb0fe2186c332804103de3ff473b41f780c6008c5078d6a83932ad473a41c59cde00cc01183d1081e2aec23a844b1cd61064804879d0f52102c2c981c509b639c20e2cd5107ce39da0cac4d30f4d043e23d854081cf182c2db85e720a61ab41c2810e818300cc060803d00f208ec23d8be9068a39cc0fe8c62818300f41268e6e807b039c060803d00f200cc0ca81c5121a164c223812119e907165c98ce919de069600e8419077a3cf4201887a832b00f426480e7018200f40198215172600742c98195061a34620cac59300fa0c3469141218b02133409040e7818200f42778cec818300f401980c101ce11ec011879b1ea90486334862f0cda1aba060c033004600f407380031e4604840ca8bf10b263a8c8e1829b0ba212f418680c11cfd065601186dd1e961ba423d85931eaa10d428d894d1d620c3474341218046000c7918611021a2fc410a8e7f03620694060410d80461b747a586e50efe1ba423d85931eaa10d4288894d042a3a1435e8cdf0cd2041e936865a81db3b9c6a940e78066008c01e80e717de0fd40018f230a9a470c14d85d1097a133c0608e7c81cf13bc01e40738b7a19a435e87151086196a01ec03d00e601e40198593016633d2068cb8b06de02b635e88c6807b00cc2498033007a01cc23d80230dd22fd40e48e8308f6008c7aa85110ad900f60198493007a3a6203ec6e11e7e146c7ec84031ea901ce019807d19e601cc5c9407d815a00cc01e8023093e01f474140ad815a124c01940ad806600f410480231d3211ec750853f1d5d00f603c80430079012603187928087018c2df8792807b0934019803d03aa33bc5c98cf301a233a201ec03300f20934024803d0b32010c05681d501a20a940118c6b2442048474f40d188320a9416d84c3156a03b437c87a50f4213543c087f11e620c4c56740ad96862fc2021c0ad008616ec0ca404380462fac15283f51d0e010c63281c5032a033c50084791e3e233c1108223044a07dc19e857f0c16039c3b6905313f102b6152802323ee319201ec03300f209342cc806317ea04fc0868e831d4e))))) (q (q (q (ReplayFast.packedGroup 6 0x214478f851103de2a0c31040ed806603b407e80ed0b26118207ec2f51d4503b601980fd01da0462094cca502f633d208cc59305ea33d2076c0fd01da00f400a8033023205442c98157025201cc17a8d5e82b735840bd8eb082af130c011817322ba10640aacbf906d235820a8c5bf07a2164c527812d9aba05ec75641299a4a05ec6d7411981fa008c01e8015243a03f401985bf07a20bd42c9810d949e3ab207ec48519d6121401e803301fa04063908d5481fb00cc17a84851d2212142df801507a2279c5278e8e81db00f401990c901da472486480150e421fa48b885930fae47cc1328eac81db12146758015090a0b2c86487211d2236946aa818b003e13744f392951d1e0b1c38f403d80660bd401e404980b605fc13489891026012201ec0ed02ae00f2039c2f304ae2bfc03940ed807a03b4041803305ea003408840ed80660bd401e8d4300660bd401e91c9007a03b410480fc80e72be403983ca81fb164c74d810f1d6103b601980d38b7e2b6201ec03d01a639ec006840c81a700f45be80770d71030651b824704d20126170863e807b00f4675803d16fa33a201ec0491d1600f403cc2f5006500f6024803d1cf600cc03c82f304d200ca03cc07901063a4c7488e891aaa13d45f640799d26355403c84e51b4901e628f801f10a23a42024c04916fa39fa024cb7d007a012439e851b00ee140c5f54073868e1402024cb7d1d0d00f60198a3704d20b844f24033807a378c01e8cc701a600cc01e807900e603040248de50a1e0f4c6f98de9092e11ec0f681c50365034e01e8049018201e40198de5004637a437483d30f7a071c2ce40498b7e030402480790dea00cc01e80c100e6034c0748d8523161dfc93b8023051e0a3469882c705360d740c591cd1272280a069c03d00f237946c2803d00e600cc8c592770efe0a3c16381eb239a07bc0768433025a034c5e140eda4ee03b469f92af1c4d03b66f892b11a61030601e8deb007a01cc07e80ed0182143c0199315215237a46f991e9130d03f606080790de90306076803d006603046f581211bd10306019803d01da01cc03c8deb0b7e0f4401180c1262a0c6407e80630b7e0f4418c8d31103e42a47ad85a117861c0c23a8419032a04a207ec0230dd2462c37087d70efe1cdc5a18d8f1a76054471240c18202042c6c24073806600f40398b8b0b7a17c45b6852b015a4c52039c03d1bd600cc01e8079018216f407680730a1e2be407e810d0d7a12642998694821b00cc01e931481fb00cc01e81b302164c548548d3080e703b4019803d00f2030408c81b300e6473457c80fd05d214cc0864073804604845e5830508321ba403987a5200e385208cc0ed006600f403c80c10046042c37487d701fa1af40aa81192152048469c41558cd24a2432d84d305fe1fec69c4119804604845e581871c2903f6090830481db00f403c8de48183379424d82650046013461e881f251637b203cc08320a200f46f5820900f2019c1e68033007a03040f681b3133e49dc076847b23461ee439b877d1e7e053c147828d095a152c1878df307721bb2076c0c1007a37a2060c04500f300f42bd803d00f203040768c470066008c01e86dd1e9605f411d8e1a81db00cc23d8023007a08ec36e8f4b085a14fc3c840c1806601e401e80230dba3d2c1ea83cd187a05f46ff897080f300f41048de9007a37ac019803d2316008c3708f3f00f220dc2df8df31bda2abc6f780c105963612060d2770a3e477201ec03d01fa030400a8ce8807b03f400a803d018239aa01ec033007a03f408c80ed01821b5c23d801502aa2ddc0d9815b1d0e07167bf83b282b700542c98b8b1d0a1af45b6826b0a56231a0aac0fd0182125a076c11901fa005401e803301da030473f80150dae3a1c4c384db02ae42a46a940ed806600f407e811901821b5c24b801502b639fc00a80ed036605540f640ed88f629a42b484d301d9056e00a815682ab05fc1ae81c913e1046607e803d009a020c24b40fd81fa339c08c815501fa030401e8033038a33a40e58b7719da056c610802708e5072e0d983d306de33b467b815b19e2398c22887bd250907160aa83d3038a16ec2b741c581fa055408c8043009a32ec67b8cf1184213bc1a08a4b19e5046601e81550396075c5c58ab702320f4c07e803306de33b467881c51949075e5c589750a6a419c32b91cc839703f48e48032838b009c48f4155838a03f401e8033039633bc08091c90c7633b467b82a302a9072e0e2803d023203f40198cef0b7a473457c91c90d7a42a424c82e90d2a1c542888b43230e32c20e4c35107d5071607e8ce7023203f401e803319de07140e484ef19e5072615284c322ae46c43eb87a50dca0ffc51e41c58366042c0adc59302ab32948548cf4823303f40608ce8821b0d2c66f40fd807a043407e80330046030473586e90f4a16dc10791cd20ca15fc305803716a6075c1d28417064a2c0c8e08154821b03f40da810d01fa030401e8033038a008c8c586e90eb61dfc3d291b90232056c10791cd20ca00dc5a981d7064a0e9420b91c1014a31aa0adcf0502b6072a08cc119024311ec09041198392056c01186e90f4a462c3ad877f2372072437085b7041e47342bf860b15f242a41ae803703ae0b1c17d82e91af20e0c8e084db03ca04620e4d18b23620a6c3ad877f2372) (q (ReplayFast.packedGroup 6 0x2a624180a88283073c1098614826708640c9406fa38a01ba098c287076904b600582e6825347140a1411b8e7e1afa08ac0890f89017e02f8fb8810b06e40424113806a3762043c087005903060e0802c8113085c32640198372006201ac035005901ce034802d00e602240608e8b01da2fb2060c3db18362fc2044cb37005609241ec8227053622ac14a91390dbe0e741bb835902fe31ac60d8c6680e72cdc2168ea51d26160c2eb83db163a21fc039844b097a0f6490f8cd3027a0a6c6398723029101ce2758e9280d3331c0398deb00d200b46e8406980d2379c1e780c1035e0222060c0691bce03041f78de902260f6c5be8133004201cc6f2881f144630f2089c0c107de0f6c5be802102260d0c0d9851d0d9a29ba089c0c107de044c1ed8b7d079e01cc4b882a903da06cc08a86b514fe042c6f241158042207c668411387b6044c5be80c107de0084099811b036604548ca8e0108a6312a08dc0c106a616f43c386c30bd1044e06085bd16fa0fbc010811b0b2a388c3c386bd021a06cc88381128237030443c8b7d07de40440d99107022b008408985951c0619cc6894113848e0bc459b83cb08261af428e85bd0f0e18342f488a51f060cd41228475199e3d4453f410d86a617a2076c51b061503060348de7011302245be8df307b602e428d802114dd02b62af86fe815313cc6fb40899bd201a42bb407988c615c2039d1c51bce01a6016931a80670f4c4b885bd0a6a40e4056831b0c8500c62cb85a2805b00cc01682f5006100b601680191bd601a400c804880d3006403c9314809347146f3402d80660bd400c8cc7003237c42c980ed003200cc060802d00d2040c0248dfb079e002402d83db0415012603480490a1e01cc7038bc909ea3842039c50f003e040c4f0807302a23852039c10325a22be43f38e24809301a426e83db1c0e38440f38049188501a603480731a6901a6034850f00e634dc5d38d3908da34fa016c4a5003200b46f280890152143a044c019094a03b4060899f021a37a40448de6821b0064252802d015300cc034d1cd05e60f6c69b402d803203b40d980c10a7a267c0188033003e13740c5928f095e1f3c3e88f4f1f1a1cd408d81152586052c16382cd06ca379c3c48f9b048a02a4034802d0a122ba438f84d0818300c400c803301821c846988de50a1e379c43c89e70fe903b62c980190aed00c601880191be100c65be80190b26379a00cc03305ea00c400c803da38a472a018c03305ea00c400c804301da008c8e283d30b2615341b78ea920a2247c7424031806200cc39087e901d900c601e80ed003200c40d98023238a41442a6847b0b263ac47428015059100c601e80ed004600cc00c83370252043426984df096e12ec6d78eb1097a14440c59223247a1b6440e833506720cfc7c68f6911560b1c14d862d02263c7c78d8ead04ce00c2086c033007a04a40768023021a1492094c337096a1bd201ec01901da008c1e9803d0b2608241b78e85123e3aa201ec03d023347142a6410da53e0b1c14a8f690cfe0a6c1ac8f1f073e33e2076c0ed0066006439080fda38a3552076c01901da03f400f91c502030f4c48f836f1d1903f600c91c50c2503b600c91c501da3a2419b91c524be471400f804d07da319a076c019238a3a2419b91c50b0639ea01ec5bd171614d45e0906705f241ac36185d91699006600c8cef00660bd400c803d1d4501de0728a84807b164c01e80770e4200ca03bc0191ab100f600c8e8b01fa007c03b801901da00f408081b3003200f41e780151866114c0f6864e8203007c00a9223196e1ef47528e9f145616dc23a842f1ee103f600c80ed1d2901de00c803300ee1c846ac4077807a03b400c8e95003e3a2c2de9143002a30cc22892028033006401980fd00ee164c09440778202006407e803d002a00cc01384db0b2601dc37487d71fb20bd469140778032164c07e8033219233d200cc01901fa00cc3908ca4803300cc17a80fd19ea00f407e8101021a00546758cf70a3601dc00c8b92821b040407e803d01da00540198cf509ba33ac3c38cf108a240744178cf314fa06ca080c0fd01da33b207ec03d002a03f4090810081fb040407e803d002a00cc086811905ea00540ad8d5f1d220bcc12b913d0ec24af40964119802a0bd40868eb125a23a42086d0c90b7a1c846af8e91003e0f3c37080031e7e3c8c55e810c820303f4076803305ea3a6a07ec593006600f407680fd02320404019803d01da03f408c801502ae05dc0d981410262005c0aa83cf1d5e1d2c0f68c6e828318ec13482ed05c20bcc0a04131807a00540bd84c3026105ee95d8eae82ef0f3c00a851d249e005c0aa817703e609a41798a6d037e356a0aad2bd02a905de03b8bf482af00cc01e80ed01fa04646ab82f304ae44f43b081571d3104c600a813082af00542199247002e04d45f74119802a046400f8e8914263a4a08cc3cf003e005408c81b302ae4b444f08eaf03e632dc7554157802a007c081863b13c23a640a8caf90fa5046626e801f02ee4bf207ec0330e4203f46aa80fd006600f4076811903661c846ab883105360d4c43c8151002e01dc5d54151802a1b846198f3f0fe21144291411980661c84076803d002a355c91d87871ab503f6019803d01da137400f801504d20b1c94f81b306a620c414d85bd002a) (ReplayFast.packedGroup 6 0x1b2c1d840a990ae050c22780a8828702a40a184850b2e054e01d8e7a828702a40a18597085a05741cd859703ea05f40a941438152050c2c783368287165c054842d0286057636d8e6c82b316fc24641438152165c2ca80af0f96050a0a9c4851aa9050e01d815903ea04541cd84210dd21b843eb87a5090a3a3c5f68e9316be050c80383b9147a107c20e85130b91050e7478179170a130c2dd8920815302a415b814301520b0c08a8152828702a40a185950b2e04543788237058600ec6658411039a2fdc74d8e851d52146c00d800f08a2415c8ca84bd0fee36ba0a1c0a9058604540a181538b2a165c751815d1d15050e0a980a9058604542ca8597039a050c0c981cb02ba39da0c9c51b0586332c01d81c102b2064c0e241438b1e31c40a18c66839b163c75881431d25064e14e87bd0dd2064c87e842103ae2fb20e2c51b053a1ee43de8193177a019416041c18586332c01d8c6517d6064c0e287d715de17420aec15d0821054e05482c30b1e04542ca85971d363a240a1c425082102a62c280a8828315d441f40e78d5a179a054c1dd015204540e08141046e165c0738e8a8283054c0e08ea11ce23a540ea80a91d3e11442cb8e8b076e0f6c6778bf1001e0734323822103a6050414d81431b5107360e68800838307540a980a9022a07040f2823721860a6c2cb81e7046e039c74741e78a36130c3ee8f6f08961a5c97041e58a36165c0f28ea71d1e11441db83db08422fd40078f2e83cb130c5a284ad1d1a1f5c1ed83b717e6108465c41c182a607540548e990986165c74483b707b610845f7800f22ba07020eac0a903aa054c08a8ea51d3a3abc0f28eab046e165c74980e78cee123c07341e5968a48642888db103c305fc02d87d51029075615f823303a5054e0ea80a9022a00ec73f85950b2e3a1473d83b702a6033e11b80cf2185054e01d81151d0e215c7358ce902a60a6c44d88751b45054e01d88571cd6022408a8e8703a2074c7bb86c903c2354c32e81531b45078627c912f05fa494a0eac03b1cf902a62c281dd015105ee28d872a815302a42cb811503aa3a3c0bd83db07ed07560ea8c6b1d2a3a2c009845307b64a045f841df88a63e7a0eac115007607540ef8c6718e60f6c0ac92bc83bf130c08a87410a360f7474941d598d23a2400983db084e2fba067c5b7019d05ee7578ea11d3231bc0a8c4530a36004c79740a9822a00ec2cb80a91d663af475a8eb707b6146c5fd86870f8502a62cb803b02a23a0c08a803b1cfa39fc73d8c651d0e146c1ed81d717d62d8405441518b2e045401d81d51cfa39fc73d8c651d0e33a41ed851b00422fac3c6815108ea3a0481b808902f640ca08ac58517161c3c08a41d7879e024208ac1150397165c42b8e6c839319bc5a941c5807613fa08ac70f022907061a18da6837f3ddc0e741958026117c0014193803627aa0bcce8f19d63a3473d8c67098618120a9c2190112161421f86df0e46054a08ac11507263d4c10980890cd2412c35e865b0ebe154c54741158b0a16f408a814987a20c4208ac03b0b2e05240bb8393011216140bc8115114a18345458d328293022401d81d5029207e408a817b074a064c66f85530f81052614381490725064e3378b53224e0864215417d8cee0864026824282f716141178d8b04b905262de80890b0a1af40bc8149022a2294300860d1516156c58987c082ef02242c281770d8a08bc0e7878503a505de0bb911e82f31af42de8f890876074a08ac0890b0a0e7c08a85d316b2073a0bbc0890b0a096c129822f0c71056e14d8cca82b3003c342403b841200ea0abc02500362eaa0aac591099e452c7a982c31f5d052e2348bde82930efc15f811482874a143ff8b908077414401d40d389962bca067c60b20a501ce01480252641015e0108148807708ec02b81b90076033a02bcb7d016a034c02b807316fa165c1c98e6d061a01147478c67054a00440ef91f681a7034c039cb7d00ae01cc0a1842915e6452c25e85971d1a3a4c7458e891cda3a3c15290da828701cc5be80570b2e0e4c5f68e6d061a1284747407396fa015c0928073028611bc39341438b2e3a347498c671d1e3a240a18bec80e72df41e6837d0b2e0e4c7468e8900e633aa092c4cf02b22f9c092414388aa07c434c841a819f2df405a40a98772006c482403b8076015c2e18143019e02a41e6876e8153170c0a180cf0b2a165c0a580a919d5052e5be8d0a826708642148acc819f2df42cf813316fa049c067859719d63a3c7368e891aaa1a6428d82d301f62e1418e8680826704cc5be859e829300a4232413396fa0f3409980cf0b2e33ac1be8bed1d12319c00d8150819f2df40a5403183aa16540188e0e80af2df458c403b80762df41c9403b813a01a42e18143029205545be81570c76027402b85910042170c0ea85971d123a3c5f680450b7e1a640ad8c671002206c00580cf0db21bec01d822112ce173c301876a8077074c0e7829b03de49a430e86650075056e5f689ed18cd055e093857282ab052404e80210b2e2df47458597024e146c21680570b86050c2c88e8f17da1a640a88c6702aa08cc35583450a7a2e141ad8b3882ab074c0a082bf0a7a2e141ad86ab1671054600585dc8297165c74941498b2e05e474940578e4e19dc47680568287133c8a58f5307120b0c2d585e30c65))) (q (ReplayFast.packedGroup 6 0xf4c13383cf002a0b3c0a7844b08a23934003813505320a220a7c51d086e3d843dc84bd0e6e053c0b88a3a819b0f4c13383cd079e15d400383d11c8a392c00a80cc8513470404b809901ca498a066ce5508f6008c87786e9133a1ef41a4834f086a071c1e5844b1cba45bc8e08f8a803f335c19a83d3079a0f3c00383d116b6350400f818b051239147258e55002a11ec7318a030db21ef40b88f4f086a02ac22580cc85130f441e783cd07a60cd46a0828f048a062c1448e431c9200545a184db16d6395c94f88e71cb60b1c27d834f05561d82147c27f1c5e0a2628e8569247a0054720427f9c8a392c44a8e54846b051c11a826184a62b9211ac235052a098413ec32306421f82130c39d108a0f2c1ba81e8846b037c0038373046a135c1d083ca846b0ca419387e0828f051c1e982671c61051e0a382608427001c109414784fa0f4c13382351a820f440a281b3028e0f3453d8e2a84fb0f4c1338dd0846b0f440a281b3028e0f4c13383cf156608d42d18dd4846b0f4c13383cf046a38b2130c3d304ce0f3c71642359ed20bbc55988ab063e0f4c13383cd046a391c834847508f6335c790882309b2484c4174235956622ac1e98267002a2d0c2c982b91cc9051e1e88145036622ac7b483d304ce0f3c6eb8147156608d20a3c3d304ce0f341e88e43002a0f3c724831f058e001c6a084db253e335c06f814704270e941d380c2828f0f3c1e883d304ce39246a08027079a390c00a829b15ca208c1098f1e828b05140a383d107a6099c717414787a6099c0a283cd1c560f4c1338145079e38b40a38069002a0f4c133814519ae04841e982671c6205160a38069028a0f3c12b827f04c20f341e785270af20a5413e802111560e7488283d3079e00542cb8e8b1d2614fc23a85fd0c1a0e4c17283ca84ff051c12b8145079e0f44147827f051211d41e983cd079e15e423d8e7b1d163a4c30085fd0a360e4c819860d0d923a341598b451d1d0a3e0a383cf04c20f3c1e88289051e00840a3825700d20f4c1e780150b2e3a2c29f8e92851f0f341e7852684ff0f3c130427d879e0f44144426d96ba3a7a0a3c145000e2b020a2c3d304ce051413683c9028e0972136c14507a6099c245825d07960d1c0c1874703d109ae5868e5e828b0e940a242678aea3f5401a42659746441441886ae81f31cec2c082970572282c07c41c585a60a2c147829b066a071201ec03d05ea335c8e282618b2e33aa12bc057009601a2128d333005909361a08e9c848f355c7378e7d02163a52121c1371c5908ee390823a802f007400b424184f62a6211dc02d21f6030211ace590b2639220c0c6a5046a0afc0c0838684730ca419681d0845f0c7c4c7422d840608ae243802c844b0b8c09c8432844719a441240b98096015c1f780b91bd1085e2259024842b1af41f941db81be01640cb876683ab00d46e840b98b2e015c02580690ce204dc1ed8bc300361e1c5238ded07b6379405c8cb6832b29645948a8c802f005c66c415f802a085209bc0571bce012c74941019b2a35040858e2a803f008c00f8d4681e31c5c200854481671cb47204029805205642cb8e89026e1cec1e887c91cf6057c912801501e23a2c030804d016503c62cb87c9244a1cec09b8e7b03f6012c2cb8e931d1a1a6402b8c670a321174410841b0536076c0ca402982b2012c01d80290b2e39ec74980150a36040463380f11d1a497c30581d505720a5c19a856a83ab182c2db8e930a363a3c0ea908d0472112c35685e481e3146c8bf8b45097a03c474741018a3615143a080251d1e37046aa40298076056401485971cf6040474540298052009474588f71aa9056602b8b1881ff1fdc10b80fe80c3130c0308158842f06141ac421580d2004c273420b842205fc801809501ca082a109c1ef0425084610882ad02761c8a109c015158a453c42341fb80ba07ea108c98902fe204c1e591c100ed083e02b81b2841b036c4eb420b847a33fc1ba88aa83fb051c29e41c98a360722086c5bd0d7a04320fdc5bf045907e61a8817883ef00942ee414780b6037c24a814683eb1a64522881683d715d41be41e980b245ea0f3c02900362fb20f2c5950b2e3b8a0eec4511a3e4a120eac51b08fe1f720e5cc6d0b2e109463341c98a3e369a0bec58b019d05e62c5817880a716440294179879608bc1084165873e0f2c7bb8210828b0d347b4411584323f1433b40b382f23a2a029c165043219dc2149079141a014a054c25b0289020603286e080af02a48e2803b0b2e39ec2c280a9238a072c02b811501522a248e283d301660df43e58081043219dc665913504420a6c2cb8e891d263a3c6aa8e8d05a62a74323408180ae02a41e980098012086404040b3815202cc1cd81c90b2e47146aa802502f9072602b80a91512031c10c81c88167015c03680a915120f4c10c867720f207540ee80b30d9d077613e860b048102ce2d780b30cdd075605481938b7e064a0e6c5bf0381072609a806d0392073c83c8a0d009d07164668723031246aa063c73309e2031a0e0c3d30621015e05491c50076165c73d80a907a6015c0e0837d0b2e47145f6801b02f9070602b87ab0151015e2c280a9238a00ec29385970152471402b83d317da064c1c6800f0b7e3a3448a8e8883270f4c373417d82fa165c8e2873118cd05f68e282888287) (q (ReplayFast.packedGroup 6 0x1ce06f81a304260262028c219037d013e2ba801f07a6099c5da8164803f0f4c1338579011a007c04e804f0c0217e413b825d246e0eac08f808d009e01441e98267003e02742bc86010bf209dc91b866104ba0eac1cf807307a2350403b85530366337c0c5899d11d5013e3638050803f0144046807307a6099c00383d10056335c06f8f21018a007c519804f0d7a025c2ac899d10e5013e00f808d000e037c06285790bf202f408e804e817b15e404685f901be0144502865a812f0f441e986bd0bde15644ce820c803f0234790825b000e037c0628051003e0f4c13380bd06022b9a028c08d00e6007c1e98267079e019c0158051013a037c790809709f60c1c28389a912c221bc24e80d90e263eb47b980bf13aa17bc06d89ca817f0e547b585930901025e04b805081270ea42ae812a80a302fc049855d0aca3382027c0510b52013a05fc09300e60f4c1338cd7011a0f3c27d85070aca26a447380a7014224c443783ad01ca0972049c07307a6099c66b808d079e15e41e886010bf209dc91b825d073e0eac466811f0366350427d85070316239a046c08d026a202a046c08d07a2030c0d9809300e6007c1e982670af2350407b8ae519ae062c0568f91017d02b605683d307a20c041ce8555175a23aa05fc3d307a21f04330853d133a1b2405f40f787a2030c0d9809300e6007c1e98267079e019c01584fb060e141c49880f7013a037c06b40f7879e0f4c28384fb1a8215e466b818b20be239a046c3d1018606cc0498073003e0f4c13383cf07820f141aa80f71a822b9466b81a90316043c27d808c821f15541e983d1175a02fa07bc1391015035e1e983cf09f6141c437896104c6035c1c8824b0e25030e049857920be02c62aa80e6812712541e982670ac611d4058825d01ca024a058c07307a6099c66b8069048a0f341e783d1074a0e7c08f88cd1a8206cc058827f002a390c2b48e40812701a41e982670bee01cc00f80070af2097489b8273150a024c02781ad0aaa03bc34a80c281cf001c16c40cd917e1edc4da40c387a60f4429e899d019902fe66b8d4103523392046c50711cd01ce039801f079e15ca039c0b9011a01cc00f83d3079e0f440fe81db03660d6c05f8145049a364c4bd40bf87a60f3c2cf4097803e025a04cc007018a156c095409781be0f4c1338007026a1f8404b855f10160312046c08d079e0e4a04bc769037a3382046c073003e02341df83c105fa025c162811f075e4a4a04bc073011a0bf4111807307a60f3409a91be811b01cc0468097011a02fc1e5837b013102fe03982eb018502661e68575000e15e41e8818506fe026453b846a812f04d482083cb05d619ac199408d812e02fc072808d043603da04bc0e5078e095c1e68575000e15e41e8810f04f20a040738096821f0394552807281ef0f3400383d1050a025c307846a811b095c1e68575000e15e41e8808d078e0394138827304ee025c88980e781ce11aa046c3d304ce0972039c597011a01cc05e8257017a030c1918321009e0c7c33580690246196402783d3079e0f4439180f70aae043a091c3cf00d20f4c1e885530e4603dc087c5b502460332061c66b104902f605e827d104902f619783310fc101ce2ca83cf1dd20f4c133801f060e0f3c27d808d079a0f4405e85971d8e383c77182d3021625840d98073043a04ec3f040bd87a60f3c77b408d803e0f4c13383cf017a0c1c061808d0b2a043c77b801f07a60f3c1e885971d8e3c0c77982d30a3607f44b2408d828e007c1e980bd0186099c18383cf09f601a404689610262050c0a784df09ba3b020a7c3cf029d04c62ca8073879e01cc1e9810f1dee0f341e784db1dc6342c00a92550db21dfc7c681c4821f0f3c774408d87a60f3c1e8810f02e20b5404682d3026235dc65989871b0505c61e781d8829f164c6b1410f87a60f341e783d109c6050c04682d3026235dc6598d830d12043a0a3c01f07a602f40618267060e0f3c27d83d10a7a05c44b289c709c6087c0a1c3d3079e171c6b640c3803e051c12b80df000e050c0ce825b0185050e12b81432382053c1e683d108d61d120a7c25704c20f2a0a1c0df150902f600f83d304ce001c0a781bb017a01a406f80c3033a0c043a686bd07a6099c00f8301000e07a40c183d304ce007c18081e903c102f60dd814f003e0f4c13380070af202f418083a9073a0e9c47a816e817b012c0dd801f000e2b9c0a180bd03d3155c2a9866082872b9c02581bb029e007c1df8143074619842a981e08377053c5728257003e0f441e9853d06b606ec0b8897a83770f3c620417187a60f3c1e88d92829f007c1e98267029e095c5da8623028e01de1e9826702e2097489b807682e3001c1d286c9075619842a9816e829f053c0b883d3000e0f44129825b03fa0f2c0c1c1831b8a07a20b8c14f003e0f4c13380070d7a094c12d83cb15160c040c1874d02cd053e00f814787a206cc1e983cd079e02e4123859f028b0d6c1e883d30a7a0f3c28e8c4112f503364a489070376247200fc01f079e0e4c1e78028803f0f440a281b307a6099c1e683cf028e08d40348cd7003e0894066814f1c86392400a8b431cae164c6e08e58829f0f440a281b3028e08d403483d304ce335c00f8225019a0cd41e683cf0a3a053c720847b0b2620cc723818905ee047a0a7c0cd066a) (ReplayFast.packedGroup 6 0x7b42bc85630bf901d640a83510696016c0bf81690072400c542805f000a01d41e582c5050617d42358563081d01d61b382bd09a100e60028039077e01d440a835103c101d602f8039077e0f0c11e85590aaa155c466839f00ea177c2ff407580721564466839f0aaa016c0bf80cb011d00e6002817f00b630741ba835700ea0d140bf805b007200141b3805f006a307419a837506ae095c049844b1c5e023428881690aca11ac11884f709a22922049c03902fe016c047c04f2061023621b8f4b1c5243b4718403980b600e41bd808d032e08bc1e58823048102360bf819f003e00144668431105100e600f805f000a05fc391808d01261b7c3b283c9078a08f42c3803906ae023a049c00502fe016c2b3837508620d5a02fc17f00b6024c02f8169033a02547bb82bb0e4607ac11c409580be20540bf809300b605a40ce801f000a065c414834b062a0d9c07086f107960aec04c405f8b32024c2ac8555119a017c8018b2703a642045aa837c80bf156446685550aa614cc2cc8093003e015c1b3800502fe016c11b823306ae0f047b3805f0f3238bc81786df097a0a6c1618e351c6202b4719409380b605fc049809514ce08dc1a2804d08d5024e2cc8093068a11ac89a804f25b5024e053804f01d5023e0cf88cc808f38ac7198bd5011e38b2002c367000a024c023817f00b602bc05880a105360ab415882b90b3238bc40982111bd239f474a8e9907962fbc26180a703e214ba050c04d012600140508e2e816300ec5a88e2e815f0d140028093008e05fc02d85991c5e26244098de91d2e39f474a804b0142005474e829b055a0ae41e58e99014e45b42618216813f165c2428e8e813313443fb4005800a0264391817f00b62624409829506460f2a002c42d0132029c1e483c300b600145b8809f01ce15542ab846b2382045c542409982fe016c15682b110260f2c05380af01e610b4058805b02fe05a41a2819b00b605fc04c902e81630d1421680af0ab22334148855301e605fc02d846b042204ac81740af86ce344415c834509a102b686d8e38814f05fc02d80a68143016c0bf881313120a54391832307960284053c09504f6400a050c05b00761fdc39184d1052a0c8c1a1846b042204f46e08392813f0a543918323008e016c08e813d04160266108846a8127011c0b6802c811747143ac4065890a010603391c51c6238bc0458dd10b0a02dc0208bd51c6a1bc47a98b7d044238ac22982b71c52295466b81d71b2a04048da8cd314da1ee425e85a900ca194c1578e388117022c5be8e2a811738bc8e28e31079e022c714808507ba12f42618e3516f2174434b829b104207cc719408b9c5e114c03391c51c62022c71c851b02f62a6c3ee84bd0f7238d49138835052e0ae431b83352531022e8e28e31079e05d48f2808b035e38d2045c4c30f8e0a9c2a78d94808338bc8e28e3116fa063c715403f9c6238d426183d5008248541f1803f0b261e943d081d50dd61e0479f87f1011638cc51e8e371a8238d426184d309aa0264714913905ee1f040494099854a027a045ce311c6a01042c98e3707aa00fc0ea85c30132022c7144041802a003c0098dd117aa31442c28ccb0cee001c972829b044238cc3a881f522d900fe7158e31015e00fc42b8e28807f38d426183e30f421fc479f87a50f021e7437d85931c6e17ec90a8585169e12ac25683fd09aa027c14d829f19962f5437b81d303de08840208665025e028401f861b0e5238cc0a685430f2a033c06a8c5081430f8c3cf87ed10761c742ea84a3216a1a6c3f9409f851a0c4c145408b8986005481682a51fea485426a915b0f421e043f8808b0c3d02667198e2b1c6238d404c8e2f24322d146ca851b021a38e204cce2b0f9212147168e310b0a075400a8b431c69025e0148392812716dc305857f036d023e00781b0811b0df40bf881081172b3c798838b0c8a0b7a03bc36119ad01ce1a08a27094d015602a8189023e338416384ec80ab3e9c0d091e080a31a6459c404f800e07b2023c05b02fe0ad40a081d10e46074c1968f77069a3d9c149401f86fa001e2ba801f00da014400385650756158c04c4007803e015c1e98267011a335c1e7807300ee141c27d80511a820f342ba800711ce062c02a89a9014e0284498886f009e0e944b08105113e228c023898d03a2073c079808b011e26ec0b3899907ae365a02ac3cf07a202341e9807300ee13ec133801f00ae141c4738cd700a235042ba80070af215542b089c7012e013c1ce893112c2027c082886f113e228c0238f5300a90236028825b01be0144109809d079e01cc1e98267003e015c03b850709f6019c01580d7126101de03b8ae500ee096c028407780a20f4c133801f00ae01cc6a08579079e001c1e88cd7011a013c1d683ab074a01dc7b486610aa61a5404b855b12f623ac4d68b8503161122046c0510d92001c00f8fab00ae0f4c1338cd700e635042bc86011f22417c33080b1015a062c6ca40518aea014400f40738aea007c02881a701260234039811f077e15e41f48600811b156c6704073803e015c1e9826700e6335c003857907a2023409583a507520e7404c8555012e24d4475809f10e502662bc8600811b156c00f805707a6099c66b80070af20f442ae8553011a025c0278f90812f1a540b7899c811b26b447580a110e5)))) (q (q (ReplayFast.packedGroup 6 0x15c6a080271e7a2c0c5ea8417011e08642c287430ced028e00180490b2e35046e8802707d901260da920e80070bd405180a50026009c0018f230b26012412840a585ea0462051c2f50fca0cdc2c2825080ef0c54016406da38a00a200cc39d01fd0036143800d0032013e24380868093425c42a8bf716223aa200cd1c5001a01b40068019238a013c6338011009239ec2648e8f054a01dc0f791df200901de03b800c809347140068049009e030c14381b918ce3a24229801907a602440d9807703de029428880a3170a1c62052d1c50f6212e474784bd1fc5028e00891c5053a1cac3d984bd0ea6070c86f82a50b6501de52f8018809f00342be8018809300340dc8250801b030c006807705a6028c02481fb009e471402b84ef1d1e294c0da85188093015c02440a38b2e01de00680c300ee028c6e88c51002202942df81b51c6617c471a86d506be38aa052c42d018a38e466b8bcf20ce0c5c269886b1c6e06d401940a38326003203bc04d0019013e02b91c507a6057c01d82d7009d003600691c51c5a090c74480770176054a03bd1c500ae379c74483d315120dbc7478e8d115200140d9400d801a165c7178bd5014602ac03b801f19ae029471c80dd0cee4b945448e2b044238cc71a8647201e071a052c0a30e3602aa03bc00d0b2e2f5405180ab1c5e030c0138c51019a38e405286e90f7a037471584530c522aa403b8d94814b165c00980a4819b165c62880a3015638bc061802707a616f43988e2b0b221c32051c0c30b2e028c628802707a62a241b78e3523ca28d2051c597001a2f540618027003e028c71c80cd002a034c71540cd9c5e335c23d8027059200146ca40a39c5e335c23d83d301463d542c985111c6e2a2406840a3802a0824715402b81460054034400d9512030c035800d00ae00ac00780a48057030c035800d00ae00ac052d0511c5500ae061806b001a015c013873118a21c6c0be80ae801b165c0158027001a02948288666814b0f4c1b78ddb0dd223fc8288dd2801b165c71a8027001a164c1528aa1058e029471b40c59c5e080c71c40c38186015c34540c3850e03f40439210809f4714252804f007637ea05fc09100d102f64a5867c817747147168d5518ce009439840b78b2a39b40148e908163471473640afa38a38bc7168d411c6602b60138914815747145b440a998d2089c74b40a785da09a2052c50b09d2078a051c667003e046a050c51d014229a4203818c81431024127409d804e1cc203dc01300f63ca204cca1719ad0256229801304521eec37283fb0149024e2778e34811f161408a403180620432000c0010611005e00d8016811b015c7174075801e069201bc2190b0a00dc2d8860d022901b62438de680d7165c717405f95361a647ae405b802a11442e5404f822647146ea403180b6121c018857f0b72013a02dc0310afe16e402d804f8292017a018c05700960fbc0278031025215fc5c585a4806315fc2dc83bb00d6012c02b8fc104ae012c02b80310c161af4452820106d602a2035c06b040e0dc2035c00f0036095c02580570afe16e42cb83bb00620854188860b0d7a3834452836b02e6096c16e405f800a023403a858b1c5e017c103809319ae008c23d80950312023c288853902c610e40c087b51e9e02ac7aa85450cea01ac722806d02f22c140cc84db1a89023e02f8023040e02642c582070cea01b4047818102f20ebc87940959c5e024c66b808d00ea162c1038095013a19d4036808f030205ac0bc83c30432332c077908e813b017c011820701331ba43de8aa908a638aa04ace2f00be024c66b847b0046023410385110a7210e47a586dd0cea004c722906309a6136c6708d40812705dc03a408f869607e2046c075011a0cec62c408d80ea017c1038c550b1638bc04686750b2601b462f820718aa16e435e836b02f20d443478cdf0d2e1a842888e350986056c7b7408d824205dc66b407580be081c2dc85c3023601d462a808d18b22d0c71a8593042a317a046c9af038101d6717820700be15fc03a8e351c5638bc08d8b430b2603c45b68e5f0a221af4321860b223e43d43ab407580ea0854103872d00bd01d619584bd0d42017c39585110b26190c71b405f8f0e017a038c4870069017e716805f00e2121c02d4071809e162c2f08035018214e4321405f80be162c0da803480bf237402dc03507a62ab2027c207009e1e1c02f404f99aa0d4c7d280351c56013c66a83531f4a00d41658e2f000a18aa027ccd506a63e9401a800514fa38d42dc804f006a38aa027c03502360b2c717883105360d4c02785110d261a5c02d405f8ce2165c09b405b9c62130c8128f84809f00d408d8e31187e38aa01cd2850bd61ee2002c05b02fe001401c8a8500ea01c4046804f119a05a42aa80bb01d6017c1cf80ca80bf01c43fb80392006013c542805b02fe02340b48553000a01d446680bb01d60f9404e853106ce155402f803500ce04fc1ab8829078a0de408183150f32024423584d10606170c308863b019a023c05188c50fd62742047c8b90fd6264a038c07500722a14002817f00b6023c2aa8559119a01c41e18607009e032c075408f80ea001440a837303c101d6299805b02fe05a4046834500e9023601c8a850e46013c0cf819b01d60f2409e407580b605fc0b48039150a01d452482750506) (q (ReplayFast.packedGroup 6 0x8c008800b154e00b409380890b060e641868e39006a335c85885bf00f20b2c3638489082a17e430085a90b4e2ed4397896707e2197c54684bd09a60a6c25587d70f021ba47148b910cf100d61cd800a805b0e6c034401d801600ec553875880172df4005401980760f5400c8e288017008c01d802d041238e45ea8e2d0016007401a4011802200b6013803b18a100462c1802300760f340088bd500ca38b42c9801d1c6e25c41868e391c6a00b471482a5006a01e442f8e32806b01f4717402d80760f543e480191c5d009e013831500d201dc01d8583000a0f344b880451c7238bc0d98003005a38c2013c487007611f471c81550296065471a8005008a00340134031800609aa013c00306b614f44ce8e291b2a38cc1a080508033000c216800d000a009c0188019004500c609380030076049401a8e35000a314421681d5079a160c0208e2d0b2638dc018838d1c7238cc8f2845500bd009e2168027005e319402b8497006d00ce0178057001a00cc0028496806700cc0178027001a165c0028a7d057200f46338e9300860e4a01ec2b914fa16541e7803d1d620dbc132403d879e165402b81f30079010e2e884bd02f500f615c800508e200f41328ea8807b146c14b82b9000a45fc22884bd047e160413286371be231c43aa8227165900ce0178027001a015c00284970066319401bc0571bca012c74385970b2a39ec74283cf08260dbc6a981f71d0100ce02b80331bde31bc0258eaf0a36165c38b8e8f082e296c1e78cf306de008402d8ea68067015c2618033187a012c639917f135e072a019c4c302f6165c1ee8136805f000c01780191c5500be013800d00060014019803518a2114c032802f1c5a29f415c8e3902f6164c25e85d11c6d00ce00282b5056e1c246288453005f000c01f8c5100ca38b2013c003004e00647184027800639fc74a800d000a31ac22980571bd6012c2cb85951d163a8c1e7836f13123a7c11f847116ca0a8413686ab165d0036001800d003301fc01a400d8006003401380191d2a38bc0468de916c639f42cb8595009600547448e9b1d3a0f3c20981c906de355c74b80250066115c22e845b18d20edc676914d142248f425f802e8067000c74a908d20ae03d474c40198006003401380191cfe38c402b85970b2a37ac7458ea3009600541e78413089a0dbc6ac81dd1d3d00660068027003216f401983bb0b8a441c38086b7006e012c7158f47244d00de6f28f471bdd00660068033220e00dc7158e3900ca2f54628800f1e8e2bec71a84bd0e3e0ae400c8296806f441c28e80570b2a1adc01b841302ae29ba01bc0570d6e14743e18bf68067025c0018e2b1c5a215c0ea80150141009e01380230412049c001803b03aa00347178e39005b03b460d8bd504aa38b2013c003006a16444338f991ef20ad484981d30dbe0e0405381fe8047000c01d8e30801b083c6ca40038006165c01991c519d647140018393001a02c40368002801b47140018153001a00dc82184bd238a000c01080232516319c0068037208612f42788027238a090c011802d0f5e3a3c152825f03f63a2201bd1c50726000a011c1b5238a3a342cb8003804641440fd8002804700b482880271c5600540198cd7238a38b401181b51c6612c4717402d806601a4013803300ae335c0da91c520a2000c01681fb1c5e011c063800d103238a2019d1c50066015c58c80330b2e47140198153238a15f46338033026e00dc5448e8f0daa02da01bc033238a06d405a4033a0a215f4001c027238a000c716402d8116009e016822b14be009c1028086804f009c0168487018100b6857807f005a297c12c906d20ca00ca001c1b51c6638ac0018c508067032406580590d21009e8e282f501d200347364003804e00cc2888003010e03c42c281cd238a39bc2a680e90019000e2cb85110006365429b80f11c5d00ce0138511006614dc2cb80f1238a153417a8e2e8067000c01b40278006009c01980378b2636bc17a91d28067009c0018da1001a1ccc292402789720f4c22e8013097a0f8c3cf8f4b00662aa401380910079009e009845d097a0f8c3cf8f4b00662aa42c980371296009c047403787a6024467a40338b2600cc01b82cb1d3500de399800d1cde018c7ee40338b26019c1ea803305ea010c035403388863a6a013c0270321000e00981b50b2e0124001804f1c52164c71b8033006e02ba027c09d0e42013a04ec003045a012400980a505ea02740098593014502960da808f014a39ca04ec1b51d2e02746ad40a5815a39ba051ce9b015a357a001c0490b2e000c73c8e3905ea4bfa024c597000606d400680a3009202947558e3908ba3cf484b8bf8814b00342cb80a30e360122051c00d050e165c0018013036a06e40438e391c661174051802319ae02f406240a380262c5c39884bd207238ba001c0030a4203c2047c00d1aa100de47b808e8007000c01b88f70b2e164c047c7211c6d012611d8dd0806f000c0da80370092021c9074049836a015c71980e9263900de001845d006e3cf42cb8049011e03a484b8110811f064c7174049810e374471786d5012500de0018037010e4bea01bc0571c5203a499240038026019c0da800d000601247398d5108ba009c5818f3d082e2fa42cb8e29006e0942024c00d1cdd000e001801300ce06d4024845d0146) (ReplayFast.packedGroup 5 0x31c45c08c7307b2128457d829b021231ba007c0010012015c037800b07b61adc2ca80070216003c0088013076e49c4638401399da10849274011994a0edc612400f8002002402b806f000e042c05c800b07b61adc010926b001e01cc6b0400f810229c474e40098006001c0008e31001238bc03283db18a22f5400283b7001e36549628cd6801312140004007801638ac00580010e7a015c0058001000e0f6c05c8e870d6e038c5f54007800639fa000c00702b2001c2cb800b1cf6001c2cb80091d1e004400385971cda000415282d08013004c00380090b2a165c0088e6d1d22002c00a85270c220884025859700ae3a4c912866909de3a2428d80171d1a14648bf8451000a12f401c8da4802f13bc744851b0016237c893844b082e415c13783df097a00143d085eb1b4900562cb85148027001c2cb800b1cf6001c2cb80111cda002400380110096165c74980151d12004c28d800518ce114c14e87170a8a1ecc20b81e70e0a1d4c03d4015802a0f442df8319013e00041f040138b2e012c7498e890a36015c0d98b8502163554124805517d9002600380030b3d001e0018e31001638ac009800b000e019c004811b1c5a1d645a18e350b0219a419b8e2f012a03c43bf85110a3638e435e810719bd004e0088e288013001c0058e2d1c56004c0dc8b431c6a0b0c2c78f5303de00242c9930508323cf403a812d0896026471740078016001c7154009968638d416185d1097a2d02003c003002e38b4008800b1c6238a46288585000a040400c800f17aa001c00f80088033000c71880051b2a02840268e2e802f000c716800b1c6238ac628802b000a36540508b43012638ba008c00b0022005c0178e2e802f004400585971cf600cc74440118016006400881e50165004600c839307a200642df8a4f002200c471a8bdb001e005c0c38e2c802f018400b4019805238b4014800b1c5600a4008800b01f238d400c88570ccd00665a18003005238c2008c09700060e6c0058cd71c6238b43ac8e2b10321cec07c80691c6638d401f80150b7e1174628805d02c1002e01d800b010600441ed8e2c8023002c0138053001600ec00880690736008a008c03b004e002c041801123ca10a48a5823f0b060f3471989711c6a38e4354869916560fe41fe8b310ab62cca008c01d0022002c041803b0e4e10a4231914b1c5e38d401182a50031008e00180831c5e0f3408980bf0bb606ca00ec0110016020c01d872708522bcc2258463229612f47178e35003a06cc6698022803b020c39384631c5e2bcc25e844b085203ec66b847b086a1ecc3f181ab0c3d0046099800b800601c400e803b004e))) (q (ReplayFast.packedGroup 2 0x4e03383cf00261284124809b0151004e00d80b9010a0f740c7854507b212f428d829b0ba23aba008c05707ea05746f18be90096006c0a88e78801f002c004805700020f6c35b806f07ea003c0ae8de317d2012c00d92bb1cf1003e005800900ae00041ed86b700de165400380b9001e06cc0028c69187a) (q (ReplayFast.packedGroup 1 0x3401980051d3637a463484131aae0dbc01283ed1d2d003e0048057000e00041ed806f001e004405c801317de1d2c5fc401380ae006c00981df1bd1) (ReplayFast.packedGroup 0 0xc0388001090a00242ca8057000e00041e7800b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39108 : (runProg 6 (evenMask 217) (s39108,get4 s39108 0) p39108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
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
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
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
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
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
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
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
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h50 h51 h57 h66 h67 h73 h74 h85 h110 h111 h116 h119 h121
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s39108 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1017,Z4910,Z1017,Z1017⟩,⟨(R u51 Z1775 51),Z6836,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u119 (R Z2839 u115 115) 119),Z7528,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z276,Z4058,Z276,Z276⟩,⟨(R u96 Z1245 96),Z5004,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2002 u47 47) u55 55),Z6993,(R (R Z2002 u47 47) u55 55),(R (R Z2002 u47 47) u55 55)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7647 u21 21) u85 85),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4282,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1407,Z5347,Z1407,Z1407⟩,⟨(R u48 Z2248 48),Z7126,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3357,Z7795,Z3357,Z3357⟩⟩,⟨⟨(R u74 Z703 74),Z4546,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1559 96),(R (R Z6719 u21 21) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7395,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3859,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,Z4931,Z1095,Z1095⟩,⟨(R Z1843 u52 52),(R (R Z6889 u21 21) u85 85),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7560,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z309,Z4102,Z309,Z309⟩,⟨Z1312,Z5046,Z1312,Z1312⟩,⟨(R u48 Z2045 48),Z7054,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3189,(R (R Z7670 u21 21) u85 85),Z3189,Z3189⟩⟩,⟨⟨Z548,Z4362,Z548,Z548⟩,⟨(R u96 Z1444 96),Z5397,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2315,Z7170,Z2315,Z2315⟩,Z3427⟩,⟨⟨(R u111 Z766 111),Z4614,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R u96 Z1601 96),Z6745,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u116 Z2669 116),(R (R Z7423 u21 21) u85 85),(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3637⟩⟩,⟨⟨⟨Z165,Z3876,Z165,Z165⟩,⟨(R Z1145 u85 85),Z4947,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1918,Z6949,Z1918,Z1918⟩,⟨Z3006,Z7588,Z3006,Z3006⟩⟩,⟨⟨Z346,Z4162,Z346,Z346⟩,⟨(R u74 Z1352 74),Z5121,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2141,Z7077,Z2141,Z2141⟩,⟨Z3250,Z7698,Z3250,Z3250⟩⟩,⟨⟨Z621,Z4438,Z621,Z621⟩,⟨Z1485,(R (R Z6053 u21 21) u85 85),Z1485,Z1485⟩,⟨(R u48 Z2350 48),(R (R Z7320 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3454⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4666,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1644 96),Z6793,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2724 113),Z7452,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3998,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1203 32),Z4976,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1950,Z6970,Z1950,Z1950⟩,⟨(R (R Z3051 u115 115) u121 121),Z7617,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z382,Z4222,Z382,Z382⟩,⟨Z1388,Z5235,Z1388,Z1388⟩,⟨(R Z2210 u47 47),Z7104,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3323,Z7738,Z3323,Z3323⟩⟩,⟨⟨Z659,Z4492,Z659,Z659⟩,⟨(R u32 Z1520 32),(R (R Z6461 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 (R u111 Z2435 111) 112),(R (R Z7342 u21 21) u85 85),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3503⟩,⟨⟨(R Z957 u17 17),Z4718,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6813,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2778,Z7500,Z2778,Z2778⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3827,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u116 Z1022 116),Z4916,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u51 Z1785 51),Z6840,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7532,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z283,Z4070,Z283,Z283⟩,⟨Z1255,Z5016,Z1255,Z1255⟩,⟨(R u119 (R u111 Z2017 111) 119),Z7001,(R u119 (R u111 Z2017 111) 119),(R u119 (R u111 Z2017 111) 119)⟩,⟨Z3140,(R (R Z7652 u21 21) u85 85),Z3140,Z3140⟩⟩,⟨⟨Z522,Z4298,Z522,Z522⟩,⟨Z1411,Z5356,Z1411,Z1411⟩,⟨(R u48 Z2255 48),Z7142,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3378,Z7815,Z3378,Z3378⟩⟩,⟨⟨Z724,Z4562,Z724,Z724⟩,⟨Z1572,Z6726,Z1572,Z1572⟩,⟨(R u113 Z2554 113),Z7402,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3863,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1116 u21 21),Z4935,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u116 Z1860 116),Z6930,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2989,(R (R Z7567 u21 21) u85 85),Z2989,Z2989⟩⟩,⟨⟨(R Z321 u5 5),Z4122,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R Z1330 u10 10),Z5058,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7059,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7680 u21 21) u85 85),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4378,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1451 96),Z5416,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u111 Z2332 111),Z7304,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3434⟩,⟨⟨(R Z771 u80 80),Z4628,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u96 Z1605 96),Z6766,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u116 Z2673 116),(R (R Z7427 u21 21) u85 85),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3644⟩⟩,⟨⟨⟨Z185,Z3882,Z185,Z185⟩,⟨(R (R Z1172 u21 21) u55 55),Z4952,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1923,Z6954,Z1923,Z1923⟩,⟨(R u51 Z3016 51),Z7597,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R Z351 u67 67),Z4186,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1363,Z5195,Z1363,Z1363⟩,⟨Z2170,Z7085,Z2170,Z2170⟩,⟨(R u119 Z3255 119),Z7705,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4452,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1499,(R (R Z6301 u21 21) u85 85),Z1499,Z1499⟩,⟨(R u48 Z2360 48),Z7324,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3462⟩,⟨⟨Z924,Z4678,Z924,Z924⟩,⟨(R u96 Z1652 96),Z6797,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2750,Z7460,Z2750,Z2750⟩,Z3682⟩⟩,⟨⟨⟨Z258,Z4014,Z258,Z258⟩,⟨(R u32 Z1215 32),Z4983,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1969,(R (R Z6974 u21 21) u85 85),Z1969,Z1969⟩,⟨(R u116 Z3080 116),Z7632,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4234,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1395,Z5293,Z1395,Z1395⟩,⟨(R u111 Z2227 111),(R (R Z7108 u21 21) u85 85),(R u111 Z2227 111),(R u111 Z2227 111)⟩,⟨Z3327,Z7753,Z3327,Z3327⟩⟩,⟨⟨(R Z666 u73 73),Z4502,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1531 32),(R (R Z6473 u21 21) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2463 48),Z7348,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3515⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4733,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1752,(R (R Z6818 u21 21) u85 85),Z1752,Z1752⟩,⟨Z2783,(R (R Z7504 u21 21) u85 85),Z2783,Z2783⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3831,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1027,Z4923,Z1027,Z1027⟩,⟨(R (R Z1814 u67 67) u115 115),Z6851,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2946,Z7538,Z2946,Z2946⟩⟩,⟨⟨Z293,Z4078,Z293,Z293⟩,⟨Z1281,Z5029,Z1281,Z1281⟩,⟨(R u111 Z2021 111),Z7008,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R Z3154 u121 121),(R (R Z7658 u21 21) u85 85),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z532,Z4326,Z532,Z532⟩,⟨(R u32 Z1419 32),Z5362,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2295,Z7149,Z2295,Z2295⟩,Z3385⟩,⟨⟨(R Z747 u47 47),Z4582,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u32 Z1577 32),Z6735,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2558 113),Z7409,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3616⟩⟩,⟨⟨⟨Z154,Z3868,Z154,Z154⟩,⟨Z1137,Z4939,Z1137,Z1137⟩,⟨(R (R Z1892 u33 33) u53 53),Z6935,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R Z2994 u121 121),(R (R Z7571 u21 21) u85 85),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R Z326 u5 5),Z4134,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u74 Z1339 74),Z5071,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2110,Z7065,Z2110,Z2110⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R Z7687 u21 21) u85 85),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨Z590,Z4400,Z590,Z590⟩,⟨(R u96 Z1458 96),Z5486,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u111 Z2336 111),(R (R Z7308 u21 21) u85 85),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3441⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4638,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1624,Z6770,Z1624,Z1624⟩,⟨(R u116 (R Z2677 u115 115) 116),(R (R Z7433 u21 21) u85 85),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3660⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3886,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u119 Z1181 119),Z4966,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1930,(R (R Z6959 u21 21) u85 85),Z1930,Z1930⟩,⟨Z3031,Z7603,Z3031,Z3031⟩⟩,⟨⟨Z359,Z4198,Z359,Z359⟩,⟨Z1372,Z5199,Z1372,Z1372⟩,⟨(R (R Z2183 u108 108) u110 110),Z7090,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7711,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4466,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1508,Z6413,Z1508,Z1508⟩,⟨(R u48 Z2364 48),(R (R Z7332 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3467⟩,⟨⟨(R Z933 u66 66),Z4688,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6804,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7489 u21 21) u85 85),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3701⟩⟩,⟨⟨⟨Z263,Z4030,Z263,Z263⟩,⟨(R u96 Z1229 96),Z4994,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1975 u110 110),(R (R Z6980 u21 21) u85 85),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3105,(R (R Z7636 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R u74 Z498 74),Z4246,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1399,Z5328,Z1399,Z1399⟩,⟨Z2231,(R (R Z7113 u21 21) u85 85),Z2231,Z2231⟩,⟨Z3335,Z7773,Z3335,Z3335⟩⟩,⟨⟨Z671,Z4518,Z671,Z671⟩,⟨(R u32 Z1535 32),(R (R Z6487 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 (R Z2471 u47 47) 48),Z7354,(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,Z3533⟩,⟨⟨Z992,Z4745,Z992,Z992⟩,⟨(R Z1762 u66 66),(R (R Z6822 u21 21) u85 85),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u119 Z2823 119),(R (R Z7510 u21 21) u85 85),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3847,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u116 Z1031 116),Z4927,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1822,Z6860,Z1822,Z1822⟩,⟨Z2965,Z7545,Z2965,Z2965⟩⟩,⟨⟨(R Z298 u66 66),Z4090,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R Z1306 u73 73) u121 121),Z5035,(R (R Z1306 u73 73) u121 121),(R (R Z1306 u73 73) u121 121)⟩,⟨(R u48 Z2035 48),Z7028,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3163,(R (R Z7664 u21 21) u85 85),Z3163,Z3163⟩⟩,⟨⟨(R Z536 u9 9),Z4338,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1426 32),Z5367,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2304,Z7156,Z2304,Z2304⟩,Z3397⟩,⟨⟨Z762,Z4600,Z762,Z762⟩,⟨(R u32 Z1581 32),Z6739,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R (R u51 Z2600 51) u52 52) u55 55),Z7415,(R (R (R u51 Z2600 51) u52 52) u55 55),(R (R (R u51 Z2600 51) u52 52) u55 55)⟩,Z3620⟩⟩,⟨⟨⟨Z161,Z3872,Z161,Z161⟩,⟨Z1141,Z4943,Z1141,Z1141⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6944,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2998,(R (R Z7577 u21 21) u85 85),Z2998,Z2998⟩⟩,⟨⟨Z334,Z4152,Z334,Z334⟩,⟨(R u74 Z1343 74),Z5076,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R (R Z2134 u73 73) u121 121),Z7069,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R (R Z3235 u47 47) u55 55),Z7692,(R (R Z3235 u47 47) u55 55),(R (R Z3235 u47 47) u55 55)⟩⟩,⟨⟨Z599,Z4422,Z599,Z599⟩,⟨Z1476,Z5745,Z1476,Z1476⟩,⟨Z2340,Z7312,Z2340,Z2340⟩,Z3447⟩,⟨⟨Z883,Z4650,Z883,Z883⟩,⟨(R u32 Z1635 32),Z6778,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u113 Z2712 113),Z7443,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3982,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u119 Z1193 119),Z4971,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1937,Z6964,Z1937,Z1937⟩,⟨(R (R Z3046 u115 115) u121 121),Z7610,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z375,Z4212,Z375,Z375⟩,⟨Z1377,Z5203,Z1377,Z1377⟩,⟨Z2203,Z7098,Z2203,Z2203⟩,⟨Z3319,Z7730,Z3319,Z3319⟩⟩,⟨⟨Z652,Z4482,Z652,Z652⟩,⟨(R Z1516 u85 85),(R (R Z6453 u21 21) u85 85),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 (R u111 Z2431 111) 112),(R (R Z7336 u21 21) u85 85),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3493⟩,⟨⟨(R u51 Z945 51),Z4698,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1725,Z6808,Z1725,Z1725⟩,⟨Z2771,Z7494,Z2771,Z2771⟩,Z3708⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4050,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u96 Z1238 96),Z4999,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1984,Z6984,Z1984,Z1984⟩,⟨Z3121,(R (R Z7642 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4266,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1403,Z5340,Z1403,Z1403⟩,⟨Z2235,Z7119,Z2235,Z2235⟩,⟨Z3351,Z7781,Z3351,Z3351⟩⟩,⟨⟨(R Z694 u10 10),Z4534,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1549 96),Z6707,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u113 Z2516 113),Z7374,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3555⟩,⟨⟨(R Z1011 u52 52),Z4834,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u51 Z1771 51),(R (R Z6828 u21 21) u85 85),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z7515,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3817,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1018,Z4911,Z1018,Z1018⟩,⟨(R u51 Z1782 51),Z6837,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨Z2840,Z7529,Z2840,Z2840⟩⟩,⟨⟨Z277,Z4060,Z277,Z277⟩,⟨(R u96 Z1247 96),Z5006,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u111 Z2014 111),Z6994,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7649 u21 21) u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z512,Z4290,Z512,Z512⟩,⟨Z1408,Z5349,Z1408,Z1408⟩,⟨(R u48 Z2249 48),Z7128,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3359,Z7796,Z3359,Z3359⟩⟩,⟨⟨Z705,Z4550,Z705,Z705⟩,⟨(R u96 Z1560 96),Z6720,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7397,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1107,Z4932,Z1107,Z1107⟩,⟨(R u116 Z1847 116),Z6896,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2984,Z7564,Z2984,Z2984⟩⟩,⟨⟨Z310,Z4106,Z310,Z310⟩,⟨Z1314,Z5050,Z1314,Z1314⟩,⟨(R u48 Z2050 48),Z7055,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3191,(R (R Z7671 u21 21) u85 85),Z3191,Z3191⟩⟩,⟨⟨Z557,Z4366,Z557,Z557⟩,⟨(R u96 Z1445 96),Z5403,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2316 u47 47),Z7172,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3430⟩,⟨⟨Z767,Z4618,Z767,Z767⟩,⟨(R u96 Z1602 96),Z6746,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u116 Z2670 116),(R (R Z7424 u21 21) u85 85),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3639⟩⟩,⟨⟨⟨Z166,Z3878,Z166,Z166⟩,⟨(R Z1146 u85 85),Z4949,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1919,Z6950,Z1919,Z1919⟩,⟨(R u51 Z3007 51),Z7589,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R Z347 u67 67),Z4166,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u74 Z1353 74),Z5146,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2144,Z7079,Z2144,Z2144⟩,⟨(R u119 (R u111 Z3251 111) 119),Z7700,(R u119 (R u111 Z3251 111) 119),(R u119 (R u111 Z3251 111) 119)⟩⟩,⟨⟨Z622,Z4442,Z622,Z622⟩,⟨(R Z1488 u21 21),(R (R Z6121 u21 21) u85 85),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2351 48),Z7321,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3455⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4670,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1645 96),(R (R Z6794 u21 21) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2734,Z7453,Z2734,Z2734⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4002,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1209 32),Z4978,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1956,(R (R Z6971 u21 21) u85 85),Z1956,Z1956⟩,⟨Z3052,Z7624,Z3052,Z3052⟩⟩,⟨⟨Z385,Z4226,Z385,Z385⟩,⟨Z1389,Z5241,Z1389,Z1389⟩,⟨(R Z2212 u47 47),Z7105,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3324,Z7739,Z3324,Z3324⟩⟩,⟨⟨Z660,Z4494,Z660,Z660⟩,⟨(R u32 Z1521 32),(R (R Z6463 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 (R u111 Z2436 111) 112),Z7344,(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3505⟩,⟨⟨Z967,Z4722,Z967,Z967⟩,⟨(R (R Z1737 u33 33) u50 50),Z6815,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2780,(R (R Z7501 u21 21) u85 85),Z2780,Z2780⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3828,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,Z4919,Z1023,Z1023⟩,⟨(R Z1787 u33 33),Z6841,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u119 (R u116 Z2867 116) 119),Z7534,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z287,Z4072,Z287,Z287⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5018,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u111 Z2018 111),Z7002,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z3141,(R (R Z7653 u21 21) u85 85),Z3141,Z3141⟩⟩,⟨⟨Z529,Z4310,Z529,Z529⟩,⟨Z1412,Z5357,Z1412,Z1412⟩,⟨(R u48 Z2260 48),Z7143,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3380,Z7816,Z3380,Z3380⟩⟩,⟨⟨Z735,Z4566,Z735,Z735⟩,⟨(R u32 Z1573 32),Z6732,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2555 113),Z7403,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3613⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,⟨Z1121,Z4936,Z1121,Z1121⟩,⟨(R (R Z1866 u104 104) u108 108),Z6932,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2991,(R (R Z7568 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨(R Z322 u5 5),Z4126,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R Z1333 u10 10),Z5060,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7060,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3206 u128 128),(R (R Z7681 u21 21) u85 85),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4382,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1452 96),Z5471,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u111 Z2333 111),Z7305,(R u111 Z2333 111),(R u111 Z2333 111)⟩,Z3436⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4630,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1606 96),(R (R Z6767 u21 21) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u116 Z2674 116),(R (R Z7429 u21 21) u85 85),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3647⟩⟩,⟨⟨⟨Z186,Z3883,Z186,Z186⟩,⟨(R Z1173 u55 55),Z4956,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1924,Z6956,Z1924,Z1924⟩,⟨(R u51 Z3017 51),Z7598,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R Z352 u67 67),Z4190,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1368,Z5196,Z1368,Z1368⟩,⟨(R u74 Z2171 74),Z7086,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u111 Z3256 111),Z7707,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4454,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1502,(R (R Z6353 u21 21) u85 85),Z1502,Z1502⟩,⟨(R u48 Z2361 48),Z7325,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3463⟩,⟨⟨Z927,Z4680,Z927,Z927⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z6798,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2754,Z7480,Z2754,Z2754⟩,Z3684⟩⟩,⟨⟨⟨Z260,Z4018,Z260,Z260⟩,⟨(R u32 Z1218 32),Z4985,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z6975 u21 21) u85 85),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u116 Z3087 116),(R (R Z7633 u21 21) u85 85),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4236,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1396,Z5305,Z1396,Z1396⟩,⟨(R u111 Z2228 111),(R (R Z7109 u21 21) u85 85),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3328,Z7760,Z3328,Z3328⟩⟩,⟨⟨(R Z667 u73 73),Z4506,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1532 32),(R (R Z6475 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2464 48),Z7350,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3527⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4734,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1755,(R (R Z6819 u21 21) u85 85),Z1755,Z1755⟩,⟨Z2785,(R (R Z7505 u21 21) u85 85),Z2785,Z2785⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3832,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 Z1028 116),Z4924,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6853,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2958,Z7539,Z2958,Z2958⟩⟩,⟨⟨(R Z294 u66 66),Z4080,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1301 u73 73),Z5030,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨(R u119 Z2022 119),Z7011,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z3156 u121 121),(R (R Z7659 u21 21) u85 85),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R Z533 u9 9),Z4330,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1420 32),Z5364,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2301,Z7150,Z2301,Z2301⟩,Z3392⟩,⟨⟨(R Z748 u47 47),Z4584,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u32 Z1578 32),(R (R Z6736 u21 21) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7410,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3617⟩⟩,⟨⟨⟨Z158,Z3869,Z158,Z158⟩,⟨Z1138,Z4940,Z1138,Z1138⟩,⟨(R (R Z1893 u5 5) u33 33),Z6936,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R Z2995 u121 121),(R (R Z7573 u21 21) u85 85),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z328,Z4142,Z328,Z328⟩,⟨Z1340,Z5072,Z1340,Z1340⟩,⟨(R Z2130 u121 121),Z7066,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3211,Z7688,Z3211,Z3211⟩⟩,⟨⟨(R Z591 u10 10),Z4402,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1463,Z5497,Z1463,Z1463⟩,⟨(R u111 Z2337 111),Z7309,(R u111 Z2337 111),(R u111 Z2337 111)⟩,Z3443⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4642,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1629 32),Z6771,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7435,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3974,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u119 Z1184 119),Z4967,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1931,Z6960,Z1931,Z1931⟩,⟨Z3032,Z7604,Z3032,Z3032⟩⟩,⟨⟨Z360,Z4202,Z360,Z360⟩,⟨Z1374,Z5200,Z1374,Z1374⟩,⟨Z2189,Z7092,Z2189,Z2189⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7713,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z646,Z4470,Z646,Z646⟩,⟨Z1511,Z6415,Z1511,Z1511⟩,⟨(R u112 (R u111 Z2428 111) 112),(R (R Z7333 u21 21) u85 85),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3488⟩,⟨⟨(R Z934 u66 66),Z4690,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6805,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2758 u53 53),Z7491,(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z3703⟩⟩,⟨⟨⟨Z264,Z4032,Z264,Z264⟩,⟨(R u96 Z1232 96),Z4995,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z6981 u21 21) u85 85),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3108,(R (R Z7638 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨(R u74 Z501 74),Z4250,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1400,Z5332,Z1400,Z1400⟩,⟨(R u111 Z2232 111),(R (R Z7115 u21 21) u85 85),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3337,Z7774,Z3337,Z3337⟩⟩,⟨⟨Z681,Z4522,Z681,Z681⟩,⟨(R u96 Z1546 96),(R (R Z6489 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2507 113),Z7360,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3536⟩,⟨⟨Z995,Z4746,Z995,Z995⟩,⟨(R Z1763 u66 66),(R (R Z6824 u21 21) u85 85),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u119 Z2827 119),(R (R Z7511 u21 21) u85 85),(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3848,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u116 Z1034 116),Z4928,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1825,Z6875,Z1825,Z1825⟩,⟨(R (R Z2967 u50 50) u57 57),Z7547,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z299 u66 66),Z4092,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1307,Z5036,Z1307,Z1307⟩,⟨(R u48 Z2038 48),Z7034,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3175,(R (R Z7665 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨(R Z538 u9 9),Z4346,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1431 32),Z5368,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2312,Z7164,Z2312,Z2312⟩,Z3422⟩,⟨⟨(R u111 Z763 111),Z4602,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R u32 Z1582 32),Z6740,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u116 Z2666 116),Z7416,(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3632⟩⟩,⟨⟨⟨Z162,Z3873,Z162,Z162⟩,⟨(R Z1142 u85 85),Z4944,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1899,Z6946,Z1899,Z1899⟩,⟨Z2999,Z7579,Z2999,Z2999⟩⟩,⟨⟨Z335,Z4154,Z335,Z335⟩,⟨(R u74 Z1347 74),Z5080,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R Z7070 u21 21) u85 85),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R (R Z3236 u47 47) u55 55),Z7695,(R (R Z3236 u47 47) u55 55),(R (R Z3236 u47 47) u55 55)⟩⟩,⟨⟨(R u74 Z605 74),Z4426,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1478,(R (R Z5981 u21 21) u85 85),Z1478,Z1478⟩,⟨Z2341,Z7317,Z2341,Z2341⟩,Z3449⟩,⟨⟨Z894,Z4652,Z894,Z894⟩,⟨(R u32 Z1639 32),Z6780,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u113 Z2713 113),Z7445,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3986,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u119 Z1194 119),Z4972,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1941,Z6966,Z1941,Z1941⟩,⟨(R (R Z3047 u115 115) u121 121),Z7611,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z378,Z4214,Z378,Z378⟩,⟨Z1379,Z5205,Z1379,Z1379⟩,⟨Z2204,Z7099,Z2204,Z2204⟩,⟨Z3320,Z7732,Z3320,Z3320⟩⟩,⟨⟨Z653,Z4484,Z653,Z653⟩,⟨(R Z1517 u85 85),(R (R Z6455 u21 21) u85 85),(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 (R u111 Z2432 111) 112),(R (R Z7338 u21 21) u85 85),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3495⟩,⟨⟨(R u51 Z946 51),Z4702,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1730,Z6809,Z1730,Z1730⟩,⟨Z2774,Z7496,Z2774,Z2774⟩,Z3713⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4052,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 Z1241 96),Z5000,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1990,Z6987,Z1990,Z1990⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7643 u21 21) u85 85),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4270,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1404,Z5344,Z1404,Z1404⟩,⟨(R Z2239 u108 108),Z7120,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3352,Z7788,Z3352,Z3352⟩⟩,⟨⟨Z695,Z4536,Z695,Z695⟩,⟨(R u96 Z1556 96),Z6713,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u113 Z2517 113),Z7375,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3557⟩,⟨⟨(R Z1014 u52 52),Z4904,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1772,Z6829,Z1772,Z1772⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7522,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 Z1019 116),Z4913,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1783,Z6838,Z1783,Z1783⟩,⟨(R (R Z2862 u52 52) u55 55),Z7530,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z281,Z4062,Z281,Z281⟩,⟨Z1250,Z5013,Z1250,Z1250⟩,⟨(R u119 Z2015 119),Z6999,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z3135,(R (R Z7650 u21 21) u85 85),Z3135,Z3135⟩⟩,⟨⟨Z518,Z4294,Z518,Z518⟩,⟨Z1409,Z5351,Z1409,Z1409⟩,⟨(R u48 Z2253 48),Z7137,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3372,Z7800,Z3372,Z3372⟩⟩,⟨⟨(R u74 Z714 74),Z4554,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1561 96),Z6721,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R (R Z7399 u21 21) u85 85),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1112,Z4933,Z1112,Z1112⟩,⟨Z1848,(R (R Z6920 u21 21) u85 85),Z1848,Z1848⟩,⟨Z2985,Z7565,Z2985,Z2985⟩⟩,⟨⟨Z318,Z4114,Z318,Z318⟩,⟨Z1316,Z5055,Z1316,Z1316⟩,⟨Z2083,(R (R Z7056 u21 21) u85 85),Z2083,Z2083⟩,⟨Z3193,(R (R Z7672 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4370,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1446 96),Z5405,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2318 u47 47),(R (R Z7295 u21 21) u85 85),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3432⟩,⟨⟨(R u111 Z768 111),Z4622,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R u96 Z1603 96),Z6764,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u116 Z2671 116),(R (R Z7425 u21 21) u85 85),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3641⟩⟩,⟨⟨⟨Z167,Z3880,Z167,Z167⟩,⟨Z1148,Z4950,Z1148,Z1148⟩,⟨Z1920,Z6951,Z1920,Z1920⟩,⟨(R u51 Z3008 51),Z7590,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R Z348 u67 67),Z4168,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1355,Z5193,Z1355,Z1355⟩,⟨(R Z2158 u10 10),Z7082,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u119 Z3252 119),Z7702,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z628,Z4446,Z628,Z628⟩,⟨Z1489,(R (R Z6245 u21 21) u85 85),Z1489,Z1489⟩,⟨(R u48 Z2352 48),Z7322,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3456⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4674,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z6795,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2748,Z7454,Z2748,Z2748⟩,Z3677⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4006,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u32 Z1210 32),Z4979,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1957,(R (R Z6972 u21 21) u85 85),Z1957,Z1957⟩,⟨Z3075,Z7630,Z3075,Z3075⟩⟩,⟨⟨Z391,Z4230,Z391,Z391⟩,⟨Z1390,Z5242,Z1390,Z1390⟩,⟨(R Z2214 u47 47),Z7106,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3325,Z7741,Z3325,Z3325⟩⟩,⟨⟨Z664,Z4496,Z664,Z664⟩,⟨(R u32 Z1522 32),(R (R Z6465 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 (R u111 Z2437 111) 112),Z7345,(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3510⟩,⟨⟨(R Z983 u67 67),Z4726,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨Z1749,Z6816,Z1749,Z1749⟩,⟨Z2781,(R (R Z7502 u21 21) u85 85),Z2781,Z2781⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3829,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1024 116),Z4921,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1796,Z6846,Z1796,Z1796⟩,⟨(R u119 (R u116 Z2873 116) 119),Z7536,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z288,Z4074,Z288,Z288⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5019,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2019 119),Z7004,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R Z3152 u121 121),(R (R Z7655 u21 21) u85 85),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z530,Z4314,Z530,Z530⟩,⟨Z1413,Z5358,Z1413,Z1413⟩,⟨(R u48 Z2261 48),Z7145,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3382,Z7817,Z3382,Z3382⟩⟩,⟨⟨Z741,Z4568,Z741,Z741⟩,⟨(R u32 Z1575 32),Z6733,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2556 113),Z7404,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3614⟩⟩,⟨⟨⟨Z152,Z3865,Z152,Z152⟩,⟨Z1133,Z4937,Z1133,Z1133⟩,⟨Z1871,Z6933,Z1871,Z1871⟩,⟨Z2992,(R (R Z7569 u21 21) u85 85),Z2992,Z2992⟩⟩,⟨⟨(R Z323 u5 5),Z4128,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u74 Z1336 74),Z5062,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7061,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7685 u21 21) u85 85),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z565,Z4390,Z565,Z565⟩,⟨(R u96 Z1456 96),Z5476,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u111 Z2334 111),Z7306,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3437⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4632,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1607 96),Z6768,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R (R Z7431 u21 21) u85 85),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3651⟩⟩,⟨⟨⟨Z187,Z3884,Z187,Z187⟩,⟨(R (R Z1174 u21 21) u55 55),Z4958,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨Z1925,Z6957,Z1925,Z1925⟩,⟨Z3018,Z7600,Z3018,Z3018⟩⟩,⟨⟨Z353,Z4194,Z353,Z353⟩,⟨Z1370,Z5197,Z1370,Z1370⟩,⟨(R u74 Z2172 74),Z7087,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7709,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z642 u5 5),Z4458,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1504,(R (R Z6401 u21 21) u85 85),Z1504,Z1504⟩,⟨(R u48 Z2362 48),Z7329,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3464⟩,⟨⟨(R Z930 u66 66),Z4682,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6799,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7482,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3697⟩⟩,⟨⟨⟨Z261,Z4026,Z261,Z261⟩,⟨(R u32 Z1219 32),Z4991,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z6977 u21 21) u85 85),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u116 Z3093 116),(R (R Z7634 u21 21) u85 85),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4238,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1397,Z5319,Z1397,Z1397⟩,⟨Z2229,(R (R Z7110 u21 21) u85 85),Z2229,Z2229⟩,⟨Z3331,Z7768,Z3331,Z3331⟩⟩,⟨⟨(R Z669 u73 73),Z4510,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1533 32),(R (R Z6481 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2466 48),Z7351,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3528⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4738,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R Z1760 u66 66),(R (R Z6820 u21 21) u85 85),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u119 Z2821 119),(R (R Z7507 u21 21) u85 85),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3842,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1029,Z4925,Z1029,Z1029⟩,⟨(R (R Z1817 u67 67) u115 115),Z6855,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2959,Z7543,Z2959,Z2959⟩⟩,⟨⟨(R Z295 u66 66),Z4082,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R Z1304 u73 73) u121 121),Z5031,(R (R Z1304 u73 73) u121 121),(R (R Z1304 u73 73) u121 121)⟩,⟨(R u119 (R u111 Z2023 111) 119),Z7014,(R u119 (R u111 Z2023 111) 119),(R u119 (R u111 Z2023 111) 119)⟩,⟨(R Z3157 u121 121),(R (R Z7660 u21 21) u85 85),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R Z534 u9 9),Z4334,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1424 32),Z5365,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2302,Z7153,Z2302,Z2302⟩,Z3394⟩,⟨⟨(R Z749 u47 47),Z4586,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u32 Z1579 32),Z6737,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z7411 u21 21) u85 85),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3618⟩⟩,⟨⟨⟨Z159,Z3870,Z159,Z159⟩,⟨Z1139,Z4941,Z1139,Z1139⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6939,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R Z2996 u121 121),(R (R Z7575 u21 21) u85 85),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z329,Z4146,Z329,Z329⟩,⟨(R u74 Z1341 74),Z5074,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R Z2131 u73 73),Z7067,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R Z3233 u55 55),Z7689,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u74 Z593 74),Z4404,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1466,Z5537,Z1466,Z1466⟩,⟨Z2338,Z7310,Z2338,Z2338⟩,Z3445⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4644,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1630 32),Z6776,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7437,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3976,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1191,Z4968,Z1191,Z1191⟩,⟨Z1934,Z6961,Z1934,Z1934⟩,⟨Z3035,Z7605,Z3035,Z3035⟩⟩,⟨⟨Z366,Z4206,Z366,Z366⟩,⟨Z1375,Z5201,Z1375,Z1375⟩,⟨Z2191,Z7093,Z2191,Z2191⟩,⟨Z3317,Z7716,Z3317,Z3317⟩⟩,⟨⟨Z647,Z4474,Z647,Z647⟩,⟨(R Z1513 u85 85),(R (R Z6449 u21 21) u85 85),(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 (R u111 Z2429 111) 112),(R (R Z7334 u21 21) u85 85),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3489⟩,⟨⟨Z936,Z4692,Z936,Z936⟩,⟨Z1712,(R (R Z6806 u21 21) u85 85),Z1712,Z1712⟩,⟨(R (R Z2759 u50 50) u53 53),Z7492,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3704⟩⟩,⟨⟨⟨Z267,Z4034,Z267,Z267⟩,⟨(R u96 Z1235 96),Z4996,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1977,Z6982,Z1977,Z1977⟩,⟨Z3109,(R (R Z7640 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨(R u74 Z504 74),Z4258,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1401,Z5334,Z1401,Z1401⟩,⟨(R u111 Z2233 111),(R (R Z7116 u21 21) u85 85),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3339,Z7775,Z3339,Z3339⟩⟩,⟨⟨(R Z692 u10 10),Z4526,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1547 96),Z6581,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u113 Z2509 113),Z7365,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3542⟩,⟨⟨Z997,Z4751,Z997,Z997⟩,⟨Z1765,(R (R Z6826 u21 21) u85 85),Z1765,Z1765⟩,⟨(R u119 Z2829 119),Z7512,(R u119 Z2829 119),(R u119 Z2829 119)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3849,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u116 Z1035 116),Z4929,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1831,Z6882,Z1831,Z1831⟩,⟨(R (R Z2968 u50 50) u57 57),Z7550,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z300,Z4098,Z300,Z300⟩,⟨Z1309,Z5042,Z1309,Z1309⟩,⟨(R u48 Z2039 48),Z7036,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3181,(R (R Z7666 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z544,Z4352,Z544,Z544⟩,⟨(R u32 Z1432 32),Z5390,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2313,Z7165,Z2313,Z2313⟩,Z3424⟩,⟨⟨Z764,Z4606,Z764,Z764⟩,⟨(R u96 Z1599 96),Z6741,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u116 Z2667 116),Z7421,(R u116 Z2667 116),(R u116 Z2667 116)⟩,Z3633⟩⟩,⟨⟨⟨Z163,Z3874,Z163,Z163⟩,⟨(R Z1143 u85 85),Z4945,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1901,(R (R Z6947 u21 21) u85 85),Z1901,Z1901⟩,⟨(R u51 Z3004 51),Z7580,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z336,Z4158,Z336,Z336⟩,⟨(R u74 Z1349 74),Z5082,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2136,Z7071,Z2136,Z2136⟩,⟨(R u119 Z3248 119),Z7696,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4430,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1479,Z6039,Z1479,Z1479⟩,⟨(R Z2346 u110 110),Z7318,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3451⟩,⟨⟨Z895,Z4654,Z895,Z895⟩,⟨(R u32 Z1642 32),(R (R Z6781 u21 21) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7446,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3990,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1195 u85 85),Z4973,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1943,Z6968,Z1943,Z1943⟩,⟨(R (R Z3049 u115 115) u121 121),Z7613,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z379,Z4216,Z379,Z379⟩,⟨Z1380,Z5206,Z1380,Z1380⟩,⟨Z2205,Z7100,Z2205,Z2205⟩,⟨Z3321,Z7733,Z3321,Z3321⟩⟩,⟨⟨Z654,Z4486,Z654,Z654⟩,⟨(R Z1518 u85 85),(R (R Z6457 u21 21) u85 85),(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 (R u111 Z2433 111) 112),(R (R Z7340 u21 21) u85 85),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3496⟩,⟨⟨(R u51 Z954 51),Z4706,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6810,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2775,Z7498,Z2775,Z2775⟩,Z3716⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4054,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u96 Z1242 96),Z5001,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z1998 u47 47) u55 55),Z6990,(R (R Z1998 u47 47) u55 55),(R (R Z1998 u47 47) u55 55)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7644 u21 21) u85 85),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4274,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1405,Z5345,Z1405,Z1405⟩,⟨(R u48 Z2243 48),Z7121,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3353,Z7790,Z3353,Z3353⟩⟩,⟨⟨(R Z697 u10 10),Z4538,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1557 96),Z6717,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u121 121),Z7381,(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R (R u113 Z2521 113) u115 115) u121 121)⟩,Z3559⟩,⟨⟨(R Z1015 u52 52),Z4905,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u51 Z1773 51),Z6832,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7523,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3826,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1021,Z4915,Z1021,Z1021⟩,⟨(R u51 Z1784 51),Z6839,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R Z2864 u55 55),Z7531,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z282,Z4066,Z282,Z282⟩,⟨Z1254,Z5015,Z1254,Z1254⟩,⟨Z2016,Z7000,Z2016,Z2016⟩,⟨Z3139,(R (R Z7651 u21 21) u85 85),Z3139,Z3139⟩⟩,⟨⟨Z519,Z4296,Z519,Z519⟩,⟨Z1410,Z5355,Z1410,Z1410⟩,⟨(R u48 Z2254 48),Z7140,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3375,Z7801,Z3375,Z3375⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4556,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1570,Z6722,Z1570,Z1570⟩,⟨(R u113 Z2553 113),Z7401,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3862,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1114,Z4934,Z1114,Z1114⟩,⟨(R u116 Z1854 116),Z6927,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2988,Z7566,Z2988,Z2988⟩⟩,⟨⟨Z320,Z4118,Z320,Z320⟩,⟨(R Z1328 u10 10),Z5057,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2084,Z7057,Z2084,Z2084⟩,⟨Z3202,(R (R Z7679 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4374,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1450 96),Z5410,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2319 u47 47),Z7302,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3433⟩,⟨⟨(R u111 Z769 111),Z4626,(R u111 Z769 111),(R u111 Z769 111)⟩,⟨(R u96 Z1604 96),Z6765,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u116 Z2672 116),(R (R Z7426 u21 21) u85 85),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3642⟩⟩,⟨⟨⟨Z184,Z3881,Z184,Z184⟩,⟨Z1165,Z4951,Z1165,Z1165⟩,⟨Z1922,Z6952,Z1922,Z1922⟩,⟨Z3009,Z7595,Z3009,Z3009⟩⟩,⟨⟨(R Z349 u67 67),Z4170,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1360,Z5194,Z1360,Z1360⟩,⟨(R Z2162 u10 10),(R (R Z7083 u21 21) u85 85),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u119 (R u111 Z3254 111) 119),Z7703,(R u119 (R u111 Z3254 111) 119),(R u119 (R u111 Z3254 111) 119)⟩⟩,⟨⟨Z634,Z4450,Z634,Z634⟩,⟨Z1498,Z6287,Z1498,Z1498⟩,⟨(R u48 Z2359 48),Z7323,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3460⟩,⟨⟨Z920,Z4676,Z920,Z920⟩,⟨(R u96 Z1649 96),Z6796,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2749,Z7458,Z2749,Z2749⟩,Z3680⟩⟩,⟨⟨⟨Z247,Z4010,Z247,Z247⟩,⟨(R u32 Z1212 32),Z4981,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1960,(R (R Z6973 u21 21) u85 85),Z1960,Z1960⟩,⟨(R Z3077 u52 52),Z7631,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4232,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1394,Z5266,Z1394,Z1394⟩,⟨(R u111 Z2226 111),(R (R Z7107 u21 21) u85 85),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3326,Z7747,Z3326,Z3326⟩⟩,⟨⟨(R Z665 u73 73),Z4498,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1530 32),(R (R Z6467 u21 21) u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2461 48),Z7346,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3512⟩,⟨⟨(R Z984 u115 115),Z4730,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1750,Z6817,Z1750,Z1750⟩,⟨Z2782,(R (R Z7503 u21 21) u85 85),Z2782,Z2782⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 Z1025 116),Z4922,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1812 u115 115),Z6848,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u116 Z2879 116),Z7537,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z289,Z4076,Z289,Z289⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5020,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u119 (R u111 Z2020 111) 119),Z7006,(R u119 (R u111 Z2020 111) 119),(R u119 (R u111 Z2020 111) 119)⟩,⟨(R Z3153 u121 121),(R (R Z7657 u21 21) u85 85),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z531,Z4322,Z531,Z531⟩,⟨(R u32 Z1414 32),Z5360,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2266,Z7147,Z2266,Z2266⟩,⟨Z3384,Z7848,Z3384,Z3384⟩⟩,⟨⟨(R Z746 u47 47),Z4570,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R u32 Z1576 32),Z6734,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2557 113),Z7408,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3615⟩⟩,⟨⟨⟨Z153,Z3866,Z153,Z153⟩,⟨Z1134,Z4938,Z1134,Z1134⟩,⟨Z1873,(R (R Z6934 u21 21) u85 85),Z1873,Z1873⟩,⟨(R Z2993 u121 121),(R (R Z7570 u21 21) u85 85),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z325,Z4130,Z325,Z325⟩,⟨Z1337,Z5070,Z1337,Z1337⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7063,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7686 u21 21) u85 85),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R Z588 u10 10),Z4398,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1457 96),Z5479,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u111 Z2335 111),Z7307,(R u111 Z2335 111),(R u111 Z2335 111)⟩,Z3439⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4634,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1608 96),Z6769,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R (R Z7432 u21 21) u85 85),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3656⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3885,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1180,Z4960,Z1180,Z1180⟩,⟨Z1929,Z6958,Z1929,Z1929⟩,⟨(R u51 Z3019 51),Z7602,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z354,Z4196,Z354,Z354⟩,⟨Z1371,Z5198,Z1371,Z1371⟩,⟨(R u74 Z2182 74),Z7088,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7710,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4462,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1505,(R (R Z6403 u21 21) u85 85),Z1505,Z1505⟩,⟨(R u48 Z2363 48),Z7330,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3465⟩,⟨⟨(R Z932 u66 66),Z4686,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6803,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7487,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3699⟩⟩,⟨⟨⟨Z262,Z4028,Z262,Z262⟩,⟨(R u32 Z1221 32),Z4992,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z6979 u21 21) u85 85),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7635 u21 21) u85 85),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u74 Z497 74),Z4242,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1398,Z5327,Z1398,Z1398⟩,⟨Z2230,(R (R Z7111 u21 21) u85 85),Z2230,Z2230⟩,⟨Z3333,Z7769,Z3333,Z3333⟩⟩,⟨⟨(R Z670 u73 73),Z4514,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1534 32),(R (R Z6485 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2469 48),Z7353,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3531⟩,⟨⟨Z989,Z4744,Z989,Z989⟩,⟨(R Z1761 u66 66),(R (R Z6821 u21 21) u85 85),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u119 Z2822 119),(R (R Z7509 u21 21) u85 85),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3845,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u116 Z1030 116),Z4926,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1818,Z6856,Z1818,Z1818⟩,⟨Z2962,Z7544,Z2962,Z2962⟩⟩,⟨⟨(R Z296 u66 66),Z4086,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R Z1305 u73 73) u121 121),Z5033,(R (R Z1305 u73 73) u121 121),(R (R Z1305 u73 73) u121 121)⟩,⟨(R u48 Z2032 48),Z7017,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3158,(R (R Z7662 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨(R Z535 u9 9),Z4336,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1425 32),Z5366,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2303,Z7155,Z2303,Z2303⟩,Z3395⟩,⟨⟨Z761,Z4598,Z761,Z761⟩,⟨(R u32 Z1580 32),Z6738,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7413,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3619⟩⟩,⟨⟨⟨Z160,Z3871,Z160,Z160⟩,⟨Z1140,Z4942,Z1140,Z1140⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6941,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R Z2997 u121 121),(R (R Z7576 u21 21) u85 85),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z330,Z4150,Z330,Z330⟩,⟨Z1342,Z5075,Z1342,Z1342⟩,⟨(R (R Z2133 u73 73) u121 121),Z7068,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z3234 u47 47),Z7690,(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨(R u74 Z594 74),Z4418,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1472,Z5592,Z1472,Z1472⟩,⟨Z2339,Z7311,Z2339,Z2339⟩,Z3446⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4646,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u32 Z1631 32),Z6777,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7439,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3665⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3978,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u119 Z1192 119),Z4969,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1936,Z6962,Z1936,Z1936⟩,⟨Z3044,Z7609,Z3044,Z3044⟩⟩,⟨⟨Z374,Z4210,Z374,Z374⟩,⟨Z1376,Z5202,Z1376,Z1376⟩,⟨Z2193,(R (R Z7095 u21 21) u85 85),Z2193,Z2193⟩,⟨Z3318,Z7725,Z3318,Z3318⟩⟩,⟨⟨Z648,Z4478,Z648,Z648⟩,⟨(R Z1514 u85 85),(R (R Z6451 u21 21) u85 85),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 (R u111 Z2430 111) 112),(R (R Z7335 u21 21) u85 85),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3491⟩,⟨⟨Z941,Z4696,Z941,Z941⟩,⟨Z1723,Z6807,Z1723,Z1723⟩,⟨Z2768,Z7493,Z2768,Z2768⟩,Z3706⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4046,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u96 Z1236 96),Z4997,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1981,Z6983,Z1981,Z1981⟩,⟨Z3115,(R (R Z7641 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4262,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1402,Z5337,Z1402,Z1402⟩,⟨(R u111 Z2234 111),(R (R Z7117 u21 21) u85 85),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3341,Z7780,Z3341,Z3341⟩⟩,⟨⟨(R Z693 u10 10),Z4530,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1548 96),Z6705,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u113 Z2510 113),Z7368,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3553⟩,⟨⟨Z1003,Z4762,Z1003,Z1003⟩,⟨Z1770,(R (R Z6827 u21 21) u85 85),Z1770,Z1770⟩,⟨(R u119 Z2833 119),Z7513,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3854,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1036,Z4930,Z1036,Z1036⟩,⟨Z1833,Z6887,Z1833,Z1833⟩,⟨(R (R Z2970 u50 50) u57 57),Z7551,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z308,Z4100,Z308,Z308⟩,⟨Z1311,Z5044,Z1311,Z1311⟩,⟨(R u48 Z2041 48),Z7053,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3184,(R (R Z7668 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z545,Z4354,Z545,Z545⟩,⟨(R u96 Z1440 96),Z5394,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2314,Z7166,Z2314,Z2314⟩,Z3425⟩,⟨⟨(R u111 Z765 111),Z4610,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R u96 Z1600 96),Z6743,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u116 Z2668 116),Z7422,(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3635⟩⟩,⟨⟨⟨Z164,Z3875,Z164,Z164⟩,⟨(R Z1144 u85 85),Z4946,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1905,Z6948,Z1905,Z1905⟩,⟨Z3005,Z7586,Z3005,Z3005⟩⟩,⟨⟨Z340,Z4160,Z340,Z340⟩,⟨(R u74 Z1350 74),Z5087,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2138,Z7073,Z2138,Z2138⟩,⟨(R u111 Z3249 111),Z7697,(R u111 Z3249 111),(R u111 Z3249 111)⟩⟩,⟨⟨Z618,Z4434,Z618,Z618⟩,⟨Z1482,Z6043,Z1482,Z1482⟩,⟨(R u48 Z2349 48),Z7319,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3452⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4662,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1643 96),Z6792,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7451,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3994,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1201,Z4974,Z1201,Z1201⟩,⟨Z1946,Z6969,Z1946,Z1946⟩,⟨(R Z3050 u115 115),Z7616,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z380,Z4218,Z380,Z380⟩,⟨Z1385,Z5226,Z1385,Z1385⟩,⟨Z2209,Z7102,Z2209,Z2209⟩,⟨Z3322,Z7734,Z3322,Z3322⟩⟩,⟨⟨Z658,Z4490,Z658,Z658⟩,⟨Z1519,(R (R Z6459 u21 21) u85 85),Z1519,Z1519⟩,⟨(R u112 (R u111 Z2434 111) 112),(R (R Z7341 u21 21) u85 85),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3500⟩,⟨⟨(R u51 Z956 51),Z4714,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R (R Z1735 u33 33) u50 50),Z6811,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2776,Z7499,Z2776,Z2776⟩,Z3719⟩⟩,⟨⟨⟨Z275,Z4056,Z275,Z275⟩,⟨(R u96 Z1244 96),Z5002,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2001 u47 47) u55 55),Z6992,(R (R Z2001 u47 47) u55 55),(R (R Z2001 u47 47) u55 55)⟩,⟨(R Z3128 u57 57),(R (R Z7645 u21 21) u85 85),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4278,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1406,Z5346,Z1406,Z1406⟩,⟨(R u48 Z2247 48),Z7123,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3355,Z7794,Z3355,Z3355⟩⟩,⟨⟨(R u74 Z702 74),Z4542,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1558 96),Z6718,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7390,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3560⟩,⟨⟨Z1016,Z4907,Z1016,Z1016⟩,⟨Z1774,Z6834,Z1774,Z1774⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7526,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z3813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39108 ok39108)
