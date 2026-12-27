import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s36396 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 57349) (lf 57349)) (node (lf 3959808045) (lf 9371846792941266337816) (lf 3959808045) (lf 3959808045)) (node (lf 1679437) (lf 8043744303011894837332) (lf 1679437) (lf 1679437)) (node (lf 16443547845) (lf 9224047654872394416142) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863536647) (lf 3424599) (lf 43433863536647) (lf 43433863536647)) (node (lf 2007221) (lf 8043708243428550230044) (lf 2007221) (lf 2007221)) (node (lf 981902380739748034) (lf 1107974028549603342) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 17114685615) (lf 7231862349700968775702) (lf 17114685615) (lf 17114685615))) (node (node (lf 10268893321) (lf 878300893584719896) (lf 10268893321) (lf 10268893321)) (node (lf 8389107771) (lf 8043744273325080887326) (lf 8389107771) (lf 8389107771)) (node (lf 8120901719) (lf 882796797234806822) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950812216) (lf 9002902905366661087258) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 122606218076303) (lf 6420178589958019465240) (lf 122606218076303) (lf 122606218076303)) (node (lf 1630403) (lf 9150485876150976970798) (lf 1630403) (lf 1630403)) (node (lf 14832853149) (lf 7231799291609604079624) (lf 14832853149) (lf 14832853149)) (node (lf 1056889) (lf 9224263840848648126502) (lf 1056889) (lf 1056889)))) (node (node (node (lf 4765048839) (lf 3457325) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 9372080980121890029592) (lf 1433647) (lf 1433647)) (node (lf 15906513101) (lf 9372081016405773746266) (lf 15906513101) (lf 15906513101)) (node (lf 136355549839560) (lf 9002749776382260445198) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 7379454321087469649950) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804051) (lf 1157515274522755098) (lf 14832804051) (lf 14832804051)) (node (lf 1974481) (lf 7305793441184017317910) (lf 1974481) (lf 1974481))) (node (node (lf 1270064576834289691) (lf 1135014319085289502) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091037) (lf 7379517376979811090472) (lf 16980091037) (lf 16980091037)) (node (lf 14564270233) (lf 1157562554328760358) (lf 14564270233) (lf 14564270233)) (node (lf 1702428837122097210) (lf 9224480007033692536858) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1351717) (lf 6641584554839210524696) (lf 1351717) (lf 1351717)) (node (lf 1026932878649893058) (lf 7822320307239519846454) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6375989279) (lf 7305649318299359805448) (lf 6375989279) (lf 6375989279)) (node (lf 3326211) (lf 7453376426261984362564) (lf 3326211) (lf 3326211)))) (node (node (node (lf 109961364504713) (lf 3195205) (lf 109961364504713) (lf 109961364504713)) (node (lf 3288702993) (lf 6420223628153316507676) (lf 3288702993) (lf 3288702993)) (node (lf 13893197967) (lf 1157516372826439688) (lf 13893197967) (lf 13893197967)) (node (lf 68726792233005) (lf 9224254820455253835790) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12147990681) (lf 3375481) (lf 12147990681) (lf 12147990681)) (node (lf 8120639541) (lf 6862999530218191224862) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003847) (lf 1062934181702803482) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461493) (lf 9076743922658138800150) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 51131384569883) (lf 1135026965952036954) (lf 51131384569883) (lf 51131384569883)) (node (lf 12819292335) (lf 9371864816135868874792) (lf 12819292335) (lf 12819292335)) (node (lf 138003542139091) (lf 909835987185123398) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084845) (lf 7453376408669798318116) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3154452519) (lf 6862972505321892069400) (lf 3154452519) (lf 3154452519)) (node (lf 48933166964805) (lf 9150485882748046737466) (lf 48933166964805) (lf 48933166964805)) (node (lf 761937) (lf 7453367386077380771848) (lf 761937) (lf 761937)) (node (lf 3440913) (lf 9224434994127162933316) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11611119761) (lf 3391821) (lf 11611119761) (lf 11611119761)) (node (lf 12483739828) (lf 9371765730346996776988) (lf 12483739828) (lf 12483739828)) (node (lf 14027448525) (lf 1157507577135939598) (lf 14027448525) (lf 14027448525)) (node (lf 139104127590573) (lf 9003074035555431710734) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10256777044238889312262) (lf 3441021) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4228341787) (lf 9371783745845017919518) (lf 4228341787) (lf 4228341787)) (node (lf 122609976631447) (lf 1157532867380150308) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986667575) (lf 7305658335394219212826) (lf 7986667575) (lf 7986667575))) (node (node (lf 34636696870935) (lf 9297933711458680799248) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564857) (lf 8855364991469339918380) (lf 1564857) (lf 1564857)) (node (lf 9224362949183415074970) (lf 1157560360003092588) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445872513899808129212) (lf 9224434976534976888868) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10920724719606218129416) (lf 7527091320773662916632) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13490495625) (lf 9298122893429356281928) (lf 13490495625) (lf 13490495625)) (node (lf 2105561) (lf 9076743914961557405704) (lf 2105561) (lf 2105561)) (node (lf 3244315) (lf 9224480031222948347974) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 2483101701) (lf 3408169) (lf 2483101701) (lf 2483101701)) (node (lf 19998916652) (lf 7896134288639582126104) (lf 19998916652) (lf 19998916652)) (node (lf 59928551710789) (lf 9150566961834990714964) (lf 59928551710789) (lf 59928551710789)) (node (lf 974887) (lf 7305604285601620901902) (lf 974887) (lf 974887))) (node (node (lf 9961593105863934074886) (lf 3318163) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 16443154597) (lf 8043744272225569259548) (lf 16443154597) (lf 16443154597)) (node (lf 1744981) (lf 1157515274254319638) (lf 1744981) (lf 1744981)) (node (lf 139654084772014) (lf 8707601875600417259542) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 12416393353) (lf 878288799225069596) (lf 12416393353) (lf 12416393353)) (node (lf 4094009373) (lf 9371927861033094037534) (lf 4094009373) (lf 4094009373)) (node (lf 5973385241) (lf 891803996489564198) (lf 5973385241) (lf 5973385241)) (node (lf 16712130777) (lf 8707773014585280905242) (lf 16712130777) (lf 16712130777))) (node (node (lf 8191210140627843104918) (lf 7379409281792660979736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 9372080992216517935150) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353229) (lf 9002686722688942260232) (lf 16980353229) (lf 16980353229)) (node (lf 2105593) (lf 9076707902657212792870) (lf 2105593) (lf 2105593)))) (node (node (node (lf 22541129293829) (lf 3424565) (lf 22541129293829) (lf 22541129293829)) (node (lf 11142112670088899641358) (lf 6641539521041959993372) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8707854109071898132676) (lf 141296773898254) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136355549610152) (lf 7305658328797149446158) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 10035389081661512728584) (lf 3457393) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12282290327) (lf 9150341752166807830558) (lf 12282290327) (lf 12282290327)) (node (lf 14564368581) (lf 882794047985975322) (lf 14564368581) (lf 14564368581)) (node (lf 68727597867093) (lf 9224254824853300346902) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 102814874558603) (lf 900827139535339566) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228341791) (lf 9371765736944066543656) (lf 4228341791) (lf 4228341791)) (node (lf 67626206978075) (lf 1157533969039278148) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067163867) (lf 7748380198661611896868) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1315075283132653572) (lf 7527028270378879615000) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 5839069255) (lf 9371864823832450269238) (lf 5839069255) (lf 5839069255)) (node (lf 17114587355) (lf 9002749773083725561864) (lf 17114587355) (lf 17114587355)) (node (lf 3482023) (lf 9076689904751377694788) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1171595) (lf 3342661) (lf 1171595) (lf 1171595)) (node (lf 7583703057) (lf 8043537106642709839900) (lf 7583703057) (lf 7583703057)) (node (lf 14966972559) (lf 1157532865501102088) (lf 14966972559) (lf 14966972559)) (node (lf 1639378441399271468) (lf 9002902898769591320590) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 12080873624) (lf 3473785) (lf 12080873624) (lf 12080873624)) (node (lf 12416639157) (lf 8043600158137004769310) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 1157559254988521498) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135043461982617780) (lf 9076897045045469675542) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10478164998020239958042) (lf 6346364587667236257808) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 17114325167) (lf 8855220876281263800364) (lf 17114325167) (lf 17114325167)) (node (lf 122610245066955) (lf 1157554859894734918) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727329235005) (lf 9076689887159191650340) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10846928735012546469894) (lf 7822203197156533583896) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 114912455614661) (lf 8043708259921224646714) (lf 114912455614661) (lf 114912455614661)) (node (lf 1056849) (lf 9224254817156718952456) (lf 1056849) (lf 1056849)) (node (lf 3162391) (lf 9002920943954426413126) (lf 3162391) (lf 3162391)))) (node (node (node (lf 94568470151306) (lf 3359055) (lf 94568470151306) (lf 94568470151306)) (node (lf 1482805) (lf 7822257242551085383708) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 747686058359308302) (lf 14027432137) (lf 14027432137)) (node (lf 9298240007368016167084) (lf 9224470993237368012814) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118209782161559) (lf 3359103) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107355) (lf 7896107270340352737310) (lf 12685107355) (lf 12685107355)) (node (lf 135804653068487) (lf 1157533966891794468) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775308983) (lf 9002758790178584969242) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 52231030431771) (lf 7896161305839299887120) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548473) (lf 9372026947921477763116) (lf 1548473) (lf 1548473)) (node (lf 6241869901) (lf 5534662808028219293704) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711704186634616894) (lf 7305793449980110340134) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11342766245) (lf 8043600154838469885976) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 7896134317226884448332) (lf 1663051) (lf 1663051)) (node (lf 9445732885817342951584) (lf 9224434961141814099976) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375389) (lf 9003074068540780544074) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1543577607) (lf 3162411) (lf 1543577607) (lf 1543577607)) (node (lf 7315365933) (lf 9371873814539030609944) (lf 7315365933) (lf 7315365933)) (node (lf 12249124504285802504266) (lf 9372081013107238862932) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16175112361) (lf 9002704740385986658318) (lf 16175112361) (lf 16175112361))) (node (node (lf 113810124955787) (lf 3473761) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638307581975) (lf 9371927859933582409756) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327672045637) (lf 945844442500841494) (lf 64327672045637) (lf 64327672045637)) (node (lf 1974385) (lf 7231871356900223533078) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 878294296917508126) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 9372080983420424912926) (lf 12685107373) (lf 12685107373)) (node (lf 14564384981) (lf 1157536166049300518) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302812229816) (lf 9002956948562189631514) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270367) (lf 7895918115857467949080) (lf 270367) (lf 270367)) (node (lf 11953868503918762827780) (lf 7896107282434980642868) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6376087639) (lf 7231817306008113594376) (lf 6376087639) (lf 6376087639)) (node (lf 3195139) (lf 9076743931454231822374) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79790579942186610048679940) (lf 3375425) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12819226791) (lf 7600770212876601507868) (lf 12819226791) (lf 12819226791)) (node (lf 52232104534031) (lf 141303082745889) (lf 52232104534031) (lf 52232104534031)) (node (lf 15906726091) (lf 9002758783581515202574) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956873) (lf 3178869) (lf 9731956873) (lf 9731956873)) (node (lf 135801968320663) (lf 8043555122140730982430) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443416773) (lf 891797397272313882) (lf 16443416773) (lf 16443416773)) (node (lf 1675407239156768852) (lf 9002902903167637831702) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 120407194820747) (lf 1144021519950659638) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341879) (lf 8043618178033072422952) (lf 8523341879) (lf 8523341879)) (node (lf 67626072694859) (lf 1157540566109143108) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578660539) (lf 9224119724561060380708) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 125905692598437) (lf 8043537104443686584344) (lf 125905692598437) (lf 125905692598437)) (node (lf 5839052807) (lf 9150566945342316298294) (lf 5839052807) (lf 5839052807)) (node (lf 14967038111) (lf 7305658325498614562824) (lf 14967038111) (lf 14967038111)) (node (lf 3211529) (lf 9076707919149887209540) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13624270987) (lf 3457353) (lf 13624270987) (lf 13624270987)) (node (lf 16174686383) (lf 9297933718055750565916) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 909815644542287880) (lf 7583965263) (lf 7583965263)) (node (lf 130307900154029) (lf 8707773007988211138574) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14228553884) (lf 3219847) (lf 14228553884) (lf 14228553884)) (node (lf 12416622761) (lf 7527109338470707314718) (lf 12416622761) (lf 12416622761)) (node (lf 119311441748167) (lf 1157560354500165658) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523817079) (lf 7305649328194964455450) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832345243) (lf 8043483056850111528976) (lf 14832345243) (lf 14832345243)) (node (lf 516145) (lf 7379535393577343860780) (lf 516145) (lf 516145)) (node (lf 138003676356763) (lf 1157540566511796298) (lf 138003676356763) (lf 138003676356763)) (node (lf 114852675792886373586534460) (lf 9076707901557701165092) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 11678318759) (lf 9297942723055982067736) (lf 11678318759) (lf 11678318759)) (node (lf 14027399367) (lf 8855419042361449857082) (lf 14027399367) (lf 14027399367)) (node (lf 1827025) (lf 9002902895471056437256) (lf 1827025) (lf 1827025)) (node (lf 3326231) (lf 9002956972751445442630) (lf 3326231) (lf 3326231)))) (node (node (node (lf 112161730035856) (lf 3227987) (lf 112161730035856) (lf 112161730035856)) (node (lf 11363716799950966136868) (lf 9150422815860589019164) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8855378520966094717072) (lf 891801246435426318) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9298240007367613317292) (lf 7231817313704694988822) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117659959230615) (lf 3506559) (lf 117659959230615) (lf 117659959230615)) (node (lf 16845889723) (lf 8043699237328807100446) (lf 16845889723) (lf 16845889723)) (node (lf 8191327264458147414166) (lf 945846092506480676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136356019486902) (lf 7453367395972985421850) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 52231030431759) (lf 6198808653873847435288) (lf 52231030431759) (lf 52231030431759)) (node (lf 1515697) (lf 8043618181331607306286) (lf 1515697) (lf 1515697)) (node (lf 8389369941) (lf 7305550239107557474312) (lf 8389369941) (lf 8389369941)) (node (lf 17114816735) (lf 9002893904764476096550) (lf 17114816735) (lf 17114816735))) (node (node (lf 12416524455) (lf 7379535382582227583000) (lf 12416524455) (lf 12416524455)) (node (lf 181425459003467) (lf 9298140910026889052236) (lf 181425459003467) (lf 181425459003467)) (node (lf 15705342146) (lf 6124994650483552600078) (lf 15705342146) (lf 15705342146)) (node (lf 3490077) (lf 9224471026222716846154) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 2617368583) (lf 3309867) (lf 2617368583) (lf 2617368583)) (node (lf 12684992677) (lf 9298122867041077215256) (lf 12684992677) (lf 12684992677)) (node (lf 13758980293) (lf 9372081014206750490710) (lf 13758980293) (lf 13758980293)) (node (lf 16712081609) (lf 7305649321597894688782) (lf 16712081609) (lf 16712081609))) (node (node (lf 927828394321764490) (lf 3178861) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416639143) (lf 6420223629252828135454) (lf 12416639143) (lf 12416639143)) (node (lf 119311307530437) (lf 1157560354231730198) (lf 119311307530437) (lf 119311307530437)) (node (lf 1657395039200477232) (lf 8707610882799672016918) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 50031738740763) (lf 927848736225869854) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058205) (lf 7600869298665473605672) (lf 12685058205) (lf 12685058205)) (node (lf 14564368585) (lf 1157554857747251238) (lf 14564368585) (lf 14564368585)) (node (lf 68727731871803) (lf 9076861018447473901594) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319071) (lf 9297870665461944008728) (lf 1319071) (lf 1319071)) (node (lf 117111747322053) (lf 9298140896832749518900) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054863) (lf 9076491713382424199176) (lf 6376054863) (lf 6376054863)) (node (lf 3260675) (lf 9224434977634488516646) (lf 3260675) (lf 3260675)))) (node (node (node (lf 110511187435657) (lf 3506497) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719401) (lf 8855148809891132719132) (lf 3288719401) (lf 3288719401)) (node (lf 14027448519) (lf 1157507576733286408) (lf 14027448519) (lf 14027448519)) (node (lf 1941613) (lf 7453367389375915655182) (lf 1941613) (lf 1941613))) (node (node (lf 11879456905) (lf 3342709) (lf 11879456905) (lf 11879456905)) (node (lf 3825655833) (lf 7379481342685233922078) (lf 3825655833) (lf 3825655833)) (node (lf 48934106587159) (lf 945840589646340122) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104933028053) (lf 8707773012386257649686) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 981886983952629915) (lf 981901280086278228) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325111) (lf 7896107275837910876200) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357961290) (lf 1157560357318737988) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9372081034554964132026) (lf 8707745998485074772004) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 125355869667493) (lf 6420241640352802766872) (lf 125355869667493) (lf 125355869667493)) (node (lf 113263121064130) (lf 9372080996614564446262) (lf 113263121064130) (lf 113263121064130)) (node (lf 778333) (lf 9002758780282980319240) (lf 778333) (lf 778333)) (node (lf 3244303) (lf 9076743947946906239044) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13758505099) (lf 3244363) (lf 13758505099) (lf 13758505099)) (node (lf 11879653521) (lf 8043591149838238384156) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 1098966828892192776) (lf 5436448785) (lf 5436448785)) (node (lf 139104396091597) (lf 8707809036785230168078) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47832447000599) (lf 3342715) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622825) (lf 8043618172535514284062) (lf 16711622825) (lf 16711622825)) (node (lf 119311441649815) (lf 1157562553523453978) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440148023) (lf 9002749782979330211866) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1810589) (lf 9297870661063897497616) (lf 1810589) (lf 1810589)) (node (lf 466993) (lf 9150485875051465343020) (lf 466993) (lf 466993)) (node (lf 9224371956933029675210) (lf 1157562556744679498) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664527069) (lf 9076743930354720194596) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 22542605918217) (lf 7600869289869380583448) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399365) (lf 9372026955618059157562) (lf 14027399365) (lf 14027399365)) (node (lf 1810641) (lf 8707773004689676255240) (lf 1810641) (lf 1810641)) (node (lf 3473689) (lf 9076861042636729712710) (lf 3473689) (lf 3473689)))) (node (node (node (lf 43432789811215) (lf 3391829) (lf 43432789811215) (lf 43432789811215)) (node (lf 1548469) (lf 8043681221830785957916) (lf 1548469) (lf 1548469)) (node (lf 185823237144659) (lf 1062938032275816462) (lf 185823237144659) (lf 185823237144659)) (node (lf 17114734799) (lf 9002704744784033169430) (lf 17114734799) (lf 17114734799))) (node (node (lf 10330428900450345598984) (lf 981891930814890000) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1548349) (lf 8043708244528061857822) (lf 1548349) (lf 1548349)) (node (lf 9076798001593970114710) (lf 1157559255659610148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393817) (lf 9224254827052323602458) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 86441664369572614550765582) (lf 7600761203478323494936) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105521) (lf 7600959373956556062766) (lf 2105521) (lf 2105521)) (node (lf 8389369885) (lf 9076437670186895654920) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099733975230) (lf 7748524314949199642662) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11342749833) (lf 7600959361861928157208) (lf 11342749833) (lf 11342749833)) (node (lf 120410416439435) (lf 9372062994310682837068) (lf 120410416439435) (lf 120410416439435)) (node (lf 1876133) (lf 7748308128972945932302) (lf 1876133) (lf 1876133)) (node (lf 3195173) (lf 9224435001823744327762) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 17314136068) (lf 3211559) (lf 17314136068) (lf 17314136068)) (node (lf 163831125229612) (lf 7600977376260437671960) (lf 163831125229612) (lf 163831125229612)) (node (lf 44535388921925) (lf 9150548947436481200212) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443547813) (lf 6051225688587089690638) (lf 16443547813) (lf 16443547813))) (node (node (lf 43433863667727) (lf 3539287) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622757) (lf 9298086840443081441308) (lf 12416622757) (lf 12416622757)) (node (lf 117661972979906) (lf 1125988427059118094) (lf 117661972979906) (lf 117661972979906)) (node (lf 15772278959) (lf 7305649325995941199894) (lf 15772278959) (lf 15772278959))) (node (node (lf 12416393367) (lf 878301993096364056) (lf 12416393367) (lf 12416393367)) (node (lf 4094074925) (lf 8855419026968287068190) (lf 4094074925) (lf 4094074925)) (node (lf 5973401625) (lf 882796795087323174) (lf 5973401625) (lf 5973401625)) (node (lf 13872528070710259286072) (lf 9076689881661633511450) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 105014031999119) (lf 6641539518842936737816) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663171) (lf 9298059828740921819182) (lf 1663171) (lf 1663171)) (node (lf 14832804045) (lf 7305586267904576503816) (lf 14832804045) (lf 14832804045)) (node (lf 1056881) (lf 7748542329347709157414) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1122313) (lf 3506477) (lf 1122313) (lf 1122313)) (node (lf 3288719375) (lf 6198817663272125448220) (lf 3288719375) (lf 3288719375)) (node (lf 14832738501) (lf 9372063014101892137072) (lf 14832738501) (lf 14832738501)) (node (lf 136355549839528) (lf 9076536752677232869390) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 26939175854089) (lf 3375473) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819292327) (lf 7527028273677414498334) (lf 12819292327) (lf 12819292327)) (node (lf 134704470319301) (lf 747682203089248282) (lf 134704470319301) (lf 134704470319301)) (node (lf 1974449) (lf 7453367393773962166294) (lf 1974449) (lf 1974449))) (node (node (lf 87421711769739) (lf 878301994170105896) (lf 87421711769739) (lf 87421711769739)) (node (lf 1564735) (lf 7822239234749645635624) (lf 1564735) (lf 1564735)) (node (lf 16711884953) (lf 891820483057057825) (lf 16711884953) (lf 16711884953)) (node (lf 1702429936633724986) (lf 7231871364596804927524) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 29140078370853) (lf 6715371531134182948888) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276696404162) (lf 7896107283534492270646) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8523603999) (lf 7453223270889304653832) (lf 8523603999) (lf 8523603999)) (node (lf 3350935) (lf 7748524331441874059332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109962438246537) (lf 3227973) (lf 109962438246537) (lf 109962438246537)) (node (lf 7583703085) (lf 6862945485923151052828) (lf 7583703085) (lf 7583703085)) (node (lf 14966972615) (lf 882780298318979080) (lf 14966972615) (lf 14966972615)) (node (lf 1639378441600868428) (lf 7453376396575170412558) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 14295474329) (lf 3408249) (lf 14295474329) (lf 14295474329)) (node (lf 3825541145) (lf 7379508364282998194206) (lf 3825541145) (lf 3825541145)) (node (lf 47834326425623) (lf 1062938033081122842) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664330421) (lf 9224317875248083648534) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1279055281669775386) (lf 1144034165206794330) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 12819292319) (lf 9372026945722454507560) (lf 12819292319) (lf 12819292319)) (node (lf 121510733439131) (lf 1157536168196784198) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732019261) (lf 7748524313849688014884) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 2751782919) (lf 7379481339386699038744) (lf 2751782919) (lf 2751782919)) (node (lf 40136939708425) (lf 9298059835337991585850) (lf 40136939708425) (lf 40136939708425)) (node (lf 1056861) (lf 7748515291257270468616) (lf 1056861) (lf 1056861)) (node (lf 3457297) (lf 9224480030123436720196) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13758603409) (lf 3457357) (lf 13758603409) (lf 13758603409)) (node (lf 1491124) (lf 7379535384781250838556) (lf 1491124) (lf 1491124)) (node (lf 14027448521) (lf 725164211931660302) (lf 14027448521) (lf 14027448521)) (node (lf 130307497500845) (lf 9076861011850404134926) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10256777044239291965446) (lf 3473789) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8254906427) (lf 7527172388865490616350) (lf 8254906427) (lf 8254906427)) (node (lf 135804116164807) (lf 891802890870751265) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798732086666477617206) (lf 7453232287984164061210) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 52228882915351) (lf 9371765723749927010320) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564849) (lf 9298086849239174463532) (lf 1564849) (lf 1564849)) (node (lf 9224371956382669815962) (lf 1126029660020228204) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872510601273245884) (lf 9076897052742051069988) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 97318121824421) (lf 7600878297068635340824) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027399305) (lf 9372026963314640552008) (lf 14027399305) (lf 14027399305)) (node (lf 1777825) (lf 9224317867551502254088) (lf 1777825) (lf 1777825)) (node (lf 3277083) (lf 8707809069770579001418) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 4630585349) (lf 3424553) (lf 4630585349) (lf 4630585349)) (node (lf 19998916654) (lf 8043708241229526974488) (lf 19998916654) (lf 19998916654)) (node (lf 59929625469003) (lf 9298140914424935563348) (lf 59929625469003) (lf 59929625469003)) (node (lf 581671) (lf 7453178238191565750286) (lf 581671) (lf 581671))) (node (node (lf 9961593105864873607183) (lf 3375457) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 1499191) (lf 8855419025868775440412) (lf 1499191) (lf 1499191)) (node (lf 51132995625029) (lf 882794047717539862) (lf 51132995625029) (lf 51132995625029)) (node (lf 131957100495022) (lf 9002749780780306956310) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 14563877001) (lf 878304192388087836) (lf 14563877001) (lf 14563877001)) (node (lf 8389107757) (lf 9298239963929923944478) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 891803994342080550) (lf 8120901705) (lf 8120901705)) (node (lf 136905775325369) (lf 9002920919765170602010) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8191210140627843104910) (lf 7526983234382605828120) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 46734143692805) (lf 9371765743541136310324) (lf 46734143692805) (lf 46734143692805)) (node (lf 14832738461) (lf 9076473698983914684424) (lf 14832738461) (lf 14832738461)) (node (lf 2105585) (lf 9224281855247157641254) (lf 2105585) (lf 2105585)))) (node (node (node (lf 40133315338245) (lf 3359031) (lf 40133315338245) (lf 40133315338245)) (node (lf 97318524477583) (lf 6862900449926877265948) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 88520216551438) (lf 1695823) (lf 1695823)) (node (lf 1117024664285675688) (lf 7453232281387094294542) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 10035389090458612408334) (lf 3482023) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 16577388711) (lf 6862963501421172195358) (lf 16577388711) (lf 16577388711)) (node (lf 16443449557) (lf 1157532866709061658) (lf 16443449557) (lf 16443449557)) (node (lf 68727597867061) (lf 7453376400973216923670) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120407060603019) (lf 918841538044854318) (lf 120407060603019) (lf 120407060603019)) (node (lf 8523341883) (lf 7379535391378320605224) (lf 8523341883) (lf 8523341883)) (node (lf 52232909905995) (lf 909834887673495620) (lf 52232909905995) (lf 52232909905995)) (node (lf 139105067163835) (lf 8707610890496253411364) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 1315079681179164676) (lf 7600815246673852039192) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 4899528711) (lf 9371873831031705026614) (lf 4899528711) (lf 4899528711)) (node (lf 14967070879) (lf 9076536749378697986056) (lf 14967070879) (lf 14967070879)) (node (lf 3514795) (lf 9224263857341322543172) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1269899) (lf 3211591) (lf 1269899) (lf 1269899)) (node (lf 11879702701) (lf 6862963500321660567580) (lf 11879702701) (lf 11879702701)) (node (lf 8191291231262545068174) (lf 891787497707937800) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873069) (lf 9076689875064563744782) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14228357272) (lf 3506553) (lf 14228357272) (lf 14228357272)) (node (lf 12416639145) (lf 9297978755151535980574) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038939215151174) (lf 1107970178647597082) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1117027413064843444) (lf 9224480004834669281302) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 1279072875734892573) (lf 5829873768000938803216) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 17114325151) (lf 9297942734051098345516) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356819) (lf 1107994367903711265) (lf 138003676356819) (lf 138003676356819)) (node (lf 114852675792889672658419772) (lf 9224263839749136498724) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 100617059377319) (lf 7895990173451506008088) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502125765) (lf 7896161328929044070458) (lf 119310502125765) (lf 119310502125765)) (node (lf 106390194915959185433296928) (lf 7453376393276635529224) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211543) (lf 9076707920249398837318) (lf 3211543) (lf 3211543)))) (node (node (node (lf 112160656195722) (lf 3539279) (lf 112160656195722) (lf 112160656195722)) (node (lf 64325524299813) (lf 7896044218846057807900) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948557) (lf 1157516373229092878) (lf 16174948557) (lf 16174948557)) (node (lf 8855504637150434525356) (lf 9224480000436622770190) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782210711) (lf 3383707) (lf 118209782210711) (lf 118209782210711)) (node (lf 16845873339) (lf 8043681222930297585694) (lf 16845873339) (lf 16845873339)) (node (lf 122609976533143) (lf 909817295487451172) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310192311) (lf 9076545766473557393434) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 34636696838159) (lf 9372026932528314974224) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548465) (lf 9298276000423524368428) (lf 1548465) (lf 1548465)) (node (lf 8389369947) (lf 6051171642093026263048) (lf 8389369947) (lf 8389369947)) (node (lf 14093889002893577273406) (lf 7453367402570055188518) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 97318121824393) (lf 9150404799263056248856) (lf 97318121824393) (lf 97318121824393)) (node (lf 50033081294923) (lf 7896161338824648720460) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925349) (lf 9224470989938833129480) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 9076861044835752968266) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 2617319431) (lf 3195179) (lf 2617319431) (lf 2617319431)) (node (lf 11068532865974057410596) (lf 7896161310237346398232) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 12249124504285802504260) (lf 9298140915524447191126) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16711983305) (lf 9076491716680959082510) (lf 16711983305) (lf 16711983305))) (node (node (lf 113811198697611) (lf 3490145) (lf 113811198697611) (lf 113811198697611)) (node (lf 65425170161687) (lf 9372026939125384740892) (lf 65425170161687) (lf 65425170161687)) (node (lf 12544200349672429731908) (lf 1062938032812687382) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1657395039200706640) (lf 7305658333195195957270) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 32437673631771) (lf 878297595452440606) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107357) (lf 6641611585233067819048) (lf 12685107357) (lf 12685107357)) (node (lf 14564384969) (lf 945847186716147745) (lf 14564384969) (lf 14564384969)) (node (lf 2056315) (lf 9076743924857162055706) (lf 2056315) (lf 2056315))) (node (node (lf 270365) (lf 8043492068447412797464) (lf 270365) (lf 270365)) (node (lf 1459208065542299652) (lf 8043681235024925491252) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6376087631) (lf 7305604282303086018568) (lf 6376087631) (lf 6376087631)) (node (lf 3219847) (lf 9224317884044176670758) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760605864921497911300) (lf 3408193) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745419407) (lf 7822131141761518780444) (lf 11745419407) (lf 11745419407)) (node (lf 12322848423588720623686) (lf 134151224172660) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 2056427) (lf 9076545759876487626766) (lf 2056427) (lf 2056427))) (node (node (lf 11879456911) (lf 3228021) (lf 11879456911) (lf 11879456911)) (node (lf 9076653869361651826838) (lf 8855211861385427648542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 1157533966220705818) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1675407239156768820) (lf 9076689879462610255894) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 120409073901723) (lf 981891933633462330) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228243487) (lf 7527172394363048755240) (lf 4228243487) (lf 4228243487)) (node (lf 50033349713947) (lf 1157554859760517188) (lf 50033349713947) (lf 50033349713947)) (node (lf 138004481663163) (lf 7305793448880598712356) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 125906229469349) (lf 9150341748868272947224) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027664488512367419398) (lf 9371927874227233570870) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 17114587343) (lf 7453232278088559411208) (lf 17114587343) (lf 17114587343)) (node (lf 3293449) (lf 9224281871739832057924) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13624369291) (lf 3490121) (lf 13624369291) (lf 13624369291)) (node (lf 11879686313) (lf 6862972507520915324956) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 1157536164036034568) (lf 5436465169) (lf 5436465169)) (node (lf 139104396091621) (lf 9002920913168100835342) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1237015) (lf 3244411) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 7600896314765679738910) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415315) (lf 1125984577425514522) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827109511255) (lf 7453223280784909303834) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12684861595) (lf 6862900443329807499280) (lf 12684861595) (lf 12684861595)) (node (lf 499769) (lf 8043618180232095678508) (lf 499769) (lf 499769)) (node (lf 138003407855819) (lf 1157554860163170378) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245805) (lf 9224281854147646013476) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12215189671) (lf 9371729699350954491928) (lf 12215189671) (lf 12215189671)) (node (lf 114912455614601) (lf 9150566947541339553850) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105567) (lf 9076689871766028861448) (lf 2105567) (lf 2105567)) (node (lf 3375385) (lf 9076743949046417866822) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1171471) (lf 3277139) (lf 1171471) (lf 1171471)) (node (lf 1515701) (lf 9297996768450533867548) (lf 1515701) (lf 1515701)) (node (lf 1728595) (lf 1157536164438687758) (lf 1728595) (lf 1728595)) (node (lf 17114734827) (lf 7305604289999667413014) (lf 17114734827) (lf 17114734827))) (node (node (lf 963870386419859607) (lf 3539327) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 138001528610971) (lf 8855355976573503766558) (lf 138001528610971) (lf 138001528610971)) (node (lf 9076798002144061571222) (lf 1157540563961659428) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144050661371592886) (lf 7748515301152875118618) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 86441664234464075638292494) (lf 6420169582758764707864) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1515681) (lf 9297996778346138517550) (lf 1515681) (lf 1515681)) (node (lf 6241820701) (lf 7453124191697502322696) (lf 6241820701) (lf 6241820701)) (node (lf 17114816703) (lf 9076680881059448520742) (lf 17114816703) (lf 17114816703))) (node (node (lf 11342766217) (lf 7600896311467144855576) (lf 11342766217) (lf 11342766217)) (node (lf 181425459019851) (lf 9298239989218691383372) (lf 181425459019851) (lf 181425459019851)) (node (lf 1941733) (lf 7231799294908138962958) (lf 1941733) (lf 1941733)) (node (lf 3359007) (lf 9224480033421971603530) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 4764852231) (lf 3326251) (lf 4764852231) (lf 4764852231)) (node (lf 15906218149) (lf 9371909843336049639448) (lf 15906218149) (lf 15906218149)) (node (lf 14832738507) (lf 9298239996915272777818) (lf 14832738507) (lf 14832738507)) (node (lf 16712081577) (lf 7453223274187839537166) (lf 16712081577) (lf 16712081577))) (node (node (lf 927837190414786698) (lf 3244397) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416639127) (lf 6641584558137745408030) (lf 12416639127) (lf 12416639127)) (node (lf 14564368595) (lf 1125988427595989014) (lf 14564368595) (lf 14564368595)) (node (lf 13577380161132188794928) (lf 9002758787979561713686) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1270046982769180699) (lf 963877533244899358) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16980091061) (lf 7822230227550390878248) (lf 16980091061) (lf 16980091061)) (node (lf 16711885013) (lf 1157559255793827878) (lf 16711885013) (lf 16711885013)) (node (lf 69827243499579) (lf 9224434971037418749978) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319069) (lf 9371657641756916432920) (lf 1319069) (lf 1319069)) (node (lf 125908377215173) (lf 9372026952319524274228) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523604055) (lf 9224065665972369047560) (lf 8523604055) (lf 8523604055)) (node (lf 3285391) (lf 9076897053841562697766) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110512261177481) (lf 3522881) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288719377) (lf 9150296715071022415900) (lf 3288719377) (lf 3288719377)) (node (lf 14027448463) (lf 725164211529007112) (lf 14027448463) (lf 14027448463)) (node (lf 68727060930637) (lf 7748515294555805351950) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14026940553) (lf 3211639) (lf 14026940553) (lf 14026940553)) (node (lf 8120639543) (lf 8043564129339985739806) (lf 8120639543) (lf 8120639543)) (node (lf 48934106488855) (lf 945844442769276954) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104933028021) (lf 9076707893861119770646) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 981886983818403978) (lf 981902379597906006) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819325103) (lf 8043681228427855724584) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825608357357961242) (lf 1126007669787672644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1135045110511911098) (lf 9002893903664964468772) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 125356406538405) (lf 7379472332187444281368) (lf 125356406538405) (lf 125356406538405)) (node (lf 117661167575234) (lf 7822320309438543102010) (lf 117661167575234) (lf 117661167575234)) (node (lf 778329) (lf 9076545756577952743432) (lf 778329) (lf 778329)) (node (lf 3293455) (lf 9224317900536851087428) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11611119755) (lf 3260747) (lf 11611119755) (lf 11611119755)) (node (lf 16174686377) (lf 6863008536317934354460) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 1157559253780561928) (lf 7583965257) (lf 7583965257)) (node (lf 139104396091565) (lf 9002956941965119864846) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47832447049751) (lf 3375485) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622809) (lf 8855274911780210950174) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415255) (lf 747687708901818404) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800663) (lf 9076536759274302636058) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832607389) (lf 6862963493724590800912) (lf 14832607389) (lf 14832607389)) (node (lf 1056825) (lf 8043699245025388494892) (lf 1056825) (lf 1056825)) (node (lf 8191345281055680184474) (lf 1157554860700041298) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345131228) (lf 9224317882944665042980) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 26940786647049) (lf 7896017195049270280216) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455598217) (lf 9372080998813587701818) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105565) (lf 9076707886164538376200) (lf 2105565) (lf 2105565)) (node (lf 3490073) (lf 9224434995226674561094) (lf 3490073) (lf 3490073)))) (node (node (node (lf 43433863553039) (lf 3424597) (lf 43433863553039) (lf 43433863553039)) (node (lf 16443220149) (lf 9150485866255372320796) (lf 16443220149) (lf 16443220149)) (node (lf 185823505580115) (lf 1157554856136638478) (lf 185823505580115) (lf 185823505580115)) (node (lf 17114734767) (lf 9076491721079005593622) (lf 17114734767) (lf 17114734767))) (node (node (lf 10330573028833030774806) (lf 878288798956634136) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4094124085) (lf 9298086841542593069086) (lf 4094124085) (lf 4094124085)) (node (lf 1777753) (lf 1157560355171254308) (lf 1777753) (lf 1777753)) (node (lf 66528440393785) (lf 7453376403172240179226) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 87421577519247) (lf 8043483061248158040088) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105505) (lf 7822320302841473335342) (lf 2105505) (lf 2105505)) (node (lf 14832853205) (lf 9224011622776840503304) (lf 14832853205) (lf 14832853205)) (node (lf 2105473) (lf 8707755006783841157158) (lf 2105473) (lf 2105473))) (node (node (lf 11879653513) (lf 8043681219631762702360) (lf 11879653513) (lf 11879653513)) (node (lf 8634004080183119200394) (lf 9372081008709192351820) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443613413) (lf 8707538820807587446798) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 9224480037820018114642) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 1597579) (lf 3260711) (lf 1597579) (lf 1597579)) (node (lf 163831125229612) (lf 9371864807339775852568) (lf 163831125229612) (lf 163831125229612)) (node (lf 59928820162635) (lf 9298122900026426048596) (lf 59928820162635) (lf 59928820162635)) (node (lf 15369543845) (lf 6125012664882062114830) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961448981879765196806) (lf 3359067) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 16443187381) (lf 7896161312436369653788) (lf 16443187381) (lf 16443187381)) (node (lf 119860996235458) (lf 1157562552718147598) (lf 119860996235458) (lf 119860996235458)) (node (lf 17114456239) (lf 7453223278585886048278) (lf 17114456239) (lf 17114456239))) (node (node (lf 14563877015) (lf 900827138058944536) (lf 14563877015) (lf 14563877015)) (node (lf 4094074909) (lf 9150566932148176764958) (lf 4094074909) (lf 4094074909)) (node (lf 5973385289) (lf 1157532867514368038) (lf 5973385289) (lf 5973385289)) (node (lf 13872528070710125068344) (lf 9224263834251578359834) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 7010483411371519295630) (lf 6715326495137909162008) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1728707) (lf 9298239972726016966702) (lf 1728707) (lf 1728707)) (node (lf 16980353237) (lf 7453160220494521352200) (lf 16980353237) (lf 16980353237)) (node (lf 2105599) (lf 8707773021182350671910) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13745036271623) (lf 3359023) (lf 13745036271623) (lf 13745036271623)) (node (lf 3154436111) (lf 6346391615862070296604) (lf 3154436111) (lf 3154436111)) (node (lf 15906480325) (lf 9372081028500401651824) (lf 15906480325) (lf 15906480325)) (node (lf 131956697792680) (lf 9224110705267177717774) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 44531361898505) (lf 3408241) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819292311) (lf 7822176178857304195102) (lf 12819292311) (lf 12819292311)) (node (lf 14295916741) (lf 747686059164614682) (lf 14295916741) (lf 14295916741)) (node (lf 16175177905) (lf 7748515298953851863062) (lf 16175177905) (lf 16175177905))) (node (node (lf 102815008792731) (lf 900827139132686376) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341815) (lf 7896026211044618059816) (lf 4228341815) (lf 4228341815)) (node (lf 1794139) (lf 891820489163980868) (lf 1794139) (lf 1794139)) (node (lf 140204713140459) (lf 7305658340891777351716) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 24741763391493) (lf 6862945483724127797272) (lf 24741763391493) (lf 24741763391493)) (node (lf 1026937276964839618) (lf 8043681236124437119030) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 14967070935) (lf 7748371176069194350600) (lf 14967070935) (lf 14967070935)) (node (lf 3416479) (lf 8707755023276515573828) (lf 3416479) (lf 3416479)))) (node (node (node (lf 109962438312073) (lf 3260741) (lf 109962438312073) (lf 109962438312073)) (node (lf 3288670225) (lf 7379454319987958022172) (lf 3288670225) (lf 3288670225)) (node (lf 122609439662223) (lf 882794046778015752) (lf 122609439662223) (lf 122609439662223)) (node (lf 1639378441600868396) (lf 7748524301755060109326) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 14295670937) (lf 3424633) (lf 14295670937) (lf 14295670937)) (node (lf 8120639529) (lf 8043591150937750011934) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003799) (lf 1157554856941944858) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135043461982748884) (lf 9003074039953478221846) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1279072873855819802) (lf 1144046259834699888) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 17114325175) (lf 9372062974519473537064) (lf 17114325175) (lf 17114325175)) (node (lf 138003542139083) (lf 945864778902454305) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 8707755005684329529380) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3154436103) (lf 7527055291976643887128) (lf 3154436103) (lf 3154436103)) (node (lf 44535120437257) (lf 8043699252721969889338) (lf 44535120437257) (lf 44535120437257)) (node (lf 729169) (lf 8707745983091911983112) (lf 729169) (lf 729169)) (node (lf 3490065) (lf 7748542346939895201862) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13758734481) (lf 3490125) (lf 13758734481) (lf 13758734481)) (node (lf 1523892) (lf 7527109337371195686940) (lf 1523892) (lf 1523892)) (node (lf 16174948559) (lf 738678859104550926) (lf 16174948559) (lf 16174948559)) (node (lf 139104127393965) (lf 9224434964440348983310) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 100615985504407) (lf 3506557) (lf 100615985504407) (lf 100615985504407)) (node (lf 8254873627) (lf 7600959365160463040542) (lf 8254873627) (lf 8254873627)) (node (lf 118211661586583) (lf 891802896977936420) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204444672215) (lf 7748380193164053757978) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 34636696870927) (lf 8043618164838932889616) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564833) (lf 9371873825534146887724) (lf 1564833) (lf 1564833)) (node (lf 1810525) (lf 1157562559026380908) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 9224471005331995918372) (lf 2089087) (lf 2089087))) (node (node (lf 101716168335525) (lf 7822239225953552613400) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564270217) (lf 9372062992111659581512) (lf 14564270217) (lf 14564270217)) (node (lf 2105553) (lf 9003074032256896827400) (lf 2105553) (lf 2105553)) (node (lf 3293467) (lf 9076743951245441122378) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 4630814725) (lf 3457321) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 9150512885654113337368) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 9371927890719907987540) (lf 59928820162629) (lf 59928820162629)) (node (lf 16712081637) (lf 7748326143371455447054) (lf 16712081637) (lf 16712081637))) (node (node (lf 9961593105864873598982) (lf 3408225) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 31339772698647) (lf 9150566931048665137180) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158341) (lf 909815645481811990) (lf 64327135158341) (lf 64327135158341)) (node (lf 139654084542638) (lf 9076536757075279380502) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 119309428007049) (lf 900827138327379996) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107741) (lf 9372026940224896368670) (lf 8389107741) (lf 8389107741)) (node (lf 5973286937) (lf 1157533967026012198) (lf 5973286937) (lf 5973286937)) (node (lf 16712114393) (lf 9076707896060143026202) (lf 16712114393) (lf 16712114393))) (node (node (lf 8191210140627843072142) (lf 7600770210677578252312) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 46734412128261) (lf 8043618184630142189620) (lf 46734412128261) (lf 46734412128261)) (node (lf 16980353181) (lf 6051225685288554807304) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 8707809049979369701414) (lf 3162371) (lf 3162371)))) (node (node (node (lf 22541666230281) (lf 3359035) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702695) (lf 7379409283991684235292) (lf 11879702695) (lf 11879702695)) (node (lf 44535523139599) (lf 88521021857818) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941739) (lf 7748380186566983991310) (lf 1941739) (lf 1941739))) (node (node (lf 82209907429036952849072136) (lf 3506545) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16577388695) (lf 7379472335485979164702) (lf 16577388695) (lf 16577388695)) (node (lf 14832804037) (lf 891797393312587802) (lf 14832804037) (lf 14832804037)) (node (lf 66528305913909) (lf 7748524306153106620438) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120409073885339) (lf 981891932828155950) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309039) (lf 7822257249148155150376) (lf 4228309039) (lf 4228309039)) (node (lf 52232909840411) (lf 1157536168062566468) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067032763) (lf 9002758795676143108132) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1315079681447600132) (lf 7822176175558769311768) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 5839118407) (lf 9371900852629469298742) (lf 5839118407) (lf 5839118407)) (node (lf 14967038159) (lf 9224110701968642834440) (lf 14967038159) (lf 14967038159)) (node (lf 3547567) (lf 7748542345840383574084) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1663115) (lf 3342663) (lf 1663115) (lf 1663115)) (node (lf 11879702697) (lf 7379472334386467536924) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 891787501667663880) (lf 1712209) (lf 1712209)) (node (lf 139104127639757) (lf 9224263827654508593166) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 116560313417880) (lf 3539321) (lf 116560313417880) (lf 116560313417880)) (node (lf 12416639129) (lf 9371765731446508404766) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038939215151126) (lf 1107974029354909722) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041811574325428) (lf 6125057707475405668378) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1286299) (lf 6346382602065745772560) (lf 1286299) (lf 1286299)) (node (lf 516157) (lf 9371729710346070769708) (lf 516157) (lf 516157)) (node (lf 122610245066907) (lf 1126008766681628705) (lf 122610245066907) (lf 122610245066907)) (node (lf 114852675792889672658288700) (lf 7748542328248197529636) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 100067236446375) (lf 8043564126041450856472) (lf 100067236446375) (lf 100067236446375)) (node (lf 13490512069) (lf 8043735281518988918842) (lf 13490512069) (lf 13490512069)) (node (lf 1827037) (lf 7748524298456525225992) (lf 1827037) (lf 1827037)) (node (lf 3227927) (lf 9224281872839343685702) (lf 3227927) (lf 3227927)))) (node (node (node (lf 112161729937546) (lf 3162451) (lf 112161729937546) (lf 112161729937546)) (node (lf 1387141674337476644) (lf 8043618171436002656284) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 14027432081) (lf 882794047180668942) (lf 14027432081) (lf 14027432081)) (node (lf 9298240007368015970476) (lf 6051225692985136201750) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 100066162573463) (lf 3441023) (lf 100066162573463) (lf 100066162573463)) (node (lf 138001394393243) (lf 9150485867354883948574) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804116066455) (lf 909817293339967524) (lf 135804116066455) (lf 135804116066455)) (node (lf 139654621749462) (lf 9224119719063502241818) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 52228882882575) (lf 9372080975723843518480) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548449) (lf 9372080991117006307372) (lf 1548449) (lf 1548449)) (node (lf 6241869853) (lf 6124958618387998687240) (lf 6241869853) (lf 6241869853)) (node (lf 14093889002893308837950) (lf 7748515307749944885286) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 11879653543) (lf 9297978751853001097240) (lf 11879653543) (lf 11879653543)) (node (lf 1486237360290627659) (lf 9371900864724097204300) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1876163) (lf 9224479997138087886856) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 9224434997425697816650) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 4764803079) (lf 3244331) (lf 4764803079) (lf 4764803079)) (node (lf 11879686309) (lf 8043744270026546003992) (lf 11879686309) (lf 11879686309)) (node (lf 14027432139) (lf 9372026971011221946454) (lf 14027432139) (lf 14027432139)) (node (lf 16711983273) (lf 6125057700878335901710) (lf 16711983273) (lf 16711983273))) (node (node (lf 113811198828687) (lf 3514795) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424633159703) (lf 9372080982320913285148) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262711230546) (lf 1157554856673509398) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1657395039200706608) (lf 7453232285785140805654) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 50029859676187) (lf 878304192522305566) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091067) (lf 9150368779262130241576) (lf 16980091067) (lf 16980091067)) (node (lf 16711885015) (lf 945847192018108454) (lf 16711885015) (lf 16711885015)) (node (lf 69827377979483) (lf 9224317877447106904090) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270361) (lf 8855148807692109463576) (lf 270361) (lf 270361)) (node (lf 1459212463588810756) (lf 9371864822732938641460) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8523604059) (lf 7453178234893030866952) (lf 8523604059) (lf 8523604059)) (node (lf 3227907) (lf 9003074048749571244070) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605869319544422404) (lf 3440961) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12819226767) (lf 7895918118056491204636) (lf 12819226767) (lf 12819226767)) (node (lf 12322848423588720590862) (lf 137449759055994) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1925323) (lf 9224119712466432475150) (lf 1925323) (lf 1925323))) (node (node (lf 97316511015049) (lf 3277173) (lf 97316511015049) (lf 97316511015049)) (node (lf 1515577) (lf 9297933719155262193694) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 909815645750247450) (lf 1761367) (lf 1761367)) (node (lf 1675405039931916340) (lf 9224263832052555104278) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 837756402579759242) (lf 1144026468625399884) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8523341871) (lf 7600959370658021179432) (lf 8523341871) (lf 8523341871)) (node (lf 67626072694811) (lf 1098986072023400516) (lf 67626072694811) (lf 67626072694811)) (node (lf 1144052860663447770) (lf 7453367401470543560740) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 125906229502117) (lf 9297915701458217795608) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393167559) (lf 9372026953419035902006) (lf 118211393167559) (lf 118211393167559)) (node (lf 14966972575) (lf 7748380183268449107976) (lf 14966972575) (lf 14966972575)) (node (lf 3326217) (lf 8707809066472044118084) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10537279627) (lf 3162443) (lf 10537279627) (lf 10537279627)) (node (lf 11879686289) (lf 7379481341585722294300) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 1157540562082611208) (lf 5436448841) (lf 5436448841)) (node (lf 132507057823949) (lf 9076707889463073259534) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 30238650343447) (lf 3277179) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622837) (lf 7822257243650597011486) (lf 16711622837) (lf 16711622837)) (node (lf 119311441748119) (lf 1125988427864424474) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827109511223) (lf 7748371185964799000602) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14832345243) (lf 7526983229984559317008) (lf 14832345243) (lf 14832345243)) (node (lf 499761) (lf 7822320301741961707564) (lf 499761) (lf 499761)) (node (lf 120410684874907) (lf 1157559258209747018) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245757) (lf 8707809048879858073636) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12215238823) (lf 6715425574329711493144) (lf 12215238823) (lf 12215238823)) (node (lf 14564270279) (lf 9298140900131284402234) (lf 14564270279) (lf 14564270279)) (node (lf 1826977) (lf 9224263824355973709832) (lf 1826977) (lf 1826977)) (node (lf 3408153) (lf 9224317901636362715206) (lf 3408153) (lf 3408153)))) (node (node (node (lf 17043571204103) (lf 3293523) (lf 17043571204103) (lf 17043571204103)) (node (lf 16443187381) (lf 9371783744745506291740) (lf 16443187381) (lf 16443187381)) (node (lf 50033618231379) (lf 945833992576573454) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175161551) (lf 7453178242589612261398) (lf 16175161551) (lf 16175161551))) (node (node (lf 117659959279767) (lf 878288798419763216) (lf 117659959279767) (lf 117659959279767)) (node (lf 16845856923) (lf 9298077834343338311710) (lf 16845856923) (lf 16845856923)) (node (lf 9076770979996205891734) (lf 1157554857613033508) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139654554370230) (lf 8707745992987516633114) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 86441664369572614550798358) (lf 6862891440528599253016) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105529) (lf 9371783754641110941742) (lf 2105529) (lf 2105529)) (node (lf 8389369933) (lf 7748272096877392019464) (lf 8389369933) (lf 8389369933)) (node (lf 140204578693311) (lf 9224254833649393369126) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 11879653541) (lf 7896044216647034552344) (lf 11879653541) (lf 11879653541)) (node (lf 120410416455883) (lf 9372026965513663807564) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007269) (lf 7305586271203111387150) (lf 2007269) (lf 2007269)) (node (lf 3490079) (lf 9003074072938827055186) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 2617434119) (lf 3391789) (lf 2617434119) (lf 2617434119)) (node (lf 15906349229) (lf 9372026936926361485336) (lf 15906349229) (lf 15906349229)) (node (lf 15906480331) (lf 9372026973210245202010) (lf 15906480331) (lf 15906480331)) (node (lf 16174882985) (lf 7748371179367729233934) (lf 16174882985) (lf 16174882985))) (node (node (lf 927837191354318991) (lf 3309933) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16577405111) (lf 6715371534432717832222) (lf 16577405111) (lf 16577405111)) (node (lf 121510330785989) (lf 1157562553255018518) (lf 121510330785989) (lf 121510330785989)) (node (lf 1974509) (lf 9076545764274534137878) (lf 1974509) (lf 1974509))) (node (node (lf 1270064574955225115) (lf 981891931754414110) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12684992669) (lf 7896017203845363302440) (lf 12684992669) (lf 12684992669)) (node (lf 14564368537) (lf 1157560355305472038) (lf 14564368537) (lf 14564368537)) (node (lf 1702429936701104218) (lf 9076897047244492931098) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1319065) (lf 6346436649659320827928) (lf 1319065) (lf 1319065)) (node (lf 125908377247941) (lf 9372080995515052818484) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376054815) (lf 6125057697579801018376) (lf 6376054815) (lf 6376054815)) (node (lf 3293443) (lf 9224471006431507546150) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110512261243017) (lf 3547567) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703087) (lf 9297870667660967264284) (lf 7583703087) (lf 7583703087)) (node (lf 13893198023) (lf 738678858701897736) (lf 13893198023) (lf 13893198023)) (node (lf 68727060930605) (lf 8707745986390446866446) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114910844559497) (lf 3252619) (lf 114910844559497) (lf 114910844559497)) (node (lf 3825639465) (lf 8855220868584682405918) (lf 3825639465) (lf 3825639465)) (node (lf 65427317907539) (lf 945840592800858138) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905641074869) (lf 9224281846451064619030) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 981886983952621706) (lf 1080981571400237142) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819325087) (lf 9150485872852442087464) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608357357895706) (lf 1157562556342026308) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1144052309766652090) (lf 9076680879959936892964) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 125356406571173) (lf 6641611576436974796824) (lf 125356406571173) (lf 125356406571173)) (node (lf 117661570228418) (lf 7896107285733515526202) (lf 117661570228418) (lf 117661570228418)) (node (lf 778321) (lf 9224119709167897591816) (lf 778321) (lf 778321)) (node (lf 3375377) (lf 9003074065242245660740) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13758603403) (lf 3293515) (lf 13758603403) (lf 13758603403)) (node (lf 16174686353) (lf 7379517370382741323804) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 1157560353292206088) (lf 5436416017) (lf 5436416017)) (node (lf 132507057627309) (lf 9076743918260092289038) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10256632915856673923078) (lf 3391869) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1531963) (lf 9150422816960100646942) (lf 1531963) (lf 1531963)) (node (lf 122609976631495) (lf 1157516374705487908) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800631) (lf 9224110711864247484442) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302559) (lf 7895981161854204739600) (lf 1302559) (lf 1302559)) (node (lf 96718788214909369626001440) (lf 9298077842039919706156) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224371956933029675162) (lf 1157562557281550418) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131196) (lf 9003074047650059616292) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 89462576903014139050622984) (lf 6863008534118911098904) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14564270277) (lf 9371864833728054919240) (lf 14564270277) (lf 14564270277)) (node (lf 1810593) (lf 8707809033486695284744) (lf 1810593) (lf 1810593)) (node (lf 3522841) (lf 9076897071433748742214) (lf 3522841) (lf 3522841)))) (node (node (node (lf 25840603750407) (lf 3539285) (lf 25840603750407) (lf 25840603750407)) (node (lf 1482917) (lf 8043699236229295472668) (lf 1482917) (lf 1482917)) (node (lf 185823505596499) (lf 1098966829294845966) (lf 185823505596499) (lf 185823505596499)) (node (lf 16174932143) (lf 9224065673668950442006) (lf 16174932143) (lf 16174932143))) (node (node (lf 84628054252200188107210760) (lf 878294296514854936) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124077) (lf 7896161313535881281566) (lf 4094124077) (lf 4094124077)) (node (lf 5973401685) (lf 1125990077601628196) (lf 5973401685) (lf 5973401685)) (node (lf 66528305946681) (lf 7748524308352129875994) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 122606218076311) (lf 6198817661073102192664) (lf 122606218076311) (lf 122606218076311)) (node (lf 9445588753034933305504) (lf 7896107279136445759534) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853197) (lf 6051207670890045292552) (lf 14832853197) (lf 14832853197)) (node (lf 1056895) (lf 9002902911963730853926) (lf 1056895) (lf 1056895))) (node (node (lf 12416524425) (lf 9150485864056349065240) (lf 12416524425) (lf 12416524425)) (node (lf 8634058123378647646346) (lf 9372026966613175435342) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906676933) (lf 9002686725987477143566) (lf 15906676933) (lf 15906676933)) (node (lf 3260709) (lf 9224480052113669275756) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 1589386) (lf 3309863) (lf 1589386) (lf 1589386)) (node (lf 19998818348) (lf 7822347312344609701912) (lf 19998818348) (lf 19998818348)) (node (lf 51132458688581) (lf 8855419056655101018196) (lf 51132458688581) (lf 51132458688581)) (node (lf 974919) (lf 7231817309306648477710) (lf 974919) (lf 974919))) (node (node (lf 9961593097067841052678) (lf 3539291) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12685058213) (lf 8043735265026314502172) (lf 12685058213) (lf 12685058213)) (node (lf 119861130453186) (lf 725164212468531222) (lf 119861130453186) (lf 119861130453186)) (node (lf 139654084772046) (lf 7748371183765775745046) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 101715094462601) (lf 963877532842246168) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107765) (lf 9298140884738121613342) (lf 8389107765) (lf 8389107765)) (node (lf 8120901717) (lf 891803990382395425) (lf 8120901717) (lf 8120901717)) (node (lf 16712130805) (lf 7748542322750639390746) (lf 16712130805) (lf 16712130805))) (node (node (lf 8191075032088930599054) (lf 6862900447727854010392) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1613893) (lf 9372026949020989390894) (lf 1613893) (lf 1613893)) (node (lf 14832803997) (lf 7748308125674411048968) (lf 14832803997) (lf 14832803997)) (node (lf 2105597) (lf 9002920926362240368678) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13745036271621) (lf 3391797) (lf 13745036271621) (lf 13745036271621)) (node (lf 4228243471) (lf 6420178592157042720796) (lf 4228243471) (lf 4228243471)) (node (lf 15906611405) (lf 9372081032898448162936) (lf 15906611405) (lf 15906611405)) (node (lf 136354744303784) (lf 7231871352502177021966) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 44533509398537) (lf 3441009) (lf 44533509398537) (lf 44533509398537)) (node (lf 16577454263) (lf 8043537107742221467678) (lf 16577454263) (lf 16577454263)) (node (lf 16443416787) (lf 747682209196195866) (lf 16443416787) (lf 16443416787)) (node (lf 2007157) (lf 9076680872263355498518) (lf 2007157) (lf 2007157))) (node (node (lf 120407194837147) (lf 981891932693938220) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341807) (lf 8043600163634562908200) (lf 4228341807) (lf 4228341807)) (node (lf 51133398278219) (lf 891820487016497220) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204713140411) (lf 7453232293481722200100) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1315079681447624741) (lf 7379454317788934766616) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1630279) (lf 9371846809433940754486) (lf 1630279) (lf 1630279)) (node (lf 14967070927) (lf 8707601867903835865096) (lf 14967070927) (lf 14967070927)) (node (lf 3449251) (lf 9002902928456405270596) (lf 3449251) (lf 3449251)))) (node (node (node (lf 900812294652559497) (lf 3293509) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7583703081) (lf 7600815248872875294748) (lf 7583703081) (lf 7583703081)) (node (lf 13893165199) (lf 882780302412906504) (lf 13893165199) (lf 13893165199)) (node (lf 1639371844329504812) (lf 8707754993589701623822) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 14295670941) (lf 3449251) (lf 14295670941) (lf 14295670941)) (node (lf 8120639513) (lf 6863008537417445982238) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907479) (lf 1098966830100152346) (lf 65427317907479) (lf 65427317907479)) (node (lf 1135043461982748852) (lf 9076861016248450646038) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10478164998020239958042) (lf 1144052856904466556) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819226783) (lf 9372080988917983051816) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139035) (lf 945864782056669254) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727329366077) (lf 9002902910864219226148) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691307015) (lf 7600842268271616311320) (lf 3691307015) (lf 3691307015)) (node (lf 12101460473106039095304) (lf 9298077849736501100602) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1056857) (lf 9076680864566774104072) (lf 1056857) (lf 1056857)) (node (lf 3522833) (lf 8707773038774536716358) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13758734493) (lf 3539277) (lf 13758734493) (lf 13758734493)) (node (lf 1523894) (lf 7600896313666168111132) (lf 1523894) (lf 1523894)) (node (lf 14027448465) (lf 1157515273717448718) (lf 14027448465) (lf 14027448465)) (node (lf 9298240007368016167116) (lf 9076897040647423164430) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118208171548823) (lf 3539325) (lf 118208171548823) (lf 118208171548823)) (node (lf 11585104751533025091610) (lf 7822320294045380313118) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804116164759) (lf 891802894830452772) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204444672183) (lf 8707610884998695272474) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 52228882915343) (lf 9371864802941729341456) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105535) (lf 9298140892434703007788) (lf 2105535) (lf 2105535)) (node (lf 6241869909) (lf 1157562559697469558) (lf 6241869909) (lf 6241869909)) (node (lf 14093889002893577470014) (lf 9224480012531250675748) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 92919941079177) (lf 7896026202248525037592) (lf 92919941079177) (lf 92919941079177)) (node (lf 7969930299079227113608) (lf 9372081006510169096264) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1712289) (lf 9076861008551869251592) (lf 1712289) (lf 1712289)) (node (lf 3326235) (lf 9224317903835385970762) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1006706695) (lf 3522857) (lf 1006706695) (lf 1006706695)) (node (lf 7315234853) (lf 9298086838244058185752) (lf 7315234853) (lf 7315234853)) (node (lf 59929625468997) (lf 9372026969911710318676) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175112393) (lf 8707556835206096961550) (lf 16175112393) (lf 16175112393))) (node (node (lf 113810124972175) (lf 3440993) (lf 113810124972175) (lf 113810124972175)) (node (lf 65424767508503) (lf 9298140883638609985564) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327403610181) (lf 1157536164975558678) (lf 64327403610181) (lf 64327403610181)) (node (lf 139653681889454) (lf 9224110709665224228886) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 7969822190145161576584) (lf 981891931620196380) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685107381) (lf 9298275992726942973982) (lf 12685107381) (lf 12685107381)) (node (lf 8120901657) (lf 909818389160312865) (lf 8120901657) (lf 8120901657)) (node (lf 16712114361) (lf 8707809043382299934746) (lf 16712114361) (lf 16712114361))) (node (node (lf 1318945) (lf 7822131139562495524888) (lf 1318945) (lf 1318945)) (node (lf 1459212463857270853) (lf 7822320306140008218676) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1826911) (lf 6125012661583527231496) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 9002956955159259398182) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702671) (lf 7526983236581629083676) (lf 11879702671) (lf 11879702671)) (node (lf 43435743043599) (lf 141298384551969) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846266603) (lf 8707610878401625505806) (lf 16846266603) (lf 16846266603))) (node (node (lf 10035389090458612408328) (lf 3539313) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 105015642742935) (lf 7527046288075924013086) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443482325) (lf 891801247240732698) (lf 16443482325) (lf 16443482325)) (node (lf 68727329169461) (lf 8707754997987748134934) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 102815008776331) (lf 981891933365026870) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228309023) (lf 7896044225443127574568) (lf 4228309023) (lf 4228309023)) (node (lf 67626341195803) (lf 945863684692525124) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578791611) (lf 9076545771971115532324) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 99517413531813) (lf 7895963151853741735960) (lf 99517413531813) (lf 99517413531813)) (node (lf 5302181895) (lf 9371909859828724056118) (lf 5302181895) (lf 5302181895)) (node (lf 17114587351) (lf 7231871349203642138632) (lf 17114587351) (lf 17114587351)) (node (lf 3383707) (lf 8707773037675025088580) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10403045515) (lf 3408201) (lf 10403045515) (lf 10403045515)) (node (lf 11879702673) (lf 8043555121041219354652) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 1157533965012746248) (lf 5436465225) (lf 5436465225)) (node (lf 139104127639725) (lf 7748542316153569624078) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14228553880) (lf 3187075) (lf 14228553880) (lf 14228553880)) (node (lf 16711622839) (lf 7379535385880762466334) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038939215052822) (lf 1107970179386490906) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023543) (lf 7231862351899992031258) (lf 2023543) (lf 2023543))) (node (node (lf 12684861595) (lf 6862891436130552741904) (lf 12684861595) (lf 12684861595)) (node (lf 516153) (lf 9371765739143089799212) (lf 516153) (lf 516153)) (node (lf 138003676356811) (lf 1157562556476244038) (lf 138003676356811) (lf 138003676356811)) (node (lf 114852675792889672121417788) (lf 9002920925262728740900) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 100067236446375) (lf 9150368770466037219352) (lf 100067236446375) (lf 100067236446375)) (node (lf 110514274869385) (lf 8043744288718243676218) (lf 110514274869385) (lf 110514274869385)) (node (lf 1827033) (lf 8707754990291166740488) (lf 1827033) (lf 1827033)) (node (lf 3277079) (lf 8707809067571555745862) (lf 3277079) (lf 3277079)))) (node (node (node (lf 112161730035850) (lf 3195219) (lf 112161730035850) (lf 112161730035850)) (node (lf 1387172460931514421) (lf 8855274910680699322396) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 16174948553) (lf 1157532865903755278) (lf 16174948553) (lf 16174948553)) (node (lf 9298226494919463764140) (lf 6125012669280108625942) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117658348617879) (lf 3473791) (lf 117658348617879) (lf 117658348617879)) (node (lf 12819325083) (lf 9298059819944828796958) (lf 12819325083) (lf 12819325083)) (node (lf 9076798002144061571270) (lf 1157536165915082788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139654621749430) (lf 7305793443383040573466) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 52231030431767) (lf 5829873772398985314328) (lf 52231030431767) (lf 52231030431767)) (node (lf 2105533) (lf 7379508373079091216430) (lf 2105533) (lf 2105533)) (node (lf 6241820749) (lf 7231763262812585050120) (lf 6241820749) (lf 6241820749)) (node (lf 17114816759) (lf 8707745999584586399782) (lf 17114816759) (lf 17114816759))) (node (node (lf 101716168335497) (lf 9371765728147973521432) (lf 101716168335497) (lf 101716168335497)) (node (lf 181424653697099) (lf 8855419052257054507084) (lf 181424653697099) (lf 181424653697099)) (node (lf 1925315) (lf 6051207674188580175886) (lf 1925315) (lf 1925315)) (node (lf 3473693) (lf 9076897073632771997770) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1543626759) (lf 3260715) (lf 1543626759) (lf 1543626759)) (node (lf 15906250925) (lf 9150548914451132366872) (lf 15906250925) (lf 15906250925)) (node (lf 130305886871749) (lf 9298276023513268551766) (lf 130305886871749) (lf 130305886871749)) (node (lf 15369576617) (lf 7231862345302922264590) (lf 15369576617) (lf 15369576617))) (node (node (lf 783713206245908618) (lf 3539297) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11437260579666835849238) (lf 6346436652957855711262) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 12544308438262711230532) (lf 1098966829831716886) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 13577380161132188794928) (lf 7748380190965030502422) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 50031738724379) (lf 900827138461597726) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 7379508369780556333096) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 1157540564095877158) (lf 14564384921) (lf 14564384921)) (node (lf 69827377979451) (lf 9003074042152501477402) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270353) (lf 9150296712871999160344) (lf 270353) (lf 270353)) (node (lf 1459212463857246212) (lf 9298122882434240004148) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6376087583) (lf 7748326140072920563720) (lf 6376087583) (lf 6376087583)) (node (lf 3252619) (lf 9076861025044543668262) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92919001391241) (lf 3473729) (lf 92919001391241) (lf 92919001391241)) (node (lf 855780697969049742) (lf 8043492070646436053020) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448523) (lf 1157503178686709768) (lf 14027448523) (lf 14027448523)) (node (lf 16846250187) (lf 7305793436785970806798) (lf 16846250187) (lf 16846250187))) (node (node (lf 114908697059465) (lf 3309941) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825655861) (lf 6862972508620426952734) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254355) (lf 1157536165243994138) (lf 65426915254355) (lf 65426915254355)) (node (lf 1675407238955171892) (lf 7748542320551616135190) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 981871590655615114) (lf 963886881576763476) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8523341855) (lf 7822320299542938452008) (lf 8523341855) (lf 8523341855)) (node (lf 67626072629275) (lf 1157559257807093828) (lf 67626072629275) (lf 67626072629275)) (node (lf 1144052860663447738) (lf 7748515306650433257508) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 98967590600869) (lf 9371702677753190219800) (lf 98967590600869) (lf 98967590600869)) (node (lf 963883583378350274) (lf 9372062982216054931510) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 17114587295) (lf 8707610875103090622472) (lf 17114587295) (lf 17114587295)) (node (lf 3211535) (lf 9002956971651933814852) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11611021451) (lf 3195211) (lf 11611021451) (lf 11611021451)) (node (lf 16174686381) (lf 8043564128240474112028) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 1157554855733985288) (lf 7583965261) (lf 7583965261)) (node (lf 132507057823917) (lf 9224281842053018107918) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47830836387863) (lf 3309947) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416524441) (lf 7896044219945569435678) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415303) (lf 1125984577896005658) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147479) (lf 8707601877799440515098) (lf 8121147479) (lf 8121147479))) (node (node (lf 1548445) (lf 8043492064049366286352) (lf 1548445) (lf 1548445)) (node (lf 1056829) (lf 7896107278036934131756) (lf 1056829) (lf 1056829)) (node (lf 138003407855771) (lf 1157560357721391178) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067180221) (lf 9002956954059747770404) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1384489) (lf 7379508360984463310872) (lf 1384489) (lf 1384489)) (node (lf 13490512009) (lf 9371927876426256826426) (lf 13490512009) (lf 13490512009)) (node (lf 1810649) (lf 7748542312855034740744) (lf 1810649) (lf 1810649)) (node (lf 3424537) (lf 9003074066341757288518) (lf 3424537) (lf 3424537)))) (node (node (node (lf 25840603766799) (lf 3342675) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058213) (lf 7896107269240841109532) (lf 12685058213) (lf 12685058213)) (node (lf 1522266157846528083) (lf 945833995731091470) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16175161519) (lf 8707556839604143472662) (lf 16175161519) (lf 16175161519))) (node (node (lf 1253401) (lf 963877532305375248) (lf 1253401) (lf 1253401)) (node (lf 1126004373065261210) (lf 9371864810638310735902) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9076798002144061472918) (lf 1098968479837356068) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 9076680874462378754074) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550798350) (lf 7379400274593406222360) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1450145) (lf 7527172397661583638574) (lf 1450145) (lf 1450145)) (node (lf 6241755165) (lf 8707502788712033533960) (lf 6241755165) (lf 6241755165)) (node (lf 17114783967) (lf 7453376409769309945894) (lf 17114783967) (lf 17114783967))) (node (node (lf 12416524453) (lf 8043618169236979400728) (lf 12416524453) (lf 12416524453)) (node (lf 129207314800843) (lf 9298276018015710412876) (lf 129207314800843) (lf 129207314800843)) (node (lf 1876165) (lf 7453160223793056235534) (lf 1876165) (lf 1876165)) (node (lf 3178789) (lf 9076861049233799479378) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 4764917767) (lf 3440941) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877965025444) (lf 9372062965723380514840) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027432133) (lf 9298276025712291807322) (lf 14027432133) (lf 14027432133)) (node (lf 16711753897) (lf 8707601871202370748430) (lf 16711753897) (lf 16711753897))) (node (node (lf 927837191354310794) (lf 3342701) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 101717107859607) (lf 6862945487022662680606) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206611) (lf 738678859909857306) (lf 134705007206611) (lf 134705007206611)) (node (lf 16175177905) (lf 9224119716864478986262) (lf 16175177905) (lf 16175177905))) (node (node (lf 1270064576834273307) (lf 1080971123556745246) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 16980091053) (lf 8043591156435308150824) (lf 16980091053) (lf 16980091053)) (node (lf 16711885001) (lf 1125991177113255974) (lf 16711885001) (lf 16711885001)) (node (lf 1702429936701104186) (lf 9224470999834437779482) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1319057) (lf 6420223625954293252120) (lf 1319057) (lf 1319057)) (node (lf 954875284611965122) (lf 8043618185729653817398) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8523604047) (lf 7231862342004387381256) (lf 8523604047) (lf 8523604047)) (node (lf 3318163) (lf 9224480013630762303526) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92369178460297) (lf 3178821) (lf 92369178460297) (lf 92369178460297)) (node (lf 3288703017) (lf 9371657643955939688476) (lf 3288703017) (lf 3288703017)) (node (lf 113813078204559) (lf 1157515273314795528) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722466349) (lf 9076680867865308987406) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7674638256168252850312) (lf 3277175) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825639449) (lf 9297942726354516951070) (lf 3825639449) (lf 3825639449)) (node (lf 52232641470487) (lf 1157540563290570778) (lf 52232641470487) (lf 52232641470487)) (node (lf 139104664461525) (lf 8707809041183276679190) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1286173) (lf 1080983770423492698) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 9298059825442386935848) (lf 17114325179) (lf 17114325179)) (node (lf 121510733439179) (lf 909835981346619425) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 9224254832549881741348) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 6715398552731947221016) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 8043681238323460374586) (lf 1646665) (lf 1646665)) (node (lf 761945) (lf 7305793433487435923464) (lf 761945) (lf 761945)) (node (lf 3408145) (lf 9076861041537218084932) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13758734475) (lf 3342667) (lf 13758734475) (lf 13758734475)) (node (lf 12550856885) (lf 8043600157037493141532) (lf 12550856885) (lf 12550856885)) (node (lf 7583965201) (lf 1125988426656464904) (lf 7583965201) (lf 7583965201)) (node (lf 139104127590605) (lf 9224317870850037137422) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10256777031044749778950) (lf 3416479) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4094124059) (lf 9297996769550045495326) (lf 4094124059) (lf 4094124059)) (node (lf 135804653068499) (lf 882795697723179044) (lf 135804653068499) (lf 135804653068499)) (node (lf 69826975031351) (lf 7231871359099246788634) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 17044242358287) (lf 8043555114444149587984) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564861) (lf 9371864818334892130348) (lf 1564861) (lf 1564861)) (node (lf 9224371956933029609626) (lf 1157559260491448428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 9076861023945032040484) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10920724719606218145800) (lf 7379517368183718068248) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 119310502109321) (lf 9150539933640156676168) (lf 119310502109321) (lf 119310502109321)) (node (lf 1777873) (lf 9002956938666584981512) (lf 1777873) (lf 1777873)) (node (lf 3195163) (lf 9224471024023693590598) (lf 3195163) (lf 3195163)))) (node (node (node (lf 43432789794823) (lf 3359063) (lf 43432789794823) (lf 43432789794823)) (node (lf 16443154597) (lf 9371864809538799108124) (lf 16443154597) (lf 16443154597)) (node (lf 120410953392339) (lf 1157559254183215118) (lf 120410953392339) (lf 120410953392339)) (node (lf 17114685647) (lf 6125057705276382412822) (lf 17114685647) (lf 17114685647))) (node (node (lf 10330573028833030774792) (lf 878297595049787416) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094124061) (lf 8043735266125826129950) (lf 4094124061) (lf 4094124061)) (node (lf 5973401673) (lf 1157562554194542628) (lf 5973401673) (lf 5973401673)) (node (lf 13872528070710259515480) (lf 8707755000186771390490) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 105014032031887) (lf 6346391613663047041048) (lf 105014032031887) (lf 105014032031887)) (node (lf 1614019) (lf 8043681231726390607918) (lf 1614019) (lf 1614019)) (node (lf 16980353243) (lf 6124994647185017716744) (lf 16980353243) (lf 16980353243)) (node (lf 1056893) (lf 9076689888258703278118) (lf 1056893) (lf 1056893))) (node (node (lf 6789194545579406164104) (lf 9298059816646293913624) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8634058124478159274122) (lf 9372081009808703979598) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906676901) (lf 9076473702282449567758) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 9224480056511715786868) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p36396 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14748454141839a14cc101807b0442045c2928141027e057c08880d3004e01cc00580090046413c00290912112337c7918f37090a126c0ea82990546422c0c280c904be261a844c07b0442009c05080090002422435981d51e5142460af813f022e080c03d81cd004e0284000906b21130a2c06e87cb0f26204c42b87b700e2421e20083eea10709f4064504f814201a4035820d0802405e1f783bda02e08220e6c117028204fc0af80d30016002401181cd000a01341de904f20e33d4c79a863320bf17dc2f8504fa0d6413c3028d2b1ed609f483843bd804e0024000820d077a4222676c5fd0be11ede1068208839b080c08b8141027e057c01380a100160024000806900d608343db83bd0442099c1888ced1e6a3c8c20e81cc99db088420c84251e4e07360e6821e8f6f04fc0508069041a045c0af8027000241ac1dec28b01ba1f2c3c988130411080e08b815f004e000467683bd0a66421c00281170a4a04fc0af811101a6009c05080730012099c1319085040601c4200906b0002082c8418813085610bc3c987cb01be12d4243905e840700ac013802900460004106805f21220fac04687b70f26204c10150919546262c57182d1211f0674290810ea117067408743bd822e057c84583bca11b0cec17b508b804e0004676c28b01ba1f2c3c98813041512ee1068202877b421c02680050ada045c0af8027014a065c004800104c609f4676820b10261e4c3db87cb011a037c2158593096a12ec1de8f40a113099c131830f20d63c9c7a98cef19d60bc4139837d0496073612981cca10f045c09f815f004e02840058009000201a4106820310261e4c3db87cb011a0374145800706fe0e041c18385210e14cc2178fa2a10f41ac79a508583320cf40c25083800202341f790818f6e234442b507181a2032414c9070a0ff1d0483a507d86fe001a83dc47b20f30fc483bc85910e141d609087210fca222446b507387e6170c42b82dd0f26099c3e5828b01b922661868898a0e31474087506f8706001a836c8bd0f7141ae13e8262a0d312fc25c85caa0cf18cc2fc85f0a0cb23ac41650638c6617c2830c76f0de9417e1de8f42876f0e041db505d8ede416e3198686a0b310041f8476d8efa167c3b648d38efa1db244cc77f0af20d740a5883310d3237c3f548058f061a643e4c35d115222ac41b478f8efe1e0c32246b3894a12122e1c1210fc61e6c42d83f28b33237c452453990e2132e45e88d28977130c25d85390867172c44288eb11150a361bf83cd076d050609f815f004e00a405180a5032e0004112880505160a542e1828d06ae0b7c182830d0282080c4088813102e1e3c3c9879b113222c43db87cb0fc6023406f812108560eb42cc84b50866132c050800b00121acc3e48869000e0dfc1c08f3290d3086c003837f07023e923e4c00500be0ef443487c91e8e0a0425880d08f93086c3028fd709620e92359c07100d21f2400283bc89971acc35b850108ea172c265888b20a323ac43f47c990d210943e48f4490d33ea47d387070de11f2621286050f923f5a219d0510c8a0fac34c8433114623ac434487587020ef2146c15f051a0b7482c479f88f621d435b879f116d41660148027044a201482bc28b04cd41564088291919e2262146c5c30052009c0af8225100a0a441468295014602940cb80010406204c40b879311421edc3e587e3011a037c09083ad0b3215b40a587e90fd61ebc3d2886910fe20cc219835d0a66171c26550538bf21f22828c207209720443c788990c91170e014802702be08944028291051a0a2c09f80a3032e002410683090b86052c3f587ef0f4a1ea4419882106ba412c109504f84fa06f2825c7830efe0284038840104ce0b7482088110f1e226432147c9851206f22e1c15f004e00040148225100a0a5414682910f92037c1848009032e028c05285b90b7e170c2b685730aee15e41ae8831106620dc3d787a50f5221fc40e88a90426182c34c84cb0c8611ec44c88cf10d91f261848009032e028c1068225027e029405080010f921f2c3e6878f0f261e5c44c881310ae1ee4046860b0416045c825814b0fd61fbc3d287a9106620841ae82130efe1e0c321904d880201c2825c5b90b8615dc1ae83f1107610cc3d6886aa093209c41487a50f4e20cc3f6835d0b86052a402c0010392037440287cf91421f3a049c1bf0f161e1c3c285db0ba60de41b386330e6a1a1c3448237012611042ad9047870a001a822d01f07e5410e81e820a8f2b1e540015041844a082a81fd01d0fc11e8e3d1881aa07b20643cec0030f3e1e7281dc3f32073405c105503782be048404687df206b23443db4859917a2162819c00d035940c60068815902a06a43cb87fa90031e8c400502f870610641d2502d8fee2042815c83f10d940260019009035940a64448874a04f22844395025879a18823fbc8cf0fed408e3c48787094e1b12810c3f1203f000c42c901d917a1e5280dc00d03512e163c4878704fe1b1a5a4c78b0f0e2e145a45019a0260e4a80bc81910bb222442e501588120fc2809c855107f233c41f50118f121e1427186eca01f0124058809a970b1e2c3c3863f0c822e125a4cb4b0c762d22806c1ab2017000c804c7f7119e1e32803c049000d212e468884aa00b22f440a500389ca121a401c8d11005400622d82470d31) (ReplayFast.packedGroup 6 0xb3416d8a23153a2a6c55480c3154a1ab4283818506060bec54b811b00ce1f7c55187930ade1f2c26380de830b1e0413888270f4a20cc461835d05261c0206ec0dd02be009c01180090016065c05280a3005200ac0888141155a06144b7898912fa031c4c790d112fe43344c58357104642ca1abc0a1219a008c004800b004e00ac0cb80a5014600a4088815f02822ab40c2896f0e4e0374868806d009a0564063898f131615bc4bf80d300020d5c17e830b130e046c4cc833f06761f7c4cd879b0f2601ec3e5898d01be166c86d89930b4e1cb42af50cd82be009c01180090016065c05280a3005200ac0888141155a06144b788fb219943460af90d081bb008c004800b032e02940518029004e00ac088815f02822ab40c2898901a61c9c4c190cf0f3601ec4c6836712de25f4869897f0c3a03744ca50db89fa11d42e5849321b3223486bc8df10f1224e3d588930b95433e19d90cf130d435629b85c2a1a7057c01380230012002c0cb80a5014600a4015811102822ab40c2896f21a323ec02d8006a19f0c8c1a08349130a266c84ac77d20911c9e0af8027004600240058197014a028c014802b02220504556818512de425418c819b131225f447d80c7131e43244bf881f06fa096c4ca8727104643344c548238ade18fc41150cd80ba001a865c5cf08951c9e013802b005225f44b7831903360df4126825b0012002c47d8989018e43244bf82fd0616261c4cc858d05021d8c3af862f0e4e1a2240fc7870f121e2c4cc8997132a15c418586a90a0e18f424b821310f6231c40f50c98632094c0d78067216e430630b83a4a12b057c01380230012002c0cb80a5014600a4015811102822ab40c2896f02ae4252432c5750c82208e1098413104622544325095832e028c013815f0282008c004800b014a00a40158111155a06144c1909512de066c4c4897d01a60df4129825b049a25fc4ca879b00f6263406ec0dd0336056486040dd8f060c0c000858f0b6616b44cd8991066a432406e87cb0f261f7c100811aa1930adc36f90c786ba234c862c831218723ac47450c188c617a485cc519019d425600480010ef61e143c38789133626644cb83070d560b0413888270f4a20cc1ae832b0662046c06e87df211323443e54aef8ef61e143c38789133626644cb833512f30c1c16089738d5641ca0c2c0230012002c0cb80a5014600a4013802b0222057c0a08aad01a601cc0cc8185030e0d0c1a3834b21120c8c2e785d10b6216d44b98aef212a1df48248979218242e44cf807b135543064e1807b13f142e61b18023217242fe0ea81fea17b1b5436f8a16a1773d6c2998f52a173031c01181b3214221d41f350a186fe426e83e805d0749412617d82b706ba4124136509593a601ec5084aef937e01ec4f14979937a01ec4ec497392e601ec4bc4aad81a601cc0ce908b09f6173c2f0851d0a42148c28b818715422ba45738aed145a1e040608ac30d5a0b0437f84c70ade15c45718aef06420df41918067155a0c0c839c27106ba412641388df1065131e3c0849710f21e9444688c30b96131c38046ff84a60934556879b060609c441387a51066089c1ae414182be044406980270052028c0cb80730012050438986ff056a0d841b49093212a25f416882cb1306261482482f720e542561b4836105ae428417b8a9e922f11ec431c12110e21f8645e87e08dff008c01380d3212a057c01580090016065c052802902821bfc4c4897d122e42c430f827d0e2604fc0658863132e0b944c38339067e26144cd86ef0daa3cf2431c36706be12b425888630ebe0c344cc49178046009c84a813f0192426c1878916a1371c4c088909aa16f338466f837ca1370bdc48bc2e5130d1bfe389813f01a6422c27d85d70bc2147429085230a2e426c068891715d22b9c576835f0ae61e0413e90b5216e1a9c24b88790f4a223446185cb098e1bfa85bc75f1e761aa457750b58bee0e8a431c4ad073212c44c5857702961fbc3d48863082618e43b189990c7642ce30e89948cdf18bc33750b1827e0322857c2f10546099a856c61f132d42ae317866aa13704fc069908b213613ec28e85210a46145c5568ae915ce2bb418485730f02052c3f587ed0f4a1e9c446887b20d2124a824c305209133f667e8cff06f942a60ce908b0bc20df2853c14b04e21fb44638828a12b04440398199212a0612852c05f000d42560889089022e4252851c2d10191428617f82b505a60b5c1668a9b153a4126192904904d9427e317909d8be617c284dc19d2116178428e852101a22a8484cc31704a60df284bc5ff0c0a10a284ac36500e6061c1a385cf0b5616d484589cd00f6282a849c1990309424631785f0a1130d940398187067a0d1c2e785b5211627cc03d89c0a0e72a7c16b8986a0e31fc41ae87ab107141ae2c48762967f26d48478b3ea0b31dcc34449818702001a0e6c0c9039a03423cdcab9211e2602359c37f0d6512ee3f188a1102d05060a0813f02be009c000906b097601ec83944bb804e028400084bb051603743e587931026215c82c820d040d12ee050826705ba04843f1879b102e216c82c82dd0975416682c8070a0d7002c004906b211200140269070a11341ac005800920fa41bc79a506b8282057c013800120d60a2c06e87cb0f261f7c090904f85ba080e13e8264839b)) (q (ReplayFast.packedGroup 6 0x423c4be80d3211e208437e804b120a032a410c46306ca0d9c1a089a301b626bc28985ad076a17a41f3844b0bee12b481746fd81a6423c4b880c9121a269417f81430fd61fbc3d287a91066223441080d3211e25c4064890d134a0bfc23180cb120a0134591824b105a017c58d84b113521dec3c48cc90aee0d744d986fd0b952c8e4ce807104260e642c1863908512c6e0268463049620b418b805f163e0df425289a9089632ec6168577076a41a44d7490d861e032c13e8c9f19423b3c1be8399049601c2482c51908c6260403583f787320f9a143c02b004e243414383f7120a25de025800687ef25dc143890d0246034c01580270046012c1fb4ab98b4e17a21fbc073026a04dc19d83f7138f2ae44e34aa386fe118c2d38aa3079617a41fa8519074925de4bb8287121a028400580091636032a590c5a50bd12c7e2e985d506f90fde2d384631302112c1c183f7163b185c2f84b1b809629340358253035e0c5c1cc90b695cb169c231836706ca15f41fa85e907aa112a55cc07b00f21e6a551c57b0afa0e9252ac4691302169c500c3f508951f7e1a4833b06821f7a4e3c98d00ee271a4ddc83306b920b66558ecf19522952143c90d0246037401580270146065c004828706460d7c1b389bb131201dc4e1834906760d0441687de93f3110c2f449bb921a25dc14380dd0016002401180cb13760cec4efc34104cd26ee05089bb04fa3b3a4ddc363073201c40d781ff054642fa4bbc90d019123a606d89e2850f243409180dd0056009c051819700e60024143898912ee01dc0b5816d00f2270c4fc80c911d226ec0d78ca1154523a6126830902861fa43f587af0f4a23a4419823703961a144ef8a010efa234c147835c850f243406e800b00120a1c06443cb88c60f2c2f4428781420a1c06549bf930a01dc4df4287850e2ae4650428795460a1c0384ab9995606bc1cc8070850f0e647678ca9050e07d41be4aa3835e327c84c4a5584320df2486c12301ba034c015807300160024011908b0b9e177c28e85210a2e243452a8ae515722a8c0034ae5952e0cec025813494ab21ec13e80d0921b008c069908b0a3a17840ce812301ba00ac050800b001229544864ab987020e0c225490da116148428e85e1033a02840398ab901a2243454b4aa3800a014c5514ab9a116145c290851d0bc2177c2e7819d01a242640348005009a2a8e1dd844a94ab29540684a97952e01ec03c8ab8952f2b9403b8b7890f73b3c1bf887a921b42641268069000a422c290851d21520a1c43dd0b51d9d049e1bf83a282470374069802b004e00a405180a5032e01cc005800900460664093890d056a0d84849818d0b1e16ac2d885b710f604940918a97136e26c44d789a50efa0cac38d8aa3059e0b244d989a10da60bec58cc769154b43141ae4aa3936e1df44d78793135a268c1ab80c713412a5e0cb82d105961f7c00385d10b9e0dfc1c083e690f7034c039819906c206342db85b10b5617342c7837506d2065c8518971136e26c44d7877d0ada1e4c0a289ad0fd21fac3d787a5110a22342e590690a0214ec4d987130e2a21ec4da4a7b825e001a486c90d06860cf413349fb91d21ebc451869883673bdc76d81b3214127c60a885e8905b25dc50089f113be1df417f81430fd21fac3d787a5105a20cc1ae82bb13fa0b9c389871b0e2e27ec4ff86bb0afe1d7a3efc7df14010f2e1e5844a94ef112c52ec6350d1124360698073212605340698073033206342db85b10b56174c2e6858f024e03740138029014a065c005890d14ba25c44db89b1135e1df42b68793028a26b43f487eb0f5e1e94442888d0b9641a4280853b13661c4c38d87150d7a26944da830f0ebd2976069890d014201cc8498199031a174c52ad099149b012c0344a1f8efa1e0450f4a478f5a225a486c127019121ee35c875e8fbf1df40a0c9df13ae0d5c4f8412783320374069802b0052028c052819700e6002c0048023024e0ad41b0837105a60b5c16682db212606342d585b10b6a16dc3ef8141024a030c43d890d06ae2c9c5928793164524365978b310f262cb243dcb1f16361e4c58e41418052037403980090282208e0e982368fbf1df43c08b448f971e9c4624493828a09b62e587eb11be22320a0c1970282124c18281430fda1e9c414826c8927291c03d8a4082832c4c03d8b18824f0664069908b09f6173c2eb85e10a3a14842918517030e0634191833d06860d1c1a58493024e03043e587df02821df43c08be48283208c2b38141172241245d14823972641245d247df97be2e3c5d0878120911f2e5e0878117762ef45df87938ace0502249c32309262cac59e8b21148a0bfc3c082bb0e5b41c40a1449381a2124c52a890d14ba29dc53d8a630db21cb40d7820114991cb685a86f31e79124e1b1835f0e5a050c3f587ed0fde1e943d387a9111a21ec41090bf035e0a243c985730926125c3ef87cb042618e4100876317021aa45c147cb96ae1f2c5ac47df977a2f043e5c78120d11e4e5aa8bbb04022dea396c36306be0d4c17f830d06122eec5de8bc117862d442b984c7035e1a9c0ff90af0ebd0a4e2b285810b0e264c4c781418b22436a06ec197014a028c014802702be050406e807301a604441b09093052625f4393c2d10e030b2c1314357864a4122149c2b50016002400082d305ae) (ReplayFast.packedGroup 6 0xdf43bd87870f1227fc4bc89fc82831f7c1268313064227fc3bf858f028106160118009001602940518029004e00ac0918287025a066c06e80d3032e061418c82b702d605b40d984fb0b9e175c2f085130a3e1464198824d06fa0d2419d83410de61db41cd890713ce286c4fa90bd12020c8c50a439b86920d043798a1f01b60e6c48189ef13d61b4c191433180ee034c0cb89c711fe272c4e789c90f021e4c28089cc836701e40b6816b01a6065c03983310daa1dec3c38789018e06cc3cb8a0d141e281c36fc5070dbd06ce37f87890f0a1bcc0d989e7143642f449441b38f121e1406d89ef13d61b4c0d9476d93ca036c50946d5849a0c640cd80d306fa0d2419d83410c3e287c3b68797142227cc4f18a0d0daa031c50385071202282c2c085a50bd211a44108a028edb0c640cd824d06fa0d2419d83410c3e287c3b684630526031c1cd89e7142e286c4fa8a13142a141c85e89008737036c4f2879313d10cc60b6807701a6065c03989c711fe0e6c4e580c7139213f4198877b0f0e1e244e889cf0dbf1aa42b883578b96436424b433188c60a4c4e687930f02187c4e742b78632066c0cb807311f60d5c12686ff130a0adc2e785d70bc2144c28f851906fa26444cb898f06921e0436c87930de6264c191c14d065a3bdc181c04d20f90ade37f8985064626343cb89910c3e265c36c8303056e2642191c6ff130a0c8c3bd87850f121e2c4cd8997132a167c19886d513f6234a191c6ff130a093418c819b06fa0c8c1a4833b1336261c2cf86df0c3e265c36a80c7131e141c47489011326160459049018efa159c38d879b8b961e6c3b446df8632066c126837d0692266c37f898513221b7c30f86f3018e06ce0a681b291d3167c3be8469131620862b7881f8b96234c3cdd0c311150d5e47d819700e6271c1ab85cf0bae144c28f85191322265c4c787810f26264c280c00702560fe4196435788c623ec1cd89910c3e265c3c080c7131e1e4c4c9829306ce207c864897e86071e143798928856f265c3c084630526264c3c980c7131d0a4e0cd890c830b008c004800b014a028c01480270056048c143812d01ba065c039829302d605b403c83030a0213ec2f085130a3e14643cd876d0dfe09340cd88e913ce285c50982b70f021ab41ab818513ea0be441048e9849a066c06d89eb13ca1e0416089050d5a1e4c1be84c713d215bc57289e08edb282437f88e88a03093406989010eda118c30f87970dfe14023cbc5ad076a1e5c4b8c38509e114060cd850113ce285c3c0835713ea0c4c19d837d0f0a1bcc50d86d51251140606d89eb120a14043c289ef0de61b4c494c14d19a114060cd837d06920cec4f789dd0da614044f4890d8b022ae2482c2c10f020be4190835d13da20cc35587a5104e09c23b6c24d03361bfc4f182b7120a187c506878106ae27cc189837d0f0e1db4507490586920cec508909513e52406480879713b11e6e4ed80db13aa1bfe1a086fe8f2f185c34185f0860701dc069819700e6271c4de830309f6144c28f85191396273c4e4878105821ab43c984c7139a15bc4e2856580ba2952181c46300ee23fc0b6816b032e01cc30f89cf0f020b041cd89cb01b626fc2b283030f0e27443b6c30712e50c0e0cd83030bd115962c08587139a1e4c4e4430385821e042d385b3139a274c36985011382208c129830313711406160878112090e6e23185ad076a159422587850f162972149c0230012002c05280a30052009c0158123050e04b406e819700e6260c1498221049a433c37f8985215a0a1c0cd8123004e028c0cb800900021e0416083570736261c04683130f720df43cb87870f9a266406f83070d5614040c246ff849a163e0e5823687370b043c0819b06ae261c189837d0f0a1e1c4cd899906621b541838aa50ed90a4e0698197138e1e6c85c819b13062bbc30f89970f02118c47d856513220e6c2c782930bd1163e16087810b1e169c2d9899313361b4c19a86ff1046261c482c2fb0e362c62411c19b06260ce41be46ff866a0b043c0825312fe0c0e18190c68acb118c0cd85ad076a17a41f385870b1643021cdc98303362bbc30f89970f020b0423189910a020e6c4c786ad098e1e4c2b28ab913250e6e4cb898513221b64231819b0b0e17a42d986f3029a3b6c77b907d0736016c0de412d81a6065c845908f0182030c27d85cf0bae148c28b812d00ee1bfc126826506260cec85446ff832e2a5c5bd8b7d12522dbc5c086ad05821e0426387930ade2dfc5bb849387ea0534196c4830ab504b6069908b0a2e148c06180c1211e04fc5748ae7155a2b0c57686ad029e0b043c086ff0f2642a45758323025a2b3c17d9072850f0a1c1b88361056a048c06e80270052028c0cb807309260cb44be897100ee05ac03c899f135620b4396830513420b24411482d8efa1a144db432d856a01cc16982cd05b60cb41b8836110451bf62fc81ba865b065c196807702d62c4c52086fd16290cb65118a9b15522a7454c83050f020cb439646fd860a1e043964493850e0b5c851428782460374069802b004e00a4052819700460a1c37e89a715422914845816d09f614742918b37167a15cc3c084928dfb0a1c09180dd01a6009c01480a3014a065c050807300160024011908f12fa01dc0b5816d00f2267c37e89aa90430cec1be46fd81a6))) (q (q (ReplayFast.packedGroup 6 0x20b636f81a88f2f1e243c28bf90f0e2fec35586a9172a2fb406380c514fe28140c98579061a052c28782c701fe1b4e3f588df0fa91a562f983f88ce31ea4454466d8ce217ac336462b86f20dbc10f44138be618820b7c7850f162ed42098ba708b61e245db8787177218ac5a7863d0ef6090c34d88a90f52224441b88a70f4e1f5c45287a50fd6211c3698d5f0d562e2c3cb89ef058e065434a850b018e03ec0b78a608c571e143c48bb708261b4c3c38bb906f20dbc41686ab1716087c3c58789036a06bc31548738f5a203a416c7850f2e27bc423878b176a1b4c3c38bb91abe18ec5d4882d0f0a1e5c4f78413174e00bc03289628f2f1a543c28789176e21e443980c501862e2c53082c10f2d21ce34a87850f122edc3c38873177121e642386950f0a1e2c5da8789176e1b4c3c38bb9169e18f46af88738d5603145c548478f161e242098846905b1e143c58bb50f122edc2098ba70a16116c3bd82c70e0a23143d38797032a1f04530806112c6092405747978f0a1e2c5da8789176e104c5d3850b0f0e2ee43bd8797105a18ec4b1806517511a563c28413126242d43c3878517722eb43c58bb508262e9c36989310bca176c34a88731751211e2fa86208d2b18ec1c48d328a0f18041d244138bca1a540118847070e1e143c58bb50a0e2ea422b8787177218ec2ba89310ef60dec1bc841310c21e94452869b0492258c80380be908f1a5401185e10bca0f9c47487850f162ed43c38bb90a0e2ea431d869500461b4c2f2837b06f2012c024802b198a02fc63d8acd12c6057c03c8c9517560ed407a45078da61e1449885e50bb621ec3c28789176e211c59482c50da61e1c5dc89310ef617942ed8bad0d52141c2b8870511861e9443c8497070e21ca423c8470da623746af861711f61e243c386c491fb002c1c948fb8da617942ed839908520134474c7851262001a46ec6d30f0a1e245db8787177224c42f285db0d522eb443dc39910e710a4432c04d000d20b63c3878517720c342bc878b176a117c12481970f122edc3bd837b0e0a230c46287a50f4e1fac3e0888f029202ac2e5811102ce01cc0158acc82df034c3c3878517721dec2e9837b06ce15e418685cb02920d740b7811103122b3234ac7850f162ed43c38bb90d2a18f431d8b4f17520194033896314c2065c1248579061a20b43df87a50fd6052a423c7850f162ed43c38bb90c762ea431e8b4f12624292416c06512c620860cb88208d2b1b4c3c28789176e1e2c5da878717721dec62b88470d2a229c3d388c510ca20b45d686a90a0e1c12416c7850f122edc3698c5710ca0f5c3c58bb5108e1a5445387a710163524416850f13de00f4594860b03bd219616282c7165200f44f7482d8da6315c3c2878b176a211c34a88a70f4e23143eb8c310f122edc3c38bb90ef61c1438186ab105a2e2c07e80c513dd1a563c2878b176a1dec34a4847848e0924594803b12c520b606986cf0da61e142f085d307ae352427b84c9175d208622f80ae8da717cc36947df832615e418687ab8ea223943d587f102951f76124845f0d351e5e18685790e0a1d44461879391be237224ac6a90a0e15c4382849521ae230a3b6c00d072e1bce424880103591b7e3ff86d59112211a369c62d0f0a24c42f8465f8f5a1f722b7c5790295159631987388a030bd413344c78c062e12249c04f02790fe63c587870c5a199a1fbc47d0797000c43988a10f310e6e3c5878520b50cc617a8134865b1e243c286ec86474014438431d89ca21d215ac04f000d0a1e298847a83671e142d985e8825f0cf4097818a829f094c0d781fe8283050418082fd14a10506525830b14e504b61ae87030f9620d2095c46907ed048e136814a814b174c3c28a768147118c003898106fe0f9a015c3670ba6062a014c02b004e00a4052819700e6002c0118123050e028c15a837501ba1c9c4be89a700ee01e44cf89ab105a04ac4d681b309f6144c28f89af1366036c3c989a313620b244d086ad098e15bc2b289a88257118c1ba819b0b0e14642f485ad135e036c4d1837106c20a6411b41298252001a06ec2cd05a6098a051c28702460374069802b004e00a405180a5032e0284039800b0012008c096814112fa269c03b816b02da01e44cf89ab029e04ac3bd87870f122cfc4d980c70dbe26b2095c31911fa066c41680c7135a06cc2e785d70a2626bc06d8793134626c41a0837d049604ac19683f907ea01b217cc5f90371053e06989a1029e1dec3c38789167e25e44d9414f9342269c23188fd033620b40a789ad036613ec2e785d70a26147c4d789b30f260b0435689b1098e15c42b789b513520fd41e584290d060ade32f85f0836726b423188fd052606cc4d88793135d053e4d38519029d06ce231819b0b5a0ed42f483e70b1606162fb83a4829f269c231819b01a6161c2f485ad135e036c4d18341029e0df412581b7029a3b3c2528ed509860f34768414f934e0be418e8321036e267459f886513520e640a78ece8283034c0cb908b211e030406184fb0b9e175c29185171542249458b8b37167a2ce403c86ad0f020b043c98b35098e2cec2b78493166504b6143812301ba00ac0138029014602940cb807300160024011812d030a262403b816b138606cc0a0412b8256001a0d9c0c7029a09f443d4141849a066c4eb87df0282) (ReplayFast.packedGroup 6 0xdc3c38c250f12308c0158b9b0d56251400390b11526016c02e8b690cda0c2c054806081871e243c282ab0ddd00ae01587850f121e2c6118037143a0b1c2878787184a25142f285db10f20a043eb8007009601340b88c0f018e030c54985f30bee0c3431584291012008c13841718f0e1e143c58c250f12308c3bd85db0ba61aa424a8cc91aaa11cc299855b1839030e3c4878b005618840b680c3079a1e142f2837906f625141408007009202fc4b587d70d922c346118037143a0b1c28781950f0e30943bd85e10bb6031c2598a93061a23a43f587a50faa03ec06b8c15076a11fc5fe8c1d08a60522061c7850f1617941bc837b128a0a040038049017e25ac02687d70d922c343c48c23006e287428781950f0e30943bd85d30186112c5fe85a100f2172c63f888d0d521e940b88c0e901b1f64455880c9013065441447d78f0e1e143c58c250af215c454980c7181d1f1e1ae80fd106a1ebe46387d68d9308fc3c2878b128a001a14bc83506b908fe1bd80490f8d00ae3c2878b128a001c3c587870f0a0dec1bc83670092012c14b823700562e1c586807712d6016402b80610cda15bc11f8d18852f1e1c3c2878b184a176c2e9836f06ce0124025804d18d6024c17b855f190a2f6438c8c1c84db17dc310423f8f161e141bc836700e6089411b8b86814b1e2c3c285e5014a1a320eec19501fe02bc0d1c7d7118e1f020b8c0c70fd623a4549416f8bf21882061c7850f1617941bc837b017e25ac2f085d308a6117422c8bfd17c60184225841907cd00de01b878b0f0a25140038049009601340618a9302e20c2c0b741718f0e1e143c58c250f12308c35486ab181e03145cd416f8f0e1e143c58c25061a15e41bd802b161a034c3c48c230ef6176c2e98cc918fe04540b28c1d0abe1c4c049874d1a36236c15487af02de20ac15d8296806f0de41ba836f06ce00dc85440c38f0e1e143c58c250f12030c61140378f161e144a2800706f61e1c3c2878b184a1e2461185d306ce01240c68b0d006e2a4c061c0c30d92017402d8c0f00c219b45b486a9015319046af40378322012401187870f0a1e2c612878918461dec1bc83670af20c3447487eb0f4a202441980a916d200dc5a182c5047e0d74199832f06522e1c0b78bd9046e06fc12f81dd03462e6a01bc7850f121e2c611803d006e2f8c4b5824102e102a63c387850f1630942bc819111d21fac3d2884f0f7e013402480230f12308c2f285d300ae017c4b5806108b202bc054824500f22d0c5fe803d08962f8c1d3850b078d05c63c587850f0e30942bc845d0ef6142c0c9888d0b96167460a88330f7e0c342f08375015e02ac011802f02e228741ae908b057603a40b74149832604542cb826d029124364658907912a1f6a482c62d0cd1240e028800692031e2c3c282330d1123fe316868691f703a484548e9861a052a209c78b0f12104a46ec5cb118b1f5c463888e8f531ea43e148c391d61fca45dc62d0d11229e1bf85fd074920a607f86d30295209e46888ba903b015402047ad8f121e143d6430b8bea0c2a3e3c04b00551eb627686ec8f4f182c6a44599820203c2137c37f04dd15be3c587870f0a15bc2cc8c2486171e243c3830a8dbf1b7c1ca47978bea1e243c386c68e93180c0dd46c98f121e1c06180c10d911b663c487870f0a309c36c8c188b3318fc5b6456f8f161e1431d864116d1141e3c587890bca17841f3862084df12c4283416b8d560c1c1378705104e237c46140618f0a1e1c5fd80610d2a1e2c5fa816b0c7a18ac5af416b8d2a1e243c3816b00461e5c6af85f506170a0436342f987c20e82109c397036b1b7c0d5416d8f161e240f9862282d7018434a8785126a0dec0b6816b0552001c315804b009209c401580ed0182098a0b5c785126a401c0b5416d8d2a315c0308cf50f0a0de41ba81b482d71e2c3c28bf50bca0de41bd80bf12ce09243bd845f0d3622a43d48891106e229c3d388c50d2a31ec618878917f21e1c5fd85d306ea0dbc1b38c95215206345028af70a1e0b1c0b6816b0e0a172c3a4835c836b07fc68c81d9168106c63d687c680c3018417c81b100c21e243c581b483631bf4030c1a10f0a1e243c38bfb0f162fd43bd806117ba116c1098b5f03621882109c2430c7a0c2c109869b0b322072030c1a10f0a1e1c5fd878b17ea0184011803b12ce065c124845f015e1efc3d2881d0ade2e540d78b5f0c7a0c2c109456f8f0a018401e8a050076259c3c48bf90f0e2fec35588dc80c31e143c48bf90f0e2fec03086ab0d522e545f681af018e09c62f2837b06f201c40378049017d01860d087890f0a2fe43c38bfb0bca0dec1bc827112ce02fc024806114fe01bc2bc830d035e2e541608193214d018634a87850f0e2fec3c58bf500c22d7c31e90531abd09c634a87850f0e2fec3c58bf504e206bc5af863d0512357a138c78b0f0a2fd422f8249032e06843c48bf90f0e2fec3bd8b95060e0b0446e8a0504e2209c41487a50f4e1efc41987ed01560d74474856f14fd23a603987890f0e1e141bd814d018600ac3648af702ca332246ec7890f0a2fe428782c10f0e2fec183878b17ea117c124819703421dec2e9837b06ce09c441387a50f7e1f5441980ab01f60d7403980d302d6063457b487b8a1e03fa43cc5f90f161e240f48622836b06d431148478726)) (q (ReplayFast.packedGroup 6 0x2352407c36f06ce024c17b480d8f161e1c0158c1b0e2e2f42404c53707e51f6e21588288f731c8c29c847c8f6b05ec07a477b90361c8c41788d88db31c5c38a903a813f05ec04f46bf8e361c6401c469b8f0e01845e3871517891a662048caa8cdb01e403d8aba8b8b2fc45f7863d16b516760af80170b1f0234001901d0f7115be35f85f08a17042406744cf854a099c19e80ec878f0c843b0437b88c22802185c4690afa17a217cc7830d31039e0ce80e703190b163c382d50d761c4215dc30d0e9d09b62fb82f88487144c2d684630bd108fe316868e83c317742e6833d14f606220a5c1970aee052a0b7c1930612052a0a1c003207e046a087c385094e121201ec2c70a1e172c46280fa807300e4024894480771e2c3c483cd04d900e60a187870f0a0dec2f28379007225b405f802307ae00f201cc03b007230a4015877b12e618e43e189630fb9018e416839480771e1c3c2894706f6174c1b3803b12ee062a01dc14300760f5c1bd87850f0e17941bc80bf12da0d9c5888077171208dc3c38785162200ec0a185e506f20dec1eb80bf12da01e45ff83b506ea1784031810f055203d2031c7870f0a1e246138a210a1e0b1c0a1803b07ae00ac2f2837906f602fc4b6845f0492065c3bd816f01a6018c07d416f8f0a1e1c2f2837906f6050c01d83d7017e25b42e9837506ce0634588807700f22e245ff83b518320cb406b88e918722ee401682b303962d1a031c9350fb500ee01d803d8f121e2c0a186210be61e1c3c28947077618a40158be708b6309c28583a7078e214445587d910a62254456883911960c2c1bd85e10ba60dd41b3803d031a2c440c8806309c605bc62d810f18ba288437d80fe82df1e1c3c285d306ce0dec0c68b11032200e43c48c27128e00ac3bd837503e6001c31582b316da2ee412182bb065e1a6c1ae856f06122fec02e8a9480c71e1c3c28789184e00ac3bd85e10ba613cc367870306b21a6201ec7890f16050c31085f70f0e1e144a383bb061617842ed84e5007a12cc08080cb103a001a01dc7870f0a2f9c0a18789184e251c015878b06f617942f0837906ea008c05f896d032e09240178a21021e0eec31084e501ce03a42f585f316222ee415d832f00561e1c3c2845b0072251c2ed85d306de0d9c4bb80070c5601345b6855b0e6a201417b82fd17b500e60b7806301ee00ec0a1830b0f0e1e143c48c270f160efc43c85f9079a188c0eb803918fe31ac6378013001600d43da882f10920e54356827d173900e643c87870f0a251c00385e506f20dec01c80bf12da0d9c11f896b1621018e3c3878514421e143c385e506f20dec01c80bf12da065c03180d30f12309c28782c701f61f6c44a88ad0056117c124880880c700ec3c287870bca0de41bd8039017e25b40cb8143074e17842e9837506ce043c0c68a21162200bc0168be7168e018c1da8bff12ce01e463080d50b1e2ee2031c7870f0a1e24613850f058e0dd41b38c1901ae167407d87d311d621fc26786cf0db22ee443c82b2807700e40a187870f0a1e24613837b0bc20dd4031810f1442143c163803a80c721e403183cd02dd018e01e84e518820cb43048c5c807b31241858c5b0f0e1e142f085db18aa12cc2468c10807700ac3c287870bca0de41bd8039017e25b422f824903b900e60d087870f0a1e24613802302de25fc01e803b00722d1c51082c503c20654287880d01fd00f63c2878712da065c0b7806312fe008c0d08789184e00ac3bd8699115222bc455883d0fb2203c0f08b47007a2884163887a83c30b140f0416f8f161e240b74457846e02920a1c7870f0a251c0a1866d1621050e3c38785128e21943c387850b8a2a5401585e506f20dec22b80bf12da117c124878b0bb6174c2258bff0286044408a811318422f6c2af87330d0d1f1620c86a9809a01aa2e2c7870f0a251c3548b110b8a001a354c7870f0a251c336c23f000d17163c287870bca0de41bd8457017e25b4015878b0ba6013402d805d08962db43368bfb17fe18fc354445792fa25fc03187850f0e115c4b681970046171444a87c5015d20263bd86988b8b25f4031897f00561dec498445792fa008c3c387850f12309c01d8039168e288416287850f0e115c5fd8789184e143c4a3800700aa015c54a8b6d0aee260a22bc7870f0a251c02cc059000d01962b9880880c7008c3c387850f12309c01585c50b82117c22b896d17f600ec01c806500c62d1c5108b6d152a0b144c1c309101125fe01587870f0a091c1248b47007625b24bec7850f0e251c3c587890c5207cc00385e506f21e2c3c285d306ce01344bcc44b046e1a324b9cc670f0e1e143158b6d041e31ea4b5c077046e2e224b3c7850f161a324b1c8ad0fe722543e247c38492117c05541778bea17c20a1c19700f2168405587bd0f8623ac45587f30fde05dc1a68142928b1e1c3c28947000d24d644a8931915a1a623d5c5790f5524a61c083cf074123a63c387850db223a460c492589121b123f8c8950fe123a606c8c988faf1f5c5488a75023228fa3ebc7d715c204545eb484f870217c2419c28104c920ae1c090029053088434647eb8bf619a23ebc11702262c223eac2e504111e963c587850d0d1b260c980ff0da6051a354c07918f50e8e30283a282e30c342bc80a98326052a01bc1950af223a2015c78b0f0a) (q (ReplayFast.packedGroup 6 0x1b3c5038cdd19b6288410689eb07720eec4c7842b0872110c2238ecd009627d4791840907de216c0a6902700de286c21488c7026e160c17980e7019527d62fb88a9074214442c185e893d711cc1df83d507ae0f346ce89f51e4623f421584091086211443a8859204e0fc445885251d9a012c0a6813713d606040bd84f2944327bc5038633142a3c8c204883b108621c450b83b908560fbc42a885f05221e8c50d887a943f189431082d9143b14543884a1b8a4a11f250bc3bf07ae23f46ce4a158c662802508c8a9074212242008479107621c2503c20f070218cc5008a110772263c2158a07202e102450a4a078c661c4c5038a1592ee3b7a508c3810c6617c41078a01077e0f5c30789ed13f636bc50882dd05ea082476f8819205222c2508c20f1416003c713844704ca1a2c1348221141f06b4506d02d040d282e107823c941305340654a07841e1024006883b07de27ec3fd884310aa06b40d4839705220bec246848b0c8e192441a8a058e9a1e4c4524a03829a04da4fdc40913f527be26086330dae27bc792820f14023da4204800d10761fec42181ad135209a442f89bd937a0992500c37f20bd27fe7b489fd881200344fdc39313e720ec42149ef896a18cc1c083bb10ea0efc1eb83cd085617c42fa89f5041e27b44f989ef103209a436a885d11aa0fcc4d485331dbd27d66ce8f23081223f480983ee93e7083c10482dd13da22d44f7c1ad0ffe1ff436a885d112e0fcc4d484750d6a3dc24f6c00d001236ba4f5cd9d1e463854005800f11fa27a641f800293cf0b7482b49e584d2278e16e826093c3083c0d649dd844a081a4edc0b100852766080804490f7082432482dd10f5275e0f381b693ab0bb43aa49d381c21f3c3cc49d1801e1e724e7c7a110be0fba4e6c17b012d272e1be89c985d609924e1c67105f10bb617689c28eab18cc39e873b0ee61d541be49c78c0a06f24e2c46d017d270e179837c9383148c06749bf8ee21a1a4dec7a313730b7410449b788460e924dac22d03a126ce1a1818c91fb102447e49b19afa002c74049af850223524d6c4c1098a3a0a4d5c009035126a6204800d072e11d41f849a783ae069a4d2c533128a259c4d1c8b113430fcc4cfc4b5133b10ac43a498f8a660ee41dd842b096a23461f9907711611e3e29988d08e7310244c7896c847b1e5400190050fee064610481ad05ba22d20b5c0090002083c437887110da4224413900510b222443fb8209040e1e3c16e8221064e07540e887390516075c3b280e301c2069c3718191057e143c07f82fb02d61ebc322823d052d2516438886d200a1fdc4a2499b877221c4215885907e5265e008879c932b08cc0e84991881225b4006898f907610ac42183b9077e0e4a4c6c447077120ee80288591122081c1f78647044220ea4bfc1d503a608840eb897e931308841034985841608840ea4983877e10ac1dc497f902a081a414c68b0d0e08843b282070dc620a440b497d855207524b9c2a904cd25b61078409001a259c1f7496b90862244324496790aa217c3fb87a3128b06a449ac20703ae08840e84931809641f2475c48d08f123a608080ca91bf224c47844938e7e1a44321409f813e124c11082dd0415236621583ee91ab0bd413248d1a0f222c2467c47920560e5a463c04b029a04ea462c38112ed1ce63198739117f1a3c29288bd88560fca45ac26904c922c6299847c9143039409c489b90ba0fca44cc14d01a1225634b81938ce22232091c19302451cb60c9872c807b065401e47ab83261eaa0b5c77f02d505262b6814880cb142403244958efe1252444c19311310aee3bf82ba905f0b4484c47058f021c12381c7810e05051e0c98146828b064c0a247698efa1da23b5c77d0ed51d9e3be87668e971dfc3a540af832e02ba055c19701551a4e3c1869281ff065407f40fb832a03ea07cc19501f103f60ca80fc8e9b1dfc3a647518efe1d423a7c77f0e9d1a5e3c186968feb22543fa47a1905e1e823f3c82f0fcd1f4641787d08fcb22243f247b391121eca440c8c71101218646f8860910b23ac4424897914222d23f1c8a10fc5224645e889a8f6323443d8488f919e22c22e5c8970b95223644885ca9117223c2e54839911a172a41bc88b0b950d7641c835c8f1b20dc1ae40038f1a000a3d0c7a100051e463c8800291570dfc8034173832205ca0bac19102e902b60cb80ac82f306440bc40e78b62039a1bdc5a706f50f1e3c383c68f87065c3e147dd8f061f720c2c37f030904ae28c812a825f0664097414f85a2053a454c37f216921fe3c3906a817f067c05f43a186fe0e821fdc38307f506360cc818c831306640c4439f86fe0e7a1d2c37f0749120e1c2848289030e1424048358f0640021ddc38107750ee61c083b8890b0e142424487870a121a1ffc38307fd0ff61c183fc8ec71e1c3b147118f121c420c3c199030d062e0cc818a8ef31e143bc47618f0e1d823afc7870ebd1d763c3875c8eb71e1c3ad426d86fe09b2405c1df06ba20d4463880a90f71cfc39d483b8d2210ac345483186ba172c523883a85cf0d7417390651061214e418835c907b0d7441e883a90a30124058806c8e7318cc39c873f0c8a1a44344449382f6124a04fc04f013d141e0b68506904b23ac41247998f32000a416c60b1a9d1eee44487ba9053228445f481b9142) (ReplayFast.packedGroup 6 0x3674424800b00221e824f5ccdb19ba215441f8a1707720eec21c844309a229dc405caa10bd1116e04f8f2919b6337422d4499894a120c242839f09a20f2453b445b8bee0f3409383b9093a126421c89f88327027c10789eb0812003430386091572342c6838633107627ec3fd8843035a06a41cb8505078a2064408885d05220fbc1f88647089e164c2b3819310690f1628282bd0812083c104820705f60c9c22d823910aa202c1f783f1078a164c2b38830957300342048aad1572083c1038209001a102431989fb077e0ee41dd842b087213441f788550522116c43d818f185e29da55cc20f040e082400684091a2618cc22d89fb10aa260a556c8190daa21741c9898393060fba4f5c609013e27ac54d8aad0c0e3da2556c5f715530e148314a9d83fa1c4254dc6070c123de253bc5410a9617a24f9c49d090927ae4f5809f13e6134426e84e514ee206442e860915363a446808d05153a0ee4215843907e617a42928aa18942121254ec3d7142236ba54dc5f7079a0ee42159087074129de10786390412182416e84dd09a218cc54d83b908722a746808d0514ed2a7626e84d1007622a423f849d09461cec3b1836d0bd12a6e26e84d10c660ed41e883cd0f4a340453bc5e90a821cec502c585090927d61e683d71b8527ce3048f6d1a2a345c4f7c3cd077216b421c89f493d7083c04f88750776118c4ea83d507ae111c4f788190c12389c4f589d11b5d27be104820705ba18cc2218447096e18246808d050bd2150424085850e7512de7b682251c7505ae059806881cf07c40e8409f896e027c073878f02d6181c4f7809f01ce2a6439949ef9da218cc1c081771db212344d4c47910e221b442c883f07de260c1c74733a0f211f2370c9e9072512f63198176896f05ac50a84b7142a05ac04f80e70f1e231476740e7942a05ac20480e7096f181c799429f83e20a7c0e940e781ce0e040b58a150812027c23986cf0c6623147678533131e22c41ea887114ee21642f883f30c1e10ac34389ef10e9027e4d484bd098a12dc2608a1502d6039c37089ad013e14cc4a283f110be1e8c397c20b091708844be417393e60e5a04fced115263ccc6748ce5009605cc1f783f10856149423a809f1b4207cc0e881d304620a7c1be82ed02a604ea04fc00b072e210c42490050f42027c0078e1882e73b440258a9319d23394799863907d2217c3d181731b4207cc0e881d3044208c414f820706fa0bb4106815300de293409d80bb0a8e10a20b9c855107e21647688ce719c6002c47e8795072e0f14007848b106e20e470c88c310d205ec0a6897702e6051448446e181ce26a426284b5142a05ac43a83bb08560efc1eb83ef10aa20fc37086db153628142998a7712e60aa4399872f17652a6e25a887508560fbc42a883f07760f5c1df88c51d9e23f46c64a059d0223f46be49a981ce05ac50a84c108123ccc25a83bb098a3a043198a76928b0b744b9445187e641dc23d416b81ce083c50a89a90c0e05ac502894512ce114445884091dde11f454cc525152f0bd44634a93845a07b40e84a7585ba231a502c00d001234946948dbf03e607440e98221045a081c40c9029116211f423c8eef0a4a12240a688c701a20b24176416b81ce28544d4820f0d9e05ac53a896708a30fc4293820f12ce0fbc215897f05161c4c319883b0ff606a40d681d703a2088410388110522191c3248691048e1144183882905f21aac5024a75841e00340048a750f1e0e042398a7b1525269622184f282d710240738a151352083c367816b134a2a441c08a9715320ee422389771ce2381c00b823c95330e04319847307ae144c1da8a9309e61dc434782210466081c40c879d1422003c6f94a9787020eec1eb8a93118a39c454ac01104792a4e4bb8d9095230aa44bf49f1826e066c4f84a77870229da53fc1f307ae07440e983b90cfa0a7c388862882d7102410784730d9e002453a816b14f707cc1eb83b907760114221851709e505ae0048409070236044bb8d9102d622c253aca7514f607cc1eb81d301d2011253dc38112ee3644458887112e640144dc4a75870221d41dd842b07ae25dc6c888d18a6623424d4c4c5098229fc53a84b5041e18cc41d87fb108629ec4b381a91352075c75082a903a529ee0068a7b1d4129d625a820f10ea10ac4b68a7494ff102426284c1041e29d47508d251a5225cc15490af05d607540e9822d03e20df253dc001001236fc0f9810103a203bc01f82210466057405082071c6e02143ddc7bb103129d626284b5070221d41dd8443088e0f5c53a89a514f625dc7384a7b8c6629de15485f10c2e074a53ac4c5096a00246c0898112e60aa409780f494c30f844544a5d879611e252ac6470c8608443a6445b864e00343fb883f052206b40d483930c8e0bec15e823908b62012523c875077610ac1df8a45a0320fba520c7a3040d28fe163883094430f241dc4a1b879a0ee24d5c1d913552846004899681cf18240734a078fea0d724f7c77109e527561e683ba81cf27bc07389d513ff181c79249d5940e27fc10786330c0e34346848f690812003441d87fb108621c40d681a9072e22c413481d7091212347708f7d0bea1b2c312870f08fa1a8c29289d4940f17dc4ff820f0c6628424ffc633077e2854107860713fd27ae1eb83cd13d9039e4f7863907d2))))) (q (q (q (ReplayFast.packedGroup 6 0xfc44ec8489091a3df414481bb01a2099413181f703ea208a43dc6090c0e18cc5008f69081234246868221013e21ec1f783f10856149434586a30bf2231c17681f7050606ea43dc409013e215442d885f0522409c3d189d9091a21ec7be49d990aa20fc4fa83bf10b6409c0ed800b08f236c426281f913b23a4a43dc14d20a60a2410680d110f61224292847a93eb102447e838f1b6212340fc8f7d05121bf24a2c945013d27be1c783bf077626a625a89a8933b002c37049458bf220ee1c09062904f17e40fc83d70c491cbe23c8405877e12d41dd43c583d207420d3ca4110bd064e0058d9c82e7139418e83bb08c6294204fc09f03260f140b98a15070a18cc31c86cf0c0e33946748f3302ee10244138489080a27f474184870a4a0fc442a8859107e1cbc1c78da1077e07cc02280430216069a202c409080a206436a838f072e0efc00589ef1b41209e24284830a4a152c1f8885f10b21e8c20284f71d06145c3978513133a3682397c00b00221e52202c9450e5d076e2048396813f064c1e283850c6605cc31c86cf140205dc35789cb013e122441389ff13ea10241cb8aad1086216420283ef090e10ac26887a5077220ec110820b05ba1cec2c281db06da1d8a4fac6af0c6628044fa4a558442082a528c3bb090e0f5453b49ff801627d6250849b19be33840ed48278d5e30f461f84a10936076a371c011092b1e5437088591305027e3678193078a0e14319817713961abc5498a0102e618e41f48485090614942a084b509a210a44fa89ff0812002c1f88aad10ae2154413883f05220e4c1cb83bf0772111c05f809f041a12540cd8070892b111c215848309ca134424285410aae18cc39c81b30f16319c6448ca10d1208842ce409f832618cc0b9809f0412081c32482dd04421cfc39b81d50eca06cc14586e319ee1bec24a49ff99be338439c49f5987a30fc39cc4850906134453b4505a01606a20edca770bd2137424341a7817629da0b9c3c50326076c1c2863302ee17c42fb86390d9e181c2828739091205cc4fa81a713fb18cc23f851109ee17343b889fb8e7a1cd418a876293eb11c40048dbf13df07cc4ec4471841e2a420d3c1a7090d05ce1078409001a05ca0d3c6cf0c0e141410781a70a4a0fc41f98401081210ac24d83850c6617c42fb8d291a4a05dc53b86a108e21a2c05d8dbf001225fc4c88829839618a239cc6cf0c0e141410781a709060e1431985f10bee083c242852507e20fcc200840908561ce428b84d51d4220a46df899d83e60112414c00915291ce61c286330be217dc6948d250a9605dc53b84f70d4211c414f868b01761c446df8629001219160e5897e8a0b0e1431985f10bee083c1df86170c1e14140e881d31a4a34a4110820710221fdc39c84a1093620a424382430d0e1dc432248299a5234943198a7707c6118c6df868700121cc445a81ac8e73120c24285130a96191615484f683b71b3c0c983c5070a18cc0bb89cb0d5e17c42fb820f0c72069c39c840503b60ee41dd842b09a225b44f7800912fe264432281d703521fec802820905ba1cec132858510170c6c3b1464583a2161e33e862883b70f140c9820f070a18cc2f88177034e1b3c4e58739080a1abc54983bf0c2e14140e881d304420a2c10388110fee0a441ea83c5070a18cc2f885f703b627ba202c52508fe26741f941db841e00240d481db035a0f141c286330be2183c1ea81770bee18e424384b509ba0ed43d28829101609ac35586490c8a102c20282f9115a1fc405489f50b0e161454183eb151d27d62f4836d0336087c3b18a50901734d440549ef9892311453b848709ba12842f449cb87ae07cc1dc83bb03a2074c268867d0c52264616787108e73083c0d387391322083c00483850c6617c430b860f03a2088410388110fee06b41348633090a120c1da86870e62099239cc20f034e1ce44c8c3b908560fcc4b9c52509091ce635783850c6617c42fb83bf07aa14146248c4514ee1212357c43907a20ee20d3c85510be1fdc3d18209040e0b7411081d103ae22d40d34505841e27f21e2c193013e0f1404f85051e6e102431986cf0c0e3d0c39c83ef08560ee41eb86af1b4a20fc005883b0466387400780029077074430e868a8e73215442c883f107608cc70e86af12e61ce46d2497383e601140808a7a8e73002c39c483b90aa20fc42c81d103e6369400588fd077e0ee42238e1d0e73003c3ca46af877e0f5c4ff4505813e33c4679860713de3d0a1e2c6cf142a14143038633037e1ce41078d471a8a3e8c204800d13f620ec3fd8843035a06a41cb83c50d5e412a39cc6a70c66083c4c88739041e25fc5498d2f1a6225cc40887f7035a09a41518299139525ce1078209040e0b7411081d103ae07cc0d48dc30ffe25cc5088ea49323003400489f51b860eec53d84d914fd141650a86070c66083c0df87131322351c6a28fd11f4617d4204800d12da20ec4b389fb0ff6210c1f883bf089e06b40d483970b26075c1e285670a0a224c312881111ca1a441488a54932318cc107838102ee26447db49a5877226941dd49ef93de275250bc3cf0775064e304819293ff23f46d2445b823202320c9c45b032627fa22dc60908b527ae2fb83cd0741116e0c9809f1e52116c4f58f2293f327a41cb49eb881227ac1f7842b07720c741eb8a171cfe) (ReplayFast.packedGroup 6 0x240436c8c37085e313a480c3f90f161e1c3c281a716c22d945b1863b17651b66015850519d210bc6334505801225fa196c3f9173902963c28b4d0f0e2d2c1fc878b0d121a34319842b034e1b645a48d64805700e401580a51a8605b4629801510f233bc004878b0f12188c0eb83f91aa6083c282402b814a0fe46a980390f161e243c38785065a0744344868d03ae18cc6ac862110f200ec1df83b519de34b4376820f1aae211c80d802b0ff6401410486d10db61c5c60b4695807220ea196c3f91aa6029401c878b0f12188c43c803b039633bc696820f16d1029601c878b0f121e141bc83751a2202941108b5b0c12355c196901109da188c310803b07ae354464781d703fe0efc6968c53003a002c377828b0392131c4038d550daa2e92052c0a51a221e2c3c2868d088e1a52052cd1106f20d9c11b878b0f0a029434680390f161e243c286091aae2cec376469997aa044c54740398d3221943c285eb0072355c480878b0d0e111c344837906ce030c11b490190ca1a642f5878b0f0a1a1c2f285d31202112a01cc8650d321e143c385eb16aa1cdc6ac83f91aa61e241bc836f0bea17e46aa8cef043e1d0410780390da22daa5aac6990bd61e2c3c2868710ca2ee41fc88650d32354c5c087850f0e17ac39a852505ba1e2c34482210d0e10ac2f285d306f20d9c039844b046e082c40c85f71a5a17d42fc8b5519de155c006820f196e16744bf82a9191d2ee66398447120324045ad4b818bda24161b7836717011a6e2af84848d3321941fc85e50bb62eec2f587850f161a1c2158689044224142fc8699034e0fbc5bc885f0f46082c5e0869a8d3317e42f587850f161a1c215868904422414432869916f21afc1038bb910322f0466c885d07e614cc3598d5c8d331e142f5878b0d0e10ac344822116de17b41fc85f70d3225dc66246998f0a17ac3c5868708561a241108b6f10ca17b44bb869896df14dc172903a8d7f0fe45b78d648d370b7435f869a978321942f685db0ba625dc2af4bbd8bda25da5ddc5f708511a6e3c3806117e21c5c34d4bb986de0de41fc8605043e2e8a2e2c78b0f0e17125dbc409108d2ed615480ec97671b646b24baf87f2083c6af4bad8a6611ea5d5c00d07252ea63e5888a974f18ec0d34ba5891a0e521dec3bd07e12e8e025814d00dd2e863fb81ac973b35841078cfa973709a444c4b959122191a015c02b0c7600e25c9c7f720652e462f68006971f005c81b4b8b8f76023206ccad7158e03644c34b898e2a2b825c3c04d08320fea5c2c02f03b92e0e029906e970325dc17b48658bda21925bfc21f00d12df63a3883096f710044948b6e96f30fe41bc837506de0d9c6b2820f19f92dde367876896df35642048d3c8d331a6465b4b29896a11f23edcb290f161e1410387db07e52db60068396920b1e1c3c2890496a340e41f749058e6a1cdc29288bb85ba40ea209c1e703710fe61fc83bf08250fe63c5878707f217f431684250ccd1a563058d4287f31e2c3c487870bca17842f986230c42075c34a850707ce07e431683f90cd2100410688bb108e33743058ce89177141c694860b1a091a5634a84010f121e2c2f9862311762d440e588790c420f5c3c38b6d19c23124004890512fd2db63c4878b0be6188c5a888790c420f5c0eb878716da2416106890496db22ec1108847187e002c1038393107e2042423c00d108d2da6006897e96bf2114298902708f52d6e6a1860b1a212d66006901896af17ec2f841a7834e0fba5aac85d07e633bc6aa8d2d1aa2003459b4b5191761e2c3c2837906ce08dc31684470d0d2d3e31685f0968f20fc1ca4b25964a1a5a5a2c15f01192d0e37983928ef71dec1054b419036205a59fc2dd0e6d2cf625a88ea96770ed43104b37a0521b5459b4b39891a11da59bc48d072a101423b4b35a0620822599c85d07e12cbe3c98838965b1f744b187c29137226c40c4b2b8a6211f2594c6bf04112c9e2988732964b19c44774b2383ce0742590d00504152c6e318804d083a0fea45dc78b0f0a22ea58cc63107f52c5e030871507e1065e0cb888d11161ea43d780ad06b203fa58ac57b0abd2c4e1be829903e2074a586c34703152bde28c8511076d2bbe1df862495db004c6e64ae990b20fba573c3bf07752b962628478959b10241cb897387e212244b94ac3a07a082255cc489090507d60fa838520ce027a552c42900e107960f2829903a52a561c2897693df0e1415a49df8f321f8c08e49d9862e092c1be49a9801e1252405c73d0e6e15fc4054945997e32ec1be487b8c6608c482c41f58c0e07d213bd03d040d07de24686b683eb182450a887b013e17e4319863907d225140fa8a9303d221e411881d3037606e4164831706fa17742f3819b033e10a403580050be107d604f85f91a1a342454a81f703ea09dc1be82f113bd24ae25980ca90ff27bc421885907de10ac4d4887490f7027c1e285f90c6621ec31c89451a1a34244ec85f112562a540fa827703ee0df43b982f10e6e099413f887e84ef09dc4e44a9584fa06ea548c003107e076a541ce91091a3a6a53fc1f9037510ce219853a94a30a2c1304a4188ca0ee24ffcaa50ed527f642c83f093eb09fc131487b8442027c1e289450c12181c43d8f7893b310245008f6890f7027c30386090c6628047b484090bf2343443d8ee10a66)) (q (ReplayFast.packedGroup 6 0x175c0ac8695894218fe06880cb05a6422a31dc5f30c5a109c315c69d0cd517a631a804d08360fea2f2c017206a4224046899f01c50a860f882a103a500ae0158b128bb700ac4ec4499805612620b9c02b02e5174e01587548a0b00ac4f843f980561ce21cdc02b14ed0bb601582ec861700ac18542438056090a1bec02b15450a4e015829286f300ac41743758056208a1b3c02b0bd10cb6015837c84e3083c28241b58d322c1a01cc11514e500ae01583830072024e31a85f080772dcc5ba871516e100d681488b6806700340da83948057024c01a8033007609c401980351a4200ac64e80930c121eb46b3427184e200d4019832d1a7a21e45bc8035006600e43c587890c4621e40eb884719fd09c601c878b0f120efc310414f8b460cdc3cd40c3866e1daa052c48d119d00ae01580c280c3430c3b5403b80761afa02dca7d15e2044c5e2402b80b6053c019878b0f0a176c2e9837906ce012c0248035073633642af8c85002e057c138802b0d1a08dc03085e110f22de2030c3f910f218aa015c033006a176c2e9855f19b20184015878b0f0e10ac34180a5041a0dd46908225157e2e9c55e437587f218ac0e881af04c9029603080a506ea17865128ab1022e2aaa1bac78b0f0e080456d863d15bd0296030802b0f161e1c0528abf0c7a2af2138c02b00c200cc04980390f161e1434487a5044210ac04690351026215c10383ef041a10045bd827080bb11fc2ad405b806a017402d80c280bb0dd40198cd9029e01843c385e10bca030c024805d190a057c55a863f15e917962f08375006633640a780610c7618f4061804900ba32140af8aae8bc30dd40198cd9029e01843c587870186012402e8c8502be2c2c57986411565171603c8077034d0dd602580c286df02c4020432d8076024a0a7c0d30ba60d9c0c4818d009e030e4c080928147051c3e187a90fdd018601983f91aca00d634a8092806700ac34d80a30812018401985e50bb60fe4049803b08521c4c3c385d306f20dbc10f814f16ba083c19690110ab200d467940a380c21e243c580390c460de4310809307ae0dd401981ff0076030c69c40618f121e2c01c862306f2188404983d706ea00cc0ff869b03ae00ec015806118923384004820f03521fec4b390050fb501863c480930d3617942ed83f9007610a4015878708120184051814f806600e41bc809300561a6c2048741029e17942ed83f9007610a403087150e26174c1b7821f0b8a408c2ac44c790ea210c2158ae8829f00e43c587890c420efc31181d719f22ebc42340338d3621e42638033029e17843a086091a3517862f285db07f2024c01d84290056102403087890f0e028a0a7c093007618246824033898e21e434d85e50bb60fe4049803b085200e43c587890c420f5c311871300561e1c2f085d3006634e469b90110e8215642598d310a622fc460d8c1f181618fc3568b67029e2e62019c02b012600ec01c878b0f12188431181d7077e17942ed83f908521a6c43c84c70e261e1c2e984090f2e00cc68e8d1b20221d042ac80351a2d1e5e2f285db07f2024c01d842900721e2c3c4862107ae1c4c01587870ba6317462d90110e82156462a80358a622fc2019c409001623f4009884110861ec442c803500662c5c3c587890f0e2fcc3cb8bf68db30b1c28786d88f2f0b1c287845f04921b6638182f90ce2232234dc69b0db2131c01583f91ab614c42ed87130ba61564049803b1a661e1c3c285e11abe12cc2468c0d18161c5c1cd8bcc8db300ac1fc8d5b0a62176c38985d30ab2024c01d8d3300721e2c3c4862107ae315c005862303ae1e1c2f08cf50db21ffc0d582690f2e357c259848d18161aac60446d980560fe43c4878b0072188404983d7007634cc2988c5700160efc3c386d5166e0e544928d5e8d370fe4049803b1a6600e43c587890c420f5c62b800b077e188c0eb90111ac2182468c887919ea1b6413481ab0ffe1b541ca848901261c4c1c085db0ba625dc34d46d98e260e6c1324507a05211ea1cdc093070224120b6c3f308562ca443a40a38da22fda049c5070736024c051802b0bb6174c0b6880f0abe1b64110860b0f4d2036172820a8f4f0fe43c38d491a9e32cc172853717aa082c40688190c762cca36cc78b0f0a1b64215868c8db3028c1fc882d0db21e9a416c0a3012620b236cc02b0146024c283839b02da176c2e9855f101e1e1c3058cb305ca14dc5ea880d0c7a18ec80b4507814606fc3c587850bca174c1bc836712f10e6e1b7837907f2087c05181bf00721e2c3c485e50bb60dd4311862103fe0f8421488508127028c015878b0f0a141c049839b0c661a24110842b037e00e41fc878b0f120de41ba86230c42182c0ff8d4919d20f841078d290812069a283c5e50ba6112c1cd40938146024c0b6c04f00721e2c3c485e50bc2188c31081f920fa0f9a051c0390f161e2431086230bca174c0b6844b0056178428386d9009207e40514507807222ac28344578442069a0b6c16d06ce0de422b816d00561e243c580390c461b640fc85e50c42178445583e68db30fe468c80390f161e2431083bf0c46075c1bc837519ba07fc10783e1176e34120b6c0390f161e24311878502da21e434687a50c66088411981cb0dde0fe436c832d1202083c3038d489203181c67446d986de0de41fc821f0056) (q (ReplayFast.packedGroup 6 0x2a0452b85a100f210d43058228899b066c0cc803b0baa0d946b184cd0ef21f5c0cc819b146e168c3bf819f12a2063c3a18a8b0492117c41e8831119a1d1438247438332066c51b85a30efe067c4a8818f0ed623b447888f30f9620f4382823b0e8a295c449867d08a62a02266c77f0336067c4a8803b0332063c367870311822334861883d0476092452b8a8b0cf61d9c3eb40d98e7e232c06c8565099914a635e8a86899b00ec0cd819f12a2133462f802f005a29e430f8a48899b067c0ce84cd0c3e00fa266c19f033a01020cbc047005a317a06cc73f0baa0d9406c877901b718cc39d40d98332066c51b88cb0076067437386e514be03cc06a876f193500ee2ea83650e2600ec3bc81970dce1b9406c82e50332067407985dd06da1c4c3b08ad917aa2f3c5cf80db19261d043838c9681b31c4c2ea83650ef21b3c2ee836d0ec206640c7819d0a5214d429788c912ea00e43bf8743022a30f406c8ad70a06222c44084cc8e871dfc0cc819d01e6067c0c7819b1456253c52d8a6b01aa0ae41978503099a324c44190510e86197c4298837014e03f2464c199033631220cbc03b0bba0db438987610332066c0cb88c91893046408b87191479232638985d506ca1de4367819f033630fc4648c3d022a253c22f845314de19e453348c9919225d2620c19f0332254c1248ada987f06640cd8add022a29c201cc199033600e261ec19f0332254c22f845315b619e456949758332066c0ce8975022a261a464c52f0a52063c46441978e2617541b2803b0ef21b3c2ee836d0ec20b940cb4c39951a044c5824ba9833e066c4a88bbb08a62a2c33c8a809327044c2bc8b06919706640cd819d1326044c4bd48c98f020b1c2878ba90e05065e0cf8199031e066c0ce8ad912ca2f5453689f717a61dfc2bc82c70a1e1c0c46488cb0ce22eec5e88679179216842298892807717741b687130ec2067c0cc819b033a1f5c3be81b5185e2b644b28bd514da27dc2d1857918720924122823b17a22cc401d861b0c3a19f45e98bbf1792143c017845d00f2065a61cc19b14da17741b687130ec22f542bc830d03322b642d18337033a27dc0cf89650efa063c61c883d11e6234c61e8bd10da22f4c30c8bbf08ba14344184c3d831e20f4457819f1776259261cc19915b2168c0ce89f7033e25943be818f05860b1c5988bd30c362f4422f861f05f22efc456850d112530de05687a90f19281e06a82b9140e05e20dac19903361c6c38b81b4985f06640cd8715007300e456f4b1f8556098c155876f0dde0b540e982ab0ede1bbc3198c3105e230bc59486150c3607b42f88687065a2c7c1c183810bce112a618c2ab04cd30be1758be306360982614c2c90565309e5ce836696ff0ddc1b6819b033e2dfa612ce191847182c70a4c21877221d41df84b51731307e1eb898e983b0ba41324c1b897a1de260cc20f041130561dd846310e930461048c0fa05a06b2606c62f0e792e2e5c5820a90c72f6429a886298170ff423083fe981318bc3a9873a9627002c5894bff90be0fca2dbc5b70ef12abe13282c904cd20be31b89fa8e930ce40de8aaf0e911afe23086bf090e20bc2424bfd89c621d21d1c37f074514e623d85390e412fee3cb85a707f92fe614e827504c12fde1e685f70c492fd60cf819b00d52fce3a0879e97e3067c0cc8098887f067c0cc843f01312fbe65783c318750fd61fa809897db1c1c3634b43801a2d0a369c7af052d0d361a6834f0da602a25f3c30d0e992f962fa87070c4d2f8e175873697bf0b4416481d297bb086c0de4bdb84fa1bf202ec57b0b4a01725ecc53508f92f5e174832c978f0f5c1dc4bc3803610bc4e74bc1800a0964126809a9777092422f82f889f30b24168892283470b1c28780fd034602b227ac4f90b9e13d25dcc3810706118c2254bb78806101c4454bb58b6e06325d9cbb504ce421419e818b09c22eca5dac34301d6062c5d9c5ab090d2ebe29a847a974f07540e9826304ce0cec12682d104f60cb25cec5190a220eea10cc21504320cb25ccc479170340ac1ca4b7b90ea1a2c34686330f352de631b85f096eb19ec0e742af855e07525b9c4c308f12dae0e983410592176a5b4c2cd03a52d961dc88750a2613ca5b1c34b0b6e062a5b0c57f0ec12d76246897896b716cc1a2877896ab0ee443a830b8b4a0c2a5a6c5b116192d2e2988450969314cc2284b3b965e1d3259bc5b103152cce3f3885e962f079c58b4b298466075258cc58306cd2c5e0dc831703752c4e1e1839295eb14c45594ae98982234255ec1f303a10c2e289830a95670fcc83b847c955f0b2c53e40eb868603ac2d8818c954716d42db868e94fb094c188832c94ef0ed422549f1833e06744f84a25833206745da49f183ce00fa4ecc19b033a420a4bcc397205611ea4b3c19f0332025a492c19b033a032a482c6690cd60c6c480c5890ebd21e600a80211b6521062d88186905f1444416c5ad06cd208e3b786ec901f1cc413347db8aa60ff23d8c40907dd018e00680628f5b1ba44c847a789ce120a3d2c5790f2621a43a782e5028d1e6e2d783450dd61de23cbc41716311e2e3b0863302ee1d8a3c4c4ed10e91b4e36980fa825f16c40974787863617c431987608f0b10941d047558d3a1ce41a486868e731a7434546bf8afa160c24246ad80de01ac12a80be8d37) (ReplayFast.packedGroup 6 0x66c0798a2b0ada063c44988390b96239443490d70cbe03640cc819b01e628ac2b6897500760db42ee814f0d4e1d8c01b803882e306640cd81711455053e0cc819f12a6066c515836d0bba2f9c56f87630d721aec56a8ac1057e0c143a2849681e7067c0cd80d9022a253c0cb8a6f08be09240cc80f30fae053c2cb803b06671dac4e188ee865f18cc39e41978332066c07987d70efa053c0cf80d9022a253c485859712ea00ec0ce81dd0ed600e42b288ed11e223cc2b58d630f960cbc61f861b0c32065c521432f833e066c4a7818f058e143c38288930e8e114c41e8a67047619f452940f3829e067c0cd80d9022a253c48585970076178c1b98199031e03cc537867b0cf219cc0ee8a5314ce02741998039047601dc2298c7919061dfc3b784bd19021c4463e8c3f0df21bec5be40f38336036408a890b12ea00ec2f185d506e606641b2819d065e30fc361861714b603cc06a8c9b0ede10d2197c19f033604544a7845f04921e0c2cb8975031e143c197819b06da17742b58a730ec21c94199c19b12160db42ee856b0ace29cc534856f0ec50cbe44981af915a0be20a7c19f0336036408a894f121625d401d819906a20cdc0b2816106660cbc3eb8a5314b619ec3618a6f187e117c0d18025005a009c3ce8a43100e21ac0e581c91a3e1a043b7888081b306640cd80d915b206bc5e8814f04530cdc19987d70cf62dc20a7c19b01b229b40cc8ad9126606bc5e881dd0d320c342bc819d13ee053c5e9850f058e171c0cf89650076063c11487d70b461dac47888f3112620f4229823b064b2f2433e8b708453067c4b2819915b2063c33d867916e22f2411d85a108a620c2061c5a3018507761b685dd0f1506be0ce80d913ee053c5e9850f058e171c0cd8a6d033e25940cc8ad9031e0db42ee83770492117c01e86990ec21d8c1148169060a0c245c68b5303ba00b40d78b30845324cc0cc8ad903360cdc11487d682d309241ae87f3120e1f0c0af80fa807b092428782c7061a00f40b4816306ba241c07d403d861a15e422f82490a1e0b1c41881610079053e2e380d9126606744fb819b14da067c4b2819915b200ec2f18373031e0db42ee8767064a0b0c15c82bf16622e7c5c6861b0d862f443eb845f0b4615cc3b187110c3e1a643678bbf0af214340a74573833a27dc0cd8a6d03322b640c786a70d7a1aec5e686990ae6142459d45c781b224cc0cc8ad90076066c1b685dd0efa1dfc61a87d7104a1a62192c0d910fa1d9c192819d13ee067c4b2818f06ba1fcc1a78bbf0b8e2cc4016861910422f422e3c0d910fa1d9c19285c690fb24cc0cc8ad903360cdc19787d70d862e7a3b3c19b01b229b40cc8ad906da1774182830d171a1d9c34c45c7833a27dc0cf8965031e0d741a7861f177d0d3e483850d0e890c960cf8965048a0924598861b17a1036601d819f0332063c0cd88cb01b2044c17f891d12ae0d3c2dd85c70b7e1424281850d0a1e2bfc5808aeb160a0c9430b87d70d561b9441e824504922a9c30e8b028dcb0664161861f154d1aae2f18373033223cc47387690d9e1c4435386b90d55185e2f185d506e60d94372843598361c42192c199123a066c192832b15920e4636187d6869f066406c8113033e255c17f88cb03360d3c553802d048a0b0c1c887d7086a2c0c22f81dc886b067c0cc8957031e19e433d8af9013a2aec229866d064e30ac61b439191960b0c0cf81990226255c17f818f0efa0cac21a434f83320364089819f12ae2474465803b031e066c1b685dd0c2e0e441a782b9058e0afc5648b05158a186c581845f0d861f5c37386cf0dd22c042cd876911e2224c4c987678d761d8a373c1990226067c4ab82ff0bc60b144c88993160e1a9c3a6876711c51b0e2f185d506ca1b9c60d89908723036408981991196066c1c8832706562aec3eb867b16061a04361887d15d522062ea83650e761de243ec199123a2c72435c36d0bba1d84412c2290ec51b0e0cf819912ae1b0c3ec87678ce22eea361c19f03321d144ab439181b2044c30b819f0332255c01d818f03360db42ee83910476092455d8b030cee187433e867b15d62be43eb873d08ba167c3b0876b1326237a1c8c0d90226185c0cf819912ae0bfc465818f052e1ebc3a28aeb0722187c58246ab8e9a2c1a1c8c0d9022606641c88ac51196067c4ab818f0c2e0bfc14b87af06ba1d14575861d16061fc441e887d11ce0db42ee86ab0ec61a9c3618aff0ae6125a1c8c18f01b2044c30b82ff052e1ebc465839101fd125e07f814b092e009401386e08d57036417f8113007606640cd836d06ee264c58382bb0e9a1aac31e8ac50bc206be0d7821e8e8b00bc07f461783321e0c3c08b030c362c121c8c19901b2044c48e836d0bba0e443bf878b160d0e4606c81990226232c0cf8957004a009c3d08849005e2bac134891d05fe00ec0c7819b0bce17741ae87f10296016c3a18aff07220e6469d84290c2e2de23a1c19b033a122406646d3898611f221ac02d048a1b4c07f40d98336036421a8a8e899b1b443b44435833617741b687610ec6243c25e42298e4a05da06cc199033628dc194819f12a2232c39f830101b22a34163850f099a1594114823b0492295c33d8a8a84531cfc2b282c70efe066c0cf8951033228dc0c7883d10a621ac45788251752201454586790cf6)))) (q (q (ReplayFast.packedGroup 6 0x10741fe40378332066c09c8037198600ec10789d9193d01d62f385dd07060dfc214403b80760db41bb80d8807701d401b8199033604e401d85e30baa067c0ce894912b6257c4a683290b2e03cc2b682ff028e1c4c3f488c3110a05d429d80d301ae11cc4ae832f0ede13ca079c19f06da17743b08cd50e32258203ac0750802067c0cd836d06ee01c406cc9d9043d01d60cc819b027200dc661803b033e179c2ee8075041a083c64f807100d201240268c63196a10a484b807903720fbc42d902703d20dcc1b6837706ca32943058caf0c120f344ea8ccd074612d4271848908f2251203ac0370332066c09c803b033e01d465a85c5025a318a051c0f3040d01d606c8199033604e401b8cc30076067c199805f0f8a32a419a8c3b001601d42cb827707d201cc182843f195e2c4c421900511220814324864703ba1f0c0d8888680eb00dc0cc819b02720cd461d8cc3033e0ccc3e28ca901b2017c01d85e30bce01d4631843f195e2fbc1f38b1314f2210c44886490c8e15e405182ff177d01d60058074866b0ddc1b68333043e067c0ce81f9007d0cce0cf819b009a01a213bcc6300eb01dc03a8276860b01440cf819901e507762b587190a7905c60fc81b881b300dc0cc819b027200ec5fa8049009a318c2e28cb4813b17d438386208077036401d838303b900ee0cc819b027200dc01d8171013906be11281a682e3330c65a876f03ea3332096c04917e210ac07981a681b70b1c287812c81b3036c01d409d865e00ea03dc07b0e321c5c584407b97122b6201dc199033604e401b8cd5198600ec3a08cc700f618f41b68377013a05c456c891515562adc38a80d915c105c60cc836d06ee1c6438b891d15622aec58480d98d02036204ec199033604e401b8cd5198600ec3a08cc700f618f40cf836d06ee06bc38c8717123a255c5588b09013a05c457c41af8332066c09c803719aa330c01d8741198e01ec31e819f06da0ddc56c891512a62aac38a809d15c22b4c0b8c67f01b317c4301821e807706640cd8139006e33542ee836d0ec201ec01d8b0715be1c6c17f8b1101b20b8c0b84197928a14c465a41718332067c0b8895881b306740cc899912420ae41638acb0d862c3a04ec221033e0664215819680f700dc0cc819b0272067c1b685dd00f61d8466a80d9035e2c1c56f89590e362c4433d8679013a065c55f41af833217741b6807b0ec200dc0cd813919aa03646618741198e0c1456c89150e2a06bc570430583321c6438b891d161206be339817681b32b6c5818719161501ee197807b0332066c1b685dd033a18cc0d7809d123e2c2c06c8762813b066433c891903ba2bea03dc0370332066c09c81af065e10ac0cf8199060a19ec04e8c630666256403d8abe8667067c0cc836d0bba1d8c199807b11ea0772199c91309790c160cc8b0b0e4a0c120cbc09d032d0c162ee836d03322c2c3b1891f033a066c06c41af8e7e036a079c221012d00ee0cd8199007603cc51e419780f6318a079c5dd06da1d84319876303360664484819d01b306bc2b780cc807706640cd8a37145604e401b873f0e32036c66a4037833e06640cd803b01b200dc08c8117129603cc51c824908be065c18287d706560cca182c1970336036401b8119033e066408b894b01e628e422f87831212063c1b685dd05f22eec45688930ad6159c51e8a330ec21d8c392856e85f3066c0cc8909033a25bc281850f146a185c51d41978336036401b811702320664484836d0bba065c18082fb147a28a43b181af8d821e1a0cbc03701b2046408b8199033616543eb859314621a145138327033a25bc4848591146a185c51d82c7033e252c0798a3902e3117c124818f100903ce06c8037022e04640cc819b01e616542c987d70cf228c2079c0d9006e046408b817101e606640cd890903ba28f4180856b0efe067c4a5819d12de00ec2f18373031e224c2e588e50cbe1d343538197145a00bc0d78a3b0c361c440238c5f0ede15920d7c199033a066c4b782c701fd065e0b881990336067c4a5819d12de186430e8a3b14460b1c01680fe82e306640ce819b12de14342878a2d0c3228ea079c0370332036408c8117033624240ee8a3d06021dfc0cf894b033a25bc01d818f0b7a114c22e8a31145a19e433e86190fae289c51d832b04760b1c4ff403781b200ec0cf8199031e066c1b685dd12ea03cc48a8a2b12a60c1401b8c3f058e05c42de845f08a62b6c56986790cfa1e2c3eb8ab700720cd411d830d13fd05c606c8975006e30fc28782c7060a06640cd80f3145615b40cf8953031e065c3eb85950b96197c0b8874506a22b3c016861d153d065e18280d912ea00dc61f850f0332066c0798a2b0ada063c0d785cb0362067c4a9819715a60be433d8ab7047601ec05542f9833203cc18280d912ea00dc61f850f033628ac2b6818f035e224c4568adb18820be21a8c65f01fd06be079819901b2164c56981978cf205c6079819915b603640cf8953122a07745dd8039115a1fc40b84037860a0664079891501b2066c0cb81af006e16442ca8ad70c2e1f5a182c19901e6245401d819b06da17743be877f186a1f5c4128ade835f066407980d912ea143456786191882066456d8197033e254c30f8a9f005a02bc3f981ae832f06640cf8953029f117c22e8adb0c322b3a01bc0d90332) (ReplayFast.packedGroup 6 0x14a438840ab833600f45368199146e0ca40ce897b033e254401d80370c72063c2e485c108b2117c229805b0ace2a0432e865908820504055874f11ce20f416182c71492186c0ba40ab807606640cd871700f719e43eb403d807600f403d811305c202aa089c19f033200ec01e8113006e066c3c1877f0ace2c1c32c865b00e101ee0cf8199007600f408989570476092455d85670cf6067c0cc803b007a044c4ab82490ace00dc0cd82410bc21974578865b1326110417f863900f60aec47287f1029502ae0cc803b007a044c48e82ff1196063c0cd836d0bba02ac2dd85bf0a061424287850d16022bfc0ba8aeb0c2e1b943eb883d0d561c4c0da86b90ebd02ae0cc803b007a044c48e88cb006e18e40cd80ab05720b1c15f8ac902ea2b1436187d702d211044c981b5057623940b7859b16021ba41d186e70acd05be0cf8199007600f40898957031e224c22f83a30acd05a601b836d0bba1aec0b2cc0d0ebd02ae0cf8199007600f4089895705fe00dc31c818f03361e3441e89bb0ce2239c4348165015605a441889930aee016c32c84350acd05a601d803d022606640cf895705fe00dc31c85b90d2e159c0b484410e9e01ec33c867b0cda2be20b4c199007600f408980370336196c0b785e08157063c01e82ff137605943c687a9033e066401d81130156255a0b2c19f033200ec01e811312ae0bfc01b86390336116422f805b0ace19643d28440807b00dc01e85fb03b902a63c687a9015500f60ce89f706b605d4287878106b20c240cf896503322b64499803b006e063c1b685dd01522f4401e824908be05a45ea816502c21d7c0d1862f0d0102a60cc8ad90076066c114835b02ea1e041ac80a90612067c01b8639031e066c1aa883d064a239c0388659088215e43a84355833a27dc1ad81750a1e1e040548309033e25940cc8ad9007600dc31c818f0336090411d8b5316e20d5432e867b08822f143eb85790ea211642d18b2e86b70d640548309033e25940ce89f7007600dc31c818f10fa0d6c619843517a2186c30c8b31008e00b462c435b92660cd401b435981520c240ce89f7006e18e41ad82c7057e05d45c683590d761eac2204359833a27dc163817505862cc41ac8933006e0db42ee861b213e2f443af8497088102a6499803706da177435380a917aa0d3684f875e8153067c4b280a916a609040ce89f703322b6401d85790d3205d428782c7111205841a64699833e25940548b530482125c5e8877f061206744fb803b031e21f430d861916622efc161834f06b902a6184819f12ca06744fb819915b200ec01b835508821dfc2bc832506b209141248b3117a2186c32e8175178a143c22c80a902461fb40b187af01f50c961aa8441033e25940cc8ad9006e125c5e8865d178a116434c87a9015601dc03c83248d33067c4b2803706aa110424b8bd10cba2f1418487ef0295125e2bc877f0612067c4b2819d13ee066456c8933007600dc31c818f033600f422f817510fa1f7445688af0ce21fcc41e849705722cc4053861f0d862efc3eb850d0b4622321aac309006e196c3328bd1178a15dc1aa87ef01510d560cf896508be092401b8639061b19c434b4309806e0d54184830d16a62f5432d8bd10d32067c4b2845f006e18e405787f3115a1a5a34ccb53006e193c0cf8965033a27dc4998681805a00bc5988b1d177d19ce43084108b8b171401b819b0c7b242c19a45c5806e00ec0cc819b022e046448483348adf066c01b890f0669159e0cc819b1516044c5814497805a02ba19ac62d16ad05d601d817517a5065e195876882eb06640cd8c38814f00ec0cc819b173e2b1c08a8a5a807700dc0ba8197033600dc0ba862f033e00ec1c2873b014e01c40a4c6610be1029e01d8175070a125a01dc3730bc600dc0ba8c090e2206640cd8139199a0db41bb8365128a171431e8c87098a029c01d8ca90ade159a01dc199033604e401b81750c5e00ec65a8c09198e30b42f185dd033a0e1c19a84b317d6284c6018afd1796300454284030a1e0bfc0a440a786ca0db40cc819b02720dcc1bb89450b8a18f46438ccd098a178c01b817518121c44317803b196a331c616819f0bba067420084250e6632a425985270a560cd4601896915fa2f2c5428a130df61be419482ff0d92048c053872c8c7b06640ce80ee8b8f01341fe45c58bc61754277819b006e05d460485dd033a15bc49545738be61a74310456f8bfa0f343c245678c0e32ba29ec76f0e79125e01b862f0e760ade31782b6866b0dcc1b6837706ca122424684851289065e3b78c0c82eb06640cd813902ea065c24b83348a771de41a84497833e0664002891d125a23e404b8496832f06640cd813919aa06640cd8139006e065c197449780ee318a1a8c62d0d3a1a22182c4e3090d05d61b685dd02ea20cc3af83050332066c09c8cd506a21c6c38b844192820cd221ac24908be1f2410243a38d3a00da1a8c03706a2251c1974351806e1c644a1832e860b06640cd813919aa0c1419ac037065f18b484e43058332066c09c8197126509de22083fe82eb17541bb83650ef205d4618823682eb1a140ba8681213a00da0bac19f033205d2102c2490d2d07764998b4e832f0dcc1b6837706ca0e0c1c2819682eb001404c41478492117c44a412d8a1e28fa079c3850be10366318803b809a)) (q (ReplayFast.packedGroup 6 0x253c2cb803d12ea0b1c28787810332063c013845908a6299453386590072029c38a807a814f04540cd819f129e063c4ba859700f2009c22c8a650cb200e432e8141005a091431c80770e9e058447087af01f901e60cd856b0ad200e432c8a64804f00b412280270b9606c40564077833e066c4a78639031e170422c8a650cba19640a08039107a239c3a7405b8332067c4a9803b006e066c02d8c41048208ec2f08ab70cba2b4422c867b007600940cc819b0fae01842ca8a2b0ada00f44ba850f0f0200dc31c818f06da177444988e50576059401c406186da1774389875f185d016e0128199033628ac2b6819f12a600f401d89750a1e1e0401b8639031e016c34e814715b5016e01d8025006e06642de863900b61a5c34e8ada80b70664297819b145615b448a863906da1774452879305760d3401c403d804a00ec01b8639033e06640c7819b033a00f408a856d022e254c4c3891515ba016c30f861b159e053c56d850d0f061f74456834f11260ae42ca8391014d016e012803b007a04540cc8117153e00ec012803d022e06740cc8115130e067c4a9802d048a2b7401b8639029e02bc0cc819f12a6053c0ce8987005a091416187c10fe61ebc456869715b6186403b8ace807b009401d80370c72067c0cd8061007a016c4ba894f015601e422f845d14de18645314079833e066c4a78a43005a091403c80ac8157067c0cd894f148600b41618199145618e40af869d14de1f74456890701f102a627683ba80f3067c0cd894f148600b412282c30f821fcc3d788ad0d2e29bc30c8a6300ef143407f405b804a016c367803b006e06640cd8119121201dc51180790d3a28e203cc199033a066c01d8025023225bc0cf894b005a00dc31c87dd114622b4861807905f21f5c38d819680f3241c16180fe807b00ec0128061006e18e401e861f0152067c0cd8975129e29bc03c8a628153009401d80370c72067c0cc819b033a04644a5896f147228b403cc24908be1f7401788ad0fe602ba03bc025007606640cd85950b221f5c30b8a3480c306640cd8c3f023228ea02dc0250bc60dcc2e28710807b066c01e861b14e100f6012803b0332066c08c861b1475009601b803d004a00ec0cd8a6d033e254412485670482293c32b864b121e17c2013c15f02ce237407e40258332066c01e8a37033a25ec0cf895114da00ec012805b02be01dc03c8a5715021a14013835305f629640b481750a1e03ec0cd803d00b6066451b819f12a201dc52b807915021a14536803b0fae02ac0b3832900c21f4a013c199033600ec01e802500b628dc0cf895100ee295c03c8a810d0a1f5c3be80ab02ce057c5368329033a25ec2f18373031e02a40618175004e214c14b90c30f5e1da407e86cf0a121c4435c8a868187143c16387c68153066c01e8199146e067c4a8802514da0ca40ce897b121e00dc0c7802d005e292453c861f02ea1e0416380a8815700f4012836d0bba02aa02dc025007a0db42ee805b01571c4c2b7875e80b7066c01e8a6d00760b7c0ce819b007a25ec012819f12a2016c0168a49005e29e430f8175058e1e045368199146e0ca44878037031e02a614b87cb015218bc58e40a9833a066c01e897b149229e430f8175058e143c1b685dd0ebe1a9c382405b804a02ac0cd803d14da066451b8329033e254401b85e306e6063c05687f300b602a40ba8711004e0b146048a59186a0bec1ae40a98336067c01e8951015602b43f9802514da066451b8329033a25ec01b85e30baa063c3c082c703460d7406980d705fa2a2452784f30c9e1984079405b8336067c01e8951015602b43de90c30fe629b40cc8a37065206744bd803b0d9e016c0ba81a301aa035c0b18a5f15121da437587d680b700940cd803d14da066451b8329121e00dc0c7802700b60d7417e8a4f0c9e052202dc19b007a29b4487803b006e1e0c61a85670c5e194c2f84027833a066c01e897b121e0ae415f8a5f14b21b0c0b440258156066c01e8a6d0076066451b8329033e254422081130b7215d42b8805b150e04b405487d70aca030c01280ad0f7a04ac8618b76804b06740cd897b033e25440178027004a29e437083991a7504ae096819b007a29b422083010efe066451b8329033a25ec01b86390bc60dcc0c787bf0fe61e4c1ae874b058e1a9c3888174818700f40cd8199146e067c4a88079150201dc52b803b01521f5c09680ab14da00dc31c867d01862c942b340a98336066401e8a37033e25440548a81025601dc3428a56825700f40cd80a9150211040898571150e066401d857500b616e453683010efe02ac51b8329033a25ec0cf8951121e063c5038a5f0d8605d4163878d06ba1ea43fa80ad02f2008c01780d714f22a241da812a8153066c01e8441022606642dc8a6d06021dfc0558a37065206744bd819f12a2243c0c78079140e297c3618175058e02a2096c19b007a29b4172803a8227066c01e8a6d08820c043bf80ab033228dc194819d12f6067c4a8890f0076063c08987170fae052c54080790b42281c0968a5f0d8605d20a5c199033600ec220803d14da1c5c3eb890f006e19fc84e4113833600f453683010efe02ac0cc8a37065206744bd890f007600dc31c85e306e6063c3a788db11ca239c861883d05720b1c15f8a5f02ea296436187d70b461da444986cf0a12) (q (ReplayFast.packedGroup 6 0x5221a6c75b09a22bdc3a08c048603070418043378a2e033a192c04d086e10541fd43018c160be217dc86d107e2db217cc6071c650b860e082bb9c2a0ae63048e22848310ac5e340c38aa6030c35f83fe838317cc120886505720c0417d848905c20be40e08e590576391a0e0c00d08120c9410781c10653003419441c180061e743fb881903810c962f58e45041e120c0688159090a137c0ab814d0a4a1d8c2af83bd0ede2cfa17dc301001a0c9415b82fb061a396472384e305fa35dc0098c79001a1e844248395077e0edc241849b094210e4221836685f7390c7288e4f041e138c17d4301801a0c045c8848d009638c47248e531cc23844204820f058e0ca655681c5040d0c060068301064b38c472983091cc10c0600682b706020c340178dfb003a1e64813847b0a6214cc73288d51c1d0c36006830983b6210c4249005100207061078207038206a2180c00d1c863944107802f1bee00741e58479096a0bee17e8d7303b22b9c03142b99c2a386c70c8e211c3e0bec70e84e305fa35ac0058ab905710bf61eb83ba85f717b424682fb001635ac1eb898f12ee380a17dc1db108621643d8842b0f1237bc00e8a9085f338a415d8e2c85c3122472182bb1c9d0b1e2999020858b00743d042c3877e0f5c01981d91ae50aee27184828573102426381da848317cc14b88650482308c305800d1c5638b47178409056e12243d38df1003e12142929020856f38bc1078e2b081200340ed82b710861dbc4488e350e821922120c5f304821dbc14b848d1846182c15bc00d0bd638ac717820f03b6210c8028859040e06543d8424184820a5e3058e308483308c2f9800d0c160902122cdf7081237ea120c48d1c5638d4717823b8a6208a60ed8409040b27f442141dd801a2db4109884903b220044f08d76836b17cc71741b1841e303c60c41a38bd61a1c30686ee82eb1dbc0ba416f81b205ba0cbc4b5104505be02685eb02de0ff20cac42b04421a3a01ac0350d69063e1078e5882eb01340ba4179817201aa0bac553018603640b7c41b105d05a657b84b282cf422c8478517076d059621e8b1a82c71a8c82e41619122210a0a7c7a110ee2eba0a5c20f1c5d05062928140829338a40a3c43d07f62d541ff414188020ff2097c13f041a01ba096c401077e1b82095c3cb08f5036e0ca80da822f0ce45eb411580961412089c6030e9103f601285d281f7105c5fd40f98c0212c409340d78c5a1ce206ac62d0ea9030e31b87da804f17fc013405180a210fa057c5ff17b902ae1a585b6814f0d2c5da407b8a2a1eb203cc58d078d01de29284b5090d01862c2876080b71a74311403d8ac617342b0403b845a075201cc1010b3204bc076403785620752017c2ad04c500b61258236804f086c0dc40258332066c01b8639007600940138117023200bc3eb8061005a16e42de8593146200e451e83010e9e238c338819b033e06644a58679040a28e201cc199033600ec01280270232045c01b8061005a14b42de85b9007a06744b782c7033e252c48487810c72063c01c862f056e17c451786610bc2104443382e100b500e61b685dd007101860cc819b022e0464484836d0bba1c4c4648039866a1d7a016c03b004e0b840cc819b007600f40128027022e067408c896f0a1e067c4a58781006e18e401c88af00c2178417e8241005a17042b58569147a28bc32c8697147100b647386390332063c0cd85cb0e9e00b451e40618336067c0cc894b031e01842e5845908be28bc32e8a3880c306640cd8060807300f401d8025004e045c0cc819d033604644b782c7033e252c3c08037031e016c2f0803900c315ac2b48a3d0cca28ba01cc03b0336066401280270232063c01e8781022e067c4a5819d12de0b1c02d85e10a1e00dc31c8039147a196c0a38a3880b70bf4120883c807300f401d8025004e045c0cc819d033604644b782c70a1e067c4a58781006e18e40c783010e9e20f447282490482224c51c85e108b21974517402f807a00ec0128027022e06640ce819b023225bc163850f033e252c3c080370c72063c38d8595065600bc51e856b06021d3c47288e7112620f422c845f048228bc51c865d0bc100be013832b004a165438d803d0076045c0cc819d033604644b782c7033e252c3c08037031e00bc2b48a2f0cb2199451c85e104920bf44ff402f806e00ec0128027022e0464016832b0b2a1c6c01e8199033a066c4b7850f0f02063c41b90c3099900b60cd819f0332252c22c845f145e196451c4027804a00ec0168115033200dc01385fb122a2d3a016c19b006e18f4013c19f0336009401d805b022a253c4ba803700c215ac2b4803914ca1934013802d005e290a013c0370076009402d81150336067c4a7802714de117c124803d12ea0b1c287863900ee057c07e830d0fb100be0cd890b033e253c0178b1d14c501de0cf819b129e117c12480ad0fe622b43ee4061833e066c012803b00b604544a7802714de165c01e89750a1e1e0401b8639031e051a013c19b004a00ec02d81150b2e00f44ba850f0f0200dc0c78079004e290c03085cb0cbe067c0cd894f12ea0b1c28780ff005e18745314061804a00ec02d81150336067c4a7803d12ea0b1c3c08037033211642298a6514ce1974525867904821f5c19b806100ed009e01b803b004a045403c819f0336) (ReplayFast.packedGroup 6 0x15ae70d8e1f1ad61576204800b13f105be155816e873300341cc45498bd608c419f81cf0c221a220a3c5f3028d0c063d987fe828f051c180854910ca1574727856108120c043038e5d1cb615840068269163e397c3a085670a5915762468561001a15242b78b91009615aa1fdc3fb0b4e15720a3c5f310ca09a40a385799c32390c72384cd801a13320a3c86504d2165c0a3856f853e09e41548a250add051e0068579001a051c7298e611bfa10d40ed41478c0e00340a38dfb1bee37fc0ed82ab163e210c1338e0109960b7429885708b2f17b470e8e1b1c3e10244bb8e030b2314cc83d45799cb237e4727801f15210ade15581ce828f181c0068b73028e21b43ff88b7107e06ac35a839509e6075c37b83bf05561bbc5ba8628852f14c45f941b596e6002c1e18b8082eb03fc14b817509120adc0da8e191c52390c2bc85f31c8d15e600684850a4a09a420483f110aa217c3fb8591035506d630581b48aeb11b421445718e821c820dac2b70912385471581b5001a102424285250c0e38cc3d38df1003e408229fc2691c6a1d04107852d835a1924186c8910ff50ade2448483090a16942f5853f056e38a463886090a5a392a15bc489090612142d2853f0c1617ac63486070a5a38ca0bac0ff052e05d470c8e291c920adc2f98e431c320c3472342b798e209a42f5804d018617cc726800d0732391a0bac175184617cc2bc860b0c0e0adc7194175852e17cc07f82691846182c7178e31001a181c71981751c6a0e663a086b7082222e214bc3990a920a5c3058e2c852f123414b43998be603fc1cc8c250aea15c22cac2ad0a0115d600682690aea38a47238e4303b6102442482130b23070c3d0439981fe30942b882690aea0e64724457584d215d22c3c76f101515e6718860b1c9115de1e18032873300342ba83991c8d15d6006860b028e38bc3ff89e08ae338b42b6c60b1c8905263058e1881ff05242b680fe8adf074c0ea81ed04620cb22b6c48901a2098c132829915260dd22b5ce5b1bfa394c708801f08120b1a2b3c20f0ac1158e2468e668ac339642468e608a9339242468e448a5f08c40ea452d89a60c941b3452983e6074a1e9c3d300810d1e19c83468a1f0ffc605882c868f0cec0ea43378ede1cd2149c347031903fe07f814905260cda284c4a102b20342149c50d0526134426e84e509c61422286c19d03360322284c6af13961a6c1b34293890621d460a848709422e742d3829306ce06740644505849e02fa281c3b50b0d13ee26883d5077513ce73181db1ca913663d0840110920e5a19bc5f3066d125e11081ce866f052424b8336899b083c37981da892f09941e382dd088200342f68007009a125c0ed8843200a3062263ce6b0c0e393224bce430c0e395223bc57f0eb5116610e82170659114e549832c8883391c3038e62886f32043038c70866f386430383c71c4503fe0a480ff070e0f1c1c8826305320cdc1eb83d5211e033c064815909650cde1dd83b90b5a13cc288833681ff052407f8e450c0e0f1c72e40ff829203fc4328436887f1dbc3774437801a17b42f984371c86391c20481db108621644bb8e09087b14cc1f84437801a17cc30383c704c6398c72a82a903b637fc21ac845082b409c5b9439987322db44248411900227821ccc5eb0802171c292847b0f3e21b43208ba0828f1b54814839881ff03fc70d8e1d0bda25dc701853308f621c442c83f1081217cc70f40ff8bd63194026814701fe38620b7c76f03a6185437740ff9c3a013471083870bd6181c0b78e23038212cc28c85f309f6144428e851b1c3e208c3788e250eb60ac43a08def098628645f08c17172e0afc1e18703121a03fa1c8c2a904c505be3038e231132380c1c88877175e11ec71285250ede05ba1f6c6130de10f1e1558262874721dc424839988f20ea41ca4391872235ac00a800b0f410e460f983558556074a1a6c3d307710c06710848d1c390b861ea84d9077507062bd858307f905260e082e1001a0c040a4834d0c120d521aec7a110ee22c21aac743091238c4714848d1c5a120c06884dd09a205643578366869b12247338e331c96123472e8483019e12d427280f71bfe00744e983098516098a0a4c1c105c20524180834d06120d543048c6907220d746f843919c5600342f98e2f0812076c421884910b21e841f7801108562f1c6b643559c6617cc1aa435d863a1394415835b8872110c241857b184d0d5672a800d1cc610240ed8843109221641628dff063a20ac215852507d90c261aa83090c1212d400685ed1c5638b443a83bb08560efc1ca884310b225dc70283598a660fca184ce331caa00342f983091cc50d561a786091c5638b423c800d10da20fc0ed81b4869f395472e800d08f221b441f81db0be6398a1a6ce2902cb18247254149860207040a4834d0c12059217dc5eb05f5059624485eb064a01346348e311c52123421e8e2d0bd20ffc241854902c90d362f583251902399c725834d091a10f472e85e909ba0596268836682930c0417081c10292059425a8609069b17ac192804d1902392c21e85e907fe0edc17dc3d50c1e0d9c2d4868682cb052417d86090bd60c940268c811cce392c21e81650bd20ffc73185490aa60d9c1a68e6a85f701342f586091c96397421e83ff07f6149420082fb08ed05262f5804d18d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14d47e648698c123b32433c15f10c5218613f80ae90a71a74312483d801636aa40ec017103920de200820d0cd520d63a986cc8bcb057c2f24831801e1c12417c4511c6920b60058996904f057c0904825891a11462288c209043123434c481d8a6220163d083f710be26820a5c48d02951fd60f690be8fe708344bf47ef8f461bea3f6c00f1b791fa62468b810c351f762998f8a8fb70efc5a344518a6210ac22847d99fca18247c147d784d240323e9c4af0f5d1f3e00b815f0f831f043cc47c98db61c8a1eac3d50e1a18823e3c73f0e411aee00b815f0d761e622e4c2690b911e7e22389950f3e18741dc47c38e7e2cfa3e0c7cf01c519fe37a867f10e91efe00b87bd898a0fda0f3c9f103cd1ece3198f8a8f5f1c1c36547ad8e0e1bb23d5c67d0c491ea629b83f08827007420841e7962e2c8c0f3841303a606ec125834117be0cb23d2cbc70cea209a1e2c447178d06e61e281e903762dac0dc479f888e08cc5bd8b288f1b102452342298a6608a23c5c20f0b8300642e047878be617e4744478580f636223c1c0190f411dae112859c8ed3138c52347678be63d123aac3bf09120e523a8c5d10851108682a8646869f10841a7474d831e17123a5c2250e93083c10347478f62404c0ed47458be63b9a3a1c5f31f9d1ce62f985f51cc1063e204818e8e5b10045d546e58be61b92222c4e9088a21d2392c3bf13191aae00e86aa8e3715fc2ad471984421a2a38bc3f116660482102c205072d1c5610689888df714cc37d47058a661e8437dc87710be268a37cc4e90de7110c43a46eb891a1aaa373cf870bf63e12372c5f51fad1b262f98fc68b831e742e046c18d821cda361c01d13f10e661cc83968d7f102443f46bd816201aa03dc07b05f91aee3f181208d730d0411b414182820e5a355c7a10d3321dc424814a8283050423d415b8bea3f22066c15b01991a5e00b87a08d0b0f5426b83ba8d0314cc80a467b8812187a33cc42f0b422ffa338c40110a115be2fc856e8cdb1cfc35b466191620eb41f945bd8bee16f232fc42f0b39196e348905c8cb3029c39e46538be6194a32bc5f30cad194e2fc86528caf17d47ca46538bea3d72306c5f30c19193e2f985f51d89192e2f98eb88c8317cc784463d8be617d47f4461f8a6641e430dc48d175918662fa8f0a8c2f12341d541898b6a062230ac5f30bea3c5a306c5f51fe9180e2468b7287570ec41d58b9883bf20d40ef8873115d17a61108abc8bc3083c7c645d38c163ca22e5c021002a36d22e4c73f0a59171610787ff103224d480d45c1903227722dfc01b0042389a2dec5f50be63ef22ddc01b0f3916e6261801f07ed16de058803e8b4702c403445a180361e822bcc015078626722b7c5f70be63ce22b5c041007e0efc0eb88468acf130c1fb45618562074a031c48d00c514fe00f84c306b914be1e1848d086b10d41ca4503891a13ce299812a88a714cc8224427898623421cccb951085051e1728ac2817702ec21440ff8b9a175c278402b81fe051c2f9802a869f109c1b342c38a5e032a15dc5a7162900ae1c382790bda001c02682c300560a8c15d42c386ee17742f3819b033e10dc55242bb97be114a015c1d304ce07b41a3802a842710240d687ff031f1b5442e8983175501ee5e381f303a2074c03d850282971cbc1ca4147828e03fc2f9818f02961224241848509c61394292886505760b0c2158bc704250b0e00682c30c1239546ff83f3003a407a161c00d1c6238bc7158e330812027c29f4213801a09a410986091af2395473181d903561ffc122c6d510ba2b32109c00d091212142928e2f1c5635b46f88409002240820a5c18f10ca084c134824505fa052a122c00d09c60b0c3048e551cc60914194c409041e0ca2161ce311c5e38ac7198399013e38d2122c9e909e5084e70a86091c46138c17e8d6b002615aa0a5c14b0775077625a82fc831f2e44026804b04d2063c2b0800d048a0eec43a842b0426052e1df800d03ba0e540198849100206b40a582c303b210246bb424584d20914244856f09da135c274852f0d5e032c0cd85a0848b12d40ee8579048a13b41a786091c5e10247154245801a168c12245619c2a387c6b58e1b0016004c208c4090929063e17e83d7178e10ac208800d031e084e2b08567035a1ffc42e87b11ca61234727418f801a12d410981d7008a04040c782450af2168e23c886d10ee1fdc3d081ad003a052a109c00d096a084c0d587ff205211e42bcce590812393a208ce1d1c06263c70d41dd801a2db40ee8849082238ba2b7c56f0c1215e22d0c15906cd166e12b825d00d9063e0068b6d109221144009027035a11e40c7434f869e15e62b18e5c8adf38c42468e2c899b01a44e2806e886f0c5c10f41758a2e144c40e80ca828f03fc0a3817482df05342af414797222f7c026804b028e05bc2448437090a120c13c856f124a1a6c266443797be07cc0e881d3068209e415584368a93083c804452f85a6145c84544cd8b4a157c857832d0bd62c7c11686a309ee1a2c2ef844a82df17cc0b744c78336067c0344441827e047a0b7c26910ca15e4432826902de388473084cd1ca505be3038bdf04d209e42978441215e05bc21bc43708a5110654984c718f2110419682ab0a92099a263c00d0732131c2cbc2ab041e25fa297cc651c462a4c155852f0659) (ReplayFast.packedGroup 6 0x270421484ef814618bc4ec8cdf09de26824e0c50d1a5e013482349a393460b744e08553004927a625382810d99278602f8a4c8a1b11cc2f1819b0bba067428680cb050212ca4a6c04d0d5210744ec8b7e901f2534155880e93bf0b7482149d3841a19ba4e5c385065d19be2fd866e938b14dc35d46a9833e066c03886a900bd020e04190429387303c4ee49c199520b9469d49a1801226824dfc01702be277a0a0c7a10281269e215904491c3067c0cd88e08d53067c0cd86a892cf0014263489b8c5e0dfc676447f88fe259c026804b033e066c02f80710bce17746438c8d0802067406584890b22324444d8429000a0cba4b3c47f033e066c4b384c7134e322a4d6c199033626b24ddc075098d26b62aa8053026d269e3e2805e934711fc6548c6d0d76322a277c19f033a13ba4d0c00d113631124cec05f098d11fe23f802503320674076825f0a1911fe48785d50332066c2ee847f0ab615640258330932f00340d54967833e066c263807500d511fe0cc819b033a11fc06548e180be01c223fc47f01dd226e0cd819d094a032a423c00903b240322bbc48d0aed1c6665485331a55198e1e688a886ab156409b41e983d20d52328c4010779115e40988030391017e4ec805f06ee0db410f819f0336115c03580050096424405146459136081a22bc37706da17cc10f41af80be0ddc1b6821f041a067c0ce8cdf17ea00140258049014631b422b802505ba082440887f7035e00242868c4504d2269c01f41af835e06b222bc62f1a5614942f98cdf033e067422b8009188a13be0208b1d007d115e33c884f1a49028e2ea85dd0abe0dca02fc07506ee0db410f8425033e067402f8c45014607cc01f40a39a02067c0ce804107ae182c692405f80ea0ddc1b6821f084a337c02f820d033e0664004845709de340400985c10f3a31b440c80a288af01d41bb836d043e109466f800900ea0834200836d06ee087c2128c8b1a5600443d0879d10be206422b44efa14a178c2ea8199033a0e041c280ed01de0ac4277456b802623820d7c2690a1901d60d7805f043601d40034373804a178c2ea819906da179c1b28372835f017c0d7840106da0ddc10f841d0cc6197442341af870e083420085d50bce17741f4842904361944331865d00be06bc4c0856b19ca1914632844b085e1c640d34645833e06644b3456b9302067c0cc856b0c8a259e11980968c8b179c1c385e307ce0fa42ea844b0d161894006864488af0fc4104852505ba00921b9c11505ed06be2ee85e7070e0fa4214865d0cc6194410d820d08020d9422b802d0d1610ac1b98cdb035e31921b9c37306ee265c0ff800d07de215441f8aef0725115e02f819f03320264200805f041a10ac22b8966933340b44ee4997841a15aa423c20d19d615ac675898118a20e1c2f185e707ce35041e1884703ae18922b5c19f033a15aa0b6d02910ba05b2256c4a9095a0d9a4c9c33f05ed26262fb8626930f147c4c84983855600ea4bdc75d0ec6150450249758a36120a4b7c22d03a2096c5bd495b8eba2d844ad876092d30c5417b41718bf205c24b2c5110b0a0d9a4b0c04b009a157a4afc34301e2061a435c95f1df621ac7e2495f92ba3f5429b8efc92bb14cc2988f04928b0ce4159424f849e1a3213fc58d0ec504e613f8944818f097c2438485018e04e409d804f01d5256e24f848487c70b341f149598ea618bc60487370b5215ec2ad492b853a09cc13142af84620aba47dc26304ca0b2c1ba44218842081a3d2c3810bf21e942f845178bea129c24284830f5e169449584f687c7145c47d40bd8af616a41b34047817a07ec1f1804692af383472785371cbd254e4a989570a6614d47d949579f7614dc7d649539df23bcc2988ef092a3254476e8ed50a623b4a4a8d0bb0a6e14d47a64941935a130c7a447dd8fba3e4c77285371f051f763ee85350a623b8a3eec7dd1dd907060e08940929f139c15680f4929b0aac37a494b84ce30a413249499c423a2c0af8ed8831304d41a182668137025c0c4809a839f0aa40e749478b6a023c0c34945822609924a1c443137d228628082f511410c7e2f9869d0cd6199c18f85850ebd2506288850e866f18cc19b49358af614442d2836686170c2c093492b93821b2a492c5310e390b3e16482cf0d8d0c2e1d2830b0909248616581fe923f049c1d08511163124761e88a410c41246629a86ba922b0a0444c491383f22f6a487c04d20dd05062468140899b053426641758a2205d2061c63701851f7e3bf87de921b17d45f6487f8bea21fa02dc5f300b503ee31880fa864b18d419246598cb204f2485c4b5077e0eda484c6091e91241e0a6813491eb149409e48f3801a14fa477c381200d1c6e38d873691db18bc2fd884e8e6b1d4c39a472d877e1cb2213c42f084d239e3038f5091cb181c6d548e38c0e3cba0dcc5f90371238680589aa91bf17e4049c383012523761c084bc91b717e42f98f60828321dc4248140919b09a406846fd83f21bf2465c00b1b5123261c189028cdf1d4c33748af898222ba461c2dd088201ba460c0191be922be0068b98910b083c44248a58c123f2a451c79d0b8922561d787a0911b182c771488b8a221bc2444c01f0f41221e298888588120ef2441c00d0f41220611980d690ff1c1c362487d90ee2f62439c69d0ccd009e0fc802690d7)) (q (ReplayFast.packedGroup 6 0x132c84f8dad05ca1952124c00d001627c40248d6b009a368c4fb8da1085e012c002838704920a843038dab0906121c1978489094214946d383f30812215441f838f07522fa4214846b0ba2417458a42a18492003400589f1009235ac0268da313ee36840258d8d000a0a846d486071b56139c26f84d3065e35f434d8da702be0cb4350905d1b5a0b9429b907e8543043c2d28607097a36ac2af84e70d350926006800b13ee36844f8804b009a0124002880f0b5a112c2ec82491b52043c25e8960849327dc4f8800d00920134005804b1b42203c2d6844b08ce11942308463089a26846b58da3085e363400286071b560a84273832f1afa21048458da702be1ec42048ae313162bcc4aa885507820e2c124888f057e1b6435a480f8c0e36ac243880f011d27de0ce84e50d361752330c53310ba40a433049f1801600340dc89811b4227c415588e493e327c44b3c27304ce00ec4b349f582be43524f8c00b001a06e44c08da1078e23924f0c27d072127662048716938316942af49bb86720d0c09a416b809205aa0f1c2b303c609da4d6ce3d1c7e07d471c49a39e263c3c0fa8f069343177c865405983e601624cec3b308ea0fca4c1c92b078e0aac4c1826712cf1dec0ea492989c6067228fc5a708c20cb2288c51f0e2112662fb82fd14c224a45e385110b0616b424c832c818701340614965867206f40dd82cb06ed222e28d888a80b30dfc1f0826d00b2010a4b1c42504d9257e04f8dc4929b0d7c1b582368577275450d83cd0575218e0af84c310c5251e12681ff06c208da291c1370a4604ea49ac04b029a231c4778523026d15562928204838315540e08486923f150c55041c18bd6155402981c0833b067424346c18bd6097c3604917890e07060e08484921704cc5d9894e91ff0994557837291c303940c648d98ede18cc344477985e21cf41a2826686930d243bc48738c163bfa16cc5f7204a2fdc16c8a1d13a9214e316875910e520ae246847912160e522d4c385070616a42ac40ad9776258c0564025804a27d240ac5ed0c4a188412682d904ed1f662538482849f097412743dd87ba22a23e2c31b062a0992291c33d0319117e2c1845d88d20cb216dc52305b61c42056c45f01590afe22e82bf17091ede26f84868ef70c3c19d82768e330aa41bc46ed8d3a23fa2eac6af09f6175236fc5eb143d1aa62f988528cab1c8c1058765044208fa2f3c17b01d9178e2d786868bab175419641a7841e069a2eec4390659176e1e8832c8bab137443a85a7090d16c626e832c8acb003436f81ac8317257c0c54545801a076a29ec8190fca047a297c20f1e2d02b612480ac8617129418540c78aae140406388d48267253c27381990266121a18ec31d105613940b982e10b4e023c60a85430659143e2d585b1090d03be08080ee83df0b943bd41eb83d607bc13b44ad8c6614f224cc46107ff0f641d042bb8b5a0e8423083fe811f120c15d84868117128c185405d902a082202bc385213d01561eb8042808b02840ae842b0b6a023c233894716c6062c586836306860cf405f8599020212d424c805700aa013406480cb00ba112c134848907f20fd427284ed076a07542b2804503ae05c41a8808b095a143677184ef8c123c32256c4ad1dce182478c44ad895a131e76f86091ded12b635f84c68117022c3ec84c7095a0b947dd44c7898e3d643048f28898f00343a38ff70c123e32045c8d108f221bc43690350fee022c4cb84ad05ca3eca045ce1b1e4e089404544b7803208945c544ad92a62dc448b84b689332604233906f08950c2e185848288ff118c237905c864b0c942a2832c88b30c3c13b4139905613940ce4025804a04e2185c02506150ffe012891e87f3009425643f5804a25920e0c02503810e76012850e8737009449a434f804a0d3a0dcc0250371030e01280c285f7009417d437d804a116210cc0250431045e0128116822700940894379804a2e9a1bbc02514f90dce01285da86db009424c4173804a05ca1b3c02507f10d96012839a85db00941764243804a090a1adc02506f906ce01281b2866700941bc432d804a0d9a13bc025065906be2468204833f123483d40bd804a15ec1b380bd0b4e1bb430983b6833b00941ad88748337002c2974199855a099a08ac40111b1020e3d0885f01060fca051c42f07dd01d629883f0804b2764012819b033e1f144708425033a032c1ce837706da087c52680a300bf0dfc83140518d3a19a2012c051009a1aa44dd802480a317742f386a9033e066c0128075149a028c4b3909f0851009635485e70bba09dc2928051004a2534214805f022a259c38c84ef1a5d014623f801d003e004400b8d011a4a311463689f100a206bc02484c6804b09dc2928025022b178c2ea81990bce0452012c333085609dc292802505ba1aa42f385dd19521e5480283651a5610a402f853712ce34ec31785f10caa29543454365866610ac13b8525004a0db41b282f70c6e01341ff433386e634ac3ca900504ee149401282dd0f6e0cca1b9c6a90802273a13bc50d18da01244ce850d18da01241fa83730c6e09da1b9c37307eb143463680490d52067c0cc83f48a1b26842868d2f00e627044d689a2938311fc00b89a10d5210048108d2a93431434697819f0336268465489ad13c12686088850d1a5e0e1435485e70bba) (q (ReplayFast.packedGroup 6 0x1f2c3c983070e060d4c160874f0d6d0c1e35a86b1060e1d3a249c77f0f021ac222dc8650c7a287439c84930dca006c21786530b7a003431387a108b618341d1c79707120e8a22dc8650c7a287439c84930dca10bc00d86530b7a003482285251426195c24384b5152a185422d822103aa0a2c3e786d90c9d116e3c8903508b6410a509c4931425283650689aa94331e7482187ff1169124e50e87390926005c00c864f0db2195a249ca1f1432195c50e87390ca616f400685ed09461b64145864f12ee124c30a4a1f8bda287c4bb8614943f286432b86d90c9e08840ea828b10ca18f450e87390ca616f400687cf02be1e6411e84b50fc608040ce8a1f02412866432863d143a1ce432985bd001a17b44bb86150f421e44112904305ba099c14585e50c9e1bec50c48b585ba22d40d54a1f8a661832313c8650c7a287439c86530c4e16f2038c0a100e128762f69006943304e43064a138c161b92503c7950f422164502c849159927fe20f839e93fb11b43ba4971870225c24e8c2d10ef5144e169837289e3144c278411581ae0454315490786c62742315c62d0be618aa0f5c1eb03a11946025890680d301a4035820d0ca11d9e2fc876693f717ac4fd49f79392098c14c827693e3099c39d826506360b2413b49e1890209dc139829b04c51f160fa8ed28ebb1f143ae49d184b2026a3ddc7490f76262e00b8b4492cf262c00e89669317262c6f880131ad1262e00c80171315210600e80191bed061e42081870b6a21d24cec2d716d1262e0078d7e92cf005c0088d6c84ff0c8413f447f8fde2032222c445131a11fc2568547065925960048d8083bb077423e49618fde1f5238dc5eb0e35184e309882292b3182479e433d867a025a4a1c4010b211c6e37c876f0e3612b2249c5e50f210b0e16180d0872710240ed839309120efc24949418702427a0c5c4ed0f1203bc08085b5031516b62d68a76915317e41e3450b894a22a2142c2850a1523864ac80d483d300640f4485381a6250218fc62d063d153e2f98852864b153c192418985de0622173c5f505cd1f4e1a188e0851317d43e941138512044a1cac00d0729233e31989428f5f17d43d7451f8afa147a22fc51908bd0bee1e882fa864f1c1c2fa86c506361eba173c1f10e1e188a135c2a901e108e6006820f0ffe206480d81ad0412081c15e823904d60c9c173470d8c0e3dca093c46d024e10a206dc78101b5189e0068bc28bc716b42f143e7813211241f344d789ae0cb22eec16b04ed169e25d812088b3182c6b843e788760cb21a5c33b06e5035634e87530bf61b1438685dd0c4e0b5406a413586fe0e0423483e681ab1d4c31785fb0cce0df410b834f01aa169c22c40678666001419f834b00ce04d23bac57d0b4a0cb22eec62f0bf61d4c02844598bba30243ba8458892721fc249809c908b138c1db419190be1e8c42a87f7041e064227bc5a509ee175c2af467f87020ab433f85f08f2f1e84426885f133a0e8a161c2c30905193613a827b04ed105e14084a7019d03ee2fe84170f2e03ec32646fd8daa40a40a5453d8faa0b9429e464d874a0e8423183f8842b003473f827d04290a0e204819e842b003473f800b0dfa35fa0cbc5ed06fe3a4410a8197001600346bf8a7f1cfd065e1c18e9505063a641bf8e91070a3a5c1c08e93032e19341d58a90832f0e04749837f1d220a0c74c86071d3a0e0c74a8409042a0e1474b85ed0e0e1ebc244823b119e065c74f4283908a3a6c1bf8e91070a3a5c141821507023a4c1c18e950bda181c74e87070f5e24342b984890ea60efc74f8b5f072921161bf8e91070a3a5c14183811d2619b6246866c842b0e1474b837f1d220e0474982810c9a085474c82830cdb0eac176c7a107450a0e005800d12c235fa10ac3851d2e0a0474d837f1d220e0c74a84090cf639bc336800b001a067c6bf8e7f0a4a14c40b882150506231c1768e9e8cdb0dfc74883831d2a10241c08e93070a3a5c1408e9b0c0e3a743268269035e076c2928531108a3a7c44b866d066d15960068565035a0ea43ff9029167125860138e7e92ab0124058809a8e13053452643d5879a17dc31083d50e120b623f5c7530fd501060808040906b0e145a7408b8c02022a40fc00913a1203e2d3868e8efb003432f47358efa207a326ca831d2d16262c4864d0ec11b6615484a28d7317e455444db89b60e72313c5fb10690f1e1e382028c0b1c1c2f5809d0c4e096e12d81fe8bbb18bc39a44a392ce098a24ec5f70615120613c89c888cf05340644465890e121426e849d0659115e2048b5907e1113630283c784fa2594131429385161f3a04ac5b5012a0a4a15dc5f705750f0630084a3024d0e461e1800b002a0ecc1f984b50a4a0e542448480871f0404076438b8886177215fc58306590ac6140802e84a30a0413142498c66417434782510d7107a61128457208107960ab81cc836f07a40db41e3837209220dbc1e504fa27841328263039a0ce4189837503c608540db42a185020f1a124c2a1096a002c00682491b4a27c40258d8d009a368c15f8da1098613043308d7d1b5620641589061130a0b946d642bf8a66263c43a842b06b2216c813861b08f636a4244828104c60e440678299211d0a86006800b13e201346d1804b1b1a09246d28533000a23443c788b1085610244388da7200a) (ReplayFast.packedGroup 6 0x27cc19641db813e3c5a0acc6a9153a15ca0a2c4c703b600cc4c38473007a056476d8eeb0f960e040068f210a62051478c8409047606bc24484031e3905160068f210a6218e42f983350d3a18b40a28f1c82b3076c4c38473007a00cc43486090fba181c770838102b1178e402800f1b1e0bf41eb84b513362caa0acceed001a05647738409047606bc2448ee9080717d4128883305021b3419c896882b3003431c85f30d3a18b419a8ee9028b12340d784010806101c315831f0cce0874603875f0d2605644568a870fe205121a4c6ed01ae21d42f18348945f035c5ad8350930f261c76d8f13006628b63d589cb1e3128ae0eb820d0e5b1aa4396862a89ef121427b84829437102405149d38c0e3b424c3c0330c123b34772897393961eac773496b840e082c10682dd120a098248ec60b1df921963038efc903f027c77347ab841e102400687aa8f97182c78147ab832225cc3e541db83b61eac781860b1dd51eae0ed86090e4b181c77046d7877e1bdc2b946a58802274a313c62f04ea1934352837d0fd51586200860483b71c4c01988dd0ac2189c6658ccf1db63bdc78e800d091a250478c81db0d571b5411c46278066250431345618066158476d8eeb1dee3c4c006805702e63c6473d8641803a281a2b0c0330ac2189e04f86091dcd158602b896a83db027c77a418b89120352052c0ed169a03c2019c0a5037200ca052c18b014a3b4c01980591b2a189c78480330556190201bc561006e00bc0cc81ed13a1189e052861986fe17dc5a7418b9e1a062c15d80a59de218640524621a15e189a30cc983006513862fd83f587022d3a052ced31e1a02941fa8f0b0c0e3bec019800d09c21bf42e243f59e1a0fd40c586190ffe00cc310865789122192320c2710065188639784e08c33083c80d43f58d4e00cc0eb83f51b2a07443038efb0c320f5c3d58bc687eb075c01989951c16207c2e240a59e1a3b4c78483f5014a36540c580330c0307cc1eb86a8814b1384785848d0c023c24786800d0d563bec320862d0d3a1bf43ff88b720360834315866908021cfc05286d70d611816106862a87eb3c241fa8f0c8c033c24786803303ae0fd4274450d8d52261c02d44e98d52016c4c381d2889b193413243f58c5a17ec303884f1df5096e226820280673b8c50d82bb0065066e2fb898904b61882022c37f0c020a04258909b01a100ce77180330a1a01143d28a1a808b3b4c0228a1a812302e40fd803e808b3bc404880451e15024600684e11302024432b8e74808b1a9c14086190e0e0bf43d7890d123a13a41fa4041871e0114020406386d20732019c50d1de2365477180331e16018c4548ed280c713840ec860505160ab473a819b1df60e041978f091456099416e820f03d2018c3928e0a9457076400580130fad1816270848d04c609a444f87ff0ffa40a444b86b50dee2cf437840338a1a3bc40128251055a39d414e8ee31b2a3b4c0ec84e10bea253c0da8efb07020f7c30283bf006609a4831833514530994513c7af00c224324a7c489111b0a043d746ab87861aaa1e7c48709060ab44a79061079d157e2d580ee89df0f0c1ca44e189de157c15584e089df13bc5138efa8abf128c27045178b02157a270c4ef111a3bea26ac6a304ed011e26a84e113c204040234417882e0a0428b44ef9e0e13bc77184a305320a8c0ce84dd09f628a43538a930d5e09dc03d832d07c60332514c19d09ba13ec785849f90ca1abc24f44ef9e0e24a4277450b879a142a513c6071e19286e3058efa8d072f1c55e807b0d060f7e2fa884e8317181c77d409189da1e240c5809101dd0d36196838b06990f6e1ef83da857f118415f418184ca0ce41314099830202624eace13085e3c324bac531079a0e843318731880212241f89077050d143e4ea8a1b08cb12d42158af4879f143c58a421b843618aa1e4c36305ed018618a80608367118c0d9439f894a1cc41cf83cf09f6129426e84e5073e0f241da8465065a16040b34731894a120a282c32d0a2a25d2236c46d0a0911be21c86330e621a1c23783b880bb083c02e4a2187920e7c2308a2089af13a426b4a2582be12da220c44101a10f6e1ed832c87830f341e04a2385ca203425dc4bb104d287e244828689c30cb41b284e1090d105e08084168aab1e9c27384890aaa121a502c85f140915ae004856a942736743048daa941f182475349bd8c1238fa0b3c0d102ce032a48cc2e5123125ee133830f04c525ae3048ee482cf0b4c0b3489f83b2265a22ec3b910ea13ac22e452d841e0034204852d115e09a44de889e8b931ebc2e4887e915f102432448658bea0de45498299054609dc3268265062a1b323edceb1091a3ab23e5c3970eda210c13490050c2f26e413242ed8c2e0bb2360c5eb0d82099a3cdc5eb05e2099c13283450d831b04405479381ca025a03bc7cf00ee1aea3c0c20f16691dfe1078a0e806b123401a88ea8e9f005c372472f8daa40a439783948e731204381ca9304ed1b9624684c514b9033613c84a101991aae24688ae8caf12343554353891a0d4a329c9e70391193e353845a893f127c19646278c9a27da1b5c545081225aa1afc35f06d60bac31989f08c2b12b419b82eb12f518363cd8b5b10e916f613c8c1c83830704049435388f621b43ed899a860f057c26180e28583124c2018bb71072)))) (q (q (ReplayFast.packedGroup 6 0x78a300c1af040a195c76c44e187020514019909f1dba138476c860103c62092309c2ab03a607540eb8221201a279482140cd819a17564c1814489ef1b6427b458d8e9a3c6a284c27902ae14241a681cc8b1315045504517813e1622122c75704ed033606682450a2d0b0e2f982a90e320754110896a848b0334122858d1ded091606682c300660914516459386fa18aa2b3c42b11022752122c0331396159a066c2450586051401980cd1de6164c3a68f0e8b271384251860d0a1a072c1a8445d8c5618ec1f1c38b08b903360a2821d00f606742518a930baa0a6415183e3019a09da27cc4010c55091627c82450a2d149e1548528848b149c38982c30066015c1228ccb199e3bdc78c84331e390916161852709f209142c6c6071ddd091601980570e26162430382448b13181c77f45678c0e184a293c4f90e4a145e4328f1289f3127c4a089a2893f1abc2ea84a106cd0d7e27d90af09460a643578a9306ca0d7c13b43999dee1d3478c42c39db63b5416189d3028a3b3c4e5807b03c636340198ed708121b643718e6c85873b5476d82c313a50bb63038eda8587051410ec19d09ba13ec24f41458066051402a82c3043a0bb4239803d1dda3b342878ee104723bb41cc85f70a623ba47768ee70e8224ac10784c705ba09940cc826704f239bc153875d04ee130c5b386a304a6304c3748622898f0824248cb410ae10e661cc800912c6363a1ccc5310732122453081851b1e100400a902087330a1c5a5889510ed0bb610e8055093a3b9210ec0551d9a3b7c006803305863bb40a284910a620bb477083991dd212340d7823b08023b9c3a2869d0c5a0c7c3158667041a08743af858d119a1592176ceed001a0bb44128ee885db0e04176449180aa3b9402a8ecd1dbe25cc01942ed8fe20cbc77342c380aa0b0c50a8ede858701540a28ecd092211cc0068713194e328c01982c31dd212343558ee7213e0e041768ee0892301547668713194e328c0a280331dca015c2488ee708663ba2248c0570fe23b9a161c0330fe21b1c773426f884a229a0d4c4a50d661e9c24182c309be145a047c013108d015602a81a90c1600cc50a826f0bee0dfc047895d1e0a2d3c77f820f0ad6364c1f6ca610e6209b2047c0550352182c0198a1504de0dfc2fb849912ea366c5a7808f0ad509be2fb80331dba25d4768423986fe05dc13784b1064e162443f41a980aa17dc1bf860b093a3b5477e8499079a365c4c681d9001238345a78f0f041e26640d4408f841e3c6a02ac055011e00cc11c8ecf1df2131c1c0832f1dea083c2b58d91178e119417e4239811e01540a283ed001a00cc2488239073213e42988527091a19fc11d85930cb6159c77f467f805e06641568269061e264c37a86ef006b12d437b80348a4f182c7804239801a02a433f853119a6335c78d8e7d0a4e3c7c00e879d047119fe054800d073219fc32d801d208a08f43d0842b0a5e21dc424882a8cb739dc32d8e788cff3c6c78f8409035d149e3f88f1a892300cc239803d08f21244305895c892300341cc832f0c163c0424681af1272100418f440387960a1a1f6c473006625442018381065e3b5c204819f07323b62047c055028a0fb4779808f098d0fb60198055092205142938ed51e2a1b0c78740a9855a13b405483ed0cfd1b0e107836b1e22196e3a0852c8a4f12440a28527125200cc30586138f563bfa293c769006513e63058f04892311e42f988351239023e271808f17f911e61c0832e873320cc1408251121a0a9c4b44055828a12441cc84790c26131c77a820f08e620ec2b58d911256120438d82f104ee02e40fd805488f318bc2f9884f098d113e134802e873305142488613006613e41cc87130c1632c46568eff041e0dac7808413891a1aaa1ccc14509f200cc1c0800d0e261b3c25e9063089e104c24684790e8e1024107842b0cb60e62209c00d1e2e104c73c4479891a330473b801d06a61b0c00187a10a56149c41f888f10ee0b045d284ff08f11aae35585448fe3083c1b544f9806618bc2f9884f0c161dbc376842b06a21a7484f800d0eea00640e181c70b2638240178199045e13e43bd4775847a20dc4e746c78be61c1c3a988e10d8e0bc431346139d9e00cc2018381213e3b5c20483810c2600040058d8d05fa2f1c80384b509da10ac70187b1044a215c42d8b51206a409c16e808d11d620cc4a446139dae10241c084bd20c6113c76c8e6d091a1b0a2e4c28110661cac4864593803a008473943cf89ce0f3a248c5c90eea3bcc76a8f11123a00cc1c0909f0fe23c3a227c4ed0c2602a2219c40904721b5442e854517561ec41f8848f0922113c2c984328fe332f465c8713031e08e23bac5c9028a00cc02b87750fe221cc01984c70e26182c122c00d196232b4780824504711fc649481448f97083c394c2250e511dd676780570ed33b5c201840909c60bf43b4800b1b19172639288dd12390dae204800d0b9212241b5876d0e7e09a448647298e9240b44d547258bea2aa2349c20f0ad5178e2fa83850be2129c087872910fd131e3058eee8807182c768414588063bac0a284c71b1e126439244c788063bac76681450066131c77286931dda1f7439283cd001226342f18e048d273bac1bf909f103d131e24e8144880718240a282bb0f950e7e1cf84a5142e288427d84dd0eea) (ReplayFast.packedGroup 6 0x6482182dd0c12015c2a08fd8808f162408084cf008e03ba0b1c019070a1e548028163063a015c5e3842b0e961aca0b1c019044a1e5480290630e921b22001c0030012058c22c8d75001a38ec24c856c88b3058c0018009121e145c6b98459001a002431b8d6e8a2f182c0018163121e003428b85490932390a28bce39183e38da25bc60b1f4503e624c83e101f23f420b1c60b02c6000c4878a15001200340888fa31b860e0441d86091f72145c38d815f05ba090425b41638c16058a275c37f09d5152613685d514c115063b78633095a145639b857f0ec506963048dda82eb28047d04163921e000c0ba800d001214542998633140204440df81a50a8220ec05482250a9237146c08481125614bc0b187ba8a932f1c38d842b117515063198a01001a3e94112820f090224ac297864502c709dc2158162834b18cc500876f001200340888941065e0d443768dbf044225342158091125614bc13b86451d42424c0fd81a502be244228ac633140204447d08dc1107602a45e3871b1d460bb621582dd144905d600181750c66280400682ed128218247df87ef0e9505d6487800d001218cc5008fa11b8202444c082fd07ae05d44d240038c16000a276c32f06a2035c3b889a117720adc2b9432994163942184c5330cf1000e0018309121e391472789411cb2083c2b5823d1aea12641948e3a80070c240018515070200643ce8819044a1d2c82182dd0c1209947fb8633097a161a001c90f061218bc2f9884f0c5e000c5008fa28007000c27640918202133c04889e08007089400c80030f421704821883f10be083416e811504ce1bfc39644ed92823f12184c5410612243c2a4858d0c6e23742768e3d041e15ac60f8d6e89db163c009801d0c2e19ec0fa878d1bfa13b47334617983e35da2c7c7a1058e21dc204861b1cc11636723820f047a00740fa8df51c9600bc0cc826905ba30422a4ce431ca2083c2b58d7305fa16343ce8549103209a430b458d908213b42b345418612243c4a08541037e1aac009801d1ae237d40e381c30c12427c725876f055a06641a8892305e207ec11b45418be618bc4278e4286130c24487858f0b1a0aec48780190f32409c001883f0f3a20643a58faf0c66052c2a046b38ed63ae22c7c0190f3a1acc2fb858f0d8713cc24483a508020b1a359c6b300321e64813879d103208943a590431f4a0b7430d826505023f5a359c0190f3a163e40c874b1f8d0c2648789410be6163c18480190d571e8442f853307e2158411e43098032000c41f879d100e1ffc7d0822503160efc35481d7132e0c240e4418b974a0e540c58fc88cff12646ba463d9016099231bc3cd131d175624489428b1f18bc1bf85f08b1b006438245678c1239522a0c63d109d14563c58fce864b0a2c19244758c6e0e0c0bb443f8ad635c21f2c019044a163a1cec32f1dfd0c96026863720c210fc28a83250b8e106c1ce410b87ca042c1b7412f880204ba220c48908ea1102297c2a705e2099a28bc4eb1d4913de134808e89d7001c01cc2ad0072066220cc48909090c26134830886b710645c385c70bee0d6c1d044e99f4a083c2e08e3689c3007475044df802636fa1edc6091fb10bb63048fa885ab27a4087883305aa0c545b042d593d2043c3ec875913810ade388899105aa098a0f6c1d7056d077625284830d66137c269854106ca0f6c4ff407b8baa01ea0a2c4c107ed01ee0f6807b028a00cc0ee84e905da3c0c790853109c239ec2618af511562752270c03305520abc0ea803b165208844ea80a52076267416e867e85db00cc03d814513a61b643038e73098a0164176895d09c2364a274c1dd03da01ec0a284eb09d23c4a275c1dd03da01ec0a2886509d3129427b446588ca0ee21e5c4c516550e66212862a85db00243038d92858713ac37941ed80f6051436c889b03ba07b476d8f031e3239ec00f820f047a002402c8d9883db00cc03d81dd1136145a0eec2bb00f5033600d80bf8a62411203dc5d5019a01ec05f81dd0c0e3bda0eec145006607743038f19001a10242bc8d9903e617144ca85bb1c250776303800d0066159c0ee8d9903e626543548e13077e006c3cb41dd802a0f0c3cb40bf85da01ee0668473028a00cc0ee807b1dde07b401e895d001a02fc77f8409041e06bc1de8f0103e30b7441940bf801a3c144ae8f030c5a1a7405f8e0903e23c04246828710e221dc8028697058639ca0f8cf0308e61c640bb84f51ce6131449d40bf817e2ca41548e7283db3c0c0a28033013e3bfc34e85f3152607b40f882e709d107b643d862f04ee1d5c1be8668817f1ef4008899503e6364a03dc0cd028a00cc03d80be83b7003c40240bf9dee02fc77c81db03da3bd43418d9104630aa413841ed9dee02fc77c81db05c20aa42948d91001225fc106845c83b73bdc2398e7114f613146c88b2b001200441e540bf928207b203dc0cd03b6051423c8033001a16341cc85310f3e01ec05f87bf0e9a39da05fc74d1c1d01ee2c68531001a0a7c38c82a912fa01ec01d897f04621abc106852f04ee02fc0d78157209919fe13b865b84f2098232bc5310c031314270c01107ed076e0668145006625041cc90af001a23740ed86331526128c4fb825f13e214941a941dd819a3b3c7688edb0066051423984e11dae10243e2895107e2216c813860103ba)) (q (ReplayFast.packedGroup 6 0x7643048fd90ede18542929045032a2862122c1fd03ba05147d181451b9a076431986091fa61dbc1228fcf0a5a1f0c3c04245828a373434e909f0be618cc0098003037e08f404787a10eea0834134884908561cb41318bc1124107f600183c503fa05147d18367000507f600183c503ba0514001836703fa00742a58eac83fb0d9c3d0884910be18cc505823d0e863f3c106869d022a1cb43348235045e07f41224367870a401a0eec1dd121e0d9c6e08fa11282004c5058fae86cf243c0a281dd088e0d9c009801d1bae05cc6c243678006243c0a281dd088e1abc4c683bf12821e84424839509120d9c5058fe2888f372c7e2801315520d4e50586c883bb051448780030c120f147e28fcb03ba0f3c10784e91d5506062448506828b05143058180845308bc04d41a58d4623620c5c48104510606006890f000606044778a15090200240068dbf200e02c42a5818b034a3e940fa8fa9045324ac297822912a9069624080730c721a740d2892b0a5e2364114c22f04ed06962398fa909ea131447b8b2d1279060647788ab1f4105d68028504828b243c03d8003030205d40d28633140205140108013003a062c41d8447131a2f1c307860920ba371a0a2c633140214cc24087a1208a282c21586fb1f4a05147df892b0a5e135482e41a5921e000c03d818102ea18bc4a0856314020084009801d031736fc2a58ea082eb18cc500817509da004c00e8dc10a963a8a0bac60b02e90606487807b000606fc0c085330c16159c2b68013003a062c0d2846f183e0d4c6c441a588e63abc11481f5034915b629987a10f2a282c11e82c710ee1f8410684010c36287441d90631fae001446188328acf18cc305853308e625042f9869d0ac600742b3856d0fb625e430484011d6618ac495852f06f915b612888330ea61fac19c82cf06f9159e00989410a9618240e181c51ba60ab42b645638a661e7482282c7103210ac256c4010a0906961078eb306d61f6a0c5c0130a9623bc6e7867b1b9e37440fa87f11ba5060630581810c6606942b184ad0315158e0c5801d078a3aaa0d2c6330a96062c0098dcb015206920c5c7a1141621dc4248fc702960f7c7f441818902250434e832f0ac63aac00e87a11092062c1df86a903ae403430482691f96060440a88d88ac7152c6e5808f04d218240178fca8a97040426789e103f602d401f450581ae1c5431544ed941613b2256c013095905d6317894102e913b63198a011f5d13a600e823c895b00746c2446f84a220cc2fa83df05e21cac2e482cf05650f660a683d90d5910ce498807a880f12747e743db86d6396a1bdc8c500f50db64418698868b182c71b41dd9f8a015c7e3416582ba23d2023c60b1f41000e487800300f6011c0b28a15001a06fc0ee86090c1623147d443298aa226ca160c6330ede22fc256427f8a4a269a124c4070581068e1f79013072d011e02381650c1618cc50081a3121e000c03d80c70e2609247228c7718ea396471d83df0866396a124c1bf121e000c03d81dd0c66280446a82690c12398c71f8e4b041e10241ef85630ed9077631982f50a0223540cc876f095a09244058551097a0f7c3d689a112e10596487800300f60bd428088d5037e05920d1c60b03b90596197869d02ca068c15384ad11b241742a8894d177220520eec003121e01ec46a850105ea07743198269044a1dfc419880b0ede23141ed41dd837e250434e816503460a9c256905d11b200b41bd862a834725040b184ec82cb18bc3138753068a1cda023c60b008d058e37f850c808f243c001807b008e390c46a82f50702250431984bd10161dbc2b34047808e243c001807b0bea17cc2f5890f037e235428082f50592202c1a287710ede0acc45282e10d5e0cb42a3873b04fe161445080ca808f243c001807b0032235417a8269008e18cc500883b1f421a5c804900d1092083410781d70e5a3f1a023c83b1d56066445240038c16000c4878163008e16240b2831d00ae285400480130652068c508857f140e1ffc44f860904d2398c13284e3060a208c237854b0a09068e6f987ab1bf50596721800900260e140d18a07213e391a023c1630006011c00681651ae20db46b7416582c6000c1f2800d1c6e07740b241a3893a38da023c1630006243c0238d71037e35cc50a8057063a35bc6bb8967140d011e001858902c6243c27481111766011c24e8e371c8637d400e8a07034515fe02b831d1c7a37cc00e8a0a8347015c72341638c16068c0b180030b12243c0068009093a36fc18e8d8100ae371411287bb085618245548dc7060a0bee17d884486db12941b6841f06cd15b6131826704d20b740d5902d0415068e305800302c6243c0d181d900321e4440182250ca6410a0d1c49d034600641c281bf090215b402b831d097a2aa43cd822520860b742a0894a8adb00641c28dbf140e0cbc6e741a380321e5480281a30a2f07643c88803011e09a4131828b044a07220d1c0570e9637620b1c60b02c60f94001416382c60034001811117660e140df8047093a3a841128aa9065e3e943dd842b0c123ea43b782490345139627280ee89d313ec0ce84dd0699058e50a81628233006408c44598d8209920b1c90f0006058c1f2cbc705fa13442c4838a823308941f29043023241120b1c163070a116419784e888b3105c24087ab044a) (q (ReplayFast.packedGroup 6 0x42bc14984fb09ba0a6424d81e280af01541c08057019638e410e81cb1c560cbc72886091caa138c182848305fa15ec6b9820f13561ffc36a84d8843b015402b835f0005015e02a8057068e0eec20c800d07ca08741c0832f00f600640068225042a282c7f643e587020cbc09c805507c910661c0832f1f623dac7d784e305fa1f2c6e043bb868e015420c83ba843b247c234848309d20872234c4d108d1106602a8609001a0e04197813907cb3a547c283c1802e282a1ddc6091ed50d1e02a80570395080e5058fea80af04e4389834706be080c00b810b1416015c7c2439f8d0636121a3c90f001a00247d983e51b810ae62888622842b0b9482142039d0a042c74a41b79ea203763048f26800738ac0018e1a819738e40068e1a80ab142c49488a9036e015406581730406003406e420380aa032c0db82fb07d204e4101817308720ee411281450325080e1e08172836f032c09c869b07d2067425183bb09a213741518299083214244b7827681bb18240cd40cb873e2a5449483e5019603741018347036d032e02a8a9507d22ecc272892900f613dc0ce84d109ba0d3455084a10b02149406580f7057208543048ea7001a3a3215cc92900aa14b415c45439c46003471f452d833a12d4000815f01be1f3442c88bd178d13de54a8bb309ca067425184d109ba0a8c14c849b8a1207aa21cc96513610f061e0810b12b10f06006800b03c6284a1dccf3f001237220b9c9ed02e50ae618e82b9001a26f218ece15001a389a17dc2fb1ad600346b742fb8012002c70b42d9801235b210ac2151d210a565d185750e11066e41e8f3c83272a5403d417383263c8a0a2c5371445037613e82030272098c19c82b306d2037423382f680ab22a402a819b0216051430489291c45051602a81731552066c08581bf07d2285402b80c70f3601ec05e894b028a0b7479e8e81052a01da05ecaa909c60c1417d84830872126c05e414587d2031c03d879b021606fc4a582dd028a3a3404f8e88828b1a5c03b8a05052a3d7a02ac92900aa0e040a2833503360f0415c84f71cc61eac71f4145833618240a28381065e04e402a819b1bfe398c3208e3e80ab01540cd84f707020cd41e08019063a0b6479e431d844a00641f48a0b20863ff4172837a821f043c20985bd16c101560a2805485b3281c7af414585b228041e68675077101561f4831d033601545078381065e0fa418e819b0032281c0a24055833606742968609096a0fa40df8fc30a862a5402a45438a6e1aec4f387ce8a5b00643ce8a071032182426e84d107020cbc1f4831d037e3ff416089dd00aa083449a8ba313fa1c22231c4a711310bee18284e3090615ec17d42c5858a118a283c741115d13de304819a89db094c0e841b7836e09f410189d706220bda0f5c277045a07aa26cc48309b213a624d838a89b3120c3aa83b687770eec1dc84d10715133604f8e1e893f0574328446f92ee01ea0cdc8a9033511a635785b088c7217c4044447885620220cdc49f03350a4e0ce84a3096a0a4a16ac5f505a90f3e3bc89f0873709344834247809613320efc24703bd02f61cd80bc875700041d5413382660f3a222c62f0fd5106623185ac882717d44f443d1849a2742085c1a102150ade246856484ff14dc822419b83960fa418e819b1c2a3cc473f82c100f612741f4831d1cfe385400b82b7090e09fc10e42b79e460fa418e838509a20adc19783b91e5610ac1c587470a86106215bc4dd09a20f441eb841283370fa40e5844700f606741f4831d070a1344271832f088a1eac23483c109320f3415b819b0e4e2622234ce911eea0b047134445888a3a62223c19d088e134448f838a888f2f1c10e83b909ba13441f4831d07a2104a10ec483090e0edc28c854d0a86176a0e5c929094618340ce84d1043a0adc0e583b5088e19f44144447876a074422386110cea213a223c6df0d11072e1dc81cb0c1e1874427867703a1072e5bd8687039617ac311408381060482222cf99058238ba209c32d02a21a52160c2e51389084e02585cd02aa150c291418b81621204319876f0316235417a84470e120a042a086650e6d077613b822f0d3e23620a2c6091d8d042e001810b13de0512085c003028a013c83e81dd00120034001810b11de0b020eec10b0426051423481dd0583182c6df41dd828a2354140848105ea243c6e089410a820772109c10b028a000c48784130c16084c22281d90026235428082f504d20a2c304889f0ff21ffc401885d0392088447782c11fa5104e209846f0289068e20081a288df076400987d711a9104e237860b028a000c088871311aa0a0426c88ef1896374462684131b9d136646a82730902013c0a684d5831212de1be85dc88df000c487860b11de372a222cfc505ea18242228fe48427375c6e6894111aa3774134820f04251116342844488d313dc46a4447809e053435e433389122e6a085c145000623540278a97029a042c05885470aa20624526806b065a0ccc23489da832b08343844145800605140ca83671156003447784b6832b28543058194872b1e7440c88e101aa0b7424482090d4a27e2122c7a110924024515900c83fb18bc06a87530912136433341dd92be371a0cac19511de000a0cac1fd03ba09140ca8dbf00260e141978a0b1f4906561c2832f097a18cc3d58dcf0026) (ReplayFast.packedGroup 6 0x181c22e8dc684d701ec30388d11b8e09ac75343b9885e130c2138af500f60ee422ec04b029a128c2de818908b913de172857a89d31284004827100a6138e30385971b8d111e2cb8446894309c448780530036181c7d88bc3141610047df860504790a8630389831c7d073e15482af053e0a82029c27100a6016400481cf0c0e260c6f041cf8012073c30389831af1073e4c18009121e28540e786071bb637b4250826e839f002450a86071bb637b46f3842f0a622bd41078645098608846c581cf05520a7c3fa405380b2260c029447184d20b740d84053942a08c402942fb93c6082a118c37f066a0c7a029c27104621634138823100a6181c7fb84711d81014e1388231142a014c06982fb0c8201ea029c271003608c450a86071fee3fec107814700a63c4a17dc4e90d2e217c27b858109c508c602c898304e20d6c17d861906fe181c72a8d791cc617dc8318e6b0a6216e41188dfe85f709c430c835b0036285430382fb061210ca17dcddb1fd63fcc17d82311d750bee10781470b722b0c03d852514e90a86549861704ed09c613882fb0542159c7d18983121e3ea47d085971f5614c43078871200a21641f983f10856100455e850504421d247d2460f87962cac750826b896a040413542a180120dfc02c85f71b9a418c6ea835b1b9614c43078dd305560a845a782671ba2373c16e820f098d183e02c835b06fe17dc8318dd51ae225dc02c8dcb0a6201ec172857b1b060aa40ea8985044220640f790290db62caa2bdc4c510cd10e66e9857b1b950bee138800907020aec48789830d060bec6e18dc7088e25dc6c885330df61f9c30783b905ca11fc413822112fa10e2307c94112bd165e85784810946117614c81ea84e311743078e3704e218642cb8e4684e3391450a8e4d06b6390c2988e4b00b235c43008df5055225fc138820d0732391a307c98308ba243c15d8e391c760e0471f860f1c8214c43418d6f0c0237cc4be822108fe25dc703460f921e0e0484f89ac88bb177422e860f0c4e3e8a320c14d0c820a8c14c81cd04be194446385ab0319190601d8247043e0c4418b82608c4f3f5431386191f9d189e02c8dcd001e083c0a389311df9183e4c1860e83db410c806822103d9183e22e85dd0c1e3eac36c8fa91d421efc298890f1f41183e36c805906b6189c498808380f621ac48c82e50c1e020c6c146278c4624c44354165802e0592311cfe10f7e3ad2307cfcb0f7e3aaa22ec9830c1e0aec3418dc30c460aa4170897f04e2083422e8fb48c47177430782bb1f76243c7d683811d4a1876160846e8c23058c517460f857617743078611121e2a4c30e897d05520abc14f822104ee09e413082dd05d2082c3f7807a8c3b1844298881d0d06076c6c0461785d2196a308c90f0d063ec46e0800f121e0e042f5846e8c1f0aec7e186831b92003c48783810c1e0aa4170897f04e2083422e8fc08c1f3aa43de897712a5183636e86d1176117ae17285350f3a0fdc46b87c88bbb42bc25182990e710cde3b783370909128621784a08bb73d9c2ea8e8c8a87181c2a1442589862f621d1c2e70a190c86217801b0f420e8c5e140a38802028a18fc425063e229a066c42f0199018e34e862d0c5619a448289010642018a044c08907e517562618af4892f075c24b43278e0e1b14193895a8b0b0cbc7324337866e16144fd45c98c0e37fa2d8c2e5098d16b61728535098d169e252826e8b1f0e0c31a81768b1b181c72e4589891a13ba2c3c02b0be116062178808860f006c183407f957a08845b7880d00fe169a1adc63506b5020e00787990fc6020a2bfc0591f41014e029907c8a1b07cc286852885cf1a7443d82e706fa1112125c0b904961c222bdc09f1b9d15d60ab82768adb160c2594567801a00246df4565940e1d9a2b1c017002235c20f2c53703c915463038fb08a5b0034296454b9d563acc04f8eae8a8f083c324452d8012370a288c6071fd50d761ae83ad875a114a223c00d00123702191c67107e108ce5d783230fa90796223865483a314d4172880d023e08843ef81d10a721c840eb88d7035640a4134844117b1039e02782331652265407382a9054601244aa839b04ee09e40f244ed85ca24ca115c6071f71013e027814d0312128c2de829904ee08ac276816a8a17130c3e045099f9214c47ef44fb90e240144c244f78c0e3f92274c6071d81138e3038ffa86f3138c1bc44e5905a1712271c2a30532113608b844c85730ae431244cd899a388a0b2c4c50f8205943de44dd8a6a288a268c36109a113661c2890287ff107c1ff44d186e20a6c1f544a189122d2a1c8c84d10be21241c8449b8c163c8a234c6071e7910663038e8c87d7193413143e5870618c484e43e3880202cc03543bb89ce121a07dc04d01f50d7e3038f58868f3d9c1728eda81970a740654305855a1ed216ac72505a90a4e050806a84eb427c717421d801a26a20e5c53103b5046e1f1862a80e310043ca87e120da057c35d811b07d604fc03880868113420404441b791da3faa0cec53102d905460a880d081d303a443a4139809215f42c086bc81bb10ac5a840cb84ea098a02ac8ef00a902f610787d480fb08845b7405780fa048202ac8a90576243c02a80571c3602f44948f50817b02f40e580dc817b3cd409c8e85019602f40db40cb818e01ec09c819d0946))))) (q (q (q (ReplayFast.packedGroup 6 0x3b0c3a682a91ff225fc08dc20d0235045e0068fc51d6e0aa44bf820d041e046c7f141158106015c029800d022a052c7ea82c11dfa09ec367800d022e3f3c308852902c625fc0ea846d0329045e00685c5041e102442e897f07e20a645498525022e231a0a5c1150106015c487805302960dea0b1c00d09d1052e1c080170d9e0034208849508020b047fc833509d1045600b808300ae243c0298fc506f63f9c367800d042a228c1108fe3145e0752041c057121e014c0418577022a1b643a689411d7d045636c8eb68107014c48780570106029c00b84a3022a2354134809f048a3f3a08ac053121e015c04180a7002e1b3c0068697047a282c42f820d1f9e0e540b18114814f42bc31980d3121e014c251828b0532052c03d8703009623540a9831b0662029c5f1414b802e003411e8791092a08342f2820100e1020e00b8fc5001a282c4a08fe280af260c0a581af00ae020c029890f0c0e15446ff82a904a2399c0e781d0835f020c0a580570c0e2c7c36c8dfe810706bc0a5805700a6003400f84c30c0e020c3d088771656260c735408380a600340a58607003e015c3368a0b047a020c7338e63041a188434f8444835f015c48781af130639520d7c6070297015c029890f001a052c0d781b71c9a37d4154803b055e25fc1f5820d1c9214a4135824700f50746135807a836f014c4878057029606bc0db874d070200340e88825033a07ac6fd83351bf9074600685271c021bf40f541b7801a390c6fb82a912fe0834107811b1ca106be0a5805700a6243c0d781b70db237d20dbc6d90e9a01fc6fd41af8db237da0a5c05700a6243c00681b71306052c0d78e4b1cd60e043a688251cc60cd473341af80a6243c02b81b7029613140d78e4d07962c9c57a88710802102421590050a0a391a0d7c053121e015c0db800d02960e043a681af066a399429886010d0635da0d7c053121e015c0db814b06f61d34006898f0df60efc3f388010f461fa40e88e688297260c7218e55070200340a58e53066a06ba0a5c6e50022052a0dbc05700a62c7c0db81ed1c961d3441d8e630bf600aa0f6c1b700ae014c04f81ed1c8e2c7c0f982e71c9107ce00686e50746158a0f6c83b0c9e00aa0dbc05700a6243c7218941035f3944272814b8d0635ca03fc8ed0c5e00ac427405780a6003403f832100fe014c02b82ab04ce0b741318269003600340f6405780fe015c487805302963aec15481d303aa09440eb81f304423fbc17d8dda8297243c02b807f00a6052c7f9800d00362464336807b1fde09441bc82a10405052e0d7800d0d2e21dc3018fef1526188203fc98300a6243c02b807f036e052c0fe86d91d6507f63a68381001a07f4412819d047607ae154897d03a608840f5423b9d8e0cd476441fd801a3b2c154897d09f6074c11086fd03d7075c115414b801a005c309800d0d2e21dc0a58fe112320a1c03d8489091a22641408fdc8297003434b884910ee0e043a6881d02963ff419a8ffe836f260c029805700fe06dc36c8eb30e9a250476341b78e26003400b8697141621dc45c8083036e3f640f586210bf61a7c0fe41eb9a9600347ee848d11d627e425f84b9049106de006801714161a5c42488771076052c22d4083801a184a03fc05700a6243c03f8082835f1b6475d407f802e01fc0068613001a3f2c7f98381123211ba03fc07f01071b644c18eba80ff003400b8697141621dc42488b9035e020c03f41af801a282c2468ba511d6124c1cb847b06da12fc25c84550ad234fc33988388107260c0db8fca80ff260c7f740578c0e014c48781eb0a12015c1cf807f039e3ad4298800d010612340d7823b08023abc2988b4b08f610ac0ba8870810709ec758407f8a120e7c006807b00fe0aa4157803b03a607541f581d7044208ac814879d0c36128203fc07b10d61b3c31180830bd60b9403f439f8db23aaa02bc05303d6243c284839f001a1d34462805689d318443f9862a84571ffc40c84e880af0e0403d85330e0a1bec4c781db0fce1e8c1df87e90a1a0cd4115847f05ca015a286c785055225f44c280a505ca04046f5439f918a0e7a08dc63b05c2046a1cfc053121e07ac284807b0a1a003c25182a9073d143600686eb0bd63fc438c8ebc86db00341b64509801a005c262850d0f7a142452e886b09122452286c4c5002e00341c086e50f7a11bc48c87cf0a660a2c1288ff084f72a4c1bc41eb8d9e014c487800d0db21624307854b03d609ec46a8269048b0034122427b8c2e01ea0f5c6d9001e360c85786cf09460a640f589c904f6143230bceab09e60e543ed460f8b12243c1c0846f1076243c029800d0c1e027c4c783bf0fd2116a307c6d9001a183c505800f073d183e41d86d90c95059628082f50516012c0b2458980a6243c2628017001a128c14587cf00f60bd446a82690c6600343de900d0a4a075c4da83ce8a131b9428487bc8af7260c72e4037806e3f4c00b8612806f3ab401b8fd28aef1b6475645519cd600dc70045279c021c6473442fb8b1215dc4218269200a0bea27dc2a9006e0abc01d83eb1ffd13a64cb89e5041512860078eb10a4e37421dcc7cf0516128a138c28b04a109ae24682e509f62eba115c6831bd1014e138805304d6260c11542a1845a28ba135c05304e20a844c18271121e014c250800909d2154421783b904d6) (ReplayFast.packedGroup 6 0xee4c180370076388c70b80650c0e00dc70c890f1076386c26688ed0055019601b803b1c46181c01d80371c4a385c36c8def1c4600dc4878e1b1c32131457a8b27033a10ac20084091032141470f403b806e00ec03280711db61b64746842700ed01c601b803b00e201de4878f5080e33cf403281cf085e0c8404285da80cb3cf47a4890f1ea2019403d86d91d1a01c4251828b00ee02162cb81e280ef005c3e7899f08a501c629986fb0fce0d1c4134065918a3d2201dc60708e6243c01b8071007601944628f3280cb019422e81e300ee3d046d086571e9501de0f180170dca01dc13d8f4e80ef207454983791ec9019603281cf1d01019603281e3039e3a0c6be8e8503963a3a032c47300ed00ee2398071121e00dc03d8065010a00ec03b81e2810b3cfc7408f351e66122c23f403b806e11cc487807100ca2544042803b01163a0a01dc07b006e0abc15481d50076088405283eb020609dc13c826105ba082c8218819001e40a46d4861b1b45021601b847300ca01de29482a914f63a0a032c037121e01ec038803d12a201640698017098a057c3df847d10de21c481a90890fc2038c06f8827023a0a2c14782ff0146061c0ea822113160214215802916ca01942e68aff04a205a2038c90f00b200dc03885970db201dc7428e83013e1e1c41d407780ee078c0b240779e663cd441d809f0add01c64878059006e165c03d86d900e23a147418d7d136220c2038c07b002e13140af8117094601dc14581e301c601c479a4117898a3ccc0f1874f0f9e09c47a34059806e016471182bb00fb181c70c4059806e0aec02c835f1e8501664988037057601647a48edb06b63d442178a151ece176c154807d03a9016615d816306b6181c02c8037142a3d2c7a085310326073c08b41938bee214c39984010742012c1ec416385760dfc01b85f720c6058c1ad8951022e0aa4157803b053e075413b822104f2055c13080d105ba122423d8b2110e1058e1bf85f720c60aec01b86070145045e3038e8281473b4427b8f4a81173a140ed8d7c80ef243c26283b900f501c63e886fa806f260c0458071006e015436c8076811700dc0518071121e022c2a1801f070a282c303832f1cc5022e0518071006e01541c28e371c861eac723862d066a161a03bc5c91be901c64c18037152a00dc038838500ee028c197890f0db2181c75d8ec70f563a9a03bc03700e20e14051890f00f601dc197801b02c612d426484870a4a045c006808a82c70ee4006860701173f0c0458fb080ef0e141978077001a002427140778036282c03b8510822f1aec50582e51ff9028e24e8036811710bc17289f480e3260c03880370db201541c2808b1d42243c75587ab065e3aba045c0370db201540388eb30c323abc10783031d56027c75a843300aa14dc17284c701163ac2038c037002e01c408b800d0c26003402a8385014603663d5832f1fb1028e00b80551f96028c0e08f0305ca1aec505852501b23f6208bc983006e01c40b183e900aa3ea430c8fd9142a045a0b1c98300aa243c7e540a380aa3f2c0618fe080e300dc36c838501460fa40b1800d00e20b0403d8213065e00341c383e9002e08f408dc20d052901c63d580710235058e01b816300aa0e14239832f080e3e920b1c03701460fa403881178326083c08b85370faa0b9425d411780aa12747d540a3806e01c400b8055070a045c051800d0297282c1978fc6814701541c281c101460e7400683c0814718d4006801701460034505811b80aa0e141978fda822f00dc00b8055121e3e8430c8fc7141600242bf8dca81470b9435d80838a4a013448b4071802e031c061807b00e2015403b86cf0b2e00242b38619087101de00b879d047a206403b828b04c6099c13482dd201a125c1054077841a005c3ca906d0d2e217c0af87cf00ee12d41008487010a149405089bf07e204fc826407181862aa402a8a15088e0d4a02bc8c700ae1942029c05500a5015e2a689b280a73ea44858ea0806f00dc02b80530db237e2029c057006e014c303857a80a7260c01b80571c8a231402b803700e239144878e4f01a6014c0068957010610ac43a8b650b5e1d343768e588107393c82280110d0635d203fc00d141501c602b803700e2391458f858c80e3015c48780371c9e014c3a6807f1cb100de02b890f00a600dc0418071130600347f28ec10552074c0ea81d70442046c4bf822b1fee083442e80a30c5501c64c1890f00ae020c0388053006e045c217801b001a3fec13f807b02363fdc316869d0be6052c2948de10786291420087f30cd5052e1518299145e1844116844c80e3020c01b801b00ae243c029800d163e3f94038807b11aa09a408d82451fed046e217896c80e310bc00d865f139e08f4100820d00e1029e05c87088107181c01bc05700a600340418037014e015c041890f00a6045c0a58983001a3b04154874d12fe046c7fb414b9306045c1c0800d0c3a3fea08bc9831fc9045675b80a91fc9029e02b8083014e2c7c7e940a78106015c4878115163e029c7f241158db2260c760408380ae04542bb8053121e015c08a81170702020c19a86d90e9a3afa041c053121e015c0418115022e052c0b181cf12fa0884154890f0d9e01ec01e80a50a6e0b6c30681ee82c7014c02b86cf0e9a3afc34181631b0e100410e414b801a)) (q (ReplayFast.packedGroup 6 0x3c94462807b0cf6016a030c02900ca00dc15d8f2480b72504795402d805200dc0328f25005a00a401b808d005200dc798853107d23cb40328f250702016c791848d033e0a1c5a5840910e210ac7959005099625dc32a82e500f5016e032803700523c942878f308053019406f802900b6243c7a0883305020b7417a860920823b447a488190a6606043d7405b84a20a2c41982dd050207a430481d71e921c1c3d7890d00b6018206fc381005212f401480db806e00b6462883304a20a0419c82f706d20c4c06880c9095612bc1c5802d01d20aca016c0a9039a1be41a64029805a019406d8f47005218cc4878f41090218247a48a010a5e24ac7998277091a002c3518da120ba024421580df16923b42016c06501b63d1c0148633121e3d0400c8037090218247a48a010a5e24ac3b78f3304ee123435184f311b24174768802d0856022c0d1862a81b700a441d890f01b63d3c15d8f35177a01ec070800b1b46120448786091ea225040488bc70a820bb474240e180321baa06fc2f50a022a5c194865081b700a431982bb121e006406f86091ec625043b7808b00f6307c06d40df805220ec15d890f177a01ec60f801901b6182479e819b0a05036e240852f125609dc054876f0a6618cc4a086a30c7a236482e82dd044210ac2298b8f1361028e4f584230cc612a420f832d0912100401b863307161dc4467828d0d1e1a8c2c885a5046e01ec17988c681170bd431e402980ca028c0148f471e9614c40458f33018f12340cf8287169610042048871085605d47a240bb8a620fb2045c06500523d1c7a580a30a620c7c7a2806501120b944988ed081131244820402981460aec30480bb00523cf47b1848d104a2d2c120819a80530e041f480a912560cbc0148083983e11ba014c0c70a620fa44d880db01061d04014814d00f60b9404540298106073413489b10a62006414b8489091a059c1128d9f085600a404440db9e72002c6d340c78a62006440240bb81460aec7b28f3f091a0e0405d8f6111b62d3a05dc6bf1e7d029634e862d0691028e03280590c12028c0528381121e3d4c7a8822501523a144bb807b12a2288a052c60900323d1c7a58f411e663d24112863501261d9c3a0804d014a3a0c0a0800b1256368405d84dd1da102ee2de814d031209dc05c870900d60834200904b13b902960cc802f05ba09a482081f7111e2042051c0650c120dfc051890f1ea217dc2f889eb0cc6108c20f84d7051a19d422183d5057d028e1818f4080cb016401b85d3006e00ec01b860b00ca028c052842f0ede12f438387ad000a1bbc25a80eb156623442928a031d99029603280a30c1600dc23a8f268147182c03280371e62028c21786070a623cbc1f9885b103620cc14082dd0f8e2432051c0370c1601942c78f2680cb016401b85d30146019431983a700b200dc3058f23011a0fa401d876f014a0d44376894d13420c843b786ed06a21a7484f8f231e5a12340b9892b0a5e02441be88151cfe18ec12184c3096624da052cf2d1e5618f433d82f51d99028e50a80648107232c79d406580b200dc03280a30ba6020c31a86cf00360f943058f231e623cb4795848d0e82029473f84c316e621bc438886d2112401444781f70d6209a4132826305ba0a2c105820901c2089c111821101b502963a082ad005e066413482dd0d6e22cc26585710e3e013429287650b8e1bd420d84da8107182c24d80831e623c9c246842f1695028e032803701460c0c30c860b01063cc47938f2b0a6210bc3a083f310b6206c39082dd0332175473f40a380b200dc2e940838c163cb203ec3f907ba0cb202cc49d00b1019601b803a80b3015403e8f33006e272c7a28083121e3d042048059070a418c3b784731216031c22c80651da20b740af82d501461c5a041c07d00aa3d2c01b89cb1e4a089402c8473121601940528f410c6a070476880831445029602a8f4b044a0fa40a28ed1021e247c7a380a502362772052c91f07d201547a28f3310221e8c1488a050a0e002c1068da1174602ec384407d806e016403e86330ede0e1483189cb1216031c22c82dd0c163c8c7958e7f1d9a05dc0af83370a4a154c4ec8f268147149419b407d806e182c03e808d921e3c9a045c15f20e901f601b89cb0c163cac7918f31003610bc2048a1b10ae215442d885f206a20fc148881b0f462c4c6ce80371e46272c795840900b2242c73f80771e5a1d0428386430d2201f41058145011a0b7424f8ecc80fb08343a08221040215c438f85250a6e1d9424384850f6e3b3434684d3057e2e8a03bc055082d016602a803b12123c9201dc60b11c500de01b803b13060162038c5310f7100ee24e8037806e00ec4c180711c46387402a807c80e300dc01d807100ee1b640324077806e00ec03b8f37130601c47a1890f0116177476a8f4d01a63d6c1608a7b03c5022e03b803b006e01c4042c8c51e8501de038803700aa2a5403b890f1e8101de02a8f3300ee3d2c554808500aa005c2b2407780aa3b4479982c1028a17a40f14071930600dc2348037130601c436c841880e300dc4c1807100ee243c473407780ee0fa4217807b0116078c30385971ece0d1c4fa408b885e1a5c2ce85e9011501de03b845d03c501de22e8077085e1a5c045c39111c901de0e088e680e300dc4c1803b06bd019674380551d05) (q (ReplayFast.packedGroup 6 0x42c7ea823d141608347e787430c760914316811b04d2014477e8c1d0ebd015e02b8133070a182406c808880af0e1402b900701b5015e1c2800d029600343ce88190f560e140858367065e22a47578fdb1c8e410416082dd00f6015c13340359152008c30581451e8622a401a8383025900d64548f4100d200d47a3808502ee0ac42688f49013e3d1406a837d091219bc20080c6810b22a400180491e8200d47a380691d060074042852f01961dbc08487ad0f4212d443b83f71162149454b8ed0818f16444d78ed0806b01a445480c7010a0ab4017876f20c21bbc1348034818f22a4034848d00063a0c00e80850316014c6d0855d1e8901a64548f4b00d23a0c0638f4705620212034c8a91e9614c400e80c71e8e0214034879d0f4201cc44e884907263d12034c069050228a2034c0030092002c12888331b420ce416e80b1014e01a40a4c15705ed031e29888a9018d05164548385025b401c00141099152000c00581a31b4100c6156803081ef029c0a68ba300d602e40d740d783ae02b205fc28108c60b52053c0a704e6042423340ad801a276c0968850813b1a7406b8351051206cc04e4053890224ac29781dc808f01240a681890329008e48780230052011c454800302160d1400c82250c163eac0298fa30a6218240b4892b015a3e941978005017e03dc039413184d2241410689c281ef029c2b340bf9152000c08581bf007a01ec49682e5129a423449940a78b7a05340c4827706fa029a056c10b1f5614c46918d27044a01de107874b0c8a206440b8431085a2174814881b00ea102c298847d050e13f4449835711e21d04263892505c6234a029c8a90006042c1a2860b1f5608941c2860902d2014c0a2807b065e043c7d2820f0e9620443fb8291135636fc49580770b7a09dc7d387410a8e1004025814d02f10286454807a813701a409f811f0a7a1f8c106885b064501ce05f87a10f3a04c2011c3670052061c464802302d100c64bd826701ea1ed40c182f68047182c7d1810b1f563e842988049004600bc156819904d225ec16e809b034e03dc06081490ace36fc03481d9014206ac18080308047182c7d18fa102163eac2988073200e058c01180b1027223e40568639165a1a7449f40ad91523e941078927035e095c056893e835f087c21b831104c9058e0b1810b1f56159c50580bf0f421e747d281318856217c40c81310a0902d605a8266827300f409c80990ab1069e02481a6816b25ec05a41a7816202d20c3c029030d02d60d3809b020e02d20d3c235067902d617b8277045e273204dc4cf0bce0bda045c481125609dc0d180b5045e236404d869f0115068e4d7848104ee02d4114419d865e3fda045c6330ede022a05bc32d016e0f9a0cdd05d0d420d920cac92b0b7a053425b41938eb611dc55041879152182c7994099809602c42248098830301242d140fd8c6603f4407855a824314cc090417785e20a9413340e18c6603820b4c6090c163ea2010c021003a3ad20b3c021003239320b2c02115d9058e01084e08293008426f4131880201d208dc2e5200a216426581e4822f04cc26c890a821f0a9c081c2ef04cd03e62a983ba81df243c1c280070776139c07c813101dd03e61dd87a709ce157c58a40eb8032004c6bd40e38042038a074c0210026372a073c2e50a6e0ef2070c77301c1038e00c8e4481c3145439e4029942a00a206fc019002635e206ec4a514c100a624e802881b7008400e88c081470b74220408d81ae16cc1a840898c162292014c23104b6243c02282bb01120dfc304860b011a401c01480a31fb602ec7e340a384da10041bf9007041e028c7218fcd1f921d2c3a0904a81471524219408d9156182c30482bb011a00a67e98fcf1f8a00a4722408d8c1617dc15d8089011a373c7e3801300121b0c219408d8c160224107808d1c861ca46e5408d8112083c305843f0112083c30586090e9620443fb89ab0052374a044c8ab000502160df860900763d22032c6090c163f82030c0490d79016e01b831c80b300dc4a3402d9e5200ae07380368053000c112820f0e9615ac40c881110ba40a4148802b005210044f5826d030a287c6e6402b8006083c1f485f7005637541f0826d14c2107c200858309520cb40d383f108421ddc21585250d221a3431286ff10d6231c1e8826280570f344f586630b0612a420f838b09ae0eda014c54707e21d0429880f91bbd000e01480371c2a000c70e80550291000e01b80291c2a0524001802d11ba20ec014802b1c2d000e0148037005a243c0518002805b00b406d802900b200a470b8e211c4a14c41418e1f0052385c01583f480b3243c70d402d80523894487850f1c3500a602c806500523d0c01b8f29005a243c7a689411eaa12041c08225142a3cdc20484bd013e3d64297892b04ee18cc2a0876f0d460b7406e8686805b0164014802d121e3d32016c02900b201947a18381006e3ca40168833050218247ac832f144d00b602c80291eb60fa40328f43070200dc7948225005a36944bb807b04822dba016c02900b200dc7948f5b005a3cdc7ab822500160fa402d807b12a20b9408c81ef011210ac3b286ed1ea9016e02c806500520212016c05900ca00a415d8f42805300b403280370052016c46e8f2480b700a401b808d0052019401b802d1e5a018479183e9006e) (ReplayFast.packedGroup 6 0x389c04e8e2d00e20362069c09d1c5a243c71580731c4e38bc03880830cf638141418531153238d2038c07300e2389a039c90f00e5026e4868289183a23543b040739c560aec04d825b000601cc6f884eb033200bc6b682dd04d200240d886191c5d01ce2fb837f013a38b406980730c32418c7178e3501760b6450540df81c602747168e0501be21c442c8681128238ba06fc09d1c5a186c038808281b702747168531050638bc06d808d0005036e006809d104a38b2059c00d013a38b413182690166209471440b3813a38b4298819f08020a0c7178605056d01c6059809d1c5a1c1c2c78e2b01b6066415682dd0de21bbc25a876500e21dbc71a40db929e036c714858f1c561c1c1c3809d1c5a037c6f881b5086a35b41df8be503f2000c2b987f11c5d036e4a7838701be036c071c90f1c55037e012805a81b7027471688dd105d02ce71980b3013a38b41c0890f1c560cd471784bd1c6a20cc12882dd0226221c107800281b319b404140c784ee0b3c1f540838106004c718409d80aa38a404e82f8816b0e1419a8064813b02746b6849d1c4e002c02a8e29002a0e141978e2f121e281c715409d813a03bc6f880b51152000a05ac9cb1c5e083c24e8e27001a027471a80551c52007c0a38a951c09027602a808f013a1ae401b8e29016a28542df40b58d7200dc047809d00aa38a400f8df1018e02d471540c78d7200dc047809d00aa38a400f8df100020e140638555081209d2063c055011e1ae401b809a816b03e417c409d8106023c04e849d1c4d0276047809d018638aa04ec08f070a427c7178387013a281a059c6071c51027604786b900b5026e17c8e28811f22a40858002811b17fc1e340899ef22d747be40859f12181c7bb4083837200da03bc3610536041c0788b3701d901ce00f80631c5101a6046853a80cb129c2fa85e3064d018e00d80171d2501761fd83fc80a31024299878f0752115a024c70d1ed100d67c080218c0e3e7a00cc7ed1c69004e0248609006a042c0108381121e0064009800900c6019403480511caa08943e58feb066a18b42f9869d0c2202d44ef826080a301740048013021639ac02880731cc501460858e6b041e014444381f11ccd01a60048013121e0e0419780690a2e0024009810b1152395c728820f028e0dea034c05d07020cbc00480130216023c3d08a0b04d221dc2c28287104a12243d78e6080cb008401a804900c6006430480550702019472e8225141a083c0ce4065921e01541c0832f00ca393c3e58fe280cb0e04197805500ba042c72f8e59041e01441ed406380320e04014832f00ba1a4c71e405d844a00240ec8013011e1e748218269100e0b7452881c88033243c304810b070222a400c800d00ba018c03282fd178e25dc25a842b00f6234472a8ff30f0621f2032c90f01be376c6bc810b1bda01cc2e0820f1bcd018e006890f02160e0445480a9065e018c17e8bc712ee12d4215807b11a2210450583f70a6a3fb2031c381065e003448780631bb21e2c6b94063815206fc4b38381065e00340318225001a042c50590431bd20b74412826505023792031ca0b1aed017600c800d121e182402a8381115201746f08e5d1fca2f1c4bb842b023201ea02ec055121e00340858381115202a4197805d178e25dc215807b00c61dac08c811480c7393c72f82c51bf101760858d751bae378c6ee820f0e960dac4088ddf0522141a00cc90f0c12042c1c088a9003201740318dc701063ec2031c4991bb6143c6f6405d80aa3ee424c8de08033243c3048381015200641978029021601541c0805d044a018c4bb83d712a602844c78fb314463a8a031c2250216310c6e48dc1188e3714298807680bb0e0402e849912ee0f5c71c898f1c0d01766b78d7b0a1e35ca00cc0a9121e042c02a8381065e017400c80651bba018c5054065844a01541c088a9093225dc7dd8ea500f6254c5114063805214b202ec0550cfe38ea024c8ef0041011e05880490a6e0b9404d4035804222a4011c8ef000500864878023006a042c30580210d4e011c044815b0e0e018c14086cb09120172031c019003a03a472180691d55017600689f9141608f420086051f8d011e011860b006a018c010800d021622a4128828110660ce416e8075091212ac04e81c3038a01740428bad050e01ec0b38065008e3f6a04ec10b1416410c2018fdb0442027403240759132052406840638046182c01a80210c1202fc03a8fd30fe21c1c7e78573077e015e006823d0ac21b82010c0210112015c7e28fc9091a003408580b31f8e1b24031886b025611ec0e181c50109018e495832f000a18b434e810b029a011c05381891c860df405a802f00c502ce246810b1f9a003410787410b8208cc7218033009224ac0a685bd031209dc059806b08020e5c0b08546816b042c0984051841e26ac18685068043182402b810b00a20064009801d038e01d40108fdf1fba39246e88eb10a6204e480382ad125d00860e281c3001a042c042848d1152186c475828700f612d40b38021060a0192042c87110da40143fb88b5041501d600e8609021605940718fd31d5a01a602480b1055a02d2028c609001a042c3d0885f00a201a47ef807500e610247eb4069801a1e8442488770f3a22dc4758ba5091a13fc143812b13f215146a6852b04910146006879500ae)))) (q (q (ReplayFast.packedGroup 6 0x3ddc3038f890f4e12142418e950a4a169425a84d3003e15c438e832b0e6a167c1d9884d00de011c34d816f0c7d01be74a806d8d2e016a033c02f08e20662031c8790036018602d8047803a401a021c01d000d00fe0398f82803b22a400e4005800a280a00ec013070600fc03d801d06fe0e0402180470006016c030807700c6019c7b58f77001a19b47c3860705623e22033c383007e01ec02180470006007402d806100ee018c16e837f070214cc0338f69085e181c2e18f7302ba0ab41c7406780c60b7400e8381001a0c24036840108123dec0028101099e019a036c53307e2081442d84890fc6047c09f88e880c70e1400e837f070217b400283831eda3de4006806280cf0df4036806f017215d2031cf83085e006c33c87a10fba217c17582f107de286c13b84011f1a166c1be90aa80c3016c16e838506fe0e040028383210a065c031815f00c23db47bc8f83001a10bc44481430f22217c09f903507de021c200829280c30e0c1c0837f070a0b740cb806300c208840af80671ed63ddc006866d0986218c7c387cf12363e2c14584f505e206941f5406180c2019c7b5800d2085019e29984270d7600347b440619eda3de43be8f82808f010c01f804706c6019c12f806106e20d8c0588005073609341bb8bc10202025c42885b506de117c06740678086011c01f826303f60dc41b185b700ce0d2c080895480e710247c6406781820602030c5b7045e02c4002879312a9011e023826300c20b3416585b680c30ce41ba827706220602023c0b1000a0c3c023877b067a09da023c2d305a216da021c383007e01ec1c2801d04ce09941648043005a019c02d80b100c2011c13b831706320602023c385003a019c02d8267016201841c18f8307023de41bf8f6d04ca0b2400280471f2602440cb89550736007c1b980ac80cf0e1400e837f1eda00341c18f8307023de4217801b04ca09a41c2801d000a17bc1c185a10cf2402442f85250fba08341f783cf080202e4036404384ca09a41338383007e01ec00e837f07020014021853300ce065c04080851ed20034039805b002e26fc163812f201101ce16480b100c201cc4aa4061800a0182042c081003a019c0cb8383007e01ec021837f084e016c47980471eea062c3864081803a019c1c1803f00f6010c1338381000a000c7928607008e3cbc79882a70115019e1c1803f00f6010c00e83810332019c4718f2480cf099c15281990a6609941648385003a0dfc1c0838300ce3da47bf800d01023e0401e84ec810307d47bd837d11c213e4044407386fe0e1400e83811ed20034134838304420dcc42880470efe10047c08f7b11c20222033c267054a066413282c9003a0dfc0338f7315d210ac217805b201e0dcc26086710f1d019e0cc8265003a0034336860705023e6a021c383007e01ec1328267003a0e04793804303320212021c01d06fe0e0c7b5800d07023ddc164828b000a065c26187cf00b602c4021806186820d0c04b404387020e0c00e8f77032e007c1bf8f6b001a09a44aa837301ae403201fc385003a0dfc1c080050706019c03080030026016c01f8f831ed63ddc006801b008601cc292808104ce066409e828b032e05742854081870600742f7804306fe3dac006800505ba053405381371f0a2a8c0d8844f0a4501ce030800300260e0c1c2801d007e010c1bf8f6b001a0e047bb8f83000a16e40cb814d01ee0ac447482ad0b06222c2594043803a0e0c1c08084807f0e1400e85ef00c2004c02d800306fe0e04002803f1eda3da421780431ede181c1078f7300e60fcc42d885f204e1e8c10482dd03321b4c74840738a4a14c47ba82f50b2a1962021c005014d00fe00e85ef00c2004c02d800300ce0e04002803f0086029c7bd4043801a1024107804308561a2c34884210102282a021c00d0e8e0ccc039403f80c2000c006801d0026016c1908385003a0184009805b000600fc134804280e71ec41078b9310a9010e00d800d0b42403411e8a0b1092075c106872d1f1900fe0308385003a004c02d8003001a0dfc1c0800504c6099460e83390642020c14e8277017207ec0398043007e148444c856d01ed01ce00280a701350186033801d06fe00141c180b1201e025c21585b502fe01cc1b8809505ba0494030816b08021184106825306fa010c21483bf08be05441348013202e3c9c5a18f6a812b01cc03380050162025c0bf900f029a0dc41bf8005070604ec030816b0afa11841be842880e7019c00280b1012e05fc0398265155e09dc0a98317030101ce03380050162025c0bf900f0b6a27342f7838507020bd4174812504ee01840c0821f069e1974344810d01560dbc14e870b09e21bc2033c5ef070a0074002838300e602741b88369155e08dc17a8099027202dc10f80b300c204dc1a7865d02f6025408686870b6e019c38040b380e600741b8823701322abc0028155016502de039801d06e208dc04c80b1155e00140368a4d0b1602ce09280b7021a16dc1e888fa813b01cc00e824b046e09dc174815311fe0602041ca9b1f2101ce1a08102803b17b40f3802a802f005c00e805a80e309f44e3405b81a601cc713890f1c56027471680710106016c71a853101b6067c71484010c0e38cc454892b000602cc31582a706f9016e0398e2700b638a446280de80b701cc069808d00b6) (ReplayFast.packedGroup 6 0x3b84031909f01aa0e0c244802f0a662eb42c8887108020172031c04d1ed2003c246890f005e1644200804d1ed2003c487802f0a6612345d6887100bb21641f9842b02e901362d38f79009a013e0028ee0809b09bc24480fb005e14cc23d88710bfa0dfc831811b1f01012e026802f009e3da4025800912c636c2027c533001a1e8443b861b1efa00343cc87e302560fdc41982810145013646f8f2513963de407d8f69001a1074318804d022211cc0a08f7d0c620e0c84f854f00b9012e07d85fd0d8600ba015c1b90055001e2048733080a115a002c005009e2e0c009802e800b00140358467029a012c2de818904c60b3413b4005952a0fa4035889900ca160c1b8836308ce147446a804b20fa001c03180050a3e15642d485d108520df4127870880d70534025827304f2062413b806506c62a5403683e9029a012c03585d70bbe173c0828071031a05ac10b8931085101c62e785d706620d52035c06d018a0534025806b026e01c4023817b0c7d01c603680c507d201ac025814d026e24c413c836300e201bc462817d000e17bc09a80730bb2112c35188150d1501ce09a85ed0bde0d3c1b1832d024e11842358a4d0a261a2a038c04b029a04dc463863f0a4600740f080a70ea101ae49883e900da2a5403585ab0ca2097c2d285d10afa03140a6804b0852029c07a863e80d715f41968559069e107c035850080db2a54504807100de01b2038c27904e601dc0a6804b0b062e8c032818906fa087a036ca0904f209cc1f4814d009601b449884d5050209e4139814d009612cc0c485df04ee10a4032406d94120a040368931096501b61f48a0904f209cc0a6804b0bbe12a428d85190d5a10a40c4837d04ee1c2412c825d0c5101ae062814d04be231c328857d0b56039421489b30bbe011c31f4065829a012c03582551745018e1318467059a226428e826500ee012c072908b003a011c0f080f7014e1d443e9404f80ee013c01b40518d9a0b743e34033a05221743f2853306b210f4413815f08fa2eb4216843108160b7c08e84fd0245003e0078f2d078e003c2fc8f2c801f018c7b8800f006636e40048051005e019423c8f7c80cb18e400a83c30af21e7422d8401103220d42828f8f08561e5a031c619001d00ce0078033001a258c7b84033806600bc028c00f0c72116c0494033801e18b431c80331f1e116c079403380663df41c08977183e3ba2019c0331f3a03340304033801e18647b880511efa0c8402d8053006501464a0800f80a23df4487802f1f2a018c7b8840900aa3e3c0068381041e003c0c789770ffe227477490332036191c29982bd03be115a007c0551f1e3dc4477805b121e00bc7ca8409001e0b1c4628ee880c7014415d8f7c80a3243c7ca820f005e018c774806d1f1e01443308f71103228543ea8f9c80c7181c7cd802f1f2a01947ce8063142a3e3c7b8800d08120c842bc805b008e36e2032c6071f363e54032820f00de36e40048015158501b63d5849d1ee1019610782dd0332043c132826900ca1ffc81981ad1ee200242fb8db9061602ec7c740658096099c557885d0ca2231c2de814d0b5626cc292827707c60fc2031c5570c29011637d802e8067181c7cd402f80e201147b580331f0601547bb80bf005d00ce01980451ed500ce031803300da3e1a019c06300ca02047938073011200ca039c8c500c702047938f77005e01cc031806f006501ce04080731e4d01962468f870bea1224419828104a21b2c3d783390e1e0acc2fa86cd062a0ce406880cf020201947bb838107be04a439582f681030684038406d80e201147b5800d118a00cc0368db30dd6003c042407380ca00ba037c01d12ed00be0178f87001a19b47c1820f13963e12017c00d005e3a5400f823c805f01bc1348607005e3e22037cf87001a06b43ff87fd0daa225c03785f3106a3e0c2468ba50dae1ad2037c00d035a181c7c487fb099622443fc884b0ffe3e1c7c28073091212347c184830f4e121425a84d31d2a007c040838900de0ecc7c5842b033502067c186490c8e1d043488f8b20ba0d9421d85bb00b501ce7c2800d035a181c7c487fd112e1fec8028f870d6e1cfc3a08f8b0f661dbc4dc873680cb181c7c485f500e63e0c41a806480e721e46d9800b00e2181c7c4866d0f423e1c424808109dd01c64548f2680c71a9c0368f77001a00740318a0b1f0a1b9c5a7406d870200340368f8901523a540388047002e01fc0a78f85213e3e2a038c06d1f121224446807080db01c403986cf00e23a54036848910660944142894480db00345728877008e01b2039c4d102020a0404384ab019d01c67c3807100e63a52038c3d71f0e044423980a905c205647c2807101223e2a044c381066a1cbc7c28819017a1ecc1ef408782020a0441982510192033c1ba84af01720f4c161832c80e701147b58087008e01ca043c0451ed600344108697010b23bc02d4045808a28042fb837f0f662d3c7c2849d1f0e24c4038c7131f061f74038408189121ebc13482452012083c7c240718e8200cc17284c70a720834107848d1e4e01c47b540778096053413e8bbd0376119c0de82d704320bbc4dd826080e73ddc03b8073036a36ca03bc48d1f0e1224303888d1f1101ce02d801b082a1e6400689131e4d01be206840f0e821c4c6878489091a123c1c68f8300aa)) (q (ReplayFast.packedGroup 6 0x243c0178049009d012e0048037001a0684487802f009e0054024c35d00a500de0b48048805322a4000401f803e019c74b400180223db400080448013004412d88ab000600dc014805b009617dc002837f20c6243c01082390fba0c7c017807b001e01542a480610c6e3dec6db80090611018610785ac80ab00447c685b100221784016404b91560044025840100aa0e6412d80370052243c017800500f6000c50a80210fba017e00887a910be1e8c42d881b05ca02f43918f8d1f2e1b6c3c7404b80aa0e64002890f04b601ec01b8029005e17dc025818513d612240278bad0a6621c4802885907e610ac02f86330ee21a3c11088ab00b6000c21787491ef5017e12d80370052243c017800500f627ac027818509122eb44388859200a01541cc80211156016c0018581017a3dea02ac5f7041a017c11880110052096c01b80210bee0014487807b005e1f7402a83a50802039a02ac01104b600dc01484890962003c11985b11f19013e008808280970ffc03e83f9136d0046009804b009e00ac4878145002200bc24e86070f563dca027c145041e00ac48781a1000a01ec008802f093a01547b48f7f0812027c026c0e70041012e02580118056272c008804d000a3b9a026c02b139600441b3805b00aa3dec00d890f005e051424e8f6f001a10bc4858e99016a0b04010804f20890046015890f005e0d9c02d89cb028a1274008800d081228142aa86970099004648781450342014c24e814506ce00ac4e5890b0021013e2928614809700ac4e58055009e3dea00fc01f1415011e0238dba806f22ac01b40318be61a74025803105710166021800d0005014e002807a809f181c7cb404d80263a443d58e988023004c7b780111d21010e0238172807314cc01c88d1075e0fda01cc3b1075900d6027802f0cf600f47bd40278812011c6db4025922636ea010c0251e6200847ba801900aa243c01c802e804b00847ba801900aa3e04487802f001a009474f801f009a016c3ca88591436272c7cc40258032243c099803500310086010801900aa3e044878059005d008600c890f005e01547c08dbd00a63dd4021805b070a0ad4487802f003201547c08dbd00a63dd40d480208033006401282bb1f01009600c890f005e010c455805a80333dd47c980611e62243c0178019000a3e04012802680c300140068f93121e00bc77680191f020c2402d804d808e009e0298dbc804b009c012800e804f243c776802f0c3e10240138f98806b015401a401980aa3e4c034801900c236f4005890f005e13cc026406180c2006602a8f9311de0064037890f00ca3bb2034c0551f2612340078489050220cc128833900e9018602a8f93178e01bc48787a508563bb40178f31001a114a02ec7890149006600c808f01d50166021806080a7002c1e180150f3a1e8440c884911fa3e64029842b095a15e2029c01500161e841e183910f2e3e4a021c25b00863cc2026c0051dd9010e002842f0036010c0048dbd1dda03742a48f928087001477684531f26129413784851f3214940c883f2807300e4200840904363e6201ccf81007236f40b88047041a016c217904f202d00e62bc8f80806307fc02c836300d10006791803100020f947b740319ed23c8c017803100b60c24213860713da3a447b98039008500c60178f6900623dd479180011ede181c0298f7280633c8c38980011ede046c4388bd9084a12d42608e9100623dca019c0331eda22a47918001008b001476f4033915201547b48f23000a3b7c0088e91022e1c32008c0011eda01547b48111041e18e40d0801f047a05cc023805b1766057c0088033018612040178607085e3dcc3dd852f125608840d282768067003c08886391eea064c1728741156a2b7c0d783110791004639284a708260a0403c80d08003004400780451d2200cc000806c808b011410781a10152243c0268961005d01167b48011001e11cc088820f0c0e3dcc2fa8707012600bc3308819040e082405e822105ba3dd446c819917f21dbc41186a301fe03f2019c20f0066051c05e801f0f46243c0228f6880670684026805d1b5e0044007806d003e005c1e28f68802311cc10781a1006616b4505804d00ba019c6d78e910022007c7b4404d809a018a019c20f034205cc019890f005e14cc04885b11ee900ce748803305ca3dd416e86a70c72099413382790592150407082b2806706840b9804700b6340c1078209102620640359089205200cc7b4802f0c0e10941838f73064a3dd2036c20f0342282c0b980471066016c16e815f041220643f2812100c7243c01740119eda018c0088e9080d7243c032cc1f005d018e00081a100ce243c01783d705fa11940264011803e3da40088daf078a005a02ec0671d220044505404d9ee6027c7ba404b86c20dc411b8068807b00bc0028ee10a6600f4419800500c63b8201ec0051dc2018c017804b000a01347b4803d10c20a042008f25001a25e424480d500e9012e02680051dc23da419f8339067608fc215835910b6409c30d82511ef900f6770802f0a6611cc0258f7f00ca3e0401e82e5066a017408d8933091221c41e5828104a201d41528e9280cb17ec3a988e10cde0bac1788217018d012e065804b1dc2043c2c9404b866a00746d888611e4a012c00882b11d25017602e8bad1f02046c438405d800a) (q (ReplayFast.packedGroup 4 0x25040108451104a12240078281106617ec0284005805e0024001805900020014477807b00b6076c60f8db6801b00bc29980528017004400580051dc9002e00088ef00c6004408888a9005a0024001805900020e040058e9701523e4400683351282184402e80310b320ed4020400d80220fa40168f8d007e027c107804c8017004402d8017058200644a0807f1f19000e0048013008a004c005805b00120004001890f005e14cc60f8daf03b605cc019827d015e3dba005c8ef0001000e00880131ed90006004890f0026002c128883302260b740008f691e4a00447bc802f000a00f47708f7b0a662212000c0110012004c005883304a2044c4878015005e0ac40008003001a001405080390fe200747c64003802200bc01680031cfe010c002853f0141002e004801300520044004890f0026003c00d8015001622a4016800d003a007c7c6401d80220cbc00e8db50b960f0c02b400b801e00bc00580050141002e24683ab00120d7430f861b001621c442c8359085e016c021808d004d006e0088f69006a3de200ac013121e00544548f251efe00bc0278009006e001401e807b1ef614cc204809f00be008200ac90f005e013c00480370c0e006c01d8025001600541ae80051dd5006e303804b0092006c023805a8093002401b800d0342) (ReplayFast.packedGroup 1 0x2b0026000445480230002000c454800b121e0034017800900b2001c0b688d7000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36396 : (runProg 6 (evenMask 217) (s36396,get4 s36396 0) p36396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h89 h116 h119 h121
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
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
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s36396 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1044 21),Z5020,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1924,Z5838,Z1924,Z1924⟩,⟨(R u113 Z2556 113),Z7067,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z319,Z3719,Z319,Z319⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5167,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R Z2130 u121 121),Z6162,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u119 Z2828 119),Z7310,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R u74 Z593 74),Z4072,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1523 32),Z5298,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2248 48),Z6410,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3075,Z7458,Z3075,Z3075⟩⟩,⟨⟨Z765,Z4923,Z765,Z765⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5548,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2378 112),Z6769,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7604,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3531,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,Z5056,Z1148,Z1148⟩,⟨(R u70 Z1966 70),Z5868,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7092,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z353,Z3823,Z353,Z353⟩,⟨Z1395,Z5198,Z1395,Z1395⟩,⟨(R u74 Z2169 74),Z6296,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7353,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4248,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1561 96),Z5353,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2286 112),Z6448,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7488,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z883,Z4939,Z883,Z883⟩,⟨(R Z1761 u66 66),Z5665,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u48 Z2410 48),Z6797,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3327,Z7733,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3633,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1215 32),Z5074,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2019 119),Z5980,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2754,Z7136,Z2754,Z2754⟩⟩,⟨⟨(R u74 Z497 74),Z3858,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1426 32),Z5236,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2203,Z6329,Z2203,Z2203⟩,⟨Z2990,Z7381,Z2990,Z2990⟩⟩,⟨⟨Z681,Z4704,Z681,Z681⟩,⟨(R u96 Z1603 96),Z5389,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2327,Z6570,Z2327,Z2327⟩,⟨Z3163,Z7531,Z3163,Z3163⟩⟩,⟨⟨(R u51 Z943 51),Z4968,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1820,Z5714,Z1820,Z1820⟩,⟨(R u48 Z2462 48),Z6840,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3394,Z7762,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3672,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5137,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2058 112),Z6108,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2778,Z7164,Z2778,Z2778⟩⟩,⟨⟨(R Z536 u9 9),Z3876,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u21 Z1480 21),Z5267,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2228,Z6364,Z2228,Z2228⟩,⟨(R u51 Z3019 51),Z7414,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z736,Z4811,Z736,Z736⟩,⟨(R u96 Z1644 96),Z5484,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2346,Z6684,Z2346,Z2346⟩,⟨Z3208,Z7560,Z3208,Z3208⟩⟩,⟨⟨(R Z1015 u52 52),Z4993,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1860 116),Z5777,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2482 112),Z6867,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3445,Z7796,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3509,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5030,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1930,Z5844,Z1930,Z1930⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7073,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R Z323 u5 5),Z3756,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u74 Z1353 74),Z5178,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2136,Z6240,Z2136,Z2136⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7315,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨(R u74 Z605 74),Z4124,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1533 32),Z5306,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2255 48),Z6414,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u116 Z3086 116),Z7463,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z773,Z4927,Z773,Z773⟩,⟨Z1723,Z5586,Z1723,Z1723⟩,⟨(R u112 Z2388 112),Z6776,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7610,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z153,Z3566,Z153,Z153⟩,⟨(R Z1173 u55 55),Z5060,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1971,Z5882,Z1971,Z1971⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7098,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R Z375 u6 6),Z3829,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R u89 Z1400 89),Z5205,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u74 Z2177 74),Z6310,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2958,Z7361,Z2958,Z2958⟩⟩,⟨⟨Z652,Z4384,Z652,Z652⟩,⟨(R u32 Z1575 32),Z5362,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2305,Z6536,Z2305,Z2305⟩,⟨Z3139,Z7494,Z3139,Z3139⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4943,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u51 Z1773 51),Z5679,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2430 112),Z6803,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3335,Z7739,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3641,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u32 Z1221 32),Z5083,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2023 119),Z5992,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7142,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3862,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1440 96),Z5253,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2209,Z6340,Z2209,Z2209⟩,⟨(R Z2995 u121 121),Z7395,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R Z695 u6 6),Z4736,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1607 96),Z5427,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2332,Z6584,Z2332,Z2332⟩,⟨Z3177,Z7537,Z3177,Z3177⟩⟩,⟨⟨(R Z957 u17 17),Z4972,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1845,Z5727,Z1845,Z1845⟩,⟨(R u48 Z2468 48),Z6847,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3422,Z7773,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z3680,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨Z1307,Z5141,Z1307,Z1307⟩,⟨(R u112 Z2067 112),Z6118,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2782,Z7171,Z2782,Z2782⟩⟩,⟨⟨Z548,Z3880,Z548,Z548⟩,⟨(R u89 Z1498 89),Z5271,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2232,Z6368,Z2232,Z2232⟩,⟨Z3035,Z7420,Z3035,Z3035⟩⟩,⟨⟨Z740,Z4883,Z740,Z740⟩,⟨(R u96 Z1648 96),Z5505,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2350 48),Z6732,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3234,Z7588,Z3234,Z3234⟩⟩,⟨⟨(R u116 Z1019 116),Z4997,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1871,Z5790,Z1871,Z1871⟩,⟨(R u112 Z2487 112),Z6877,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3451,Z7809,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3517,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1104 21),Z5035,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1948 u6 6),Z5852,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u116 Z2667 116),Z7079,(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨Z341,Z3761,Z341,Z341⟩,⟨Z1377,Z5186,Z1377,Z1377⟩,⟨Z2153,Z6266,Z2153,Z2153⟩,⟨Z2840,Z7322,Z2840,Z2840⟩⟩,⟨⟨Z618,Z4192,Z618,Z618⟩,⟨(R u96 Z1547 96),Z5312,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2269 112),Z6420,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3101,Z7471,Z3101,Z3101⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4931,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1734 u33 33),Z5611,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2402 48),Z6783,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3319,Z7616,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z162,Z3614,Z162,Z162⟩,⟨(R u119 Z1192 119),Z5065,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1992,Z5934,Z1992,Z1992⟩,⟨(R u113 Z2713 113),Z7104,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u70 Z380 70),Z3842,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1406,Z5217,Z1406,Z1406⟩,⟨(R u74 Z2182 74),Z6315,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7367,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z659,Z4512,Z659,Z659⟩,⟨(R u32 Z1579 32),Z5368,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2312,Z6544,Z2312,Z2312⟩,⟨Z3147,Z7500,Z3147,Z3147⟩⟩,⟨⟨Z922,Z4947,Z922,Z922⟩,⟨(R u51 Z1785 51),Z5699,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2434 112),Z6809,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3352,Z7746,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3656,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1236 96),Z5100,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),Z5998,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2770,Z7147,Z2770,Z2770⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3868,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1450 96),Z5259,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2217,Z6344,Z2217,Z2217⟩,⟨(R u51 Z3004 51),Z7402,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u74 Z704 74),Z4763,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1629 32),Z5454,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2337,Z6604,Z2337,Z2337⟩,⟨Z3184,Z7544,Z3184,Z3184⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4977,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u116 Z1850 116),Z5743,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2474 112),Z6853,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3430,Z7779,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z3701,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨(R Z1333 u10 10),Z5145,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2079,Z6134,Z2079,Z2079⟩,⟨Z2786,Z7297,Z2786,Z2786⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3885,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u89 Z1505 89),Z5280,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2237,Z6374,Z2237,Z2237⟩,⟨(R (R Z3049 u115 115) u121 121),Z7445,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z744,Z4905,Z744,Z744⟩,⟨(R u96 Z1652 96),Z5537,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2360 48),Z6739,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u119 Z3251 119),Z7594,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R u116 Z1024 116),Z5002,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5809,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),Z7055,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩,⟨Z3456,Z7816,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3524,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u70 Z1138 70),Z5045,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u70 Z1957 70),Z5862,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u116 Z2671 116),Z7086,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R Z348 u67 67),Z3810,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u89 Z1388 89),Z5194,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2164,Z6288,Z2164,Z2164⟩,⟨(R (R Z2865 u52 52) u55 55),Z7327,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z634,Z4224,Z634,Z634⟩,⟨(R u96 Z1557 96),Z5344,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2279 112),Z6432,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3115,Z7481,Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4935,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1749,Z5645,Z1749,Z1749⟩,⟨(R u48 Z2406 48),Z6791,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3323,Z7626,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z185,Z3618,Z185,Z185⟩,⟨(R u32 Z1206 32),Z5069,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u119 Z2009 119),Z5968,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2734,Z7129,Z2734,Z2734⟩⟩,⟨⟨(R u70 Z391 70),Z3849,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u32 Z1419 32),Z5225,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2193,Z6321,Z2193,Z2193⟩,⟨Z2984,Z7372,Z2984,Z2984⟩⟩,⟨⟨(R Z667 u73 73),Z4656,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1599 96),Z5376,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2316,Z6564,Z2316,Z2316⟩,⟨Z3155,Z7526,Z3155,Z3155⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4952,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5707,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2456 48),Z6815,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3385,Z7752,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3665,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u96 Z1244 96),Z5122,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),Z6018,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2774,Z7153,Z2774,Z2774⟩⟩,⟨⟨Z522,Z3872,Z522,Z522⟩,⟨(R u96 Z1457 96),Z5263,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2224,Z6348,Z2224,Z2224⟩,⟨Z3009,Z7408,Z3009,Z3009⟩⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z4782,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨(R u32 Z1636 32),Z5470,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2342,Z6628,Z2342,Z2342⟩,⟨Z3201,Z7550,Z3201,Z3201⟩⟩,⟨⟨Z992,Z4983,Z992,Z992⟩,⟨(R u116 Z1856 116),Z5749,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2478 112),Z6858,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3436,Z7789,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z309,Z3708,Z309,Z309⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5152,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6150,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2821 119),Z7304,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z586 u10 10),Z4032,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1519,Z5287,Z1519,Z1519⟩,⟨Z2241,Z6392,Z2241,Z2241⟩,⟨Z3055,Z7452,Z3055,Z3055⟩⟩,⟨⟨Z749,Z4913,Z749,Z749⟩,⟨(R u96 Z1656 96),Z5543,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2364 48),Z6746,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3260,Z7598,Z3260,Z3260⟩⟩,⟨⟨(R u116 Z1031 116),Z5013,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1912,Z5815,Z1912,Z1912⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7061,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3489,Z7826,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3500,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5021,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1925,Z5840,Z1925,Z1925⟩,⟨(R u113 Z2557 113),Z7068,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z320,Z3724,Z320,Z320⟩,⟨(R u74 Z1347 74),Z5170,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6166,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u119 Z2829 119),Z7311,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨(R u74 Z594 74),Z4076,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1530 32),Z5303,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2249 48),Z6411,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3077 u52 52),Z7459,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z767,Z4924,Z767,Z767⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5549,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2385 112),Z6770,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7605,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z141,Z3533,Z141,Z141⟩,⟨(R u21 Z1151 21),Z5057,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u70 Z1968 70),Z5870,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7093,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z359,Z3826,Z359,Z359⟩,⟨(R u89 Z1397 89),Z5199,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2170,Z6297,Z2170,Z2170⟩,⟨(R u119 (R u116 Z2873 116) 119),Z7354,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z646,Z4268,Z646,Z646⟩,⟨Z1572,Z5356,Z1572,Z1572⟩,⟨(R u112 Z2287 112),Z6533,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7491,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z894,Z4940,Z894,Z894⟩,⟨(R Z1762 u66 66),Z5666,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u48 Z2411 48),Z6798,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3328,Z7734,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3635,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1216 32),Z5077,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2020 119),Z5989,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7137,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z498 74),Z3859,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1430 32),Z5237,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2204,Z6330,Z2204,Z2204⟩,⟨Z2991,Z7382,Z2991,Z2991⟩⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z4708,(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨(R u96 Z1604 96),Z5414,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2328,Z6572,Z2328,Z2328⟩,⟨Z3167,Z7532,Z3167,Z3167⟩⟩,⟨⟨(R u51 Z946 51),Z4969,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1822,Z5715,Z1822,Z1822⟩,⟨(R u48 Z2463 48),Z6841,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3395,Z7768,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3675,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5138,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2061 112),Z6110,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2779,Z7165,Z2779,Z2779⟩⟩,⟨⟨(R Z538 u9 9),Z3877,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u21 Z1481 21),Z5268,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2229,Z6365,Z2229,Z2229⟩,⟨(R Z3022 u57 57),Z7415,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z737,Z4848,Z737,Z737⟩,⟨(R u96 Z1645 96),Z5486,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2347,Z6686,Z2347,Z2347⟩,⟨Z3210,Z7564,Z3210,Z3210⟩⟩,⟨⟨Z1016,Z4994,Z1016,Z1016⟩,⟨(R u116 Z1863 116),Z5785,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2483 112),Z6868,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3446,Z7798,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3510,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5031,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1932,Z5845,Z1932,Z1932⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7074,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R Z324 u5 5),Z3758,(R Z324 u5 5),(R Z324 u5 5)⟩,⟨Z1360,Z5183,Z1360,Z1360⟩,⟨Z2141,Z6254,Z2141,Z2141⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7317,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨(R u74 Z606 74),Z4148,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1534 32),Z5308,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2259 48),Z6415,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3088,Z7465,Z3088,Z3088⟩⟩,⟨⟨Z774,Z4928,Z774,Z774⟩,⟨Z1727,Z5597,Z1727,Z1727⟩,⟨(R u112 Z2389 112),Z6777,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7611,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z154,Z3572,Z154,Z154⟩,⟨Z1180,Z5062,Z1180,Z1180⟩,⟨Z1977,Z5883,Z1977,Z1977⟩,⟨(R u116 Z2680 116),Z7099,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R Z377 u6 6),Z3830,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u89 Z1401 89),Z5211,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u74 Z2178 74),Z6312,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2959,Z7362,Z2959,Z2959⟩⟩,⟨⟨Z653,Z4388,Z653,Z653⟩,⟨(R u32 Z1576 32),Z5363,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2306,Z6538,Z2306,Z2306⟩,⟨Z3140,Z7496,Z3140,Z3140⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4944,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u51 Z1775 51),Z5686,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2431 112),Z6804,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3337,Z7740,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3644,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u96 Z1229 96),Z5091,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2025,Z5993,Z2025,Z2025⟩,⟨Z2764,Z7143,Z2764,Z2764⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3863,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1444 96),Z5256,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2210,Z6341,Z2210,Z2210⟩,⟨(R Z2996 u121 121),Z7397,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z4751,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u96 Z1608 96),Z5429,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2333,Z6593,Z2333,Z2333⟩,⟨Z3180,Z7538,Z3180,Z3180⟩⟩,⟨⟨Z967,Z4973,Z967,Z967⟩,⟨Z1846,Z5732,Z1846,Z1846⟩,⟨(R u48 Z2471 48),Z6848,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3424,Z7774,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z3688,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨Z1325,Z5142,Z1325,Z1325⟩,⟨(R u112 Z2070 112),Z6120,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2783,Z7172,Z2783,Z2783⟩⟩,⟨⟨Z557,Z3881,Z557,Z557⟩,⟨(R u89 Z1499 89),Z5272,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2233,Z6370,Z2233,Z2233⟩,⟨Z3044,Z7421,Z3044,Z3044⟩⟩,⟨⟨Z741,Z4900,Z741,Z741⟩,⟨(R u96 Z1649 96),Z5506,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2351 48),Z6734,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3235 u55 55),Z7589,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z1021,Z4999,Z1021,Z1021⟩,⟨Z1873,Z5796,Z1873,Z1873⟩,⟨(R u113 Z2507 113),Z6882,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3452,Z7810,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3519,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1121 u6 6),Z5036,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R Z1950 u6 6),Z5855,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u116 Z2668 116),Z7080,(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z342,Z3762,Z342,Z342⟩,⟨Z1379,Z5189,Z1379,Z1379⟩,⟨(R Z2158 u10 10),Z6274,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R (R Z2861 u52 52) u55 55),Z7323,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨Z621,Z4200,Z621,Z621⟩,⟨(R u96 Z1548 96),Z5327,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2273 112),Z6421,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3105,Z7472,Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4932,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5612,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2403 48),Z6784,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3320,Z7617,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z164,Z3615,Z164,Z164⟩,⟨(R u119 Z1193 119),Z5066,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z1998 u55 55),Z5943,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7105,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨(R u70 Z382 70),Z3845,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1411,Z5218,Z1411,Z1411⟩,⟨Z2183,Z6316,Z2183,Z2183⟩,⟨(R (R Z2968 u50 50) u57 57),Z7368,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z660,Z4536,Z660,Z660⟩,⟨(R u32 Z1580 32),Z5373,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2313,Z6552,Z2313,Z2313⟩,⟨Z3151,Z7522,Z3151,Z3151⟩⟩,⟨⟨Z924,Z4949,Z924,Z924⟩,⟨(R Z1787 u33 33),Z5701,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2435 112),Z6810,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3357,Z7747,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3658,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1238 96),Z5104,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),Z6000,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2771,Z7149,Z2771,Z2771⟩⟩,⟨⟨Z512,Z3869,Z512,Z512⟩,⟨(R u96 Z1451 96),Z5260,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2218,Z6345,Z2218,Z2218⟩,⟨Z3005,Z7403,Z3005,Z3005⟩⟩,⟨⟨(R u70 Z705 70),Z4773,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u32 Z1632 32),Z5459,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2338,Z6612,Z2338,Z2338⟩,⟨Z3189,Z7545,Z3189,Z3189⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4978,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1851,Z5744,Z1851,Z1851⟩,⟨(R u112 Z2475 112),Z6854,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3432,Z7780,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z300,Z3703,Z300,Z300⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5146,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2083,Z6140,Z2083,Z2083⟩,⟨(R u119 Z2815 119),Z7298,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨(R Z563 u67 67),Z3886,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1508,Z5281,Z1508,Z1508⟩,⟨Z2238,Z6376,Z2238,Z2238⟩,⟨(R Z3050 u115 115),Z7446,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z746,Z4907,Z746,Z746⟩,⟨(R u96 Z1653 96),Z5540,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2361 48),Z6740,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u119 Z3252 119),Z7595,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u116 Z1025 116),Z5004,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5812,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7058,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3460,Z7817,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3525,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u70 Z1140 70),Z5046,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u70 Z1959 70),Z5864,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u116 Z2672 116),Z7087,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R Z349 u67 67),Z3813,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u89 Z1389 89),Z5195,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u74 Z2166 74),Z6290,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z2866 u52 52),Z7329,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4232,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),Z5345,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2280 112),Z6440,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3121,Z7482,Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4936,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1752,Z5649,Z1752,Z1752⟩,⟨(R u48 Z2407 48),Z6792,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3324,Z7630,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z186,Z3619,Z186,Z186⟩,⟨(R u32 Z1209 32),Z5070,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2013 119),Z5970,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2748,Z7130,Z2748,Z2748⟩⟩,⟨⟨(R u70 Z392 70),Z3852,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u32 Z1420 32),Z5230,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2198,Z6322,Z2198,Z2198⟩,⟨Z2985,Z7375,Z2985,Z2985⟩⟩,⟨⟨(R Z669 u73 73),Z4676,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1600 96),Z5377,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2318,Z6566,Z2318,Z2318⟩,⟨(R Z3156 u121 121),Z7528,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4956,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5710,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2457 48),Z6816,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3388,Z7753,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3666,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u96 Z1245 96),Z5127,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),Z6020,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2775,Z7155,Z2775,Z2775⟩⟩,⟨⟨Z531,Z3873,Z531,Z531⟩,⟨(R u96 Z1458 96),Z5264,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2225,Z6350,Z2225,Z2225⟩,⟨(R u51 Z3016 51),Z7409,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R u74 Z716 74),Z4802,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1638 32),Z5476,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2343,Z6636,Z2343,Z2343⟩,⟨Z3205,Z7551,Z3205,Z3205⟩⟩,⟨⟨Z1001,Z4985,Z1001,Z1001⟩,⟨Z1857,Z5752,Z1857,Z1857⟩,⟨(R u112 Z2479 112),Z6861,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3437,Z7790,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z310,Z3710,Z310,Z310⟩,⟨(R u89 Z1340 89),Z5154,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6152,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2822 119),Z7305,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z588 u10 10),Z4056,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1520 32),Z5290,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2242,Z6396,Z2242,Z2242⟩,⟨Z3056,Z7453,Z3056,Z3056⟩⟩,⟨⟨Z761,Z4916,Z761,Z761⟩,⟨(R u96 Z1657 96),Z5544,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2375 112),Z6747,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3264,Z7600,Z3264,Z3264⟩⟩,⟨⟨(R u116 Z1034 116),Z5016,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1920,Z5816,Z1920,Z1920⟩,⟨(R u113 Z2553 113),Z7063,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3491,Z7832,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3503,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5028,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1927,Z5841,Z1927,Z1927⟩,⟨(R u113 Z2558 113),Z7069,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z321 u5 5),Z3733,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u74 Z1349 74),Z5172,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6168,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u119 Z2833 119),Z7312,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u74 Z595 74),Z4084,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1531 32),Z5304,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2253 48),Z6412,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3078 u52 52),Z7460,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z771,Z4925,Z771,Z771⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5582,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2386 112),Z6771,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7607,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z146,Z3536,Z146,Z146⟩,⟨(R u21 Z1160 21),Z5058,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u70 Z1969 70),Z5871,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7094,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z360,Z3827,Z360,Z360⟩,⟨(R u89 Z1398 89),Z5201,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u74 Z2171 74),Z6298,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u116 Z2879 116),Z7355,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z647,Z4276,Z647,Z647⟩,⟨(R u32 Z1573 32),Z5357,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2295,Z6534,Z2295,Z2295⟩,⟨Z3133,Z7492,Z3133,Z3133⟩⟩,⟨⟨Z895,Z4941,Z895,Z895⟩,⟨(R Z1763 u66 66),Z5667,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2428 112),Z6799,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3331,Z7736,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3637,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1218 32),Z5078,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2021,Z5990,Z2021,Z2021⟩,⟨(R (R Z2756 u50 50) u53 53),Z7138,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z501 74),Z3860,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1431 32),Z5242,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2205,Z6332,Z2205,Z2205⟩,⟨(R Z2993 u121 121),Z7389,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R (R Z693 u6 6) u10 10),Z4720,(R (R Z693 u6 6) u10 10),(R (R Z693 u6 6) u10 10)⟩,⟨(R u96 Z1605 96),Z5416,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2329,Z6573,Z2329,Z2329⟩,⟨Z3175,Z7534,Z3175,Z3175⟩⟩,⟨⟨(R u51 Z955 51),Z4970,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1831,Z5720,Z1831,Z1831⟩,⟨(R u48 Z2465 48),Z6843,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3397,Z7769,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3677,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5139,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2064 112),Z6114,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2780,Z7166,Z2780,Z2780⟩⟩,⟨⟨Z544,Z3878,Z544,Z544⟩,⟨(R u21 Z1486 21),Z5269,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2230,Z6366,Z2230,Z2230⟩,⟨Z3031,Z7416,Z3031,Z3031⟩⟩,⟨⟨Z738,Z4854,Z738,Z738⟩,⟨(R u96 Z1646 96),Z5487,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2348,Z6688,Z2348,Z2348⟩,⟨Z3211,Z7565,Z3211,Z3211⟩⟩,⟨⟨Z1017,Z4995,Z1017,Z1017⟩,⟨(R u116 Z1864 116),Z5787,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2484 112),Z6875,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3447,Z7801,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3512,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,Z5033,Z1095,Z1095⟩,⟨Z1936,Z5846,Z1936,Z1936⟩,⟨(R u116 Z2665 116),Z7075,(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨(R Z326 u5 5),Z3759,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1368,Z5184,Z1368,Z1368⟩,⟨Z2144,Z6262,Z2144,Z2144⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7318,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z611,Z4152,Z611,Z611⟩,⟨(R u32 Z1535 32),Z5309,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2260 48),Z6416,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u116 Z3092 116),Z7466,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z775,Z4929,Z775,Z775⟩,⟨Z1730,Z5603,Z1730,Z1730⟩,⟨(R u112 Z2390 112),Z6779,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3317,Z7613,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z158,Z3589,Z158,Z158⟩,⟨(R u119 Z1181 119),Z5063,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1981,Z5895,Z1981,Z1981⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7100,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z378,Z3831,Z378,Z378⟩,⟨(R u89 Z1402 89),Z5212,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u74 Z2180 74),Z6313,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2962,Z7363,Z2962,Z2962⟩⟩,⟨⟨Z654,Z4404,Z654,Z654⟩,⟨(R u32 Z1577 32),Z5366,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2310,Z6540,Z2310,Z2310⟩,⟨Z3141,Z7498,Z3141,Z3141⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4945,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u51 Z1782 51),Z5692,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2432 112),Z6805,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3339,Z7741,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3651,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u96 Z1232 96),Z5092,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2030,Z5995,Z2030,Z2030⟩,⟨Z2768,Z7144,Z2768,Z2768⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3864,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1445 96),Z5257,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2212,Z6342,Z2212,Z2212⟩,⟨(R Z2997 u121 121),Z7398,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u74 (R u70 Z702 70) 74),Z4753,(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨(R u32 Z1627 32),Z5430,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2334,Z6597,Z2334,Z2334⟩,⟨Z3181,Z7539,Z3181,Z3181⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4974,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u116 Z1847 116),Z5733,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2472 112),Z6849,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3425,Z7775,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z3697,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨(R (R Z1328 u10 10) u25 25),Z5143,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u112 Z2071 112),Z6130,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2784,Z7293,Z2784,Z2784⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3883,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1502,Z5274,Z1502,Z1502⟩,⟨Z2235,Z6371,Z2235,Z2235⟩,⟨(R (R Z3046 u115 115) u121 121),Z7422,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z742,Z4903,Z742,Z742⟩,⟨(R u96 Z1650 96),Z5508,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2352 48),Z6735,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3236 u55 55),Z7590,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u116 Z1022 116),Z5000,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5801,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2509 113),Z6883,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3454,Z7811,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3521,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u70 Z1133 70),Z5042,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u70 Z1954 70),Z5859,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R u116 Z2669 116),Z7082,(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z346,Z3763,Z346,Z346⟩,⟨Z1380,Z5192,Z1380,Z1380⟩,⟨(R Z2159 u10 10),Z6276,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z2862 u52 52) u55 55),Z7324,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z622,Z4212,Z622,Z622⟩,⟨(R u96 Z1549 96),Z5337,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2274 112),Z6422,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3108,Z7473,Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4933,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5624,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2404 48),Z6785,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3321,Z7624,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z165,Z3616,Z165,Z165⟩,⟨(R u119 Z1194 119),Z5067,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R Z2002 u55 55),Z5951,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7106,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z385,Z3847,Z385,Z385⟩,⟨Z1413,Z5220,Z1413,Z1413⟩,⟨Z2189,Z6318,Z2189,Z2189⟩,⟨(R (R Z2970 u50 50) u57 57),Z7369,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z665 u73 73),Z4620,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1581 32),Z5374,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2314,Z6558,Z2314,Z2314⟩,⟨(R Z3152 u121 121),Z7523,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z927,Z4950,Z927,Z927⟩,⟨Z1796,Z5704,Z1796,Z1796⟩,⟨(R u112 Z2436 112),Z6811,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3359,Z7749,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3661,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u96 Z1241 96),Z5105,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),Z6004,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2772,Z7150,Z2772,Z2772⟩⟩,⟨⟨Z518,Z3870,Z518,Z518⟩,⟨(R u96 Z1452 96),Z5261,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2219,Z6346,Z2219,Z2219⟩,⟨Z3006,Z7404,Z3006,Z3006⟩⟩,⟨⟨(R u70 Z706 70),Z4775,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u32 Z1633 32),Z5466,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2339,Z6620,Z2339,Z2339⟩,⟨Z3191,Z7547,Z3191,Z3191⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4979,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u116 Z1852 116),Z5745,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2476 112),Z6855,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3433,Z7781,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z305,Z3704,Z305,Z305⟩,⟨(R u89 Z1337 89),Z5147,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2084,Z6141,Z2084,Z2084⟩,⟨(R u119 Z2816 119),Z7299,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3984,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u89 Z1511 89),Z5283,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2239,Z6384,Z2239,Z2239⟩,⟨(R (R Z3051 u115 115) u121 121),Z7448,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z747,Z4910,Z747,Z747⟩,⟨(R u96 Z1654 96),Z5541,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2362 48),Z6741,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3253,Z7596,Z3253,Z3253⟩⟩,⟨⟨(R u116 Z1028 116),Z5006,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1899,Z5813,Z1899,Z1899⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7059,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3465,Z7824,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3528,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u70 Z1141 70),Z5053,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u70 Z1960 70),Z5865,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u116 Z2673 116),Z7088,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R Z351 u67 67),Z3816,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u89 Z1390 89),Z5196,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2167,Z6292,Z2167,Z2167⟩,⟨(R u119 (R u116 Z2867 116) 119),Z7330,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4236,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1559 96),Z5346,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2281 112),Z6444,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7486,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4937,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1755,Z5652,Z1755,Z1755⟩,⟨(R u48 Z2408 48),Z6793,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3325,Z7631,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z187,Z3620,Z187,Z187⟩,⟨(R u32 Z1210 32),Z5071,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2015 119),Z5974,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2749,Z7132,Z2749,Z2749⟩⟩,⟨⟨Z398,Z3854,Z398,Z398⟩,⟨(R u32 Z1424 32),Z5231,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2201,Z6323,Z2201,Z2201⟩,⟨Z2988,Z7376,Z2988,Z2988⟩⟩,⟨⟨(R Z670 u73 73),Z4680,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1601 96),Z5379,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2319,Z6568,Z2319,Z2319⟩,⟨(R Z3157 u121 121),Z7529,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4966,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5711,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2458 48),Z6817,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3392,Z7760,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3668,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R u96 Z1247 96),Z5128,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),Z6024,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2776,Z7156,Z2776,Z2776⟩⟩,⟨⟨(R Z533 u9 9),Z3874,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1466,Z5265,Z1466,Z1466⟩,⟨Z2226,Z6352,Z2226,Z2226⟩,⟨(R u51 Z3017 51),Z7410,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z724,Z4807,Z724,Z724⟩,⟨(R u32 Z1642 32),Z5479,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2344,Z6652,Z2344,Z2344⟩,⟨Z3206,Z7558,Z3206,Z3206⟩⟩,⟨⟨Z1010,Z4991,Z1010,Z1010⟩,⟨(R u116 Z1858 116),Z5760,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2480 112),Z6864,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3439,Z7794,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z317,Z3715,Z317,Z317⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5160,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6158,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2823 119),Z7306,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z590,Z4060,Z590,Z590⟩,⟨(R u32 Z1521 32),Z5292,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2243 48),Z6398,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3068,Z7454,Z3068,Z3068⟩⟩,⟨⟨Z763,Z4921,Z763,Z763⟩,⟨(R u96 Z1658 96),Z5545,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2376 112),Z6765,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7602,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u116 Z1035 116),Z5018,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1922,Z5834,Z1922,Z1922⟩,⟨(R u113 Z2554 113),Z7065,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3493,Z7848,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3505,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5029,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1929,Z5843,Z1929,Z1929⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7072,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨(R Z322 u5 5),Z3741,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u74 Z1350 74),Z5173,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6234,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z7313,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z599,Z4100,Z599,Z599⟩,⟨(R u32 Z1532 32),Z5305,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2254 48),Z6413,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u116 Z3080 116),Z7461,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z772,Z4926,Z772,Z772⟩,⟨Z1712,Z5583,Z1712,Z1712⟩,⟨(R u112 Z2387 112),Z6772,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7609,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z152,Z3564,Z152,Z152⟩,⟨(R u21 Z1162 21),Z5059,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u70 Z1970 70),Z5872,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7097,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z372,Z3828,Z372,Z372⟩,⟨(R u89 Z1399 89),Z5203,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u74 Z2172 74),Z6299,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2946,Z7360,Z2946,Z2946⟩⟩,⟨⟨Z648,Z4352,Z648,Z648⟩,⟨(R u32 Z1574 32),Z5358,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2300,Z6535,Z2300,Z2300⟩,⟨Z3135,Z7493,Z3135,Z3135⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4942,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1765,Z5671,Z1765,Z1765⟩,⟨(R u112 Z2429 112),Z6801,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3333,Z7738,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3639,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1219 32),Z5080,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2022 119),Z5991,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7140,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z504 74),Z3861,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1432 32),Z5247,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2208,Z6338,Z2208,Z2208⟩,⟨(R Z2994 u121 121),Z7390,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R Z694 u10 10),Z4732,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1606 96),Z5417,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2331,Z6575,Z2331,Z2331⟩,⟨Z3176,Z7536,Z3176,Z3176⟩⟩,⟨⟨(R u51 Z956 51),Z4971,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R Z1843 u52 52),Z5723,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2466 48),Z6846,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3399,Z7771,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3679,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5140,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2065 112),Z6116,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2781,Z7170,Z2781,Z2781⟩⟩,⟨⟨Z545,Z3879,Z545,Z545⟩,⟨(R Z1489 u25 25),Z5270,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2231,Z6367,Z2231,Z2231⟩,⟨Z3032,Z7418,Z3032,Z3032⟩⟩,⟨⟨Z739,Z4875,Z739,Z739⟩,⟨(R u96 Z1647 96),Z5501,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2349 48),Z6712,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3233 u55 55),Z7566,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z1018,Z4996,Z1018,Z1018⟩,⟨Z1866,Z5788,Z1866,Z1866⟩,⟨(R u112 Z2485 112),Z6876,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3449,Z7802,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3515,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1102 21),Z5034,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1941,Z5849,Z1941,Z1941⟩,⟨(R u116 Z2666 116),Z7077,(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨Z335,Z3760,Z335,Z335⟩,⟨Z1370,Z5185,Z1370,Z1370⟩,⟨Z2150,Z6264,Z2150,Z2150⟩,⟨(R u119 (R Z2839 u115 115) 119),Z7319,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z616,Z4172,Z616,Z616⟩,⟨(R u96 Z1546 96),Z5310,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),Z6417,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u116 Z3093 116),Z7469,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z777,Z4930,Z777,Z777⟩,⟨(R (R Z1733 u33 33) u50 50),Z5610,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2401,Z6780,Z2401,Z2401⟩,⟨Z3318,Z7615,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z159,Z3613,Z159,Z159⟩,⟨(R u119 Z1184 119),Z5064,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1990,Z5902,Z1990,Z1990⟩,⟨(R u113 Z2712 113),Z7102,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z379 u6 6),Z3832,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1403,Z5213,Z1403,Z1403⟩,⟨(R u74 Z2181 74),Z6314,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2965,Z7365,Z2965,Z2965⟩⟩,⟨⟨Z658,Z4496,Z658,Z658⟩,⟨(R u32 Z1578 32),Z5367,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2311,Z6542,Z2311,Z2311⟩,⟨Z3146,Z7499,Z3146,Z3146⟩⟩,⟨⟨Z920,Z4946,Z920,Z920⟩,⟨(R u51 Z1784 51),Z5697,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2433 112),Z6808,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3341,Z7743,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3653,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1235 96),Z5097,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),Z5996,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2769,Z7145,Z2769,Z2769⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3866,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1446 96),Z5258,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2214,Z6343,Z2214,Z2214⟩,⟨Z2999,Z7401,Z2999,Z2999⟩⟩,⟨⟨(R u74 Z703 74),Z4757,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1628 32),Z5453,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2335,Z6600,Z2335,Z2335⟩,⟨Z3182,Z7543,Z3182,Z3182⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4976,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1848,Z5738,Z1848,Z1848⟩,⟨(R u112 Z2473 112),Z6851,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3427,Z7777,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z3699,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5144,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u112 Z2073 112),Z6132,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2785,Z7294,Z2785,Z2785⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3884,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u89 Z1504 89),Z5275,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2236,Z6372,Z2236,Z2236⟩,⟨(R (R Z3047 u115 115) u121 121),Z7444,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z743,Z4904,Z743,Z743⟩,⟨(R u96 Z1651 96),Z5511,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2359 48),Z6738,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u119 Z3248 119),Z7592,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z1023,Z5001,Z1023,Z1023⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5807,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2516 113),Z7054,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3455,Z7815,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3522,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u70 Z1137 70),Z5044,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1956,Z5860,Z1956,Z1956⟩,⟨(R u116 Z2670 116),Z7085,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨(R Z347 u67 67),Z3764,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1381 u25 25),Z5193,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R Z2162 u10 10),Z6282,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z2864 u55 55),Z7325,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z628,Z4216,Z628,Z628⟩,⟨(R u96 Z1556 96),Z5342,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2275 112),Z6424,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3109,Z7480,Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4934,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5641,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z6786,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3322,Z7625,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z184,Z3617,Z184,Z184⟩,⟨(R Z1195 u85 85),Z5068,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u119 Z2006 119),Z5960,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u113 Z2724 113),Z7128,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z386,Z3848,Z386,Z386⟩,⟨(R u32 Z1414 32),Z5224,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2192,Z6320,Z2192,Z2192⟩,⟨(R (R Z2971 u50 50) u57 57),Z7370,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z666 u73 73),Z4652,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1582 32),Z5375,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2315,Z6560,Z2315,Z2315⟩,⟨(R Z3153 u121 121),Z7524,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4951,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1812 u115 115),Z5706,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2437 112),Z6813,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3384,Z7751,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3663,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u96 Z1242 96),Z5110,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),Z6012,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2773,Z7151,Z2773,Z2773⟩⟩,⟨⟨Z519,Z3871,Z519,Z519⟩,⟨(R u96 Z1456 96),Z5262,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2223,Z6347,Z2223,Z2223⟩,⟨(R u51 Z3007 51),Z7406,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z4779,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨(R u32 Z1635 32),Z5467,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2340,Z6624,Z2340,Z2340⟩,⟨Z3193,Z7549,Z3193,Z3193⟩⟩,⟨⟨Z989,Z4981,Z989,Z989⟩,⟨(R u116 Z1854 116),Z5746,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2477 112),Z6856,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3434,Z7788,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z308,Z3706,Z308,Z308⟩,⟨(R u89 Z1338 89),Z5151,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6143,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u119 Z2817 119),Z7302,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z565,Z4028,Z565,Z565⟩,⟨(R Z1516 u85 85),Z5284,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2240,Z6390,Z2240,Z2240⟩,⟨Z3052,Z7451,Z3052,Z3052⟩⟩,⟨⟨Z748,Z4911,Z748,Z748⟩,⟨(R u96 Z1655 96),Z5542,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2363 48),Z6743,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u119 Z3254 119),Z7597,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u116 Z1030 116),Z5007,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1911,Z5814,Z1911,Z1911⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7060,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3488,Z7825,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3530,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1143 u85 85),Z5055,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u70 Z1963 70),Z5866,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R u116 Z2674 116),Z7090,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z352 u67 67),Z3817,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1394,Z5197,Z1394,Z1394⟩,⟨Z2168,Z6294,Z2168,Z2168⟩,⟨(R u119 Z2870 119),Z7331,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4240,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),Z5347,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2285 112),Z6446,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7487,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4938,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1760 u66 66),Z5658,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2409 48),Z6796,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3326,Z7632,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3632,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1212 32),Z5072,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2016,Z5976,Z2016,Z2016⟩,⟨Z2750,Z7135,Z2750,Z2750⟩⟩,⟨⟨Z404,Z3855,Z404,Z404⟩,⟨(R u32 Z1425 32),Z5233,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2202,Z6324,Z2202,Z2202⟩,⟨Z2989,Z7378,Z2989,Z2989⟩⟩,⟨⟨Z671,Z4696,Z671,Z671⟩,⟨(R u96 Z1602 96),Z5380,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2326,Z6569,Z2326,Z2326⟩,⟨Z3158,Z7530,Z3158,Z3158⟩⟩,⟨⟨Z936,Z4967,Z936,Z936⟩,⟨Z1818,Z5712,Z1818,Z1818⟩,⟨(R u48 Z2461 48),Z6839,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3393,Z7761,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3670,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u89 Z1281 89),Z5133,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2050 48),Z6026,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2777,Z7157,Z2777,Z2777⟩⟩,⟨⟨(R Z534 u9 9),Z3875,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u21 Z1474 21),Z5266,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2227,Z6362,Z2227,Z2227⟩,⟨Z3018,Z7413,Z3018,Z3018⟩⟩,⟨⟨Z735,Z4808,Z735,Z735⟩,⟨(R u96 Z1643 96),Z5480,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2345,Z6680,Z2345,Z2345⟩,⟨Z3207,Z7559,Z3207,Z3207⟩⟩,⟨⟨(R Z1014 u52 52),Z4992,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1859,Z5771,Z1859,Z1859⟩,⟨(R u112 Z2481 112),Z6866,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3443,Z7795,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z318,Z3716,Z318,Z318⟩,⟨(R u89 Z1342 89),Z5164,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2110,Z6160,Z2110,Z2110⟩,⟨(R u119 Z2827 119),Z7307,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨(R Z591 u10 10),Z4068,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1522 32),Z5293,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2247 48),Z6400,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3073 u52 52),Z7456,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z764,Z4922,Z764,Z764⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5546,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2377 112),Z6766,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7603,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1036,Z5019,Z1036,Z1036⟩,⟨Z1923,Z5837,Z1923,Z1923⟩,⟨(R u113 Z2555 113),Z7066,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3495,Z7852,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36396 ok36396)
