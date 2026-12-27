import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s41262 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3482023) (lf 882790197145141274) (lf 2113540)) (node (lf 1315079681179164676) (lf 9297969744653746339864) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 125908377182341) (lf 9150485882748046737466) (lf 125908377182341) (lf 125908377182341)) (node (lf 6241869853) (lf 1157562556476244038) (lf 6241869853) (lf 6241869853))) (node (node (lf 7379382255801213173892) (lf 3350935) (lf 1062939679798427684) (lf 7379382255801213173892)) (node (lf 15772016779) (lf 837755301054070812) (lf 15772016779) (lf 15772016779)) (node (lf 181425459019851) (lf 1080981566769725526) (lf 181425459019851) (lf 181425459019851)) (node (lf 15638241445) (lf 7748371176069194350600) (lf 15638241445) (lf 15638241445))) (node (node (lf 1220629) (lf 3539313) (lf 9224434995226674561094) (lf 1220629)) (node (lf 64325524299813) (lf 954849990877544478) (lf 64325524299813) (lf 64325524299813)) (node (lf 8781650092016033906830) (lf 1157540562485264398) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057627309) (lf 7748515294555805351950) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 32437673631771) (lf 9150296708473952649232) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091067) (lf 9298077842039919706156) (lf 16980091067) (lf 16980091067)) (node (lf 119311441649815) (lf 1157552657918656538) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528305946681) (lf 9224416953340374351892) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 2483200005) (lf 3375377) (lf 8781596019677272358938) (lf 2483200005)) (node (lf 30239724216359) (lf 6198817663272125448220) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 1080966173606936634) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523604059) (lf 1157555960211685458) (lf 8523604059) (lf 8523604059))) (node (node (lf 5167620101) (lf 3260743) (lf 891803993469665318) (lf 5167620101)) (node (lf 130304812884133) (lf 9298140883638609985564) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 141303082745889) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642313) (lf 8560199052099731406856) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 99516339626117) (lf 3539325) (lf 9224416987425234813010) (lf 99516339626117)) (node (lf 12416639127) (lf 8855220874082240544808) (lf 12416639127) (lf 12416639127)) (node (lf 16174948557) (lf 1157516373631746068) (lf 16174948557) (lf 16174948557)) (node (lf 1648386740299874350) (lf 1062927585170522126) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 120409073868939) (lf 7822230214356251344912) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325103) (lf 918829989951537198) (lf 12819325103) (lf 12819325103)) (node (lf 5973385241) (lf 1157552658589745188) (lf 5973385241) (lf 5973385241)) (node (lf 8523833435) (lf 8781388851895389683734) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 13355835527) (lf 3522841) (lf 7748380198661611896868) (lf 13355835527)) (node (lf 1384489) (lf 6862945485923151052828) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 1080973870188331080) (lf 57729259986953) (lf 57729259986953)) (node (lf 778321) (lf 1126029660020228204) (lf 778321) (lf 778321))) (node (node (lf 96216999387271) (lf 3391829) (lf 8781713119864653971494) (lf 96216999387271)) (node (lf 16040583343) (lf 7600842271570151194654) (lf 16040583343) (lf 16040583343)) (node (lf 1062970472097464516) (lf 1157533965012746248) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9150666052579048063176) (lf 8559955861018387841038) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1252047977422454807) (lf 131954482593904) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639145) (lf 7527172394363048755240) (lf 12416639145) (lf 12416639145)) (node (lf 64327135158341) (lf 738678859641421846) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192107217) (lf 7305649324896429572116) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 17044242358287) (lf 9150512881256066826256) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564833) (lf 7822320306140008218676) (lf 1564833) (lf 1564833)) (node (lf 67626341195859) (lf 1157552658723962918) (lf 67626341195859) (lf 67626341195859)) (node (lf 114852675792886373586534460) (lf 945838392905187350) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 9740205152083657170948) (lf 3260709) (lf 8781541981979301953572) (lf 9740205152083657170948)) (node (lf 128105521160357) (lf 6862999529118679597084) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502109321) (lf 9298140911126400680014) (lf 119310502109321) (lf 119310502109321)) (node (lf 1810593) (lf 7305577260705321746440) (lf 1810593) (lf 1810593))) (node (node (lf 1187857) (lf 3342697) (lf 9224416979728653418564) (lf 1187857)) (node (lf 11879686313) (lf 8855274911780210950174) (lf 11879686313) (lf 11879686313)) (node (lf 114912858267791) (lf 1157506477624295438) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 7305649321597894688782) (lf 1941613) (lf 1941613))) (node (node (lf 1253401) (lf 6641530507245635469328) (lf 1253401) (lf 1253401)) (node (lf 1564859) (lf 8855401018067335692328) (lf 1564859) (lf 1564859)) (node (lf 990910679573217476) (lf 88520753315862) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8389566517) (lf 8560172037099036901396) (lf 8389566517) (lf 8389566517))) (node (node (lf 8191210140627843104910) (lf 6420178589958019465240) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1728707) (lf 8855337975369133785142) (lf 1728707) (lf 1728707)) (node (lf 122610245066907) (lf 107762944999492) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056881) (lf 738675009069023258) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 8560181047596826542106) (lf 1138823)) (node (lf 125905692598437) (lf 7896107267041817853976) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 8855364999165921312826) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8389369885) (lf 1062960573539254346) (lf 8389369885) (lf 8389369885))) (node (node (lf 7379454317793767399556) (lf 3473729) (lf 1125990074984333348) (lf 7379454317793767399556)) (node (lf 128654538801290) (lf 7600977378459460927516) (lf 128654538801290) (lf 128654538801290)) (node (lf 129207314784459) (lf 9298239996915272777818) (lf 129207314784459) (lf 129207314784459)) (node (lf 1062977070777794724) (lf 9224110701968642834440) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 46732801155093) (lf 3424633) (lf 945866980207509578) (lf 46732801155093)) (node (lf 12416622757) (lf 9298140884738121613342) (lf 12416622757) (lf 12416622757)) (node (lf 7583965263) (lf 1157554856136638478) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368016167116) (lf 8560181040999756775438) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1270046982769180699) (lf 7895963147455695224848) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12684992669) (lf 927836089694666796) (lf 12684992669) (lf 12684992669)) (node (lf 14430134471) (lf 1157555956453589018) (lf 14430134471) (lf 14430134471)) (node (lf 113643749955257345633878072) (lf 9224443974938138624020) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 11074084997) (lf 3522833) (lf 8781695098869074690074) (lf 11074084997)) (node (lf 161631833538599) (lf 6862900449926877265948) (lf 161631833538599) (lf 161631833538599)) (node (lf 8486466157489772093634) (lf 8855365006862502707272) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6376054815) (lf 1126015364221583442) (lf 6376054815) (lf 6376054815))) (node (node (lf 1207006484530069508) (lf 3457353) (lf 8707773021182350671910) (lf 1207006484530069508)) (node (lf 61027123585063) (lf 9298275991627431346204) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939109294114947140) (lf 1157503178686709768) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1621357445551554600) (lf 8781596009781667708936) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 810733705035423876) (lf 3473791) (lf 1071972167820623954) (lf 810733705035423876)) (node (lf 12282290327) (lf 7822230227550390878248) (lf 12282290327) (lf 12282290327)) (node (lf 16174948497) (lf 1157533965818052628) (lf 16174948497) (lf 16174948497)) (node (lf 1080995317913796814) (lf 1125977980356427790) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 981886983818403978) (lf 8043618164838932889616) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819226783) (lf 9150512897748741242926) (lf 12819226783) (lf 12819226783)) (node (lf 14564384981) (lf 141298250973220) (lf 14564384981) (lf 14564384981)) (node (lf 138004481663163) (lf 7453232285785140805654) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 7305658333200028598407) (lf 3277083) (lf 747687705881919524) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 9297915703657241051164) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 9298086866831360507980) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1056857) (lf 1157562559160598638) (lf 1056857) (lf 1056857))) (node (node (lf 113810124955787) (lf 3490139) (lf 9224443984833743274022) (lf 113810124955787)) (node (lf 3288719405) (lf 783713205037154334) (lf 3288719405) (lf 3288719405)) (node (lf 61028331806791) (lf 1157540562082611208) (lf 61028331806791) (lf 61028331806791)) (node (lf 9150666052579047833768) (lf 675618017215954958) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 100615985504407) (lf 5829855753602429288464) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416622745) (lf 8855337967672552390696) (lf 12416622745) (lf 12416622745)) (node (lf 64327672045589) (lf 882794047717539862) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507191877809) (lf 738671710534139924) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 52228882915343) (lf 1116971880881782800) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548449) (lf 927840487741177908) (lf 1548449) (lf 1548449)) (node (lf 50033349713947) (lf 1157555957258895398) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606779068) (lf 1062931983217033238) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 92919001325703) (lf 3211559) (lf 8560199067492894195748) (lf 92919001325703)) (node (lf 6789194545579406164104) (lf 6863008536317934354460) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769540) (lf 1080977168723214414) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2105553) (lf 675614718681071624) (lf 2105553) (lf 2105553))) (node (node (lf 3288473609) (lf 3342701) (lf 9224444001326417690692) (lf 3288473609)) (node (lf 16174686377) (lf 7600959365160463040542) (lf 16174686377) (lf 16174686377)) (node (lf 113813078204559) (lf 1157509776159227918) (lf 113813078204559) (lf 113813078204559)) (node (lf 68726792233005) (lf 8781388847497343172622) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84628054252200188107210760) (lf 7822122127965194256400) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16845856923) (lf 9298140890235679752232) (lf 16845856923) (lf 16845856923)) (node (lf 990909030104334484) (lf 738678859909857306) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528305913909) (lf 8560181044298291658772) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 270365) (lf 8043492068447412797464) (lf 270365) (lf 270365)) (node (lf 1459208065542299652) (lf 927841587252805686) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 120410684874907) (lf 909835987185123398) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 7453232287984164061210) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1089541) (lf 3178765) (lf 7748542322750639390746) (lf 1089541)) (node (lf 125906229502117) (lf 9298086838244058185752) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468220762757857351) (lf 8043744288718243676218) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14832853149) (lf 111061479882826) (lf 14832853149) (lf 14832853149))) (node (node (lf 1269899) (lf 3178821) (lf 8560172046994641551398) (lf 1269899)) (node (lf 3288703013) (lf 8043708243428550230044) (lf 3288703013) (lf 3288703013)) (node (lf 8043708269824413548682) (lf 9298276037806919712880) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15638257831) (lf 747672312719130632) (lf 15638257831) (lf 15638257831))) (node (node (lf 10182981059645284720644) (lf 3539321) (lf 9224416983027188301898) (lf 10182981059645284720644)) (node (lf 12148056213) (lf 1116979577463177246) (lf 12148056213) (lf 12148056213)) (node (lf 7583965257) (lf 141296774578190) (lf 7583965257) (lf 7583965257)) (node (lf 9298226494919463764140) (lf 909805197839646734) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 102815008792731) (lf 7600833256674315042832) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341883) (lf 819750798149206062) (lf 8523341883) (lf 8523341883)) (node (lf 122609976533143) (lf 1157562553523453978) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153058409375531192) (lf 693636813771980822) (lf 1153058409375531192) (lf 1153058409375531192)))) (node (node (node (lf 13221798021) (lf 3211543) (lf 1062934182240288794) (lf 13221798021)) (node (lf 127005875314855) (lf 7822131141761518780444) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466157489704943750) (lf 954873080621727816) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 14967070935) (lf 1157555961688080488) (lf 14967070935) (lf 14967070935))) (node (node (lf 43432789811215) (lf 3195211) (lf 8560235097389424853030) (lf 43432789811215)) (node (lf 11879702671) (lf 7379454321087469649950) (lf 11879702671) (lf 11879702671)) (node (lf 130305886871749) (lf 725164211529007112) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789388489) (lf 9224416946743304585224) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 954862087519248516) (lf 878288799225069596) (lf 9224435013918372233320) (lf 954862087519248516)) (node (lf 3825655833) (lf 8855256902879259574312) (lf 3825655833) (lf 3825655833)) (node (lf 6107603027) (lf 1044923634168954900) (lf 6107603027) (lf 6107603027)) (node (lf 1080995317645164718) (lf 6125012668180596998164) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 4093878299) (lf 900799098767605776) (lf 4093878299) (lf 4093878299)) (node (lf 499769) (lf 8855401021365870575662) (lf 499769) (lf 499769)) (node (lf 14564368585) (lf 1157532867514368038) (lf 14564368585) (lf 14564368585)) (node (lf 1135045110511911098) (lf 9224119716864478986262) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 40133852209157) (lf 3490077) (lf 7748515306650433257508) (lf 40133852209157)) (node (lf 89464347826477860678565896) (lf 7822194192156302082076) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128106595147973) (lf 1080976069211586636) (lf 128106595147973) (lf 128106595147973)) (node (lf 1827037) (lf 6124958618387998687240) (lf 1827037) (lf 1827037))) (node (node (lf 113811198697607) (lf 3408225) (lf 8560199085085080240196) (lf 113811198697607)) (node (lf 7583703085) (lf 6863008537417445982238) (lf 7583703085) (lf 7583703085)) (node (lf 61028197556239) (lf 1157554855733985288) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906726091) (lf 7453178238191565750286) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782161559) (lf 7526956208386795044880) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622809) (lf 918826691416653864) (lf 16711622809) (lf 16711622809)) (node (lf 102762974726248130400518164) (lf 1157536164975558678) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445818464106941382832) (lf 7453232284685629177876) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 86440483642843358226989070) (lf 6346382606463792283672) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 2105529) (lf 8855419039062914973748) (lf 2105529) (lf 2105529)) (node (lf 104575551798932480008470554) (lf 891820489163980868) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 14093889002893577404510) (lf 6125057707475405668378) (lf 14093889002893577404510) (lf 14093889002893577404510)))) (node (node (node (lf 110510650499205) (lf 3408169) (lf 8560235096289913225252) (lf 110510650499205)) (node (lf 8560118009301034123400) (lf 7379535384781250838556) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769480) (lf 981901275455766612) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925349) (lf 7305604282303086018568) (lf 1925349) (lf 1925349))) (node (node (lf 97316511015049) (lf 3309935) (lf 909835984165224518) (lf 97316511015049)) (node (lf 12483739828) (lf 918821193858514974) (lf 12483739828) (lf 12483739828)) (node (lf 131406606491847) (lf 1157516373229092878) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507057873069) (lf 7305658328797149446158) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 119307280507017) (lf 6346391609265000529936) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107771) (lf 1116985075021316136) (lf 8389107771) (lf 8389107771)) (node (lf 52232641470535) (lf 1157532866709061658) (lf 52232641470535) (lf 52232641470535)) (node (lf 16644882646) (lf 8560199058696801173524) (lf 16644882646) (lf 16644882646))) (node (node (lf 1319069) (lf 7527028270378879615000) (lf 1319069) (lf 1319069)) (node (lf 125907840344261) (lf 9150566945342316298294) (lf 125907840344261) (lf 125907840344261)) (node (lf 8191345281055680184474) (lf 1044943976006484038) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3227907) (lf 8781397861293667696666) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 4630585349) (lf 3162383) (lf 909811794909413402) (lf 4630585349)) (node (lf 1026915284316102788) (lf 954846692342661144) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 179226167328839) (lf 9150566947541339553850) (lf 179226167328839) (lf 179226167328839)) (node (lf 16980353229) (lf 1044950573076250706) (lf 16980353229) (lf 16980353229))) (node (node (lf 5167521797) (lf 3342661) (lf 7453376409769309945894) (lf 5167521797)) (node (lf 12684992677) (lf 954848891365916700) (lf 12684992677) (lf 12684992677)) (node (lf 1679437) (lf 88519813898248) (lf 1679437) (lf 1679437)) (node (lf 1892551) (lf 9224254817156718952456) (lf 1892551) (lf 1892551))) (node (node (lf 117108525703317) (lf 3391869) (lf 9224444004624952574026) (lf 117108525703317)) (node (lf 1499191) (lf 7379481348182792060968) (lf 1499191) (lf 1499191)) (node (lf 14027448521) (lf 1157507577538592788) (lf 14027448521) (lf 14027448521)) (node (lf 69826572574767) (lf 9224317870850037137422) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 120409073885339) (lf 7600842263873569800208) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243487) (lf 8855337970971087274030) (lf 4228243487) (lf 4228243487)) (node (lf 8120901719) (lf 1157533966891794468) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979451) (lf 7305649325995941199894) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 11208302727) (lf 3408153) (lf 1125984577426194458) (lf 11208302727)) (node (lf 1035927981531660455) (lf 9150296715071022415900) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 40136939708425) (lf 963880279876485192) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967038111) (lf 1157562558757945448) (lf 14967038111) (lf 14967038111))) (node (node (lf 1216014782356914191) (lf 3342667) (lf 9224317884044176670758) (lf 1216014782356914191)) (node (lf 12819226791) (lf 8043555122140730982430) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898132676) (lf 1157516372826439688) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803273) (lf 1125974681821544456) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 47830836387863) (lf 878304192522305566) (lf 1126029657402933356) (lf 47830836387863)) (node (lf 3825541145) (lf 7600896320263237877800) (lf 3825541145) (lf 3825541145)) (node (lf 117661972979906) (lf 1071945231933227028) (lf 117661972979906) (lf 117661972979906)) (node (lf 111225898279995991998988336) (lf 693635714260353044) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 990879889489084564) (lf 918813497277120528) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 96718788214909369626001440) (lf 9150666020136072118318) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14564270233) (lf 1157536166049300518) (lf 14564270233) (lf 14564270233)) (node (lf 68727329366109) (lf 891795197376643094) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 40134926082057) (lf 3440927) (lf 7453376408669798318116) (lf 40134926082057)) (node (lf 128104447402121) (lf 7527055294175667142684) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 8855401038958056620110) (lf 128106595147913) (lf 128106595147913)) (node (lf 1826977) (lf 9224011622776840503304) (lf 1826977) (lf 1826977))) (node (node (lf 7600842263877932630150) (lf 3514795) (lf 8560235113882099269700) (lf 7600842263877932630150)) (node (lf 11879702701) (lf 7527109338470707314718) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300615) (lf 141296371925000) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958123) (lf 693632415725469710) (lf 1958123) (lf 1958123))) (node (node (lf 963857191877664902) (lf 8043465042451602014224) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1548475) (lf 9298086847040151207976) (lf 1548475) (lf 1548475)) (node (lf 121510330785941) (lf 1062938032812687382) (lf 121510330785941) (lf 121510330785941)) (node (lf 1007699) (lf 9224119715764967358484) (lf 1007699) (lf 1007699))) (node (node (lf 87421577519247) (lf 7526974227183351070744) (lf 87421577519247) (lf 87421577519247)) (node (lf 9445588753034933305504) (lf 1116991672091082804) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 138003542139083) (lf 1044942876494856260) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105473) (lf 7748371185964799000602) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110511187435657) (lf 3522857) (lf 8781695104366632828964) (lf 110511187435657)) (node (lf 12550774923) (lf 8043618171436002656284) (lf 12550774923) (lf 12550774923)) (node (lf 1486237360290627659) (lf 8855419057754612645974) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1925315) (lf 9224065665972369047560) (lf 1925315) (lf 1925315))) (node (node (lf 936836693155233928) (lf 3441009) (lf 8707908146763358076998) (lf 936836693155233928)) (node (lf 1482805) (lf 9298086841542593069086) (lf 1482805) (lf 1482805)) (node (lf 8191291231262545068174) (lf 1157533965415399438) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091621) (lf 8707610878401625505806) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7969822190145161576596) (lf 7526983229984559317008) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8389107741) (lf 8043618180232095678508) (lf 8389107741) (lf 8389107741)) (node (lf 119311441748167) (lf 1157536165243994138) (lf 119311441748167) (lf 119311441748167)) (node (lf 15436791990) (lf 8781596016378737475604) (lf 15436791990) (lf 15436791990))) (node (node (lf 29140078370853) (lf 7527046284777389129752) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907571875973) (lf 1116992771602710582) (lf 125907571875973) (lf 125907571875973)) (node (lf 9224371956382669815962) (lf 1157555959406379078) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326211) (lf 7453367395972985421850) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 1106053) (lf 3514795) (lf 9224254827052323602458) (lf 1106053)) (node (lf 1315079681447600132) (lf 819738703521300504) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8412670172896167502018) (lf 8043699252721969889338) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8389369941) (lf 945866983227408458) (lf 8389369941) (lf 8389369941))) (node (node (lf 7379454313395251101828) (lf 3375425) (lf 9224434976534976888868) (lf 7379454313395251101828)) (node (lf 15772115083) (lf 7527172387765978988572) (lf 15772115083) (lf 15772115083)) (node (lf 120410416455883) (lf 1117010363788755030) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676933) (lf 8560027915313891016712) (lf 15906676933) (lf 15906676933))) (node (node (lf 15944596496389) (lf 3252619) (lf 1126008766682005574) (lf 15944596496389)) (node (lf 64324987297813) (lf 8043744273325080887326) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 1044923633766301710) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 8781532962685419290638) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 50029859676187) (lf 9297870661063897497616) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058221) (lf 918828890439909420) (lf 12685058221) (lf 12685058221)) (node (lf 122609976631495) (lf 1062938033081122842) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872528070710125199416) (lf 1062930883705405460) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 4630683653) (lf 3408145) (lf 945840591928442906) (lf 4630683653)) (node (lf 1324087980348211239) (lf 6346391615862070296604) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 118210990497927) (lf 1116994970625966138) (lf 118210990497927) (lf 118210990497927)) (node (lf 6376087583) (lf 141301337981010) (lf 6376087583) (lf 6376087583))) (node (node (lf 5167751197) (lf 3293511) (lf 9224263840848648126502) (lf 5167751197)) (node (lf 1062952877965025444) (lf 981870489130188828) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436448837) (lf 17247928353) (lf 5436448837) (lf 5436448837)) (node (lf 66528037642281) (lf 909801899304763400) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 117108525670533) (lf 3359103) (lf 8781713144053909782610) (lf 117108525670533)) (node (lf 1515703) (lf 9150368779262130241576) (lf 1515703) (lf 1515703)) (node (lf 14027432081) (lf 882794047583322132) (lf 14027432081) (lf 14027432081)) (node (lf 132507192090799) (lf 9224434964440348983310) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 837756402579759242) (lf 7896026197850478526480) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325087) (lf 7896134300734210031662) (lf 12819325087) (lf 12819325087)) (node (lf 8120901705) (lf 1157554857613033508) (lf 8120901705) (lf 8120901705)) (node (lf 8523833403) (lf 738672810045767702) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11208417415) (lf 3162395) (lf 8560036937906308562980) (lf 11208417415)) (node (lf 22542605918217) (lf 7379454319987958022172) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166948361) (lf 1117002667207360584) (lf 48933166948361) (lf 48933166948361)) (node (lf 761945) (lf 1157562559026380908) (lf 761945) (lf 761945))) (node (node (lf 113809185431687) (lf 3424597) (lf 1062940779310055462) (lf 113809185431687)) (node (lf 16040452239) (lf 8043564129339985739806) (lf 16040452239) (lf 16040452239)) (node (lf 1062970472298815684) (lf 909815644542287880) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 9150666052579048063144) (lf 666610817961197582) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1252047979033067543) (lf 136352529105016) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416639129) (lf 7600959370658021179432) (lf 12416639129) (lf 12416639129)) (node (lf 46734814781461) (lf 1157515274254319638) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192107185) (lf 7453223277486374420500) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 34636696870935) (lf 927820696531877904) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105535) (lf 900818889976905780) (lf 2105535) (lf 2105535)) (node (lf 52232909905947) (lf 1062940782329954342) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067180221) (lf 9224317875248083648534) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 84122371432583) (lf 3309861) (lf 891802893958037540) (lf 84122371432583)) (node (lf 128104447385737) (lf 7822230220953321111580) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 981897976920883278) (lf 128106595131529) (lf 128106595131529)) (node (lf 1777873) (lf 8559955857719852957704) (lf 1777873) (lf 1777873))) (node (node (lf 1140973577) (lf 3178861) (lf 1062957271984472132) (lf 1140973577)) (node (lf 11879686289) (lf 9150422816960100646942) (lf 11879686289) (lf 11879686289)) (node (lf 131405666967695) (lf 725162012908371982) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930637) (lf 7453223274187839537166) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13745439023113) (lf 6862891436130552741904) (lf 13745439023113) (lf 13745439023113)) (node (lf 16845889723) (lf 9298122875837170237480) (lf 16845889723) (lf 16845889723)) (node (lf 8117540287063797563540) (lf 141297311449110) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852433461) (lf 882786898610257940) (lf 7852433461) (lf 7852433461))) (node (node (lf 8191210140627843072142) (lf 6862900447727854010392) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1613893) (lf 9150485880549023481910) (lf 1613893) (lf 1613893)) (node (lf 138003676356811) (lf 141300398456900) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105597) (lf 9224110711864247484442) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 8707755000186771390490) (lf 1597575)) (node (lf 99517145063557) (lf 900803496814116888) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670172895966150788) (lf 9150512904345811009594) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14832853205) (lf 1157554860163170378) (lf 14832853205) (lf 14832853205))) (node (node (lf 10403045515) (lf 3506497) (lf 7305793449980110340134) (lf 10403045515)) (node (lf 128655344107658) (lf 8043699236229295472668) (lf 128655344107658) (lf 128655344107658)) (node (lf 120410282221707) (lf 1080983765792981082) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040927463) (lf 7453232278088559411208) (lf 16040927463) (lf 16040927463))) (node (node (lf 46732801187861) (lf 3449251) (lf 9224317903835385970762) (lf 46732801187861)) (node (lf 12416622741) (lf 981871588641816606) (lf 12416622741) (lf 12416622741)) (node (lf 5436465169) (lf 1071945231530573838) (lf 5436465169) (lf 5436465169)) (node (lf 9298240007368016167084) (lf 891790799330131982) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1270064574955225115) (lf 8043537100045640073232) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16980091053) (lf 1080958477025542188) (lf 16980091053) (lf 16980091053)) (node (lf 118211661586583) (lf 88521021751322) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712016089) (lf 1125981278891311124) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 13221568645) (lf 3178773) (lf 1044919783730774042) (lf 13221568645)) (node (lf 100617059377319) (lf 7379409283991684235292) (lf 100617059377319) (lf 100617059377319)) (node (lf 7896134315035445444742) (lf 9150512912042392404040) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8523604047) (lf 1157562557281550418) (lf 8523604047) (lf 8523604047))) (node (node (lf 1207006484530167812) (lf 3490121) (lf 8781559997477323096102) (lf 1207006484530167812)) (node (lf 61026049777679) (lf 1116978477951549468) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 725160912994074632) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621361843598065704) (lf 945830696323792904) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 954848893111279748) (lf 3506559) (lf 9224444009022999085138) (lf 954848893111279748)) (node (lf 1499303) (lf 8855247895680004816936) (lf 1499303) (lf 1499303)) (node (lf 1728595) (lf 909815645347594260) (lf 1728595) (lf 1728595)) (node (lf 1080995317913796782) (lf 6124994653782087483412) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 981886983952621706) (lf 7527172381168909221904) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 516157) (lf 9298086850338686091310) (lf 516157) (lf 516157)) (node (lf 14564384969) (lf 1125990077601628196) (lf 14564384969) (lf 14564384969)) (node (lf 138555311341786) (lf 7748380190965030502422) (lf 138555311341786) (lf 138555311341786)))) (node (node (node (lf 1122313) (lf 3375389) (lf 9224119724561060380708) (lf 1122313)) (node (lf 26940786647049) (lf 6641602571436743295004) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485861384) (lf 954875279644983372) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1056849) (lf 141304022384756) (lf 1056849) (lf 1056849))) (node (node (lf 113811198697611) (lf 3539291) (lf 1125991174495961126) (lf 113811198697611)) (node (lf 3288719377) (lf 6862999530218191224862) (lf 3288719377) (lf 3288719377)) (node (lf 52232104534087) (lf 1044923633363648520) (lf 52232104534087) (lf 52232104534087)) (node (lf 9150666052578913616040) (lf 6051225688587089690638) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 118208171548823) (lf 6346364587667236257808) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622837) (lf 9298059825442386935848) (lf 16711622837) (lf 16711622837)) (node (lf 64327135043605) (lf 891801246972297238) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107210014928) (lf 9224110708565712601108) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 52231030431771) (lf 1134986279391297552) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105533) (lf 9150539922645040398388) (lf 2105533) (lf 2105533)) (node (lf 67626072694811) (lf 91270270582822) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872513899808129212) (lf 9224434968838395494422) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 110511187370119) (lf 3227943) (lf 8781559996377811468324) (lf 110511187370119)) (node (lf 8560118009301034123428) (lf 7896026204447548293148) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7969930299079227113608) (lf 1117005965742243918) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1712289) (lf 9224047651573859532808) (lf 1712289) (lf 1712289))) (node (node (lf 5435957257) (lf 3211631) (lf 1126007667170377796) (lf 5435957257)) (node (lf 16174686353) (lf 8043681222930297585694) (lf 16174686353) (lf 16174686353)) (node (lf 131406606491851) (lf 738678859104550926) (lf 131406606491851) (lf 131406606491851)) (node (lf 1639378441600868396) (lf 738668411999256590) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 84628054252200188107194376) (lf 7895909104260166680592) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16845856923) (lf 9150666016837537234984) (lf 16845856923) (lf 16845856923)) (node (lf 990910679573102740) (lf 747686059164614682) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 68727329169461) (lf 8707754996888236507156) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 270361) (lf 6641584554839210524696) (lf 270361) (lf 270361)) (node (lf 1459212463588810756) (lf 954863185017077814) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 138003407855771) (lf 1157536168196784198) (lf 138003407855771) (lf 138003407855771)) (node (lf 3187075) (lf 7748380193164053757978) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 73733) (lf 3244301) (lf 8560199061995336056858) (lf 73733)) (node (lf 125905692565637) (lf 927825094578389016) (lf 125905692565637) (lf 125905692565637)) (node (lf 1468220762757857351) (lf 9298122885732774887482) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14832804045) (lf 141300801110090) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624369291) (lf 3195205) (lf 8781532975879558823974) (lf 13624369291)) (node (lf 7315234853) (lf 8043735265026314502172) (lf 7315234853) (lf 7315234853)) (node (lf 8634004080183119200394) (lf 1117024657439916144) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1958119) (lf 9224119709167897591816) (lf 1958119) (lf 1958119))) (node (node (lf 10182981059645553156100) (lf 3187075) (lf 1062960570519355466) (lf 10182981059645553156100)) (node (lf 101716973625493) (lf 1134993975972691998) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436416017) (lf 1125988427059118094) (lf 5436416017) (lf 5436416017)) (node (lf 9298240007367613317292) (lf 9224281842053018107918) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 120407194837147) (lf 7822194185559232315408) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309039) (lf 8043618181331607306286) (lf 4228309039) (lf 4228309039)) (node (lf 14430036119) (lf 747687708901818404) (lf 14430036119) (lf 14430036119)) (node (lf 2056315) (lf 9224065673668950442006) (lf 2056315) (lf 2056315)))) (node (node (node (lf 882795696851320965) (lf 3277079) (lf 9224434971037418749978) (lf 882795696851320965)) (node (lf 127004935774343) (lf 7895918118056491204636) (lf 127004935774343) (lf 127004935774343)) (node (lf 1646665) (lf 8043744296414825070664) (lf 1646665) (lf 1646665)) (node (lf 14967070927) (lf 127554154299496) (lf 14967070927) (lf 14967070927))) (node (node (lf 43433863553039) (lf 3244363) (lf 8707809049979369701414) (lf 43433863553039)) (node (lf 16040468655) (lf 8043537107742221467678) (lf 16040468655) (lf 16040468655)) (node (lf 130306960629963) (lf 1157509775756574728) (lf 130306960629963) (lf 130306960629963)) (node (lf 136904835899593) (lf 1062924286635638792) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7822230220957885309060) (lf 878304192388087836) (lf 9224444021117626990696) (lf 7822230220957885309060)) (node (lf 8120639543) (lf 9150404808059149271080) (lf 8120639543) (lf 8120639543)) (node (lf 1522266157846528083) (lf 1157552657516003348) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1076488969238724782) (lf 7305604288900155785236) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 6241361947) (lf 7600977371862391160848) (lf 6241361947) (lf 6241361947)) (node (lf 499761) (lf 9150548926545760272430) (lf 499761) (lf 499761)) (node (lf 16711885013) (lf 891803996489564198) (lf 16711885013) (lf 16711885013)) (node (lf 138004414546106) (lf 882787998121885718) (lf 138004414546106) (lf 138004414546106)))) (node (node (node (lf 22541666230281) (lf 3522845) (lf 8781532974780047196196) (lf 22541666230281)) (node (lf 92919941079177) (lf 8043555121041219354652) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514274869385) (lf 1117004866230616140) (lf 110514274869385) (lf 110514274869385)) (node (lf 1827033) (lf 7231763262812585050120) (lf 1827033) (lf 1827033))) (node (node (lf 113811198828687) (lf 3440993) (lf 8781560013969997512772) (lf 113811198828687)) (node (lf 3288670225) (lf 8043600158137004769310) (lf 3288670225) (lf 3288670225)) (node (lf 61029271330887) (lf 1071945231127920648) (lf 61029271330887) (lf 61029271330887)) (node (lf 1941739) (lf 8559982882616152113166) (lf 1941739) (lf 1941739))) (node (node (lf 118208171532423) (lf 7600743184681767469072) (lf 118208171532423) (lf 118208171532423)) (node (lf 1531963) (lf 8043708250025619996712) (lf 1531963) (lf 1531963)) (node (lf 119311307530437) (lf 945844442500841494) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445818463007429755056) (lf 7748380189865518874644) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 86441664369572614550798358) (lf 6641530511643681980440) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1450145) (lf 981883683269722164) (lf 1450145) (lf 1450145)) (node (lf 121510733439179) (lf 1157533969039278148) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093889002893577404478) (lf 7231862351899992031258) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 92919001325701) (lf 3424553) (lf 8781596025174830497828) (lf 92919001325701)) (node (lf 8560118009301034107016) (lf 7527109337371195686940) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443753096) (lf 1080980467258097748) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1876163) (lf 7453178234893030866952) (lf 1876163) (lf 1876163))) (node (node (lf 114908697059465) (lf 3342703) (lf 9224281872839343685702) (lf 114908697059465)) (node (lf 1491124) (lf 8043708244528061857822) (lf 1491124) (lf 1491124)) (node (lf 122609439662223) (lf 882794047180668942) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104127639757) (lf 7453232281387094294542) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 101715094446217) (lf 6641539514444890226704) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074925) (lf 1134999473530830888) (lf 4094074925) (lf 4094074925)) (node (lf 47834326425623) (lf 891801247240732698) (lf 47834326425623) (lf 47834326425623)) (node (lf 16644882614) (lf 8707773011286746021908) (lf 16644882614) (lf 16644882614))) (node (node (lf 1319065) (lf 7895963151853741735960) (lf 1319065) (lf 1319065)) (node (lf 112713432342661) (lf 981884782781349942) (lf 112713432342661) (lf 112713432342661)) (node (lf 9224371956933029675162) (lf 1157552660871446598) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260675) (lf 747682208323780634) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 172037) (lf 3211535) (lf 9224281848650087874586) (lf 172037)) (node (lf 1026919682362613892) (lf 1080947481909264408) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 118211393167559) (lf 9298140900131284402234) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832738461) (lf 1157552661676752978) (lf 14832738461) (lf 14832738461))) (node (node (lf 3020136465) (lf 3162439) (lf 7748524314949199642662) (lf 3020136465)) (node (lf 15906218149) (lf 8043744272225569259548) (lf 15906218149) (lf 15906218149)) (node (lf 59928551710789) (lf 88520753422358) (lf 59928551710789) (lf 59928551710789)) (node (lf 1892519) (lf 7453376393276635529224) (lf 1892519) (lf 1892519))) (node (node (lf 99516071190661) (lf 3416479) (lf 1126010965705261130) (lf 99516071190661)) (node (lf 31339772698647) (lf 7600842277067709333544) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948559) (lf 725164212334313492) (lf 16174948559) (lf 16174948559)) (node (lf 62129856700463) (lf 8707908115977032499214) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 102815008776331) (lf 8043564121643404345360) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341871) (lf 9150485876150976970798) (lf 8523341871) (lf 8523341871)) (node (lf 5973401625) (lf 909817295487451172) (lf 5973401625) (lf 5973401625)) (node (lf 8389615707) (lf 7453223278585886048278) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 13355786375) (lf 3424537) (lf 7231871364596804927524) (lf 13355786375)) (node (lf 1035923583082487942) (lf 9297870667660967264284) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535120453641) (lf 8855419050058031251528) (lf 44535120453641) (lf 44535120453641)) (node (lf 14966972575) (lf 1157555961956515948) (lf 14966972575) (lf 14966972575))) (node (node (lf 1216014783430656015) (lf 3391821) (lf 8781695105466144456742) (lf 1216014783430656015)) (node (lf 11745419407) (lf 6862972508620426952734) (lf 11745419407) (lf 11745419407)) (node (lf 990906280989769924) (lf 882794046778015752) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136905372803241) (lf 6051198666989325418510) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 47832447000599) (lf 107214598553654) (lf 1126030756914561134) (lf 47832447000599)) (node (lf 8120639529) (lf 8043618178033072422952) (lf 8120639529) (lf 8120639529)) (node (lf 119860996235458) (lf 1157555956050935828) (lf 119860996235458) (lf 119860996235458)) (node (lf 111225898279995991730552880) (lf 9224065672569438814228) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 990895282853224602) (lf 7822347307946563190800) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564861) (lf 1080959576537169966) (lf 1564861) (lf 1564861)) (node (lf 16711884953) (lf 945847192018108454) (lf 16711884953) (lf 16711884953)) (node (lf 68727329366077) (lf 9224263832052555104278) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 9740061028098951421956) (lf 3178789) (lf 7748524313849688014884) (lf 9740061028098951421956)) (node (lf 97318121808009) (lf 7600842270470639566876) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035269) (lf 9298122896727891165262) (lf 128107132035269) (lf 128107132035269)) (node (lf 1810649) (lf 6051198663690790535176) (lf 1810649) (lf 1810649))) (node (node (lf 7600842271574581174410) (lf 3539297) (lf 945863681672626244) (lf 7600842271574581174410)) (node (lf 11879702697) (lf 7600896314765679738910) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967755) (lf 1125988426656464904) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250187) (lf 9224065669270903930894) (lf 16846250187) (lf 16846250187))) (node (node (lf 963870386419859607) (lf 5829873768000938803216) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107355) (lf 927833890671411240) (lf 12685107355) (lf 12685107355)) (node (lf 117112149942421) (lf 1157554856673509398) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389599349) (lf 7305793440084505690132) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606218043535) (lf 7895909108658213191704) (lf 122606218043535) (lf 122606218043535)) (node (lf 1614019) (lf 1135006070600597556) (lf 1614019) (lf 1614019)) (node (lf 121510733373595) (lf 1157552660737228868) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056895) (lf 8560027925209495666714) (lf 1056895) (lf 1056895)))) (node (node (node (lf 110512261177481) (lf 3391797) (lf 1044925281288912932) (lf 110512261177481)) (node (lf 15772115117) (lf 8855274910680699322396) (lf 15772115117) (lf 15772115117)) (node (lf 1486237360290627659) (lf 9298140915524447191126) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 128658297356482) (lf 6125057697579801018376) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 936845490254913678) (lf 3457393) (lf 1044943972986585158) (lf 936845490254913678)) (node (lf 31339638464533) (lf 927828393113272350) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781587041621250719886) (lf 909815644944941070) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057823917) (lf 8781397854696597929998) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7969822190145161576584) (lf 7600770206279531741200) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685107381) (lf 7527172396562072010796) (lf 12685107381) (lf 12685107381)) (node (lf 14564384979) (lf 945844442769276954) (lf 14564384979) (lf 14564384979)) (node (lf 2039929) (lf 945837293393559572) (lf 2039929) (lf 2039929))) (node (node (lf 10773132750418941878276) (lf 7600842268271616311320) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 125908377247941) (lf 1135007170112225334) (lf 125908377247941) (lf 125908377247941)) (node (lf 6241869909) (lf 108862456627270) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 7748515301152875118618) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 1138821) (lf 3547567) (lf 7453376403172240179226) (lf 1138821)) (node (lf 99517413531813) (lf 7600896311467144855576) (lf 99517413531813) (lf 99517413531813)) (node (lf 7822338331541218279556) (lf 918836587021303866) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6241820701) (lf 1157540566511796298) (lf 6241820701) (lf 6241820701))) (node (node (lf 7379454317793297612932) (lf 3408193) (lf 1071946879053185060) (lf 7379454317793297612932)) (node (lf 102266259734666) (lf 8043681221830785957916) (lf 102266259734666) (lf 102266259734666)) (node (lf 129206509478091) (lf 1135024762298269782) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906676901) (lf 8781388844198808289288) (lf 15906676901) (lf 15906676901))) (node (node (lf 29139004497941) (lf 3375481) (lf 8560235117180634153034) (lf 29139004497941)) (node (lf 11363716799950966136868) (lf 8855419026968287068190) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436465229) (lf 1157552657113350158) (lf 5436465229) (lf 5436465229)) (node (lf 130307497500845) (lf 882783600075374606) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 50031738724379) (lf 6862945479326081286160) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058205) (lf 8043708252224643252268) (lf 12685058205) (lf 12685058205)) (node (lf 14967038163) (lf 1157554856941944858) (lf 14967038163) (lf 14967038163)) (node (lf 13872528070710125068344) (lf 9224434967738883866644) (lf 13872528070710125068344) (lf 13872528070710125068344)))) (node (node (node (lf 4630814725) (lf 3440913) (lf 9224317877447106904090) (lf 4630814725)) (node (lf 161631296618535) (lf 6420178592157042720796) (lf 161631296618535) (lf 161631296618535)) (node (lf 118211393151111) (lf 8855355999663247949896) (lf 118211393151111) (lf 118211393151111)) (node (lf 6376054863) (lf 1126015363751493665) (lf 6376054863) (lf 6376054863))) (node (node (lf 1206988891270283268) (lf 3342663) (lf 7748542329347709157414) (lf 1206988891270283268)) (node (lf 1433647) (lf 9298239962830412316700) (lf 1433647) (lf 1433647)) (node (lf 6241755205) (lf 141304022384673) (lf 6241755205) (lf 6241755205)) (node (lf 62129453998121) (lf 9224281838754483224584) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117110136348821) (lf 3383707) (lf 1062964968565866578) (lf 117110136348821)) (node (lf 12819292311) (lf 9297942731852075089960) (lf 12819292311) (lf 12819292311)) (node (lf 16174948553) (lf 1157532866306408468) (lf 16174948553) (lf 16174948553)) (node (lf 132507192058031) (lf 1071934784425279502) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 981871590655615114) (lf 819734305474789392) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819292335) (lf 8043708253324154880046) (lf 12819292335) (lf 12819292335)) (node (lf 5973286937) (lf 1157555957124677668) (lf 5973286937) (lf 5973286937)) (node (lf 69827243499579) (lf 9224110709665224228886) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 13355901063) (lf 3195163) (lf 8707610890496253411364) (lf 13355901063)) (node (lf 57727112241189) (lf 7527028272577902870556) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 1135017065716875336) (lf 57729259970569) (lf 57729259970569)) (node (lf 761937) (lf 141303217029230) (lf 761937) (lf 761937))) (node (node (lf 113811198713999) (lf 3473749) (lf 9224434977634488516646) (lf 113811198713999)) (node (lf 131403384938639) (lf 8855220868584682405918) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 1157536164036034568) (lf 1695823) (lf 1695823)) (node (lf 8855486620552901755048) (lf 9224038647673139658766) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1252047979033116695) (lf 138551552360572) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16711622839) (lf 7896107275837910876200) (lf 16711622839) (lf 16711622839)) (node (lf 64327135158293) (lf 747686058896179222) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507192074449) (lf 8560027921910960783380) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 52228882915351) (lf 954842294296150032) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548473) (lf 918833288486420532) (lf 1548473) (lf 1548473)) (node (lf 52232909840411) (lf 1157554857747251238) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153060609606910172) (lf 1044917584707518486) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 92918464454791) (lf 3326245) (lf 9224263839749136498724) (lf 92918464454791)) (node (lf 128104984289417) (lf 9150395794262824747036) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035209) (lf 9150666037728258162766) (lf 128107132035209) (lf 128107132035209)) (node (lf 2105561) (lf 666607519426314248) (lf 2105561) (lf 2105561))) (node (node (lf 3288473615) (lf 3244397) (lf 9224434994127162933316) (lf 3288473615)) (node (lf 16174686381) (lf 9297996769550045495326) (lf 16174686381) (lf 16174686381)) (node (lf 122609439695047) (lf 1157507577135939598) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727060930605) (lf 7748371179367729233934) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84626873552489231146975240) (lf 7379400270195359711248) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1532059) (lf 8855419032465845207080) (lf 1532059) (lf 1532059)) (node (lf 990910679573217428) (lf 1125988427595989014) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 68727597867093) (lf 9224254823753788719124) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1318945) (lf 7379409281792660979736) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 900819989488533558) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245001371) (lf 1126007669787672644) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105593) (lf 7231871359099246788634) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1597579) (lf 3293449) (lf 891797396399898650) (lf 1597579)) (node (lf 125906229469349) (lf 918817895323631640) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 9298086856935755857978) (lf 1630279) (lf 1630279)) (node (lf 14832853197) (lf 1071967772794011722) (lf 14832853197) (lf 14832853197))) (node (node (lf 1171595) (lf 3522881) (lf 7453367402570055188518) (lf 1171595)) (node (lf 128655344124042) (lf 918820094346887196) (lf 128655344124042) (lf 128655344124042)) (node (lf 129207314800843) (lf 1117012562812010586) (lf 129207314800843) (lf 129207314800843)) (node (lf 1908967) (lf 7748380183268449107976) (lf 1908967) (lf 1908967))) (node (node (lf 10182836931263069331460) (lf 3473785) (lf 8707908148962381332554) (lf 10182836931263069331460)) (node (lf 12685058213) (lf 9298239963929923944478) (lf 12685058213) (lf 12685058213)) (node (lf 7583965261) (lf 1157555955648282638) (lf 7583965261) (lf 7583965261)) (node (lf 8855504637150434525356) (lf 9224263827654508593166) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1270064576834273307) (lf 6420241635954756255760) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228341815) (lf 1135001672554086444) (lf 4228341815) (lf 4228341815)) (node (lf 14430134423) (lf 141297579884570) (lf 14430134423) (lf 14430134423)) (node (lf 16712016057) (lf 7231817313704694988822) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 11074183301) (lf 3277077) (lf 9224416956638909235226) (lf 11074183301)) (node (lf 96218610196615) (lf 7526983236581629083676) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486430125394151096454) (lf 9298086864632337252424) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6375989279) (lf 1062977066213671016) (lf 6375989279) (lf 6375989279))) (node (node (lf 1171471) (lf 3539273) (lf 909818391979180070) (lf 1171471)) (node (lf 61027123585039) (lf 1134992876461064220) (lf 61027123585039) (lf 61027123585039)) (node (lf 130306155323595) (lf 1157506477221642248) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789404841) (lf 9224317867551502254088) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 954862087519273109) (lf 3539327) (lf 1126015363751772242) (lf 954862087519273109)) (node (lf 1499287) (lf 7379517376979811090472) (lf 1499287) (lf 1499287)) (node (lf 50033618231379) (lf 945844442366623764) (lf 50033618231379) (lf 50033618231379)) (node (lf 8855513644349823500462) (lf 675621315750838292) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1286173) (lf 7600959357463881646096) (lf 1286173) (lf 1286173)) (node (lf 516153) (lf 927837189206294574) (lf 516153) (lf 516153)) (node (lf 16711885015) (lf 1157562554194542628) (lf 16711885015) (lf 16711885015)) (node (lf 138555311341754) (lf 8781397859094644441110) (lf 138555311341754) (lf 138555311341754)))) (node (node (node (lf 13745036271621) (lf 3391773) (lf 7305793448880598712356) (lf 13745036271621)) (node (lf 57727112224777) (lf 6862963500321660567580) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614661) (lf 8855419052257054507084) (lf 114912455614661) (lf 114912455614661)) (node (lf 663585) (lf 5460875831733246869512) (lf 663585) (lf 663585))) (node (node (lf 96217938911367) (lf 3318163) (lf 891820486144081988) (lf 96217938911367)) (node (lf 7583703087) (lf 7600869293167915466782) (lf 7583703087) (lf 7583703087)) (node (lf 61028197556295) (lf 1157552656710696968) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040960235) (lf 6125012664882062114830) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615582834823) (lf 6420151563962208682000) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416524441) (lf 900812292907139112) (lf 12416524441) (lf 12416524441)) (node (lf 102762089264516544363790356) (lf 1157533965952270358) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464107210014896) (lf 7231871355800711905300) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 34636696838159) (lf 5829873772398985314328) (lf 34636696838159) (lf 34636696838159)) (node (lf 1515697) (lf 9298113875234985246772) (lf 1515697) (lf 1515697)) (node (lf 67626072629275) (lf 141298385190950) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153060608667254972) (lf 9224443976037650251798) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 110512261111943) (lf 3309863) (lf 909817292467552292) (lf 110512261111943)) (node (lf 8560081976655523119240) (lf 8043600157037493141532) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560226109437932765320) (lf 1135020364251758670) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9445732885817342951584) (lf 6051225685288554807304) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 44533509398537) (lf 3244399) (lf 8560199086184591867974) (lf 44533509398537)) (node (lf 12550856885) (lf 7600977379558972555294) (lf 12550856885) (lf 12550856885)) (node (lf 122609439694991) (lf 1157515273717448718) (lf 122609439694991) (lf 122609439694991)) (node (lf 1639371844329504812) (lf 9224110705267177717774) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 84122774184073) (lf 8043483056850111528976) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094124077) (lf 9298239969427482083368) (lf 4094124077) (lf 4094124077)) (node (lf 1761367) (lf 1157516374034399258) (lf 1761367) (lf 1761367)) (node (lf 16711868599) (lf 891794097865015316) (lf 16711868599) (lf 16711868599))) (node (node (lf 270353) (lf 6862945483724127797272) (lf 270353) (lf 270353)) (node (lf 1459212463857246212) (lf 963870384271835190) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 138003407790235) (lf 945864784204152902) (lf 138003407790235) (lf 138003407790235)) (node (lf 3195139) (lf 8560036932408750424090) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1409359877) (lf 3293453) (lf 8707773014585280905242) (lf 1409359877)) (node (lf 810742502202318980) (lf 9150539907251877609496) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 179225630408775) (lf 963872583295090746) (lf 179225630408775) (lf 179225630408775)) (node (lf 16980353237) (lf 1126010968322555978) (lf 16980353237) (lf 16980353237))) (node (node (lf 1663115) (lf 3227973) (lf 882796794214907942) (lf 1663115)) (node (lf 11879686309) (lf 9150539909450900865052) (lf 11879686309) (lf 11879686309)) (node (lf 8634058123378647646346) (lf 1135039055949430896) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911047) (lf 7453367386077380771848) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321931657349) (lf 3219847) (lf 9224434997425697816650) (lf 86321931657349)) (node (lf 103915996881045) (lf 7379472340983537303592) (lf 103915996881045) (lf 103915996881045)) (node (lf 7583965201) (lf 1157562552718147598) (lf 7583965201) (lf 7583965201)) (node (lf 1957999) (lf 8560235084195285319694) (lf 1957999) (lf 1957999))) (node (node (lf 102814874558603) (lf 7379481334988652527632) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228309023) (lf 7527172397661583638574) (lf 4228309023) (lf 4228309023)) (node (lf 8191327264458147414166) (lf 882795697723179044) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523849851) (lf 6125057705276382412822) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 9597689991) (lf 3326231) (lf 1071941381495046170) (lf 9597689991)) (node (lf 100617059360903) (lf 8043492070646436053020) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 8855401035659521736776) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967070879) (lf 141302814376040) (lf 14967070879) (lf 14967070879))) (node (node (lf 43433863667727) (lf 3260747) (lf 8781596026274342125606) (lf 43433863667727)) (node (lf 131403519221927) (lf 6862963501421172195358) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323589) (lf 738678858701897736) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835899561) (lf 1071931485890396168) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1237015) (lf 954870333855924252) (lf 1126027458379677800) (lf 1237015)) (node (lf 3825639449) (lf 819747499614322728) (lf 3825639449) (lf 3825639449)) (node (lf 120410953392339) (lf 1062938032678469652) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974385) (lf 7453178241490100633620) (lf 1974385) (lf 1974385))) (node (node (lf 85837127663781805736280084) (lf 7822338300747308433424) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499745) (lf 8855419035764380090414) (lf 499745) (lf 499745)) (node (lf 14564368537) (lf 1157533967026012198) (lf 14564368537) (lf 14564368537)) (node (lf 2072701) (lf 9224254824853300346902) (lf 2072701) (lf 2072701)))) (node (node (node (lf 40133852274697) (lf 3359007) (lf 882795694703280164) (lf 40133852274697)) (node (lf 128104447402149) (lf 9297933718055750565916) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035271) (lf 1135019264740130892) (lf 128107132035271) (lf 128107132035271)) (node (lf 1827025) (lf 8559928836122088685576) (lf 1827025) (lf 1827025))) (node (node (lf 6420178585566483398790) (lf 3473761) (lf 909834884653596740) (lf 6420178585566483398790)) (node (lf 7583703081) (lf 819742002056183838) (lf 7583703081) (lf 7583703081)) (node (lf 61028197523471) (lf 1157555955245629448) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846282987) (lf 8707556835206096961550) (lf 16846282987) (lf 16846282987))) (node (node (lf 118209782210711) (lf 7822104113566684741648) (lf 118209782210711) (lf 118209782210711)) (node (lf 1414164371881811994) (lf 8855364989270316662824) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 119311307530389) (lf 1044923634303172630) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007733) (lf 8781397857995132813332) (lf 1007733) (lf 1007733))) (node (node (lf 86441664369572614550798350) (lf 6862891440528599253016) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105521) (lf 9150666023434607001652) (lf 2105521) (lf 2105521)) (node (lf 138003542139091) (lf 945863684692525124) (lf 138003542139091) (lf 138003542139091)) (node (lf 14093889002893577273406) (lf 7305649328194964455450) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 110512261111941) (lf 3457321) (lf 945846089486581796) (lf 110512261111941)) (node (lf 12550791341) (lf 7600896313666168111132) (lf 12550791341) (lf 12550791341)) (node (lf 1663051) (lf 1117009264277127252) (lf 1663051) (lf 1663051)) (node (lf 1925351) (lf 8559982879317617229832) (lf 1925351) (lf 1925351))) (node (node (lf 114910844559503) (lf 3375473) (lf 945864781184254022) (lf 114910844559503)) (node (lf 1523892) (lf 8855364983772758523934) (lf 1523892) (lf 1523892)) (node (lf 131405532684431) (lf 1157532865903755278) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127639725) (lf 7748380186566983991310) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 6789122479188201341064) (lf 6862900443329807499280) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8389107765) (lf 7527055302971760164908) (lf 8389107765) (lf 8389107765)) (node (lf 103366625961301253300994070) (lf 1157533966220705818) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16644751542) (lf 909808496374530068) (lf 16644751542) (lf 16644751542))) (node (node (lf 1319057) (lf 8043537104443686584344) (lf 1319057) (lf 1319057)) (node (lf 125908377215173) (lf 9150666024534118629430) (lf 125908377215173) (lf 125908377215173)) (node (lf 9224371956933029609626) (lf 1157554859894734918) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293443) (lf 9224119719063502241818) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 303109) (lf 3244303) (lf 8560235090792355086362) (lf 303109)) (node (lf 1026919682631049348) (lf 1116976278928293912) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 127007486189767) (lf 981886981804605498) (lf 127007486189767) (lf 127007486189767)) (node (lf 6376087639) (lf 1157554860700041298) (lf 6376087639) (lf 6376087639))) (node (node (lf 5167620113) (lf 3211591) (lf 8707755006783841157158) (lf 5167620113)) (node (lf 15906349229) (lf 8855419025868775440412) (lf 15906349229) (lf 15906349229)) (node (lf 5167996997) (lf 88521021857818) (lf 5167996997) (lf 5167996997)) (node (lf 15503777959) (lf 891787500795248648) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108257235077) (lf 3441021) (lf 8781695129655400267858) (lf 117108257235077)) (node (lf 34638307581975) (lf 7895990182247599030312) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027448465) (lf 738678859507204116) (lf 14027448465) (lf 14027448465)) (node (lf 69826438094895) (lf 1044913186661007374) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 120407194820747) (lf 8855220860888101011472) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341855) (lf 900815591442022446) (lf 8523341855) (lf 8523341855)) (node (lf 5973385289) (lf 945846092506480676) (lf 5973385289) (lf 5973385289)) (node (lf 8389615675) (lf 7748371183765775745046) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10134610055) (lf 3473689) (lf 7305658340891777351716) (lf 10134610055)) (node (lf 1035927981128999046) (lf 711654511487467548) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57730333745223) (lf 9150566955237920948296) (lf 57730333745223) (lf 57730333745223)) (node (lf 778333) (lf 129753177555052) (lf 778333) (lf 778333))) (node (node (lf 1216014783430770703) (lf 3359055) (lf 1044926380800540710) (lf 1216014783430770703)) (node (lf 16040452263) (lf 7379481342685233922078) (lf 16040452263) (lf 16040452263)) (node (lf 1062963875027697860) (lf 1157532865501102088) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132506789159081) (lf 6124985643284297842702) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 47832447049751) (lf 109964250038344) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639513) (lf 8855274917277769089064) (lf 8120639513) (lf 8120639513)) (node (lf 119861130453186) (lf 141297177231380) (lf 119861130453186) (lf 119861130453186)) (node (lf 111225898279994892218925104) (lf 6125057704176870785044) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 990895282853224596) (lf 8043708236831480463376) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1564857) (lf 1135002772065714222) (lf 1564857) (lf 1564857)) (node (lf 1794139) (lf 1157540564095877158) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 909809595886157846) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9740205143287027277828) (lf 3195173) (lf 8560181053094384680996) (lf 9740205143287027277828)) (node (lf 128104984289445) (lf 8043564128240474112028) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455598217) (lf 963883578411368526) (lf 114912455598217) (lf 114912455598217)) (node (lf 1810641) (lf 6124985639985762959368) (lf 1810641) (lf 1810641))) (node (node (lf 7600842271574581174406) (lf 3211625) (lf 9224317900536851087428) (lf 7600842271574581174406)) (node (lf 11879702673) (lf 7822257243650597011486) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300559) (lf 1157562552315494408) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056427) (lf 6125057700878335901710) (lf 2056427) (lf 2056427))) (node (node (lf 963870386017198214) (lf 6198808649475800924176) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16845873339) (lf 8855392010868080934952) (lf 16845873339) (lf 16845873339)) (node (lf 119311307415701) (lf 1071945232067444758) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121131061) (lf 7453367392674450538516) (lf 8121131061) (lf 8121131061))) (node (node (lf 7010483411371519295630) (lf 8043483061248158040088) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1630403) (lf 8043618185729653817398) (lf 1630403) (lf 1630403)) (node (lf 122610245066955) (lf 1157554859760517188) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056893) (lf 8707601877799440515098) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110512261243017) (lf 3424565) (lf 9224416962136467374116) (lf 110512261243017)) (node (lf 12550791307) (lf 9150422815860589019164) (lf 12550791307) (lf 12550791307)) (node (lf 181424653697099) (lf 981902374967394390) (lf 181424653697099) (lf 181424653697099)) (node (lf 15906709733) (lf 7231862342004387381256) (lf 15906709733) (lf 15906709733))) (node (node (lf 7674638256168252850312) (lf 3482023) (lf 9224416980828165046342) (lf 7674638256168252850312)) (node (lf 64325255864357) (lf 8043735266125826129950) (lf 64325255864357) (lf 64325255864357)) (node (lf 8781650092566125297806) (lf 1157536164438687758) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091597) (lf 747675611254013966) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7969822190145161560200) (lf 7895918111459421437968) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685107373) (lf 7600977387255553949740) (lf 12685107373) (lf 12685107373)) (node (lf 119311441748119) (lf 1157540563290570778) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306077785) (lf 9224317874148572020756) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1315079681447624741) (lf 7822230218754297856024) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117111747289221) (lf 8043681238323460374586) (lf 117111747289221) (lf 117111747289221)) (node (lf 6241869901) (lf 141300532674630) (lf 6241869901) (lf 6241869901)) (node (lf 3416479) (lf 8560172040397571784730) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 1597573) (lf 3383707) (lf 7748524308352129875994) (lf 1597573)) (node (lf 95119098552453) (lf 8043618169236979400728) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412634141899923931268) (lf 8043708259921224646714) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389369933) (lf 1157552661139882058) (lf 8389369933) (lf 8389369933))) (node (node (lf 7379454317793767399558) (lf 3440961) (lf 9224443983734231646244) (lf 7379454317793767399558)) (node (lf 128655344124076) (lf 900805695837372444) (lf 128655344124076) (lf 128655344124076)) (node (lf 113813212455051) (lf 9150666044325327929434) (lf 113813212455051) (lf 113813212455051)) (node (lf 15369543845) (lf 738665113464373256) (lf 15369543845) (lf 15369543845))) (node (node (lf 46731190542357) (lf 3408249) (lf 8781596046065551425610) (lf 46731190542357)) (node (lf 93091568025198314593222676) (lf 9150566932148176764958) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436465225) (lf 1062938032275816462) (lf 5436465225) (lf 5436465225)) (node (lf 139104127393965) (lf 9224254820455253835790) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 50031738740763) (lf 7379454313390888255504) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091061) (lf 9298086849239174463532) (lf 16980091061) (lf 16980091061)) (node (lf 122609976631447) (lf 1071945232335880218) (lf 122609976631447) (lf 122609976631447)) (node (lf 13872528070709319761976) (lf 1071938082960162836) (lf 13872528070709319761976) (lf 13872528070709319761976)))) (node (node (node (lf 10000343173) (lf 3490065) (lf 8707908122574102265882) (lf 10000343173)) (node (lf 161631833489447) (lf 6641539521041959993372) (lf 161631833489447) (lf 161631833489447)) (node (lf 127007486173319) (lf 918844283602698312) (lf 127007486173319) (lf 127007486173319)) (node (lf 8523604055) (lf 1126015366369067090) (lf 8523604055) (lf 8523604055))) (node (node (lf 1207006483456327684) (lf 3424585) (lf 8560199068592405823526) (lf 1207006483456327684)) (node (lf 61026184060967) (lf 1080949680932519964) (lf 61026184060967) (lf 61026184060967)) (node (lf 7315497029) (lf 725157614459142152) (lf 7315497029) (lf 7315497029)) (node (lf 66527500509225) (lf 8560235080896750436360) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117110136283269) (lf 3441023) (lf 9224435001823744327762) (lf 117110136283269)) (node (lf 1564855) (lf 783718702595293224) (lf 1564855) (lf 1564855)) (node (lf 14027399313) (lf 891801246838079508) (lf 14027399313) (lf 14027399313)) (node (lf 132507191861423) (lf 9224443971639603740686) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 981886983952629915) (lf 7600896307069098344464) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292319) (lf 8855364992568851546158) (lf 12819292319) (lf 12819292319)) (node (lf 8120901657) (lf 90170758955044) (lf 8120901657) (lf 8120901657)) (node (lf 139105067032763) (lf 7231871356900223533078) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 13356032135) (lf 3244315) (lf 8781397866791225835556) (lf 13356032135)) (node (lf 57727649128487) (lf 8043537106642709839900) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877828) (lf 8855365009061525962828) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 729169) (lf 1126030759531855982) (lf 729169) (lf 729169))) (node (node (lf 96217938911371) (lf 3359063) (lf 1071947978564812838) (lf 96217938911371)) (node (lf 8781505959783715618958) (lf 9297942726354516951070) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523139655) (lf 945844441561317384) (lf 44535523139655) (lf 44535523139655)) (node (lf 9150634525732254580904) (lf 6051207674188580175886) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 87421443301511) (lf 5756068777307456864272) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416622761) (lf 8043681228427855724584) (lf 12416622761) (lf 12416622761)) (node (lf 51132995510293) (lf 1157516373765963798) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192074417) (lf 8781388850795878055956) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 34636696870927) (lf 1080943083862753296) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548465) (lf 7822347327737772490804) (lf 1548465) (lf 1548465)) (node (lf 67626072694859) (lf 1071947981584711718) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606910140) (lf 9224416954439885979670) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 110510650499207) (lf 3162407) (lf 7748542328248197529636) (lf 110510650499207)) (node (lf 128105521160329) (lf 9297969746852769595420) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906121) (lf 9298239990318203011150) (lf 128107668906121) (lf 128107668906121)) (node (lf 1777825) (lf 9224038644374604775432) (lf 1777825) (lf 1777825))) (node (node (lf 5435957263) (lf 3309933) (lf 1071964471239229508) (lf 5435957263)) (node (lf 11879653521) (lf 837756400565698590) (lf 11879653521) (lf 11879653521)) (node (lf 131405532717255) (lf 725164211931660302) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722466349) (lf 8560027918612425900046) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84628054252200188107210772) (lf 7600761199080276983824) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 2056379) (lf 9150566937645734903848) (lf 2056379) (lf 2056379)) (node (lf 972894631594852500) (lf 1157562553255018518) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 68727597867061) (lf 7453376399873705295892) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 270367) (lf 7600770210677578252312) (lf 270367) (lf 270367)) (node (lf 42336097181701) (lf 918834387998048310) (lf 42336097181701) (lf 42336097181701)) (node (lf 138003407855819) (lf 1157562556342026308) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105585) (lf 7305658335394219212826) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 106661890015364) (lf 3326217) (lf 9224263834251578359834) (lf 106661890015364)) (node (lf 99517413499013) (lf 7822347312344609701912) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 927843786276061242) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980353243) (lf 1157555959674814538) (lf 16980353243) (lf 16980353243))) (node (node (lf 13624270987) (lf 3547567) (lf 7748515307749944885286) (lf 13624270987)) (node (lf 1417261) (lf 7822347314543632957468) (lf 1417261) (lf 1417261)) (node (lf 8634058124478226456770) (lf 1135026961321525338) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15638257863) (lf 8781397851398063046664) (lf 15638257863) (lf 15638257863))) (node (node (lf 10182981046451145187332) (lf 3506553) (lf 1044946172009840714) (lf 10182981046451145187332)) (node (lf 12685058197) (lf 1080950780444147742) (lf 12685058197) (lf 12685058197)) (node (lf 5436448785) (lf 88520216444942) (lf 5436448785) (lf 5436448785)) (node (lf 9298240007368015970476) (lf 7748542316153569624078) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1270064576834289691) (lf 7379472327789397770256) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228341791) (lf 7600869301964008489006) (lf 4228341791) (lf 4228341791)) (node (lf 14967038151) (lf 1125988427864424474) (lf 14967038151) (lf 14967038151)) (node (lf 16711884985) (lf 7453178242589612261398) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 13221666949) (lf 3326229) (lf 8781713113267584204826) (lf 13221666949)) (node (lf 127005338443943) (lf 7600770212876601507868) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 927851482857455688) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523603999) (lf 1157554862176436328) (lf 8523603999) (lf 8523603999))) (node (node (lf 25840603766799) (lf 3162443) (lf 9224281855247157641254) (lf 25840603766799)) (node (lf 11879702695) (lf 6862945487022662680606) (lf 11879702695) (lf 11879702695)) (node (lf 121509793849541) (lf 725162012505718792) (lf 121509793849541) (lf 121509793849541)) (node (lf 128108608430249) (lf 1044909888126124040) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 954862087250813060) (lf 878287698908119056) (lf 1062977063193772136) (lf 954862087250813060)) (node (lf 12282290327) (lf 8043600163634562908200) (lf 12282290327) (lf 12282290327)) (node (lf 5839167571) (lf 1157540562887917588) (lf 5839167571) (lf 5839167571)) (node (lf 1080995317913600174) (lf 9224047658170929299476) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1946378261) (lf 7896107262643771342864) (lf 1946378261) (lf 1946378261)) (node (lf 516145) (lf 8043744282121173909550) (lf 516145) (lf 516145)) (node (lf 14564384921) (lf 882796797234806822) (lf 14564384921) (lf 14564384921)) (node (lf 138555311210682) (lf 747680009300525078) (lf 138555311210682) (lf 138555311210682)))) (node (node (node (lf 40133315338245) (lf 3440925) (lf 7453367401470543560740) (lf 40133315338245)) (node (lf 89464347826477860678582280) (lf 7379472334386467536924) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119310502125765) (lf 9298140910026889052236) (lf 119310502125765) (lf 119310502125765)) (node (lf 106390194915959185433296928) (lf 6051171642093026263048) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 113810124955783) (lf 3375457) (lf 9224263857341322543172) (lf 113810124955783)) (node (lf 3288702993) (lf 7822230222052832739358) (lf 3288702993) (lf 3288702993)) (node (lf 43435743043599) (lf 1062938031873163272) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846266603) (lf 7305604285601620901902) (lf 16846266603) (lf 16846266603))) (node (node (lf 118207768879239) (lf 6862873421732043227152) (lf 118207768879239) (lf 118207768879239)) (node (lf 16711622825) (lf 8043699242826365239336) (lf 16711622825) (lf 16711622825)) (node (lf 102762974726248130400632852) (lf 909815645481811990) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445818464107209818288) (lf 7305658332095684329492) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 52228882882575) (lf 6198808653873847435288) (lf 52228882882575) (lf 52228882882575)) (node (lf 1515681) (lf 954862085505450036) (lf 1515681) (lf 1515681)) (node (lf 104576584825608357357961290) (lf 1157562554328760358) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 69827243663423) (lf 1125982378402938902) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 92918464454789) (lf 3326247) (lf 9224281854147646013476) (lf 92918464454789)) (node (lf 8560118005452542083208) (lf 819740902544556060) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262138234951729288) (lf 963886876946251860) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892581) (lf 7231817306008113594376) (lf 1892581) (lf 1892581))) (node (node (lf 82209907429036952849072136) (lf 3285391) (lf 8707773038774536716358) (lf 82209907429036952849072136)) (node (lf 12483739828) (lf 8043699237328807100446) (lf 12483739828) (lf 12483739828)) (node (lf 131405532717199) (lf 747686058359308302) (lf 131405532717199) (lf 131405532717199)) (node (lf 1639378441399271468) (lf 7231871352502177021966) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 101715094462601) (lf 6198817656675055681552) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094124061) (lf 1080956278002286632) (lf 4094124061) (lf 4094124061)) (node (lf 48934106488855) (lf 882794047985975322) (lf 48934106488855) (lf 48934106488855)) (node (lf 15503909047) (lf 9224263830953043476500) (lf 15503909047) (lf 15503909047))) (node (node (lf 1319071) (lf 7379454317788934766616) (lf 1319071) (lf 1319071)) (node (lf 117111747322053) (lf 8855419040162426601526) (lf 117111747322053) (lf 117111747322053)) (node (lf 9224371956933029675210) (lf 1157540566243360838) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3219847) (lf 8707610884998695272474) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 2483101701) (lf 3326221) (lf 8781559990880253329434) (lf 2483101701)) (node (lf 1026919682631073957) (lf 9298113859841822457880) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 179226167279687) (lf 8855419042361449857082) (lf 179226167279687) (lf 179226167279687)) (node (lf 14832803997) (lf 1157562556744679498) (lf 14832803997) (lf 14832803997))) (node (node (lf 1946296325) (lf 3293509) (lf 9224254833649393369126) (lf 1946296325)) (node (lf 15906250925) (lf 9298113862040845713436) (lf 15906250925) (lf 15906250925)) (node (lf 8634058124478159274122) (lf 1135043453995942008) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911015) (lf 7748515291257270468616) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339658901) (lf 3375485) (lf 1071967769774112842) (lf 99516339658901)) (node (lf 846777897163456660) (lf 8043555127638289121320) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14027448525) (lf 725162013311025172) (lf 14027448525) (lf 14027448525)) (node (lf 69826572574799) (lf 945833994858676238) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 120407060603019) (lf 7527055287578597376016) (lf 120407060603019) (lf 120407060603019)) (node (lf 8523341879) (lf 7600959373956556062766) (lf 8523341879) (lf 8523341879)) (node (lf 5973401685) (lf 891802896977936420) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979483) (lf 7231862349700968775702) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 10134560903) (lf 3375385) (lf 9224443978236673507354) (lf 10134560903)) (node (lf 819750800968704134) (lf 8855148809891132719132) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 57729259987013) (lf 9298122893429356281928) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967038159) (lf 1126027460996972648) (lf 14967038159) (lf 14967038159))) (node (node (lf 1215997190170869775) (lf 3293515) (lf 945847188998209574) (lf 1215997190170869775)) (node (lf 131403519221903) (lf 7527046288075924013086) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306960629957) (lf 747686057956655112) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108474212521) (lf 9224443968341068857352) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 30238650343447) (lf 981891931620196380) (lf 9224444023316650246252) (lf 30238650343447)) (node (lf 8120639541) (lf 7379535391378320605224) (lf 8120639541) (lf 8120639541)) (node (lf 981902380739748034) (lf 1157554856539291668) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 62129856946281) (lf 8559982885914686996500) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 846764701413228692) (lf 9298077826646756917264) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 466993) (lf 9298140893534214635566) (lf 466993) (lf 466993)) (node (lf 16711885001) (lf 909818394999078950) (lf 16711885001) (lf 16711885001)) (node (lf 68727732084845) (lf 8560181045397803286550) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 40134926016521) (lf 3408159) (lf 9224254832549881741348) (lf 40134926016521)) (node (lf 128104984289447) (lf 6862972507520915324956) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107668906183) (lf 8043744299713359953998) (lf 128107668906183) (lf 128107668906183)) (node (lf 2105567) (lf 639585921662042120) (lf 2105567) (lf 2105567))) (node (node (lf 7600770206283894702214) (lf 3490145) (lf 9224281871739832057924) (lf 7600770206283894702214)) (node (lf 7583703057) (lf 7379535385880762466334) (lf 7583703057) (lf 7583703057)) (node (lf 100948774286038799349235726) (lf 88519813791752) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 8781343811501069385742) (lf 16040943819) (lf 16040943819))) (node (node (lf 819742003801809030) (lf 7895891089861657165840) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1414197357364871227) (lf 9150512894450206359592) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 121510330785989) (lf 1157552657650221078) (lf 121510330785989) (lf 121510330785989)) (node (lf 958547) (lf 747678909788897300) (lf 958547) (lf 958547))) (node (node (lf 86441664369572614550765582) (lf 7379400274593406222360) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105505) (lf 1080962875072053300) (lf 2105505) (lf 2105505)) (node (lf 121510733439131) (lf 1157540566109143108) (lf 121510733439131) (lf 121510733439131)) (node (lf 115457138711704186097745982) (lf 7453223280784909303834) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 92919001391241) (lf 3506473) (lf 9224317882944665042980) (lf 92919001391241)) (node (lf 11745468555) (lf 7822257242551085383708) (lf 11745468555) (lf 11745468555)) (node (lf 50033081294923) (lf 1135023662786642004) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892547) (lf 693629117190586376) (lf 1892547) (lf 1892547))) (node (node (lf 114910844559497) (lf 3408241) (lf 9224317901636362715206) (lf 114910844559497)) (node (lf 1523894) (lf 9150512888952648220702) (lf 1523894) (lf 1523894)) (node (lf 8781650092566125297862) (lf 891801246435426318) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307900154029) (lf 8560036925811680657422) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7969714099905612644488) (lf 7379409277394614468624) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8389107757) (lf 819749698637578284) (lf 8389107757) (lf 8389107757)) (node (lf 12617996333166656798742) (lf 909815645750247450) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 136354878636214) (lf 9224281845351552991252) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 1351717) (lf 6641602569237720039448) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 1080963974583681078) (lf 117111478853765) (lf 117111478853765)) (node (lf 9224362949183415074970) (lf 1071965573770756166) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3318163) (lf 7305793443383040573466) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 565253) (lf 3293455) (lf 8707809043382299934746) (lf 565253)) (node (lf 1368103) (lf 1134990677437808664) (lf 1368103) (lf 1368103)) (node (lf 113812943986823) (lf 9150666026733141884986) (lf 113812943986823) (lf 113812943986823)) (node (lf 6376087631) (lf 1071972170840522834) (lf 6376087631) (lf 6376087631))) (node (node (lf 5167751185) (lf 3227975) (lf 8781541983078813581350) (lf 5167751185)) (node (lf 130304007577765) (lf 9150566931048665137180) (lf 130304007577765) (lf 130304007577765)) (node (lf 7315497035) (lf 141302814277665) (lf 7315497035) (lf 7315497035)) (node (lf 1908841) (lf 7748542312855034740744) (lf 1908841) (lf 1908841))) (node (node (lf 117110136316053) (lf 3506557) (lf 1044950570056351826) (lf 117110136316053)) (node (lf 12416639143) (lf 8043564134837543878696) (lf 12416639143) (lf 12416639143)) (node (lf 14027432137) (lf 747686058761961492) (lf 14027432137) (lf 14027432137)) (node (lf 1648379043718479918) (lf 9224416950041839468558) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 120409073901723) (lf 783705508455759888) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 9298077843139431333934) (lf 12819325111) (lf 12819325111)) (node (lf 8120901717) (lf 1044925284308811812) (lf 8120901717) (lf 8120901717)) (node (lf 68727731871803) (lf 8560027923010472411158) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 11208351879) (lf 3490073) (lf 7453232293481722200100) (lf 11208351879)) (node (lf 1035927981531652230) (lf 6641584557038233780252) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964745) (lf 9298239987019668127816) (lf 48933166964745) (lf 48933166964745)) (node (lf 778329) (lf 141303082811500) (lf 778329) (lf 778329))) (node (node (lf 113809185431691) (lf 3277139) (lf 9224416963235979001894) (lf 113809185431691)) (node (lf 12819226767) (lf 7527055295275178770462) (lf 12819226767) (lf 12819226767)) (node (lf 1062970472298815690) (lf 891801246032773128) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 136904835670185) (lf 7231790287708884205582) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1252030385236410391) (lf 112163273293900) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416639157) (lf 9150422822457658785832) (lf 12416639157) (lf 12416639157)) (node (lf 1744981) (lf 725164212468531222) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 7231862348601457147924) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302559) (lf 8855364976076177129488) (lf 1302559) (lf 1302559)) (node (lf 1564849) (lf 819754096684089396) (lf 1564849) (lf 1564849)) (node (lf 51133398212635) (lf 1044926383820439590) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672121417788) (lf 9224281846451064619030) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 9740205152083120300036) (lf 3227941) (lf 8707755005684329529380) (lf 9740205152083120300036)) (node (lf 101716168319113) (lf 9297942725255005323292) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906181) (lf 8855419053356566134862) (lf 128107668906181) (lf 128107668906181)) (node (lf 2105565) (lf 7231790284410349322248) (lf 2105565) (lf 2105565))) (node (node (lf 7600842271574514024582) (lf 3309929) (lf 1044942873474957380) (lf 7600842271574514024582)) (node (lf 16174686383) (lf 8043618172535514284062) (lf 16174686383) (lf 16174686383)) (node (lf 131405666967751) (lf 725160913396727822) (lf 131405666967751) (lf 131405666967751)) (node (lf 1925323) (lf 7231862345302922264590) (lf 1925323) (lf 1925323))) (node (node (lf 963870386419851398) (lf 6420169578360718196752) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16845873339) (lf 8043744278822639026216) (lf 16845873339) (lf 16845873339)) (node (lf 121510330671253) (lf 1157555956185153558) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566549) (lf 7748515297854340235284) (lf 8389566549) (lf 8389566549))) (node (node (lf 8191210140627843104918) (lf 6198817661073102192664) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663171) (lf 837769594705231926) (lf 1663171) (lf 1663171)) (node (lf 138003676356819) (lf 1157555959272161348) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056889) (lf 8781388854094412939290) (lf 1056889) (lf 1056889)))) (node (node (node (lf 6198790635083801870468) (lf 3359035) (lf 8781713118765142343716) (lf 6198790635083801870468)) (node (lf 15772115119) (lf 9297996768450533867548) (lf 15772115119) (lf 15772115119)) (node (lf 181425459003467) (lf 9150666042126304673878) (lf 181425459003467) (lf 181425459003467)) (node (lf 15638241477) (lf 7453223270889304653832) (lf 15638241477) (lf 15638241477))) (node (node (lf 936845490254913672) (lf 3506545) (lf 1062958371496099910) (lf 936845490254913672)) (node (lf 33538661720085) (lf 9298113863140357341214) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092566125265038) (lf 945844441963970574) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091565) (lf 9224119712466432475150) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1269787) (lf 8043492064049366286352) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 8043699245025388494892) (lf 12685107357) (lf 12685107357)) (node (lf 14564384967) (lf 1044923634571608090) (lf 14564384967) (lf 14564384967)) (node (lf 66528306077753) (lf 1044916485195890708) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1315075283132653572) (lf 9150395792063801491480) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 125907840311429) (lf 8855337977568157040698) (lf 125907840311429) (lf 125907840311429)) (node (lf 8389369947) (lf 1126008769299300422) (lf 8389369947) (lf 8389369947)) (node (lf 3449251) (lf 8781532969282489057306) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p41262 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29bc0d78d3d0cd20f540028027005e49cc07f92c91406269408d809d01362f9c5bb84bb09d2036413a82eea59724ec32f83d707a20f2c9658d3d037a29bc048800f25a34b4418b836505dd4b4633283d707a246740148beb02fa041c50152cb82fe1f9c5fb87e317f624ec65187d907aa0f2c08092cb14de18241bc81b510a2200c48f87c10dc21b945bb82a3259f00b496652cba5964b3c08a927314054b3e49d92cd8122003a939c66907ae0f541e88027005a336407f92c9134a014c59a8269057649ca965c03b00824b26688866907ae0f5466c80fd01c62692963c36905ed4b166d487e707aa0f441358dcd048a2dba961ce01099a3922960c08b03554afe3f387e30d9a1c2245fc001117e23bc3f952bd8d261ca295dc36903454ae634a929ea56f017c43388099226202295ac86f23a3474420b52b38b164a7a958ce49255f1d5472252ad8116003a8acc30322b14aae3ac8e20a5531f9c3f186d30e11065e30881970375066e1d1819b03c14a9e35d8790a54b0b84102826894ab4a941b8836d14a94a96526837714fd4a8e3ef85990c3a193a950c5990fbe0ccc1c983b90f0e496c443529f87ba10c2943c51f250d498e32b9262a53b1464007926507b611aa94dc3c30cae07820cac195001d4a661a482f2a52f081418b52958c9e1f5492288cea52707c40dd529190f60c1a6d6c7e51b594a3e29c85f0a51b0d241a182f2a5171a1c10d52898d02086a4f0c0b301622782943c3ef08d5499e1ed85190c6649fc933866d090616c42055285845a09a2941c6570cb20f62940c3ef0c2612ea3a9c7e70ea549fe305860d081549f624184f8a4f7279c05789faa4f322141dc5277874a0bda93ac7370e3d499e28c92670cd92af693a80b301622af293acae9015e2e5a939c26904e61a4411f527187b61022937c7d5248f491c1dc526d874e0e8c17b526b840a09ca8ffd1ff0ee549a629d8594a4cf113c27c526587ba107c007526389f213fc36b872aa4c304940de525f900a236a92ec78724b71ffc48452538bf618749295259868e0d04179525789f213fc92ac6d70cf549360f8924ca4a7165c296864f0a9a2344928c91b1181235e40188d70c9d493e0f886170375493630d81baa497194c27c524987de15aa923c883248b24944914845908a20c648a8830a48741dc2e4906ea483246c43d523f84e2011c238523d920e1e1291dc3112475211e4818846a47706b409452398cfe102291bc2b9051948d634e867a9b5b1afc3c84dab9b5636b41ec523383e6486c33283d8a4630fbc2b0522f8dba19ea916c67d0cf548ae1c182e107b105d60f9817483bb07bc0ee522987de11ca913c6cf0cf548962678414a447347c69083d8a4431b54908521f8b6a486a90ec3110251486e0f9817aa43307bc1d181dc9037206c48a88b0a3ff19dc34d91fea42f02f4903889ea42b1b549065213a29222c2908c6950cf5483e36c920d8d2619ea905c0bd241321ac903c903103948161ef86df092d1fbe20a889d0fde22c423e52038d261de28fcc6dd23f148061ee85890a7947fe34c91fd8092003a8fdc92510fd47ce1f091f2a3f30d9c14651f78daa19ea214c3dd085147d61dc88fb11fa22228f9c55b0a750c761ed845108510c6e18d831d077147c64778832a3df1f9c3f18c6d0e32319a8f6c7e70fc62ef45dd86e3174147ae334865f006e003c01584c2967f0f541e5803105452cf633483d707aa03ea59bc7e70fca2cfc59b86a11679471e8e38414a3d3233445151e7a32612023f8c7f10001479601a80d6a3c708948f0c20123bf466443351dd8036476e8da800123b346444234c7f8fce1f9463f47fb8ff622628ebc0010feb1fdc3fa51d58ff621ba8e9c86f083247463fd88a4a39f07040c780bd108a473648a881aa39700a410c51c98fce1f9436086c30866090420a8225238f228c466886ca38b1a2c36051c38056003a8e0c02b22bd46fe0df815e97eb1f9c3f286a50d4e2fd263fc6a50d4e31fa459c903116546f60128202a3771fec43251af8fce1f8c8d7485b8fd6216c10151b9835e006c05551b18fce1f8c8d851b7851e458e00091630405210e0d7801b031a044c421882b922620aa8dac1af031946ce01b800ea3630a6c38551af89621c228d6c2ab045146ae36e91a98fc6469e1b387aca34b10dc20a51a3835e006c08951a1821234f28cfc66f0fce1f9433486650d1e11ac365519d8cca197c01680310ad5466e007827904394666489885a9023244c4085197805e156c098519588fe464e00088b32323240c3f8518f80ce03f28c6c02503fd462e26691870901462623f917107d1461e46688b6a30b126c23f51838fde21a411251818082003a8bfcda9048a38d28bec7e70fca2dc45b58719164545ee2669179890245de20c9175a2ae22c28b9c47f07da45c6457916f922622428b6c7e50b121dc28b5c31905ed45a601e800ea2cf08048b2c00122c7216c48987e8a2c30084149849f035e02aa8afc035001d457636086c308c609a28adc49b07d945660108202a2af245444e51559b12383c2e48e20971f1f943f18b8f17521d9c5d551539bfa384c2668e44a2a3318c38c8c5ea29f1dc48a6c32d0b29452e2c5853ca29324544345147899a10628a2c7e7057a1caa8a1c32b22831a6c3b9513f8a220b54352873aa27b0f541e8822b04d5) (ReplayFast.packedGroup 6 0x1f8c5fd83d507a248c434f86a3166a4b6466882730dca2ddc1028bbf0ece336296cc7e717ee1f945fc92310d462cd4036807b00ea269496c8be725e324ec32f83d70796027453792dfa59a06ea96cd231059a19a432f84c307de4b62924c1bb0126003a918c2cd0fce2fdc3f18bfb0cd2197c92486e317ce4b7c91884c2a5df1f9c5fb87e317f61b945bb82cd0fca2fe41ea83cb06760cdc59a8bbf040a0a8a96fc7e517f22fac3f18bfb0eca33643f28bf917d61f8c5fd87650fce2fdc92486e317ce0b34334865f0986118c71a5249859a1f945fc87e717ee1f8c5fd87d919a238bc231924925be23e43ff890925e24bbc5f587650b3e1e22977c7e517f20b3466892f11c5e116423187e717ee492496f88f90ffe21cc6ee8df5086614fc97785990b4e280c03e8b3504a2009497bc41725eb0fac979d16f11354bc619d833d166a01f450152ef859a334471784630fce2fdc92492df11f21ffc48487e517f24b963ec8786a5bf0b343f38bf70fb219a432f873d0a1a49462618be6a4930b5416b8b3500f62692918c2cd0fce2fdc3f18bfb07de2f9c3718cd108c638ba5f9c1010ad50b363f282cd0e6319bc3b942cd8e621f945fc87e70fc6199432f8709059a2fcc2cf85a317d648c45f24bf3859a1f9c3f187310e124b7c37087e517f22fec3ec86650cbe195c924810124a21d943b38beb177e158408f81250962280c53781eb0c120de497287fd109a24640da87bf02fe17c45f992ed8b964bae2e68e04a5cb1f945fc833d0fb2241c3c35251a5be1b843f28bf90fce2fdc3f18bfb0fb219a41eb83d524a229bc3048379233e1f041db833b067a246459a8a030ffa23dc39e85110a2a2f944d2807d01fd494692481010fce4b7c37087e517f22fdc3ec92510f12241c484890f0ffa1ffc401891911f220fc9728a0303d605ac02592e7134a4ba616b85150e794b963f18bfb0fb2046408b8beb177e180c970c3750f81494619e83371406045c5df5249859a197c1eb83cb24924b5c96f86e10fca2fe43f38bf70fc62fec3ec866507ae0f4430483790f82467c48c83b706760cf43fe8b35140623dc0be873d00fa14445f252498fca2fe43f18bfb0cca197c3b2856517d5467e1bc86090f121f04326c9070843246c48c42cd8fce1f8c96f86e10fca2fe45fb8bfb0fb2197c1eb83cb059a2cd419d82d508420404326919f0f12241c48487fd0ffe246447c873d0c8a1f041bc92d6a33f108408087e70fc61cc438487e517f2199432f859f0b462fac9248be48c9b1f8c3f28bf90eb62fea210c7e517f20b3459a833b0a561f8c96f8bfb0fb219941eb83d124a22fac97092e508421e243b38bbf0c9a467c97389a500a6280c08f817ca5cf19a41eb83d501fd467e3f387e5195a33342ad919f0d8519363f38bf705aa1f945fc833b25be1b843ec804b04a221cc43a87ff100223e441e873d0c9a144428a816b17ca269403c8a0288431f643f18bfb0fca2fe496f852b059a2cd419d925125c22fac3f38bf705aa1cc438486e1127619a433286470b32168c39e8bed17ca23e41f787ff0cf621cc2108251009611aa972c7e717ee0b543f28bf906764b7c37087d90cd20f5c1ea8909121a1ffc40088f910ea1cf41288515009603fc4d252518eca167c30187890a9e494448352e1859a1f9c3f187310e121264385828f25be1f945fc8bfb17d64b84699855b1c6a376c3b392e3804a4b741f652e18fca1f9c34686c2a5bb22648dd8202a5ab477c1134bdf90c621964668896859b1f945fc92dd17ca168c3f38bf70a2209043f187310e121264385828f25be2fec49d83d107962f7c5df8205062e19ec17b810125c21d945f5855b023e280c1668da11bb607f43fdc02510ca1fec1f642cd8fc61f945fc833d03d61cc43f3870b25be1b845fb87d907a21a44952804b02d620ec3ff88f90e7a0b3496a52e18d1a38d25efc7e517f22f942d187e717ee14443f192df0dc22fec3ec83d507861d9c19b8e350f121b04348868b1212373472287ff11f21cf415382d71722269416380c117bd4b76398893b25ba1abc33d52dd92761cc43f192df0fca2fe45fd8e350ece2efc96e82f6a5bf1f9c5fb87e517f21a845f286a3166a1a7c398893b0cd219941ea83d105ee0bcc96e866f0d061a14239826b00da01d411f827d001d4b763f387e307aa0f44385820504e601b403a8279001d4b6e485891ca5b31f8c5fd87e517f22fac3b287e717ee1a845f286a3166a01b45ef4841900a210296bc1bd14dd4b4e03a800e8e631f9439852d1862e0bca398c6750ee51cbe39886750e5d4b2e1e5865f07ae06f45378d3d035e3634964c36505ed49ce33283d707a205e401b817c97bf24ec32f83d707a20f2c9658bdf0122003c9398d3d037a4b4453752739bfa19a4332927297bf4b2c6fe893b0cd2199432f83d7079636340dd8a6f035e34f45ef929b011a003c939c027005e33646f1846b08722f925efcd8d0cbe0f2c1eb81bb14de06bc69e92730cd20f5456a8157030205b45ef80ff25922694046809b01aa09d45bb52739b1a24ec32b83d707aa0f441e583c31ac6077c56a81c11a220234007802724e648cc50152cb927619a432f83d707aa0f2c9658d8d037629bc969800f011a344494d80fb15aa26940c0809b015e2f7c5bb92d584ea2e42969d2cb1b1a197c1e583d70376)) (q (ReplayFast.packedGroup 6 0x31543f38c510cd219941eb83d507a20f2c15180ff170626e437280531b4628340fc809b02fa2f140908a8c8f070ab459a83d507960a8c3c14bbf84863702438c05319991e0e1568b35127e1f9462987e318aa1f9c628865f07ae0f541e883cb17061b9471786a10d46309c5a88be704e601ec03a89b901364b7c54642ad83ee2cd43f28c530fc631543f38c510cd2199432f83d707aa0f441e582ad0d3e1a843518c2716a21e0c4dc887103da2efc1028bc506ea2fe40de8a8d189611c4138817d0d3a28345fb81051a761cdc69b4c4b866e012c03e8a0d0b4e04140b58307248220e25fcc7e518a60cdc3f18c5506ea1f9c62886a316a21a846138b3502020c1c43d87fd10722fe4025807d141a2fee2d3816a97f31a7c334866507aa0f4423882710d3a38fc39b8e4517ef1b648a24be78cd219941ea83d100da48fa5dfc8710fce314459a87e318aa2e0c3728e3e90e31f9462987e718a20ab43508c270d462d443c189b90fc6315432f83d707961d9c3b28bc5189608145c1809b24c22a323c1c66907ae0f5403d80fe855b2cd43f28c530fc631543f38c510cbe0f5c1e58783178a0ab41028be717062a3437281bd1c7e04943b28c4a855b1f9462987e318aa1d6c5df87e70d021f94361868b18a62d4419d86cb17ca1e0c5e281f706221f8c62a83cb0cbe0f5c0de8a8d06f218240f4866507a22fdc4dc82ad0096014c0be8a0c855b1f9c628851505aa1f8c62a87d907aa0f0c128887110e61ff43ff8919104a221c47c87c101de0ee439d80ad055a0b1c8f64bf78fce314416a87e518a61f6433483d707aa03fc025807904a2283443a85a710022fb6486878897cf1e0c5e28bbf0cd20f5c1ea820504c62e0c07f809b13712f9634087e70fca1a4412a86c28f071f8c62a87e518a60cdc1ba876703ee1f64182887b0ffa241c3c14bbf8fc631543f28c530eb638d259acbbf05f21f8c3f3870f051e1f946298c5518a219a4332865f166a1d946258be5255219bc33e86830ac22f9c3508c2722da11a25f3cda125c6376a5f2c7e30fce0a6c3874b35977e1f8c3f3870f0fca314c6288b35040a08445a887090d4619d43618e34977f1f8c3f3870f0fca314c62a8c51178a1d9c14d8b3496ef00fc0074b358fc61f9c387828f1b524aa400e867d0d0638d46f186a10d462b561f48bdf03fd246e426891b10711c4e40088fa8e1f1c4c338870e94df0f541e582a294071f9c3f28e351b52098c365c6cb0cde1b224d2ccc1197a10dc666493b8f12112c48688fd115122b61ea83d104d609c4014915e859b1f9c3f287e30fb2199432f8bfb17ee2fe45378be50a22168c3508ad51276280c0f5833d059a2ddc16886e50e7a23e43ff883b114e26940b58b3508950b363f38bf70fca2fe45378be50d420b343f18bfb07aa0f2c5f68767177e22b45f386e31c5e0a8c918c7e70fca084410286ca966b0f8c5f948ad934a1f945fc87e317f62fb43b38bbf1276280c19e87e717ee29bc5f286a10b46144416686690cbe0f541e584c305460f8c0fb820508962cd445682d504a23776402887897db1f945fc893b14060cf43f38bf714de2f9435085a30a220b343f18bfb0fb219a432f8e3f0f121b8c4868be7100222a44d292ef0895269649d8a0314de2f94025805525ce269249dcad50fce2fdc3f28bf914de2f9435085a3059a1f8c5fd87d907aa0f2c5f6893b1bba040408f8bbf06ea0cdc3c4890705461ff40fb92909bbb4b2c49dcbed15aa0b343f28bf90fc62fec49d86650cbe1d9c5df811f0ad62cfc5f4827905ed2fb656a87e717ee1f945fc8a6f17ca1a8416687e317f6199432f83d707a20f2c5bb86e51c5e38fc3b38bbf023e15ac18b817d0cfe00ac5f5c26304312fa6939800e95ab1f9c5fb87e517f229bc5f286a10fc62fec49d8beb0eca2b545c8802f25952e4691c8e3495ab1f8c5fd8beb0fce2fdc5378be5059a19a432f92510dc60f946ee4a6f859a1f945fc87e717ee1f8c5fd92d717ce1b8c5378beb0eca38fa537c7e717ee4b5c5f387e317f61b8c16687e517f2197c1eb83cb15aa2e444d2809d14de06f40928bbf0ece38fa5c8c7e717ee1f8c5fd92d717ce1b8c918804b059a19a41eb83d501fa03040618b9117d21cbc38d8e3a95ab2b541fb92d717ce48c4025866907ae0f5407f92f113492b5696b8be72462012c334866507ae0f542358ad517da03fc4d2809d25e2048c5374beda462012c332866908d62b543f38bf70fc62fec96b8be70dc60b3432f83d707a234dc0be85631406058c6ad858b02b92b563f38bf70fc62fec96b8be70dc648c402582cd0cae0f5c1ea83d107960f0c02080450846078c9198d5b17da2b5409c8a02a5af0b34334865f25b21f9c5fb87e517f24b5c59a86a3067648c402582cd0fc62fec3ec86690cca197c1eb83d117d61d942cf86030f12241c3fe88c125ce26940298a0302fa04042a892ef87c6130a96bc2cd25ae38fc16687e517f21f8c5fd86690cbe1d945f592d987de130a96bc2cd0cd2197c26187e317f64bbc918804b0fca2fe43ec86650cbe0f5c1e883cb07c60fbc5f587650b3e180c96c869f0f12241c3fe88c10aa204040be8a03020e4b5a96cc7e317f60fbc5f587e517f21d943f38bf72462012c334866507aa0f442388271008e1a7411f8e350e6e0af47225231859a1f945fc87e717ee) (q (ReplayFast.packedGroup 6 0x5b40ef8597812612ea1dac7e50cd2197c1eb83d50976024c1da8487011e33a463580fb016227221d5c4bb0fca1994334846b1886024c1da8d711aea10e465941478fca2aac0a38b110b2e0eaa0a3c6650cae0f5c1e883c3028e486c01a81e28b2f19a432f84bb00121f940df8597034a120c63543ab8cd2197c25d84750fca0eac588859718d6120c64681830c4635c40da854110a6174440288ca8b2f1f94334866507ae0f541e883cb0786165c23580ff2466310c4e4814f007a02c4641840f19f1165e3f287e71926018c01a806b00d227246218b710d9602c43528d048757195c1eb83c3028e077a0d0c7e5082202fc0e98aab06f2065c4a186030a7e04043ec86690cbe1f0448f880310a206d425d83ab02360ed40d0800e876b05fc3f283d70916023c646929b03062c421d5c7e50cd219946f18dfd0262009c2358cd90872310a0e9c7e5128619a432f83d70796045408b8bd90ed6068400784bb012606ea0d0cdfd1bc619a433281a100d611aa0d0c7e70fca310c21c843719b238d403486ca832f1f940f481eb1556287408b8ca3032b1dac5ec40bf8a7e1f9433483d707aa0f6c017868308120ed405f81eb03da28744e4807901fd02fe3f283b5005e0f6c29f8683081210442588603020219a4332865707ae0f441e580bf0c7e191c2cb85a1190628740e9817f032a165490d806b00f214ec00789c90c3e065c0d0808b16222aac61184f9071e0de40da8c6b109602c4403885503a906563f287e719261f64334866507ae0f5409a816d02a2052c07f8471059a2c444e4869f072a06520e9c3b50fca02fc2cb8c830b422874323863f005e0f6c29f868308121044258865f0cae0f5c1e581bb1556074c8d585f483a71f943328657191a49a43f287e719261f64334866507ae0f5409a816d02a2052c07f8471059a2c444e4869f072a060c0cac2d70e7a074c47a8191924a215205fc7e5076a1f9c6498411096200bc1f183db0c0604043ec86690cae06540c883ab017e193a1d5c10108220f6c1f1802f09620ed40ca853f0d06102432f83d7079619042e081bb075517063f287e70cd2199432b85c1191a187c588862d18d613dc27c86cd0116003c06880350e561a2c238461f8cca0f440ce8193001e04ac0358147243517063f286690cae187c3118c6b162213e406780c9001d0eae30181010fca1f6432f8657075632342f885f50a561e4c2a687bf098f4b6c46143ab8a7e04043f287d90cae0f5c1e192530c46320c58881df029604aa05fc5090a2a131c63589c909f202fc00741918c0604043f287d90cca197c32b88cf11a2234c40387fd0ffe215442688c1123220ec2a8854d0f7e1dac295879317b217bc646879f0b96171c29685c1184606d46bc8c83155606442ca8117162204d450e81d3075a059a0cac7e50c061f64332865707960eac1bc83711556308c926817f033206440ca8c8d1622188c263864f24a6233c4688c83100e1ff442a88c103a6153409a852b0b29131e3f287e7192619a432b85090a2a31ac4e480c309f10ed601783db0a7e1a0c2048433082212c41f184990c0604043ec87650b3e154446088c30ffa1ffc468891d0f820ed43ec8dfd1c261fbc26384cb0c9d104629f841107b64682208d1ed00de19a433283d507a24aa433986850cfa11a420887651bc638d41f286a3169a09ac1398039004e1274709923f812a003a208c4110ebe378a8f6c06f0a7e1f9c3f286690cca250464987652342378c1f28c4108d219f495451a18d0615c28afd25d11f115c6017840a88231f94334866507c60f942348c4285a30b441bb87c1123224743fe87ff11a223dc461864f0e72153c269857108212fe60b6815c8dd326942228bf88dcf1f9c3f186e90dce32528a2c3d507960a8c3748c5097bf00940fd8bdf07d5368e07f89c69a771a9c5b74d378d462d32505c6690cca11cc3f387e5143628746028a0a9943015c6664c538fc61f9464b87e7192a19a43328473188a1a8402a8ccc8dcf1b9c5c64c518fc619a41eb83d5079603fc15189cb1897027c5c646e98fce1ba2613c3d507a20f2c1e18039008648ca602c6a1134a376c5fcc4391be52d463f387e50cca19a423586cb188628745b8805913492bc63f387e50d96324c50d8b6f18821a9c02c8ccc8dd31b8c3748b8a951b1f9c3f286690cca0f541e8826908d61a4436049b9858e0a3249fc767234121fe19787748f07118c203435597be0802156c7e70fca1a4412c86c280df01bc3c1869f055a2cd449f87e318aa1f9c62887d90cbe195c1eb83d507960f0c1518b8305a21b941bb8ca117f226e404d8515151a1cf40dd88f511fe05fc048800f100e200c43f882716a2012c01b803501de356c0f1836515e230140e6835496a301bc1568b350fce31443f18c5507960f541518b830dca197c1eb8bf91372026c54681bb012224fc0078da307a233440718d09007e09a46e2824316a12fe61ea806f127e19a41eb8bc581fe283607d81f9811a457a037c783055a2cd43f18c550fce31443f2865f07ae0f541e581f905462e0c3728cd1004e06f4546809b137201bc03886ca9053201441441f980960f441ea82ad03f22d44134800500062cd43f18c550fce3144334865f07ae0f2c15180ff170626e4372809b01c62a3468481bb05760a140c880d483f3012c1568b350fc6) (ReplayFast.packedGroup 6 0x1c2a0c8c65f02321994334846b028e1f94621893d0fce1f8c1ea83d10c3e09cc138802d0d0a064411787090e164b9c0ea89b1178612ec3b380e31a220eae0478b76845f1994334811908d61f9462186570d9a1b4427b8c2f045e2f0c3b39152845f1f9c3f186690cbe081425d870e83231f946218cd90ece0c445e141198fce1f9433486650cae0f5c1ea83d107b600bc341819108e2101c20484b10ab603fc1178c93188627241688b7104e2046421f8cc1082233543668697075613e439444118fca19a432b8715082213dc635443f8fca197c32b844100aa37bc6f58a1d01c6309c67c800f011617c46ba85c9191904661e883d50fca1f9c64986690cca11c462183d701fe27241688b7104e20b5c0f6851102021f6432f86571be6333470d873d087e038c02a88f711f6341450e87fd100200fc08f8119109a23540078bd91556022c1ba8609036a17c432785c319190b463528ca0845f1a0c01783db0cd219940c88471080e12c432b822f09f213dc36682d087571f9c34b82c50e550b463f386930e56032c068800e845f1f9c11786cd257908be0c886690cca11c4341802f07b610241ea83d7080e03fc1d584b10fce0f4416882710762141462089b103da0b5c265871b173a08bc11587e50ee5132e3f38c410a121f647228df91c1e1ce43b3877d099623ec5e18801024a235454386090c9d14163f386a1138e1414220841119a914163f38dfd19821d9c02a8bd7023e286a208c441099a33121d8cdf31c0e133471843ab8fce30bc63489c30d42333471a80550ece284c08f8bc885a319a433284710c3e37cc6668e071c6213346178b5b00ae270a0c8c6830fce1f941da8683017e1f94332819105a231d20c8c69f017e1f9c3ec86690cca0f5c1ea83d103220eac59a928701fe31cc63789c503da145416b873d11ee23e447d87fd0ffe200448c8909111210445e783b10a0a4b9419e833314320b340a8921a8a0b1f6433283d10b4e1e0450c921b022e052c0a88a9916020b341bc839507710ec63ec8411179e14343e083b106f21e2454c85a70a0914363ec86430c121e2454c833d0a0b045c50c44118ece0cdc16486430f110eae34184992551064605f869f0d0619940c882d1a50e4aa20ccc7e70a1a141463441918ada0f6c08087e70fc61f64334865f0cae0f5c1ea8c73234212c407f89c503da145416b873d11ee23ec3fe8801109a23540c88c710a7217bc2f886cf0f5a05fc0cc8a990c120de40da42c98ece4b82156c3370f1106462ff92a2828f1ba44d28dd30882376a05fc53f082202fc0a3876503220ab4332866908d61f9c1ea83d119b2378c6fe843918820b241688b4d04e619f454642d18fce1f9412086a30d9638d2164c93d005a0b4400742ad8322051c2cf8765017e104424c853f0cd2199401382ad08d2328c71a8de31bfa187c21b893d001e0b246d482d1862219a432f83cb0262165c92642c98fce310412080270c0614fc08087d9004a0fa444888970fd61fdc44d8863040207fc17c82d1025e145403b89b0855b19f424c8de31bfa1a341568dcd19461a7c3f387e50d821b0c219824104c636a401283e91122225c3f587f710ce226c4318227044a105c10081ff05920dd49504191828e1d9405f853f0fce1f940c883ab0cfa1a34360806d0d850eae334866508d20eac30f8e34875700e400183d507a201a41358195862204ba0c8c195028e1d9405f87e70cd2199432b83d707aa0f441e1846b01fa0eac0c88cd91c6a34446f184450c3e26c41388233045a010c93181e315790eae33483d507ae065407e80bf0cca11ac0a3859f0eca104429f87d907a21c141d58c272436053416683330b8209c42e881170c3e37cc6ed8ccd233e10e4543461f8fce187c3508d3a8c3f1f9c69b8c408ba30f441ea82710cca19a423580030436336471a8de31bfa37346d48243086e2d322e0c7e70fca0ed634686c087571994334846b00061f9c3f2812f07561b2c9188a8c87571994334846b141607545788c051362065c5a641d587aa0f4493541978d4621c20cac003028e1d9405f84110a7e1f9c3f286690cca197c1eb83d507a20f2c1e1803d006a00fc2359233025e12ec07f86d1032a4a9457886cb180a26c45a686a3199a014c50541958cca19a423587e70fc60f541e881910e1609c43428af119b237346d48c0504862d320c8c7e70fca1f8c33e86c10cea1c2a0a3c0bf0822180c29f87e5032e051c50e85a1032a000c095812f075600243f289430fb219a432f83d707aa0f2c25d81bb0da205fc1da85c101f6125c63589c9032606645888c230c5a02c41c7864f03aa064446745c18fca1f9c64987d90cd2195c1eb83c30906323406189c905ae13fc38a873911f6200446a864f0c3a188c6418b1102a6078a1dac0090fca250c3f387e307a200d401f8b51115a4a9433e870a818719a41eb83d501850eae3f287e7192619a41eb83d50a12145463589c90187030c07d41958822065401387e5128614fc334865f0976197c1eb83cb249204aa0e9c64f034320ec48588d2832b1f9450e87e708221f8c33486650cbe0f5c1ea846b16a2310c25d80ff0da2272402a89a50cfa1c2c5468cd9246206520a3c1970fca250c05f84110c060404334865f03a62aac1bc81a10ed62f6408d8147001e0ed458883ab0cd2197c32b83d70786)))) (q (q (ReplayFast.packedGroup 6 0xc16072802900e61ff448c87e30fce32541bc860912821f9464987d90cd2197c620830518e61d943e086e1075e130c03783e51bc50ebe3438408872712fc373806e860b07dc03987fd10f61f8c3f38c9506f21f946498393076a0ebc5eb8767066e0c121dac0e500521f9c4a087e5192619a41eb83d50c3e1b2c6ab8037035e020c6c092ad01f50ebe07287e7040a094c1318b8b075e1f9c4a0808d11590ebe3f3866907ae0f5407d809b138d0e4e0fb80730ffa21ec3f187e7192a0de43f28c93033a2f5c18887e50cca197c68c8565060f16341968774829f1f9c070809b029e2e2a0cec767066e0c1a0a7c029040a020c044811f24e5039603987fd0fc61f9c64a87e5192619a41eb83d501fe271c1998c7307261d9c5eb814f01362e2c10280e518822bc408f838c81cb1f9c33483d507ae03fc4e380730ffa0274037833318e619940729228829f1f9c1998c730cd20f541eb80ff138e199432f8101029e06742b543938fce01cc3fe833318e619a41ea83d701fe271c48c884d0fc632541bc86090fb219943de87c10dc20e4c0a780e5033a11ca0a7c7e707ae0f44332810102fa286c0828bd70cd20f5407f89c7029e2bc21c9c7930fce19a41ea83d701fe271c3f18c9506f218240f4865f0cae06d404e817f00de130c1f78c41071a156c2f98e230b96322a1c6c7e70cd20f541eb80ff138e19941e8817d195a015450d43338fce19a41ea83d701fe271c48c88c10fc632541bc86090fca324c3ec865f0eca167c3e086e103a2154404e83e3098601ba0e8c7e70cca0f5c1e88101020e05f450d40e58fce19a41ea83d701fe271c072819d87de039e04e806e81cb1a043f3866907aa0f5c07f89c700e61ff448c87e3192a18243f28c930fb2199432f846b0d1e1b0c04d809d171601bc10284c317ae1b8416440738fce07a43f28c930cd20f5c1ea883901ca2f5c0398a1b0b4e0cf40b481670096040407f89c700a62dbc073814f840a026c5c540e787a20f2c18b40738cca0f5c1e8807302f210446b14073920e1f943f38c930fb219a41eb83d5029e32042cc8073138e03fc43a807716de0cec3c340738fca1f9c649814f1902166446888570fc6325430481e90fb201cc1d68333059a052458786290c9e039c0eb4073920e1f9c0728bd70fca324c0a78c810b321f6403984110f09032e1768c2080e722140f487e30fce32541bc87d9120e1f94649859903a20ee4468866507ae0f441e5817d00e6032c0148316819749cc1eb83d10cca05f407087e71282020c5f487e50fce324c2cc87e3192a18240f487d90cd2195c0ce8b0f0c520e643278bbb0a1e142c0378c69076a032c243845309f106763f3865707ae0524166838d072630845dd80c7033501ce1eb83d10cca05f402592730fca1f9c649859911a2208c3f18c950c1207a44a087d900fa01cc62085130c9e4a8c0778629191602b4587929b033a003a0e8c7e7128219941eb83d1076e0b4c16782cb16de2e2c5dd827703a205f40398be883a31f943f38c930fb210440b683af0f11053e3f380e517ae241c44287e3192a0de40f487e519261f6433483d707aa052c0a8814f161e0b34199839507720744208816d023e03fc63989c70b3e0b4c167878916de2e2c1d7c69f03a907463f3885703d21f9464986690cca0f5c1ea83d102fa0ebc42989c700ee03ec43a86cb015a34cc0d781d090a71f9c4a082d3059e0b2c5b78b8b177601cc13b800e875f1f9c03c807d138e0b4c5b740e5910a215c41c87e30fce32541bc81e90fca324c3ec866907ae0f543b3833710a6286c438863f0b32168c6408c411ac6052c0a88b0f059a0e541dc81d7015a03ec4e387e70cca0f441d782d301ca2dbc0eb807d161e052c90d487580ee01e430f48718fce1f9464983370fc632543b387d924792156334866508e600bc1f7813090a70cdc0f485a7020a059a425c7e52285201641e88fd10e92006485883a8fd71f8c3f38c950fca324c332865f07a20f2c3f547f7910e0ee23f5c56b062e31cc49f8bd68f031e7c64546e98cfe1b02323c6810cf5190e1768bd68c5b1f9c3f283d507a21a2c36086710d024a1439545d18fce0f541e1822d058e170e36c8728884b002400187e70fca195c1eb83d507a20f0c0228041008e078c1388269161e1a3c34084250d823204932813918d202c4672459780a61f943f38c93067a169c0f587d90cd2199441d890902d204d42e0859708e1170600480030fce195c1eb83c324ca01046348ca903c602c458745978d3e1e1a286c7e30fce32543f28c93024a2f5c3b38a1b0cca010401a92871882015466c450598e604945eb44cb8cd219941ea83d104e211c457844258fce19a41eb83d5084a00ec2118c6901fa31044e38055016232a221fc6810d8110463f187e7192a1f9464987650ece31cc08f8bd6829b1f940a6814f0ee90ed63f386690cbe0f5c1ea83cb0976122c0478093090e322c07d81bb253631a44e38aa7161e02c40c18ce8845f37f46b187e70cca195c7118595032315cc640411991b220fa05fc7e70fca19a4332811908d602fc33e83b4817f1994334811908d602fc3f387e507ae0f540a38c41188630c40c88e350ece2f0c08f8a0b045e2d340cb80ff136108be08c81470cca19a423587e51886064471a876717861f9c3f183d507a209cc0ea8685045e) (q (ReplayFast.packedGroup 6 0xccc0da87fd109e20e448387ff02d61e2446180550d3e154462083e308e503ae3f383d507860f2c1e88073026a48cc50d866907ae03fc4e380c301da322c2f480931282199432b82cd001e0644182805316de2f9c21286af0b2a03ac6408139161d0c163f3866907aa0f5c07f89c700e604d433285c1013a4a1c03741918fce0f541e183cb07a204d49198a1b0cd20f5c07f89c70cca195c6208af100aa1094664859503223302166c7e707aa0f0c1e583d100e604d49198a1b0cd20f5c07f89c7018603b464585e90bda0b34620805519ba1d6466442cd8cca197c1fb856081db16f40618093035a06a41b280c281d7195c09a83c307ae078c3f28665008216543b840bf8dc202fa065c1791435030e03981350fce1f8c32b83d70786077c58780c31916060c31180ed143604dc16680eb020a2f5c0658d910db61eaa065c7e30fce32543cf80ca81d71f943f38c93067a169c3f18c9506f218240f487d90cd20f5c1ea81b5109a1ff441c88d102d6193c02580eb1b4503b63f383c30cae01cc09a83d703be2c3c0c1866507a20c12061c073026a1f9c33283d707a2030c0768a1b060b05e42088d8c81db030c3f383c30cae01cc09a83d703be2c3c3f18c950fca324c32f813919020c140768c730a6a17cc36d87ac860b1f9c3f28c9301861f8c64a81d118e603b63b28d8c81871f9c4a086df012a03b4061800e83a31f9c1e1865700e604d41eb81df161e1f8c64a87e519261f6432f85a7067a04e409b8c81059a14d42f9879303a21d9c32141d186f218243de864d0f0903b63f383c30cae01cc09a83d703be2c3c0e281c30cca0f44182838d18e603b40bc81d1143600ac3f540ed8fca1f9c649859f00e604d43f18c9506f218240f487d90cd20f5c1ea83d107960f0c080802701fe48cc19989c714361ff419e8839110a23440b583b901da193a1c6c7e70786195c09a83d703be2c3c332865f071a04740178a1b0272320429a8560871b1f9c1e18657026a0f5c0ef8b0f0cca197c1e88179143604e464085350ac90c1603981350fce199432f83d707a200b4014803102f2286c09c8c8103a231cc29a856283a31f943f38c9307ae0f4403981350cca05e450d833d0cd20f5407f89c70fc632541bc81e90fb20ccc0e887fd195a221407483b8819f1f9c017802b07e60ff46208c7303a20e32061c7e70786195c039813507ae077c5878941060a033c0378493018602744e340cf88ea1f9c24180cf18d10c1603981c1060a06bc67084770822344223bc073038206bc670800324750c1609a87e712820f541e883cb078600d4020803f2466132c0ccc68101cb1a3433d40cf8fce0f0c32b8073026a0f5c0ef8b0f030230840e281c10cd20f541e883cb019e245c48c891d100e1ff43ff88bd11a2039401a803f01fe48cc13489c714362dbc2cb8af081cb1f8c3f38c950c1207a43f28c930fb219a41eb83d501f633b44e3801d0a16000432784d70ff216642d191d0819f1f9c1e1865700e604d41eb81df161e1f8c64a87e5192619a432f83d50796033c37082a309862e2c0728bd70ece0a4c6d440e587a20f2c18b8003026a1f9c4a0866507a20bb416681371436486c08f841100d6309c91c92c51721033e03987e30fce32541bc86090fca324c3ec83d107960b243e08bd7062e0bb420882cd026e286a039c7e30fce32541bc860903d225043f28c930fb2199432f83d1079601cc3fe884d1232039418284770dc20b243e087bf17ae1d9418b8c730202104409381b5143605fc2d3833d02ce20dc41d88070ffe231c469819917161bdc38284a9001e1e048d785610a56033c241853518d23204312864f0aea142c283840d138e310403380be819f0c143f187e7192a0de403987fd123218243ec84770dc21efc1e880e50fca324c1648bd707961f0418b876518e607a44268101036a1e04093894102fe06645c584a9001e1bdc1eb8c8b092e060c58780cf25351e060bf87930fce19a432f8657097617d42ad92ed191512a63c987e30fce325432f8657012a09e43c041998fc61f9c64a860900e61ff41e880e50fb21f94649891908ee1b841648bd707960de43e083170eca31cc09389410cd20f5c1ea809b033111de23b87e707960f5407282a31716197c3348305097e25041eb809b0526271c6a1885701fd11de3f383cb07aa03941518b8b0cbe19a418284bf12820f5c6ad809b012a271c8f580fe860b03943f383d5079601bc18282a301462e2a182c06f01ca01cc3fe89190fc61f9c64a83790c1225043f28c930fb219a41eb83d507a20f2c37082c90f822f5c3b2831718e6049c04e8199978a271a072c0730ffa246445d87e30fce32541bc860912821f9464987d90cd2199432f865707ae0f540728029060a214c370868505921f043df8bd70eca1e4c639887100de1c2495f86d1062215ac1f1845309ee31a40cc84a908ee027464589c70bea03ec03392ac8f0330842fa878090e31f9c3f18c950fca324c1bc80730ffa246430487d910a61b843e0876518e60b245eb83050cca197c1f783110ad5214e18280e500e61ff446087e30fce325430489410fca324c33486650cbe0f5c1e88853098612fc1f183ef18e61d942cf85510202041c50d817910af02548f54853860a0394014806f10471f9c4a0866907ae0f5404e89c701f6019c1dac08d001d) (ReplayFast.packedGroup 6 0x1f9c3f2862d0d95019e3f387e30cd2199423b89cb084a131420f806700d611c434584cb24c501ae21280670e2a01cc3f184771396145416b87e5192e1f64036806b16e6287c351833b0b4e135e8af873a89970a943f387e50cd21994238846b0cfe1b0c11684cb09ae47240718cb889af038c66044cb99f2472467844258fc611dc4e587e70cd219941ea83c318da109426584d7008a010c2388505058e1a2c2e145058fc631b43f38bbd0e5e02cc68644d78fc631b4265842508ee272c3f383d70cca195c1e883c302f6078c50f8b13016232a468680530e5e2dcc5f386af0ba1132e21280730a121f8c23b89cb05ae07b43f28c970fb20f5c32b83c3009600dc03681e316e62c4c35180b10e7603bc47f84a991b2209a23bc3d70cd20f548c74425800600243f180730fca0f541e187150e362ef41638235008600e48ff40678cd2195c20f84fe80cb1f9c3f283d70cd20f5407e806700ca1b2a208c7e50d1a1dc21c9cd570ae6386a1c6c9cb032e2dca199c4a709863152182c33b067a2dcc03e8a1e85a3144435085a312750b362b98c84845f046c00741d580e61f8c334866507aa0f44139847116e607461688c44836b162c0ac419d80e61f8c372809b155906561ee802b08a6101a0c9c68f08e506463f387e50d1e1b0a0a7c4530109053636f867a82670ff426140cb81962a8c54081871479032e0658ae703063072076cd81035e34ca075c3dd2295039e8fa873c819f114c04140cb830a060458540bf80e61cdc38d8d851c86382c2e68c6280e702fc076865f07960f5c3f38073154e06ec334865707aa0f0c0658009006a00ec01b80fb1a2208bc0f189c7161e02c463484f906ca17a40d540cb8796197c1eb87e700e62a9c0de80bf004e06ec4a092cc817f02fc3f3866907aa0f5c07f89c701da197c1e58073154e06ec0de89410cca33640718d110116032c50d80551882033c001802f0976130c23586d109d2125c0c980d6819f1f9c33483d507ae03fc4e380ed19b2197c1e58073154e06ec04580cb1436014c5b780bf037a25041e8800f007e14340ca826881971f9c0398aa70796197c1eb81bd128219941e880ca817f1f9c33483d507ae03fc4e380ed0cbe0f2c0398aa7037606f44a0866507a233640718d11017e022c5b780531436032e90d8115029a003a05fc3cb0cbe0f5c3f38073154e06f4076866907aa03fc4e38cd901c6344406587e3192a033c62080eb017e039a076c3cb0cbe0f5c3f38073154e06f43f18c950fca324c3b287670a0903ae3f3866907aa0f5c07f89c70cbe0f2c0398aa7037606f44a08cd900aa038c50d8d11022a022c8c040cf8fce19a41ea83d701fe271c06583cb0cbe01cc55381bd03761f8c64a89410fca324c33280cf17ae1d9c66c80e31a22022c07380bf0082003c01784730d6e4aa2073c65f07960f5c3f38073154e06ec04581bd00de25041ea8e3f0546129c01682091bc6003c205855b008200f411740cb80de1f9c04f8b8a80e71f9c33483d707aa032c07f89c700e6039a067c3d50796075410286b701874aa415140738fca1f9c64983d507860f2c1e88073026a032c9198a1b067a169c33483d701fe271c06187e3192a0de430480cf0eca1d9c6398bd701d64a046208af100aa064404d8101252e2e2a067c6690186197c25d80cf097e1b843f287e719260f541e183cb07a201cc09a80cb2466286c19e85a707ae03fc4e381ad0fc632543ec8cd9233e058c02a80530d3e026c69e8c4116de2e2c94081d50265032e3f187e7192a18241bc804b019631cc07580ed14361f9464985a7067a06440828bd702022504332865f07a20f2c2b5831700561a1c0a7806f1046101a0a7c7e30fce325430483790096032c63980eb01da286c3f28c930b4e0cf40c881010cca197c0828bd707a20f2c2b5802b062e250433483d707aa0fbc0a78a0d138d06460f482cc81db03ac0618073026a1f8c3f38c9506f218240f487e519261f6433486650cbe0f5c1ea83d1079605e4208811f02022f5c0da884f10a21ffc401887d123e06743e081f70dc20a8c1c940eb818601cc09a87e70cd2199432f865707ae0f441e1817f03be2c3c0c081831842322c2f881d1143605e4208855b1bc6384c25d849d00dd032e0618073026a1f8c3f38c9506f218243f28c930fb2199432f865707ae0f441e187650b3e03ac0bf81df161e060c64585f50be21e4c29587bd123a1ffc461854f0202041c06540eb8fca1f9c649859f0fc632543b280c300e604d41bc860903d21f6433486650cbe0f5c1e88305143605e408081b5109e21443ff88031186247c2a887c107c612ec253806e818701cc09a87e30fce32541bc86090fca324c33283d707a2030c0bf80eb009603b46398305143606440bc43058b3e07a419e8107059b05ac48d81b483231f943f38c9301da31cc2cf87e3192a1d9407580c3012605fc1bc860903d206b44a087d90202009c0da800f02562134034806b0ffa2dbc30f890706761e22076c0eb01861f9c0768c8b0bd2024c03986650cbe158409a87e71282199432b83d707a20f0c015800f006a00ec0f18595161e320409c8a1b02f2104411740eb8fce030c0bf819101d631ca0c8c7e50fce324c1ea83c307960f4403981352466286c19e85a70cd20f5c07f89c70fc632541bc860903d21f643328765020e))) (q (ReplayFast.packedGroup 6 0xa0422984590ad6074463b8e351a7a042c351809b17b62dcc1028b8c85031f8c1e5865f07ae01a401481bd155a01cc07080630fca325c4a28c4501061a8413192cd01d907463f186650cbe15ac63b81d10a8a08b46eb81d58d3245b20e8cd3d1a4a150434c916d1a5d051e1ea83d1109609c2034c7e307ae0f44332817d143e0194039865f079606f42a88aad020e041463b8bdb0ad61a1c04d809d171a315410283ef16e606440e840658a1210941ea83c30fc619a41eb806501fa272c32b84ff0a0a31b40a381d50cfe0c1403189450fce003c13b8091050207843858b13016201a2284c7e30cd20f541eb806501fa272c21281d50a121a445fb4509828e1f8c33483d507ae019407e89cb03aa19fc3f387e507a21424134868b0d85109618287e30cd20f541eb806501fa272c03189450fce199432b842508e22f94284868b0db21ca491f84f8884b1f8c33483d507ae019407e89cb0fca325c0398c450d4210940a386870fc619a41ea83d700ca03f44e587e70fca2f942e141478fc619a41ea83d700ca03f44e587e70fca199423585c1188a051c5f286810b87471428443058fc619a41ea83d700ca03f44e58305005e00b42e0c6650cd211ac3f387e50fc6197c0ea86cb151a19f4261859998a23152182c7e30cd20f541eb806501fa272c332865f07a20f2c0be81bd143e2ab4182803100ce154665680e319c10c163f183d707a219940be8a1f0cd2197c235856b188a31dc02a8107195901963f180730fca325c03286a1188a1a8c5b9807b139601f450f80750cd2199434f846900ee012c03183d70cbe0f2c18282530a121c540ce8101037a2ab404d8105171a08145ed419d80e614543f187e5192e287c2d3833d03d625143ec816b107e236447f873906662ab40ce809d171a315410283ef17b604bc63b87691a790cce1eb865f07964b7a182c0730fc61f9464b80650d462dcc34f83d507a20966425826a80cf1f8c1eb865f07a20f2c08081bd062e2ab40828bda80cb1f8c3f28c9700ce0c14033807700ca118c2a487e3167a272c0f6804b04b2236441380ef06662404447887911f623f4486883f0fca325c3ec859916e601f41318a1f0b4e05ac3c481010a190cce03987e30fb219a432f873b0e7a154437083331ba5166612087e70fca1f8c334865f07aa0f2c1278251043e07dc284868b0d8619f426182a30b2f312c62a42598fc62cf44e5806700ca152403b804b0fca325c03987d910ee23fc39d87150a12087c12c8b730676093a2a4c7e300e60f5c33483d50a910196033807700e61f8c3ec83d70cd20f546828df30aa2019439d85498a2a0b5607d89ca80cb19a4332806708d200ac71a807700961f8c3f28c9707a20f2c47d890111fa223c43c82d5143e01f45b9833b04a207dc032816d09af34cc18b830317b50b5648687e30fca325c3ec833d0b4e1e1a03bc0730fc60b5416b8b7300f6272a033c04b0fc61f9464b80730fb2311428885a300ce135c50f816d0a9238d46828df31a6608b422588ab11b223fc2a8873b227e0b5c5b98077139515463f186690cae1c5426a84ff18d908b63f186650cbe0f8c2a5822c8a93019c3f184d7143e05b43f28c97188a168c03985110fce1f641e883cb0d9609641318077062e272c5ed82d7066e142438a868b0e761b0447d867f11fa14345f645098cd2195c1ea83c30a1114363f187e5192e199432f83d107960c5c2b5850797b61da463b44d78fc61f9464b87d9067a31142d1804b00ce04d40f5816905a320fc46c890f0f0d019e3f18c4500960f5c32b83c303c62c4c0338a1f05a238d468284d71aad0b463f18067143e311402580630fce1f9436582630a1a0b440138b3d01010b463f187e5192e0cf403987d90cca197c1e883cb062e2f6c28382d11a7a0f8c084822c8a1b1f8c0338a1f0cae0f0c1eb81e3162631140258a031a86135c67645078fc6195c1e183d703c62c4c1818d1919c2135e0e7850c80cf1f8c32b83c307ae078c58981e700e63114288804b00c625143f387e50fb219941e88179004e0194365826300ee272c16b800f00ce03bc41388d911fe01a4035c6e125d101a667687e314de2e341498d0880cf1f8c3348657016231b404a84f880cb1f8c32b83c307ae078c5898063128a19a46828df31aae07046c0800f0126141a031c7e30fca325c03987d907ae19a432b83c300ce311428886a10b4601ac025803b006e078c58980651c6a34146ab81cf0a1a287c031806913962dcc16b80b1067631b427f871509ad14360f387e30fca325c2d180730d4214443ec86650cbe0cf43c38909121a243c48588fd11b2234c454883f0c9e112c0b5854907c60404116c56b18ed01963f18657078601ac01c803b00e61f9464b8067188a1a8428887e70fb219a41ea80650d96272c03482d7143e08b439d87150a1313fc1638504845b1f8c3f28c97067a168c03986a10fb2457a035c0730fc61f9464b8067188a1a841eb86690cca195c1ea83d1078603f44e5822d008e01140bd81e3143e2c4c02a8ca9199a02bc03584cb858e2ef2116c22d0995141e70384f9099e31b2116c7e30cd20f541eb80fd1396019c3f387e50cae0f0c365806b09fe141411682c68a0b1f8c6368073177a1c6c28244cb8fc619a41ea83d701fa272c03987e5192e019c62286a1084b34140718ccc80d7) (q (ReplayFast.packedGroup 6 0x18c19740798fc619a41ea83d700ca01dc03a845901fa272c228806907a2287c03c830500a62dcc425826880f31f8c3f28c97143e169c19e806900ca01dc03a845908a201e408080730cd20f541eb80fd1396145416b81ed0d1e1a7c20680630fb2195c1e1852b00f604d42c592b302ce32140ac8837107e078449288d9118e23fc2ba873b0c3a1c5464785e909f901ee3f1866907aa0f5c032807700ea116407e89cb0cae0f0c0f18b13016231b420d841080f31f8c1eb86650cbe0f441e5831702fa14342b58bdb143e01e469e407580d21f8c3f28c9700e60f541e8807503a21a8c12c8b7280f3042463b407580ee01a403287e30fca325c03983d70cae0f541e883c300f21a8c5b9827300f6272c03a81e3162602bc0588bbd18da44f420d877480eb018c03483d507a209cc03a87e300fa09ac4a283d70cae0f0c00783290a1101e608080690fc60f541e88da1033a287c03c8ccd04e6212c5df8b72833b1f8c3f28c970b4e067203cc07700ca1f8c1eb86570786009c03c816d1396078c6ab8b13038202c46c08c6d012249920cec28100960672140c0690fc61f9464b807307ae19a41ea83d101fa09cc1c6419d8fc61f9464b833d193e1f64168816a80ef01a4032840d0fc61f9464b8073188a144435085a300ee112445488fd107a067464f81d102020a0450f833d02d50a063f1828117b601a403987e5192e31143508077033a074464f8ccd0a22168c032840d0892229c48588d30fb20f5c32b83c302da047c08b81e31aae31dc5568b13039e1814327428180ee01cc3f187e5192e3114350819d199a01a40e88101193e38d46d085110b4601942068449115223f441e88ab11b2222c3ec83d70cd2195c1ea83c3066e0c040b58a1f02da078c6ab8b13039a03ec1dc82d71395074671a8da10fc60f441e584d6833b01cc3f18c450a221f9464b85a300ca103435084491156236448780690fce1f641e883cb0d1e1b0433f819d062e14341568bda833b1f943f380650d1e1b0433e867f00c61f8c4a2842d085e01cc6228511192e168c20686a1089222ac46c88ff121e162403480630fc61f9464b894500e61f643348657060a009c3c383b70e7a1cec0078a6f0dce1c5462a848709f901de3f183d70cd20f54025850480d301943f187e5192e01cc1eb866907aa01dc07e89cb033a01a462281d10d4210c2034c33b02c2067403480650fc61f9464b87e708660a04347868108a21b0c12085491a2233d400c8061101e220444c83eb0ed20c445ed45498fc6067433483d507ae01dc282c0fd01c6272a140c2810fc6067433483d507ae01dc07e89cb0fca325c03983d104e22dcc351843181c63412140c33b050201943f28431083614140a4c1490ee914160318281065f0cbc0af443180ca1a7414087e300c625142c984308677018c3f1894500d200b4140800f033a19a41ea83d700ee03f44e580650cae0f0c50f805500a631145b9833b0a92106c282822b0a1314240ab454987ae195c1e181590a1302440f0433b8fc619a41ea83d700ee03f44e581ed00d2040414081350fca325c2d3833d02ce20fc46c88ff033a014c5b98055188a018c01680730a2a0b5c03287d907a209c434f845106661cf2140c19d0fc619a41ea83d700ee03f44e581ed00d200b40808065081a018c4a286650cae0f441e1817b03c6287c5898055188a0a0420d85050622003c13e82f485031f8c3f28c970b4e0cf464281390c52059c41b8925118e15da0cec07700ca1f8c3f28c9707ae19941e8828102f6287c2d3833d03390a06140833b08a2074219dc281060a162c2084305997a33643f186650cbe332416ac5610a8231da140c7e30fca325c03983d507a233343518b7304e2164c43f419d80e61f8c33483d507ae01dc07e89cb05ae07b4034802d0202018c3f28c9702c205ac41f88d911fe0a0434f86a10d46314c6228b73033a1cdc66886d309950a0603987e30cd20f541eb807701fa272c28a82d700d200b403280630fb2333439e81d108a20cca03bc069020207dc3f187e5192e01cc025830500ee0a0403d807916e6287c351833b084a07ac2d3880502d50a06182806508a6152403b804b00d200b408080630fc61f9464b80730fb20f541e189cb03da0a043518b7300fa094c50f85091b9a0cf42d3816b1a2220fc19988d911fe0b5439c45098fc60c143f28c9700e60a043518b7300fa287c12989cb03da0194229854900ee012c034802d0202018c3ec86690cae0f541e1877f0efa05ac41f883b11b2242c47f882501de0ccc39c8715058e2ef428282ab09fa371436f84cb8d0a46c2199c7e3128a19a432f86e10666130c556843f813a3152140c7e3139607b4182854900ee012c034810103ee1f9464b80730fb20a0438a873b11f6240447e888f107a21e42128b7300fa287c19e8bfa884b0cec128428180ca0c1422c8d0500d200b403187e3128a0f5c32b83c30502094c03f816d03c6355c58981c1259e3602140ce311a0a1f8c1ea83c305023702182c04b00d200b4032840d00c61f8c3f28c9700e61f641ea83c3188a144435085a3089222ac46c88ff03a2341459e89cb01060b5c129873b1b820b5638a82818556132a0e8c7e70fca0742034c7e307ae19a41ea806905a90746347843e80d301943f187e5192e01cc1eb86650cbe0f2c03481bd155a) (ReplayFast.packedGroup 6 0x1f941e883cb060217342e38d7d00de14ec2ad8d8d060a018c63587b70ece36145e484cb062d0c163f187a50f2e47bc606827d175501be2e687e30cd2197c25d8d71093a01bc3cb8c4886031f9c3f18c5f18c2318c38c8799174a09f460342d5989e31343728b7e85a301bc3f387e3188e1c5c5be86e518910b365cb8c2f0e3230a2156c69909fd02260e080bd0002464440e40878112000c043412382460e240bd428185c603ea12cc71f08fa08be8c388f0845b0f840d5853d0c72078a0e8c46d0cc611ba0dec51724f9068628f860d0cd906763f0873a832f149c07d41918c2a1f220bdc1f1037905461bc87be829300ac33f878280cf05441a18066828f1a0c203411d8d06102a08ac6510caa12fa07ec5ab0c6e146433640c7807a0352061c59b0272059a03ec02d251101de00091d9031101ae19e85a70c9e06840b340678b5e05e2032c03501e2096c041406387960f4432f866507ae1f8c4a2806300ca0234033806b143e01f42b5807718ee06f4556810b17b60c5c0148be880fb1f8c0318067006a02344a2807880d7018c0338035011a1f8c4a2806b00ee01e6013800e80ef018c0338035011a01943f189451a7a003c014850c80d701943f183d70cca197c1e5807880cf01943f187e5192e0f5c33486650cbe0f541e580ff139607b4033813500d6287c19e85a700ee242c41d816700f304042b581bd00f101ae334866500ca01f4239869f00c6019c01e87e307aa0f5c07f89cb011a1f9464b894500e61f6432f83d102fa08bc5ed800f066e045408e8aad18ee167c3b48789013a242462a890b098623e4035407d80c6019c01e87e30cd20f541eb80ff1396023403287e5192e251403987e70cca0f4462286a100fa287c0be822f17b6003c016811d0b8231dc3b48e35007a023436582690d1e0aec217814b01a901f63f187e5192e168c03381350cd20f541eb80ff139607b419e807700aa242c41d816880cf1f8c33483d507ae03fc4e581ed00ca1f9464b87d90cca0f440bd8a1f067a169c629869f00ee242c484883b0f12019c6228055197a05ac080822c80cf1f8c1eb83d10cca05ec50f8077121620ec33483d501fe272c0328c530fca325c2d3833d03da1f9c235868f00fa2dcc36180530d02019c0b5407d8fc619a41ea83d701fe272c03283d10cca05ec50f8c5308d6018c02087e5192e1f642d3833d0d3e01dc48589090f1202344a286b7018601f400740c3808219a41ea83d701fe023432f865707a20f2c1e182690576035406c81df09d20d9425d80c3050901f63f187e5192e082c8ce850680ef1f8c33483d507ae03fc4e5806518a61a7c039851505ae07b403180ad0fb2199432f882511f203bc974805500a61b846228b73098611ac62a807700824514103833280ef1f8c2cb406580c601dc046806480ef1f8c3f28c9707ae19a4332865f07aa0f441e5802b006200bc0de80ff062e05f455689cb17b6287c0828d3d195a1da402a8c7707ee3112032c7e3128a003c06387e307ae0f44031803d0cca00d40bd8a1f007e019403b867f0fce1f9403e83190d1a1b0c3608411048210cc2b680fd028e03b46a381631971051e6a68163198103f66908d2901db4ad411340c787ae0f44031803d0cca00d40bd803f00ca01dc33f87e70fca195c1ea868d0d86104413485950622156c097407d80ca1f94346877280cb1f8c3f28c97128a01cc334866500ca01f406386a10d4631145b9847100da4b4a063c07d00ca1f8c4a280c71a6600bc00780630fc60f5c334866507aa0f4401a803f007a3334238827102f631145b98059143d031e3f180c700fa019403189450cd2199408081d100620ebc007803508e1031e03e80630fc6251406380ed03a234cc018800f006a00f49398ccd1aae058c50f40ed80ca031c6f9807d00c61f8c4a286650cae00bc2ad800f1c3600f46ab85950599031e03e80650fc61f9464b894500e619a433286a10d4631145b9847107ee01b4007407d811a018a034c40508121a0c25f406587c6018c3f187e5192e251403987d907ae197c32b83cb081a01040348c450a221a842d18447193e229c454890b11fa234c4628065001e022c0478d810376381c55680ed036606bc32785c5191e17c4295855b0a9a31da032c02b0062019203dc2bb051901e663b8107155901a622987e30fca325c03980690d46051c5b9407586520bca034c0630082114c03280310fc625141eb86690cbe0f541e883cb00d22dcc138869d00ea0c4400780ff0116272c0dd8aad10aa10fa03acccd00c61f8c4a283d70cca0f44699817d143e058c6ab8329001e055c063823e80d3019434380310fc61f9464b807307ae19a41ea8241043601a450f819701fe272a034c3d70cca0f44188817c80cb018c3f187e5192e251403983d507a209cc5b986a303a200bc1da40638fc61f9464b807307aa0f44032806900c601d403b8d050d421a8c6228b7308a609ca03bc7e70fca1a3c22886e880eb01940ea806319ea34443f186650cbe0b54680406380ca1f941eb866507a201dc03a845900f205ec031814b0291018e034806500ee01d422c845107ae0f443f1866907aa03f44e5865f07862c4c05780b1177a31b40318269058e0644273867d09721662031c7e3162601dc032866907aa0f5c03a845901fa272c0588c6d08360f44332807902f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4c718859f0832226c489889111c6141471d87950ddd141633a866f099646bc6d2801d10990e4e03186770a7a1dbc17982f70b1a15b4346850700de22b434986750cde1f9c3f186690cae13dc1c982a504ea1c2c282850d0762167c38b881d0f2e1422286c7e30832227c48188ed0a1a1c82282c7e70fc6383c38e8e3b06762d945b486e5162d0e4e33486930cae13dc1e183d700c619dc29e858d03be21f2031c0630f063802031c6570cbe17cc346806f0cee1f9445680631b9e38ac1c9856d0ae61dd41968d6687271a4c724868d1c72141c03786770cca195c08d8595007a003c008883f0a0a385a08dc59f0fca1dd430f83190e321c5c28840638d1a141c33b806f115a1a4c33a866f0fce1f8c332865700c615b43b7859505ee0bcc01e800f00220e4c13a870b023618941d8859f2556133438b8e051af2172c40e411b8cee01bc01e800f0cea0f5c33283d1240a125406991eb02ae046c0be450d8f421e546304393802201bc33a8289041e0e4c282d205090f1314312439380de19d433787e70fc60f5c334865f0cae0f541e584f701b203fc151802b09761c22031c68d0a0e19dc03788ad0d2619d43f2877506320cb42439205092a1314031828d0a1a0a943c0839310ea1ffc3f585050d422152031c7e50eea0cb418c868d0d2619d433787e70fc60bb42bb878110e20e4c03182a504ea08a4385886f110223cc38f87370eb23872031c3c30cae0f5c0ef83cb0efa49343f28879110a1c64031859f191a21fc5e948858fce1f943f18c89103a2f44643887f8ece38d243cc62d0b3e36042e58e1a8c5b1f9c3f187190f2e14245868aa5030636022bbc7e50eea0c6434686930cea19bc3f387e310f215dc31682a504ea1c2c2888dc11b8a1cdc30f462d8fce18b46c08e1b0b962ebc63e871918f115de7108d891c62172c63f8b5e890f0f0c32b83d703be19a427b85770f0221c443f82a5090e08a4437888111e621b446688b70fca21d441e871f0d421a945ab487f8cd2195c27b887c859b1f9c16645778cd2195c27b887910fe0ec42bb859f18fe1e5c5af487f8fc6316c62e879718ad21f6037887b81be036c01a92e690f31f8c61c8c330f2e30da43ad1c7045114363f1850d0a0a30543cb8c12890f133470285731aa111be3f1872108de141424348719c4215cc6af4857920623b242ac6a516cd04ce334865f0265214e8a4889290a30d942fa484f81c2035a16ac65f0cae17d43f387e31c76383c19d83f705a921361f68dde907f4b0c312483d9b02381c41dc5cd090120de00886249047208c68a48278d4e3192411c7551a2114363f1850d182120763f387e51876321c3538b648dcf1f9c3f286e6900f135c3ff480584521fd600087f510d9200e00e81fe8fff01bc33b87e5115a141c59b87eb0d4a1a8c60045758fce15d45d1462d8b3e18b438c861f8fce187a3fec5730c491fae2cf87e70fca14243cc8b37183e1a9c5ff45098fce1f943f185088f471ba439d871e8f3b1f9c3f182210e322db43cb8b648c3f2d8463f8c348b3f1f94039861f0b3e1a946214785804e0c5a3c1c7591bdd1e066a385731b791df6114886d10de233444088a311e6105438f86a10d4a45f2316c7e70fca18b239dc6a30d4a2e6a38ecdc90b3238c2374c7e3164e2c943cb8b1e8dcf2ee459086a717311ade33b85e90a79193624187088c8719d433787e70fc61c5c39b84191c86226c38484b1122612646f38891086e007c1f4462d97662c743518bb08c5315b4312c4190c3b000444e89150fd918163f387e50c0a2fd45f086a317c518163f387e516622ccc3508b2c8ba301bc33b86690cca11a423885c3805646ca2e0c0292365168e5aa8b570d422d0a2cfc7e50c3e2dc22ccc3d70cca0f4412282491b4a33541888035005205e404245978fce1f945d48ba70d422e5a2bbc7e316c631fc61b457598ba1c6462c4551807a076406f454d922a23aa2a4c4c5090114468e982288a1b31ec3cc8c7c8a1332445b686a7187d141e03786770cd2199423491c108e114163d2879f00c5135e3d1879d00c5121e3cc8c6088df1f8c6038c0f0f2e3032236c7951835111e3aa8e12887f1c5c4ce80b1158910c621b83e88813094c10c43f7893e38ea1c6c71d0e3601ca19dcd890b9a392219bc997136602d44bc406f8cea1f8c8d3869300dd09de1ea83d107960f0c7008e431b56133c24f829316f906ee334865f097e195c2fa87e70fc633f46748d151a12173424f82d480df025432f80910cae17d41eb808d25360f2c0dd83d50cd203ec1e184fd00de35e467e8e0f04ee1a6c16342778fce09dc34d8db9055626744cc8717133d09de3f38337016202cc5628717159101be04a865f0122195c2fa83d7011a4a6c1ea866901f60f0c037827709a2133c6c48e491bf2173434e82c705a30b444bf80b513350b4605880b3158509de68684cd0d3233e2037c0950cae023433484fd0cbe02442fa83d725360f2c0dd83d501f61f8c0378d891a1a39242e68c611522318c4de8af30f32026c0578c07170a09d45d2406f812a197c04886570bea0f5c046929b079606ec1ea866901f601bc68a8d9105a209dc13c8333066e269c0c0896685a319d433787e70fc619a432f870b097e390c24f82d0866f0ccc0578a5b03062e92199c7e715f62bd438c8ac080df025404886770cea) (q (ReplayFast.packedGroup 6 0x10f42e78ac11b0207046ab443d87ae018c056929b0cea19bc3f38479235e10f426a843f1aea35340e08ac8887b0f5c056929b0fc639246c48d5f1c8a38ec0e087b7158d0b3603180ad0cd2199432b864d0d261a3427f8dc9087a0b342348471005601bc33a828d00c602b433b83d706ca46cc94d8d6d1a8e070419946b78492089a326c69300c60aac8d592b08c8717a424b462d8cd2197c26584c28c0b00941f643978d320e5a2e7c7e70fca2c6c5d486a3174d170613582710b4700a401d800e872f1a6c1cb45758072003a286cdf309aa38c2283c7e50a0d0b3605683c307aa0b1c32b866909fe1f9c3f28dc91b8210f4166859f0a0a1c6441345058fce1f942d144c996721a8c605446f8fca141221ecdb509aa37221cbc063015a0f0c1ea8693058e195c33484ff0d1a01bc33a86650cbe128414683650be6481423c846f0ede16542698397087911be03186930cae19a405684ff00de197c250867507860f54163828d06ca17cc90284790fca1dd4286832d05da13245d28b8f08de392a264c4c91bf20aac6da44c98f020aac4384479899211e46fc443d8cae197c2f987e70fca2e9c5d48ba5163611bc3518e38872f195c32f85f30cd202b427f87e7072e36d46e48dbd1b9e135421e9150872f195c33480ad09fe0aac6fc8e3122aa383c1cb84cf04422d4a286c6570cd202b427f87e50eea0cb428684c90ae914361eb80ad253636248aa8d5f03822c0a283c6e70e762c8c3508b188a0b20745b386a1168d134e037867707aa0f4413585c104e1132626884d51bd5128633a91a888f3133c70740638d361a64031446f887a4bac6be443d8b96171c6bc43978fce1f945f88bef0d462cba1c9c6a51879091e3f387e300e632243cc8c1682371f9c3f180730f2e319a031c6750fc6469c03786770cea1f8c334865710461a4c346806306ca0a344568507023637e47008df30b3e1ffc3f587990e2e0e5c27b80d3048e06aa08dc82300c60d9417b876f065a0c640378675051a0a9434685070cee22b414586930cde0e4c6e78e391c92359c114811b10da15cc4668e2b116e1adc29e8e170b7a4b0c23c8875093210dc95485051bcd0e4e411806306ca0bdc3b7831900de19d414682a50d1a141c3498393087a3704114886d10de233444088b711e611bc35b87591c3511be0378675051a0a94145866f0cd2195c27b83b11c0e11bc2de847909324aa42828e2f0936376a21ec36505ee1dbc34685070cee01bc4568675051a1a4c3f186690cae167c3ff87eb0f321c5c1cb84f701a614340d5439796b21a94616406380c60c6e0998e00848f141c33b806f115a37cc2cf8db50cea19bc3f387e30ffe1fac3cc87170e6e37d438484cb090636641228b5882671d546fe406390461a3403185070cee01bc456852b0d261f9c3ec83d70cae0f0c0998ca51b9e38e4724859f094215b43b7858d05ee18140ef8d67072e18b423a86430a12173c40e85350c9a390c72587bb0f721c74152877d0992134c3ea8923124a233c441864f063610f41238b488efb106438f8857113d1c7628487e70dce08848be876516b9173e2ff86210b9e1f5446488d9125518b633b806f115a19bc334865707aa0f441e583c309ee385c961883f106e21f40078275006a086466e80171b5512863498e490d1a38e4283806f0cee19d43f283d70cbe195c1e187750a7a14e418c832d0bea14fc0ef862d1c861cdc250828b051a0a3c152822910de220447488f30dda1c7c24c84c5092512863468e390d26392472187370a12046c3f28775065a359c2b7859f0c4e19bc3f383d507a20f2c1e182ed1c961ee42508275042e36ac1228b2b0eba2daa250ce391c861cdc2cf8ca500de19d43f387d905121b9c154887d0faa120c4918505124a379c46784370c9e1284612462d8d1a38e433a866f0fce1f8c1ea83d107960f0c38584cb235e19341478dab1bce0bd4122843705f22f7a099c82300c61a341eb865f0cae0f0c09985f5072618b43b7858d05ee077c32685770a0e19dc03788ad0dd31ba42cf464d80de19d433787e70fc61c24385848304ea21ea316c7e507ae195c1e18775065a077c286868d0aed143634685070cee01bc456859f0c5a143438e87eb0e2e193238ec6750cde1f9c3f182751b9a1c2c6e287370f6e1422326c5070cee01bc456859f0cea19bc3f387e30ffe1fac3cc87371b8a1c248d784831b6210dc616450d8d1a141c33b806f115a167c33a866f0fce1f8c6e6850d0dce1c5c39b85970c9a3712286c5070cee01bc456859f0cea19bc3f387e30e3214243db8dc50a1a1c22316c68d0a0e19dc03788ad0b3e19d433787e70fc618b440382750e161ba630f87370eaa38fa316c59f0fca1dd418c862d0dce1c5c3be462d8b3e1c6430fc7950a111436241887c8a0b19dc3378b3f080d0e4e34992ae82671a3403185070cee01bc45686750cde1f9c3f1853d0a7615b43b7858d0a7e0bdc1c99205092a141413a80d10e1604cc007450580de19dc33a84950932481426283c30cae0f5c0ef868d0fca0f2c144924d0a0a14346e08419113e240c47687a30b3e1c64316881c8a1b0f2c03786770cea12549269205098a1f943f18419113e240c476850d0dd21c8438f873b1b02187c3ca8bb68c3f1e5c52f8183158d143628685778eaa38d2286c59f0f3a1812282c28f0d1a) (ReplayFast.packedGroup 6 0x4cc03684110b1a195c1eb83c303c619a411684f707c2197c1ea8a6f001e02442fa81bb05aa03ec13b84d506020c142828bac87a30f84332865f0cae0f441e5856b062e14ec42882f484ef0f541e582a31c2e09dc68a43f78d0219f415143b18762373a039d15710b901b6039806d109636d208dc02f001d01ce036822d0cd2195c1fb86dd0da61b7c27b87e70cbe195c4258dc91b82373c6e28db90e6e1334039811b06ca17d462f43f7a3520fda03dc08d00f50fde036884b07ee373a21fc09106ca0a321fbc06d07631d546e6438d87be125c0cf80de865f010c197430788f2133467e4213a5e6105a0fed175090102fe3f9800080df0aec01f823e80db01bc03691ab1c0101b603780bf0ce208b403187e507aa0f441e583c30ee61dc418c856d2356392471c83b1122a2174183809500da0bd414582f904220a3c6d5824503f901b6183809500de02fc33891ab0fca018c3b9822d1c92087c71c86730fce0bb41098477098a13542498d1500da22b42cf8e4b0e2e14243ad876117a9084e183809500de02fc33891ab0fca018c3b88773063215b41168e49026616346b3821f1c7219cc334866507aa0f441e583c3054a0e3415582890832345445088a3115a23bc466883310da050c1138161048a09246d58cdd0d0e084c01a846901090c1e10f80bf00de19c48d5822d1c9204cc71c86730cd2199432f865709ee385c9618477054a0aac68a808d115a0a34183836508d20fd42fa853a82671f9403187710ee6199432b914c80df04cc0378576876322744348419071a08a2037c7e5017e018c3b987710ada0c6403780950ce619c410f84d307620fdc20c841709aa10dc3aa8d111bc622b434186e887ef228c466886d044e1d54120917f09961ba21d8c7e500c61dc42b68773063219a4332843308d203b4343875522fd0e4e97a8414840f00941f5406f826602fc3f280630ee215b43b98319045a19c410f806f01220d9414682f5054a081c23b8229076221b446688a3082e10cc26b87eb0d4a2cda037c665017e1f9403187710cae1dcc19685950ada08b433484f70f2619cc10f865f0bea14ec03783f708f20ec41c984cd19fa0234456859f0e2e187a1c9c65f0cae17d43f28e0f0676343404688ad08de2074351839287ef087c20c889d1146245446688b110da20f41838241040e091e113831905e505361ef814c817f08b403187e70fca1f8c33486650cae1dcc3b8832d0b2a0f8433d86dd0da61b7c27b80bf1c2e392471c8e4325861cdc6328c670eb6392a05fc0bf026501ce03987e70fc6128205fc7e500c61dcc18c832d0ee215b433286570b2a0f8433d80bf01220d9417a83f70cd208b436f84f70da6091c1d88e2f08ee141c8f742478fca018c3b98319065a1dc42b686650cae16541f0867b017e02441b282f507ee1b7c334822d09ee111c3f280630ee215b43b98319048d0fde36f8669045a195c27b86d3043e199432f8df91c62383c12384791a1a22b421f8035001e0fdc25f8029005636942348ddf048a10dc5a0443f9c6237e4334866508e233542cc844101d9091e3f387e50832228c466886d044e135c12084c9181102fe334822d0cae018c33287e50ee21dcc196859507c219ec36f84f70da61b743f3865f0bea134c05f8df31aea37ac21f85cd18be091c1c6827f176902fe32b866909ee111c23b80bf23de38bc283c7b71c69111e2668446817f197c32b85f50fce11dc8f780bf0e321e5c62f44d3845a4aba250cc090f32319a21ec08d01bd08b603187e70db21cac16186690e52195c27c843d094202541eb83c30bd20d9417b832d0459128621e80630fca199432b8365229e0bda23bc0630fca1dcc3b883190ada144221ec0630fce1b64394872b05860a942628bf70fca1dcc3b88319065a15b421e8cf11b6a351c6b684190382485a21ec51119f235d46a681c1059b482c1144233919a207a106c0630fce1f94334866507aa0f44134846b0d91082e01391b2840f0f541e8820d04d501be334866507ea11a2036c6690cca0fc42344063859a01bc33b83d507a20f2c0318691046608c400782f304161e141394063859a01bc33b83d507a2018c34785c080c71a340378063015a1a4c1e183d5058e19d433b86570cd213fc036847909262cf423b828d06ca128416683d109a609ac21e862c80db11dc03180ad00de19d434983c307aa0b1c14486570cd213fc3468063015a1a4c1e183d5058e0b34037867707a209ac1388205040e2e3c0078e3500da165a23bc3d700c602b403786750d260f0c1ea82c7051a0d9494d8289059a1f943f183d108ee02cc05a838d167a260c4c0868d04d60814722876712e511de1eb8063015a01bc33a869307860f54163828d06ca4a6c14486570cd213fc16686770fce1f941e8868d04d609c410380fb001e11dc03685071b820aac71845078a0e02bc4d686a1137d141e57a86a115d1141657d80af138511de57b80af138110fe6fc87371be90b3634d82cc872f00e48e142cd80c602b41e183d5059a1a4c16343078fce141418386a70d4630a2183c7e70fca31943528c2a859b1a6433a91ab059a01bc14683650d261a3432b866900c602b427f83d725360e5c3f2843f0a0e38c42868d81066607041838d56887f195c3348063015a13fc1eb929b00de19dc332846908e21744015800f08ee))) (q (ReplayFast.packedGroup 6 0x2696023842e933f00bc203440980521022067c03b019d2676122822493370ca40ab4997860608024c1c02515a92606262851092e70c644a2c2f905e5250e366867a92331b4c33d41d58da61dfa031c063123207524a0c1c1017924fe96e83e8927b09048c641d5927a018c3ac81d51c4524f68d58e4a92331d548d5891892770914113492585560892491c03b085d246e01d807892331d5c0ea8e2a841f083c17a491581220dac146491381aa13f2486c7f5044d1fbe26687ee92172294484c01309f5241e20a89038b32229247ecb870f2a2e2247dc01f11f310dc1f487cfa5e610523bfc6850cf5193636687288c3f1b4424941e985ae14541bc860903d2247c47f862d0c9a187c32b877f0f9e0ee247bc2dd01f523be004800501f603e41738084837306e49498385025d23b632d86530b6a16bc94748eb86fe4a4a472c60b0be9238e047800e91bb00c420348db808e08fa46cc3a903c123562d885a90851234e6798cf50cd923462f5846e919f187420a48cd88661b12465c4cd08f923266ab8d5507b1167e2cf88b8918f126c1f6847f118b14fc2de846e918706bc460c0ab117b14e43f848bb86220bd245bc56d115b14fc23c48ab8d1619ea454c5eb088d1f5614787d4914f02fc2a8818a91470e0c16c83d8913b1a5421648978f661eb43078848912335f46bd83d8911f14843a945418a823d5a446c30d0f91222e2da817891130b9424a48878a46020a442c319044d220e21c8e749103491c334487f868e09c243ec523050121ee011854b22b521e6337842c90e7011c0208ef4900f118c403486f8b16132c217851910dd21c600c87f090df10bc223845710451e0e3f8881f11661e0a434c4df101921568b281fe90a30c640a1484d8f661eac1c083ca909717ec1f64849870e0f2a3a7c4cf0e9e105241fc2a5045120f633f8451080d20de29f88358fc60fb2419c55908dd1e0e2198782905f16f4416c56d088d209e2198406904717542ef866c903f1f8c1f4481d802a02fa40bc5970155205639b86a89027167c44c480f8056114c938480d889a10b2405c68f08a210b23d1c2430f45201e01584a08fff145c20347ed8d1e1fb23fcc01723ad1fce2de84808fdb114421747eb87b619fc33d47e982da1f9e01380848fcb45c423e47e3a2de00023ecc01b23ad1f5e22084168fab090410c47d3888a39c23e8c4cf22ee11f20a1c163002a050c8f880be8f9b22e423e47cb802a13ea3e4c35d05e91f1e343877c862b0c5410e47c5874e078a3e0c01523ad1efe07180a88f071e0c21647bd849a1e8e00b81fe8e3b0d4c38e479d854a1cd4396479181c6004c3f8853901511e2646b892a8f0f1a1c20547858d0e00c42054783898a11f23c0c36905e91df6018821c8ea3022c8b4474f88fa1d362198499080d1d2e0f69157082d1cf6229873b8076020239cc49f08f91c7617c82f48e33133c20c438d8e26141a0f5c093071901a61ed806880d707ac03546e993c249ea321c0930c85053e015814e819f00ac06740c383d6030a0a8c7dd02a10b263ef82c88dcf1f9495346c9868e48aa353c7df0f111a963ef87868d471f6c3ea46698fb61f5a332c7db0fa1197e3ed87d28caf1f8439e416b83d605aa0b3c1eb02cd05960f5816482d307ac0b4464f8fba1ef2326c7dd0f8118b63ee87be8c3f1f8439c45d191b222aa27dc88109f5173e44088348b832204417459f9102205a2ccc881101d165e46688148aef233440645719216229a2a8c8ef109114f6477882c8a77240c47245399206204a29bc91511b9143648a880a8a13236c327450791aa193a282c8d30c9d1406467864e8773222c1dc40018fd2000227dc7f9000107b63f6800081df07b407741d783ce075a0dec633037906463f18190850307d4140419783ea065a1d7c031075d051e1ed814680cb00a4032411d87b6047226bc7e125d1134e1ed85708997011495944c987b649fa0cdc1ef033512861ed923881ff07d407f40f983ea03e2203c3db080d03ee0fa80fa837307c40dc41b783e206da249c3df0925078e0f781e283bf07bc0ef44978fce1d4224ac7e70e9d12463f3874c891f1f9c3a5440587b61012205c3db081511e61f0853888ef0f8429b440387b6100a217c3dd085d10ae1ee842a885b0f74216446f87c214ea223c3e10a7910461ef848e87af0f7c24b417d83e605f20bbc1f302ed05e60f9817887ab0f7c24843d187be12521e5c7e30f990f0e3f2879083c307bc0f043b18fc61f2a19dc7e30f910cce3f187c686371f8c3e2414987b60522033c1f300cd0c1e1c4924c860b02549024301806e2fe216ac90b10e509de1dc864f24be2232116c883077108361dc888f111906ee0ec92c08267022c2a8406d8a02195427d4063a3560c6c425806d026606ec03183e10dbe19ec33f867d0d020254334865f07aa0f2c15184c30512124c15284c508ee0ec20ddc84b0fca018c3b9831900da10442b687e7037619c436086c30866090407683b0837704cc0318669045a195c27b87e50ee60c6403684110b1a15b41f083d70cbe0f541e1867b0d0219f433f84b9041a0f4401381f9058e078c0dd8009051a0d9413b830708320ccc45188cd10da208c8d68d47038235b213bc65f0cae17d4099806d082216341eb83c303c619a411684f71c1e34346af8d89067611e40e08af28377) (q (ReplayFast.packedGroup 6 0x134a491c45312452d9e00c8b6698e713448f34c7191721202637c365117531b629f813098d70d944e04c698c1a0ebc28f8bb698cf00a40fc4c658bd2111a631c2bf05620f62630c2f518bf0cfc17b41938ca6195494f819308552e6636986851731317636d884c94df133453791469627145c5648447162611ba62dc5530941316636b83d6875f0f6c1d74c5786c6315619382f698a714f44304c518c3e18cc1e84c4f8d1a1faa626c04101ad292e149880293ef07c40f989f7020e292a625c7591bfd31262f68c478eb23792622c087010200a41354c438ada05624cdc1ef03e6010c4cd4c41886609043634c3f8cd619843f5867b0cfa130a61ec1f503de479261dc9ef02722ac261cccc70882386261bc66703ea19ac0f9807f010e00ac2344c3583ea07bc619c04109d2035a618c03b0cce07d433581f308d2307c0434c2f88660202616cd8f0eaa362a615d1df03fd30a61218982984f35cc21c8cb0984b162423c4c23995e090c6a041b583de07cc0da4c219c2a1d5470848d38cce1964335866111a6150c67f493f804a24fa60fc3cf07a609cc01c826a983b20043fb4c1b8932207a60ad2450d45304e1bc864e98230f3c1e492d0981f0a3c1014c0d815e33aa605c50d03d930262228437197d2dc61ae87ac818b14740624a8d868e0cfc11e407d862201f212fc6750cde097c1ec829916e20a2a06ec60b0c622a3206dc0db00120372602c1a30c2205ea600c459007610b25ffc07f010a149c1404bfb92fa04dc4ab4bf985e62fde1bd82f697eb19f44554bf1899e18925f7c08500fe16ac293866c97db13548d24be986820b6c115827097cf00dc0af4be597ce0bdc0f0d219074607842c38be497cf0e9c0aa81e117cb18d42234be38b6216a42174be18ef21dcc2bf83c285430a8414f83d897bf0e1c0c84bdb811e13a42494bd98d3a011c58d929f0b5611ca5ebc69b0cf52f5636b84ef09252f4e404805e8b83170444c48f18c6613fa119c23311e12f4614d86850e192f36340868d245d031616e80c501f52f2614d84c2978b19442614bc38b6e16cc1d74bbf8dbe0e941cf89be977b00c434380950dbe2e4410e821905160dec5cd4787812a1b7c3c38b7297771ca45dcc73305be1d4a5dbc6310cda16ac2d483ae976b03f431b83af0b5219b23c3c0310d0e1e1c1e888dd0b6218cc30585190cd92ece36f8b73060a10b494f8b5b8c622d6a5d8c52301fd2ebe24e83e897530a6c3428710974f0a941444b998012000c1458289043208745c8837b17312e8e36c8288973b12743f283ec97371b7c4e0828917330e8416d83d88c37186c0bd4b978c2e05ea5c8c21d068e08625c7c02904be086a5c6c44507d12c6e0238b1a9717038c02f4b898a4a125a162c03f0d2e0b1411f4b878c2619b25c2c2550d220864001823c96ff011c94f4b73812a124a5b8c37b04392dbe20482530cde08f2260c51709f912f6260865d09792db63b987790b5a0f0a2ccc59911312dae2c4877896d312c41514b6788720fa246dc69d11b52d960b1806096c718cc5b0c637088d2d7e2f3844686fb0a341be828896bb14a417580fa96b716ac0d04b5989a212025aac69d008e2d525abc34507850d7e14e835f05152d5611d8b5105192d4e257844f0cd92d46144839f06822d025a6c28d16820a220aac3a702aa2d0e31c81e29037120440d80bc93831b7c4e04b4185c20df41ec4b3f8a960faa595c03f16552cf66a08caf166707d40f9803916652ce66b581af1a3d2cce0148b32966f06bc6554b3583de07c41b281a29667094c03f4b3183ea07bc5954b2f805a07c40f9921c965b0d9c2f94b2b85760352594c54307d92c9e0f781f322ae452420c8227027604f44ef4b25805e04aa591c1f103e604aa590c2ed03451866385870d070e186419d4b1f8a361c9c16f8496963b47a446f4b1b8d3a10b258cc521092d2c5e01386830ab6134c938847908de118431881a08b9f051420c85cf11492c4e2d48b118c6e19b2587c6930ee12c362f383d096030e8c31a819f03bd280e07f80f905ba280a57dc08f0db60f4257ac58d08f1293e1a78dac931f1b7c146828906fa0b8c151461f8962187a4b2c965013a028c4c74965949e027c4b24af185d603fa391c6f10e461252574c639033516ee2dd83c2947f27ac5948107147d2b9e2f3846e95ab1a2c39f872c95931834309846e958f1cfc38648a38d9e48b2031c063114521be031886e9047018c41141a180c6068207ec06301f92b1603192668d93018c364466d80c619b21ecc06307b1123e24b848f05be2ae614b8288956b1f8c1f544138ada104a556c499098a124a533ca1d161128065e68a01020e299a53fc18314fd0d56012835507d51f5635487d50dd92aae27483d6954f18bc1ce9294954b18bc1ce827693b728cc09b89da95472a2c577818118052a662f581a49523288c55c818515692a3629a85f0950f1b741b5828a950300c410c4a6f8b9a07f252fc241044928f63d18a1f802e459248ac6dd1229287660d81811541286e04881aa943315942024a0d81220d941454a0ba30e218a4cbc021132d280e046828893c300941f449cb804a10cc1f548458382063c42281449393090c0764233846602f24e3c09507a1271604985e907a1270e3cb8ae69383025414549bf812a0a324d8c737099a30a24d3c56d082d) (ReplayFast.packedGroup 6 0x25d433583d30a2a144c5708ad7066b1ae43a942d5836607bc0f881c5145218040fa897513aa079433583d311ae142448f887710820b545708753197a1ae45578ad70672244216ac1b303de07c40e28a290c0207d44ba89d508da199c1e783c90cd6198439a82d705aa0f2c1e189e30d3e1a340a886e30dca2b6454883b915ba1924565833512224b6456b4649879219ac33083d30546130c340820507de1b121dcc1ef03ea25d41e483d30ed62b2c15181f7040a2abc029833904a10b560f781f114520f243308c1303970f2c57241c5879219841e582d503ea07c40d9818312c6072c53d851505ae07bc06587db038a188c4ea846d03ca278c3d785ff1c82391c37286e30e6e29345398e37077229fc19e85a704ee235c3dd890f0d4d0ee60fa81f112c6336466d805500a629c435f8a4085ab07d40f881b30306258c0e58a7b0a2a0b5c0f780cb0fb6071431189d508da199c1e781e50792198438a8669125224ac389819d0d3e08b41d889e30bfe235c2d383c314fd08b636a87b2839707bc0f880cb0fb607140fa81b30306258c31189d508da19ac1e981f3092a1d4c38a869f0c5619a44f187af124e24ac49685ff1c82496c0e58a7f197a1ae46688a40839707d40f8896303ca0cf42d386a711ae1eec285820d14ea0b2c3938a56838b07c40f78ab2836707bc0f8822d15be2acc0f8822d14f207bc56f866b07a606cc60b84950c5628741bc86090e2a07cc50382d51832169c19e864903ea26a423681e5019618bc334892b125a235c106850b0596301c3938b92836707cc1168a0705aa306432481f114f207d44d481ef15be07941e4866100d622220b3c1b304ed01ae16b85a7067a0de403581cb038a0ee408c816680d70de4304851505ae169c19e8277038606bc03542d58c9208b40f98a0703e229e40fa89a903de2b7c236866703ca0f2433082d506722cec65e8c17019614541e58a4f143a2ff430485a5154d192611681ef15be07c41e486610fba222216ac22d15862a8432481f3140e07c453c81f5135207bc56f846d0cce0f3c0f283c90cc20f4c1dc92790fee197c21082d517fa1ed459d805307960f0c50e869f0d7218240a88251182e07dc37282a316f11ed61168ac3154219243da4ac383de2b7c0f88ab3873a032a550c1f1045a29e40f78adf079219841bc8889879628723dac1f3140e07c453c81f51352199c0f283b90cbe293c5fe465f82321694488464983ea26a416982d7167632f460b422d88da07d40f781e503e2330432f818106de25fc116863f0c9216942d38aeb160e0eb406587230f12083416982d715662a7c58247898cce07bc19c8a4f15651c8e49686a2875b07bc0f88722845b07bc32f818103e208b455980cb19820ce40fa81ef030225fc1b781e50fb60e440d787b4845b07bc32f818103ea25fc660846d03ca07c41e48661111208b41d68331067a2b4c5838cbd160a1454065876d1606189c351892b11ae0f2c662422d83de07c411687238722032a315c3c90cc20f2a1abc6dd0f6108b632f8181111207d40f7897f08da07940f883c90cd619841e9822d059e0b2c16b8a9115862c143918495153e1c543938aeb15e6032c3d985130c560ec43348cc50f1108b632f818103ca22241b7822d23f6197c1b7846d06ad2a7e33583d30d7a1d4a488c055120b06bc0b5488983de1f843ef8b05197a2c1a32fc1f10792198432f83cb15411ed602982d3183a05aa32fc1ef03e228d41c78cc10f6a0dc466a8a9f067a169c3d787dd03e207d44b6846d03de07943358cdd0d3e1a944828911248a083416782d714a62a7444487150cbd33762368e410fba07c40fa896d03de079433583d30ea638dc54e873705ae0834496865f8cbe032a66ac7b51982199c1e787af078611b472081f103ea25b40f78cd5153a1b8c3728aa314a6336466d805500a62a1435f8a4699b319ac3308cd908c6130a66cc1f507920f4c0f9808704c60a8a66ac1f103ea25b40f98cbd0d72291c668c08700a6336a666c6d50f6129fe0f781f115c6060c53e49e383de07c453f49d583de07c40f989d50306278a0b3c1af02cd332654f8181160d33160c08609161133060f781f103e627a40c089dc997b19ac1e986bb0ea511b60f781f1019619841e48793076232e4656846c997307bc0f887a50f32299a656c1ef03e21e5c53fca7f15c90d8e1e483d305450b166bb849f1b050ad619582f306561b5465686970ee6480c1a58cb919661eac1b182c50c620d2c2d68697047a08e4001800b008e010c15a867b0b2a0f6429a83c316461a0418b4cb98d2e1b54195920319660d8c65687730b5a0f0c162823d0472002c15a88a307b2198442442c58d2e0cac3b992030b5a0f0c36a8cb306c632b416286b50dce095c33d92bd07b24a0c1ef83dd0cd613e2659c32b05ed32b61ae8b71070e0bc2654c02302160fb2652c5bd07ad328e16c82a299430c5c178435b86b60bd264fc4730a4a147c3874c978692047c2da817c992b000440880a484770aec11d4c938db21cb2648c61125252dce36f8b72991f0d2c1e140ff85c603fa646c4b107a1322e36c82c30519322695c8b5b1139206e26882ab1035321e2178519253d32160e0813e99071b3c3d94c8187a2145c1eb4c7f86760e0463ec30d05e931ee015840498f314dc42e4c778a36125a63ac6870ab6)))) (q (q (ReplayFast.packedGroup 6 0x61c51c40e98cce0f3c0f880e90dce29f2074c06b0396199c1e781ef03e2061c3738a3880d7072c33383cf03ea07c40358a7912da059c16982d7148e190407486e708d903a60ce806b02ce072c0f88a7903ea25b416b864101d20b3c52986fb0de20edc0f78a3503e6277449b85a706de05a409b813914da182454d436f80d6059c324850b03e207d44b682cf14a606740e58a7905ae19043808a8b0c0e0ecc370883908420eb43164331838207240e9816881d307c40fa80e912d906ce238827104e61a743bf41678cd206cc0f8806b14f2072c0f78a35071e07d44b6850b02ce18f4303860315462a4c1d680cb0f5e0cc41b780ef182a20821b7c1f303e227740fa896d00aa0134542881f07de3792198c1f100d607bc51a81f512da02bc52e80ad0396032c0b383ad0c7a29e428583710fba0e3c0f989dd126e067433383cf03ca0f4c1e086a3125a083419c8331067a291c536846d04560f0c19a82c682cf07c40358a790a1607bc0e5816706dd0eb60f781f10396142c035816714f10dbe0f8806b14f20dc40f78a35071e072c0ce86e10c5a245c92280cb0c5e1a8a0d9c1f100d629e40f78a35071e07cc4ee81f512da072c0ce86e10cce079432586450a1e145455186410e021bf42858a55036618b4490820d06720cc419e8a4714da11b435d8b568367072c0f781f102cf1e64065406b839601ac1b781b3075a059a0d9c1f503de072c035818112fe06743f087dd0c822c2437e81b286df07d40f781cb00d606044bf82d70c8206740f882cf15221c040d9416783de072c035818106de33040f281f1079219840b3863f0b4e16942368aeb0f12032c10687230f260cec65c416783de072c03581811982067437081f102ce0cc419e8ad308da032c334850b198a32e40a88917248a1a8c313876d160519a60ce83c90cc21996641833a83670274577416783ca01ac1b78665041a24840fa81ef039606044bf819d0dc207c40b3863d013602745488aa30e0e142c0d9862c8ccb07d40f781cb00d606044bf819d03e2143c28a8aa30c82197e380809b152118ae34688a28c131dbc33d406b83ea26a4035809b16f101ae0fa89a9033a01ac16b860880d7199428581f5135206740358609982e1c0432f406b8c121f740fa89a903e6281c0f78adf039606743708667079e07940f8806b0a2a11b41e18ac30d3e135c48087130c562cec5278bfd0196169431785068ccb07d44d4819d0e0e197e04e8c0281cf0b5c28a80e68c9307c40fa896d14f2072c0ce82cf05ae294c37f8640871b14541c684d68c8307bc0f88a9d03022c12315c339036208322d0c6cd241911b60e5846d1831142e0e581ef03e2299a282c3910d4514061e983c105160a1c04682c689730a6c1434485a34620ac000446d83de07c46644425839607bc0f88bdd15a2060c53443b988d202021d8c2a501b50e6e34587ea8397067464181ca86f307d40f78af3137a02bc5d243578d9a1cfc345872a866b1b345fa42cb89de31620e5c1ef03e2069c61641c5a32611f20cec1f10cc207bc0d3819d07920f2c6c583570eaa363a0d9c1b30f3e1e6458541b393862b7a0cec667079e07d40f781e503e20f2433081f308da06cc0e28187030a27344ad81cb146e1f8416b851505960cd438a80cb045a0e441d88669147624a492285ff0e2614040ce85a70d3e0f0c51c4335866a19d40f881b3038a061c0f78185039628dc23683c90cc20f2c3d88e411c8e1cdc3468e36866b0b2c0f881b3038a061c0fa81ef030a256c0e58a370a2a1f8449881f3139a11b41e4866b0cc20f2c51d85ff01961ebc1c88e411c8e1b8c38b8737145a28bc71b82d50b4216942d38a31145628e41f786b30972121433d42d583ca4a52165c1b303d307c40f7865e839706cc0f781f10cbe06cc0e28187030a07a40e581ef03e219ac1e984950ea618ac51d83710bfe1f7434f81f512b607cc4e6846d03ca235c2848505123e21dc42085710c9e0b2c515805508960f8c16a8a39197a021c6668cda85ab07bc0f981f1139a199c330833d0eca05ac5f98a30859707a40f781f10cd60f4c3a9862b14761a7c0fa895b03e627341e783c9066a2a7c51c8a21067a1d9c02982d3084a289c0b581f702020c5a0f4c1ef03e607c44e685a50b4e28ac19a8a38839707140f781b3030e06140f8866b07a612543158a3b06e21f7438a81f512b607cc4e6846d03ca19042858513145e28ac39383350196289451c839105960cf444041c5836611b40fa81ef03ca07c41e4866b0cc20f4c4ea81c5145225d40e582d514fe0cf40f486410a2a142c5708adb092a1c9c1e5871501962aec4f1839b05960de444041e98366275416a8a7f0b4e0cf40e581ef03e20714514860103ea25d40f280cb0c42142442081e912220ee456b8053153e2aba0f4c1b313aa0b5453f85a703ca07bc0f881c5145218040e580cb0c42235c487892b067a11b435281e90e2a19920f4c1ef03ea07144ba81b313aa07c451482d514fe169c0e5860103ca032c3108ae111ae11b41e48661079607bc0f880cb13c61ebc0f487371c8d0ee6420890485ab072c0f781c5036607c41dc864905aa197e31080ca839707bc0e283c90cc21f740e5464983de07140d989d50b42169456e8ad703de07d44ba81f1145219ac330809d25b22b6219ac66b07a60cd21dcc1ef03ea) (q (ReplayFast.packedGroup 6 0x2e62224c08f186510963668ad486bf1b741af44218db62c321dbc03916dd0eb63408b84873302345984395811a2caa1c8c36514350e361f08642829f00ec0a743778dbe271a1bac5b3191d0dc60468c8a836b01140da436f811e30d21b6c68f18010d4634e89a48673024459a433186a216ea180c3db17850bfe2948af085af024454342d58dbe26fa169c68711b9048e30b8122859f1b4c14d8217043a0014014828917d20bca164c019088a0faa128c219000a0a2a127c34d02f108c628e80fa841b0f7491a41e98e7e1b0a0e5c43713c1070e1bd83168367197433185191431067626a82ab0a21061e1ac8c62830b17e432885f682d700240b6830115d2055a0b3c85710d5059619682f282a3183c19d41198cea19bc25584070a32124a077c3cb11460cea074c3cf07a61abc118827081cf1a645bf40cb8f6e3592035c1ef03e2072c06580e7039601ac074818503de07cc0f88187139a0cf42d381f512b61f7c0ce86e103ca1e94310839101de28ec2ff83710c5a247c49088d7041a143c28a82cf145a28dc3808a9081df03a41c8806b0c421e9407381cb030a07bc0f981f1030e273419e81f512b61f7c0ce81e501de17f451686fd0e0e28dc54882d706da49ba077c19d039601ac0748185030e03bc1c886210f4a039c0f781f303e227342d387df05a903be0f881f503de256c2878515145a1bf451b40e981ce072c03589d5067a169c3ef819d03ea07940f881190c46060c4b180e914f60b5c28a80ef149a05440b285ff0bfa278c3838a7282a307c403581cb0232060c0778a4d03ea258c0748a7b1266188c07389d50b4e1f7c0ce86e10cce0f3c0f2866b07a6012c0298055148229c40a889e30dea1c1c53985fd071a1a7c0d9415180d6072c08c818303e227540fa896300a6290402580ef149a03a453d851505ae188c073833d0b4e1f7c0ce86e1079e07941e985ff071a14240b5869f041a09cc1ba820514c103be0ce81cb00d603bc2ff89e30232060c0f885fd14e61bcc1e486610f660cea077c1f503e201ac0e581190306258c0748a7b0a2a0b5c499862301ce275419e85a70fbe06743708667079e07941e4866b0cc20f4c0b3838d0a12290434f86a1105229c40a889e306761b3c077804b036503be19880ee82d7039c0e5806b13aa169c0fa81f10232060c4b180e914f614543ef862303ca1424414819d0dc20e3434f833d02ce290416b81c707320e540778a57084a012c5f4415181ce169c0f287df067a072c0f781f106ee2a9406540e983e201ac0e581190306188c07389d50b4e1f7c0ce81ef03ca07a40e18a4101d2142446b8841123e05ac526825114e61bf40a8824f13c505ae0f481f503e2258c4ea833d0b4e1b841e783c907a61bfc4f182c914c2081418b810102d6012c02a82730d7a29c2128c1f503e2027c4b1415183d21b840f887010dfa295431689e281d301ac0e58119030607c40fa896301ce275419e87df033a07bc2878a730e02293416780cb073a03a40a841c3833a072c035818303d207d40f889630c46039c4ea833d0b4e1f7c0f781e502ce143c53986fd13c6070c127c7970195070e0c181f103ea258c0f289d50c4607a40b3850f14e61bf44f1870114aa014c16986e102a218b40e1891d100205a20f4c1f10bfe17f44f186fd14e5059e02982d302cb0cc4284882901dd05460fa81f112c61b840f286450a1e29cc38086fd14aa278c10689210c5904660e5819d03ea07bc0f8897514520464287851515b2197c5704119839601ac0f781f1019603a43108a290c02039c4ea85a70fbe067437081e50792198446b891f02a219944f140e9879219843c9833b1959039e0e5806b01ce06140f7818303ea25d45718939033a199c1e781f107861a3404d809d15222b6437b8c3e81cf01ac0e5819d0dc2199c1e781f503e2059c1e180e903d227544b180e7023214542898a7b0d7229c208cc1f503e2258c520805305a6093c07740e783ea07c44b18a4100a60b4c19c81ef14520f3c33383c30d3e1b840f283c9015a070405780b1038e295c53a836f14f61f8426b80e711fe240408c8ddd02ca094408081f705fe0c5c530436f8d1a19640fa866b07a60f040f986b90e7e021c16384ff195e164c4d2424f83ea07c44b18a4100a60b4c19c81ef1452188c1e7866707861a7c0f2866103e620942548829100215c447f865714f61ae40438a7119321694225850902d60f8c2fd81010ad629da0f4c3cf0cce01ac1e1869f039606740fa81ef03e20f240f9818712b627340f48a2106720b4c029836f146e1ae439f80871456334c66b85a50a260eb443b8251049e07dc1d980ef104a20040b5810106060c5c51343b3843e07bc0f883d3078202b415582c714490eb60f881f503de256c28981f3139a169432c866b095217440778449015a103426a84ff145d0dbe0f781f1039601ac0c381f512b6067437084d711ea491406587a50a0903a60e5806b02ce0f3c33383c30d3e067437080e9149e0dbc0fa81ef03ca07c44ea8963145229ec53886230fc2145426b85a500aa23fc2e888d7089617f42fd838f803e20d21b7c3cf0cce01ac1e1869f0396067437081f503de07940f881f3030e256c4e68a3714561f8428a84d70b4a015447f87130ba2112c00f84fb113207a428385fd109507a603581e90395059e0f781f114fe) (ReplayFast.packedGroup 6 0x2de60e082ab124d2dbe21b824501d92d8e120822696a714845a94b558d8e2d4e174849496a30be40894b3b803e13ea59ac31915e107f62e484cd03f92376431886d11b92cc6346814c9657475446e4b1d89a220a2589d18303d92c462e48480961b1cfc3624b0b8a7e468a466c24111992a760118a9c8e3f1cd438f4b098fea46b2583d14923592c160e0818e94f71a6453d4b038b9242ba0ffd2d503fd14ee29d81fe95e720e48fc828f054a258a46ec24511b92bc60e08aeb95d602fa2fdc42d0bf64a7a53ac1c114ea02fa577c01f23ad2bae8f8814495d31b6c1eb431585320c52572c65d0caa147c2f983d48fab1cdc3ea459980461662571c7591fc517ee1b784e90bf62f6a570c7590eae3e2a49bc01f126d2b7e36e828c95bb1d648434adb8b9a11fa56cc64108ed191636b864495af1b7485747dd8fba3df23dfc7bf22552b567e187551f81297e52f821895a7442c3aa910895a312645b94acb8a862b0e2e491729577150c2e4849b22e51f2e2a182c90f962262559c245150d2abe15580bc954f0064552c445103d2a8e219853f07d52a8604e8a6291b70a9418c88da953f0094181854b0b8312742e04a9d888a2d9254dcf210cfa3c723f2c7e513c12a4e24c89e095230a3c04d8289054a02da545c35300ed2a1e3fa892489e713cc270866c950b163c279929e94ff183c2f84a7d8eae40c253dc58f09e24a7a2f6c5ed07a129e6313918c90270a4c01184a7035e204c1f64a7787161eb2119c2ab046649d253ac551031d29ce1eb8a73092510f6580843c94e7120c58d8b5b01cd29c62bf842e94db0a4c3c84a698882058c124806094cf09241124a618b92461252ec49f0c0d295e42b8fd894ab212c8334a538046152c41a459f893e45842cf847e949f133c8f34a4d8eae4062523c757205529063bc8b570ee128ee1d181de90ab091442a41fd83fa1e7a51cc4cf22f1059e39b8166946f15b438c48ff91fe19fc341912e943b2874342867d20f528a67d186811f89289e7f08681205528967e4867d1f892886861867d217928768408681225d286e7c1867d1efd2866887867d22251f3627d84cf0f99281e45c88ca8b83468c2e083ec9407165c43149e3886e207a4eed0810d064152409c8130155235e01088d693ab449434190da8dd71d8437549c78c76077a4e1c29322c526fe86d867f223d26a6815867d2061269688f867d2249263e2538293015523062538293118125fe7d986871f4525d67f08687200125b600e801b1e7d258e1228c2b133924e61818484926f129c41a4933852645621c4c1b706fe0e24145493185ce08c2496c01f00363d920cbc07f032e02120f5c371058613bc0f5492b894e10c2494d1cd0171249e90b8414924313541558088923f0a94112491d8eaa3df248bc1c11f3924462f683d68f9f10e43e7490f886e229444c81cb882a2ab40e5490789aa1892482c77b0d55240627782c30e6523fe871867d21bd23d6122867110c621b446ec1ff0c4e267246bc30322c522fe18c85ce91133ecc33f8fc485773d8c33f8f7e84772e9c05d407b8ce219bc5dd406f8ce219bc15d806f04762d4403d47cf8f9e2d9a440c7572091205620a8b1d102914ee29d86ec8e5314ac394487798a6265a437d0fb0cfa43fa435c75720c5217e00a8439167d215e3ab8fe090971d5c8364841887210523d2c441120e1e9241cc367051520a62e491e6849f093c04148258ae61d2a0bac17500fd208687b875521e91bce12687a50de6265a3fbc4370f9e072a3f0c4390725059e38f816713391f7e3aa90da8fbb1d547bd47bf8eaa44a23ddc2dd07b11ed6195806e8b33058c22282c90b3201823d8c6710cde2ee425447a5804211041268b648f3f15cc20c47978fc60b223c4c3a903bd14ce2e488bf0a651ca677587571dc916e677a87571df905d60ba81790b72020a393c5a90ac51c8e328865b0b291c5e1ec92830cce1652389c63311c91bfe12282431ca91bf6338836105ee0e9414646f987ae124c318860d0be51bde1a485af24351bd62d4856a8de715dc43146f1892618cc2f946e7865608e2372c65d09fd1b8e10186ef0a7714ec42f46c3862e0d9c62f46bf874a018a35dc439103d1ae61cf83d88d6319bc35843818f4e0e02358c57917c611e21c0c38106751abe1eb8c8116211a9e32886530ad51a9632e86630ad51a8e338866f0e521be43d546a19da23b5c2668ece8cd30d0c0bc465788f2195c22346658752078a32fc1f303e204a232bc60b0ad5192e307831a8c932d8c27c464589ce0f5c64484928c870cac1794457808a115c2c0842e8c83182c30983d08c7f19c433786b10e5118f621b84168c5b0d9c17a4627851e2e9a311c5e70842188658983d68c13182c33644598076116421746078b924652300c36505e915a62c98045085d159e2b4865b0acd17fe42983ea8bfb0c643bb43558872090c1aa45fb96b60f5a2fcc129243e04c22fbc4990866207a12fc02904bd174634c8be083cf079c55345bb8d1e21ba167c685059d16961ed8c688ae302545cd451d87b62eda28ac3db1769143e2268b528a1702544c7450996aa236a0f4c68b03d106ce28b81b287671c541d9450789623142282c0130f7d135e07f8a0289731b4c25c423b807e08ea137c6d1191909b613783cd04d912a636a92bc88db117c62d444b8536))) (q (ReplayFast.packedGroup 6 0xda42f5806a96d336346f48b691bed363626784d51c19362619681569b0b0f2433087a70675260615289809af302740f781f114b602bc5174c4d8866233a604c6930e592f661ee922097931b343bf4bb583ea07bc27a8c4c86f316f45ac42d183ea07bc168837896d313342688cf6954b343c2a58cde930736ec3ab8dca927b19640f781f10cc206940d1836b0bdd1fee1e483d316d11c168ac854b0ff509e601281f503e6207c0008433233224f4043420d84f235e436f83df041a19ea13cc3e30cd619845e483c907a61c14151420d84f208341f1866b0cc22f241e783d30d1a1a64618826b186d09e61f1866b0cc22f241e483d31af20a8c38283c907a60f7c151869b123108366bc86df07be0f8c335866117920a3c24c81f503de0f241e982a30e0a09e455283951b0a07d40f78395123208343488d5b1306278412688950a722f62552c01907920f4c15183df176a24643468aa51b3d2ed61478c0916622ed46df4c09888a109c4c14bb580320a3c5da4bd98a0a340a13ccd7904f2120c1f1866b0cc22f241e483d305461c146bc83df123232d436f809517b232d465b802523ae23743468cca97b300941f184990cd636246658bd91812207a6c4c6df07be1a4461f4d858f2233aa6c0ccf714ea352a6bec2f90cbd35e61f18d758cd6198425d4ab19b1e1d646bd42ad86ce01aa13cc305098a07bc0f8806b04f2069413a83e30cd619845e4828f0932199c1e781f507920f4c15187050e020ab41b7839508d609a45588c291af12ac61e983cf04d219ac1f1866708d62ac4614c68d0d892ac61e983cf04d219ac1f1866708d607bc0f88d5b1852109c4c18ab114862d1c0c18d689853367c6148dbe884f09341248d92855b0ab418284c5093235d42138d6d1af21e446758d030fee33da6bcccb519961fdc65f4d7587be24626b8c6590cd6109c34984fe855b0c141ef81ef0cb207d433580d5029a16841564d6d8cb219ac347868b09fd359e00f881e9ac71a6433d48e387be238a6afc66703e219840f985610255356e6048ccb087237c24cac995016a25da6abc5bd06a601aa2afc0d501b6010427b455d8aba157c3364b9b8d022e6a6a8c2e104e1353613186c691c700d44714d478c2615926a1c30905e533b6343803104b633b40434d3d886e4bda69dc68104ba33b269bcd2902f12fde1958bf70c8534ce34d86e686670ccc1e585d50c2a11ba697c5b308f108f611e82db047d34a62d785b508f133662da8cd89a4b45046468d218b5a323a68ccef31df613347784beb8d022faa68ac5a90c2a19b2688c3870675343601b81569a131a343634d058d0a0862680c70307951eee1d287ba99fb1a1c10c42dd85ba0a2267cc30f05e933d60468365087e0bd4031828a99e30a5412d821899db0b8c10c41a78ada11e20aac2ed088e11bc09281a70352022c0aa417b870a05ea52fc025086e233a35cc33f0d711afe0018a5e86170cfc41c86bf23f104be191830b05e504a6094924f025d33a63ab911a99cb1a3c33d4ce18cfe116c3624cdd802e090c8f140f781ee0994232808699b3047c0bc4cd78dba1eca5fac2c117e9172e2e58fe31fb2171c7eb45cba48617342e5906699ab1b7c04a8361246d3346018928a999b16142234b03960642e47f585cd21492c0e58185cb0b8e3fa2581cb031fe930b63208c2c97531b4c5d44cc9800a0a22662c0950dbe0a22660c309197b0c8c1794cb98d0a1c2a656c32d0ef12f9e57a858d065a05945f38c99992e056a634cc690309320e18f804319060bca646c32b0d361de2645ceeb1f4607047f045418a82423c84a85451e99150664585411ea5322e2a58543216d17062a585c0991313242f94c8386420d240ab4c698be618345b949c781aa271c06c4c5f85461b4c1464c5b80860ca411b4c5386ca0244142411182c600540884c51808a16040be8156972719f45c94c358e1a1c241c5819098672c3c90a9203068a19fc1e146218cea18841e84c2d8b521aba3d5c6d50f5530ae22088ce983b182c2d486310cd92d6e5ad92709833127423f4b5b88162d6c2374b87a4e2101c2d48b86982f172c53a4c018eb23ca216cc2d91801305612187a30c4e0892609c2f905120bcc1528319044502de0e080b695cb098c03e49c9887227222e0c01b0b81097e12d825e94d31464572492b802a29a23edc01f1255079e3ed81e68b7701142dd4b65802a2d920f5c6d703d5188e36d86228b4b16943c247b58d361ed218ac02d0629301e1f0922e950b0104542496d803e25b241cc6dd107107a633e81e88a0f1b44283473d80561cf22f6c0930bd92096049882488af1a3c22b44598d1e11622b4c6990ad1300e1ef804111c530060d583a9058d2ff61ef923e97eb0acc1ec4a7f94fe1eb25f9c2a515bd2f86006922e97bb214c1644a9388662a4a5e1c4c307a92e2e222824d17152ee612281fe976f0254338866f058613bc1448c9316e60b94447439989ce4ae2037c03f073201ba5dad1650f45246e1ee891a974f486c32d9292974b009c0fc4b9b84c62e66014821a919b0234145406f811a01ba2fdc08f09d201042fd43ab87be0eaa38fc71f11992e4e39f86c0970b13344144b7f85f2458a466d157229210544668224839710dc46e91e910ca072a488c49d106917b636d85ec904b1b6c48845338ae6181c29983e51049) (q (ReplayFast.packedGroup 6 0x11c4627846a8f830d9c17b41fb83f6060a0adc3df07c224f40ad41fb83ea07bc1ca8db306720d9c8fc806b054a056c0fd886d044a09241218df1179a365a0fdc7c10ff2349c5978d96830707d40f78395196e060c1b391f900d645ac2de85e7198607ec65f81f503de0e5465b82a5058608a4669918b10d9191e32c81f503de19ac06b8aed01a907ee0fa81ef0082035c06a84c5054a08a4909848083070ab419c8cc7018e1b7432c83cf079219841e983c10be20dbc38b8367018e32bc1b78cbf0ae607d40f78395196e0a3414582a5030613145b9820d19761fec8b5822910da1f640dacb2f1955060e0638caf03ea07bc0f881f30a2218940c0cbfb012e276a063c0c703de07cc1968be71a1a0bdc6638367134d056e32c866107be0f842f840c78026242c4cd833903ea07c40f980c71ad6056c02b80590302251c0c18b3882b7266c00980c702b6260c0c1c90b133606d4592818282b7242c1e9899b079e012c0ad82690c8e0ce400980c71671060e6d984391b5d056e4cd83390026031c025890b08662cbc68f8b390c8e07ec6d98439000236bc408882b05a60ebc24c853f014e015408740c78306056c025890b13360ce432c81f50cd60f4c1e081f3036a35cc6138441018e35bc6bf8ce71886361c27f82c709aa0aac4fd80551331056e0c1804b12160ce40f781f31a0e35cc6138441018e35bc6bf8ce707b619fc489832d02b615b4598868d123235dc1628db092270f6c19c8d7b0b7a01ac1b38d8f0b8e35dc36f8305131a0dda323c1f503e207cc4ae8055139d07ee0f781f3008a055c0da83dd121610cc4cd83390cb20f3c0fa866b0cc20f4c13482710d1e1a04216922f0be601ac176919b029a19ec002827f0db2244a0c1c1fb036a06040f781f3008a37220c0c90b067219640fa81ef03e219840f9805700b2251c4a4818303022564596894e83f7242c19c865903ea07bc0f8866103e607ec02b8059128e25240c1818112b227b44a743e5965e29620fdc04b13360f3c1e981fb04d22cbc1f2864714b2031c0d7892e8c8f242c1f2805507a6266c1e7804b03f609a459784330c8e10e4063891e925f038c66f491f83e607c40f789cd16260004057882b19be33cc087853f075d191e1f283d313360f3c02581fb04d22cbc0fa81ef1a4e038c3ec8cf710da00f4046891f01a90f961e9899b079e012c0fd8269165e242c21989450c8e349c3ec800110da204441580a70932089c16983191ba20bcc1f28b508c8f07c40fa8945125e0f4c4cd83cf009607ec13482710d020ce432c8661018e191c6de85f1131617ca323c64703f525161e9899b079e012c0fd8269165e29644c286479b7a01ac1b383d313360f3c02582690672031c13886590cd6191c27c8945137a1d6468984cf1c29191e1ef86df0c8e0c124c5c09506ce2b7a4c2c7f5067219640f7866103e63684113822506320a940ab82f700120d9c14486df0be907ee0fd83390cb207d40f781f10cc2277c4ae896f0302060c4c2898b13db0d9c5f385f293bf242c0f781f103e601544e789df13da2cbc52c8b13018e02bc0d78cde93db365c58980c7181907ee485824307a6266c1e7804b03ee09a419c865903ea07bc0f8866113da01544ae896f23ae06040c1898503f6262a4f6c3390cb207bc0f8866103e6273c4ef91d70302060c4f689f503f70d9c2fa86df012a07ea063c1ef03e6031a4a2c6590cc233fc2f88e03099e038c4de41fb90c621b4113822506320a94144828f128a07ea02fcc0b00bd373695b82269b9337340ab490b9216341c6e44dcd863224326e4c1ef065a2f9c17b8ded06ce312a683c0451a0d362600e8d9699b736745978d2c98871b641cd40c7807a310c0f781f3007a0234063831902ad242e0f781f3065a056c68682f706ce242c6c489a78eb2336a485c90b03de0cb40f989a702b5371600192708827131420946278176189c0524d6da56a08a25bac4d1162126f60fa81ef03e2259c4bd818313792bb616184f69027150c40943b38766296e6b98a59835e349a213c68b23ed0cde19b84271b7d26366b68c3e8c8f35b432349819b66296c65b4337848609246cf40b383ea07bc0f8898d066e02cc5ba809b14b102ce05780b315d9031e01e81f503de031c4c080d69b83008c27d4dbd83de2f9a5bdc02504012a0e3418710935709344c3496583ea07c44b28a831356026c5bd4db98cb219840488bfd0be92b7e1e983c1245e2b7c34582c69b6b004c6554b2583e207cc2ad8b249b63133c38c917508f536b625881469b530ff42374a5b888236fa4afc0170486459a1d9cdb31bee19640fa81f10cd60f4c1e08cf709fe0b1c15583b312be02c452d44a188a21282532c093034527fe532810713fd30be0fa81f3005601fc0408463185d36962b6874a9b1316346634d79800a19640f781f10cc201ac0d185f09a1712745294d0783de07cc6c44991803613ea4c6c1f503de26446838d0b014625c405a898c9a1707d40f781f112be02d44ad4d0783de07c404f80b1013a288a4c8cd7903ea07c44c880a312cd26c633583d3092e199c238865909ee33ec6538d031a16341c67b84411361368e67d8791198536666cc8d5b1ba109566718ca70286337a11cc2550d2208e26d0c241040a091a6cccd5b1bb2110465d4c2f879e07d41e981f3048209c461780ec9b23) (ReplayFast.packedGroup 6 0x5a42538d5901861a140c1829b0439060e06386670cc200b40148d170ad62572061c05302d2075c0638d49094e35643688499020a338c33383cf03ea07c41e4866107a60f040f98d41067a04b42b080c30cbe00140138421195e0cec07187110cfa23241398c9f030626aa061c0c700a605a40eb84991a92129c6ac86d10cce19840f981f11a820cf40968561138a34fc08084a3094a041467180a5193607d40f2828f06ee2dcc26285350cbe009c65780e3049607240e38961128e25ac17e859b03a6030a0e3c01f03ca458c17e81c68497038c00f81f503de07cc05c8949103246648b7880300b20faa0e3c1b1003e071c0e48b3b000222648cc83eb1006110c1258276867b031c0b480a500a6199c0f886611a2e15ac1818aa1123d075e0638d49093a353a0b4c0c7014a014c1c78d4882171d5c6a94105818e014c6a480a5021604145298d168217031c0298d49014a041468b86670cc215ac48f81f1094e027404f8d5914c62944181829b1a8104160638d49003e07d40f7865f000a000c01380d7195e1314082849d1a9e0dbc3f08d4a820b007c06383ed112622548ab88b31082352c1b7847d1a9d029606380531a9207c40f9853f0a9604b468b40778f6e1b8a029c339018e01dc4898d170036014c29f80ee80ef031c03b8ce31226345c1818d4105ea33443438031043a0f6c1e781f503de0f4c1ca827b03f2313c1384077818e244c68b81050606350417a82f319a21a1c018821d06a60c64120828f067234fc0d7801b018e1f64000807710da204405280e3015e2cf41118d44820b014c29f80c71226345c00d833901df121469f4053818e1d5c6a989131a2e014c0f882f505e611e4237876d1b0a03bc3b4810b0ed62aa2077c1f103e628043b289fe81d302340774053818e244c68b81f1020a298c0f989fd020607bc5678945123e1d5c6a983db05e611e4237876d0b7a2f3c5e5862f073a0cf42d381d710b220040b4804b00a6015400084fb147e2f048cc88b901d2265c6a086870f0a19ec24c848908fe353a082c0c70eae354c4898d1703e219840f983031a820bd4179847908de1db43d38955020a28543b38a1692ab2a543b38a968f4f1e9c63f4945818e244c68b895503e607d44a2873d12bb32bc071891e92ab031c3ab8d531226345c0f781f112aa06bc69f89598bd2255e04981a492ab031c0f981f51226345c48f80e3195e1cf46a5801b0eae354c0f781f1146202c40d38624928b031c6a580ad0cb207c433581f31a9e13e42678a0f151e04145e3491f83ea07c40f989a112d204144aa4913805e197a424c3c907a61a0c151477f89ce0b1a323c0c71ade33cc53a8d48883b10742e8c367196501460fa81ef03e625dc0288948883b03bc36e866107a60f041b3883923f20b1c5ec87ad0c5a1c0c42443b1853634120c1c0c7079e0f241e983c1195e23242228d4882b70f3c0fa83d303e609c4135803b00520202077c3cf03ea07bc1e981f3072a03bc01a8c3d02b6060c1d8841d18890ec60ad80ef03ea00d40f78395079e0f4c61b826b030619dc633418382b603bc01a81f503de0e5436e83cf0cd619841e9818307c2301c1d88c370c8e09ac210877f0d0e130a1d8c183180e07bc0ad80ef187a07d41ca8667079e0f4c0f9873d076200a4013826b010e106c32b418383060f741b7922f07620d9c6bc43b182b603bc01a81f503de0e541e783d303e601fc13582091071060e0ad80ef006a07d40f783950cce0f3c33583d303e630dc489826b245e00a434383b882b70f241e9815b12261a345e688a3030507ee0fa81f30056118c040415b87ba07ea077c0ef07ba056c0fdc68f245e228c34083c907a6060e151883882b707d40f780ef0082035406b84c5176a0dbc0c1839502b607ec6c9801703ea07bc1ca836f1b6e0d9c03584fb0b7a31c20fdc1f503de0e540c180ef00820dbc5da80d501ae13140ad81fa84b3475c46e41fb866e004c1528b1282b719ac1e98497079e09c415286dd03f6056c6e38dbf1b6e370c39b849f04b107ee335866105361a143868219006212ea0adc2a5079e004c8eb886d04520c642e840ef830607d40f783950dba031c1e781f1079219ac1e983c103f6242c48983b11a8a03bc13888c902b611041248d5d092e261c5218b490e6e356448f8d410536026c58a491f830607ec1e983c1079e031c1e483b101de232422081f50dba242c0f7839504e23514124898703e627bc0268af2876303bc1d8491387be002c32343b1830607ec489844103ea07bc1ca83cf07a609c44c0891f128a367c00b81ed03ea07bc8a48b27044a13141d8494f8ab611e24a2cd990dba242c0fa866b0cc207cc1d782d300621a1c10c829b097e24bc5af8c390ae6262402a89f2925f031c33386590cc224ba48fcd99079e0f4c13886dd1216031c33386590cd6198402b8059066e0ebc16980310d0e086414d84bf123e24be2ca853518b9247e0fa81f312ae15cc5af8c3892271b74485818303ea07bc1ca83cf079219841e980ef04e2244c1b38839123e24bc19b829b07961eb2497c1ef03e630ea48fc1f503e626bc50480531689244e36e80c70cce19641e486610b2a0f843e0876f06ce20e49178d010f59056e36e866b07a60b0c5d192150d261cac37d875281df1a3436e83c90cc20d9c035815b01de1eb2485c6670cd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1514577886d044e151400f87f1108e2bbc4368b3b114a08241bb820f08d620fc04781f503de035401a80db06de0f241e985bd091a063424284151b320a241fb8b30890b296465f8b2f0486365a235c545003e014c3f8884704120dbc10783770b7a063c09e86251bfe1d546fd427386de007c6b98d6b16e613148eb886d04e60c644678625086e15b46bf868d0ef109ce1b78d73011e07d40f78229054a035401a8c27119d08262a2801f0cb219842358ce706ee2dcc2f9820909ce361c0938d6b16120c6434c8b6a841319645b9809507be0f3c1e4866b09fe121434b82bd029a2e8c13986e704120c5c3214273879e0f241e98b2f03060a8c19a82731a65121623586590cc20ddc2f9852b090a2dcc26286df012a0f7c2a2801f1ad6166c597866b0cb213fc00f920f0cd6196427f86931ad213140fa81f323ae233c31288dd0866309c2b68d7f010e1ad43b8459b8cce18942b686568ac316f453a446b80a60f7c2a2801f041e19643308377012a1b7c5b985bd0be6131453a856119ee2cec8ed81ed0fe2475c4528cdf2292211c4318b2f031e33ac2cd8cef0306190c23582f9181d166e02981f503e6233c60a84330832329c043813d16c51586029801f14ea1b7c04a812719de0b4414491db23ae0a3c66f8863165e246c67587a3194d15166f287551bc112960fa81ef03e22adc511809d12e1128e00d801d1a462cbc6ca448983ea07c44d98b7d01362a22242cded018635ca235ccf70cce19ac2358ca708722592221c439119d1086013812a841f0d4c035820f000a00246dc439d85f2216c457433d8d9a4842107c353041e2cbc32c866100d607bc0f881a30bea0bd417b831905f2270416a828f054a32cc19e81c91b290cf600f91d710c621b410182358452364a107c6590cc20d4c03581ef03e208ec0d185f505ea0f841e783c907a60f045b989c105aa08d419e82c701a2003c1078316867b27041e783c9241e084418b42d187a60f041b7877e846b270414782d503de07c40d180c705ee0c6417a82f907c2014c333865903ea19ac0f98395046a08ac15e800f09fe004410786570ada106c043825515e2458c6b4424b8382229a11dc06b0cb207bc0f886610be629942f741d383de07c40d241c78cb2198429585c70bde0b420c1c0270ae905a629f917282172e04077c7951705014e06380531ac102961ee86d92421014e063805319c61d540748d6480ff0f6c1e783d303f209c2029c0ef00a601fc26280c7014a35240638835093212745b98d4e814b02940638b25021503be05280c7003a074a029c0c7021614fc052807f098a014c17c80c703e207cc1f08b25025635240088005005a009c19c846f018e32bc6a086590cc2458c3fc8001051e0a4c43188091ab220e41008b8b0da617d46118d55092630fc3488d44814b029402980c7079e0f2418b8d17003603bc29f85450a96354c6a481690f0a34fc24c81af117a029a077c0c700a60be4077810b02d30f2402983cf07c20c5c03f80a5018e07d43358661018636446a78d650676133c2688d4b1aba1a545e48d59097e127c3db89b680ff014c17c86670cc205a429f807f0aca060c6c880ee8307031c0e341278b12323203fcb2f0672031c03f8d41003a2dfc029407f818e34fc0298169079e0f2418b81271a82007417c86590cc20a3c1498d590306002400680951a9e01fc1008863230e20ec6b2836700d616f42f8847b0ab612746a4407f818e35040fa81f3048201fc6578c23049a35146aa869103af19f448c4183818e20e40e34169814a014c17c80c7079e0f240b48d41062e00745918005030607243f88293240e3564369823a8307031c6a0801d236d05a6063818302d20a3c05280c700360ce469f81af1929060e05280c703ea07c40f98b2f1a2e060c4b38953020e26ea0c1c0c703062cbc68b81d7035e0ce469f41d7814a07d40f88969165e031c68b85450a96354c6a4847908360eba0c1c0a5015a031c0fa81f103ae060c4b48b2f1a2e15142a58d531a9211bc0de87848307031c05281f503e6092c4a581831325092e33580ad0cb213e406380a503ea07bc0f880a3165e345c0d78d3f0186024c6a981a50a8a06f44da41d7814a031c0fa81f103e6259c4a989bb0307041c0b4cb2f1a2d029606380e3195e02940138b2302d2029406380e3195e009c056818303ae027c597828f07be031c1e781f107920f4c1e08d410526356404a86df17fa0a242ba82c71a8a0cd4464826b186209142588a4483af031c052805305f207240e9cb2f1a81072600e91628307029404e8097018e20dc0c18d48838f1d546b24169814a031c0b481838ab6042a0b4c0c71a9e14fc6a48105803e2442052c05305f2029429f833901df031c68b801b01dd030e0f781f112b1029606380e3195e0f3c02983c9062e345c00d802903ea07cc052873d100e0ebc6a58433018615146a98da508f1030e1e7805307920c5c1d78433018e352c0618d4f0197133c46740c387a60f041e780c70792232402983170f0a12641d784330d0e07bc335866109f612c445288e111d20f2c6ac8753082a1f5426280b11aba12a40658afe814b031c0718caf1a2e006c0f88d490a96029427d889907da027404f8a50814b031c68b854b079e014c1e4831703ea07cc102808708662ad2029c0c700a63524052810519c6) (ReplayFast.packedGroup 6 0x4246548291139a251c0e781cd0a2609da15ec03f00aa083600f85f683a7030c01f805509322a9c6bf868f00ae041c36883df187d041e02a866b0cc2130a061c0550cd6198426180c300aa074c083803f0932107401f801f00aa083433381f50cd607cc1dc802908d2020401a8cf707ca02a2061c03f00ae074c00f86d1020e0f3c1e9839501860af41354395872a074c01f8055093207d40f98087083b32fc55380c31be10e56333866b018611a215ec05700aa00fc10680c70cb207d40f7866b012a27041448395057a0d4c6c084ff19490ee60148bea83a7015c08381d3041319f436883df01c9074e01f801f00ae1b4402a803f093213ec44c8431103e00fc3f8884700aa12640f881f31ab620d429f81d31c32150c2108d3083a7015c02a803f041a014c23785bd0916120c61e8d030bda2c12083c03f00aa126433586611ae6130c061801f13c635fa061c05700aa1b441ef868d187d028e4cb8d0e813707d40f7803501a900fe251803e80af35d402a403f80aa19ac33084bb00ae131401f85bd0609015e330866b00aa12ec01f85bd03de07c427d88a500ae026c6ea895700a6028c679836f0f3e3742051c0a31add026e02b86610cd6015425d80c31ade026c67980a3815206bc051409b8cc219ac02a84bb007e16f41b78dd1105a189202bc6610cd6015425d84fb114a00fc2de80530136015c1b78dd10c4a1e7c2b684471ba9026e01f85bd03de07c44ab405799e636543f89207000246640298d6f015207040d780b91a46026c0718cbb004e35f4101403f894600fc6ea80571ba2198433580550976025402980c31ade0dbc67981c109861b4424c81ed015247340d78a911a461e4448d8cba80af151401f8dd50cc219ac02a84bb0186130c36885e716be01ac2b683530c8e023c24383d6807f015432c866b0cc214ac25d84c30da200fc3838057011e0dbc6e881d30946129408383d683a7074c008801b083a348a0e9c6610cd6015425d805706de3744252860680af015c02a86610cd612ec04a862e80af0154330866b0976015c01f84c30e0e1b442958659020f469c2f94057894601ac1a980550cc219ac25d809503a6191a01fc6610cd6015425d852b00a6158c01f8093011e122c6b78cf303821074083403f8ac6198433580550976014c29580c70cce19640fa81ef03e608241b78dd10b2a15cc1dc86b51976129406b80db007e0a9427d81ed1b5e22948a48b13082e08a402b8bfa894b129402946b580a61984335805509760dbc6e88573090e30f21dcc6610cd6015425d836f0cce07d40f9801d0026365465d803517d60ee2104c4a319e6158c295862f1ade02a40d782088c5f198433580550976074c24186610cd6015425d8607904a311a2b1c6610cd6015425d81ef03e200142b18c490349158e00280110cc219ac02a84bb09861b442b186470bdb0d4c14545638006001400886610cd6015425d805303ea07bc1b780d71ba2129626287fc883b14ac6af410783e207bc51a81f313d2199c3308d230ac6041c57e42099abe348a051cb2f1a45015602a8209014603a4679409f83ea07c40f9860713a2027c4a340a380a6015419c8d6f0382028c14782090c5a0be42518001015246640d78d23165e080c6ca40a980a602fc2a8862e80ab007c10480550bda014c32c866b06ee02545b980e90b7a179c26280a919fe0d9c20e91f905ee13fc67b82a5057a0c642b9851119dd02a60298095079e0f241e983c1015213ec44888a5094a1e7c6b944a5812a1072054ca7501120d4c5f94055841207bc0f8805501222a6449e4055815208240748d77093a129402a8053041203a467384fb113212740f881f30146181c09c8bf11ae62cbc6b486050a7e1074002812a894b02a410486670cc21ad424e8d770ad6384446887571c05028e05184a48c0f07c40f9860713b11ad605482090dce1ad468d46e7841202a45298d8b0d6b07bc0f880912575181e0fa81f313f2026c4a840a984121fc442380e901521ad424e86070dce337c5298d0e8dcf12740298b3b113222e40f781f10382028c51684a5035e0a6c69a8a61118e34b235ac0531a5633ec0d7862f838206246ab824a8c0f2cec44c860719d62a94302460780a607bc0f881c1014628b43c881af195609e468e40a9841203a4303849d00aa20d429f8839000a2c8a02ac001102207c40f9828f015220d429f812d05f2207c8b1862f0f22015402b8ceb040a27c2317c62f196a009c591462f83e607c4016812a8c0f0824074805319f6070405184a50c0e129c704829b1b36458c17c862c8c0f368c41a80270b4f14fc59140a383ea07bc0f880a3145a026c4bc40a383ea07bc0f880a3013e256a1c7c5bd1831083e1e18770841319643308209067217d42a2801f071e35dc6c7849d232a171c1078d7a871f082419c85450cb219842fa801f0b4e18bc1c7848d0c0e389a317c2091841169e24e8c208b37171c8ca44858b36014c2d38e03090a389a2d3c05314ea305c2e48e148b37344c3ac8cfe871f11bc29f838e891b17348ca44858b9a29d2235c49d08fe2cec45c420f906e11ba104c3390412083c0fa81ef07290fde32c86610be60dda139c08f17a9083e1048b73098a083c2a2827306de007c3f8884706ee16f40c68b3b114a0fdc59c8db3082a10e465b802711c50fde5b984c508d6)) (q (ReplayFast.packedGroup 6 0x483c36f8095058e13fc1d9828d0512187c17682a3040a021c1e184331b4a1dd204dc1f3007e07d439e802b0cb219842fa88e3164a01a402683db079e0f2433583d307820bcc0a6920f0dbe02543b782c709fe11e4144861f16e60fbc14782a30932021c8eb886d1b4235ac461922280d300fc02983cf03ea0f240f986710d0e19fc03480090006307c04f884901662c9405483170b7a0bd4179864306a60c6414482a501361cf402a803507e20fd45b98479098a15b4051851119ee21146b940a380a635ac8e78cee813700fc34383cf07920c5c34183d30782028c04d8d6b1b86364c6e5922305260c0c4fb8842816700fc343809f109201a400180090cfe19c40638659079e07c41e4866103e617cc1fb830507e20fec14480550256034418b82f306560b44024409f8cb219842fa809f015300fc343867f00d2307c0018683079e0f24592846f088e0c5c1fd83f50b120bcc321836300aa0c6405189650136260204fc03f0cfe01a433383cf078619bc06383c907a60f0404f80410e2e1dc204fc6590cc217d40358353007e1a0c02684fb117202a46bb8d8f1af60b142e3847e80d3027c01f86830d0e0f6c0fa81f300d200bc5928b23001e2ff41fa808d010202cc6738d69058a360c5368cb0816701ac1a980a9809a1212034c03f0cfe0f3c34383d307920c5c179832b04d60c641e0805303ea07c40f980690e7a028c04d8d931b96488c65b8b390606058c4e9409b879200fc34383cf07a60f0404d8dab0eaa369a051c03f0cfe0f3c34383d304d60f243308683079607c47198e2d1c6e35fc6658d310f6e0cdc0d78a48813700fc34383cf07920c5c341804d00a607cc5dc82450526026c69a8e3d02c60c0c4f54069807e1a1c34183c907a60a8c33f83cf062e0bcc195826b0632027c3388c371216028c01f806907ee0ffc5fe40698cc200fc33385650cfe0f3c34383d304d630dc34183c9054619c4026866b00d212fc0028965051226041528804814701ac01f83db018e19ac237844707f610042b68377001e09f404682550c9202ca04fc03f0cfe1a1c33880530cb20f3c1e486610bea17cc4248b25062e0bcc321831917fa0254144802b07fe10041fc8965054a124c23c84c505a215b44c0851114b632fc6938163013d028661984e70b29026e1498cce8133209c20a4097807e07d40f780db011e026c06a84830006242c203407f88fe37a202bc65903ea07bc335855e80a3134423e404d809a004401f8053018e199c32c81f503de07c40f98057003600740098d1d196a2c9439e81fb1b3a36242ca8009006a01442b9865f19d602640e08097164235a202bc057165e006c6da4057807e07d40f9846304c6021a026c011007e014c0fa81f30146013400d8013165e32ac39e8b331a4e347c050856d00ae34e403f8cdf015204dc0ce40a18036004c6558b3303e600fc0fa873d0022014c04c80a10272015c054807f83e600fc0fa873d006a01fc61b40a99a72349c32c81f503de19ac1e983c103e6337c16384ff09aa1ba44a940a18036004c6558b331a3e07cc01f81f50e7a349c617803500ae337c0ce8d38812f07d40f88a6b012e268a04cc05303ea07bc0f881f3027a060202bc03f009f1a1c1ed920e809b028c04c801b009a013c0da405180a6031c3338659081a15cc2ca8056809f028401f83af05a61a1c00881f503e61cf40408009006a013c5928d2719be02a402b853500a2131426784d51a56316469c4051807e0f6c32c866b00a235c492b40a9807e2c94693856d081e01440de8446814307d40f781f112ee025c515405183ea07bc0f88a2f012e25ea027c1f3007e07d439e8053018e199c32c859500ae2cbc061404d83de07cc028804d009e279204cc0a3015200fc00d801301320fbc05040c39a4e15cc69640a18ada07dc01f805303ea07cc59784791956336c39e85731a4d02660fa81ef03e202844ad8099145902860fa81ef0142025c4bc40a98866028c01f8053018e199c32c81f503de07cc00d801300ae2cbc655873d0b2a349c20b889f1142211c8f8814506320bdc1a983391a36063c0c485bd0142025c23783ef12f1028e00e803f003634745928d9d0eae369a02bc1f503de07c44be8097146501560fa81f3010e307c040403f8672015c1ef80550186041c368803f0d1e30fa01fc10900ae030c1b7803f0146340c00f80a9035e34c4096815b004e10cc0e7415b807e306c02a412d807e014c084805701860dbc0518d03003e1fc490381c10cce07d40f7866b03e611cc66580e312ee252405c8059098a25bc58d815a8147042402b805501860dbc01f8499154e073421980a3039e329c00f80a9166e028c09641cf83ea07cc39d412d807e015424c801f0b4e20d2051c053021200fc02a8499154e015c08386d101860dbc0f881f3002200140518ca70fe220d40e080a9240e14fc0d78cab005a04b465a82f91522458a051c011039a10cc0298109018607d40f980870052009c120815b16360d44262856d0146022446d8af08147015402b848301860dbc01f849919be33ac051886310ca181429f846f11a5073602a803f0932359a084c03f00ae015400f805301860dbc6738c9d093207d40f781e503e207cc27d91d71132218c0e98cb100760af40438081048200a40138d691a362784302820104f216742a3837305f6) (q (ReplayFast.packedGroup 6 0xe7c0c44501873e081227bc6730cee1b1436082db069e0622279c2e90d7a2e221d1c3a303c5132e309851f031912ee29180fe847b08fc11e8a8d05ee12961bd83a10311128e24e87f689170074149849f09131cdc29d44878e7e1932242c61f0d0609bc0e38dac88d3154c0c6441f883e14642384457878e0eec14582850db20b1a22ac68b0cfa2c32225c519031910c622a818c8843137c0c6441d8486005c589440f804a456a200c02f0ab60dba1ffc5eb258e05543c041938c66064a1fec69d01ce321c319818c855b18cc3058553055a06340e387fe8497006c0d7824a818f05640af85b5018d0fe65f3858d025a067c22341cf8d1e011426580eb0b16073c22b863307a6321c2eb818c87ef18d431c844687cb05b40ac43d98a2e116c20343d78c6e101c28b833887a711e43898446879f0f8445143c9878a0d1c094436f86de11e21e0d1d304490ece28c852509510e56003867a807f00fc67a436f807e2d6a1b1c03f0f750d1601f8bf4867300fc5c34337807e157218ec03f1a290c2e01f8c2c85f700fc35742dd807e1882168c03f06150b2e01f8c1c858b00fc35c42bd807e29ca156c03f09e50a8601f8622853f00fc3224187807e061a12fc03f04bd0a4601f82a0850700fc2254279807e2fba138c03f18c5095601f85a4847700fc58b4235807e2d32107c03f0ae1081601f8b4083f700fc28e41f5807e14520f9c03f177907c601f878683df00fc28741e5807e2eca0e9c03f0a11018e01f8062839f00fc2dd41cd807e208a0d0c03f034103f601f80fc838f00fc56241b5807e1b220c6c03f0cd9062601f83d88303225c17a417d859200643f1415b807e182c337866d0c661de40508429068a1acc1e14145807e19bc94f8633190e11e43588608827312ac0ad8005092502ce01f813902b6202c05980090289056e22684ab0926101c0048878828b30741eb413d807e12c4341811d080600140018451089e1134283864504de19b430787090e220b945c44139800a0ff42494137803e34f2096c32d05ed042604782ca820f00c467e868105a61c0461440e9853e0ba467e40d5811e141a068c0fb05020b72063c34302f9030e5018504807f0ce401f40b38d1e0c72050c6990ee1025e3438a8080ff1a0c4a1407b8fe222cc2a4406b8b7a0d4c0c640578d0612c430f8005080d015601588e280a7133c23e404d8d1e1faa01fc03f0cce0f3c1e4805300ae2c9402686990b12111c02a831705ea1ea4627820e80ab00fc1ed86990d0e48ba026c0530dba014c156803f00ae2c94029804d191a313c035807b07920d9c280862d0d860a6c44b404d80a6015c02a803f164a0f3c1e4856d0a6a025c18b83af0f0a10cc24c85bd009a13ec45c874b00fd025e316805280f700fc1ed866b242a1a0c3d8406b80aa19ac074864880ab196433585e70db62d7c23780550b1201ac2088afb09fd01ae01f84b1125d015e029803f07b6031c33386590cd6015c36d8c4f00d6485434180a100f501ae029805700d600fc36d8c4f0cce0f3c34d832b07861dca035c6db07a60f040748367012a26e2034c0090101015e02986590cc217c41564055807e0f6c1e48661242a1eac34183ca80a7013401f83db0cb219ac034805504760d4c90780530cf6053413f828300ae13f42428d8f1af635dc0e38ce680a700fc1ed806900aa483c34d86990d1a2ac432c86610be6013401f83db00a601ac0f684fb22ae22e404b8dbb1c32387c713892119fe026c7018305098a30ac663809f805607e204dc4cd1075025e029879f0ae613143ac83051c8e451c70a406b989637b202ac069009a00fc1ed8659079e0f243358b25012e01ac23784470a7e15b42c4920f01360154346876f05e60be418b8031013e07e427f83b3060a189405f8d8d0d4214f48d18cde813f00fc0188667079e19ac33083d304e211c41d882d3097e0c14262804d017e189429e8a5b0226349a02ac06b007e11bc04d83db241e111c2c4856d018e2c9402680530cb219ac1e9867b029a246413d827f050613dc02b8495013e0c64176876d0efa02cc02a80491362003c5788b691b520b142444055809a00fc015805508661d2c1d940b3807e0f3c1e9915c813f00fc1ed80c7079e0f243b982f306ea0c5c1dc803123f9026e01f8b2507b60f3c1e4869b0656190c33d83171a4a09fc11c409780d2196433085f5012e1a6c0a64097807e0f6c03486590cc217d405481f5164a013433383cf03de0f4c1e0809b1662053436f809504e21a644858097054a0b1c04f80b30932120c25880d7000649c429a83c30eea0c64061828f01a208a440b886c81a3014c1e781f107920f4c1e081f3244632dc4c0816313ad030e1e783c907a60f0410c80c310c621b411482352446372c4998dc2818701348eb40b380d2196433085f50136053434c86df121600fc1ed80a9012e0a9433583d31662125c592804d07920b4c19d8c1101460c641b18965100a260204fc03f054a2c9402683cf0792475c4368b3904520c6417982f704ea027c5fe8031062d027e01f8b25079e0f2435f8316812f053434c80950dbe00fc06386590cd60a2404b804909fe2ff45b980310ff5026e03486590cc217d404f809a81531a4c92a40a389621b44384409f83e600fc0fa873d0056238c592804d07b6199c32c83cf079219ac1e983c11662) (ReplayFast.packedGroup 6 0x29fc11646c78d8e2d4c360455d96aa1b0226cc55d02610bee0a285830cde02540f282fb09b2251e2e9818c928b129c40f49438afe10a249fc699127b011c11ec643065608f20afc04518a2057a49cc0170486188a3cfc60d022a17d21fec60b17c60ff2280c79f05e901f60168681062222ec03e82f30a0208720d9c1b3101924be1268017040124a61ed8c3291b3236417948458db22112066c5eb0199191e34986468d77006435d4609803e1822381c0130e05247e1958d24876b01041da44f389e61f1a2c8c4530b2107ee01581fa87fb011c1fe4913803e2e720b8c03702e11936342864c85070a0c5fe43d98cfe0f621f2c03707c904f6368813c81471a0c05140e9806203a2054c3df015121a634a886892171a2c5c94905805233c2481c35918f914061a08500908713d442144cb8b62132a1c0c60f070123e634c8a8491b7006c49c44f3812e00c4343811d05a62f7c38787110d9a13ca030c441049201843eb48d9806e00f423c8be51931046e1ed811a8f4300ec0148bfc8b3700c43d082d288b31a3c22c45958b2a0b2a24ad0030eaa4002175c2930f450b9e24f859a84f30bac24a40f981f2020207dc57f031903e60c685af01f603e4173827891a7073422340638742018a374c2e5092d180e3748953129202d44a644c78c06131a1d7c6990b1210a20fdc461075e16d404041f583e212ac25781fb03ea0c12464c32d0b1a229a45ec64306561a6c11e48a785e611e43ba87790d1a0dd2450c7c105a30b44316451581220d9421f85150515193e196864e912b10e420b455d8aba11e2448c439111f13ec3a588990bd9220e36d85e7082121e625886831b5a16c420544d38d0612c430f850709a5139634c80950dbe16243b884e50ba62b62272c4e509b206342d9837e8a33023c020829e89a7134c4cf8519066d216e04383498692336242cc439099a233a10ac25b042921261b28638908b0b0c046828909760362421c0411139208e32a86d7104520e644c91bb1126452441bc227105b25cc5bd47a18da60ec42798bd0820f098c23181068f130054615445988a21162390c7a10e410ea60b68068835b035c3c480d883570f842d040cd87c20244091836b122a003c0d580cd075102ae408916f01560fb40d68c6c87530ea45a148278822124c04985f280d3001403448258eb2415a411c4eb17750e9e1d381888ea740ec8218437207914a629482eb0ea61a2c24a481980860ca43fb45958caa198c2ca481789560632401c4370cd91e9e3d388ba9003091431147ff87c22c3c2d087e124051fee00180050c6618d406f47f7847a0bca3f4c30b08011f962ee86550ca214ec22386d10c6e2f0a243c68b090d04e626c81388fc319f43b68d2f16ad1f5633f8400861f0c3c3e447d3811e0a823ddc55703191ea601786870f4f0c443cfc6bd05e5128601884a08f0f17245274665886e17b431e463b89ba124a22cc67f085e10b41ec867f08b115f631d80d30cc905068f8814082e315f40b8815c8eef16ac23c44f1920a1dda210c4f10841164601d89230b2210b2287c4c50a1d1e1621b8eae8eff3a243aa8e8686630cc4398464985060ec4324800e8efb399c3aa8e648ed71d547334769864e06223b3c01f0036004c72f47658eca43ac3ac90da8ecb1d543ab90dc8e77433c3aa90cc8e571d5c800431f863e350a38bc30900c51c4e331924a8e1347a48c391d700221d3a383c6350e0e17cc0c2808f01a6183424947078c6a2362381c0e3125207b237bc08f15551b9e34c8589088e1b8e23c86c9a53e321c319860b17c60632327c6990ef1153e2c48656898f193c263854e86f71b4c55c42c586f60b1222cc63706710db633f802b08b2201c0ca836d0b52184c31b83d903190ab6228868f0cfe162421784290006128415684468d7f0f7467246bd873e087410d834104091ae62d98b0e8d6b11045b246b3893a1f92357cd370b6a19a494c45118d261442350c437244919b60118b3e8cd70d9c31cc2f5064a0bda2c8c6370b210dfe23784790ba615ec0c641a58bd212ac25780930ab6154c0c681a50c7231920d2c1ab034a0dfc30d46678d2a139c0f2466189a2197e24e847c864b0cfc16a89c1177e018a177c32506c20bba32cc02d062a086c10e82e10311192633c86730c91193604886d305360ec4324c28b051208745c882db0949191e36a84a917761d244474591805e101c9388517066d0fbe1f7816d0e7a33b429180fb066e164401e802f02da0f9404081db01e60cda030c90300c119163228437110519163e990088c5f00dc3f44623a5aa0802310c09505410bee338883305f5182625382930dc50e8e0d283a30351181e63c86aa8be316f48b945ed8ada22b41f5416988f216f40b4415382a606aa2ddc4cf11f1048e04888d10bd60b5c1b581230351169e38187ac8b4b129c149893e8b3b09145bd4571a3d221941f4c415155a0fa22b1cf7b04163aaa2afd1250fb643d2185c5e90616111a2a3c58b0a8d06e62ad8c24828b0514223412b837204aa2aec6f702550c2e33885e901260c2a2a4c43704261f6a2a3c447008a05122a2c633000606f4202851909f211e42e980fc8a77111c185c30b08dd14761fc8be517cd145617a8c6100c5144e04892c705a21802288c6d50e55143e01d819508a621e227ec63309f914262ab846e8a0b)))) (q (q (ReplayFast.packedGroup 6 0x132e27386950dae10b41cc85830a6a132c2084423884612a627386d70952124c00485e38b120e62254c4e70d2a16241cc84290012147c62c85dd09960dfa211c4e7060a108c27386950dae183425485e50bc607be09c81ee8bc703ec3ef90dc8bb3179430683df0d56483a254c4230c1a03ec34a85f30caa208c05984c28847139c5b941ef83de250c0c640fb89ce199c0048ae90bb21b5c24985e30952063407d84230b6e2c3a07dc4e70d2a10a4273866700122ba42ec85e30dae124c07d84a98a4212a2404c01d002639f2354c2490d510cf61218b7a84cf19f41ef833c8167139c228867f0166371440540b38dae139c05941e986ae0d143c6826703d11ff61d2839f077e0eec62f82848feb023c258887904de102c26485648f9349c46a3840684bf0d045f482db074a09ac163808d04bd1d760b2812d06121d061b081888267023c139810909de1834099898103b617ca358c671112d1aae4c3866b0be51a8e1fb8a3a89af01c426b467386b20e0c14340f1831209c4078421580520a5410a40f1806a023407889c68ccb496413241b58ce20d640da42af855e189e1ac818887fb011c1fe4547a3764754296c245105a24ea278c03b027d11ee497807380e61f5a15ed1e910ca0af420b4413807222f21f5c75d0d550fa629a8c8c871f0d64046835d86f606221a8c0950a750cce27780b885f715b427842bd8ada22b4103428d898a0eba111c31903fd08860e085ce83cb091401281d3906e20e40dfc8a50cc9060e19983870f91058611687ab06ba0cca0a2c56d0b7a28e20a0d209128104fe2c48144817319c4337808d05860a2437d872c81631d5402140af8ffe12a42bd86a30e820732037c4fb1172120441786248087010c50c88ff093a01bc0588009143a23fc012803b008e267c51091d710c602ba058c043143223fc24e80b100df01bc43740b191fe010c50c849d143a23fc0218a19004a19bc3c1406f808628640378a9b143a23fc01284cf17e220d427d80a711722694296847a814f2fc445b883480df029c0378a20814f010c50c8a1d11fe009433980a7133e12740fc802709f620d450d88b90a7e150c4d2838f08dd02be50e824311fe009433887a304020a3c17c8289054a0bcc18c87f50445029e50e88ff0113090c012805d800207b48cc914913420802021c987012a287447f80250ce219bc4d48043014e21bc2fd803b12362a6c0f28a1b098a06bc00081ed10224734313805d011228942a389a513121d6433e866b2269029e4d48043012a266c44c88a5143a23fc0128671015e2a6c01a88e3004e286c0d780bf0002154440880a7098a10642b680bb23ba16f41e8844709322ca44d240a7812a0c1424985bd0932062c05381bf109d02be4d48043012a266c44c88a5143a23fc01286730ce202bc1f484330162286c1058a250172131418280bd8b7a29d405dc3530c7102e60128001233202e453c80888163287447f8025133622644528671012a0fa4219804306a200040f68811239a452405884190ada02e45128037035e189c02e8229017a0c648df40b983da473405f91f10482070404480b90442038409f8161010d02c647f8a1d004a000440880bf0aa2025433884c5060a124c2de8499035e02c2057c9a90086025450e88ff004a19cc3388a210306286c05f8001035e154440880af098a0c1424985bd093202c60c580b1014d02be47f8a1d004a010c04a86731442060c50d81ed239a000440881af0ce2189c02e80891331017615280af15160a32021c095143a23fc0128671133e269c510806f153602fc00081ed0aa220248e68141134a02ec43784390d7612645b984c50e961ff42b68a250086038c4bd805d037e05840ac40bb80de2a6c04a8671057a074c26282a501c602ea0a0c06f1536266c44c88a5143a23fc01283eb10de011c0a086b105f6286a1f5c4390d760fac24c853f16e6104c23c49a7933e287404a88ff004a19c44d1c00103da46648a48c149317218c4368c1486a3025450e88ff004a19c400081ed233245248c68201051e304a0a1c5bd23b90506023899b1132287447f8025028226942a183eb0866260c4c58351063228942b6814282830c2c2a38145135228942b68140906f47548dd8836934325cc113499f9d5e19f4759499b943a23fc01284fa933328944c9c04313170ca44c14989a24a23fc4c4849d131526363ac9138931344944c4898b94321d6433591389313286c8928a1d11fe00944c38acb1351261e33880910dfa14524c2c025118f1fc427d88b31132231a4c1c66f0fed260601e80de868f0d1c252497d8f1a1dca366c6cd0cfa2b1a25dc095021209cc277837105862c045d184bb01b525ee24c83d1092616f4262818b013a02e20dac287036a0bd24bcc361025e06224bbcaeb09f6229420c80b510092136338884c8f6319fc3d88663125125d6690877292e332041e884b3031925be276818c84cb09940c4444f889e15e4217481d8eae42120a0c1c102c6050440e496b8eae3fca4b4d1250eaa449a4b3c44f14e1259678b87551e3125861218e7492bb0704796495b803602fa399c6710cde1cca081c103031508be2688b75045e49d24acc0211565255e8478757212925563ab897492a7287c4974951a3762caa4a6d165132d2526338894883930a4c0e4494b903a14f4088494994f6) (q (ReplayFast.packedGroup 6 0xc644ba82f2839b0be431e889b233245bc2ce8fd7062240644018f3481bb3fa406e8ff90d1a404433f84011e6a073407590050ada0d1c7eb80310a020dbc18683090b1a16147c7863b07b2116c16985210a463384360801b04ba1db44bb818905ee3b4493683a101b50d1e33f84011e6a406401083031272188c7398241100e052423186c50a420b262c2863a839b19fc808831908020bcc5fc82f70b1a15ec2c2868d1f1e104451d87730f1a0c5c018836f0c760f6422d82d30a42148c670826304ba0d1c06d84ae81bb3fa40e680dc84cb16347c741cd8d1a099434090190ada03ac80281cd0eda01f479a82c91126217c3368e7308663532164d1572292105c620822684cb0c640e6d01920220bcc1888f350a96008c1848bf901d640142b6858d0af610443aa92f7203610cc21c8c571ce6062401482631a76021a06ec56d1fd24044164901907c21b8c80b8335039a03740b08598839b40441f0856d1fd240647eb857b05921b8c80b833501d640144e48e7308de162c3b68323064e1d5480d86d5030607345b8826508ca1d1436546e381d640140ce8ed1011a25122ccc75520350b2680c83190591162e80c82c98eaa1f0480d4177811a2282075d0110b161a64808894705923fe407580310d0e162423c85010aa6323c05040eb928e40441648ff91fd216244918fd704da40441648ff9128e162480c9013124639cc1248479088e03ac29f855b0aa61b247c78f3502ee000c0b1830310c227aa164d0110592162e371820c8593251c8088fe90dc61a64164451997ba1ada164d01308f2111c075853f0d92182c7c7803b008239cc768844504921664164858b1e6a224c1558555229214dc80b86d908421462371c5892021162e164885314cd03ae2c580450dc603aa4a7c6a711c9251e808868f0b12480423c86c9001240644a2c7551142406a442c63f241d218679a824300960be464b88851f1e044429e8861132e4062442d0191e6a090c80883e1132e21748a48945001e22140468be4910b22140ab4945807a14723d8c6830f610cce1998bb6928717fc73648ff886e238e00f8944919b126c0b448bd8eaa3f8a2f8c4610be1160e2c1863a8bff295c2ff8fd10ba2220e7f187551fc117fe2ff8fd508820924441856d01da0c647f087550f823f8a441c4790bfe3f5434f8fe10eaa3f8c5af8fd710f23f7c266884f055622840468eca90f31a4c58785b3148117fe34c8589240211e436480091fc21d544508fe2849f089c21b85fe8103093c04047278a6a1c9a437d1d3044d213e22091c714cd20e614d88cc8c9734a40bb4509853613ca18dc31b0c961422388d2770e2d199e333883c8e1f1b44541470d9d1a3a9c1228e808a371c44386870e86ff0dfc2ee846e80af146c29280568e1b19f458f40fd805e253c2ad80fd08090e2e34186d1014609bc1c5870c905b1a0c2c3482787060c5c1e682a28b0f1b4461a449189ba25ba1c5c38b02a1076e63b80570921031e2c3803d03b6031a3bbc5b10eed159632886530ac9208e2e98508838f2dcc0e38376902f155c211818d0bc6111a408c6d709260f4426d84228fdb00f406344698c2611a23efc0310c9916b60c685ad1a5d1eee06c80db007a1ede93681de88570104215479d807610aa3a4c553084519a67b58f6f0f6e3db2098c02f0261199e00187ec8c830a4c7b9463b8b521eea31bc23505120df41df82a2840b081431c4603831a19041bf4205a4b20d641b08205041d1176015803508ba03cc04045f78cba198c2b285f68bfb06241a287490e5912be79a8ed1095e39ca2fbc44d24e2100c0018517101917c622e818c8897106c2ab88830896101a2f2c4ff110512be0b18602883712bc40b44118cd24a640bc41398da204f42588139059609bc2088005083636b22f1c6310c6e104225ac08f0c75051e25a845d0056051a2edcbdb0c1a1bda2ecc29b0f8d040e0e081031909160e22e84068aff155c2ea846e89cf2bd42c6853f0be2111a1fec8b9113211fc298915a8733232c8ba914682d316240b49200841b1a7423c83fd088d03ee2b98a3881cf024c2f482dc81670834073852b01f6139c36b80950df202ca106c0e709ce1a5436b809318b217942ed852b07be1aac33d41ef8eb2400a059c4e70d2a1b5c1cc820d001202cc30f8493104612bc0f74579803600740098e5a83df139c34a86d703dd132e3ab8c0089531d5c81c42678eae3ca2106c0e70a5603ec27386950dae0e642148009007629a462c84930c1a17cc26182670995039e07384e7041a316400f86d708221a5400485f70859083604a820d09ce1b5c249860d095203ec2ec85f2841b083427386950c6210a431f80a8841b083427386d70926183425480fb0d2a208c42485f2853f3ab43aa8eaa841b1a5427386d70926039c1f1829f0076099c25684cb096615fc10684288a33299c3ce86a88997194c31884730851108e2ee894681cf139c34a85190846099c2658579096212b478090d90b06039c1cc8429211e00ec2198e9708e6004c07182490b6e17f46e64583884615e42bf858f096515e621184cb01f6139c36b8493082200241cc8631104e182c09e87648997132c2f144b38966160a265c4cb0dae139c0048c59092617742e984ad031a15e423c44cb89ce1a5436b88d50996002462c84930c8217742c1c4ad0319) (ReplayFast.packedGroup 6 0x118c12081f9010e2d74362451980c240d473b81490932117227bc2431272089c18188672062466452544f18eaa40ca257cf930eaa3e42254cf3b0eaa3ce2243c2ad03d111ce44184678cfe074e1ed922e80cb19fc20082f317f20192065c1d3019610be3ac84a883a7074c065849483a7032c0f481d3019610bc441445d89f6281a217c02500c2231c1d043d783f23b621e0ce790eaa39da1d0d0330eaa40c20e9c0cb074207a406583e1123205f444180250dc2074a1d0c26503d10d7e196877283a7084c1af824503a50d7e058902c82fb16240be4357a06e1d5481a4213a01e1d5480641e9a04a1d54811417d888e11e41e988e50d920ebc46a8655007611ca065c0cb0e5605f406588570eae009481581ed000245248cc852c82fb032c42b80610742084c53e400b801a0d7c00586cf0cfa1afc39f848706ae0b0c160871309ee07a494e40cb8782032c7fd817d1fb108e60b2832d12ea32b20bec02504724072065c3c100c205f40658ffd046f007411c40cb80c20f040be83d7180e08dc2178985004a402c21b82bd019623d40468ed4885f2614813423780c2301c11b87ff0ada02bc262842f0a8e22e432f442fa012106444f88b30cbd08de0128061046e08e611c87c0846f40a480488a10f82023418c82371da622dc0ce43fd899a297a1ebc3c10b12301c1eb8689180d0f5e45387e10ee105f67e98fdb07ae3f7424d817d1faa10dc34483e123ee1fbc7ef417d8b1211e4223853f0d9200ec0be8e6c87af0f84367867b07ae3f5445083ef811a3b2c26783e5893a23ea1ebc4f112850f061d083b78dba0eb61b38180874319f40fd438f980e04fc1aac00911410d260c191a6868f18b41b386b083f707ec3e043398a9a1c7a177c49902910b4e1ed8683123101fe1ed807e85a300ac01d892308a60f5c216427987b61a0c913416d841605b447783a884cb0f840eb424f851e115454986cc848f0a3c143423b96ba021a11cc31906ce0bd417c8800846f1b7418c836705ea0be424e860525c6224c1479149107e0a1a118c49d0b75084e24d802509f60ff20fdcbe105a101865268060839b1ea445d41b380561a64229803b085e06cc2c7833882b311442b440658d1a01943b941078b26193a076c687032a0fbc40740c9806e1a1c0158453101e1f242c081fb0b6a1e746768159019208c2075c31105de1962042c18706c20e3a03ec4d505560f02032c78d062d01860768061202201f40148cc1114e0c9c03286870a020c34482818880cb041c79a901100c2229c19380ed19820214809807d203211e4223860b01d640147fc86a70d4a15ac40188e50b5a1ddc449888d161e455c0c4901717da01947684107810a03b4808806108f2155407b866f14810216076901100fa018423c84470c161a045728263010a1abc08386a70d4a15ac2d684671a11041e131814908c6041c08a84690223148c043408584c600a423c8037010a05242318107022a221c2344085888e0734042407da022018423c853f088e03ac8028e731192229c1f48f8f06323fa403e90130a321adc7fc886d0ab615dc4958f3480fb404403088c91f1e03b47398479088e182c346807d1e6a044435386a50b5a1dc2088c0ed0d02404403084790a7e00c428082f9129503de01687a681db3f5c03080eb200a404423c84470a7e0fa47f49019114e0c640769013048a24ec4339199132e3cd42ad82131ff103b68088061114e0c647eb9019119203b423c844707d23fa407b8ff90ab6154c0a484631e6a1abc01083030c4609040438523022103de346901100c2229c18c8fd7203223240768479088e0fa47f4860b07c6009407b8f350d5e1a9c32b86a5060623942d684670c460f3c58782410d9609e4043411191a6166207bd01100c2229c23c90190aaa03b4191832711921d5480d88d3061e062407b83490c5903b6808806108f2111c1f48fd71ce603b47c7901100c211e429f80eb200a3fa41219019046e3fe42ad8f35060621dc0884237848605741aa889305f2452412340ed88f2059419688d901d9084e012824e839b11e4223860b08ca1ddc0c686570c6a0f92042c03707c218bc04288ed0cad057621c820681db325c0ae406180c20cac030856d01d6401480882f305ee0be4076831f0622406479a81cd2026084c7fc868700620dbc29f82371ce61f5c44d882b0222099211bc25300720edc0318236842703ac802856d086e084c40141cd8472018c1d640ed9fae0bcc17c80610ada03ac80280ed202611ec2098e7281db406403086910fee00244a240dd8c2217d2030c1cd01ba404c07590051fd215b4808858d0af616147c780ed1fae0b4c11d8ff90d0e10041b78f35082218ec0308e7308ba3b4400d8976847703ac80282d3203210dc31e889b22de19b479a83110a021a142a4901481db40442b68fe901ba404c0e680eb200a09145b7893b01da3fe44338441233239cc80c89971e6a08ec525901485a700a40188e731ff2111412480ec839b037480980eb200a3fa42b6901106320bcc5fc82f7039a3fe4169868700620c44184836f1e6a155c2a9858d0b0a3e3c20880611ce617c4676874080c300540b1806085a703ac802856d1fd20374809831920220bcc0e68ff907c23f5c122901905a61a4c337901708023cd44cb885d22ae45243eb89251ce6027c76842d381ba))) (q (ReplayFast.packedGroup 6 0xdac04883e10bd622a409180cc85b31b5453b83ca85af02441b5891505b20b5a0a9c3db0b8503360668153001d0ffe2f58781258e0da41ff87af067e0c5c3e181828c8f1c24436414189a20aac0a0892487671334588415d8872005c27d874b113215b4456815c837b0ecc20281bd0c8d1db6010848a8c7f18fc1d747458d06100239fc5890b011cae21083ae8e3f15b43e84379924a01f4436856d230e0de42234713907a000c40546b98b12153c35c847889fb1624900854f08f2198c27e88d48e1b19fc3468c068dc7090c4cb438f8d1e0e3a36dc55b23e6051423c456186a61582358c6b105e908a600e82288d9b0f6c90a89290e261ec20b5c3db025a05ac2e143cb8daa08b41cac7ad0c1e0f2a0c0c3670302002e34686dd0cfa0cd41ca800a88071b541cd424f8482093a123c683080508a68eb886d0dba0d9c3e082f506320be411482a5048d0ce626a82ab06711b2e34a807e8d93087c121870c8b231a6413c41b383661a642c840ab81560002123c24722c51b063678367052e0acc1434697806a12ea061c29301860baa32fc58d088d110e0128442897712ec01e865e8a5f14bc312467797a6226a32fc4ef108a09ca32cc01f1dbd193e00d8f4684671354119463d80363d02221c443098a124c317c4990d75158e2b18fc08c4710cc3f3433d90c621b44d0833c8c0f0a9406c46058bce47ca2fdc24514950ea61d4820a8bcb14fc46d45e385f233720b5c32d02d516ee00b85b78486475c436822706320bcc17c895e8ae310e42b8898a815702ac8b145b5852644922d6c543126d02ae17c80aa88e3091423845998d3217ea2c9c6db1201151e04784d30fe9138e015848489130b1c1dd83bd0911122e122805c89132efc6504471803a0a4c2444079806a01e2227cac90bc9112e2f3844708de16a436d853b000a12c42f1844a87fb152c46d43ef802e090c54343d7811a0b0c5d14237846e08c42174237846204fc0f44231827e019411882370eae1a4c81a42378d264082118c06100ca08c411b84cd0cea0d9c3d985bd047f00748f3423780ca08fc09f88571fb208dc34d8fea846f08dc80e423180ca08c43ab8699201908c609f80650d32401a09fc23100ca1a6c09f83ef119201943498699079e08c433b866f00c2091410983fd08020d5c25784cd09521e9422787551cee256401583d6889f00844a6903887fb08c424a83cf07de0194349823100c2113c1fe8356889f1a6410943ef8462220a1e7c23f0b1608c60308065047e0fbc1e78471046219d433783670f8218b419f869b1fca1eb42008387062d08c6012848b0d2e113c1b3837104623b32245c69b0d323f9c1fe8ff088e30f3c0308065047e08dc1f743cf847e0184032869920120fbc2388ffd0d2640a4266866f08020f3a238c69920121a4c12b902887df3f6c33a866f06ce228431686991faa0fbc7e984010d860e1c3d6444f8d2e1a547f343cf9e6e09fe010806e84af1334489853f019508fe3468064819711e412b846e80cb019406584e30b260f6c195823d0072260c11f8bd704fe247c178423d865608f417982f70ee60024001834b06ea0d841578d33046a19c4938840b0a3e16dc23842b58ab611e48f982578ada16f48bd41ef8ada2142039c56d00e61ef2065c06104ae151c03285931fee3f4c0f78819056a3e347ff8573099a08f431280390195095e2a38065091610342cc83cf065608f417982f717f200e43b982f906c21dec1a582af031234cc120825716f61914303844e8b3b171c8f345998a8e0f3c571448b80ca151c1e7893d0915164e49e80648ad30a4c97145478a8e01942e881e88a8f138c032832b0c8625d445344e3890e0192251cb6722e2014a243c32b17ee0bdc3b983610f1a062415782571a651206266806e87d720bc8f343cf8ba201921e0c82f09010e862b687d6849b093443188df07d624ba1c9c5d510650ade26788408197005c737406580ca032c09fcff50eaa3fca065c0cb00ca25aa065c0651fa2032c7f5813f04f23fbc7f983931fce0a4c15b43938d3e0d541e042b780c2315c46488d71e62156c8f9812f061e11e42de85df0baa06242b6857b1472077c0c6917b1d9a03d47f882b709c6036a09fc0651fa2032c0308fe5180e2284004808d027e3b347f384cf0945074e21b84150726227c29f88b30fe611ba0b4c49d02d1032e0328fed019625ac7f540cb80ca01847e883e10196121c7f240cb879e26147f7406587420194065842f07c6074c523823712a9122e3ac900e889f1d6481640dd805e156c8f98af508f213642c280dc878316242278a408743032c2a3848b07420d1c0f443a180ca032c1ed80610ad20f04015858b048a164c0fc83a1042616743aa85991db516760308ed90b33133c5258a0b0e71164e0158683028e0dbc2ab8553031a161452043c1819615a416983a107820a4c51e458ba05a1d5481545698ad2032a2c0c87908f115a613c86dd0691153626688148917032c032854700c214b40f48279091640842a4c6d50759122e13c901f203a091424545479fc222f41a3c279068e074a296c5890a3311e4233c5531481019603280cb08ce10ba27bc04108b1121e33f922e88e702348b44065819611cc233848703d20f6c33f84011192019418c83231a6e0b4c62184a90042084c27b85190eaa0c0c73c86230056) (q (ReplayFast.packedGroup 6 0x1d4e0158bfc8b5f40f43a9903b003e233a22cc00500121162135c4d11075033e13580ce81f3412434290c281db16bc32d80f8819303b406443cf835e0f3a3fbc3b5045241c23fac01f175d065e16581968dcf3e9c1148f96808f011c02086e6847f173411f472b8d4a11ba34ec6750a2910a600f84288b1303cc0d645258022003a27ec01f0f01096e12d91ca89c301042704429893a4622023c429008d0ab68ee8ec481ef435c3aa90d4808f03dc156804682fb007c82b40a18bd2024c29d40478852011c050852501421a541d7817c808f147402344e5a0de10863aa906c808f011c34c85890dce480423c8009024a13f20adc7551d4501ee17c8600808f01ec09f815b20d63b8c7cd904f008e40fc2c486e7114e00ec18c8e7f00322c22023c69d0fe6011a0adc07b127e056c3958f130eaa3c420adc4e50d32009427d889902b6162421044e5a1a6423437383ef00763a52073c30b01ce0532214c6990b12480427284790bba2dcc21488d503411fce00f801d209d1f0e7cd82291f511cae77982291dc501ee156847501ee01ec39587128f5f3cbc0108fa48e7f07042e6881a8143162423c80a110f11cf6223894f08f11cae01d86e68e43414c00c8e848d73004c72e451980363d32156c6990b120ab428c4659a0ae005c74c463f803e006c75f45e1803a19622a7c54f1c9e0084726454f802e005475d44df80263a4a233c687080101ee23a807b01ef162434c847901ee0ab423340f781ee1782218c21b1aa20872174c0310da60a6c2cd83b119720ba458c419587ba00ec22981950e7a003c29188ee851b1b4c14d8cc9076105a690991ac80f701ec0adc3550dcd049e2688aae81431a543e18589240218fc35c847909be15540ad407b88ea10c405084750d3210c40be807b0b120a340b481271dbd0a36218847500f6153c14683a28e231d54783443180f610c4226452d8eaa3baa218c07b055a153c1d1cf070eaa3c12050c5890d321c4423c846709f901ee03d858908f211d434c80a102f90a3634c817d0b12049e14684010a5901ee09382ad00f60e4682a875520ad01ee2c484750d3248042de807b07a613ec44c83a280f701ec21841278722153c2c482ad024e229c18c8b090c17439c3aa90e88a4b16241ee920f075e0f4c31f43918d321624156920108f2182c2de83910f5e15aa226ceeb0eaa3bb2210c3d307450fd67d187551f490e461ee868f088e11e4305855508421492146c589240211e40be85d70aa60fd439541cf89a222e4479872116b106e61b2809118de0e444818c04824f049c23a81cf037248042de858908f217842a988d323ce113414645e18e7e162423c86990bc213f23d7c07b11a91c4623c85e18aaa2902296c695088e11e4296860b0aa61082296c44708f210a430585e111aa1c440c643af8db214521d1c479154610a20dcc51d039e11d40dc869902fb14b40be41b98d3206e42c486e7240211e400485bd0bc2479c26283af11aa0e8c388c44d0cad02863008375014106e60b481b9212e1d5484a45eba18e1b2c861454f8b12480423c85bd0a7e479c27d84c51132272c1d743698bd60da40c187ae839f073c15680f6871f16f463940f78b121a0407b854f0f160282106c49d15b5011e023820d0fee15b459a41cf8d3e0e3c0e745838056160a2fec6d90bf91b262a988168d23007c4c7454783ee1b22243c691090d071e0e38406879312c4416438b89620e2a1a6c35912f10b2e1a683c882b70b2c0ad4527803e2e2a23bc65108ed112e3418546885f1a0c225431b885e07a215cc1830635097e38882f4836b0eec0da422b8456097a157c2b9055d135e29384d683b72e240ed47e78da225c20c9c6310325099634682648fc31b4c41c47278c161c9a387c4b10e1d1f0e1f091f68f7b0f840074713803e20221a8c6df06a11afe34c89668c2f00645c645958a6a1652307c01910b101c636c80708b6317348f343cf8a96044a0e7c475039e049c77b90bf0b620f3c2e68169212231cc85d86950a5916c61b280910c02261c63081692122100422bc3170706115a28ad2c90a2a0e9421f41cf855a073a103c83b15b6131424c8712839f1a3c23a83e1039e081c2c483d30a4b221421442078db2261c35f41cf824e1a3c1f081cf2076075c4669044839f049c23a868f0b1213f422386e708f216f4004853f039e0f4c29282070851073e23c8475039e04962f083650c024b2409287c5034514968498c731ddd13d618c92c8840f10cc3f1820688631a3c23c8447085216c42f085d7086111de307831d08dd0e8e0c685d708ee185c1d143b584521ef483981771dca13443e140ff80263a02038c69507ba0ed427a8843011a0b0c0208c9301b20a24292807101fd1ef63de866b17b222842898367001225223dec2290f7a414400f822920b61ef48288437093a207a3dec22920b61ef483984cd0f8708a433581770f82144c7728319065a08c4155891705991ef636a83db242a1a0c1d644e189c220323d8c0f3010d016e0b1805a815f02bc0d5436b86d608c23d6c49d0f051ea61ee91808ad3129c2b4433d84860cf23d3c4a7052602ae01380aa8f4b07243b189368e8f1d1c151424f89f622648b1824f22cd1e7604689a28f0313ec45c849d1832231441a477b87b64702384c67f084d170e14984a70155048e048891a819b) (ReplayFast.packedGroup 6 0x10e474480790a21121e34d84870656190c4ba8c8c88af3bb4209ca751f490ce60b4833902ee0ecc19c86dd081a17446278036876b02441b2860118c2115a19cc3b506720ecc0b44339881a08f401b867f076a1a34598903f06723b8a11ec40d090e104c11e41e1919205a203ac993080201d419482f725922fe40f0877e876b0ed42ffc48102d10ed63da840d006e13941d5c67f16610e5e0468b76871b004436f809507c20e5c1d5838d07690f9e155881707ce25022a2c5cd149d13fe24e87ee87d702540a983b5823615e21d9c4cd08ea0fac404411b812a00bc2ad811b104647cc2a285dd0bfd0e362f4838d19022d8427f416982d2007c1d9860720d641cc1da81770a263ba43c38fde8c0f02541d9907311422b721dac60707670ecc0b4805f02ee1f042e88ee50632410400f8b0884430ddc1828c81178a13fa0b4c16920e60ed483586471f4215cc3de8ee9099e1d6484387c10a260c641108fde8c8f0cb432347bd82ee2b72323c7c115b90ed60b490730cd62b720b4c3b520a2191c82787fb1dbe05a43ac87bd20ae144c7e9416982d220923fdc1771049191e1da90510cd620921dac6590dba0ecc0bb87c10a2619ac40a8ee5046e419c3238f9d03821c0c7408413189e0ed2323c319065241043fb91ad0cfe191a1d9c65902ee1f04289866b102a0c6411b81690ae61fec2e781c11dc505a63358513046e1f0418c81770ba20cb47cd8ec71f2a05a41d94833930e4b2418c8647235920b683787392105206e21f8ca318d50ed683883b52081187e00d8f4a86730ce40f645078c3e141c1c5805709fd1b9636f809507760f1c163837c8c6718cc37285f2902b133426a8ee29013241c31284cd1dc51fee2e4917a8f6f464c33043e7a39a0f9c3db412185ea04840d147b79162232a06fc00500061fec3db80de8f7b172407d477f99060c5a3b7c01b09011d3690391cd113e22c43a741c5838a1d344674743893e006c0e2471b80261f4a32cc1a500bd181e56e907283871a341af8165025a1e340e145119e9647747f1423d8d3608f20a8c1db05ca0f1c0a8870e89671f041b7876f0843154c469441f883e10121aec34506b90a862598810809712c4341802b028e1b242054037806e121482c4037806e012c52a82a120d2413c21b83e1207e1a4c210812f20da1d548378c570b024854187818916da15b43448743063214441528d6c884341a482784371e86008c44742a18d26108483786d504f20d22025c2a10095146e1c0851a8bff2dcc0958d290835012e025871a828718e41a88353028516a600f903a8aab14ec211806b8aaa0dfa025c04b00d619ac1c884370cb20e421eac4c5119d012e1ea866b00be02541a8804b0b7a00ac02a81530f7a17fc3aa8fe31dda3e942d4824b1e9517fe1a885bd1fc23bac7d185a904963d222d4c6930c720d841ac83510ab604bc1bf85450bf9012e25d80950cd618e41a9804b20ee3f8c77683510b7a14742d48fa4809718e41a984bb012a0f8c025875506a216f474385ff1dd61474054897f0b53012453a80110f790f5633586d70142017a01bc037109600dc150c66b034b1d5c3ac9088806f00dc15081a507fe13920d2c03701ce0a82049c5e908de111c2d480930aae06941ea42a19092419a01bc2a1006e4164835906700c216bc771906d0a4a14747cd4525855613540e082cd06321f0429245afa0da05dc292c75520dd00de01b84858cd608ce83280e18eaa418a01bc03700d719ac02fd07700971d5483a4037854219ac417804b0b5e00dc2428753006e02541ef82328097121401b83df011e01540078011009641e474284410492233c02f8b13098a0384303404b87be00dc047800f0022121408d804b1fb63d140d787f1108e18e4035835080970f7c01b808f001e121402a804a890b00dc242852520a641e4390c4370cb3007c44745258a4a16be7ed8ee7103614747cf4525812a19641ef85250a3a16ba32cc3df026a20b404a8658890b00dc1ef808f090a41e48298659886e1962242c4850e3719ac3904659801e004444745958da2023c24884b3092512161ef8037011e003c0088659006e023c09a84850fca023c31c835106b20d842e980f10646229c2ca857b06fe12442c44659919216be4068f96890b0f7c01b808f0467003c025c0110b5e1c6a01bc66b0012000c025877f090a20bc33587210cd6202401b86591dda3f8c7d29083038208ca32cc6590a5a13541558755102a3f823bfc66b105e19ac39080350cd61dfc40cc0130b5d19663aa8fa28097196402588191d063f6c83c8ee7006e135415588151f3d206640c866b105f421c3aa90849033202401b8819105b3f4c7cb8edf103713541558814903310dc3358809006e20647768fe3102e3e9240cc0370a5a10dc26a82ab124e1d54645481789aa2de240ac63906a20d4c2de91ce901b10dc447404b8096202628e804890071354155884e8cb319ac32c8721a0fa1d5483d4659806a196474290530e4211044474659806a196438dc66b0efd196601a866b0b5e006432c86a98eaa41522d7c249088213ec4678b1311c21c6c35442a1854240fa1eac49107a90a8615085af10111f4e220874a8b5f1f4c40142a18b5e0a84404c88120810a8600482a11007412c400c755209116be81e90471dba135482185af1002004c61548019cf6))))) (q (q (q (ReplayFast.packedGroup 6 0x8bc84040fb8d2a0d9c18782d3079500de059813d027212c41e4866703b6028c1e38190801705f42438349006e029c82086d5075a029c335906700161fda01bc349006e19ac1c680a70daa08b407d8181014e1a4c267823903a63e5a116c5bd0b920dac116438d869219ac42540378692029c0be8487006e4104335906708061fda01bc487069219ac01b84cf014e1b5420686cd0ada1c6444f88b316221454118403787b6029c2068709006d0d2632c817d871a05f41f486dd0692011c1f086830b42100411e43e9871a0c2a1f2c3e10dae1a4c33d83e506fe198c255881087cb154c1fd881082371fa408d439189d60c121c6c0a707221b5c23a817d008e121c1c64391814e1b640be804707c2121c1c883e507d2483c0a286cc87d3121c0be83e5014e1b641c884cf0a3a0ebc09f86db07d220b47a5899111710fa63aa85cd1e92092c7d143e5814e0e6e34181aa8723011c1c6c39b006d05f6023817d090a011c0be8391019a3f5482c8487207a4134295851d0f82175c18c801f1612231c5789061071a417a1c8c17d0617011c119417d82fa18840be80a70722413c267832707c24854243851d0f820d9c37383230d6207041854391814e05f41f09215008e121c1c8803706ce0994358439182fa029c36a8349014e1ffc2b6849d0fa10c2e34983e1066a16a43ff41d387ca3e7a0bec391014e05f436b8475008e121c01b869f012a14ec2de83e10d261b5c33d830b0a3a18e41a9801f03a61d542098fe283a73e8c53a8a2682fb05f427280a7099e0ebc09f81d30ada11e429f891283a71f4451c849b0b9a420a0bec3e1014e1684370817d20ae1d544ee417d890e0f840538335008e05f423a803682fb029c1f085a1090e0cd40238987006e04fc26783e920fa05f40e943e987d21d54458907b22ae1a822f0d1d5037d02f605e83508baf3e740238f988ba33c343aa8f0a8b9f00847614125824a1f022c3cfbf0eaa3ef20adc15b1d490dd688a875522250cbe32a84c2865311e41ba8774833f0ca417b8447033e0cba283c5cd1471047634e82d280af011c36885070d0612c4002811d0b0e015c36445c3803a270c4b98af08657011c28e8fba855f0cac34d809519aa1b7c3b982f305ee0d2c15782351a6505563ac8154836f18d40f140a38146015c0db4145828a115e22b846e837f22640df45a98ada22fc5b64575804e09322aec4fb1132010c21b85ed0e9514b626787388a4f155c2f38c5c8a4b110486844e39e3e0cd479144578f56185442643ff899e16721f9c67108010fae752843921ad0fa6267883a87cf17348da43b389023c921cbc09509c50ce600e8338871b15b43ff437980be3d1a19ccc0b0a4d0c9e066862104610b360108480849b00742e1423d80be41820f0c05f20d5071e3fc84410499071626681c48377133439c41b78e1e1ba405141a780be41ca0c9c05f210d05a63ab910282ab1d5c75c413b894e1aea093c4b7048d040e331878b08be157203ac43708723a8202fc71500ea017c0238f41024e0ffc7ea87c10c4218b40bb831920b2040c7708be500da06dc31e84d1035e2c24517903d03820ca47cc412780be011c38a80750465017e38a812700be1c540d2812786ce1f0417a812582060cfc18b411f90d6416a058c08d00821b7c27486f717b61be4634842b03260fcc60140a782d201d408f9053016205dc3358ee920d6007c24e80a6823f01d40b480b102ee19ac3168ee920d6040c36d86c2820705dc36e83bb078e19cc2e882c6816320bc03ac1690162055403a84cd0196040c09287c1114218b418c800912da1c4c2f0811f0ba216a41bc82ab0482188c43a4125820601d423a8155016205a409381e1024a04fc09d809b14de22c42b69149114e0c6440091ad0a5904ee2668eed2096415c1f38fa4824b049c06580912592180409283b4824f032c23a817d024e04fc537856d07d2111a093c01107c202442ba8712820701d40aa8169056a040c36e87c10c5a17443618327078e0b1c3394103816205a403a82b5081a055423a806d01960784357823d076a2f9409f81270136173453788b1116a15b441891490aa2229c18c813b02061cfc29641039dba040c79e413b9d8e46b47ca4127899a3bb43d7904b03820aac09389e7059a481c09d889f228d01d60aa80b102d206ec06687c10cd604fc18c88151dc61fcc03a801b1f363d0c0e0855b034e173a0ddc0b10376007c1c841bb82aa02c40088169081a01d40dd803708da19fc3ea83b5038e40fc7cd8ee320da149409f41c786a2177420d81c6837705a4058840d071a139203ac169016205542068075006e1f541da83eb00363d0a0aac0b102d2055400883e103f21c4c15a857882ab05a41f08011072e07e420680370e261f542bc40b182d202c4066866b027e0554240866b02ee3b8c2e8903f12421f0a0aac169016205dc33587c106320ca41d981ed1dc62c1c81f4125824a0552058c5ff0161048604683e122d20d9430081d90376068c09085d702f502c627280b1081a121c01b869f02d20d4431c85e90b7a0d4c0f083391662181c3aa904914522484775433988ae3f8a058c4e5011a103424380370d3e0ce40b483510c7217a42de835301622cc2288c5b30ee102c61f085110c0e1aa4058875523ba129c7a486bb00f23a1a303c755144d14461f09057111e) (q (ReplayFast.packedGroup 6 0xf2e1f08bcc87931a0409483c916623d721e4c143078f1d5486b43c38db222aa1b5c36b07c204a45e6839486d704a43b3895b09f614f445281130ada2fc48a3836b0eaa0f0a1b5c3e102ee0dac78143c3a1d21b6411743ad8eaa3dba1d4c75521e50a462a5891084b70624148825a873f1d543908f80872b1d547b2438d92b60dcc38d4387817e1d2c1b9c53d0ada044e0d78479088e14fc2de81130e3a47721b5c681084d0d260238e9c8687011c19b433b9d8a1d547614191832231fa19bc755219d0cc67b287551ec50cb639385110ad50ca67b787551ed90c56879875521e10c4e00f801b1ec50c1e00f801b1eb50bf600f801b1ebd0bee205927108c2106a131c26307722e6c2318149100e21f442d42d9885e149c573426d8a7a468a094c8bb06220bcc1cf812918de08541368626825322ec18882f3005a31bc09442cb87c24832154c755201d08be1f0819882530d640948343065a08ba13bc03b062200b41ee919b05e903ae016831118de0c5413b80eb045d0a9e14a821905b60a12117c22f025109de01683130596086a136c02d078a05cc094423f892e2c6432e8d11175108be5d385f8844710dc3f741fd8032178435b418584920b620b6c367117505a626788fa827f0a6c324411b872a1eca03dc07b045207340bb800880f701ec233811a826331d4343802f043a0c1c8cb411b80f6156c01783db08de100423c89870c62046c23981f909b218442fa88eb0c71046e03d855b08de11e4318856d0802261c33f86830cde16f4023802f0012046c2fa813f0a3a04bc2bd86110c1a0f0c098840505f210cc0b4816d048a00748b3416d808e3c2487c85c31f6d05a620b889f114a22cc8ea816901fe28e423f849f1e3505a649d83190ee503fe8878755222101ee0e6807b012a134c36f8659005e0f6c28a8639025e313c0b68079030e08b40b48cc509320a3c0c2823901fe21520c2c7590eae08c40058471227505b603d86df189e025426986590c720d3436f812f012a050411c89650676091442e9157229214dc1128227124a0a9418c87bf0a16331431b80b301521a4c1728c93098a208411c8415045e10cc14f8331010d05060a0800a82d300bc5fe86df06ee2dcc25a816909da1aac19b865b083d05a61bb8b7309da32220b3c6df1035050600e8258824702343d4407b80f6030e0b58ad280f705a40618659005e0f6c0b687bf15aa01ec0fc8965055613440a081670eaa1cfc87a81230635059e0b390f6828313441558833063605044a082450e9a19fc11c416786da060411c868302ce449a03dc02f053e090c00b807b12ca02343d481850eaa43d426681fd0b620c6a0fec365023a16d41114185853e01ec4b2802f011a1ea400b8243225a389471490f7099a061418d8a3d12be479c312841d119e0dcc17e85bf0b8a15bc15482a7087609da0c2c365023a088c149912680f7090c155814119ba01ec18d416d87b61d643ab8fcf2276061475c81f91e520aac268823f220615cc0fe816d033908fe1b6818100161a0c0b38230830b1d5c3ac824307de3ca404687a9220613342b981fd10de05b627a831a82d71d64674416982d20f6c0178473018619643df896502d6059415585e3053d05a60b683db005e11cc06187590eae041c0b5816922763ca44018eb882db05b4005c759001505b61ed802f08e6030c32c816d0eb21d5c0b2913b1e523ae417c82ab19b9030e0618ad30eb233a4061c18506520bec06186d90cb200bc1ed81f90eaa259428a9023099e08fa0c2c65918860bec2a3821f04da0ca406186d907c60f6c11c8755053e14549079023088206144ea85cd168e127c1f88b4e86530bec62186590d260b4c00e91650651030e06182fb1042310c32c869508a6248c01d82d1113a163c4348683098a0cdc63d849908fa22bc8cc833b865208e43aa824514964492194d1210bf6449a061c2fb10421b2c03886590652259414f875501864492194c0711d5a449c0618f1885f71b6432c83db0eb21d5c9078515003a40e43418a5d04610b6607186772449030e24f80c282db0f6c017847308c605240b685230751028e0518b89078e0cea127c8f900821a6435f84e1031908f63ac81688473447c3aa91208447088c17b42318eae2632117c6930492110417d87d6845b07e425d41398daa04e2081c68d020502c602380b0832b00ac0ca41db808e17da07fc01d01fd074e19482f280971b44025405b802a016a0d9c01d0c9d0696053823c8323197423b4181808e06ca0bec04710e504f62439040809b0094127400b8eae44d2004c00900163b9402680471dc2029c36a84871dba18b43e08319027a3aec36187d90ce621b441f413d8012002c772804d0f8218b419f813d008e3b8405386c1061e1da209ec009009a002c77280471dc21524053404d80121132005c729001305f4005804d20b6121c82083490cd6419c3fb868f0dba22843f5800920a2007c3d6404d809a121c44040fba3260142026c00b10d60694335884b009a03ec0d24139a42a169c16c40fb8dba0d9c17a80fb070e2dc207dc7c1063203ec09c8b09103903ee1b382f50f820cfc335851304622f641a280fb02731d5c00f905481f720a42628732809b0694335884b034a013402f881d0daa1a5403f83ac809b069407d86dd0cd6144c02682310eae421483d85910556) (ReplayFast.packedGroup 6 0xc340868103009d026e14c80590d0e00c409481150232043408180590252013e04d80c28027004c02c87650d0e2cc40fa80310d0e087c0278cd10862025e1a783410ee9013e0f9829503ea240c184825b03122efc3ba401380b21d94009804f00b204a40e88820809f016400980310d0e0f6c10f804f19a21f1c21883411042358c13d82f0809f0164343803102520454009821f0612096c0f7804f012e21fc1df82db04da08d4143808d05da066c0af882084db19d41af410386ca040a0f7c25b02520164343801307b620846b18675053e1f7456a877303de1dc2081c0910351013e184830d052a01d2009c12900b2013c136829f0026040a141c29504f631540c441038d0e00c406187bf0206133462687c884db310c027c059009e030c11c87bf053e1104124854d12d1096e1808c8e84af2b842a1810483c70c245c741db80b21d920eac6810612098410d41d18d1e1a1c0ed803109ee1144250883d0f921594309830111aa12fc48584c081370c6c3ab82310136297208cc4c90bdd04562b28115081504365cb861b0815026604c8f7b0eb23e2a04cc7571239016602c809906ca06e4630926d07ee062414a8c5304e20fe40f140e98d0a096a04dc01b0026399204cc30d06b501661f080590d0e00c4280830d0612043404c805900621a1c28082f906de14fc0238129013640340b48f6c8137026402382a90132011c02c80310d0e140417c836f0a7e04a40b483288133016401886870a020c2418683e1021a026402c86870062046403083e101360744818849f01d2483c81a411982320dba0e8c3e100c2483c0e880e9093e13c20e8c755206d026602c80310d0e1404184830d07c20264086c367021a1f020c8c6872429026602c868700620dbc04c8119812a0d440a681190e91026602c80310d0e140417c836f0a7e04a404d81d103220dbc29f825707c202640ea920f1f0d07561b7853f02d1074602c809b00621a1c28082f906de14fc1f081290eaa07441368f85093e03a49078f8881d31fbc1cc84330ada101c3cf8446813700c4343850106120c341f0829b0da6075428483b10c3203a43568b190e4a06241b084b881331734266917b013615b4458844722ae1e7c04c426d80621a1c1b7853f0a020be40b4425782d23dd20e8c1691eed06467c5816984da256a02cc047025201640b48ff71e6606443358061093a294c806419182d2011c02c821282d30f840c88059025207dc0e8802902d2125414686390506240c1b0829104ae289c47f903084af007c4068256852300a4482850106120622146c01f051a223c21b902a851b0a3421b82578eaa40b20e8c04703a2016412b864502521d9c447428d80c21cf42b68417113645bc3fa425787c21a041e181d100b2095c598806084af095c1ab41d1892a01661f081910252011c02c830703a205a439d828d1eda13f40a190f0851b011c09483ad0522050c2a5804712b624dc29e90ef079e0be4167422b8eaa3c320e8c129008e01640e8822b051a3db419b8143008e43c219bc047093a0d244848aa711722b6c87e428d8d022cc402390f1008e12741a4890911722b6c881422b83a2011c86641d18252011c183822b03a20cdc1a18e611ede3da4222824906d63d9c31c8351040a1b7c1c08b4b0cd20a6c167828d19720c2416fc2df09490dae2e684288687011c2a58d0b02863a6c3cb90ec845704a4023868106860eb4023854b166204141d4405987c201640c8c88d11420d9c3e0862d000a0c24086c3cb0455016602c83e102520644086802903f20c4c1b58395101a3dfa1cac36b06260e1c0a18b3b086e1cf4452910f146e3c721b5c3131e0a43ac7b181430a8a4352086c19100b204a43b3810d06d604a43908f7e86d70e1c21c8784821b04a47b181290ece04344ad81ed0a7a15448ab81130ada1c641e4914707ce0d4c87383711e0906460b4868100b206441b58b3107c21a041e181291f0e39943078f7486d704a47b141918d022cc402c819102521d9c1b5838708723a8a1b5c059032204a43b384fb114a22e439e856d093a225456d8eb883231a0459881290ece13ec45290d5017e14f41f086810786044c2b6914721cd01661f08059005205a40c8888d06ce1f04316833b861208ae1db81fd83aa0ec425c834504550646094805902d207f41cf814303fa152c09483e100b200a40fc816906761cf452989370e421264886819117510cee685833b093a133c3aa88fb1f0107f6094839507c2016401481f9025207f40a180f683fb11d439e856d03fa2fc438841fd925a141c31f41698d022e6c482830d061201d60c4836118a90166094876706d601640b481fd0cd601d444741fd825201643b381fd11221daa0fec12906d601640b48767070e050c03a41858e4a123a0b4c1850f8205dc316831905f2170424e816903fa1f3c2678ec082d3127473181691c990616685839e80b30dac094876700b204347ae83510bce0e52086c3870286149474a40598ece0fa43e081770c5a0c6417c80591cbe3d8475f8441030901668eb80bf10da14f41138113035e0e1c2b6810d17e2016472943e988ea1cf42b6875507933a6438d90e086d704a41f0868107860f2c1b583c907d21d545988f7687d30f2c0948767070e050c3aa83ea879311d439e856d1a1612741cc87551f110dae1e5836b0791))) (q (ReplayFast.packedGroup 6 0x49c262853f08fa027408741ef86da07ba124c3e308a208fc11a913905d60db41f18451047e08c48b242358eae011c1b683e308a208fc11a912d1d5a0c0c4af4231804208c211fc00303d6210c004423d9d8a01ec78342359efa01ec86e42318452009400b822d9d3201ec733421b9e5e01ec7da42138eae42b20ebc02b08950756001904d0452433a0e8c00320ba08a487e413385860dc40e884bb09de042409980350879074604a84bb04e613bc16183d70b2600d439780d90e0214a20d8c37f00d615640b5818c83170f44478849282d7108c66641418de20f42054c75721410196026806502d605040c580a90c720d6409783450d260d3466282e51926131404a86fd06ba08a400e852b0eca08c42978936828305ac05480950db21d5c295822902822b843b2869f0a8624dc021416b8db2310c04a814184520502032c16b009b086c032804d0452208431c8353012a1b641d7853b042e16f410991dd0651063e2bd8602809b000c34980a90c720d640eb8229003a0d4c04a83df0db20ebc0268765063607640e88b3b15de1fc411c88e9131614e41048969094e0a4c49b86911386238c37780b503621d8c21a84c70f3629d42b1404d80061a4c054863906b2075c1a980950db20ebc29d851d0b7a085c0ea81d1009a08a43f88847031e0874116875512ba3b0a116cf2f14ea0ab2026c229009a12a210bc0a90c720d6404a86fd0db21a4c097855509b617f20ebc6d907ae0b0c27782170665013611484fb23ae1fc444c88630a7201342ae84a705261a446549162809b1d544998303205a013481941d5812a14ec2de8229092a4774198406580ca03de114831480cb086c349822901ee030c0f283e101fe075c032815d02b6009c126837480cb08a406180f70db20b2c34983af000601940ea821d804a0ff40d788c10ab9086e03d8c43043602541f2822904721db404c421b988601ec11480ff0eda07520e8c245106e243a08dc4a7052602d203fc07f000608a400e84fb1132017412082450236074413284550eca10cc3fa41d184521b64349847500060ebc032801d00ba091410d824303a208743b281550aea25a210ec3e100de1e042678e99174a0e8a10dc4fb11721d5456d821d0596127c02141d180ba09143f8853909f62264114821b045a1e040e887dc845b43948b08f64843713ec45c82290eaa086c10ec20d0ec9086e3f88539059613f402191610575046e36c871504720b2c0378689098a133c05c811a80ff000c36c8c4f0d2601fc03d8475075e0194114801d0fe2017429c824504363e048b09130843713ec45c875515b6127c89742198042017210bc4250e8e1cb2108c04703b1083e023819883eb3de489486e31d5107be023815483d7000c82b807b0325047e08f822903d308f4410411f8006047a0edc2ff0e590766265896483ab3ddc3aa8f7482370f84370811b0eaa3c9402181aa82ab055414f41d1a24e21ec896419b800600240ccc2290332000c00482290eb225920ccc2671e31062e114823c82d708a40b5415187b61a0c137838b041216840a8417b80061962096c08f0b2a174c3f340c795ea163432f80c70fda07644724129803a187a08dc4e31e4d046626788a511720f0438c4115895611a417d4103893a128a074c69703d502d600d88c2813717741c8405987be08b2001c21f0006016434286cf06ce240c14d87e109720bdc12883a506820b6c1a282c680b3000c027c6dd06ce240c08d4013930e0452003c3651206026a001c00305361b4c3428007198a2704481804f042e004c107404f8d0a0c2416f8618800f000c14d86d3141a0164094804f000e095c061400783d2030c24e8006812f1a14369829b005224140f183b9043a0c3430c80e9047e0d8416084b8809f0164027800280eb02d40c5404f8d0a1b4c14d876507b613cc2ec8c4f0b4212dc68882e88027098416740038026000c03a81290d02016404b82a5009e1e8408182310b5a2b82081c3e305fa08e43ee8821000210dc8b7866d0abd013e027801f053e08e41248b1280eb04a400189870026016418d80c307c61274003875704622b841898aba800f030c1f182fd0fba13ec52988b915b644b2001c11900061b7c1ef8129002601646b181990152001c027c75715c21d6400587cb1d71001e14f87bf1042206411c4003800604a400980590186001c027829f0fba25946e088a511720adc41080a50cc21efa003c36503721804964812d0f8a194431a817b0205000e009819b011a240c09480590186013c14f80030eba041c14a82b110422e8c30787be8007016414f801f00ea000c003920f0f7e183c41086990f5901d6094801f00b20a7c56a87dd03da14340e880750612075410d823904822a720e8c2950432090412e8a9d0471066e1b289030a2a026e630828304e2314a009c0590136004a0afc66302f1004e009811983c6241401480758a020c3403a4115920a06e4481810c80270164009809b8d0e1d9204bccc50136084465e4013802600c40ed40138026016404b87648137240c66282d5052a1d0204bcb31013607d410f8097077a2efc218825b0ee9025e0f9829503ea240c38b8189012e086a04dc1f3052a07d448182d506c20624184821b0d7a0d3c3ba40138026026c0ed410d86ca4b2463083a6813704a402c86870062045404d87c70232) (q (ReplayFast.packedGroup 6 0x42b4093819b8eae4292093c1890e8a42a2000c7550eae42bc852800121521a0c0cd8e8b0056051c1b782c9024d066e3ab90a5008e426400a838c83130584000c189000106660fc80628313007400d903f08ce3d42000c7930dc22b5c62790a70a9242bc34f8001105613ec44c91d70312011c84c8f5110c61f6c84690ad126640fc01886870a0203341b782f9161601820c4d1d711ce13ec85590a7042642940239099037e42343a28467215240fc856873705261bac0e44161a15e1d548564159835206dc0d14137826e4264268909e826f135426790aa8223029c81e410986460622057c3dd0006168c7464063826e16e201cc03900c6042405782650eaa3c8a084c047015e08ac03181090cfe2cc40888487026e0f8c0018009015e1d5411e82cd1e2504460318109015e310c3aa8f268213121c09b815905ea0d4c3aa80030012011c0578f0d1e0e00944638f13012a1b7c1a884430b7a39642ba80af0a560ab40844063890e04dc0018009015e018c12281991e3d018e0888319090e04dc001800900c60f8c057822710ce466401c89970eaa08f2088c487026e000c004806300f60bcc17c816100c6121c09b807b0a3a074c2bd84110b0a0bcc0158d210e6204420ccc755007104461798063090e04dc03d800317f20c5c92c800905f20dbc08881618dfe153c8b341118c76155c2f881110b05018e0318487026d018e05783a30072000c00480af008e1d542e881e51e3d00e6127812902c2121c0048efd045201ec7948ec3004213ec45c88e900723c8424f829308fe1e6c377403980c63c5c0cc8f0b001205842438efd00f63b0c01080391e3a19fc094819b005607140d58f248337018c78b800902c2121c77e807b1d86008409481991e1600e478e8e57083a0a940cd84250765066e23a81ed00d9018e243806283330024243820f1df9018e0048efd0452300201cc039049e121c00481991df900e60b080471e16066c0018687039a3bf4761803106de140429f82f9003600e472b87d3129605a42b68ec9033e3b6201cc501063e00e4204825318b6018c12f419b82c2121c0048efd048a01ec2e7805c8253058478884871dfa01ec76181291e2e18e41a8884906a616f48ee8ed882531d647948249037900e618f82530072091c20483110251058610e8efd02c23c2c023819a843b058449f8f0a82c306f40cd8f05049e121c77e8009004a07940b08f1d1cae099479082511e2221245988ed9043a129c14980ab1d8509464c28008849f000c0dec4871df90586001815d0011056609b8003001202bc3aa8f07004a187409b81590ada11e429f800300120be40b084a725c505860018293001105660578137000600240238f0d004a106426281610ebe1f8c0ac41618006002417c860882b3009420783ed15a23c4a09bc0af1dfe1d5477e40af890e011c1248ef1026e3af40b08eef0046056477981bd015e11e42b688c70c4a093c77c40af8d261b541658159008e1a9435384f9015e115c2ea832c837b092409b816102b23bcc75e8eef0046011c77884811df5056602385e715ce2d7c66681590d4a1bd43d5844e82c309240b082d91de5058612481371d7a011c1f0847502c218ac2018ef91a321d0a0b0c475049204dc75e80471de23bdc0de857b0b0a05842bf824f0f1206340a38e50837b092409b8ebd008e3bc42c0876f1df505861248ef908ea04dc75e80471de215b42c281bd0a6a058477d8d1909020e643c480210932394400486870b0506f612481371d7a234423782551d9a16f42cf8008826f011c1248ef1072604dc77787d50c0a156c8f9802f0e8a3bcc23c85df056a15ec0c681bd1df504de02382491de20f8427e8ef315ce2d7c29f856d026e3bdc49b862b1df1093e1248047098a02bc68c4249800608a4004424784a62e62051c45f014508fe04a82d506f61d02054c0a92135062e261818a846b131431483d283df0d6467c41ed87c20cd20d0c95b06e62fc2068c0950a76177410280d10cc620440d08523010e147410b841081a3025429d80d1033a108a0ebc53b0846063c3c783230ee9067610287771a52021a0cbc4b10aa6091a0b8c02b08da106c0a441099e32028476d40e98142403c04a86390ac214ea06fc3190ada067206cc0a720c902c642480b0813702342ed84e90dee212437c85f3085618d426b8448810b00d404680e902660b0c08484ef0136037c06c850b010a0a841908170810b061c042829d04e20b520c3ccc5030e27020bac293213905ce14990c280970e5c02581d682bf009c1e68173032d0566395846f088e1a9c18e40e587c20392094c17517fe057c1404127884211e205fc00920be01c483f407580f600dc1f181eb000604a403a848b1e3d01d603d80030252027401b83e303d6011c1ee84fb1172049c01d802b259a08dc03a8245224244cc5ba911080eb000c09480bf0aa2475c4368925044a44648958f890b9220a40d78074824f01ec001812923ae21b4431803707c607ac02d89251f12265c89d409d813a00dc1f181eb024e025436f802104b2002a093c047013a0f8c0f58037224244b41228997021f1f64431409d80f6011c04c405b848a090c758403780f6011c04c836d07c6114411f823103de090c1248037046a446c48481ed017e22e4286853d02b23f3c0b1805b01c63ca4020824f1016) (ReplayFast.packedGroup 6 0x18c1b690a30292126440380531172018485c855b13223d620d5c061217106a686581a90eae42e20d4c0472146310c3ea80e704ca43247ac8001218a006c8c981ba834700040d0c1a1001904ee00f813b218a068400086d10eae13ec85c81bf217e19f407241a18eae13f485c413b894e0a4c3828f59027615d4749419f808e255a0cdc6df0ae1066600e84fa832f002403881e083231b7c27481470ded034e36f80d30e0e0c12062c0c50a1506260a2800c830708ec6144181898605020b0c0950dbe05820b9c2c50649058e55e8995135905861108633028f2dcc634860d065d05163ab8755217104c6196837e824304f4023903c8227006c35c40cd87ba358a065c00300f60c5a036c541106900460088063099e0f84037802103220022008c0630db600444648f2a8023018c00883e1026a1c3462b818306d2077479881c100da48540a2858080db003403184cf08ea011c0368f5515f2032c3b0875b0aa62b346478af680231d14341801102420e6c46481131f5900463a2868300c6133c38a813111923cac0378011019904c60318127899e03e2090c1ab1ea90476860801b232614b2089c1130c420002089c063099e044c343827f0011044e03184cf02260044037411387c24854066c04705b2018c09b8001080203347aa80f9803601ba066c2d900021dbc02382d900c604dc20080cd1e6207043818e5d180e0edc0a384b281c7000424c80d5211e166c24f90b281ab127400040b79d1a041c7d5887111660a4c85986d3016e018c0bb81230136035205bc8711166481c14990b3051e0f740718339016e42c4152868f1146331406ad0b90183083400040bb8a26023c85c40b98a462ec4060837b097d028e36f86d30979023e3aa800c80af10bc02b40618eae0032009c5cd08d500360098ff30a26432c05180131fe6144c86583650122261c00680610002023c84a80b905ea100408e83af18c23d5c1da83170572431c090877b07060e142668faf0c963a4462981a302c615f45088a130f32281205cc0131fe6144c05d90ca811f004c7f98513219602ec030807389fa0002009c00d2092004c84a80610002023c7d78073214200942998781216d023e03990a1001a41240099095004a0184000808f216e1e1c031875902ee432a047c013212a0184000849d001a412401284e680e7011c85b806100021724009846b2129004e006904900263a440478047214202e47ab87450ab61f540b9847900e642f205cc0131d22023c02390a1001a412400e80610002256c27d87f10a7a229429c811322c215b486187d3228e0b4c85e868b218d023e0069049003a0f6c0308001216e023c8508127105229745c28063098a430c863809781721682047d0b7001a412400e80610002023c7ab802f0246018c58e8a5d0bd5023e0308001216e1724006904907b6167c86186d30d06358a009c00d209200740478f57012e035485b801300560f6c093819881ab023c7ab802b001a412400e83db00c2000402390a103f20684031409780c2000434190c302e6127c05a408f80560034824801d07b6018400081f900c6023c34190c3093e025c85b80470ab6428438f8478812f1a0c52e90c2811f100485b878700270604850400d801a31bc188816d2196004c09880ba802700340b690cb18de3fcc0308001212a083424e88af22de004c74880eb0c2e1a0485e4013801a31bc7f9816d219601840009095041a22bc8b78ae5012e42f486187db014500360fb808f00263a4400680d501f1004e84a80610002004c7f98513219602ec0308001008e42841d7843909fe431a009d095093a004c02386bb2141004e7ab9095004642dc2a08ac2801b023c7ab801303c63fcc0d781610cf200341f083890a82159c49a41618052023c06a90c3012e0a6c1b3888d0f820ee40fe40d59eae42540118061000224dc4638540811f3d5c06a90a1008e42dc01880610002006c0478ff30a26193486582e72185023e7ab80d52142011c85b8031011e011c85b80610002172404680630496041c7d740d580621a1c7ab80d50a020dbc17c830d0a7e04340b48ff2821b00c4343809106ca06e4153810c81ab3d5c85b80d500c6006c093c0610002133c41483ff1fe6144c86540d5a16e00c4046808f827e0edc04740a3a142011c05d406180c2028c85b40bb8eb242da051c66b011f1d6486540618dbe01840508f5702863fca030c061212a007c04a86df008e42841ef80a10a7618e47f985bd06a6023c0518e910c5e2dca051c061212a011c85083df012a02ec36f853b0b7a023c748843907a9023e10580791f5e29d40314061805e1fa4411855b0256018425591f31a52108a030c8230dbe0ddc5b989c50b7a03f47f98f570c720d4c8ee40578736015c36884b11046023c25a80d50716063405181968003084c85280472132018481f81b7000206a2030c001211a084c0cd90a48003084c8528127000240fc7a881610042084c85281892152011c84c869d00c2067c1c38e8b0882099485340019ea206dc0de90a7215a00040304161842642940c490a904f205820dec213214a06243ef90a8836f42b43ab90a50eaa0f2c857419f80c2062485486830056067c7a890ad0bca0dba0d4d0a70e4242320cdc047213242b40cd87a52151066e856819b215a00941f08755215e18ac40690a6833f)))) (q (q (ReplayFast.packedGroup 6 0x1200ac00d002200543498145009e1a140fd4015802a018400890b5001a012c00080e30032423c11190b1028a1a0434681fa8033004400683db0062051431683670f8222345e6833a802b018400a80110096000400d8019093e42cc011c6830da6033200cc04b0002006400a8011027a00a401d817d06aa3a340038017091a3fac0178051004500be00b91928053006c025800100320054008813d003a00a40bb88a10c5a018c22c82f92162254c7468453232611f402884c5113a42d2014c0070032004409e801b002a0074008804b00021a6416990b30392123417c86011fd5006e0258001002a00440cf801f00523fac016801b011a05dc0038b0315b645cc45988711d1a246c2a0401b802a012c000819f0022007c0168063003603ec85a401b802a067c0168693002a012c000819f003e006c3c1402d80960352014c0110175008e1d790b48037067c008803b06aa3a3400388711166006c05d8fea8037012c0604019802a008c008804b033e018406a800100363d4c016812300c600a4746802f00321fc44598051014a42d2017c0190d02207c22290b0805300b409183dd0b4600ec048831102be0bcc10a82f512061412011c01500221a1c01881230052203c0ca81e3004609dc4454029802a00c40918063003600440258001005e01047a98113163a00a479840418d0e03aa014c0630096000426887150b3a00a4639402f802a1a1c00d8011005e03ac7a9402f802a1a1c00d83dd0eb2001c0b692151ea900a62de82d7000d008e01883dd008a0324007401b80c2004400d804b0002008c85a80290062048c03184fb09a222e402887390932166c85940298022006c0258001033e0354014808d008202bc27d88990c2e42c434787ac8053012c0cf80110036000401190b50f6e018a011c1010022012c014819f0046035403640298d0e029200ac0a90023005400880470052006c00e8f4f08ce40f2014c0150022011c014868700620734280836f1e9e0be4186853f021a05a47f340298096000400a8011008e14ac090802f213a05d424f80291e9e10048f981ef130e16f4648847f073a465a014c04b0002011c008802f213a127c295812102ea003418189330052218c003859723720c9a017c015001a014c3a282d30c5a1a4c0924029852601da00ac04b0002011c00884fd2115004600a804b000200a4017801100e6005436c83e11e9a023c003812f03de0d9c1a28139050d004600681010096000400a80730052018c26780110a3201ba008c01100a500be008802e8127018c014c029001900560068015005305dc0294015808e0054088804b000204dc00e806e802b0f8403980470096000401490930d0e10047aa801518ce04dc07c401580e600a4849868708023d54023804b00023a3c00a8093011a04dc037409387c201cc01490930d0e10047aa80310096000409f809308e60474031409380e600a484980310d0e10047aa8e8f06de14fc7d6894b0eaa0be4316800680531d54003809300521b741f083cb120618b43e08367061207f444b409380960004266816d022601ba039c04b00e5016602c84ba810b1b7c0688059810a0162041c63906c20424179406b812a1b7c145828905ba01ac1c084ad030a1c2a035cb73012a1b7c144851b0515015e2e9866f0cc601ac09840538eaa001a025c2af0cd600be0478006800b121c1248063001219ac000800510c621948c389e100a6014423e8433213642d4262835511390016243824900c6002400f83e306aa1b7445087c10c5a0d9c2898005067e0be47f591bd04020a3c1208287001a2a7c7a9830f068a0d8c85a84d10d6610cc041802f016e426a017ce8d0206423a003c007212e015c0d140078356001c01580472146015c000812700c60f840fc400780ae0004003802f1f6206ac02390a31d26068484b800d07c2012c85f80dd1eb21bcc3c4904b099a1a1c90790c8800f00bc7d881ab00ae000402390a31d26068484b800d024e018c0498f590096145400390bf0de6412a049c1ab00ae000402390a31d26068484b800d039a1f5482581c7217d00be0d580570002011c85181a1212e049c03183e101261d4401780c68127015c00081ab008e428c0d09097024e018c06e80c680af054c09580fd1eb2015c25890c5012606a48254093822a3a4c02b849901fa3d640b580b50f223fd40318061012642e20b5c28f03e5045602b84b1218a12ac07e8f590036475c030886321720034499904b0d0e0dfc08a855302d5015e02b90c503e2412c07e8f590353003409dc29311ad015e02b81aa81fb02540d790b902a603f4095c13b212d03f6017882323e60fcc2ad87e90bba04ac694841b01fa124a09dc13b209601840d4413b827600320d7c00d0a5605120d4d0b9008e428c36f822f0e4242fa076c5ab01d904560158114826f04dc68c409d8166027203ac24900e9016e114805a8017002c11c408b811601e20ccc0ad001103b632980ec8313121c1da4153a146011c0d5412782a6049c7ac41538db60622025c04b18864322025c04b02a642e41d5800103523fd426f8b8482a70eac000804b008e428c26f84fb1172099462190c503764322025c67f07b600ac231814903f212640d78001012a012c0a990c504c6412c00e81990526475c47486ed10c61cd45258241185106be01583db03f2) (q (ReplayFast.packedGroup 6 0x64023802e806b000403d863906a61b7c04a853b0b7a14540238035201a433401288c9001a3ee453a8038806b003400e80390dbe19ac02380350eaa03a201ac7550655003636f80950a76177428a8639069a00340d84033800219ac001830a80630a4c880402f80ca0002016c04d003100a60008951037d006600080030cd61b7c0038009005a0692003c007012a19ac0a88005000e0064104802f004200a404a86df07be14ec2ee812d0cc615ec02b837f123216cc0358775052e0a740b98082805f1b7c2cc402d808e026c6014029812a1b7c000866b03d21d9410481cb0015006e019804917f90066000821f0dca00140108003003233144e082a506c20b1c1e6831705e60c644024019800e000410f86e5003208fc191828f000a008417982f9021e080a00cc007052e0004001821f04ea1222003c0010006001c0148009000e00a400c801b000e011c002802f005a00c4894813b224500c63358030805f0014003804700360084000866b013a00bc8eb88630eb207d2016d035027640ba014c849005a00a2018c75921d2204c89b401b8036001c02386df0cd6145418d402f80761d4a016c66b0059006e003866b005e006c016c0550161006e00d802d000d00be003817f0052006c0bf8029005b19ac108401b8002087c372800500422c2418c863905e60d8400d4029808e19ac0c84007800e00a433581e8805300140a18029000e1d54424900c8053001c3358849201d0066000821f0dca000c0b3400d8cc60d442e980f50051001e00c80050002000c0538021081a19ac003800d005a00bc01e8031198a0b54147882705460d841e6816505e603c418c81ff04860552018c02f081a19ac1ef827101a60c8c01882f3069600d201ec0950dbe19ac0a081810a2e051c64040358e461dd2018c001000611cc01e815702de00ca017c3590c7100b636f8001000610fc0b382bf078a00fa006c0010cd6000c10f86e502ce0582003c6df0cd600141a88639014216f41a991dd000e00e40168356800f00041a885bd000a18e41a991dd06b2174c00c80950fca1b7c0508003014e008401780310cc612d426e85230f7600a415282710106001c17c8cdd001a39d2018c6df01420d4404a80010846063c0eb8057114e061c0728319051e2ee44b081fe805f1b7c0508205012a1f9401a802f0cc612d407984dd0cae147c06b81ad0296021a017c3510ba6000400184c308462dcc062819c805b18e41ac836106a2174c00c840d012a1b7c00080ad0316006c33182f301be195a00dc0010006087c18b8827079a0b1c6624019800a000400180a70cd6006c00c83510c7216f42ee835323ba00b40b880550072000c053802106ae13543128b090ada0c640e9402d8002000c053801b000a00641a885bd0c720d4c8ee8021012a1b7c3358c4f119212bc016857711ba262c73a402d805a1d54816805b0d6a39e2016d02b1cee091435a401b8dbe0004001821f02ce0eec1e2803f0dc900660108001012a1b7c3358259189e002a003c68d064625f2002c00100060de411480990002000c1bc8229002a3e2c00a8f87002a011c7b68005002a3dd4000800306f200640128015000e1b4c4638f82800f1334000800306f2006401280050a2a16c411b4005802a011c7b6801500363e1c000800306f20d442e985e90032009423a8007000a399479c81c316621a3419682051e5a015c1bf8921082211943d881288053025415884910f75006e00a80111efd006600a80051ec5005600380050002011c008800306f208a43aa8f811f123dbc7338f650d1a09940e180251f0a3cbc4638f770dbe025429d80e7029a174c2ee8f3b12420cb402b803906fe124401a8588800f0014000804700060de411480070eaa3dbc7b28439057a0cf2003c0471eda00147b18001000605741bc40058002000c1bc822900320004002802b0022000c1bc8229002a09940034015800208a400a86df189e001a00ac001008e08a43be802910c6461c00a87551ede3ddc0dd8f84802b3db47c181bb1ee90016000804707c2000c1bc8229002a19fc00281f908c6052440384990c26006c3468265097e1484362824100720624492879f10da111c8c3856d00a201f47b3401b82e217741a840058002000c1bc82290efa00040018379008e005433f868d029a0dbc2ab826508da0f8410f8243003600e40468473001e00a442e9149044a089c1528319000a06341ec845b080e148405c86c70d8a036c3c6826905c20efc142836503bd00a612180290eaa292c7c1402984520bac7c2401b848608a4155892510da219c8ea91e9230e46643d186410e9e073c7b740158002004400183790452001a008c0110002000c1bc8245121a000400183790452005400ccf890eaa3e1a00ac00100060de411480990002000c1bc8973001a0aac1148245040246ec18c885d22ae011c01c808d002a1d547b6800100060de41148319048a25cc10091bb10ba455c00682ab0072023400a8755037e1a7c7b181d30ef615b423d8e64802b011c34f8f6f037e3d943bd822d0742074a008c001000606cc00e805e801b09148f0899c800f3e043aa8f7e800b16143bc4001890e024c0258011000a1a4c0008061216a003400a813d028a0d9c66b801d071d00160068061002200148478347028900160308011002a023c0038177005a) (ReplayFast.packedGroup 6 0xc004808d00e2246c0d38197002a064a009c019007a004c013801b0d3200ec3d640138032004c014801a8027003400c80010022004c061401b801a000400880c28027003400c801b0002000c03f8013046e145430086d305f212740e4845d2245006e00680010022442c24e800d0002004422e807f2255006601e80010006006c0048025001a00f400c8043004e0004001801b0012025436f847507be00443ac875503b214548118065005a44a408089210ac5006604a83df0032082c022800d0dbe145402180270036000400881d9063601047e18921225501160008003003600fc004401980860004001801b001211d403280188087025448d8038803702541ef801a80831d5c04a83df000200440018199007e001c89d891b04160114013403f88ea00040598064807b0034000801102a900e60598018806b00340008003001204cc52a4033806202240004031801a0004008817a805f1d6401b402988d614c40824027801a047c00684870151006e03c800d0266006200ac5c708d500460bb8248801b00a4013801b002a00040088229001a011c01781d5090243a2017c029004e006c00a800d008e1d54866848121cd00a6013801b00020044114800d008e14ac03f873a804f13f4006401d8916000200dc01b0eaa000403d80150022003423a8003008e0f8402e84fb048a007401581f90072062408c823721f60bbc246401d8022000400a805d04860034023852b1d3a120403f8eb48037006c00a8001002208a4023801d004e0c0c02e88d712be091401490fd04ca00c2014c01d002a00040088229001a0f8424084fb02323adc04f8038804f0054000801104520034023913b0902440a00ec0150002004400680470a56310c245807f03a1006e000807b003a1d5400d401d800201ec0028011001a011c295807f1ed9006e0028001002208a400680470a5601fc7b74015803a004600080030012011c0bb801101b2029c0704011808e00040018011001205dc1194011801a00040018475075e002436c808d05860df41eb817707c2004400a80790e26006c3378027046a1cb2013c2e50df60a8a00dc3e1241d0056008800100060ebc36c8009011a0b0c1be83d707c225b400a8c0905ca025c1514015800200340018475001205dc11a40118002000c0048177002223241fa40118002000c004817700f602343bd85790db2003423a83af06e20b0c09a86a3046a1a4c0ed80da801b00040018033002200340048059014d003600880950002000c0068059042e0f9428e8014801b004436f80950066039c0008019119201ec0068039003a00d43aa802f017a3ecc0cd80291cd2006c01380e5049a010a017c0350eaa00bc00080110cd6006403d8639003a003401c86df012a14ec464838101ce00cc1ab900109aa00a400d80e500860a4c253810b090623f201ac001002219ac00c807b003a1b7c04a80e70066003401c88c9020200d40cd80290036099401e8e790f4e40ca01ec011012a00cc000819b0cd602f473587a71f9500be00080110cd6006403d8639069a007436f80950a76039c0068039020223241c0828f04ea0b8c14b802f0d3e039401e803f0eaa01041ab80bd1f9901060088095006600040cd8639001a00e40d8850301ce1a8c36f853b0cd60aac26a80411cf240cc23284a70096120c5ca8b9f157e01245d0404b82c62eac5d68ac1009310d43dc81e6808300cc0008011012a066c33580bd1cd601047e5403f800200443358019003a003401c88c901ce00cc01f913b207201164908fce807f0a3c00080110cd6006403d8639003a00bc34f86df01ca010c07388c90202003401c803d04ea025429d8381006601141ab82ab09aa129c01f8483173e1e545d04045851e0004008801900f60074017869f0dbe039402180950066039c4648101001a00e401e819b017a39a4020c4a7015500fe5d58795175900f601a8755111202f48004035800219ac80180bd043500be0088019001a00e4000807b1192039c3358033003607944b182ab0c15006e335858b017a3f1c3aa8fc4802b0004001801900b2087c0238085003500460008003002216bc0044011800208a401e815b007e00d40008229078e0044020803f006a000411480330006011c1f0807b005607e401c8189046e005401089210eaa00bc88c4015808a0052008c001008e14ac122804900f60174010804d002101260008035007e08a41e340459ee2310c7ae4041800208a44648586807f010401f80010066079401e803504521d540ad80ff004e099412691148083000401981e5006a08a4181854b0eaa03fc1328569222900fe000803504521d547bb403d8b76000201ac001006600d4887824503ca435403d82191ee900d600082292236000c01a851506ca024430092c90da6318417c8319222624e4751803d03120c5c3bd838321aa028c14984a701de182201ec5150da6444c30082f9259202441b289870002000c1f0807b03de022c10590d50ffa05642d28665022e10cc0c14035800200cc001804707c208dc01a8f7500f64354012815d1d46009c0fc8039007a3ef4490802f222d00f61f0802703f2147201ac001000608dc01080350b6e3a8a01ac021000200cc023802f1192099488b8fbd2226248401c808d0ef6046c86a40338066011c000800301ee4162019c033006a))) (q (ReplayFast.packedGroup 4 0xf7401d800f10d20db403880010006087c159827d11ee31840674009800e00140068001000601c400480110eb200dc118848b00150016003800100f600e40018005046e005436c83dd130e358a00ac00d0d3a261c168800100f6004400181a70c024b2417c831912720552002c00d000201ec00880990002000c003800500e20024010848b001a001c00280a5188600040018071001200840088013137e441489083030b9a12344af91e70932143c7534005801a0004001807b034e00140088015011a1dec00b401b81960bca00bc0210b6e003414f4015801a0004001807b034e0014010801500ea3c3c00e8f152326081a00ac00d000601ec0d380ad00ea13ec45c8015220e081c245911c802b003427d88b915660fbc135910506da3a7a003c00d000200440098765002a005c00080030012006c000807b007e001a00bc00d002e000403d8015004e004404c800d000200440ec800100060024008800d00421f340aa849900ba0524122800a802f005400080030b76002200ac027002a000400180170db216ec05340178062000400b879c8033000400880130ec90056006808d00020044009803d0ef61d92009c033003e006401e80010022000c0098015004e029c01a800d0002000c0088015004e029c36c85150b9611aa00ac00d0002) (q (ReplayFast.packedGroup 2 0x1ec2bc8039081a0044009800f032e07ac02f82e7017d003e0058001000601ec2bc875900b60172005c00107ba00ac0fc875900e90026000807b000e0f74349807100120b44491802b0076114c434800f085a03b40058015029e4a340838178802b00ac000807b036a24c4034808102de019c00d400b8056) (ReplayFast.packedGroup 0 0x68019000e00140008011005e001c0118007000a002400580010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41262 : (runProg 6 (evenMask 217) (s41262,get4 s41262 0) p41262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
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
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h50 h57 h70 h73 h85 h89 h122 h123 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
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
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s41262 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3335,(R Z7450 u122 122),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z907 u17 17) u50 50),Z4989,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1758,Z5714,Z1758,Z1758⟩,⟨(R u48 Z2352 48),Z6600,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z189,Z3613,(R Z7558 u122 122),Z189⟩,⟨(R u85 Z1084 85),(R Z5147 u127 127),(R u85 Z1084 85),(R u85 Z1084 85)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z5859 u127 127),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2552 113),Z6799,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z459,Z3832,Z7790,Z459⟩,⟨Z1325,(R Z5297 u127 127),Z1325,Z1325⟩,⟨Z2029,Z6144,Z2029,Z2029⟩,⟨Z2776,Z7130,Z2776,Z2776⟩⟩,⟨⟨Z621,Z4781,Z621,Z621⟩,⟨(R u96 Z1549 96),Z5479,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2224,Z6328,Z2224,Z2224⟩,⟨Z3068,Z7282,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3392,Z7470,(R u1 Z43 1)⟩,⟨Z941,Z5057,Z941,Z941⟩,⟨Z1799,(R Z5749 u127 127),Z1799,Z1799⟩,⟨(R u48 Z2404 48),Z6640,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u6 Z265 6),Z3647,(R Z7602 u122 122),(R u6 Z265 6)⟩,⟨Z1139,Z5185,Z1139,Z1139⟩,⟨Z1936,Z5934,Z1936,Z1936⟩,⟨Z2645,Z6857,Z2645,Z2645⟩⟩,⟨⟨Z502,Z3879,Z7822,Z502⟩,⟨(R u89 Z1389 89),Z5336,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u112 Z2070 112),Z6184,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7164 u122 122),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z664,Z4831,Z664,Z664⟩,⟨(R u96 Z1600 96),(R Z5558 u127 127),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2255 48),Z6380,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u57 Z3117 57),Z7316,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3439,Z7494,(R u65 Z127 65)⟩,⟨Z989,Z5077,Z989,Z989⟩,⟨Z1828,(R Z5785 u127 127),Z1828,Z1828⟩,⟨(R u48 Z2458 48),Z6686,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z332,Z3708,Z7623,Z332⟩,⟨(R u85 Z1189 85),Z5227,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z1975 u70 70),Z5996,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2675,Z7047,Z2675,Z2675⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z4720 u127 127),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5373,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2144,Z6238,Z2144,Z2144⟩,⟨Z2869,Z7206,Z2869,Z2869⟩⟩,⟨⟨Z735,Z4880,Z735,Z735⟩,⟨(R u96 Z1646 96),Z5610,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2307,Z6428,Z2307,Z2307⟩,⟨Z3184,(R Z7380 u122 122),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3493,Z7535,(R Z165 u3 3)⟩,⟨Z1030,Z5116,Z1030,Z1030⟩,⟨Z1859,Z5830,Z1859,Z1859⟩,⟨(R u112 Z2480 112),Z6755,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z353,Z3800,Z7758,Z353⟩,⟨(R u96 Z1238 96),Z5264,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2010,Z6104,Z2010,Z2010⟩,⟨Z2734,Z7086,Z2734,Z2734⟩⟩,⟨⟨Z565,Z4755,Z565,Z565⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5404,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R Z2183 u122 122),(R Z6282 u122 122),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2953 57),Z7251,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z774,Z4923,Z774,Z774⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5668,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2334,(R Z6558 u122 122),Z2334,Z2334⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7408 u122 122),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,Z7455,(R u65 Z24 65)⟩,⟨Z922,Z5015,Z922,Z922⟩,⟨Z1762,Z5728,Z1762,Z1762⟩,⟨(R u48 Z2364 48),Z6610,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z193,Z3617,(R Z7565 u122 122),Z193⟩,⟨(R u85 (R Z1091 u81 81) 85),Z5157,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨Z1905,Z5864,Z1905,Z1905⟩,⟨(R Z2574 u122 122),Z6805,(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨Z475,Z3860,(R Z7800 u122 122),Z475⟩,⟨(R u89 Z1335 89),Z5305,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2038 48),Z6152,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2781,Z7139,Z2781,Z2781⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4793,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1559 96),(R Z5487 u127 127),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u123 Z2229 123),Z6336,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z3078,Z7289,Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3399,Z7475,(R u65 Z64 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5062,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1812,Z5764,Z1812,Z1812⟩,⟨(R u48 Z2408 48),Z6651,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u6 (R Z270 u5 5) 6),Z3656,Z7607,(R u6 (R Z270 u5 5) 6)⟩,⟨Z1166,Z5190,Z1166,Z1166⟩,⟨Z1945,Z5960,Z1945,Z1945⟩,⟨(R (R Z2651 u50 50) u51 51),Z6865,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z506 u73 73),Z3884,(R Z7827 u122 122),(R Z506 u73 73)⟩,⟨(R u89 Z1400 89),Z5345,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2076 112),Z6200,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2834 u127 127),(R Z7171 u122 122),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R Z669 u73 73),Z4854,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1606 96),Z5563,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2269 112),(R Z6392 u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3151,Z7324,Z3151,Z3151⟩⟩⟩,⟨⟨⟨Z139,Z3446,(R Z7498 u122 122),Z139⟩,⟨Z999,Z5086,Z999,Z999⟩,⟨Z1843,Z5794,Z1843,Z1843⟩,⟨(R u48 Z2466 48),Z6700,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z341,Z3739,Z7629,Z341⟩,⟨(R u32 Z1203 32),(R Z5234 u127 127),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1983,Z6004,Z1983,Z1983⟩,⟨Z2679,(R Z7065 u122 122),Z2679,Z2679⟩⟩,⟨⟨Z544,Z4734,Z544,Z544⟩,⟨(R u96 Z1451 96),Z5378,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2155,Z6254,Z2155,Z2155⟩,⟨Z2876,(R Z7212 u122 122),Z2876,Z2876⟩⟩,⟨⟨Z739,(R Z4902 u127 127),Z739,Z739⟩,⟨(R u96 Z1650 96),(R Z5631 u127 127),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2313,Z6436,Z2313,Z2313⟩,⟨(R Z3207 u122 122),(R Z7389 u122 122),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩⟩,⟨⟨⟨Z175,Z3500,Z7540,Z175⟩,⟨Z1036,Z5127,Z1036,Z1036⟩,⟨Z1865,(R Z5834 u127 127),Z1865,Z1865⟩,⟨(R u112 Z2484 112),(R Z6776 u122 122),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u6 Z365 6),Z3817,Z7765,(R u6 Z365 6)⟩,⟨(R u96 Z1245 96),Z5269,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2016,Z6112,Z2016,Z2016⟩,⟨Z2754,Z7091,Z2754,Z2754⟩⟩,⟨⟨Z590,Z4761,Z590,Z590⟩,⟨(R u89 Z1511 89),Z5410,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R Z2187 u122 122),Z6294,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2962,Z7259,Z2962,Z2962⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4932,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z5686 u127 127),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2339,Z6570,Z2339,Z2339⟩,⟨Z3317,Z7415,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3372,Z7461,Z35⟩,⟨Z927,Z5034,Z927,Z927⟩,⟨(R (R Z1786 u33 33) u51 51),Z5738,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2378 112),(R Z6618 u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z3632,Z7591,(R u85 (R u65 Z237 65) 85)⟩,⟨(R u6 Z1107 6),Z5167,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨Z1919,Z5869,Z1919,Z1919⟩,⟨(R u113 Z2605 113),(R Z6815 u122 122),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z483 u9 9),Z3864,Z7807,(R Z483 u9 9)⟩,⟨(R u89 Z1341 89),(R Z5311 u127 127),(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u48 Z2047 48),(R Z6160 u122 122),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2785,(R Z7149 u122 122),Z2785,Z2785⟩⟩,⟨⟨Z647,Z4805,Z647,Z647⟩,⟨(R u32 Z1576 32),(R Z5531 u127 127),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2233,Z6348,Z2233,Z2233⟩,⟨(R Z3104 u122 122),(R Z7304 u122 122),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3424,(R Z7480 u122 122),(R u65 Z71 65)⟩,⟨Z971,Z5066,Z971,Z971⟩,⟨Z1817,(R Z5773 u127 127),Z1817,Z1817⟩,⟨(R u112 Z2428 112),Z6660,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z309,Z3663,Z7612,Z309⟩,⟨(R u85 Z1177 85),Z5198,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1956,Z5970,Z1956,Z1956⟩,⟨Z2666,Z6873,Z2666,Z2666⟩⟩,⟨⟨(R Z510 u73 73),Z4124,Z7836,(R Z510 u73 73)⟩,⟨(R u32 Z1419 32),Z5359,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u57 Z2089 57),Z6210,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2838 u127 127),Z7189,(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨(R u6 Z679 6),(R Z4867 u127 127),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u32 Z1632 32),Z5573,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2279 112),Z6412,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3156 u121 121),Z7331,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩,⟨⟨⟨Z156,Z3456,Z7524,Z156⟩,⟨Z1015,Z5095,Z1015,Z1015⟩,⟨Z1847,(R Z5813 u127 127),Z1847,Z1847⟩,⟨(R u112 Z2472 112),Z6735,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z345,Z3759,Z7742,Z345⟩,⟨(R u32 Z1216 32),Z5247,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1993,Z6012,Z1993,Z1993⟩,⟨(R u113 Z2713 113),Z7074,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z548,Z4742,Z548,Z548⟩,⟨(R u96 Z1458 96),(R Z5389 u127 127),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2162,Z6264,Z2162,Z2162⟩,⟨Z2891,Z7219,Z2891,Z2891⟩⟩,⟨⟨Z745,Z4906,Z745,Z745⟩,⟨(R u96 Z1654 96),Z5643,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2317,Z6534,Z2317,Z2317⟩,⟨(R Z3232 u59 59),Z7398,(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩⟩,⟨⟨⟨Z180,Z3509,Z7546,Z180⟩,⟨Z1040,Z5138,Z1040,Z1040⟩,⟨Z1869,(R Z5846 u127 127),Z1869,Z1869⟩,⟨(R u113 Z2507 113),Z6784,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z385,Z3824,(R Z7773 u122 122),Z385⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R Z5284 u127 127),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2020,Z6120,Z2020,Z2020⟩,⟨Z2764,Z7098,Z2764,Z2764⟩⟩,⟨⟨Z600,Z4769,Z600,Z600⟩,⟨(R u32 Z1523 32),(R Z5416 u127 127),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2200,Z6312,Z2200,Z2200⟩,⟨(R (R u123 (R Z3046 u121 121) 123) u127 127),Z7266,(R (R u123 (R Z3046 u121 121) 123) u127 127),(R (R u123 (R Z3046 u121 121) 123) u127 127)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4943,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1750,Z5699,Z1750,Z1750⟩,⟨Z2343,Z6578,Z2343,Z2343⟩,⟨Z3321,Z7419,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3382,(R Z7465 u122 122),(R u1 Z39 1)⟩,⟨(R Z932 u81 81),(R Z5041 u127 127),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5744,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2388 112),Z6630,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R u6 Z260 6),Z3641,Z7597,(R u6 Z260 6)⟩,⟨(R u85 Z1126 85),(R Z5177 u127 127),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1924,Z5875,Z1924,Z1924⟩,⟨(R u123 (R u113 Z2615 113) 123),Z6847,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨Z498,Z3874,Z7814,Z498⟩,⟨Z1360,Z5330,Z1360,Z1360⟩,⟨(R u112 Z2061 112),Z6172,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2796,Z7157,Z2796,Z2796⟩⟩,⟨⟨Z654,Z4818,Z654,Z654⟩,⟨(R u32 Z1580 32),Z5547,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2248 48),Z6368,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3109,Z7311,Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3433,(R Z7487 u122 122),(R u65 Z117 65)⟩,⟨(R Z984 u81 81),Z5070,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1822,(R Z5778 u127 127),Z1822,Z1822⟩,⟨(R u112 Z2434 112),Z6672,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3670,Z7617,(R (R Z322 u3 3) u5 5)⟩,⟨(R u85 Z1185 85),Z5217,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1971,Z5980,Z1971,Z1971⟩,⟨Z2671,(R Z6882 u122 122),Z2671,Z2671⟩⟩,⟨⟨Z519,Z4212,(R Z7847 u122 122),Z519⟩,⟨(R u32 Z1430 32),Z5365,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6218,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2864,(R Z7199 u122 122),Z2864,Z2864⟩⟩,⟨⟨(R Z719 u70 70),(R Z4875 u127 127),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u32 Z1642 32),Z5581,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2286 112),Z6420,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3175,(R Z7367 u122 122),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z161,Z3463,Z7531,Z161⟩,⟨Z1025,Z5106,Z1025,Z1025⟩,⟨Z1854,Z5824,Z1854,Z1854⟩,⟨(R u112 Z2476 112),Z6747,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z349,Z3763,Z7748,Z349⟩,⟨(R u96 Z1229 96),Z5259,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2004,(R Z6020 u122 122),Z2004,Z2004⟩,⟨(R u113 (R u85 Z2720 85) 113),(R Z7079 u122 122),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨(R Z560 u73 73),Z4746,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5395,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨Z2169,Z6274,Z2169,Z2169⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7226,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z761,Z4912,Z761,Z761⟩,⟨(R u96 Z1658 96),(R Z5651 u127 127),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2329,Z6546,Z2329,Z2329⟩,⟨Z3264,Z7404,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z185,Z3515,Z7553,Z185⟩,⟨(R u85 Z1076 85),Z5143,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5853,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2516 113),Z6792,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z401 u70 70),Z3828,Z7782,(R Z401 u70 70)⟩,⟨Z1307,Z5290,Z1307,Z1307⟩,⟨Z2025,Z6136,Z2025,Z2025⟩,⟨Z2771,Z7102,Z2771,Z2771⟩⟩,⟨⟨Z614,Z4775,Z614,Z614⟩,⟨(R u32 Z1535 32),Z5459,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2217,Z6320,Z2217,Z2217⟩,⟨(R (R u123 (R Z3051 u121 121) 123) u127 127),Z7274,(R (R u123 (R Z3051 u121 121) 123) u127 127),(R (R u123 (R Z3051 u121 121) 123) u127 127)⟩⟩,⟨⟨Z894,Z4957,Z894,Z894⟩,⟨Z1754,(R Z5706 u127 127),Z1754,Z1754⟩,⟨Z2347,Z6588,Z2347,Z2347⟩,⟨Z3327,Z7445,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3337,Z7452,(R u65 Z19 65)⟩,⟨(R (R Z908 u17 17) u50 50),(R Z5001 u127 127),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1759,Z5720,Z1759,Z1759⟩,⟨(R u48 Z2360 48),Z6602,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z190,Z3614,Z7560,Z190⟩,⟨(R u85 Z1088 85),Z5148,(R u85 Z1088 85),(R u85 Z1088 85)⟩,⟨Z1899,(R Z5861 u127 127),Z1899,Z1899⟩,⟨(R u113 Z2554 113),Z6800,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z470,Z3854,(R Z7795 u122 122),Z470⟩,⟨Z1327,Z5298,Z1327,Z1327⟩,⟨Z2030,Z6146,Z2030,Z2030⟩,⟨Z2778,Z7133,Z2778,Z2778⟩⟩,⟨⟨Z622,Z4782,Z622,Z622⟩,⟨(R u96 Z1556 96),(R Z5480 u127 127),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2226,Z6330,Z2226,Z2226⟩,⟨(R Z3074 u59 59),(R Z7284 u122 122),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3393,(R Z7471 u122 122),(R u1 Z44 1)⟩,⟨(R (R Z957 u3 3) u17 17),Z5058,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1800,(R Z5751 u127 127),Z1800,Z1800⟩,⟨(R u48 Z2405 48),(R Z6644 u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u6 Z267 6),Z3649,Z7604,(R u6 Z267 6)⟩,⟨(R Z1147 u70 70),(R Z5186 u127 127),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u6 Z1937 6),(R Z5942 u122 122),(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨Z2646,(R Z6860 u122 122),Z2646,Z2646⟩⟩,⟨⟨Z503,Z3880,Z7823,Z503⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5337,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨(R u112 Z2071 112),Z6194,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2817,Z7166,Z2817,Z2817⟩⟩,⟨⟨(R Z665 u73 73),Z4843,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1601 96),Z5560,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2259 48),Z6384,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u57 Z3118 57),(R Z7317 u122 122),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3441,Z7495,(R u65 Z128 65)⟩,⟨Z992,Z5078,Z992,Z992⟩,⟨Z1833,(R Z5787 u127 127),Z1833,Z1833⟩,⟨(R u48 Z2461 48),Z6688,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z333,Z3710,(R Z7624 u122 122),Z333⟩,⟨(R u85 Z1190 85),Z5230,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z1976 u70 70),Z5998,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2676,(R Z7050 u122 122),Z2676,Z2676⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z4728 u127 127),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5374,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2145,Z6240,Z2145,Z2145⟩,⟨Z2870,Z7207,Z2870,Z2870⟩⟩,⟨⟨Z736,(R Z4882 u127 127),Z736,Z736⟩,⟨(R u96 Z1647 96),(R Z5616 u127 127),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2308,Z6430,Z2308,Z2308⟩,⟨Z3193,Z7382,Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z172,Z3495,(R Z7536 u122 122),Z172⟩,⟨Z1031,Z5120,Z1031,Z1031⟩,⟨Z1860,(R Z5831 u127 127),Z1860,Z1860⟩,⟨(R u112 Z2481 112),Z6758,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u6 Z354 6),Z3810,(R Z7760 u122 122),(R u6 Z354 6)⟩,⟨(R u96 Z1241 96),Z5265,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2013,Z6106,Z2013,Z2013⟩,⟨Z2748,Z7087,Z2748,Z2748⟩⟩,⟨⟨Z567,Z4757,Z567,Z567⟩,⟨(R u89 Z1505 89),Z5406,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2184,(R Z6284 u122 122),Z2184,Z2184⟩,⟨(R u57 Z2956 57),(R Z7254 u122 122),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z775,Z4926,Z775,Z775⟩,⟨Z1712,Z5669,Z1712,Z1712⟩,⟨Z2335,(R Z6560 u122 122),Z2335,Z2335⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7410,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,Z7456,(R u65 Z27 65)⟩,⟨Z923,(R Z5020 u127 127),Z923,Z923⟩,⟨Z1763,Z5729,Z1763,Z1763⟩,⟨(R u112 Z2375 112),Z6612,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R u65 Z231 65),Z3618,Z7588,(R u65 Z231 65)⟩,⟨(R u85 (R Z1093 u81 81) 85),Z5160,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨Z1906,(R Z5865 u127 127),Z1906,Z1906⟩,⟨(R u113 Z2602 113),Z6810,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z478,Z3861,Z7802,Z478⟩,⟨(R u89 Z1336 89),(R Z5306 u127 127),(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u48 Z2039 48),Z6154,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2782,(R Z7142 u122 122),Z2782,Z2782⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4794,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),(R Z5505 u127 127),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2230,(R Z6338 u122 122),Z2230,Z2230⟩,⟨(R u123 Z3086 123),(R Z7291 u122 122),(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3412,(R Z7476 u122 122),(R u65 Z65 65)⟩,⟨Z967,Z5063,Z967,Z967⟩,⟨Z1813,Z5765,Z1813,Z1813⟩,⟨(R u48 Z2409 48),Z6652,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u6 (R Z272 u5 5) 6),Z3658,Z7608,(R u6 (R Z272 u5 5) 6)⟩,⟨Z1167,(R Z5191 u127 127),Z1167,Z1167⟩,⟨Z1951,Z5962,Z1951,Z1951⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6866 u122 122),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z507 u73 73),Z3885,Z7829,(R Z507 u73 73)⟩,⟨(R u123 (R u89 Z1401 89) 123),Z5348,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨Z2083,Z6202,Z2083,Z2083⟩,⟨(R Z2835 u127 127),Z7175,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z670 u73 73),Z4859,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1627 32),Z5564,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2273 112),Z6398,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3152 u121 121) u127 127),Z7325,(R (R Z3152 u121 121) u127 127),(R (R Z3152 u121 121) u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z3451,Z7500,Z141⟩,⟨Z1001,Z5089,Z1001,Z1001⟩,⟨Z1844,(R Z5801 u127 127),Z1844,Z1844⟩,⟨(R u48 Z2468 48),(R Z6708 u122 122),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z342,Z3741,(R Z7631 u122 122),Z342⟩,⟨(R u32 Z1209 32),Z5236,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1988,Z6006,Z1988,Z1988⟩,⟨Z2680,Z7068,Z2680,Z2680⟩⟩,⟨⟨Z545,Z4736,Z545,Z545⟩,⟨(R u96 Z1452 96),Z5380,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2156,Z6258,Z2156,Z2156⟩,⟨Z2887,Z7214,Z2887,Z2887⟩⟩,⟨⟨Z740,(R Z4903 u127 127),Z740,Z740⟩,⟨(R u96 Z1651 96),Z5635,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2314,(R Z6438 u122 122),Z2314,Z2314⟩,⟨Z3208,Z7391,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z176,Z3501,Z7542,Z176⟩,⟨Z1037,Z5132,Z1037,Z1037⟩,⟨Z1866,(R Z5836 u127 127),Z1866,Z1866⟩,⟨(R u112 Z2485 112),Z6778,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u6 Z366 6),Z3820,(R Z7767 u122 122),(R u6 Z366 6)⟩,⟨(R u96 Z1247 96),Z5272,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2017,Z6114,Z2017,Z2017⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7092 u122 122),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z591,Z4762,Z591,Z591⟩,⟨(R u85 Z1512 85),Z5412,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R Z2188 u122 122),Z6298,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2965,Z7260,Z2965,Z2965⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4939,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z5692 u127 127),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2340,Z6572,Z2340,Z2340⟩,⟨Z3318,Z7416,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3375,Z7462,(R u6 (R u1 Z36 1) 6)⟩,⟨Z928,(R Z5035 u127 127),Z928,Z928⟩,⟨(R (R Z1787 u3 3) u33 33),Z5741,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2385 112),(R Z6620 u122 122),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R u65 Z238 65),Z3633,Z7593,(R u65 Z238 65)⟩,⟨(R u6 Z1114 6),Z5173,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨Z1920,(R Z5870 u127 127),Z1920,Z1920⟩,⟨(R u123 (R u113 Z2612 113) 123),Z6817,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨(R Z484 u9 9),Z3866,(R Z7809 u122 122),(R Z484 u9 9)⟩,⟨Z1347,(R Z5312 u127 127),Z1347,Z1347⟩,⟨(R u48 Z2048 48),Z6166,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2786,Z7151,Z2786,Z2786⟩⟩,⟨⟨Z648,Z4806,Z648,Z648⟩,⟨(R u32 Z1577 32),Z5537,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u123 Z2235 123),Z6350,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3105,Z7306,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3427,Z7482,(R Z87 u70 70)⟩,⟨Z972,Z5067,Z972,Z972⟩,⟨Z1818,Z5774,Z1818,Z1818⟩,⟨(R u112 Z2429 112),(R Z6662 u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z310,Z3665,Z7613,Z310⟩,⟨(R u85 Z1178 85),Z5203,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1958,Z5972,Z1958,Z1958⟩,⟨Z2668,(R Z6875 u122 122),Z2668,Z2668⟩⟩,⟨⟨Z511,Z4148,Z7839,Z511⟩,⟨(R u32 Z1420 32),Z5360,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6212,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2839 u127 127),Z7193,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u6 Z680 6),Z4868,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u32 Z1633 32),Z5574,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2280 112),Z6414,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3157 u121 121) u127 127),(R Z7359 u122 122),(R (R Z3157 u121 121) u127 127),(R (R Z3157 u121 121) u127 127)⟩⟩⟩,⟨⟨⟨Z158,Z3458,Z7527,Z158⟩,⟨Z1018,Z5097,Z1018,Z1018⟩,⟨Z1848,(R Z5815 u127 127),Z1848,Z1848⟩,⟨(R u112 Z2473 112),Z6738,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z346,Z3760,Z7744,Z346⟩,⟨(R u32 Z1218 32),Z5253,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1994,Z6014,Z1994,Z1994⟩,⟨(R u113 (R u85 Z2714 85) 113),Z7076,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨Z556,Z4743,Z556,Z556⟩,⟨Z1466,Z5392,Z1466,Z1466⟩,⟨Z2164,Z6266,Z2164,Z2164⟩,⟨Z2892,Z7220,Z2892,Z2892⟩⟩,⟨⟨Z747,Z4908,Z747,Z747⟩,⟨(R u96 Z1655 96),(R Z5646 u127 127),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2326,Z6536,Z2326,Z2326⟩,⟨(R Z3233 u59 59),Z7401,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨Z181,Z3510,Z7548,Z181⟩,⟨Z1041,Z5139,Z1041,Z1041⟩,⟨Z1870,(R Z5849 u127 127),Z1870,Z1870⟩,⟨(R u113 Z2509 113),Z6785,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z386,Z3825,Z7775,Z386⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5287,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2021,Z6130,Z2021,Z2021⟩,⟨Z2768,Z7099,Z2768,Z2768⟩⟩,⟨⟨Z605,Z4771,Z605,Z605⟩,⟨(R u32 Z1530 32),(R Z5417 u127 127),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2204,Z6314,Z2204,Z2204⟩,⟨(R (R u123 (R Z3047 u121 121) 123) u127 127),Z7267,(R (R u123 (R Z3047 u121 121) 123) u127 127),(R (R u123 (R Z3047 u121 121) 123) u127 127)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4946,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1751,(R Z5701 u127 127),Z1751,Z1751⟩,⟨Z2344,Z6580,Z2344,Z2344⟩,⟨Z3323,(R Z7420 u122 122),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3384,Z7467,(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z933 u81 81),(R Z5053 u127 127),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1796,Z5745,Z1796,Z1796⟩,⟨(R u112 Z2389 112),Z6632,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R u6 Z261 6),Z3642,Z7598,(R u6 Z261 6)⟩,⟨(R u85 Z1128 85),Z5178,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1930,Z5891,Z1930,Z1930⟩,⟨(R u123 (R u113 Z2616 113) 123),Z6848,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨Z499,Z3875,(R Z7816 u122 122),Z499⟩,⟨Z1368,Z5332,Z1368,Z1368⟩,⟨(R u112 Z2064 112),Z6174,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2797,Z7158,Z2797,Z2797⟩⟩,⟨⟨Z658,Z4821,Z658,Z658⟩,⟨(R u32 Z1581 32),Z5548,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2249 48),Z6370,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u57 Z3111 57),Z7312,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3434,Z7491,(R u65 Z118 65)⟩,⟨(R Z985 u81 81),Z5071,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1825,Z5779,Z1825,Z1825⟩,⟨(R u112 Z2436 112),Z6676,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3672,Z7619,(R (R Z323 u3 3) u5 5)⟩,⟨(R u85 Z1186 85),Z5224,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z1972 u70 70),Z5990,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2672,Z7039,Z2672,Z2672⟩⟩,⟨⟨Z522,(R Z4512 u127 127),(R Z7850 u122 122),Z522⟩,⟨(R u32 Z1431 32),Z5368,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6220,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2865,Z7201,Z2865,Z2865⟩⟩,⟨⟨(R Z721 u70 70),Z4876,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1643 96),(R Z5583 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2287 112),Z6422,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3176,Z7369,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3488,Z7532,(R Z162 u3 3)⟩,⟨Z1027,Z5107,Z1027,Z1027⟩,⟨Z1856,Z5826,Z1856,Z1856⟩,⟨(R u112 Z2477 112),Z6750,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z350,Z3764,(R Z7751 u122 122),Z350⟩,⟨(R u96 Z1232 96),Z5260,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2006,Z6026,Z2006,Z2006⟩,⟨(R u113 Z2724 113),Z7081,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z561 u73 73),Z4751,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u89 Z1498 89),(R Z5396 u127 127),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2171,Z6276,Z2171,Z2171⟩,⟨(R u57 Z2947 57),Z7248,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z768,Z4915,Z768,Z768⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5652 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2330,Z6548,Z2330,Z2330⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7405,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z186,Z3564,(R Z7554 u122 122),Z186⟩,⟨(R u85 Z1077 85),Z5144,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5855,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6793,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨(R Z403 u70 70),Z3829,(R Z7784 u122 122),(R Z403 u70 70)⟩,⟨Z1321,(R Z5291 u127 127),Z1321,Z1321⟩,⟨Z2026,Z6138,Z2026,Z2026⟩,⟨Z2773,Z7103,Z2773,Z2773⟩⟩,⟨⟨Z616,Z4776,Z616,Z616⟩,⟨(R u96 Z1546 96),Z5464,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u123 Z2218 123),Z6322,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨Z3052,(R Z7275 u122 122),Z3052,Z3052⟩⟩,⟨⟨(R Z904 u17 17),Z4971,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1755,(R Z5707 u127 127),Z1755,Z1755⟩,⟨(R u48 Z2349 48),(R Z6590 u122 122),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3328,Z7446,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3339,Z7453,(R u65 Z20 65)⟩,⟨Z920,Z5004,Z920,Z920⟩,⟨Z1760,(R Z5724 u127 127),Z1760,Z1760⟩,⟨(R u48 Z2361 48),Z6604,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z191,Z3615,(R Z7561 u122 122),Z191⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5152,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1900,(R Z5862 u127 127),Z1900,Z1900⟩,⟨(R u113 Z2555 113),Z6802,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z471,Z3858,Z7797,Z471⟩,⟨(R Z1329 u25 25),Z5303,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2032 48),Z6148,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2779,(R Z7134 u122 122),Z2779,Z2779⟩⟩,⟨⟨Z628,Z4788,Z628,Z628⟩,⟨(R u96 Z1557 96),Z5483,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u123 Z2227 123),Z6332,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R Z3075 u59 59),Z7286,(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3394,Z7473,(R u1 Z45 1)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5059,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1809,Z5757,Z1809,Z1809⟩,⟨(R u48 Z2406 48),Z6649,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u6 (R Z268 u5 5) 6),Z3651,Z7605,(R u6 (R Z268 u5 5) 6)⟩,⟨Z1148,Z5188,Z1148,Z1148⟩,⟨(R u6 Z1942 6),Z5950,(R u6 Z1942 6),(R u6 Z1942 6)⟩,⟨Z2647,Z6862,Z2647,Z2647⟩⟩,⟨⟨Z504,Z3881,(R Z7824 u122 122),Z504⟩,⟨(R u89 Z1398 89),Z5338,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u112 Z2073 112),Z6196,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2820,(R Z7167 u122 122),Z2820,Z2820⟩⟩,⟨⟨(R Z666 u73 73),(R Z4848 u127 127),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1603 96),Z5561,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2260 48),Z6388,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3121,Z7319,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3443,Z7496,(R u65 Z129 65)⟩,⟨Z993,Z5079,Z993,Z993⟩,⟨Z1834,(R Z5788 u127 127),Z1834,Z1834⟩,⟨(R u48 Z2462 48),(R Z6692 u122 122),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z336,Z3712,Z7626,Z336⟩,⟨Z1193,Z5231,Z1193,Z1193⟩,⟨Z1977,Z6000,Z1977,Z1977⟩,⟨Z2677,Z7052,Z2677,Z2677⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z4732 u127 127),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z5376,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2146,Z6242,Z2146,Z2146⟩,⟨Z2872,Z7209,Z2872,Z2872⟩⟩,⟨⟨Z737,(R Z4888 u127 127),Z737,Z737⟩,⟨(R u96 Z1648 96),(R Z5624 u127 127),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2310,Z6432,Z2310,Z2310⟩,⟨(R Z3205 u122 122),(R Z7385 u122 122),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩⟩,⟨⟨⟨Z173,Z3496,Z7538,Z173⟩,⟨Z1034,Z5124,Z1034,Z1034⟩,⟨Z1863,Z5832,Z1863,Z1863⟩,⟨(R u112 Z2482 112),(R Z6761 u122 122),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u6 Z356 6),Z3813,Z7762,(R u6 Z356 6)⟩,⟨(R u96 Z1242 96),Z5266,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2014,Z6108,Z2014,Z2014⟩,⟨Z2749,Z7088,Z2749,Z2749⟩⟩,⟨⟨Z586,Z4758,Z586,Z586⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5408,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R Z2185 u122 122),Z6290,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2958,Z7256,Z2958,Z2958⟩⟩,⟨⟨Z777,Z4927,Z777,Z777⟩,⟨Z1723,(R Z5671 u127 127),Z1723,Z1723⟩,⟨Z2336,Z6566,Z2336,Z2336⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7413,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3357,(R Z7458 u122 122),(R u65 Z30 65)⟩,⟨Z924,(R Z5028 u127 127),Z924,Z924⟩,⟨Z1765,Z5730,Z1765,Z1765⟩,⟨(R u112 Z2376 112),Z6614,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z3619,Z7589,(R u85 (R u65 Z232 65) 85)⟩,⟨(R u85 (R Z1094 u81 81) 85),(R Z5164 u127 127),(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨Z1911,(R Z5867 u127 127),Z1911,Z1911⟩,⟨(R u123 (R u113 Z2603 113) 123),Z6811,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨(R Z480 u9 9),Z3862,Z7803,(R Z480 u9 9)⟩,⟨(R u89 Z1338 89),Z5308,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2044 48),Z6156,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2783,Z7144,Z2783,Z2783⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4799,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),(R Z5508 u127 127),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u123 Z2231 123),(R Z6340 u122 122),(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u123 Z3087 123),Z7297,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3417,Z7478,(R u65 Z69 65)⟩,⟨Z968,Z5064,Z968,Z968⟩,⟨Z1814,Z5766,Z1814,Z1814⟩,⟨(R u48 Z2410 48),Z6654,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z300,Z3660,(R Z7609 u122 122),Z300⟩,⟨Z1168,(R Z5192 u127 127),Z1168,Z1168⟩,⟨Z1953,Z5964,Z1953,Z1953⟩,⟨Z2661,Z6868,Z2661,Z2661⟩⟩,⟨⟨(R Z508 u73 73),Z3886,(R Z7831 u122 122),(R Z508 u73 73)⟩,⟨(R u123 (R u89 Z1402 89) 123),Z5353,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨Z2084,Z6206,Z2084,Z2084⟩,⟨Z2836,(R Z7185 u122 122),Z2836,Z2836⟩⟩,⟨⟨Z671,Z4860,Z671,Z671⟩,⟨(R u32 Z1628 32),(R Z5565 u127 127),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2274 112),Z6400,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3153 u121 121) u127 127),Z7328,(R (R Z3153 u121 121) u127 127),(R (R Z3153 u121 121) u127 127)⟩⟩⟩,⟨⟨⟨Z152,Z3452,Z7522,Z152⟩,⟨Z1005,Z5091,Z1005,Z1005⟩,⟨Z1845,Z5807,Z1845,Z1845⟩,⟨(R u48 Z2469 48),Z6731,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z343,Z3756,(R Z7738 u122 122),Z343⟩,⟨(R u32 Z1210 32),Z5239,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1989,Z6008,Z1989,Z1989⟩,⟨(R u113 Z2708 113),Z7069,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z546,Z4737,Z546,Z546⟩,⟨(R u96 Z1456 96),(R Z5381 u127 127),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2158,Z6260,Z2158,Z2158⟩,⟨Z2888,Z7217,Z2888,Z2888⟩⟩,⟨⟨Z741,Z4904,Z741,Z741⟩,⟨(R u96 Z1652 96),Z5636,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2315,(R Z6440 u122 122),Z2315,Z2315⟩,⟨(R Z3210 u122 122),Z7394,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨Z177,Z3505,(R Z7543 u122 122),Z177⟩,⟨Z1038,Z5133,Z1038,Z1038⟩,⟨Z1867,(R Z5837 u127 127),Z1867,Z1867⟩,⟨(R u112 Z2487 112),Z6779,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z372,Z3821,Z7770,Z372⟩,⟨(R u89 Z1281 89),Z5277,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2018,Z6116,Z2018,Z2018⟩,⟨(R (R Z2757 u50 50) u53 53),Z7094,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z593,Z4763,Z593,Z593⟩,⟨(R u32 Z1521 32),Z5413,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2189,Z6300,Z2189,Z2189⟩,⟨(R u123 Z3035 123),(R Z7262 u122 122),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4941,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z5697 u127 127),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2341,Z6574,Z2341,Z2341⟩,⟨Z3319,Z7417,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3378,Z7463,(R u1 Z37 1)⟩,⟨(R Z930 u81 81),Z5039,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z5742 u127 127),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2386 112),Z6626,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z3635,(R Z7594 u122 122),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 Z1122 85),Z5175,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1922,(R Z5871 u127 127),Z1922,Z1922⟩,⟨(R u113 Z2613 113),Z6840,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z496,Z3868,Z7811,Z496⟩,⟨Z1350,Z5317,Z1350,Z1350⟩,⟨(R u48 Z2050 48),Z6168,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2787,Z7152,Z2787,Z2787⟩⟩,⟨⟨Z652,Z4816,Z652,Z652⟩,⟨(R u32 Z1578 32),Z5542,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2237,Z6362,Z2237,Z2237⟩,⟨(R u57 Z3106 57),Z7307,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3430,(R Z7483 u122 122),(R u65 Z115 65)⟩,⟨Z979,Z5068,Z979,Z979⟩,⟨Z1820,Z5775,Z1820,Z1820⟩,⟨(R u112 Z2431 112),(R Z6664 u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z320,Z3666,Z7614,Z320⟩,⟨Z1181,Z5211,Z1181,Z1181⟩,⟨Z1962,Z5974,Z1962,Z1962⟩,⟨Z2669,(R Z6878 u122 122),Z2669,Z2669⟩⟩,⟨⟨Z512,Z4164,(R Z7841 u122 122),Z512⟩,⟨(R u32 Z1425 32),(R Z5362 u127 127),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2110,Z6214,Z2110,Z2110⟩,⟨Z2840,Z7194,Z2840,Z2840⟩⟩,⟨⟨Z694,Z4869,Z694,Z694⟩,⟨(R u32 Z1634 32),Z5577,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2281 112),Z6416,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3158,Z7361,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z159,Z3460,(R Z7528 u122 122),Z159⟩,⟨Z1019,Z5100,Z1019,Z1019⟩,⟨Z1850,(R Z5816 u127 127),Z1850,Z1850⟩,⟨(R u112 Z2474 112),Z6742,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z347,Z3761,(R Z7745 u122 122),Z347⟩,⟨(R u32 Z1219 32),(R Z5257 u127 127),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1996,Z6016,Z1996,Z1996⟩,⟨(R u113 Z2718 113),Z7077,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z557,Z4744,Z557,Z557⟩,⟨(R (R Z1487 u21 21) u25 25),Z5393,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨Z2166,Z6270,Z2166,Z2166⟩,⟨(R u57 (R u49 Z2898 49) 57),Z7223,(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨Z748,Z4910,Z748,Z748⟩,⟨(R u96 Z1656 96),Z5647,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2327,Z6542,Z2327,Z2327⟩,⟨(R Z3234 u59 59),Z7402,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨Z183,Z3512,(R Z7549 u122 122),Z183⟩,⟨(R u85 Z1070 85),Z5140,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1871,(R Z5851 u127 127),Z1871,Z1871⟩,⟨(R u113 Z2511 113),Z6787,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z389,Z3826,(R Z7779 u122 122),Z389⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5288,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2022,Z6132,Z2022,Z2022⟩,⟨Z2769,Z7100,Z2769,Z2769⟩⟩,⟨⟨Z612,Z4773,Z612,Z612⟩,⟨(R u32 Z1532 32),Z5422,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2211,Z6316,Z2211,Z2211⟩,⟨(R (R u123 (R Z3048 u121 121) 123) u127 127),(R Z7269 u122 122),(R (R u123 (R Z3048 u121 121) 123) u127 127),(R (R u123 (R Z3048 u121 121) 123) u127 127)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4947,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1752,Z5702,Z1752,Z1752⟩,⟨Z2345,Z6584,Z2345,Z2345⟩,⟨Z3325,Z7422,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3385,Z7468,(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z934 u81 81),(R Z5055 u127 127),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1797,(R Z5746 u127 127),Z1797,Z1797⟩,⟨(R u48 Z2402 48),Z6636,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R u6 Z262 6),Z3644,Z7600,(R u6 Z262 6)⟩,⟨(R u85 Z1130 85),Z5183,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u6 Z1931 6),Z5895,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨(R u113 Z2617 113),(R Z6853 u122 122),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z500,Z3876,Z7819,Z500⟩,⟨Z1377,Z5334,Z1377,Z1377⟩,⟨(R u112 Z2065 112),Z6178,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2807,(R Z7160 u122 122),Z2807,Z2807⟩⟩,⟨⟨Z659,Z4822,Z659,Z659⟩,⟨(R u32 Z1582 32),(R Z5550 u127 127),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2253 48),Z6374,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u57 Z3112 57),Z7313,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3436,Z7492,(R u65 Z125 65)⟩,⟨(R Z986 u81 81),(R Z5072 u127 127),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1826,Z5780,Z1826,Z1826⟩,⟨(R u48 Z2456 48),(R Z6678 u122 122),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3680,(R Z7620 u122 122),(R (R Z326 u3 3) u5 5)⟩,⟨(R u85 Z1187 85),Z5225,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z1973 u70 70),Z5992,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2673,Z7040,Z2673,Z2673⟩⟩,⟨⟨Z531,(R Z4588 u127 127),Z531,Z531⟩,⟨(R u32 Z1432 32),Z5369,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6224 u122 122),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2866,Z7202,Z2866,Z2866⟩⟩,⟨⟨(R Z723 u70 70),Z4878,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u96 Z1644 96),(R Z5586 u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2295,Z6424,Z2295,Z2295⟩,⟨Z3181,(R Z7374 u122 122),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3489,Z7533,(R Z163 u3 3)⟩,⟨Z1028,Z5110,Z1028,Z1028⟩,⟨Z1857,(R Z5827 u127 127),Z1857,Z1857⟩,⟨(R u112 Z2478 112),Z6751,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z351,Z3794,Z7753,Z351⟩,⟨(R u96 Z1235 96),Z5261,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2007,Z6028,Z2007,Z2007⟩,⟨(R u113 (R u85 Z2725 85) 113),Z7082,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨(R Z562 u73 73),Z4752,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u89 Z1499 89),Z5399,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2177,Z6278,Z2177,Z2177⟩,⟨(R u57 Z2950 57),Z7249,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z771,Z4916,Z771,Z771⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5658,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2332,Z6552,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7406,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z187,Z3566,Z7556,Z187⟩,⟨(R u85 Z1082 85),Z5145,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z5856 u127 127),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2549 113),Z6796,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z404,Z3830,Z7786,Z404⟩,⟨Z1322,Z5293,Z1322,Z1322⟩,⟨Z2027,Z6140,Z2027,Z2027⟩,⟨Z2774,(R Z7104 u122 122),Z2774,Z2774⟩⟩,⟨⟨Z617,Z4778,Z617,Z617⟩,⟨(R u96 Z1547 96),Z5473,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2219,Z6324,Z2219,Z2219⟩,⟨Z3066,Z7277,Z3066,Z3066⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4984,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1756,Z5712,Z1756,Z1756⟩,⟨(R u48 Z2350 48),(R Z6592 u122 122),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3331,Z7447,Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3341,Z7454,(R u65 Z23 65)⟩,⟨Z921,Z5007,Z921,Z921⟩,⟨Z1761,Z5727,Z1761,Z1761⟩,⟨(R u48 Z2362 48),Z6608,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z192,Z3616,Z7563,Z192⟩,⟨(R u85 (R Z1090 u81 81) 85),(R Z5156 u127 127),(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1901,Z5863,Z1901,Z1901⟩,⟨(R u113 Z2558 113),(R Z6803 u122 122),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z472,Z3859,Z7799,Z472⟩,⟨Z1333,Z5304,Z1333,Z1333⟩,⟨(R u48 Z2035 48),Z6150,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2780,Z7136,Z2780,Z2780⟩⟩,⟨⟨Z634,Z4789,Z634,Z634⟩,⟨(R u96 Z1558 96),Z5486,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2228,Z6334,Z2228,Z2228⟩,⟨(R Z3077 u59 59),(R Z7287 u122 122),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3397,Z7474,(R u65 Z63 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5060,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1810,(R Z5760 u127 127),Z1810,Z1810⟩,⟨(R u48 Z2407 48),Z6650,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R u6 (R Z269 u5 5) 6),Z3654,Z7606,(R u6 (R Z269 u5 5) 6)⟩,⟨Z1155,(R Z5189 u127 127),Z1155,Z1155⟩,⟨(R u6 Z1943 6),Z5958,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨Z2648,Z6863,Z2648,Z2648⟩⟩,⟨⟨Z505,Z3883,Z7826,Z505⟩,⟨(R u123 (R u89 Z1399 89) 123),(R Z5339 u127 127),(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨(R u112 Z2074 112),Z6198,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2823,Z7169,Z2823,Z2823⟩⟩,⟨⟨(R Z667 u73 73),Z4851,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1604 96),Z5562,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2261 48),(R Z6390 u122 122),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3141,Z7322,Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3445,Z7497,(R u65 Z130 65)⟩,⟨Z996,Z5083,Z996,Z996⟩,⟨Z1839,Z5792,Z1839,Z1839⟩,⟨(R u48 Z2465 48),Z6698,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z340,Z3716,(R Z7627 u122 122),Z340⟩,⟨Z1199,Z5233,Z1199,Z1199⟩,⟨Z1978,Z6002,Z1978,Z1978⟩,⟨Z2678,Z7054,Z2678,Z2678⟩⟩,⟨⟨Z543,Z4733,Z543,Z543⟩,⟨(R u96 Z1450 96),Z5377,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2154,Z6244,Z2154,Z2154⟩,⟨Z2873,Z7211,Z2873,Z2873⟩⟩,⟨⟨Z738,(R Z4900 u127 127),Z738,Z738⟩,⟨(R u96 Z1649 96),Z5625,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2312,Z6434,Z2312,Z2312⟩,⟨(R Z3206 u122 122),Z7387,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩⟩,⟨⟨⟨Z174,Z3498,Z7539,Z174⟩,⟨Z1035,Z5125,Z1035,Z1035⟩,⟨Z1864,Z5833,Z1864,Z1864⟩,⟨(R u112 Z2483 112),Z6763,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u6 Z357 6),Z3816,(R Z7763 u122 122),(R u6 Z357 6)⟩,⟨(R u96 Z1244 96),(R Z5267 u127 127),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2015,Z6110,Z2015,Z2015⟩,⟨Z2750,Z7089,Z2750,Z2750⟩⟩,⟨⟨Z588,Z4760,Z588,Z588⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5409,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R Z2186 u122 122),Z6292,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2959,Z7257,Z2959,Z2959⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4929,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1725,(R Z5679 u127 127),Z1725,Z1725⟩,⟨Z2338,Z6568,Z2338,Z2338⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7414,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3359,Z7460,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z926,Z5029,Z926,Z926⟩,⟨Z1770,(R Z5731 u127 127),Z1770,Z1770⟩,⟨(R u112 Z2377 112),Z6616,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R u65 Z233 65),Z3620,Z7590,(R u65 Z233 65)⟩,⟨Z1095,Z5165,Z1095,Z1095⟩,⟨Z1918,(R Z5868 u127 127),Z1918,Z1918⟩,⟨(R u113 Z2604 113),Z6814,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z481 u9 9),Z3863,(R Z7805 u122 122),(R Z481 u9 9)⟩,⟨(R u89 Z1339 89),(R Z5309 u127 127),(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u48 Z2045 48),(R Z6158 u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2784,Z7145,Z2784,Z2784⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4803,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),Z5513,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u123 Z2232 123),Z6346,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u123 Z3088 123),Z7299,(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3420,Z7479,(R u65 Z70 65)⟩,⟨Z969,Z5065,Z969,Z969⟩,⟨Z1815,(R Z5767 u127 127),Z1815,Z1815⟩,⟨(R u48 Z2411 48),Z6656,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z308,Z3661,Z7611,Z308⟩,⟨(R u85 Z1175 85),Z5197,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1955,Z5966,Z1955,Z1955⟩,⟨Z2664,(R Z6871 u122 122),Z2664,Z2664⟩⟩,⟨⟨(R Z509 u73 73),Z3980,(R Z7834 u122 122),(R Z509 u73 73)⟩,⟨(R u123 Z1406 123),Z5358,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u57 Z2086 57),Z6208,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2837 u127 127),Z7187,(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨(R u6 Z676 6),Z4862,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u32 Z1629 32),Z5572,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2275 112),Z6410,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3154 u121 121) u127 127),(R Z7329 u122 122),(R (R Z3154 u121 121) u127 127),(R (R Z3154 u121 121) u127 127)⟩⟩⟩,⟨⟨⟨Z154,Z3454,Z7523,Z154⟩,⟨Z1014,Z5092,Z1014,Z1014⟩,⟨Z1846,Z5809,Z1846,Z1846⟩,⟨(R u48 Z2471 48),Z6734,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z344,Z3758,Z7740,Z344⟩,⟨(R u32 Z1215 32),Z5240,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1990,Z6010,Z1990,Z1990⟩,⟨(R u113 Z2712 113),Z7073,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z547,Z4740,Z547,Z547⟩,⟨(R u96 Z1457 96),Z5385,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2159,Z6262,Z2159,Z2159⟩,⟨Z2890,Z7218,Z2890,Z2890⟩⟩,⟨⟨Z742,Z4905,Z742,Z742⟩,⟨(R u96 Z1653 96),(R Z5637 u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2316,Z6448,Z2316,Z2316⟩,⟨Z3226,(R Z7396 u122 122),Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z179,Z3506,Z7545,Z179⟩,⟨Z1039,(R Z5137 u127 127),Z1039,Z1039⟩,⟨Z1868,(R Z5842 u127 127),Z1868,Z1868⟩,⟨(R u113 Z2506 113),Z6783,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z378,Z3823,Z7771,Z378⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5280,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2019,Z6118,Z2019,Z2019⟩,⟨(R (R Z2759 u50 50) u53 53),Z7097,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z599,Z4768,Z599,Z599⟩,⟨(R u32 Z1522 32),(R Z5414 u127 127),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2198,Z6310,Z2198,Z2198⟩,⟨(R u123 Z3045 123),Z7264,(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4942,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1749,Z5698,Z1749,Z1749⟩,⟨Z2342,Z6576,Z2342,Z2342⟩,⟨Z3320,Z7418,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3380,Z7464,(R u1 Z38 1)⟩,⟨(R Z931 u81 81),Z5040,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5743,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2387 112),Z6628,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R u6 Z258 6),Z3639,Z7596,(R u6 Z258 6)⟩,⟨(R u85 Z1125 85),Z5176,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1923,(R Z5872 u127 127),Z1923,Z1923⟩,⟨(R u113 Z2614 113),Z6841,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z497,Z3873,(R Z7812 u122 122),Z497⟩,⟨(R Z1359 u122 122),Z5322,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u112 Z2058 112),Z6170,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2795,(R Z7155 u122 122),Z2795,Z2795⟩⟩,⟨⟨Z653,Z4817,Z653,Z653⟩,⟨(R u32 Z1579 32),Z5543,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2243 48),Z6366,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3108,Z7310,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3432,Z7485,(R u65 Z116 65)⟩,⟨(R Z983 u81 81),Z5069,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1821,Z5777,Z1821,Z1821⟩,⟨(R u112 Z2432 112),Z6670,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3668,(R Z7615 u122 122),(R (R Z321 u3 3) u5 5)⟩,⟨Z1184,Z5213,Z1184,Z1184⟩,⟨Z1967,Z5978,Z1967,Z1967⟩,⟨Z2670,Z6880,Z2670,Z2670⟩⟩,⟨⟨Z518,Z4172,Z7845,Z518⟩,⟨(R u32 Z1426 32),Z5363,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2130 u121 121),Z6216,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2841,Z7196,Z2841,Z2841⟩⟩,⟨⟨(R Z718 u70 70),Z4874,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u32 Z1636 32),Z5579,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2285 112),Z6418,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3163,Z7364,Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z160,Z3462,Z7530,Z160⟩,⟨Z1022,Z5104,Z1022,Z1022⟩,⟨Z1852,Z5823,Z1852,Z1852⟩,⟨(R u112 Z2475 112),(R Z6745 u122 122),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z348,Z3762,Z7747,Z348⟩,⟨(R u32 Z1221 32),Z5258,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1999,(R Z6018 u122 122),Z1999,Z1999⟩,⟨(R u113 Z2719 113),Z7078,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z559 u73 73),Z4745,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5394,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2167,Z6272,Z2167,Z2167⟩,⟨(R u57 (R u49 Z2901 49) 57),(R Z7224 u122 122),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨Z749,Z4911,Z749,Z749⟩,⟨(R u96 Z1657 96),(R Z5649 u127 127),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2328,Z6544,Z2328,Z2328⟩,⟨Z3235,Z7403,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z184,Z3514,Z7551,Z184⟩,⟨(R u85 Z1071 85),Z5141,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1873,(R Z5852 u127 127),Z1873,Z1873⟩,⟨(R u113 Z2513 113),(R Z6790 u122 122),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z398,Z3827,Z7781,Z398⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5289,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2024,Z6134,Z2024,Z2024⟩,⟨Z2770,Z7101,Z2770,Z2770⟩⟩,⟨⟨Z613,Z4774,Z613,Z613⟩,⟨(R u32 Z1534 32),(R Z5453 u127 127),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2214 u59 59),Z6318,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R u123 (R Z3049 u121 121) 123),Z7271,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z883,Z4953,Z883,Z883⟩,⟨Z1753,(R Z5704 u127 127),Z1753,Z1753⟩,⟨Z2346,Z6586,Z2346,Z2346⟩,⟨Z3326,Z7444,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3388,Z7469,(R u6 (R u1 Z42 1) 6)⟩,⟨Z936,(R Z5056 u127 127),Z936,Z936⟩,⟨Z1798,Z5747,Z1798,Z1798⟩,⟨(R u48 Z2403 48),Z6638,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u6 Z263 6),Z3645,Z7601,(R u6 Z263 6)⟩,⟨Z1134,Z5184,Z1134,Z1134⟩,⟨(R u6 Z1934 6),Z5930,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨Z2628,Z6856,Z2628,Z2628⟩⟩,⟨⟨Z501,Z3878,(R Z7820 u122 122),Z501⟩,⟨(R u89 Z1388 89),Z5335,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2067 112),Z6182,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7162,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z660,(R Z4825 u127 127),Z660,Z660⟩,⟨(R u96 Z1599 96),Z5557,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2254 48),Z6378,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3115,Z7314,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3437,Z7493,(R u65 Z126 65)⟩,⟨(R Z988 u81 81),Z5075,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1827,Z5784,Z1827,Z1827⟩,⟨(R u48 Z2457 48),(R Z6680 u122 122),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z330,Z3703,Z7622,Z330⟩,⟨(R u85 Z1188 85),Z5226,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z1974 u70 70),Z5994,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2674,Z7043,Z2674,Z2674⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z4620 u127 127),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5370,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2136,Z6234,Z2136,Z2136⟩,⟨Z2867,Z7205,Z2867,Z2867⟩⟩,⟨⟨Z724,Z4879,Z724,Z724⟩,⟨(R u96 Z1645 96),(R Z5597 u127 127),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2304,Z6426,Z2304,Z2304⟩,⟨Z3182,Z7376,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3491,Z7534,(R Z164 u3 3)⟩,⟨Z1029,Z5113,Z1029,Z1029⟩,⟨Z1858,Z5828,Z1858,Z1858⟩,⟨(R u112 Z2479 112),Z6754,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z352,Z3799,(R Z7756 u122 122),Z352⟩,⟨(R u96 Z1236 96),Z5263,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2009,Z6102,Z2009,Z2009⟩,⟨(R u113 (R u85 Z2726 85) 113),Z7085,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨(R Z564 u73 73),Z4754,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u85 Z1501 85),Z5403,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2180,Z6280,Z2180,Z2180⟩,⟨(R u57 Z2952 57),Z7250,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z773,Z4921,Z773,Z773⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5662 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2333,Z6556,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7407,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z188,Z3589,Z7557,Z188⟩,⟨(R u85 Z1083 85),Z5146,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5857,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2551 113),Z6798,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z405 u70 70),Z3831,(R Z7788 u122 122),(R Z405 u70 70)⟩,⟨Z1324,Z5296,Z1324,Z1324⟩,⟨Z2028,Z6142,Z2028,Z2028⟩,⟨Z2775,Z7106,Z2775,Z2775⟩⟩,⟨⟨Z618,Z4779,Z618,Z618⟩,⟨(R u96 Z1548 96),Z5476,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u123 Z2223 123),Z6326,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3067,(R Z7280 u122 122),Z3067,Z3067⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4988,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1757,Z5713,Z1757,Z1757⟩,⟨(R u48 Z2351 48),Z6598,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3333,Z7449,Z3333,Z3333⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41262 ok41262)
