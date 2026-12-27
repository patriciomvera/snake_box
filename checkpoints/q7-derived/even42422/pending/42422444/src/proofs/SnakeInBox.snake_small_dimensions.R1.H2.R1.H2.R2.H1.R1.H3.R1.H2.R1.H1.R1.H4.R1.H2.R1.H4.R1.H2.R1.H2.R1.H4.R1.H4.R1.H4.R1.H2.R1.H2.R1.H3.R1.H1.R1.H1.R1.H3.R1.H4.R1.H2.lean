import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s29144 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 12684992653) (lf 6641530511643681980440) (lf 12684992653) (lf 12684992653)) (node (lf 13893197967) (lf 9298276015816687157320) (lf 13893197967) (lf 13893197967)) (node (lf 1974481) (lf 891790796242894862) (lf 1974481) (lf 1974481))) (node (node (lf 7527046280383705464964) (lf 900809545872900120) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3825639465) (lf 7896044216647034552344) (lf 3825639465) (lf 3825639465)) (node (lf 5973401673) (lf 1157552657113350158) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302812360920) (lf 9224281854147646013476) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14362787998) (lf 837765199141748782) (lf 14362787998) (lf 14362787998)) (node (lf 12819226783) (lf 7527109338470707314718) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 13557309514) (lf 8523604055) (lf 8523604055)) (node (lf 3318163) (lf 9224416983027188301898) (lf 3318163) (lf 3318163))) (node (node (lf 125906229502117) (lf 1080981569252753494) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514274869385) (lf 7822338316140471222316) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 7305649318299359805448) (lf 16577781959) (lf 16577781959)) (lf 3359031))) (node (node (node (lf 1188989886728896521) (lf 3424633) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1450033) (lf 7822131139562495524888) (lf 1450033) (lf 1450033)) (node (lf 14027448525) (lf 9372081028500401651824) (lf 14027448525) (lf 14027448525)) (node (lf 68727329169461) (lf 8560199055398266290190) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96217938927759) (lf 837759151358033948) (lf 96217938927759) (lf 96217938927759)) (node (lf 1531963) (lf 6198817663272125448220) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 747687700647411745) (lf 16711885001) (lf 16711885001)) (node (lf 69827243499579) (lf 7305793449980110340134) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 120409073901723) (lf 963869287243235380) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548465) (lf 8855220874082240544808) (lf 1548465) (lf 1548465)) (node (lf 778333) (lf 1157559257807093828) (lf 778333) (lf 778333)) (lf 3375377)) (node (node (lf 1384489) (lf 6346364587667236257808) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 9150485876150976970798) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 111059801817096) (lf 136904835899561) (lf 136904835899561)) (lf 3162439))) (node (node (node (lf 900812294652559497) (lf 3383707) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879686289) (lf 9371702677753190219800) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 1157532865501102088) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 107762474844202) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 82209907429036952849072136) (lf 837759151492251678) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107765) (lf 7379481341585722294300) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356763) (lf 1157536165915082788) (lf 138003676356763) (lf 138003676356763)) (node (lf 114852675792889672658288700) (lf 1044946171204288554) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1288081172622204942) (lf 900822190994817082) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 117111747322053) (lf 7600959370658021179432) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810641) (lf 1099005863232700520) (lf 1810641) (lf 1810641)) (lf 3359007)) (node (node (lf 128104984289447) (lf 6641539514444890226704) (lf 128104984289447) (lf 128104984289447)) (node (lf 51132458688581) (lf 9371846808334429126708) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175112365) (lf 747674506776330252) (lf 16175112365) (lf 16175112365)) (lf 3457357))) (node (node (node (lf 95117487743115) (lf 918823943845543952) (lf 95117487743115) (lf 95117487743115)) (node (lf 134153036538020) (lf 7600842268271616311320) (lf 134153036538020) (lf 134153036538020)) (node (lf 12618104422856315822150) (lf 9396297740) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1144050661371723958) (lf 9224119724561060380708) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 696345) (lf 900812295390167080) (lf 696345) (lf 696345)) (node (lf 4228341815) (lf 6862945487022662680606) (lf 4228341815) (lf 4228341815)) (node (lf 14832853197) (lf 344097) (lf 14832853197) (lf 14832853197)) (node (lf 140204578889951) (lf 137452242026566) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1319071) (lf 1135017068199903304) (lf 1319071) (lf 1319071)) (node (lf 117661570236615) (lf 9150666016837537234984) (lf 117661570236615) (lf 117661570236615)) (node (lf 16443580645) (lf 639585916695986184) (lf 16443580645) (lf 16443580645)) (lf 3375401)) (node (node (lf 1342130966965354539) (lf 7379508356586416799760) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 14027432077) (lf 9371900852629469298742) (lf 14027432077) (lf 14027432077)) (node (lf 16174932143) (lf 1098962981004148750) (lf 16174932143) (lf 16174932143)) (lf 3473761)))) (node (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 34637770743847) (lf 7600761203478323494936) (lf 34637770743847) (lf 34637770743847)) (node (lf 8191291231262545068174) (lf 9372062994310682837068) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175145169) (lf 1125977980355821582) (lf 16175145169) (lf 16175145169))) (node (node (lf 1171471) (lf 963859940656201752) (lf 1171471) (lf 1171471)) (node (lf 8120639529) (lf 9371846792941266337816) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 90170288537633) (lf 8120901717) (lf 8120901717)) (node (lf 9445854496202495295672) (lf 891803990382428198) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12416393353) (lf 954858789453594670) (lf 12416393353) (lf 12416393353)) (node (lf 516129) (lf 9372080983420424912926) (lf 516129) (lf 516129)) (node (lf 8523603999) (lf 17248878696) (lf 8523603999) (lf 8523603999)) (lf 3482023)) (node (node (lf 8412526037914533249156) (lf 1080983768276009050) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107132035269) (lf 9372026947921477763116) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 7231871349203642138632) (lf 66528037642313) (lf 66528037642313)) (lf 3375425))) (node (node (node (lf 110510650499205) (lf 3187075) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583703087) (lf 9150296712871999160344) (lf 7583703087) (lf 7583703087)) (node (lf 14027432137) (lf 141303619682337) (lf 14027432137) (lf 14027432137)) (node (lf 13724936101522781667380) (lf 9076897040647423164430) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 113811198697611) (lf 954852741669879836) (lf 113811198697611) (lf 113811198697611)) (node (lf 138001528610971) (lf 7600770212876601507868) (lf 138001528610971) (lf 138001528610971)) (node (lf 1794139) (lf 141298250367012) (lf 1794139) (lf 1794139)) (node (lf 140204713140443) (lf 9076843010646034153510) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 981886983818403978) (lf 1135006073083625524) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1515681) (lf 7527082322370501181480) (lf 1515681) (lf 1515681)) (node (lf 761937) (lf 909835981346619425) (lf 761937) (lf 761937)) (lf 3490065)) (node (node (lf 57727112241189) (lf 7379382255796850196496) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486246157188956235) (lf 9371900848231422787630) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 136904835670185) (lf 137448081276936) (lf 136904835670185) (lf 136904835670185)) (lf 3342663))) (node (node (node (lf 10403045515) (lf 3506559) (lf 10403045515) (lf 10403045515)) (node (lf 16174686353) (lf 7379472332187444281368) (lf 16174686353) (lf 16174686353)) (node (lf 14832804037) (lf 1044909887320236040) (lf 14832804037) (lf 14832804037)) (node (lf 65428660084791) (lf 13288816710) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 114908697059469) (lf 954852741804097566) (lf 114908697059469) (lf 114908697059469)) (node (lf 12685107381) (lf 7527082315773431414812) (lf 12685107381) (lf 12685107381)) (node (lf 138003407790235) (lf 1157559255659610148) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245757) (lf 1126034055449444394) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10671579279) (lf 963872585778118714) (lf 10671579279) (lf 10671579279)) (node (lf 1026932878649892996) (lf 7600977385056530694184) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2105561) (lf 1157560360539963508) (lf 2105561) (lf 2105561)) (lf 3490079)) (node (node (lf 101716168319113) (lf 8043492064049366286352) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249052440094493409292) (lf 9371864822732938641460) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 15369609389) (lf 9395585036) (lf 15369609389) (lf 15369609389)) (lf 3440975))) (node (node (node (lf 112711552835723) (lf 981874338628845584) (lf 112711552835723) (lf 112711552835723)) (node (lf 65425170161703) (lf 7379508360984463310872) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564384967) (lf 891789696731193356) (lf 14564384967) (lf 14564384967)) (node (lf 66528440393833) (lf 1044925280483098660) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3557007385) (lf 963862690173468712) (lf 3557007385) (lf 3557007385)) (node (lf 4228309023) (lf 7527046288075924013086) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 141300532297770) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099733975230) (lf 137452510462026) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1351843) (lf 1135019267223158860) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 9372080988917983051816) (lf 1646665) (lf 1646665)) (node (lf 1876165) (lf 7453124191697502322696) (lf 1876165) (lf 1876165)) (lf 3522857)) (node (node (lf 33538124898341) (lf 7600959357463881646096) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695823) (lf 9372080996614564446262) (lf 1695823) (lf 1695823)) (node (lf 139654084739278) (lf 90169483231246) (lf 139654084739278) (lf 139654084739278)) (lf 3162467)))) (node (node (node (node (lf 13221601413) (lf 3277173) (lf 13221601413) (lf 13221601413)) (node (lf 11142112670088899641358) (lf 6198817661073102192664) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7583965263) (lf 9372081009808703979598) (lf 7583965263) (lf 7583965263)) (node (lf 8255348851) (lf 127552879132686) (lf 8255348851) (lf 8255348851))) (node (node (lf 43433863667727) (lf 1134996726496591896) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639129) (lf 7822347312344609701912) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 2105498) (lf 8120901657) (lf 8120901657)) (node (lf 69827377979451) (lf 1125991174495354918) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 87421711769739) (lf 1135002774548742190) (lf 87421711769739) (lf 87421711769739)) (node (lf 401441) (lf 7822194198753371848744) (lf 401441) (lf 401441)) (node (lf 14967070879) (lf 16778215457) (lf 14967070879) (lf 14967070879)) (lf 3178761)) (node (node (lf 161631296618535) (lf 1117024659922944112) (lf 161631296618535) (lf 161631296618535)) (node (lf 128106595131529) (lf 7600869301964008489006) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361844068098120) (lf 9127149576) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3506497))) (node (node (node (lf 92919001391241) (lf 3375485) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288670225) (lf 6641584554839210524696) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 88521021915144) (lf 14027399313) (lf 14027399313)) (node (lf 136905641074869) (lf 11141333030) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 927837191354310794) (lf 1116982328255512604) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 137451571470490) (lf 9371657643955939688476) (lf 137451571470490) (lf 137451571470490)) (node (lf 12765696389844770185290) (lf 882795691481792545) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 139654890217690) (lf 13556596778) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 121506572230797) (lf 918834390481076278) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105505) (lf 9371756729744811786280) (lf 2105505) (lf 2105505)) (node (lf 663585) (lf 1157559257941311558) (lf 663585) (lf 663585)) (lf 3473689)) (node (node (lf 57727112241161) (lf 5829873768000938803216) (lf 57727112241161) (lf 57727112241161)) (node (lf 119860593524939) (lf 9371765743541136310324) (lf 119860593524939) (lf 119860593524939)) (node (lf 9150634525732254580904) (lf 9224281838754483224584) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3539273))) (node (node (node (lf 24740957921293) (lf 734173610343907344) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325524299813) (lf 7895981166252251250712) (lf 64325524299813) (lf 64325524299813)) (node (lf 134705007206597) (lf 1157559253780561928) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798705064518622036022) (lf 16510042230) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 97316510998665) (lf 1116982328389730334) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685058221) (lf 7822239228152575868956) (lf 12685058221) (lf 12685058221)) (node (lf 6241869901) (lf 882796790993436705) (lf 6241869901) (lf 6241869901)) (node (lf 16980549821) (lf 127556503011396) (lf 16980549821) (lf 16980549821))) (node (node (lf 14966579343) (lf 1135009371618508858) (lf 14966579343) (lf 14966579343)) (node (lf 47834058006599) (lf 9371864816135868874792) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445732885817342951584) (lf 6051162634893771505672) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3227941)) (node (node (lf 8560118009301034123428) (lf 7379454313390888255504) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121509793849541) (lf 9150539922645040398388) (lf 121509793849541) (lf 121509793849541)) (node (lf 131956697825452) (lf 127552744914956) (lf 131956697825452) (lf 131956697825452)) (lf 3359063))) (node (node (node (lf 112710479126669) (lf 734172511369134104) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819292327) (lf 9371756720948718764056) (lf 12819292327) (lf 12819292327)) (node (lf 1827031) (lf 1157559254048997388) (lf 1827031) (lf 1827031)) (node (lf 136905775554793) (lf 111061680865316) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282224793) (lf 1134999476013858856) (lf 12282224793) (lf 12282224793)) (node (lf 8523341855) (lf 7527055295275178770462) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 141303619682346) (lf 16980353181) (lf 16980353181)) (node (lf 1056889) (lf 135256305746036) (lf 1056889) (lf 1056889))) (node (node (lf 160531650773029) (lf 1080977171206242382) (lf 160531650773029) (lf 160531650773029)) (node (lf 40136939708425) (lf 7379508371979579588652) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 747682209665957896) (lf 15369543845) (lf 15369543845)) (lf 3309867)) (node (node (lf 90671650296583557193433100) (lf 9371864802941729341456) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027448523) (lf 9371900854828492554298) (lf 14027448523) (lf 14027448523)) (node (lf 139653413453998) (lf 9002749776382260445198) (lf 139653413453998) (lf 139653413453998)) (lf 3309923)))) (node (node (node (node (lf 22541666230281) (lf 3252619) (lf 22541666230281) (lf 22541666230281)) (node (lf 12819226791) (lf 6862900447727854010392) (lf 12819226791) (lf 12819226791)) (node (lf 5436448785) (lf 9372026971011221946454) (lf 5436448785) (lf 5436448785)) (node (lf 64329148440629) (lf 7453376396575170412558) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1216014783430770703) (lf 774708756574732316) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16711622837) (lf 9371900836136794882072) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 111061009776673) (lf 14564384921) (lf 14564384921)) (node (lf 68727731871803) (lf 127554489745446) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 120407060603019) (lf 900818892459933748) (lf 120407060603019) (lf 120407060603019)) (node (lf 1564849) (lf 7527055300772736909352) (lf 1564849) (lf 1564849)) (node (lf 17114587343) (lf 1157533969039278148) (lf 17114587343) (lf 17114587343)) (lf 3326221)) (node (node (lf 127005875314855) (lf 1144052854756982908) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560226109437932765320) (lf 7527172397661583638574) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803303) (lf 1044909887320309768) (lf 136905372803303) (lf 136905372803303)) (lf 3195205))) (node (node (node (lf 756688309946753156) (lf 3473789) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879702697) (lf 7527028270378879615000) (lf 11879702697) (lf 11879702697)) (node (lf 14631485652) (lf 747686057956655112) (lf 14631485652) (lf 14631485652)) (node (lf 1135043461982617780) (lf 1098969578879221798) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 44531361898509) (lf 774708756708950046) (lf 44531361898509) (lf 44531361898509)) (node (lf 4094124077) (lf 6641602571436743295004) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139083) (lf 891802890870751265) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 16778215466) (lf 2072701) (lf 2072701))) (node (node (lf 990895282853224602) (lf 1080963977066709046) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1459212463857270853) (lf 8855256902879259574312) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827025) (lf 1098989367538040865) (lf 1827025) (lf 1827025)) (lf 3391773)) (node (node (lf 89464347826477860678565896) (lf 7600761199080276983824) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119860593516682) (lf 7527172400960118521908) (lf 119860593516682) (lf 119860593516682)) (node (lf 8255266859) (lf 10335911948) (lf 8255266859) (lf 8255266859)) (lf 3293515))) (node (node (node (lf 1206988891270283277) (lf 810737552788455440) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 103366442524836) (lf 6715398552731947221016) (lf 103366442524836) (lf 103366442524836)) (node (lf 65427317907527) (lf 738678858970333196) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905775440055) (lf 91270471270436) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 7674638256168252850312) (lf 783718705078321192) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16980091053) (lf 7822320292945868685340) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 1044926379994693665) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186634616894) (lf 111063962566726) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270367) (lf 954873083104755784) (lf 270367) (lf 270367)) (node (lf 179226167328839) (lf 8043735271623384268840) (lf 179226167328839) (lf 179226167328839)) (node (lf 1876131) (lf 8559919828922833928200) (lf 1876131) (lf 1876131)) (lf 3211559)) (node (node (lf 8560118009301034107016) (lf 7527046280379342618640) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 121509793849485) (lf 9372080995515052818484) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175128783) (lf 738675010813853710) (lf 16175128783) (lf 16175128783)) (lf 3318163))) (node (node (node (lf 112711552835717) (lf 783715955561054232) (lf 112711552835717) (lf 112711552835717)) (node (lf 3825655861) (lf 7822239225953552613400) (lf 3825655861) (lf 3825655861)) (node (lf 14967038151) (lf 10805690382) (lf 14967038151) (lf 14967038151)) (node (lf 136905775325369) (lf 137449960325156) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12215107736) (lf 918828892922937388) (lf 12215107736) (lf 12215107736)) (node (lf 17114325179) (lf 7600869293167915466782) (lf 17114325179) (lf 17114325179)) (node (lf 6376087631) (lf 13288128545) (lf 6376087631) (lf 6376087631)) (node (lf 2105593) (lf 9076689904751377694788) (lf 2105593) (lf 2105593))) (node (node (lf 95119098552453) (lf 1080980469741125716) (lf 95119098552453) (lf 95119098552453)) (node (lf 99135754527527676485877768) (lf 9371756731943835041836) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 1107970179856252936) (lf 15638257831) (lf 15638257831)) (lf 3457325)) (node (node (lf 11879686309) (lf 5829873772398985314328) (lf 11879686309) (lf 11879686309)) (node (lf 13893198023) (lf 9150539933640156676168) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200477232) (lf 7305658328797149446158) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3260777))))) (node (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (node (lf 846773498580074636) (lf 6862891440528599253016) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972615) (lf 9372062992111659581512) (lf 14966972615) (lf 14966972615)) (node (lf 1974449) (lf 909805195020812302) (lf 1974449) (lf 1974449))) (node (node (lf 7527046286980976582794) (lf 918823944382414872) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3825639449) (lf 7527172385566955733016) (lf 3825639449) (lf 3825639449)) (node (lf 8120901719) (lf 1098966829294845966) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302812360888) (lf 9076843009546522525732) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1253401) (lf 900815593925050414) (lf 1253401) (lf 1253401)) (node (lf 17114325167) (lf 7822257243650597011486) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 13557047370) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 9224471026222716846154) (lf 3350935) (lf 3350935))) (node (node (lf 6641602578041397330052) (lf 1117010366271782998) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128107132035271) (lf 7822347323339725979692) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 8560027915313891016712) (lf 16577781927) (lf 16577781927)) (lf 3359035))) (node (node (node (lf 1188989886728962057) (lf 3449251) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3288719405) (lf 7895918115857467949080) (lf 3288719405) (lf 3288719405)) (node (lf 14027448521) (lf 9372081032898448162936) (lf 14027448521) (lf 14027448521)) (node (lf 13724936103172250681428) (lf 9002920913168100835342) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 113810124972175) (lf 900809546141335580) (lf 113810124972175) (lf 113810124972175)) (node (lf 67624193450027) (lf 6346391615862070296604) (lf 67624193450027) (lf 67624193450027)) (node (lf 14564270233) (lf 747687708901818404) (lf 14564270233) (lf 14564270233)) (node (lf 67627683373115) (lf 8560172046994641551398) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 837756402579759242) (lf 981883685752750132) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1548449) (lf 9150368779262130241576) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 1107993268392067105) (lf 778329) (lf 778329)) (lf 3408145)) (node (node (lf 26940786663461) (lf 6420151563962208682000) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033081294923) (lf 7822338317239982850094) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803273) (lf 127552476479496) (lf 136905372803273) (lf 136905372803273)) (lf 3211591))) (node (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (node (lf 16174686381) (lf 6420241640352802766872) (lf 16174686381) (lf 16174686381)) (node (lf 7852433477) (lf 891801246032773128) (lf 7852433477) (lf 7852433477)) (node (lf 69827109511223) (lf 127553684439082) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 82209907429036952849055752) (lf 900809546275553310) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094009373) (lf 7600842270470639566876) (lf 4094009373) (lf 4094009373)) (node (lf 16846119115) (lf 1044925280483049505) (lf 16846119115) (lf 16846119115)) (node (lf 14020102025499227422780) (lf 1098989367538040874) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1288081174635479071) (lf 918836589504331834) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 112713432342661) (lf 7822320299542938452008) (lf 112713432342661) (lf 112713432342661)) (node (lf 2105565) (lf 1157559260223012968) (lf 2105565) (lf 2105565)) (lf 3408159)) (node (node (lf 128105521160359) (lf 6862900443329807499280) (lf 128105521160359) (lf 128105521160359)) (node (lf 42336231399437) (lf 7600977391653600460852) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980517069) (lf 91268860657676) (lf 16980517069) (lf 16980517069)) (lf 3490125))) (node (node (node (lf 112709673787531) (lf 927831143100301328) (lf 112709673787531) (lf 112709673787531)) (node (lf 1098981675520925860) (lf 7822203197156533583896) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564384967) (lf 882782497342234636) (lf 14564384967) (lf 14564384967)) (node (lf 1117028512710705334) (lf 11006197796) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 434205) (lf 918826693899681832) (lf 434205) (lf 434205)) (node (lf 4228341791) (lf 8043537107742221467678) (lf 4228341791) (lf 4228341791)) (node (lf 16980353243) (lf 1318954) (lf 16980353243) (lf 16980353243)) (node (lf 17114816735) (lf 127556905664586) (lf 17114816735) (lf 17114816735))) (node (node (lf 1319069) (lf 1144024267454660680) (lf 1319069) (lf 1319069)) (node (lf 126457663258823) (lf 9372026945722454507560) (lf 126457663258823) (lf 126457663258823)) (node (lf 15638241477) (lf 78074452492296) (lf 15638241477) (lf 15638241477)) (lf 3408169)) (node (node (lf 1342130966965370923) (lf 7822230214356251344912) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 13758931085) (lf 9150666024534118629430) (lf 13758931085) (lf 13758931085)) (node (lf 17114652879) (lf 1107970180258906126) (lf 17114652879) (lf 17114652879)) (lf 3490145)))) (node (node (node (node (lf 11074084997) (lf 3506545) (lf 11074084997) (lf 11074084997)) (node (lf 25841409253391) (lf 7895909108658213191704) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712209) (lf 9372081008709192351820) (lf 1712209) (lf 1712209)) (node (lf 16175145137) (lf 107761669537806) (lf 16175145137) (lf 16175145137))) (node (node (lf 25840603766799) (lf 981874339165716504) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639513) (lf 7600977376260437671960) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 90170759266340) (lf 5973385241) (lf 5973385241)) (node (lf 2056315) (lf 909818389160345638) (lf 2056315) (lf 2056315))) (node (node (lf 14563877001) (lf 963865988708352046) (lf 14563877001) (lf 14563877001)) (node (lf 1056831) (lf 7379472340983537303592) (lf 1056831) (lf 1056831)) (node (lf 14967070935) (lf 16375881844) (lf 14967070935) (lf 14967070935)) (lf 3514795)) (node (node (lf 8412526040113556504708) (lf 1117012565295038554) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455598217) (lf 9372080991117006307372) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642281) (lf 7305658325498614562824) (lf 66528037642281) (lf 66528037642281)) (lf 3408193))) (node (node (node (lf 92919001325701) (lf 3219847) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288703017) (lf 9297870665461944008728) (lf 3288703017) (lf 3288703017)) (node (lf 16174948557) (lf 1157502079175065608) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028053) (lf 11007115300) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 783713206245908618) (lf 963859940924637212) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 104466222637210) (lf 7895918118056491204636) (lf 104466222637210) (lf 104466222637210)) (node (lf 67626206978123) (lf 11006148641) (lf 67626206978123) (lf 67626206978123)) (node (lf 140204713140411) (lf 9224416963235979001894) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 981886983952621706) (lf 1144013272338382900) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 2105529) (lf 7600869298665473605672) (lf 2105529) (lf 2105529)) (node (lf 761889) (lf 909835987185123398) (lf 761889) (lf 761889)) (lf 3522833)) (node (node (lf 26940786663433) (lf 7822104113566684741648) (lf 26940786663433) (lf 26940786663433)) (node (lf 1486246157188972619) (lf 9150666020136072118318) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 9150666052579048063176) (lf 8560172030501967134728) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424585))) (node (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 7527046284777389129752) (lf 1482805) (lf 1482805)) (node (lf 16443482325) (lf 1044923633363648520) (lf 16443482325) (lf 16443482325)) (node (lf 69826975031351) (lf 13557252170) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 97316511015049) (lf 963859941058854942) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685107373) (lf 7600869292068403839004) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029609626) (lf 91270269976614) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599005) (lf 1126035154961088554) (lf 16980599005) (lf 16980599005))) (node (node (lf 12819095707) (lf 981886984287633466) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276696404100) (lf 7822338313941447966760) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1777825) (lf 1157562559563251828) (lf 1777825) (lf 1777825)) (lf 3522847)) (node (node (lf 128104447385737) (lf 9297870661063897497616) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082885) (lf 7822347327737772490804) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980222125) (lf 107761535320076) (lf 16980222125) (lf 16980222125)) (lf 3457359))) (node (node (node (lf 86321394720901) (lf 1080953530431176720) (lf 86321394720901) (lf 86321394720901)) (node (lf 1396180759832100919) (lf 7527082313574408159256) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 16577667287) (lf 1157533965281181708) (lf 16577667287) (lf 16577667287)) (node (lf 113643749955258445950812216) (lf 1125990074983727140) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5704491033) (lf 981877088682983464) (lf 5704491033) (lf 5704491033)) (node (lf 8523341879) (lf 7822194193255813709854) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 141300800765994) (lf 14832803997) (lf 14832803997)) (node (lf 2105473) (lf 134155988795496) (lf 2105473) (lf 2105473))) (node (node (lf 1368227) (lf 1144026466477916236) (lf 1368227) (lf 1368227)) (node (lf 44535120453701) (lf 6641611587432091074604) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876133) (lf 8559928836122088685576) (lf 1876133) (lf 1876133)) (lf 3162411)) (node (node (lf 24741897609229) (lf 7822320286348798918672) (lf 24741897609229) (lf 24741897609229)) (node (lf 43435743043599) (lf 9298059835337991585850) (lf 43435743043599) (lf 43435743043599)) (node (lf 139654084739246) (lf 7305649321597894688782) (lf 139654084739246) (lf 139654084739246)) (lf 3195235)))) (node (node (node (node (lf 13221798021) (lf 3309941) (lf 13221798021) (lf 13221798021)) (node (lf 97318524477583) (lf 6346391613663047041048) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465169) (lf 9371909876321398472788) (lf 5436465169) (lf 5436465169)) (node (lf 8255365235) (lf 134149948997646) (lf 8255365235) (lf 8255365235))) (node (node (lf 1215997190170869775) (lf 1144003925751349272) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16711622839) (lf 7896134288639582126104) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 107762474844193) (lf 14564384981) (lf 14564384981)) (node (lf 68727732068443) (lf 107763280150566) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 102815008792731) (lf 1144009973803499566) (lf 102815008792731) (lf 102815008792731)) (node (lf 96718788214909369626001440) (lf 7895981175048344272936) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038159) (lf 17249026170) (lf 14967038159) (lf 14967038159)) (lf 3293449)) (node (node (lf 161631833489447) (lf 1135039058432458864) (lf 161631833489447) (lf 161631833489447)) (node (lf 128107132035209) (lf 7822230230848925761582) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621361844068098088) (lf 882780298319052808) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3522881))) (node (node (node (lf 110511187435657) (lf 3391869) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703081) (lf 6715371531134182948888) (lf 7583703081) (lf 7583703081)) (node (lf 16174948497) (lf 738665108095639560) (lf 16174948497) (lf 16174948497)) (node (lf 139104664330421) (lf 882796796765044774) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1187857) (lf 1134996726765027356) (lf 1187857) (lf 1187857)) (node (lf 137451705688218) (lf 6641584557038233780252) (lf 137451705688218) (lf 137451705688218)) (node (lf 14832853195) (lf 882795697723179044) (lf 14832853195) (lf 14832853195)) (node (lf 139654890217658) (lf 15570108458) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 121508719730843) (lf 927841589735833654) (lf 121508719730843) (lf 121508719730843)) (node (lf 9445588753034933305504) (lf 7379517376979811090472) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 106390194915959185433296928) (lf 1157562556476244038) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490073)) (node (node (lf 57727112224777) (lf 6198808649475800924176) (lf 57727112224777) (lf 57727112224777)) (node (lf 981897982156300426) (lf 7379535397975390371892) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9150666052579047833768) (lf 9076842994153359736840) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3162443))) (node (node (node (lf 42333143965709) (lf 756694357259911184) (lf 42333143965709) (lf 42333143965709)) (node (lf 7852171301) (lf 8043555118842196099096) (lf 7852171301) (lf 7852171301)) (node (lf 1098999269854716100) (lf 1107974028146950152) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204444672215) (lf 16778477690) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 114908697043081) (lf 1134996726899245086) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685058205) (lf 9371765730346996776988) (lf 12685058205) (lf 12685058205)) (node (lf 8389369947) (lf 1157532867514368038) (lf 8389369947) (lf 8389369947)) (node (lf 16980353213) (lf 134153572876356) (lf 16980353213) (lf 16980353213))) (node (node (lf 14966841503) (lf 1144016570873266234) (lf 14966841503) (lf 14966841503)) (node (lf 1468220762757857351) (lf 7896134297435675148328) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 942187) (lf 6124949611188743929864) (lf 942187) (lf 942187)) (lf 3309861)) (node (node (lf 8560081976655523119240) (lf 8043537100045640073232) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13758980293) (lf 9298113875234985246772) (lf 13758980293) (lf 13758980293)) (node (lf 138554572898476) (lf 134149814779916) (lf 138554572898476) (lf 138554572898476)) (lf 3424599))) (node (node (node (lf 112711552868493) (lf 734173610880778264) (lf 112711552868493) (lf 112711552868493)) (node (lf 16577388711) (lf 7379517368183718068248) (lf 16577388711) (lf 16577388711)) (node (lf 16577650887) (lf 141297580097550) (lf 16577650887) (lf 16577650887)) (node (lf 136905775554777) (lf 127554355527716) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14429708441) (lf 1144006675268616232) (lf 14429708441) (lf 14429708441)) (node (lf 12819325111) (lf 7822203200455068467230) (lf 12819325111) (lf 12819325111)) (node (lf 9298154428528259072156) (lf 141303753916458) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1056881) (lf 137455329034356) (lf 1056881) (lf 1056881))) (node (node (lf 160532187643941) (lf 1117005968225271886) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729259986953) (lf 7527082324569524437036) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908967) (lf 84671522488328) (lf 1908967) (lf 1908967)) (lf 3326251)) (node (node (lf 11068316686594672508964) (lf 9372026932528314974224) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 114912858300559) (lf 9372026955618059157562) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 9076536752677232869390) (lf 1974385) (lf 1974385)) (lf 3342691)))) (node (node (node (node (lf 40133852274697) (lf 3277175) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745419407) (lf 7379409281792660979736) (lf 11745419407) (lf 11745419407)) (node (lf 7583965257) (lf 9372081014206750490710) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867093) (lf 8560181040999756775438) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 87420906365067) (lf 783715955829489692) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416524441) (lf 9371909843336049639448) (lf 12416524441) (lf 12416524441)) (node (lf 14564368585) (lf 127554154610792) (lf 14564368585) (lf 14564368585)) (node (lf 69827243696219) (lf 134151559610406) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 120409073885339) (lf 918833290969448500) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564833) (lf 7600842277067709333544) (lf 1564833) (lf 1564833)) (node (lf 14966972575) (lf 1157536168062566468) (lf 14966972575) (lf 14966972575)) (lf 3244303)) (node (node (lf 1035923583082487970) (lf 5756068777307456864272) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 8560262138234951729288) (lf 7600959373956556062766) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404841) (lf 1125974681820938248) (lf 132506789404841) (lf 132506789404841)) (lf 3227973))) (node (node (node (lf 900803498022609028) (lf 3506557) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879702673) (lf 7600815246673852039192) (lf 11879702673) (lf 11879702673)) (node (lf 1753300) (lf 1157516372826439688) (lf 1753300) (lf 1753300)) (node (lf 1117027413064843444) (lf 1107976778133979174) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 26939175854089) (lf 783715955963707422) (lf 26939175854089) (lf 26939175854089)) (node (lf 8389107771) (lf 7379472334386467536924) (lf 8389107771) (lf 8389107771)) (node (lf 14967070923) (lf 891802896977936420) (lf 14967070923) (lf 14967070923)) (node (lf 68727732084829) (lf 909834881834975274) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 8117414157133615939724) (lf 1116992774085738550) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 178125984563269) (lf 9150404808059149271080) (lf 178125984563269) (lf 178125984563269)) (node (lf 2105567) (lf 1157559258209747018) (lf 2105567) (lf 2105567)) (lf 3440925)) (node (node (lf 92919941079177) (lf 6198817656675055681552) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 7600959377255090946100) (lf 1679437) (lf 1679437)) (node (lf 7181262891) (lf 1098962980869931020) (lf 7181262891) (lf 7181262891)) (lf 3342667))) (node (node (node (lf 1207006484530069517) (lf 819744752043212816) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1098981675520925860) (lf 6862972505321892069400) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12618104422856315822150) (lf 1157515273583230988) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 136905775308983) (lf 7231871364596804927524) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7674638256168252833928) (lf 810740302842593320) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16980091037) (lf 9371864809538799108124) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 1044926383820439590) (lf 6241755165) (lf 6241755165)) (node (lf 14093889002893577273406) (lf 127556637229126) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 270365) (lf 963880282359513160) (lf 270365) (lf 270365)) (node (lf 118211393167559) (lf 9371900844932887904296) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892515) (lf 693632417067548680) (lf 1892515) (lf 1892515)) (lf 3227943)) (node (node (lf 32438747504683) (lf 7600833256674315042832) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980237) (lf 8855337975369133785142) (lf 13758980237) (lf 13758980237)) (node (lf 16175128751) (lf 747682210068611086) (lf 16175128751) (lf 16175128751)) (lf 3375457))) (node (node (node (lf 112711552966797) (lf 810737553325326360) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825655849) (lf 9371765728147973521432) (lf 3825655849) (lf 3825655849)) (node (lf 16577716439) (lf 17248141326) (lf 16577716439) (lf 16577716439)) (node (lf 136905641238745) (lf 7305793448880598712356) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14362591384) (lf 1080958479508570156) (lf 14362591384) (lf 14362591384)) (node (lf 12819292335) (lf 7822230222052832739358) (lf 12819292335) (lf 12819292335)) (node (lf 8523604059) (lf 13288874054) (lf 8523604059) (lf 8523604059)) (node (lf 2105585) (lf 9224281871739832057924) (lf 2105585) (lf 2105585))) (node (node (lf 99517145063557) (lf 1117009266760155220) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135754527527676485861384) (lf 7822257251347178405932) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2023655) (lf 738665108498317320) (lf 2023655) (lf 2023655)) (lf 3506477)) (node (node (lf 11879686285) (lf 6198808653873847435288) (lf 11879686285) (lf 11879686285)) (node (lf 113813078204559) (lf 9371900862525073948744) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161131920359472) (lf 7453232281387094294542) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3309929))))) (node (node (node (node (node (lf 1335435) (lf 3441009) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 7379400274593406222360) (lf 1433647) (lf 1433647)) (node (lf 13893165199) (lf 9372081006510169096264) (lf 13893165199) (lf 13893165199)) (node (lf 16175145169) (lf 1044913185855193102) (lf 16175145169) (lf 16175145169))) (node (node (lf 7527046286980775231620) (lf 927831143637172248) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8120639541) (lf 7600959361861928157208) (lf 8120639541) (lf 8120639541)) (node (lf 5973401625) (lf 1157559254183215118) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302812229816) (lf 11140415526) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3825410057) (lf 918829992434565166) (lf 3825410057) (lf 3825410057)) (node (lf 17114325151) (lf 7600959365160463040542) (lf 17114325151) (lf 17114325151)) (node (lf 8523604047) (lf 17248632906) (lf 8523604047) (lf 8523604047)) (node (lf 3416479) (lf 9224480033421971603530) (lf 3416479) (lf 3416479))) (node (node (lf 8412526040113757855906) (lf 1135024764781297750) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912455614601) (lf 8043735273822407524396) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 747672307753074696) (lf 15503777959) (lf 15503777959)) (lf 3391803))) (node (node (node (lf 84122371432581) (lf 3473785) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288719401) (lf 8043492068447412797464) (lf 3288719401) (lf 3288719401)) (node (lf 16174948559) (lf 10805583914) (lf 16174948559) (lf 16174948559)) (node (lf 13724936103172250681396) (lf 9003056021156922195982) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 113811198713999) (lf 918823944650850332) (lf 113811198713999) (lf 113811198713999)) (node (lf 1414197357364871227) (lf 6420178592157042720796) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 16711884953) (lf 1157516374705487908) (lf 16711884953) (lf 16711884953)) (node (lf 114248139091603013227069498) (lf 9224254833649393369126) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 981871590655615114) (lf 1080962877555081268) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 2105533) (lf 9371729708147047514152) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 1157560357318737988) (lf 778321) (lf 778321)) (lf 3440913)) (node (node (lf 31338833174565) (lf 6641512492847125954576) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829174317131) (lf 7822347324439237607470) (lf 58829174317131) (lf 58829174317131)) (node (lf 136905372803241) (lf 134149546344456) (lf 136905372803241) (lf 136905372803241)) (lf 3227975))) (node (node (node (lf 10403029131) (lf 3441023) (lf 10403029131) (lf 10403029131)) (node (lf 11879653521) (lf 6641602569237720039448) (lf 11879653521) (lf 11879653521)) (node (lf 14564368581) (lf 1157533965012746248) (lf 14564368581) (lf 14564368581)) (node (lf 66528440148023) (lf 137449289236522) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 79724190736521) (lf 918823944785068062) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107757) (lf 7822203199355556839452) (lf 8389107757) (lf 8389107757)) (node (lf 14698504347) (lf 1044925284308811812) (lf 14698504347) (lf 14698504347)) (node (lf 14020102025498824769596) (lf 1107996566926999594) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10551960982613844549646) (lf 927843788759089210) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1026937276964864197) (lf 8043681228427855724584) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1810593) (lf 1157560359734657128) (lf 1810593) (lf 1810593)) (lf 3440927)) (node (node (lf 128104447402121) (lf 7379409277394614468624) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249052440094493458500) (lf 7822338320538517733428) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16980517037) (lf 7305658327697637818380) (lf 16980517037) (lf 16980517037)) (lf 3359055))) (node (node (node (lf 95118293049483) (lf 954852740864573456) (lf 95118293049483) (lf 95118293049483)) (node (lf 1499191) (lf 9371729699350954491928) (lf 1499191) (lf 1499191)) (node (lf 16577667287) (lf 882794047046451212) (lf 16577667287) (lf 16577667287)) (node (lf 1144050110474928310) (lf 891802890870800420) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 696349) (lf 927833893154439208) (lf 696349) (lf 696349)) (node (lf 8523341883) (lf 9297915704756752678942) (lf 8523341883) (lf 8523341883)) (node (lf 14832853149) (lf 141300398063658) (lf 14832853149) (lf 14832853149)) (node (lf 17114816703) (lf 134153975529546) (lf 17114816703) (lf 17114816703))) (node (node (lf 1319065) (lf 1080976071694614604) (lf 1319065) (lf 1319065)) (node (lf 126458200129735) (lf 9298275998224501112872) (lf 126458200129735) (lf 126458200129735)) (node (lf 15638241445) (lf 7231763262812585050120) (lf 15638241445) (lf 15638241445)) (lf 3424553)) (node (node (lf 1417261) (lf 9371765723749927010320) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 9372026953419035902006) (lf 14832738445) (lf 14832738445)) (node (lf 15503843503) (lf 6125057700878335901710) (lf 15503843503) (lf 15503843503)) (lf 3514795)))) (node (node (node (node (lf 13221568645) (lf 3539313) (lf 13221568645) (lf 13221568645)) (node (lf 34637770711055) (lf 8043483061248158040088) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436465229) (lf 9371900865823608832078) (lf 5436465229) (lf 5436465229)) (node (lf 16174948529) (lf 108861181181966) (lf 16174948529) (lf 16174948529))) (node (node (lf 43432789811215) (lf 1080953530968047640) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639157) (lf 7896125281440327368728) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 1319066) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979499) (lf 1044926379994726438) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 14564139161) (lf 1080959579020197934) (lf 14564139161) (lf 14564139161)) (node (lf 499745) (lf 7527046293573482151976) (lf 499745) (lf 499745)) (node (lf 14967070927) (lf 17248977012) (lf 14967070927) (lf 14967070927)) (lf 3547567)) (node (node (lf 1368103) (lf 1135026963804553306) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 7379508373079091216430) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 8560036922513145774088) (lf 62129453998121) (lf 62129453998121)) (lf 3440961))) (node (node (node (lf 110511187370117) (lf 3244411) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288702993) (lf 6346436649659320827928) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 725157614459142152) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028021) (lf 1125990077131866148) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 927828394321764490) (lf 981874339434151964) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 137451705696443) (lf 8855148809891132719132) (lf 137451705696443) (lf 137451705696443)) (node (lf 12765696389844770185290) (lf 11007172644) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 139105067032763) (lf 13153894442) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10478164998020239958028) (lf 837769597188259894) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1450145) (lf 7822230227550390878248) (lf 1450145) (lf 1450145)) (node (lf 729169) (lf 1044943976006484038) (lf 729169) (lf 729169)) (lf 3408153)) (node (node (lf 57727649128487) (lf 8043465042451602014224) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410416455883) (lf 9372026949020989390894) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150666052579048063144) (lf 8560181037701221892104) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457353))) (node (node (node (lf 13624369291) (lf 734170311808974864) (lf 13624369291) (lf 13624369291)) (node (lf 3825639461) (lf 7600833261072361553944) (lf 3825639461) (lf 3825639461)) (node (lf 16443416773) (lf 1157552656710696968) (lf 16443416773) (lf 16443416773)) (node (lf 13798732086666477846614) (lf 15570518120) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 114908697059465) (lf 981874339568369694) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685107357) (lf 7822230220953321111580) (lf 12685107357) (lf 12685107357)) (node (lf 1810525) (lf 141298384584742) (lf 1810525) (lf 1810525)) (node (lf 16980598973) (lf 108864805060676) (lf 16980598973) (lf 16980598973))) (node (node (lf 14966579355) (lf 1080966176089964602) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276964839556) (lf 7896125290236420390952) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2105553) (lf 1157562559697469558) (lf 2105553) (lf 2105553)) (lf 3178789)) (node (node (lf 128105521160329) (lf 6346436645261274316816) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027432139) (lf 8043735278220454035508) (lf 14027432139) (lf 14027432139)) (node (lf 138554573095116) (lf 108861046964236) (lf 138554573095116) (lf 138554573095116)) (lf 3490127))) (node (node (node (lf 112709673787525) (lf 1116982327450206224) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416639143) (lf 7600869289869380583448) (lf 12416639143) (lf 12416639143)) (node (lf 14967038151) (lf 1044912086343491596) (lf 14967038151) (lf 14967038151)) (node (lf 113643749955258445145505848) (lf 107763145932836) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5704687641) (lf 1080956280485314600) (lf 5704687641) (lf 5704687641)) (node (lf 4228243487) (lf 6641611579735509680158) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 127554154201130) (lf 16980353229) (lf 16980353229)) (node (lf 1056895) (lf 135255500439656) (lf 1056895) (lf 1056895))) (node (node (lf 1351717) (lf 963883580894396494) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 7379481350381815316524) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547845) (lf 9002650693891923230728) (lf 16443547845) (lf 16443547845)) (lf 3195179)) (node (node (lf 33538124898317) (lf 9150485859658302554128) (lf 33538124898317) (lf 33538124898317)) (node (lf 12322848423588720623630) (lf 9371846811632964010042) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 131956832059566) (lf 7453223274187839537166) (lf 131956832059566) (lf 131956832059566)) (lf 3228003)))) (node (node (node (node (lf 882795696314450053) (lf 3342709) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11879702695) (lf 6420178589958019465240) (lf 11879702695) (lf 11879702695)) (node (lf 5436448841) (lf 9372026969911710318676) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 135249460641806) (lf 2007157) (lf 2007157))) (node (node (lf 1216014782356914191) (lf 734173611149213724) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416622761) (lf 9371873814539030609944) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 107762945310788) (lf 14564384969) (lf 14564384969)) (node (lf 68727732068411) (lf 108862791794726) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 120407194837147) (lf 819754099167117364) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564861) (lf 6715398561528040243240) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 891820483057057825) (lf 17114587351) (lf 17114587351)) (lf 3326217)) (node (node (lf 161631833538599) (lf 1144046257687216240) (lf 161631833538599) (lf 161631833538599)) (node (lf 8560262142083443769540) (lf 9371756733043346669614) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621357445551554600) (lf 891787497708011528) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3547567))) (node (node (node (lf 110512261177481) (lf 3416479) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703057) (lf 6862945483724127797272) (lf 7583703057) (lf 7583703057)) (node (lf 8855378520966094717072) (lf 738678858701897736) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1135043461982748884) (lf 891803996019802150) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 9346855575561) (lf 1144003926019784732) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548349) (lf 7379454319987958022172) (lf 1548349) (lf 1548349)) (node (lf 16846135515) (lf 882795695575695396) (lf 16846135515) (lf 16846135515)) (node (lf 138555311210682) (lf 16375513130) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 846764701413228684) (lf 963870386754863158) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1613893) (lf 7527091329569755938856) (lf 1613893) (lf 1613893)) (node (lf 1827037) (lf 1044946175029739594) (lf 1827037) (lf 1827037)) (lf 3522841)) (node (node (lf 89462576903014139050622984) (lf 6420169578360718196752) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 113263389532298) (lf 7527109350565335220276) (lf 113263389532298) (lf 113263389532298)) (node (lf 9150666052578913616040) (lf 78074720927756) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3195211))) (node (node (node (lf 42334217707533) (lf 774708755769425936) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702591025317) (lf 9371720692151699734552) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 639588115115261964) (lf 1761367) (lf 1761367)) (node (lf 140204444672183) (lf 1107994370320023622) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7674566190327676371080) (lf 1144003926154002462) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16980091061) (lf 7822257242551085383708) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 1157533967026012198) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345000124) (lf 135253084520516) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191210140627843104910) (lf 918844286085726280) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179225630408775) (lf 9371873823335123632168) (lf 179225630408775) (lf 179225630408775)) (node (lf 23757471850) (lf 76974940848136) (lf 23757471850) (lf 23757471850)) (lf 3326245)) (node (node (lf 8560118005452542083208) (lf 6420241635954756255760) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 112713566560397) (lf 9371900851529957670964) (lf 112713566560397) (lf 112713566560397)) (node (lf 138553767592108) (lf 135249326424076) (lf 138553767592108) (lf 138553767592108)) (lf 3359067))) (node (node (node (lf 95118293049477) (lf 756694357796782104) (lf 95118293049477) (lf 95118293049477)) (node (lf 1107989974287311014) (lf 7527091320773662916632) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1761479) (lf 738678859104550926) (lf 1761479) (lf 1761479)) (node (lf 136905775554745) (lf 134151425392676) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429905049) (lf 810742501865848876) (lf 14429905049) (lf 14429905049)) (node (lf 12819325103) (lf 6862999530218191224862) (lf 12819325103) (lf 12819325103)) (node (lf 1826911) (lf 141304022384682) (lf 1826911) (lf 1826911)) (node (lf 2105599) (lf 137455463252086) (lf 2105599) (lf 2105599))) (node (node (lf 160532187676709) (lf 1135020366734786638) (lf 160532187676709) (lf 160532187676709)) (node (lf 57729259970569) (lf 7600869300864496861228) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 10335879176) (lf 16577798375) (lf 16577798375)) (lf 3375405)) (node (node (lf 11068316686594672508940) (lf 9372062961325334003728) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14027448519) (lf 7822338331533634011208) (lf 14027448519) (lf 14027448519)) (node (lf 1657395039200673872) (lf 747675606287958030) (lf 1657395039200673872) (lf 1657395039200673872)) (lf 3178857)))) (node (node (node (node (lf 40134926016521) (lf 3375481) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819226767) (lf 7526983234382605828120) (lf 12819226767) (lf 12819226767)) (node (lf 5436416017) (lf 9372026973210245202010) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867061) (lf 9002902898769591320590) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 96216999387275) (lf 810737553593761820) (lf 96216999387275) (lf 96216999387275)) (node (lf 16711622825) (lf 9372026936926361485336) (lf 16711622825) (lf 16711622825)) (node (lf 16711885013) (lf 141302814687336) (lf 16711885013) (lf 16711885013)) (node (lf 69827243696187) (lf 135251071254566) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 102815008776331) (lf 927840490224205876) (lf 102815008776331) (lf 102815008776331)) (node (lf 2105535) (lf 7822203205952626606120) (lf 2105535) (lf 2105535)) (node (lf 17114587295) (lf 1044942872669356065) (lf 17114587295) (lf 17114587295)) (lf 3293455)) (node (node (lf 1035927981128999074) (lf 5829855753602429288464) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8560262142083443769480) (lf 7822320302841473335342) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915945) (lf 107761266884616) (lf 136904835915945) (lf 136904835915945)) (lf 3293509))) (node (node (node (lf 900812294115631236) (lf 3539325) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16174686383) (lf 7822176175558769311768) (lf 16174686383) (lf 16174686383)) (node (lf 1786068) (lf 88519813185544) (lf 1786068) (lf 1786068)) (node (lf 1135041811574325428) (lf 1125991176643493926) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 82209907356971112272592904) (lf 810737553727979550) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4094074925) (lf 7822194192156302082076) (lf 4094074925) (lf 4094074925)) (node (lf 16846151899) (lf 1157533966891794468) (lf 16846151899) (lf 16846151899)) (node (lf 68727732084797) (lf 1126007667169984554) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 990895282853224588) (lf 1135007172595253302) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 178126521434181) (lf 9371765736944066543656) (lf 178126521434181) (lf 178126521434181)) (node (lf 1826977) (lf 1157560357721391178) (lf 1826977) (lf 1826977)) (lf 3473693)) (node (node (lf 128104447402149) (lf 6346391609265000529936) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388921925) (lf 7822320306140008218676) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980517093) (lf 1107970180124688396) (lf 16980517093) (lf 16980517093)) (lf 3391821))) (node (node (node (lf 1207006484530167821) (lf 837759150552727568) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 134153036562613) (lf 7379481339386699038744) (lf 134153036562613) (lf 134153036562613)) (node (lf 1540282755513507910) (lf 9395511308) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 140204310192311) (lf 7305658340891777351716) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 237593) (lf 819747502097350696) (lf 237593) (lf 237593)) (node (lf 9298010295745849426076) (lf 9372026939125384740892) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8389369885) (lf 1157552658723962918) (lf 8389369885) (lf 8389369885)) (node (lf 14093889002893308837950) (lf 134153707094086) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 270361) (lf 1080973872671359048) (lf 270361) (lf 270361)) (node (lf 127008023060679) (lf 9371909852132142661672) (lf 127008023060679) (lf 127008023060679)) (node (lf 15436906658) (lf 6051171642093026263048) (lf 15436906658) (lf 15436906658)) (lf 3309863)) (node (node (lf 58827026571307) (lf 7379481334988652527632) (lf 58827026571307) (lf 58827026571307)) (node (lf 14027432133) (lf 9150485880549023481910) (lf 14027432133) (lf 14027432133)) (node (lf 17114734799) (lf 10335928334) (lf 17114734799) (lf 17114734799)) (lf 3408225))) (node (node (node (lf 6346382602072256233604) (lf 819744752580083736) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3825655833) (lf 7379535382582227583000) (lf 3825655833) (lf 3825655833)) (node (lf 16577650887) (lf 1044913185855119374) (lf 16577650887) (lf 16577650887)) (node (lf 136905641238713) (lf 8560172045895129923620) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 117659959279768) (lf 1116987276527599660) (lf 117659959279768) (lf 117659959279768)) (node (lf 12819292319) (lf 7896017198347805163550) (lf 12819292319) (lf 12819292319)) (node (lf 6376087583) (lf 13288611910) (lf 6376087583) (lf 6376087583)) (node (lf 3219847) (lf 9076843027138708570180) (lf 3219847) (lf 3219847))) (node (node (lf 125906229469349) (lf 1135023665269669972) (lf 125906229469349) (lf 125906229469349)) (node (lf 119310502125765) (lf 7527172396562072010796) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892551) (lf 90169080578056) (lf 1892551) (lf 1892551)) (lf 3359023)) (node (node (lf 12684992677) (lf 6346382606463792283672) (lf 12684992677) (lf 12684992677)) (node (lf 14966972619) (lf 9150566955237920948296) (lf 14966972619) (lf 14966972619)) (node (lf 13577380161131920359472) (lf 8560036925811680657422) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3342697))))) (node (node (node (node (node (lf 10872766596) (lf 3457393) (lf 10872766596) (lf 10872766596)) (node (lf 26941189349415) (lf 7526974227183351070744) (lf 26941189349415) (lf 26941189349415)) (node (lf 14966972559) (lf 9372026965513663807564) (lf 14966972559) (lf 14966972559)) (node (lf 16174948529) (lf 1098956382188945422) (lf 16174948529) (lf 16174948529))) (node (node (lf 7527046286980976582788) (lf 954852741401444376) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3825541145) (lf 7822320290746845429784) (lf 3825541145) (lf 3825541145)) (node (lf 5973385289) (lf 1107974028549603342) (lf 5973385289) (lf 5973385289)) (node (lf 9445854497302006923448) (lf 882796790993469478) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10330573028833030774792) (lf 927837191689322542) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 516145) (lf 9372026940224896368670) (lf 516145) (lf 516145)) (node (lf 6375989279) (lf 15570575464) (lf 6375989279) (lf 6375989279)) (lf 3449251)) (node (node (lf 8412490009117514285188) (lf 1144031964036055126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595147913) (lf 9371900847131911159852) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 91268592222216) (lf 1908841) (lf 1908841)) (lf 3350935))) (node (node (node (lf 92918464454789) (lf 3506553) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288719377) (lf 8855148807692109463576) (lf 3288719377) (lf 3288719377)) (node (lf 14027448465) (lf 141302814277665) (lf 14027448465) (lf 14027448465)) (node (lf 13724918087124272185396) (lf 9076842997451894620174) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 96217938911371) (lf 927831143905607708) (lf 96217938911371) (lf 96217938911371)) (node (lf 138001394393243) (lf 7379409283991684235292) (lf 138001394393243) (lf 138001394393243)) (node (lf 9150562459341049888920) (lf 90170758348836) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 114248065300118170422165562) (lf 9224263840848648126502) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 981886983952629915) (lf 1116991674574110772) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515697) (lf 7379508369780556333096) (lf 1515697) (lf 1515697)) (node (lf 778273) (lf 1157562556342026308) (lf 778273) (lf 778273)) (lf 3457297)) (node (node (lf 22542605918217) (lf 6862873421732043227152) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486246156383649867) (lf 8043735274921919152174) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 132506789159081) (lf 135249057988616) (lf 132506789159081) (lf 132506789159081)) (lf 3293511))) (node (node (node (lf 13624254603) (lf 3473791) (lf 13624254603) (lf 13624254603)) (node (lf 16174686377) (lf 6862963498122637312024) (lf 16174686377) (lf 16174686377)) (node (lf 16443449557) (lf 909815644542287880) (lf 16443449557) (lf 16443449557)) (node (lf 69826975260759) (lf 13154598980) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 97316511015053) (lf 927831144039825438) (lf 97316511015053) (lf 97316511015053)) (node (lf 8389107741) (lf 7379508363183486566428) (lf 8389107741) (lf 8389107741)) (node (lf 16846119067) (lf 1157552658589745188) (lf 16846119067) (lf 16846119067)) (node (lf 16980599029) (lf 1126027458379579434) (lf 16980599029) (lf 16980599029))) (node (node (lf 10551960982613844549646) (lf 954865386523361338) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 954875284611965060) (lf 9371846801737359360040) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1777873) (lf 1157562558757945448) (lf 1777873) (lf 1777873)) (lf 3473695)) (node (node (lf 97318121808009) (lf 7526983229984559317008) (lf 97318121808009) (lf 97318121808009)) (node (lf 12249052440094493458444) (lf 8043699249423435006004) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16174915757) (lf 8560036924712169029644) (lf 16174915757) (lf 16174915757)) (lf 3408207))) (node (node (node (lf 112710479093899) (lf 963859940119330832) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508519) (lf 6862999526919656341528) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777879) (lf 1157532865769537548) (lf 1777879) (lf 1777879)) (node (lf 2039929) (lf 909817289648717860) (lf 2039929) (lf 2039929))) (node (node (lf 696373) (lf 954855490918711336) (lf 696373) (lf 696373)) (node (lf 4228309039) (lf 6420241643651337650206) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 108862456250410) (lf 14832804045) (lf 14832804045)) (node (lf 17114783967) (lf 135253487173706) (lf 17114783967) (lf 17114783967))) (node (node (lf 1319057) (lf 1117004868713644108) (lf 1319057) (lf 1319057)) (node (lf 126458200178887) (lf 9372062974519473537064) (lf 126458200178887) (lf 126458200178887)) (node (lf 2007269) (lf 7305550239107557474312) (lf 2007269) (lf 2007269)) (lf 3457321)) (node (node (lf 26941055131685) (lf 7527172381168909221904) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117504253868195217548) (lf 9372062982216054931510) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114456239) (lf 738668407033200654) (lf 17114456239) (lf 17114456239)) (lf 3539297)))) (node (node (node (node (lf 11074117765) (lf 3178869) (lf 11074117765) (lf 11074117765)) (node (lf 11142112670088899674126) (lf 8855139800492854706200) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 5436465225) (lf 9372026966613175435342) (lf 5436465225) (lf 5436465225)) (node (lf 7986913395) (lf 111060204470286) (lf 7986913395) (lf 7986913395))) (node (node (lf 43433863553039) (lf 1116982327987077144) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639145) (lf 9371864807339775852568) (lf 12416639145) (lf 12416639145)) (node (lf 5973286937) (lf 1261697) (lf 5973286937) (lf 5973286937)) (node (lf 69827377979483) (lf 1098969576328478758) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 972878685320454280) (lf 1116988376039227438) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 466977) (lf 7600833269868454576168) (lf 466977) (lf 466977)) (node (lf 17114587355) (lf 17248993398) (lf 17114587355) (lf 17114587355)) (lf 3383707)) (node (node (lf 30239724216359) (lf 1144034163059310682) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502109321) (lf 7527082325669036064814) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 9224119709167897591816) (lf 66527500509225) (lf 66527500509225)) (lf 3473729))) (node (node (node (lf 110512261111941) (lf 3277179) (lf 110512261111941) (lf 110512261111941)) (node (lf 7583703085) (lf 6420223625954293252120) (lf 7583703085) (lf 7583703085)) (node (lf 16174948553) (lf 1157503178686709768) (lf 16174948553) (lf 16174948553)) (node (lf 136905641205973) (lf 91269800214566) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 927837190414786698) (lf 1080953531236483100) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1126004373065261210) (lf 9150296715071022415900) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1558312547588472923) (lf 11006910500) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 140204578660539) (lf 13288128554) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 103914386186381) (lf 900819991971561526) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105521) (lf 7896017203845363302440) (lf 2105521) (lf 2105521)) (node (lf 729121) (lf 1157552660871446598) (lf 729121) (lf 729121)) (lf 3424537)) (node (node (lf 31338833174537) (lf 9297843639466133225488) (lf 31338833174537) (lf 31338833174537)) (node (lf 113813212455051) (lf 9372080992216517935150) (lf 113813212455051) (lf 113813212455051)) (node (lf 8855486620552901755048) (lf 8560199052099731406856) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490121))) (node (node (node (lf 1155085) (lf 734172510832263184) (lf 1155085) (lf 1155085)) (node (lf 4094074917) (lf 7822194189957278826520) (lf 4094074917) (lf 4094074917)) (node (lf 134704738771141) (lf 1098966828892192776) (lf 134704738771141) (lf 134704738771141)) (node (lf 13798732086666477846582) (lf 16375824500) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 114910844559503) (lf 1080953531370700830) (lf 114910844559503) (lf 114910844559503)) (node (lf 16980091067) (lf 9371756723147742019612) (lf 16980091067) (lf 16980091067)) (node (lf 6241869909) (lf 11141390374) (lf 6241869909) (lf 6241869909)) (node (lf 16980549853) (lf 111063828348996) (lf 16980549853) (lf 16980549853))) (node (node (lf 122606218076303) (lf 1116994973108994106) (lf 122606218076303) (lf 122606218076303)) (node (lf 1630279) (lf 8043699242826365239336) (lf 1630279) (lf 1630279)) (node (lf 1712289) (lf 693631317555904520) (lf 1712289) (lf 1712289)) (lf 3195173)) (node (node (lf 6789194545579406164104) (lf 6420223621556246741008) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912724082829) (lf 8855392017465150701620) (lf 114912724082829) (lf 114912724082829)) (node (lf 138554573095084) (lf 111060070252556) (lf 138554573095084) (lf 138554573095084)) (lf 3539279))) (node (node (node (lf 95118293082253) (lf 1134996725959720976) (lf 95118293082253) (lf 95118293082253)) (node (lf 16577405111) (lf 7822230218754297856024) (lf 16577405111) (lf 16577405111)) (node (lf 16577716439) (lf 1157552656979132428) (lf 16577716439) (lf 16577716439)) (node (lf 113643749955257345633878072) (lf 108862657576996) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5704687645) (lf 1116985077504344104) (lf 5704687645) (lf 5704687645)) (node (lf 8523341871) (lf 7379481342685233922078) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 141302814277674) (lf 14832738461) (lf 14832738461)) (node (lf 1056893) (lf 137454523727976) (lf 1056893) (lf 1056893))) (node (node (lf 29140078370853) (lf 981897979403911246) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 7822203208151649861676) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 9076437670186895654920) (lf 16443547813) (lf 16443547813)) (lf 3244331)) (node (node (lf 26941055082509) (lf 9298059812248247402512) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322848423588720590862) (lf 9371864826031473524794) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139654084542638) (lf 8560027918612425900046) (lf 139654084542638) (lf 139654084542638)) (lf 3260771)))) (node (node (node (node (lf 1122313) (lf 3211639) (lf 1122313) (lf 1122313)) (node (lf 11879702671) (lf 6641539518842936737816) (lf 11879702671) (lf 11879702671)) (node (lf 7583965261) (lf 9372081013107238862932) (lf 7583965261) (lf 7583965261)) (node (lf 66528306159669) (lf 137448483930126) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1216014783430656015) (lf 756694358065217564) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416622745) (lf 7896161310237346398232) (lf 12416622745) (lf 12416622745)) (node (lf 16711885015) (lf 108861986488353) (lf 16711885015) (lf 16711885015)) (node (lf 68727732002875) (lf 111061815083046) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 102814874558603) (lf 837768497676632116) (lf 102814874558603) (lf 102814874558603)) (node (lf 1564857) (lf 7379481348182792060968) (lf 1564857) (lf 1564857)) (node (lf 14967038111) (lf 891820487016497220) (lf 14967038111) (lf 14967038111)) (lf 3293453)) (node (node (lf 100617059377319) (lf 1144050655733727352) (lf 100617059377319) (lf 100617059377319)) (node (lf 7969930299079227113608) (lf 7822257252446690033710) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621361843598065704) (lf 909801896485928968) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3178821))) (node (node (node (lf 110512261243017) (lf 3441021) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702701) (lf 7379454317788934766616) (lf 11879702701) (lf 11879702701)) (node (lf 14698602709) (lf 747672307484598280) (lf 14698602709) (lf 14698602709)) (node (lf 1135043461982748852) (lf 1044926383350677542) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 26939175854093) (lf 756694358199435294) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094124085) (lf 6420241642551826022428) (lf 4094124085) (lf 4094124085)) (node (lf 14832853147) (lf 1157532867380150308) (lf 14832853147) (lf 14832853147)) (node (lf 139654822838458) (lf 16509747242) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 990879889489084556) (lf 981884785264377910) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 46734412161093) (lf 7822239234749645635624) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827033) (lf 1157552661139882058) (lf 1827033) (lf 1827033)) (lf 3375389)) (node (node (lf 89464347826477860678582280) (lf 7379400270195359711248) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119860459298954) (lf 7822257255745224917044) (lf 119860459298954) (lf 119860459298954)) (node (lf 8255266891) (lf 747682209934393356) (lf 8255266891) (lf 8255266891)) (lf 3244363))) (node (node (node (lf 42334217805837) (lf 783715955024183312) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702859460773) (lf 6641611576436974796824) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426915254343) (lf 84671790850060) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775440087) (lf 1126035157108605046) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 7674638256168252850316) (lf 774711505823563816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12684992669) (lf 7527172387765978988572) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 909818394999078950) (lf 8389369941) (lf 8389369941)) (node (lf 14093889002893577470014) (lf 137452107808836) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1318945) (lf 927851485340483656) (lf 1318945) (lf 1318945)) (node (lf 179226167279687) (lf 7896161319033439420456) (lf 179226167279687) (lf 179226167279687)) (node (lf 1892581) (lf 7305541231908302716936) (lf 1892581) (lf 1892581)) (lf 3162407)) (node (node (lf 8560118009301034123400) (lf 7379472327789397770256) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14832738507) (lf 9372026952319524274228) (lf 14832738507) (lf 14832738507)) (node (lf 17114734823) (lf 137448349712396) (lf 17114734823) (lf 17114734823)) (lf 3391835))) (node (node (node (lf 112710479093893) (lf 774708756306296856) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515577) (lf 7600878297068635340824) (lf 1515577) (lf 1515577)) (node (lf 2023639) (lf 747686058359308302) (lf 2023639) (lf 2023639)) (node (lf 136905775456441) (lf 135250937036836) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429905055) (lf 900814494413422636) (lf 14429905055) (lf 14429905055)) (node (lf 12819325087) (lf 7379508364282998194206) (lf 12819325087) (lf 12819325087)) (node (lf 6376087639) (lf 13154656324) (lf 6376087639) (lf 6376087639)) (node (lf 2105597) (lf 8560181070686570725444) (lf 2105597) (lf 2105597))) (node (node (lf 99517413531813) (lf 1144027565989544014) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135164195684672269221896) (lf 7822230229749414133804) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 1098962980601495560) (lf 15638257863) (lf 15638257863)) (lf 3391789)) (node (node (lf 11068316686594672459788) (lf 9372080975723843518480) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027448463) (lf 9371864833728054919240) (lf 14027448463) (lf 14027448463)) (node (lf 1657395039200673840) (lf 91268994875406) (lf 1657395039200673840) (lf 1657395039200673840)) (lf 3211625)))) (node (node (node (node (lf 40134926082057) (lf 3408249) (lf 40134926082057) (lf 40134926082057)) (node (lf 855780697969049742) (lf 7600770210677578252312) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965201) (lf 9372063014101892137072) (lf 7583965201) (lf 7583965201)) (node (lf 66528305913909) (lf 9076689875064563744782) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113809185431691) (lf 819744752848519196) (lf 113809185431691) (lf 113809185431691)) (node (lf 16711622809) (lf 9372080980121890029592) (lf 16711622809) (lf 16711622809)) (node (lf 14564368537) (lf 134151224377460) (lf 14564368537) (lf 14564368537)) (node (lf 69827243630651) (lf 137450094542886) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 120407194820747) (lf 954862087988478004) (lf 120407194820747) (lf 120407194820747)) (node (lf 1548473) (lf 7895990182247599030312) (lf 1548473) (lf 1548473)) (node (lf 9371950412022486253726) (lf 1157552660737228868) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3326223)) (node (node (lf 1035927981531652258) (lf 6198790635077291409424) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8560262142083443753096) (lf 8855337970971087274030) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108608430249) (lf 108860778528776) (lf 128108608430249) (lf 128108608430249)) (lf 3342661))) (node (node (node (lf 900812294652502148) (lf 3359103) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879686313) (lf 7895963151853741735960) (lf 11879686313) (lf 11879686313)) (node (lf 1786070) (lf 10805641224) (lf 1786070) (lf 1786070)) (node (lf 2023543) (lf 1261610) (lf 2023543) (lf 2023543))) (node (node (lf 82209907429036952849072140) (lf 819744752982736926) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094074909) (lf 6641611578635998052380) (lf 4094074909) (lf 4094074909)) (node (lf 14967070875) (lf 909817295487451172) (lf 14967070875) (lf 14967070875)) (node (lf 14020102025499227619388) (lf 1126008766681628714) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1288063580436160526) (lf 1144014371850010678) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 178126521466949) (lf 7527172394363048755240) (lf 178126521466949) (lf 178126521466949)) (node (lf 1810649) (lf 1157562556744679498) (lf 1810649) (lf 1810649)) (lf 3490077)) (node (node (lf 97318121824393) (lf 6420178585559972954128) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388921869) (lf 8043681235024925491252) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175112397) (lf 90169349013516) (lf 16175112397) (lf 16175112397)) (lf 3440973))) (node (node (node (lf 86321394720907) (lf 900809545336029200) (lf 86321394720907) (lf 86321394720907)) (node (lf 134152768102564) (lf 7527055291976643887128) (lf 134152768102564) (lf 134152768102564)) (node (lf 1540295950055702615) (lf 10805673996) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 1144050661371723990) (lf 8560036937906308562980) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 434201) (lf 837761900606865448) (lf 434201) (lf 434201)) (node (lf 1564735) (lf 9372080982320913285148) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 1157562554328760358) (lf 14832853205) (lf 14832853205)) (node (lf 17114816759) (lf 135253218738246) (lf 17114816759) (lf 17114816759))) (node (node (lf 270353) (lf 1117002669690388552) (lf 270353) (lf 270353)) (node (lf 1035945575865450695) (lf 9150566937645734903848) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1908965) (lf 6124958618387998687240) (lf 1908965) (lf 1908965)) (lf 3326247)) (node (node (lf 1342130966160048171) (lf 7600842263873569800208) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 114912724033677) (lf 9371846809433940754486) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114734767) (lf 1044919785475604494) (lf 17114734767) (lf 17114734767)) (lf 3440993))) (node (node (node (lf 7526974222789667537028) (lf 837759151089598488) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8120639543) (lf 7600896311467144855576) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 1044923633766301710) (lf 1777753) (lf 1777753)) (node (lf 136905641107641) (lf 8560181053094384680996) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14362787992) (lf 810743601377476654) (lf 14362787992) (lf 14362787992)) (node (lf 17114325175) (lf 7379535385880762466334) (lf 17114325175) (lf 17114325175)) (node (lf 6376054863) (lf 13556596769) (lf 6376054863) (lf 6376054863)) (node (lf 3252619) (lf 9076843028238220197958) (lf 3252619) (lf 3252619))) (node (node (lf 99517413499013) (lf 1144030864524427348) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147973) (lf 7822320301741961707564) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892519) (lf 7231862342004387381256) (lf 1892519) (lf 1892519)) (lf 3522863)) (node (node (lf 11611185293) (lf 6420169582758764707864) (lf 11611185293) (lf 11611185293)) (node (lf 122609439694991) (lf 9372026963314640552008) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974505) (lf 9529802766) (lf 1974505) (lf 1974505)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p29144 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x302460586eb0a920cc419583251fca01d456d8fe90012043c7f38a8f179212441458ad30c2a003c1314fe98df21bd460486fb180e161c2c48fc517ed3f9e37c86f518120a1437b8c0b0c3a1bac2a4833106563f9403a8adb021e2b4c2488a8e9fcb1be437a8c090dee302c37d8c070dd615242a1833106560c947f1800b02fe05e45e48b51021e04f430e82850b162a3c56d849115a53f8e197832504053116195832504c516d637d86f91a8633240e585b38b6a155c2d94c41988a31041b78c4c9fc320943d6c8090f593f7e00780069fb70cbc19581d103ae002c00341818df61be40c081770b693f4e38687689f031dcc06c4f61809a001a79cc0c30e4a1c1c397810697d30d5c5f3c33d17cb3ca43d045298dea1be45f386f717d215242a18fdb0a5215a42af85671a86186c2298be097bf08d420f85fc967b0b043624ad3858e137433786c513cb207c2cfc835106514a637d86f70b9a173c7ed86f50df22f9c5f28be90dd6150c19883250b3e2cf414482331f022f7c337881f10421c143838833100a17f4294841f0d8a2794163807315a52f7e7b0816d0df61bdc2e686f50df22f9c2a48543091212345f08bdf06823ce42294f619f021bd437d8be50b3e2cf411986f917ce0a247ed86eb0a920cc41958f610cde14b424885fd14f620140878707002e1d940dc4f818dee1bd437c8be717d20cac19286150c3a3f4a78acf1503c13d8637a86fb17ca08cc37c8be705121bdc2e685cf1fb61bac2a68331065e208441287070e1220143b385fd0372107c00b89e500e6036a2cfc6fb0dee173c37c832b064a167c7ef863697631d4c3cec7d90f39167e37a859f0df61bdc2e7832b064a3e047f28bb08eab1d547b0833e9f031bd437c8be70df61bdc7ed8be90c3a3d4c6a1459f8dea24fc7c0859f0ab93e0637a893f0df61bdc2e785cd1fc23f6c37c8be717d20cac6a1861d1f022ec27f0c6f90dee15342a486350aba0d042cf8fe29fb71bd437c8be70df62f9449f86f70a9a15242c3858b0b122cf45ef8fdb0ace173c2e686351fc20d041ca4fdd8b0a15727edc6f50df22f9c37b8be90df62f942c58b3d06563f742e78f811fb53f7637a86f917ce1bdc5f4832b064a15ac7ee4fe582ee098a39ac70d0e692b4e09e8ad29fc70e547f0c6f90dee0cbc195855d0c6e16140bb81d09fbf05dc12c402f805e001a7eec2631fb72ec430e8d0c9fb30cec7ebc5550f2e3f5641487e89fa709745d84fd1809204aa7e7c6fb0dee17327e6c57b0bd13f2e2be83669f9305240924fc7808a001a795c3c31e553f162a68549002200241cf49d9878607ac05a89d89f87064401087570e2320a43884fc180d604f27acc6f70dea1ac42638c908ebf1d7c7ac83569f7f11d41b34fbd8092001a7ddc25302e93ee637a85190aa13ede17b811d02a93ed62d286889f6708fc0bb81ce9f631bc424184f70a653e8e2148fa29f5f0c7429d81549f5b045c0034fab808a02027d3c5331f4e1b627d4c5330dba3e9e41f87da9f4b058c16682f306653c2e19383171e153e8e1a0839686fb108c2868f9d06fa15441d68fa189360d32632cc6518ce0cca7cfc34109ce0f9a7cec4df09c20d327cdc78b06253c4e2aa8f1303bd0df6211837d0aa12c16582808f011a2bba582cb0501162e6a7c3cf8706253e660bb81d89f2f05a40b581ce86fb0df42044f958e1a1f9a7c9c70710412c5659e82ef16293e463c58f8f906a1dda03dc16309de01ec09d47e38e161f8c2994f8d8a6e10227c5c4d903ee0f243bd87c38fca1f0a7c4c2790c960c4c36e8f878f1220fe420883e9f0b12843434cb3996e32cc1994c5b8ac60d2a514ca2b0c3a28a262cc23f05a205dc62d8c5906653e0e11f82d102ee080a7c0c1771eff0b4412d4f7d8abe1572666c73f06261c2c3c84ccb999633341994f7b85e60aaa799c3a71e6607823acc5550eb206427bccf0f0f693dde2bd855c90331d6c38dc8190e353dd636f857b0cc91e0e42087828dbb1bb436e4739906a1ce27b9c6f31ee317ec7b7c313100e20243c74f6d8f7a20d44014f6b8ade15723e8c8410fa11f1642087c49ed315ec3314f559eaa0d523d3c7d90f4d3d9e10581e29ecb3cec3ab4bf98df215242a1861508a6110c5fc477380863cfa381c7030ee53d8e3b9833b1ec31c0c3cf4f5f87563ccc0f14f5d8e061d7a7adc75f06b23d6638187a89eaf1bec37c85ab0b5a0da40d0835503223d563d387d90eb93d4e2b985aa97c71bec37c858d0b1e2f8a7a8c00d000d3cd679a85548f6f20643db4f4f8e061d527a6c6fb0dee3d127a5c1751e933cec3b54f478aaa1d663ac882b0fd53d161e985cc9e8706a40b94f4186de0d5279fc011000d3c9637c86f51e493cf622686349e7720a43a64f398df21bdc195832504b218da79bc70107513c4678887b69e6b1fc4790c7b907551fb63f68f209e570ea4795833a9e671dc43dcc7d90f711c063dc85550e021fc2798c3591e5f1e8c3da4f2d87520cfc795c7b31e5320a43cb4f278df21bd4239865e9e4b11dc32f46fd8eda1bf43ac81909e47010c0034f218c1e155278fc55506b23c763f587a390561e8a78dc5551e26078a3b7c8190edd1bfe37f8f198fda155278bc475087d3c562aa8f138ede3c4640c87ec9e1f20ac3ac4f0d865e0c74785c16b043d3c2620d82330b1a17ea783c35b0729) (q (ReplayFast.packedGroup 6 0x22409f40bb83e21bec37a8231045a2d8c7c18b88816f1e2c3a186f70dea1bec61082c702b607c437c8c1f0dd61534198832f050a03a454e81410a46120c60c80f301ea2c1c29482e90626051c04480d713e602ec37d86f5060e02dc0a380f3160d02ee37a86fb0df2307c0a0848d17fe120c60c852301d22a74142878b0e861bdc61082c702b607c437580f301ea2c1c29482e90626051c11880bb16c600dc61541418dea1bec37c8c1f01d22a7414286f718421874125881f0e46056c0f889950dd61524198832b0cde03bc0878c15002e0abc00381410cd627cc3b38c71044e030a3b3c1f10df61bd420c841d0a5a2ffc1a08c72844f005c0f886fb0dea0cbc192831d046208b41138b6317122eb401b8bff0406107480680bd0112087a335c03100663ffa0a0c3310dea1bec37c8c1f01d22a7414286f718421874375881f0cd61e2c3a182c702b607c42a6832f0172306407980f5160e14a4174813f0626022405b876681731f743a186f70dea1bec61084dd02b607c437c8c1f0dd61534198832f0c8a14a40788b070a0614cc0a0808901721d9e06b89f2855f00b40158ffe83e31bd437d82af153a07c45eb901b0a860cc419281390dea1bec7c889951f8d07c680c86fb0df20cac19281f10ece301c2bc901d04b51d9e37d86f503e23cf46988b631fe605b480c818d0dea1be437d8c1f055e2a74145849102ba26547c089f3003208c408381b50e6220243b34f818a9a0cc41978f809e7b34c40f88f91055e0cac19280391e7a09642b681f11f221bd437d8995200d34c60f88d310dea1bec7c882af132a15342a4832b064a0e7c01c8f3d04b215bc803d007030d3cf6195832504b934c67c882af007e3fda0f8c6f50df634c4157832b064a09640b68177171207c407c47778df21bdc79e41f18dee1bd437d8c21058a3e446988b0720321be460f82af153a0a2c0ae804f132a1bac192831d032e2eb4176822306261e2c382877703e2076c5f98fc705551cbe411872e9f231bd437d82af153a0cbc1958325001e00240088f91203e07642b0825918893e4637a86fb0a92150c19583251f21407e0088009055e1bec37c854d0a923fdc7e283970aee40762b085ac9a63402c15786fb0dea265437b8c210df2307c197832b064a001c007800904b22f5c30e8d0d188a15847e281d91fed34866908d30a03703a456e478d8f1a0c4a805c3310086402a80cc6fb0dea265480c87418e82001a80cc6f50df60abc54e86f90a9a15242a1832f06560c9400780090022073c7fb8fc5072e15dc2d685611f23114c1318c1501da2f5a3a0c04519211cde2b185aa8e4b3e44189470f8e5e208c392470b8aca16aa157d019009e1bec37a89950662001c0218045008e30a47d78add160e406c80e852901ea306428186f70dea1bec61082c709ba056c3758325063a04b439b873f0e1e1c2c3a0883b02861b04171868b055e2fca80ec6f70dea1bec61082c709ba056c37585430a760ba409687370e7e1c3c38587411076050c36084fd0d16132c60e478190821e0280dc6f50df61bdc61086f9183e0cac19286150c3a09745eb50198a920cc41958009021d30a62a18331064a30a2639c6fb0dea15342a18331065e0f9c025804d075e035c7d78c0f13e62c1c0468c72a02f1f943994d2198a20dc469050158096001a7fec58d1ff9404e37d86f50afe086c2f54b3d8c3a2cf27fcc2850cdd31067fc8c411a320dcc68f50038df21bdc2b386349fff1bec37a8fff0b12400a7ffc6fb0dea3ffc5ff4f99865e0cac7cc50118df61bdc2af85ce8e4f14cc0a2900f0fb51c263848726a01f21043a0409f813e001a40bc82b102d40360dd9000a01701147d750098df21bdc2ac8636a00f01840034ff998820dd47fc5005808e001a5d8cbb10679400e2c78b62a00305a42b781889fff162c5a34ffd803a31327fdc6f70dea1be461186fb184215342a4839f180a162400d8c4c9ff30dc46974ff78df61be42d986f5183e2a745b18bff0b1e007c6264ff58df61be42a68549065e0cac0e783970af216aa7f9c32b064a09627f8c39106913fbe5d881729fdb1bec37c8579038a16b27f2c70d0e553f8e00480069e233c742aa4c458df21bdc31b4c29808a04e2604c8250cdd301e2b286fb0df215e40de85ac97ef120c3374bef8aaa3c441d3452d8a5a2b4e37b86fb15a62b6e2b585cc95a71bdc37d8fe30ba527c619d86bf976205c2296cfe50dee1bec2e986f512d61be46048c0b180e1bac2a18331064a013c0ff852d002e2b4c3838c4517920b041428fed19e2350c61485890b162fdc5a8803513e208d420f80c30e461c9c382870910661e3c36286bf062613741518adb02723eb45f74fed8df21bdc2b38636988b1bdc37d8c451fd3159c2e64c458dee1bec2e981ff18892b4e37c86f518121bdc605832b064a185430e8263179114b637c86f518121bdc605852d0c3a3fa45e4452d8dee1bec2e981ff0dea0cbc195870703b214b45a847078dee1bec2af85cc8a5b1bdc37d85d30df21bd46048c0b180e1bac14482330b161c1c0378adb09ba0b1c56986c50a5a20e42fe8feb8e12201a383c6f90dea302437d8c070b1608cc14486eb0a920cc419589f1083e17f44028707104219bc248810f151d3fa637b832b0df6174c0ff83251fcf18541314fe58dee1bec2e986f90dea) (ReplayFast.packedGroup 6 0xc94131845317b2187c60b47338dee1bd437c8c230dd60a2c602848d002e057408387330fca02dc20d880b0be920862298c168f17202c3bbc7e50e5105ee11a841f017d02ee0ae8106805b05ec2c386150dee1bd437c8c230dd60cc42a183250176005c3c5813d15be056c0168a9f051612443bb402d8dee1bd4192854306621e2c09e8adf02b605ec05d8821005a005c2c385670df226642a6803313ee18d400389f300a6302c3a58f9e93e702dc20f82350dd627ca4fac7e510162f7a3c5c17b0176208400b85870dee1bd405b86eb009e1e2c54f803313ee057c11a841f13e7030c39487e5101617ea3c5c6f70dea1be46118491051602ec00b815d0c2a05ec2c3878a9043159c0bd87978df21bec7a9402d817605ec2c386150dee1bd437c8c23016e1bec375802d180a16cc246802b004e2a7c4fb828b0f2d00b637b86f502f6161c30a86f9184602dc375802d00522a7c4fb828b09221e5e3378821104620145ef40bb8ace0cc42a6854906560c94087879702fe31141cb80bb1066003c12c48338dea1bdc4cc8475000e402c07d47978dee1be4195817b0ace1bec2d985ab0af218dc7d990108ecf018c003417b8dee1bd437c8c23133202dc19885490a860cac192817b027204f40228767021e2a7c3cb8c050b12313400d89f700d6001a3cbc6f70dea0cc4192854302f604f409c804513323f140034767864a150c198817b027a04e402286f70dea26647f1417b8dea1bdc3b38bd90df2308c4cc80b7066215342a4832f065605fc3cb810f073e2a7c6028ffb0b1227dc62680bb01b2007c0218b6903b205ec00347978dea1bdc56f815b0df2308c05b801710660a2c24887970b12162c6028b69006a02ec4fb804f046a107c79c47978dee1bd437c8c231066124414580170f2e2b7a419c01702fe1bdc37a8adf02b6185437c8c23016e1bac2a68549153e20cc1ca8033006e02ec4fb8b69009e08d420f858b0512030c39484750fca306c4138bf690671bd437b876715be185437c8c23016e1bac602841b0b1212344198b6904660a243378821104620142fe48338dea1bdc54f8bd9133200ac018800713ee327437b86f5008a31bc7c180511715207e144828b16d200dc54f479782b618543c5c6eb0eef19bc41387e50e66041a3b3c5670df21bdc12586368e970134648473f8ac21c362ba855c8e0b02dc37b86f50a9a1524197832b03b20e745b4866b9ffa301205dc0bb044d14b623a80fa8a530cac192816904b240220bfc56d0eed02ee05d832f064a159c101816902fd148e2208634883320ec183c7e50e7d0abe37d86f9055d05fe0bf8006855f15dc2d6417f82fe311205dc0bb1921051641e814504ff1c343a542278df61bdc0f8c5670b9d060637d86f50afa17a205dc6fb0dee3fa4198804d0a9a0cbc02480d70df61be437b856720063e7c2e78637065e0c941018f83030202ec0f88fff1a1107c605b86f90dea300c4fa8ffd16cd02de37d86f50a860cc419281f1016e04f456e417d8f2e0cfa09fc2030b9d02e637d86f70ba502de37b86f50df6308416384dd0df2307c375832b064a02dc382883301722cf43628fe717ad02e637b86fb0ad6173437d86f50dee308437c8c1f058e02dc382883309ba1bac362861b182a04fc05c800b03e226541a08c73000d05062b8834a827f02dc38288330dee1bd437d8c2109ba1be460f86eb028204fc59e8bd6828302e400581f10df61bd44ca86f9183e1534198832f1ffe16cc01e8c9d1f7a035a09fc17d02ee1bdc37d85ce8177002c0bb803c817302dc382813f0c2a1bec37a80bb182a1534197833103e2036c4f987bd0dee308426e85490a8602e42298335068214b40298419079104fe37d86f5016e1c1441986f718420b1c26e86eb0d8902e637a86fb06620cac2a4810f153a03a45eb854d065e07c406d89f317fe3fdc05c817700a22e2205dc6f50df620cc37b8c21058e137437c8c1f0dd6186c36240b98dea1bec2a6832f066207c406d89f30a920cac615801b021e2a7205bc6f70dea1bec61082c702b607c437c8c1f0dd615342a4854306620cbc396881f016e2f5c05c8a9d09220a2c083801701d6036c60a89f30032006c5b18bff027e05b40bb8b8900a205041cf80bb08a505061168335068214b420c8f8a827f1bac197832b064a098c0ec80bb8c2a161c33740b9903e07c437a86f90df6307c375854d06620cbc09f8c19090602ec4f980db0cd600c40198b630b660a2463780b90cd902ee37a86f90df6307c09f8c19016e2f5c05d8227051205045b142278dea1bec05b8bd7027e30643c5815b0dee1bd437d8c21058e1bac40f86f9183e120c05d83130fba1524198832b064a043c0a0822700160abc13186150cdd089e198832b0a92043c05986f50df6265401e80070dea1be437d8c1f09061bdc61084dd02b607c4375854d0a76089c583850305da14cc5d68419082614b46078c7301520ebc1c08408844f1bec37a853b066203c429482e105ce2fcc5d680a71f6d0506198832b0a92043c00b86f50df21bec60f84830fba1c8c37b8c2109ba056c4ca86eb006e00ac5ff841d0a663ec40608503183a02245838faf023e001a09fc6f50df61e2c37b8c21058e056c37c8c1f0dd603cc07a8b070a5209fc17483130dea1bec05b8bd70e86056c0f8854d06620cbc05d89f301ae))) (q (q (ReplayFast.packedGroup 6 0x150c1958325001a0044009813d04c6043c56f8bd901d22a7a0bbc6f70dea266400341078ebe064a017c6f70dea1be46118999016e15342a4810702ee16d42c4858b180a2da4017839c8b6b1bd437b8177133219ac1c3c013000d05de08380750dee1bd437c8c23016e0cc42a685490a860c94021804902762b7c1c385890b1630145b4839d006e2a7c07580e90bfa305c5ec834102ee02e21c3c5b500e9041e03a86f70dea1be46118999016e0e1c6028589020e001c2dac0491939041e0068013020d0e1e1c0832b0dea1bdc37c8c23016e34242c58b6900ea041c0098999066215242a183250ee6001c024813b15be043c54f80eb01d2305c2da8bd8820f1bdc37a86f9184602dc197832b03b22da42c5866a80eb1bdc37a86f9184602dc197832b00ea041c1c387050e1632042c4858b180a2da41c081d88e171bec37c857706fe1cda382c107070e00b44f98c848d7f1afc19e441b84060f9c2e94387820e01d420d8705070e0dfc2f2c02d0dee1bd419885490a860cac1928263021e114c2f28bd88e0b106c0838075005a1bdc37a86f9184602dc2a48543065e0cac19282630cd62f642c58b6903b20e0401b84530bcb2a7c0768c168837041c37b86f50df2308c05b8c050b12179420d866b805a350c66386f70dea0cac1928b06883702dc37b86f5180a106c37c8c23091a01d41a7858906f21ebc3f28827020e00b437d86eb06560c942bb85ab0ac6098c4f98ff917b1179637b86f5180a0cc42a6832f002e03644fb80b50bc916d61a08f990171041e0b68075005a1bdc37a86f91846266405b86fb06621534197810713ee036406b800b0e0a30142c485b50e5619ac2bb870a8e5715c43b383488e0b00b437b86f50df2308c05b8381070e00d43358b690b16350a083c075005a1bdc37a86f9184602dc19885490a860c94083800b0e0a04f456f872b07020e1c229866b182e350c63880ef0b1601445ec8b6902ee2e2a395c6f70dea041c00b80b7083e01d41a786f918461bac6028589091a0de44fa87ae8e0b005c05b841f046a057c03a834f0dee1bd437c8c23009e030c39587950f621c146028589091a0de2382c075005a1bdc37a86f9184602dc1c083870cd6350c2c58b69006e20ca335c6f70dea1be46118add1a3e19a42c08d24820f1bdc37a8999020e003c3a045818b023c9a2f2c6f50dee0cc41958549021e2a7c01686f9184602dc00d881f15ba3142083c6f50dee0cc41958549021e2a7c0b68075005a02dc2a18325027a2b7c07580e9182e2f642298571020e01440298b8b181605dc1a08b69055e19aa083c3350dee1bd437c8c23016e0cac18e8c2b103e00646028b690682316405c40758dee1bd419885490a860cac192810700ea1794087813d153e2b7c07585fd182e15c43828fa31f9d1cce2b985ac8e0b01d437a86f70a9a0cbc198810701b227dc37c8c23016e30142c487051902313405a8c6e8e0b17942b887968bcb1bd437b854d065e0cc408380d913ee104637d86f90a920e5c2088c05188215947a944118a9215341cb86fb0df21c142d9855f1fe901d608386f70dea2664198853b063a01d458481550e663f1a03ac6f70dea01d456f804f0a9a0cbc198810701b227dc37c8c23016e1524195810f153e1ccc2088335103e30142f280190ed22da22f2c1070dea1bdc2a6832f066203644fb807515be10442a480b70df2308c027832b021e2a7c19a881f180a0e742b187330df630bc045808d0ed22ebc60885e50b59207e248841f046a057c2c4801b01860dec403c72b0f2a1ec2208c6f50dee0cc41958549021e2a7c016854308211cce01686f70dea15342a48011001e0e5c4f98d21180901d637b86f5133230a4003807700ea20845c541078dee1bd437c8c23016e005c08385890b1630145b48a9d006e00d454f89f702ba0a2c248841f0e663ce23b4c02d0dee1bd4195832515be03ac0748c1717b20d041318177010d1cce37a86f7016e1be461181070b1230142c58b69006a27dc01b8a9f0662150c192804f0e6604f456f805101d22e2c0bb8bd88e67013c05b86f50dee1be461181070b1230142c58b69006e2a7c2fec02d0dee1bd4198854306560c9409e826315be03a45ec41078dee1bd437c8c230e66207c3998a9d020e0e443b486f50dee17f44038809104a1be461186eb16c62da401b81cb153e12444f9866e8bfb02dc37585fc96c7068437d86f90ae6157c2d648218dee1bec0f285d28ed300b437b86f5016e0cc42a685490a860cbc20f841713ee302c06b803300e22a7c56f841181d62082083c733153a02dc37b86f50dd60cc42a685490a760cbc1ca81070bf6107c208841713ee304460580d707aa1022083c733005a350c54e80170dee1bd437c8c2306560c94403880d10121e543b48107153e00dc5b48289037205b4583c26304a62f62083c731184e1bdc37a86f918460a2c2488106953b02dc37b86f5046608d45b4803513ed1cce00b802d0dee1bd437c8c23016e1bac602841b091a1ccc54f8a9d1a862b741bd87af0fca202c2fd8f09046a2da401889f695bb00b437b86f50a92150c19a844310412a7637a86f70e662a7c37c8c23180a123405b841b005a1bec375832b064a16cc0e5803104c627dc5ec8235050a15cc2fd85ab100e158c4048c0913e700b437b86f50df2308c2a485430656) (ReplayFast.packedGroup 6 0x2ffe0a480aa85530a9c1544bfd8d6e1ad437286c90665208e2b8882297ef10b406c42a985520cca5f9c4f117cb0b6c09e405b816a016a5f1c24b0c752f7e658879297bb06cc0b84bdb8436066a5ecc19f033a08140d081df1e9205c259ec70302e22ce60ef8841834208140cd4835808a3cfa415c571069920a62b88013069920260b488089047004c0c54811874e0da41dd8348901f05a47b54381870200ea404c00f1f8d1ffe1f583588fef0bac7c447e580823d5a3ecc04d167117f637985fc8173105405c418189aa0602269c6ef09a51f363788b3c8f2b1be47da466f8de219ba336c6f10cd904b60ad812c8db31bb436c46db8dda1b6a36bc6ed0dad02f60af80bc8187057c06140bf82be02fa2fbc6f30bed17d637985f48d831bbc36046c58dde1b12361c6ef0d8517e637985f88eff1e543bf47af8fca1f323c3c7e50f5d1d263f287488e331e1c38c47158f0e1c5238bc7d90e2d1c4e3ec87128f9720243e547c190121f023bcc8090ef11f4e41187d28f57208c3d547d7906a1f5a3dec8350f791e1641a87848fab21043ea47f58ffe20423f8c82b0fed1f9e414880e8fc320a43fa45558fe21552299c7e70a651f7e3f085328fbb1f7c29947db8fba14ca3c8c7db0a650c4e3c883128f1f1e3c1894bd78df6010437a85e8828705640a140c182be03020a3c159028d1bae0b186ea975f1be47c2470582ce1c12310c1670c410506009814080eb0b0403a417b82be05ea5d6c6f317bd2eae0b08fb681b7059c06d40d582ce035206cc16701b104e60b1813881af059c06b413782c604da09ac163026904ee0b1813a974316ec1d44b9f8de63c22087c165021d066e0b5819a8d131be4344419d82d606720cfc16b033d1a1e37c86868d0b1be434246838df21a0a340c6f90d01061e0b48186831305a40c4418382d2060a0c2c1690309062e0b4818a82ab05840aa46e98dea1ba236ac6f70da90e6e0b3839a80f70b5c03d476590461d925c5c5f307d217b23c9c3130a663e543c947898f120c4a5c4c3130f2a1e4a5b4c14901592d9e02180c5010127a602489e896cb110419e4b63980e010437d86f90b5a3fb47fa477d90821df25b0c7a30e9d1d363a681708fd31fa42aa47018e020eac254843f08aa3c7a5afc4a9087d2c8e5f283569643009c0554b099e5e0eaa0bec82902f92b4e1b78a9d97ce0d52413cbe5067520860a48fd08e6f00247e3472980823c9238fc0410df21bd4330865f04ca1154419471d8f0e1c7a05bc7d90e3901062bf80b70b0e0102198cce919de0dbc6724041961215fc02080b78ae63422020c0410af6343a020c57d0c7e0c7419582750b0e0cbc4138089043e1cdc3948b231666324454f84c5076e04ac094882101e60cc405b8ad3153a2c840208b5f0c86335461d83730df21bdc600868f17f92d7e67a820b19bd2d163348650967706c40c94b39898a0ee2599c6f70dea130c3584b218df61be437b8a9d031e190c5b28b6116421a3c689481b8ffe206a417c7ff105d2b4e37c8ad296471bdc37a8325063a0ab415584c90d612b760d0875895a72b4c56e8b230b122c5a590cb5f0b122d12584c7370ab63f6a198c3310a9a0cbc03880d68e9b15547ea874c960f3d540ca4adf9e1e1e62416cfd7067d1bfe37f882c95a71bec37c8ad2816f02dc68448279eb2209a4f9c7a706b102de37c86f5016e3ffc4f9858d18052b762c5858d17412b4e5d58b210b1e2e7a54fc4c5087d27d60a481008d3f0f4c1ca46978d2e1a7c016482793ea209c63d47ef8fde155254ec6fb0df22a745f18bdb0b162f72413c401064a0c74156882719212a7637d86f916722cec2c48b3293ef3d1c0c949f58e6e156c2ab86fb0dee15342a1832f064a17342e7800700f20f9c009820293e71be437a8fff16cd27a60a480b090673d6c0ca417f9a9205fc69248278e6e156c1988543064a0524003882701591fce3f985548fd71fac2aa48279f82048a412c45506b1208639b855b0a9a15241ca8f510739207e350869900591ec60f285ce8f2f1a7434a802c8ed30eec1d447678b763cca3a5c36f06751cde3a587370e511d7e2aa8f1d06a91d061f185cc8e53153429d87290afa102239bc04919211cae58289e88e531bec37a832f063a17bc2f4870b8afe087a382c24101ad0e6e219824901b10e661cc854707351bae00481368cd710a427085508bf71bcc2fd46218862035a2fec2290bf104f60b1813c89a70b1c361414589a61bbc27e815905761a6417181450d85179600685631fe116d62b4834889af15a41a64411892a144c211855087f7168c2d2803c83030cdc20a83c882ef1a6472940b9890e0cdc1bb40758dde135c31086c4805f011c1d9402d805a00bc03a804302ed00be0178009001e1792016c02f005a1bdc37a832f064a02e40c0800b040627cc5c58cc918e207ac67841818a8615340178ad307ce01d4025817681731bdc37d832f064a060405c8adb040506062a6802f00ea150c1f3841107f60602208c6f50dee1534197833101b627dc208802f80ea022437b86f5016e1bec37c86eb066215342a48543065e0cac192802f0b0e1c2c2da81770086012409d8adf02b617f406d89f7046a107c5ef880b0fca1ca4060817b00a6302c0878a9f003603ac6028fa3182d17f62b183910b66072c09f45b5805a1bdc37a83310a92)) (q (ReplayFast.packedGroup 6 0x3d646a6817f1ffe081437d86f70c1e33d42dd8f190ede077c0f285d307761a5c5f7468f8b763c6a327c5670ab905fe113802d1eb234fa016c64f005a16e42b4833502fe3ffc10286fb0dee3e0c2e74543877607940bccc71074d00b601685490a9a161c1ca8fff02f21a3c003868b044e010437d86f50a8614ec20d8045099617a41ad843e8d1b3ffc02086fb0dea0cbc18e868d043d1a3e02086fb0dea3c34346c4050bd105e62a4854d072a089c7e2817882ff18440bf464f805a33cc3278cf10c26159c7e783bb0dea010437d85e907d2089c67585b717dd193e309822719d616dc7ff80410df61bd42a6853b0cd2193c2f483e90d1a086c204835b044e33ac2db8f190fde1edc3fa83ab09521a3c7cc86228d1b0fa4197831d043e10142aa902719d1193e3348fff00821bec37a832f063a1fbc2aa87eb10361e9c3f8864f0b2e09940d085e907d21a3410f840506aa33a2346c0410339106e11386fb0dee15342a183e715b6106a294c567008214a42ae402d805a04fc2b480410ab905fe309817e805b089c346802d0c261d046758ce519e216dc2b386f90dee406431a47418b72089c7ff82050fd215543f98f290f721c0c3b48d1b1a761d0437d86f70ba6400c1dd844106711da62dc8fff040a1bec37b81df03c6079440f87690ba500b61138fff040a34f467985b70d2e3d5c3cb802d1ebd1a5e02086fb0dea1a5a346c22700821bec37a86110d1a34f467985b71eae1a5e1f485e88d1b18447ff82050df21bdc37a86691802300c34686910fe61c0c0f18bf919c9089e68690071e9a2ccc1138697066216e463746979a1a0c9418e8b33055a089c2a4854d1e9a401c1ca86f70dea319434b8bed0d1a2faa113c22718cb2ccc6894227844e18447a68d0d200e3ffc10286fb0dee31942b585cd0b9e0eec0f2900898cb089c3088c671e9a34348038fff040a1bec37b8d470ba60eec1ed8fd90fd23ca419d8c6518d607ac8044fd986623f626a3c2270c221a2c7a68d0d200e18547ff832f064a080c80583e9205233a41988d46a05307941028f129a4f0dbc3af4c679e9a089c7ff82050df61bdc6728c670ba607948148b331a4e1844789502999ca16e48174c67a0523d3465b8d0d200e33941138fff040a0eec1ed8c6703d640b4817cb331a4d40b667286110b724022815c453087540a602090009a1b010437d86f507f217a2113c2271a19409e3d38354844f1bdc37d85670b9a0f6c1138041065e0c94812d0010405408e1dd833a968b183c5a24f3988823ce2810c0431fbf05a47ef501f83be32ce0f28cb282f31bec37b854d0a92150c1f3841b02f2174a80ec59f0fb5406e5d6878b02f5406622090119fae0cf2790cf210ee116062c08d449eaf15543dc87f30e061bec37b8bef07560eec40f8f570ba50abe327881b0fdd05e60bc800b055e0e7a806c7eb0fe2165a6a3ccf519e218443af4d338e2a1ea2663c16b0ee51d060f281de827f15a437d86f70e8204fa659c3bb0ba504fe37d86f7065e0c940b4813e98df34cc693836f1a8d00b6349869b0059148e291833c88371bec37b854d0a860cbc192841a98d70cbc1958325063a331c659836f19793196197832b064a0c746378c6b06de3192805c04707b60ed2804cf190aaa1dbc3ce81df19ca0cc419d50079e9a010437d86f90dee15342a4832f064a157c2d585cf0b9a16b41cb83db0396080a3a6c1eb0e993d362b48f4c904f0dbc4138354a00305a42b5855c9fff010437d86f50bd50abe2af82ae9ffb0a4c3434ffb8476035c39b80d89ff3127c24c843a9fef137c2654ff580260d227f9c30102a900de01b829b021d3fc624d849306bd3fb633485929fd30da42d74fe785f63f6e14882749fab02c4056823b01b53f06005818a9f6f0da41b24fb58b3e3e6a56ec20b15b93ece04780c09f630bdc1554faf88aa3e8e220843a9f3f15cc2ae4f99888210e27cac4551f23131c21f4c1583ca30527c5c321064e09727c4c2c905553e1e2be83629f0b19a42cb46258cd2189256ecadd030e3e0e0f28f129f033c642aa87b70f4e20427b5ce0b06e2358a7abc1e503c13d4e1f583a69ea33e1c36d4f49852a075a12ac255200131c663887ba98a30e446284f47888210f2043c00901ad020e043800101053cfe004803e9e7b0a4c3424f3988ea10ea799c369034227c2408c3eb10220d52798c4a907762e82797c471087d3c9e78c85550f6e1e741d48f1f89523c7a792c45506ad3c7e21e8441067d3c76226834a9e23131c21e4f0987d23efa6a4c47506c934c62b6844d0699349622a8b5e9a4316bc2d5829d0d0907360e686849a1f06a46ac44bd896a12f42a84d09892a10ea66fc01106913356224843c99933cec62c4c9d889a10ea0e1c579038527ce2aa83eb13e5070e0e1826d033932463d38356990b15e410a81c10335320609281630262154263dc5610ab931ce15b87928e331c643cf4c718e06077a62cc1a702e131460068c5a989b1d241894c4589520eaa61dcf93108930be1058194985709a4133879298531f2c3ef4c279e220d5a611c4970d09158e2b1855c984309d414880fa983f3c64105876f03bd30760d3875898370dbc1ab4c198416077a60bc37306ad30560d08186982309940d0819c981f06ec0c14c0b8cd2189a604c16502c203ea5fec2a917f930161f58f31074d) (ReplayFast.packedGroup 6 0x30462108707087e304421e4c5b888a316a673c4bb08e60acc7f8843a992b00247914c3195b614341db432f8652058418d816501f20cbc07d4c098dbe3f324f8c26501f927be0b38165001200ea4f6c369007526de0d389f08a5b05840b2852c8e77339c1b88c3c8657152c0b3816102c615140b280011e9a317c0078009065626dc4d480eb01d227ac4f084530c6218cc30a89ed13de0a2c24882c709ba302421b8125025a32546188c8b0e763d647c981b30cdd2ad628482f1028d1b0616386c08657317c1958001001e05840b18ab5158304946464ab582ca058c502832902c20c8c07d8437150e03bc12c8a6886573d3467b800118be003c004832b003230fa195cf5f065205840b1832d02ca3d6455a81cf0656058c0b08aa702ce02ac560808b18f13d7e194816702c2058c1968165186a006407c8f5f154e2ad40e7819701563d8c5604f5f82ca058461a80f900320ca40b3832d01d23d7c5938af7039e065c0558b8d1ec7022c63a4f5f86520c8c12c4f5981d603a437b4f5788ee09d27a6c01118bd310e1ba836f1885344e2138d129e27110c69fc3750cd20cf469f85969e1b003c0ff818a9e1301240a4882102463536272813c9a97157c7cf4d49851a15ac0c44d47807e00e424a843105651c3e05d870f018135161de83c10fb9350e24d849306c907f60fe81f9056134fe3ce87fa9a7b167c3b14bdb8afe2f6a69dc5830ab934de20083b49a5f1c440104d1f84e2067a68dc57103113466182851d02a902a6607828d0151344e11d80a501ad343628786af0dd1146628c8d0585fe1ba2415c0130ae220ac1db8ff50936143426f8423056532a62858ca899eb0f0c19d4cf38a2e3fca678c4ef027933be0c58295030d33ae00581c9031133a61ba833a99cb15fc10d819e999333240104cdf9db60dc47684cdd89ce0aca0ddc18705a20622054c0a90376155c0ce4c0f8016303a669c6610cca125c3444cc98e2a1e7a660c29b01f131066208596997b1434289843e996f130c21f4cb3838a066a654c4950aa13296149864f0d113206166811b027131ee3be877498e3110c19e4c6f82ce059400581bb007131ae156812298cf33243ab4c658b9e174416a84ed0da931063d387fa9823124c603c5130565300e2bd86df0cbd300626183b697fb3c3c3d183570c8a064a5fcc2d702712fb62f480a50bd52fae32d8f3c97b3125c3434bd78ae631ea5b4c47708752d9e17082791f352d8e26e8057166704b420c86c28cbb145417f865d0dd12b6e1e983b49577129414f810e93af2aec029805713ad2aee55d8055136d2ace12480da903f002409e4817821e1794229847709be10fa403c4a50d111f965188b2d01d62aca3d8c55b0ab216b23cbc4c308791d061f18cde8e5317fc2b9871f060617a238fc5730bfe17b2383c4e109ce10f237fc5ff0ba10f6602383d9076900b60168bfc8cd700b464044bd805a12f2154c02d05511546016866a882300b4208437d805a0df2199c02d1f490ace0168550856300b4199426185620c54159425f84c20c7c12f46fb87761be61f483b48d4f1bfc35346f79fde0cf234bc50905e23e9a346c2f10db5194628482f10f25160626381248a9b023404581788a931ac409086b282f704b40bd87090e79150e3f888170b2e3044328453b8362064220dc013030d0e1e2fd878b01810d0e0248b688663184c2aa432f88fa09d2195c19701f10c960048b66863b201c1bc422787862fba0bfcf09075504fe02684c5076d02a6005831c805b089c0168d04808306a40c8402d8152010401683691a9102a60bf802d015215ac2b48c41083600245eb817f005a0da41138fff0a9a14ec197832b0812029409f81d1007902a6054813f17ad0c760dd8186827f089c2a6853b20261022054c17f005a3ffc10286fb0dee0cbc192831d043e2f5c7e785cf07d202a41dd81e502f20cc409f83e3070e080a0bfc02d06d2010437d86f90abe16aa016cfff00821bec37c86f7065e0c9418e817f0ad200b42d5813f0b9e17341f183430406301c10f8bd70152001a291c25302e500b601682271a6e05fc2b48cef0b762f5c7e783e907760e9c113802d1a6e16ec0bf85691ffe081437d86f70f761c0c3d881de872f07ac7dd417f8d2e148c113802d072e34dc677854302fe350a291c227005a0e5c69b8cef0b021e6c68f86f90dee159c291417f8a9205fa2c0c5bb1ffe081437d86f70ede1edc0ef8cb3074d152630785808a8700b41cb8cef044e34dc7ff82050a9a14ec69786970a86159c6a18bd70812086c66e871f1a8a183c0bf4543805a0e5c67782271a6e16ec7ff82050df61bdc2e785430b990e5e7ff820500821bec37c86f70a9a15242af85ad0b5606843468b63072e072c5eb8fcf0b9e0fa41dd81e50e0e27c465287e519791c1e5b18d190fca334a346c70707761a34603855f0df6010437c85ad0342089c37b87410b9e07943cb872913e216ec66047979a3616ec67247418e0e0eec37c86fb0082157c2d68fff0d1a065c60386f70e82339465b87b117b11d0637c86fb0082157c2d6868d180e068437b87b10e811da630785548e833ffc10287291ec6077a394c9f119511bd62dd8f12805b1ca401641798b7605e2294c1a902e23d940c8417f9ffe081437d86f70b761fcc5f78703203d00b60168f5902fe14a46a5417f805a)))) (q (q (q (ReplayFast.packedGroup 6 0xaee21e89e31796141c5db82e3028e1d0c3a3859f0e721f2c5e784cd09c613945e98acd057604b25e7cbb7179610f42af833518f638243458bcf08160f8435483ed178a2f4c1e082bb0d85388681384b3079e10dc7044e1f8aae08640cf82ff0be1387629a853708a5386e2a0854708a50b7610082dc9c33155c2f485bd0d6117062df85c101052f3e2ab85e90b7a1aca10ac5570c0608542f649e38a1a10243008427179e35244f14e09866a0e5415989ef177a310c63f4de79c4638946f38c269bdb10ec6f6843e9c0f0cd42ab84751e2e10ec6a18dec9bf308ec06c4df184a6384a6f6c4df08a5321e165808299071e7c19f4c7b899614dc285902a8e4b08040fd82b08cc3383c2dd8dfe8c4f3cec79487e702e60cf42c7862686731b7c33041f586e20cf20d6c72503e9064e26f84e7076d05fe0bf81931e7211f20bfc339032606b40bf855718f6321c6418df0990f05fc0d68339032631ec6438df908ea37b26fcc55718ee37c26f9c49d0d01321e2ab8c871be33efc23a8f1707ea100c21d84df1fe537b62ab836506d20cf43cc879d0fe215546f68df10b76157c7024df18abe38826f6c1a91f09339e2dd83aa98f737e470c8e1d1c3e157c70d81a90cd238042dd87ef0fe61fac41687f51e9e1fc41dd862302e23fb435c81e50be6174a19cc1930672339c23ec4431c390ce60c981ad02fe11f46f6833919ce387219cc55706720fe47df4339808e0ce463d4ded99ce387a63dcd67034e34fc2af8e1a88fb011c63b847d1bf1064e0d6817f18f6064a6f3c5bb1c0d31ee2218e12879f011c1f883cf07690946233843a832737dc2af8df11bce064c71281a906de0cf43cc87f12091064e2af90551bda16ec70281a906de1bdc82986bf032609441348c7a9bdb1fac3f88ded1c2137c62af804720160fa454e837106de0ce46b54ded835237ae1b78f849bcf38a471382530ded30461b88be8867315647f141ad82fe37c40d68deb1e7237ac6738ded067215543ce84751f6d11f61fc83b51f960ee20d6c4431be6157c6f7866906de37940d68ded067a1e742aa83398b76379a0d6c55f1bde0dbc1d08f410f423ca43f087e70672165c2c88623035a105c2fc84d91eda0f1a1afc4c31802077660883b882ff0d7c825855f20b205fc0ee905f0882413a0eec44120a105fe2af85590aae05fc82f81dd08fa415c2db85bb1c123dd46018e03994a37ee24e843a8f37137c15941dd9c42380c0d484731f6e1e643cf879d1e1e3d3c2aa804103ba05c20bfc5571bf637e42398fb70f361edc6fa85bb087e12a40bf505f9c3238747008e1b0b7606a43f9905d9e9e148a82ccded1bd611cc7d18de70b76415e2aa879d1f6f155c7db833ca0a337e4827c4730875412e1af855f2096388c7128e070b76414482b504b8abe0d7c6fb904f2096416282dc1730c3e165a82cd05520ae16ec70281a906de414c37b81930d7e09441738c7aa0af15543ce833d06de384282ace211c0606a41b790530d7e0cf40ee8fd6a09f157c6f68def1bce16ec61384551f46157c827505386de010456f833ca0a3110421d8455184d413e6f785bb209b0dbc808435fa09a31e41af8e0ca09b40ec2af900b07d2413237bc1a906de1bda826cdff1c2e38442dc8d269e4b3c9421d4f418abe402c6f783e91e81412e2208b68a077130c8134ce787f2402a1ecc23d043d0d7e023855707f211cc1af83b507b20ee4214857b19cd40b62dd8adc98f7088c63d45438c1e150a328c6ed0ca11fde37687f69ee3057c7b84817893e205a34bc1590d2d19ae022866aa0130b8481d4b67856e2d9a415c82b0769189630786249817183c60545ad8ae616b26a4c2352059316e2bd864e98630a3c6a44b6387a630c2162c2c516c51b062ba900883ab137436041d383aa0c9c0e9438d871a316a1d3c5bb074d134e26e84d28f2b0a743ca503d8ad640f2786c56b1e193d661828f58900f0a7c4034beb892e2faa559c43315651d062b487409a1b0be46864037894600da7fac5711fe941261b78bfd97fa165a823c3750679064e1b781930eba3c3c3d3879d0fd60d541d28338a08b109c06b4fdd82d63f722d6c5ff0b5940b620f80bf0f1640b2821c4e30da9410611b821ea07f05741418f9a98f7083c63d81f4a07b003c0ff8186a0770adc13c878ea07308e417d8197043d40de193832104b140d620f902c9ee308d420f8f708a8719a42a145638ae6158a819c477087d40c62ff85730bd540be20083b89067190c419470b865a0c6c385502d846a17e2814c4190259049e0b08163024e3232813c04707b60eda80fc44d087940660b081670155404e0e58186a013158433885aaa00f0fac801c20b02f11e062cf86c28d1b1424346426b8f121e041354fff8fba1f4c22f4ff39a860aca7f8c4e502712fe62728bf899b307ac0b84c498ab63ef2553c15b02be05644d88033154d309e1b78c2680b3056c0af8058986f336462481a9186d33660d381b319b12f962748be49fdf045479fc4e50275114606b8f3f01b1113e227845105653f661e983b69f973f2c6548f869f9f09cc6724fc986ca108c1b34fc585a209627d3c705084e10cc2f74fa585b208dc1014be797ce0d4a7ccc3b708420ee27c1c6c70d693d9600683469ec70dd40d98bdd0b2a1fc43a74f5f80023f227acc51d0dd13d3631a82990c79) (ReplayFast.packedGroup 6 0x5740af8159133a285c0658fe31432076c50a82fb1a26027431c84eb09de28842568a1c8c73019c0ac815d10e6435a256c15902ba0b6c515887300ea20c43ea90d702b2057416d8a2b143e14ac29384e5144a0e8c34c84ac813b05640ae8a1f02be26740ab90b71e7e04ec1588a1d0766289427584f105260e8c31c8a291a71019e0328ce102ba057c0ac804300ce1ce44ce809d142a076c7f18a1895df2bfc0ed8aee95e7318c0f58cb095e32c0c0ed8af295d32bc40ed8b008e730194021873880cf0194021815f02b2019c4de89c785ae04d2033d0c900ca010c0ae8159142600cc714815900ca012c021800100ce2ba2054c571030d019e62b8c99078616d464940658152019c012806519c2271c02f80d119120a44199815921ba076c870c8c1000d43760ac90cd9172001a644c067138e02a4012805f01a23224607c29102ae056415882fb181d32260548067004a271c068805f02b20c546448c0f9176001a4e3c135026e0c842a080d680cf02a40338739826e13ac869406782be056460789c700ce13bc0048065137a338439c826d062a0c844e181db137e3226846821e981f057c0ac8c0f219a270a607c065001202a4670815902be26f40ed89bf207226ec1488c0f05a627040c190e0981f0eec0ab90b5027213c42e9406582be056416b8c0f10a204d40048065000d02a60ae815f02b226740548c0f85ae01bc86e8541027502a60af815902ba267467081571426433450c81db142a40e417d823b043e284405482b105a6285c0b78c0f191102a60ac815d14260a340548a1721c305bc64450df859a0aaa86ec06f0e09436e0ed8a14a16f01c485b4087818a034404350d9822a139486bc6eb000d279601c828f2195021e17e81550a72021c003466f93ca19ba86ac4f1027909262198248a1a703d409b90d189ca10e2865c2d7056208fc86550cf822643361668f7aa197090401c50c985ae019409a50c788ee3e42514c15d02b228a450b50c585a604f2861c44b087943060ae815b02be05644fc80251361347e0d4836f06aa2a743d08f3b01ce05ca176c2ed028d0aee14682ba8433086468f50bf81c2008a68dc0131a3542ae0c990aaa17b13841d684caa17715ac2e74789856e1e2285cc4eb027142de277813a8f130a043c442498492035a85ac2fb047a0ac2859c63d0c6a128414c8686a163043c07c507b8abe41ea857c55f0bfe42b62e885cd05b213a436a41dd83ba0eda855c493040142a626f84930a160aca853c63505aa096284ad095069542960b590a3892e19cc84e43a987860ea2850c42f0b99427e17b82aca13b19fc25280ff01f6426e17e8274a133098415682f70249425e28a86b6a12b0d34654843ca127143c21f4e8f88863a3a490c919123a0d44490509182d63a1266ec34b0692124c66e4d218ab2156c690508f82d2097a846c16b000d1fde28087f69ee31bcc7b846978dda1a5a69dc16b1a75422e0b587368b5b157c2d64381801a0e02264c04d099142263bb80bea10f0b2c15550858d8e1ac2841c579038a0672840c1cb0016062283fc16b202941f636385d4a0f717fc2d5506b84a641aa83cc5cd0bae1ac27f4c7a31e1e0d547f48190a0ef07942ea46a58dda1bbc35250758b3e1b12839c1cb207941c636385cca0df06a435f506d848a0362830c5ff0b5d33ae31b8ceb20c13fa60d08fe8a0d7110c6055069851e09d2833c03f007609140e8506583ca1742831c6c70c79418624e8686a0bf06f40c3505b89c6173270fc24b1c3e18ea5f1c7d108c1212e3338be284ff09fc42550599d6e184c75c50579c2e1844709505584ae062a829c63d0c6a414614c8bd8a0470da4811504f9cee184c73c504b9c2a184c70b502b9d3e184c74e500b9ca2184c7294ff384a6302a7f1c2cd02693f863368fe106f10f961f083e49fa7159c7094fcb8ace3ad27dbc20b0081132626483b69f0b159c76e417f82fe36d27b6c2fb043d3d062af8ee296130fac58487fe8f7f1f141f6437b86f61eac3df46278886189a412c3e910493ce636f86b69e6706a466c4e2989de04da711ce230d85388671087e89c4f00e4310803e9c4b06dc406cfd31019388e41887d509613886794874a8df30eec37c83549c3f199c2cb4e1d833e0a3c0cd4e09818a01f2703c46b1805379e1b78d829a1b066c0cf828f03b131ee73981b11cb1301e0d4852297ef06cc82d4bd386e20d525e7c03b1e6600e257dc37118e1278e1b88a9c8e8708ec158473980fa0204277813887cb0f9415946518a1a3fda2e0cd490b2911f603e8bf701090b760ac865082ff097c0bf8e070abe110423e843b087a115416e84431bcd0b7626284431bc10aee17982b082ff381c0bf42719c3619aa10ac557042909b61668138842b118c6a1843a84030ee47cc8c0682ff05fc19a85590aae080421f843b1bda386c70e849f01f603fc139827102aa3e4426281150dd210242f885e91ff61702100c17f0abe37a46f883350ab211dc23384711c420aec21b8e1b08a610242a2870709d613a410a82010e6e036404181e50e7205d2100ce1f042a155c0aa826d0562080416e85d304c238642ef819b034205cc39ccf3b0cc21fa2136c26d1982067215dc55f0aae10f44f18e1f05763c4425b86e91c1218042f442bb887a278c2af855702aa2bec15d8d0d04c217a425a86011c11)) (q (ReplayFast.packedGroup 6 0x56c0ae802510e2057c4cd815913f2028c04d8a0901ee05240038a0b005228141b08351192d009601282fd00be00ac1698157051a0ac404e80cb014e0444033824119c2433c043815d00ca1d0a053c1550a6a04ea04ec09d010e0094169815d02be338486782fd02ae0a3415888b9219612ba04ec2d3051a019600582588057021c0128ce10a560c44187830d02ba057c00b811900ca06340b58135059a0b6c04e8197005626944d089a7095e267c4d780a702de43640da89ad0ec61a643c0402b813a04d4166802501ee05240154197813a04d416680650232021c0128ce102ba057c0cb84af0136009c3a1409d826a0b6c1668321023201940b5818d010e017c01282fd19c205740af809d207212bc06b80270a721d0c0888154813b0094043805f0a560c44187830d02ba057c00b8e270002436425689a51342269c4d6899f135e05bc34c88c880cb017c01286390faa18e408c8087004a33840ae815f059a03dc0a4802b109a12bc05390d9000e0274375402b8232021c02f802519c2057405080a301361d0c001800d0016009c375802909d613bc1b0802b21b20ecc032402b82ba00ac39c8a5a8c730464043805f19c205740af813506420b3416d8f6d095a12ba09ac02501ee21cc08c808700be0bf4670815d02ae3fbc3c181350562044440681830c7208ec45cc239007121ce043805f004a0c9c18f828f1fde1f5407b8e27101b027440f47d5829204d23c1c11302691d0e0c186398c72001a39cc15d15e6076c52f8a5d066e298a257c9a31342076c4d34119810e017c01282fd02ae0b5c08c90cb02ae009417e805f010e0b5c08c8fef02ba057c1588241135a14ac186881f026a13c408989af134e1a6436188310faa12ba21cc5570b9904661938203001630c2043c0f10049017e01280f1001205740af805f018a010c426800680bf002401282fd19c205740ab811900de017c06890cf0e720ac40978183010e423443b8f6d08711ce667080250232433c02f806f001205740c180071e1618e643b843983b621e20c1c87f000d0466004802505fa33840ae815702be279401c89a1051e40e44d181db134e044c1998d1902aa091c28d85ee80cb05745298a4d14a2292c52483a306a234a2015c15d03b629f451a8a67150229fc0b78738804b0574012815900560194022800910e6001a015c15d02b20094015800b1862057c4ce8119142609040ab82d705620bfc033887300ca3ef47d341198056002c0ac815d004a21cc0328ce103063eb450c811921b5060e0f2802b00163384618815f02b20574012899d10e601940ab818305a6019c50a81db1f5a2862015c15902ba0094439806519c210e40998a13005618e416682d31432285c0ed8a15023227245084119823240e231ccce100ca00940ac815d087204cc509802b10e63eb46708065004a05640ae84390266284c015815f133a21cc0ab8a1903b62854033828f0c72286c310811982323f4231cc369007d04ce16b8202805705640ae815f133a009c5088029143600340008157002e2bcc31c8133059a0b4c50c812b142e076c0b78a15022e344c5138a1f086600ac51090a914460d8439cc351197100ae0af815902ba267419b8a1d098a00aa31cc15d02b2057c4ce80291436207c67886388873057c0ac815d004a26746708321048208ec5098a1503b6286421c800d0052207c5798cf1143618e62758a1d066e288221cc06502b2057401288731f59045e188830f0b1a2e7c40681b880cf0bec3a1402b885a0f9a012c06717e600ac012806700ca045c21c815909d604f419082d7219a0124256c0d7049210b42e94439822e00ac012806700ca03d40ac84ad027a0b5c45c8119087112b607a90d0868f0904101411780ce03d408b82d3095a431208bc1e5005600cc018802500ce03d40328ce102b2060c08b82cd0c722bdc57e8af503b62bb46898af906c21ce208bc02b006200940f281830066019c0328ce102b204f4678854109d63d945798347000a045c0248ffb15de2ba419b8af08c7307940c181590c7227245724639859a07940c181590c72272457046398a560c3418486390d8620c43c182a48e730d4463481eb197118e60f2818302b21a64655816f116e0464571402b80ce0a44032815f02b2005c31c89bf0e720c8416b82cd05b60b4c4de89c3139627044e3800b005626ec4e4c16f1955271e0ac815f138226f417d88510a560c44187830d02323ef44e49039043e1a644dd818d02de23260da8d3d0d85046608c8006895f14ac2938699095d1ce617d8157027a33c485a82b109e208dc2e9463980ce03d4670815f02b218e416b82cd137a076c4e14639827a12b66a6809d89d610e2033c065008a002425680650522019c04e812f02ae034419982b105f60564670804500121cdc87081db11750276022800921b9019e032815f02b201bc428873680cb057c0ac806500ce027431c87390012031405589bd040a08dc16b8c0e8e73019c04e863902be056409a82d7137a22e401280068c7302740ae815f02b22674509806f138d027603281e5013a0b4c09c813509de0c9204ec06700ca027400480c50959027604e8136895b057c0ac8851000d027627590d301390d1e0f28159004a00c40198183068e2bcc2568639066e231400346399192001a256c8c3000d0276033806519c2) (ReplayFast.packedGroup 6 0x59413a80f883b3152c2a78fdd063906660b38163002201fc2b480050aba1d041948161065a05941c8803903a2066407c411d99ee01a419683230406013c0f2854b0652059c0b1854f02ca092c131807f000a010c2ae835d023a00ec01c83950b0a074208ec70b0a9614f419481670a9e0cb40ec839f0afa0474204807918ea30b463f8f63036635244e8435d865a0c8c101806902ce058c131807f000a352a131c0031a96098a195cf2103bd098e19683230406002467b804f0a96153c1cf832b0a5a0472125ccf700d20cb41918203009e152c194816702c6153c2a281650ace157c344824b00fe00240ec839f08a6098c195835d198a35046258253088629bc00f87e486bb0ca4191826302c605941ba8c35189e110c1298bd10b1e1f92125c32d0646080c2af804519360cb4191820319ee159c022824b0886327a1adc20b0a51092e0f2832d0646080c67b85670abe000402280431916155c2a5853d02ce05842a7816501f611542968477072a102401d811d0d7e0cf40d9824b0f32313c2a18c5280d301a4196832304060f8c67b431d8af20e72186cfbb08861d52034c33502c2058c191854f0a8a0c6c03483e7063a0eb41d7830c863b01a42a2854f066a0f9c3ec8c8c861f007c4d5430d824e0c2609282aa84970c6c820807918ee31fc0d88c2c80f3059c0b0807884270d7407d41b984160642034c1ff00d104766218c4b06e234b203ccb0500f2277404889c480f3059c0b0872a80d301a403c81b907760f6c2e485c7023906e619a854f0a8a0e841f3807900d242340dc41bf8a9614f40b083230a9e0c6c093866b055506e62a2854f066a0e841f380790b8e172c2e481ff03ca0eec29e831b042641040df83e9081215f40dc8ca3194e400c63a41b983ca0ca4191832d063606e40e7824b199630f44db837506d216bc676424b8b761d9c1d382a10f66049c79d8f29095205d419f8f350882092c30c863d1a1506fe19a854b0652153c38f85ed0af615f4343839513de0c240df85bb061a0784150812709522e847968f370f66110479d8f290c6a05d419d861918863502186c7710ed61dbc3ce8f3b1e320cec19f81750c32310c220824b0c763502184cca3194e31d48038cba842715142a7833507420f9c034816702c202b41dd854f0a8a0cd41d083e703fe01e403481e507d2101480c820502f2329c0dc81bf86520c8c196831b187a332c39d89b6837307940db411d83ca32fc0db908d023906de0b38165179d04766238cbf06520cb40e78cd7136e0da41ba83711a6a047469541978aca420209ac36f17d1047e1e18f2c823b15dc2d7411989423cf208bc04b016104463438bd91bf503460df82130335032e27486b0814f0e541ce800d09ad027e24a8f06813b091406d409b884610441ad8395073a15b40068f9c812b15948094087892613a4159406785fa03fa031c2d50da901867b486e880bf123400e858f063a0302015c3a309a21f6c014c7d70961009601480f102b600940ac802902be26c40158895154e4304298852700c21f24033806300bd019e44a808907de017a032c35107dd01860ac815b004a005c014802b21822a9c0af89b100622a84298852f061e3e4c3d58067155201840328ab10c7e1954557858f0cd9019e0ad8159112a057c04f89b080c31eac7c9802502b60564014815f136200c4550802b154e022414885310a5e0c3c1848527002e019431f86dd108e1f2c1f783511556018432d866d155d019603183790b0e163c55784a51ff9017e04f8aa8805700a40128ce10a620c440ad815f02b2005c015805f13622a9c018824915422ab42c68065155241146898241154a2a8c0338765100a17ea033c311061e06dc0dc820b03d63152032c58d02b2056c298852f062217ec405878706f2018e1a88062805700a4078802b005200940ad815f02b226c4553889500622a8403285870b1a163c5568aaf0bb21294652406582b600940ac802902be26c401880d100662a9c032802b19c2005c033818d1eda2a941058c7d0bfe15cc2d785b30ac212942f586551e79019e0ad815915420c4418781b70ec21d9441f877d100a056c0ac8aa107d20c44184852702be2e7c55685e10bba2a9455882110db61b742dc8647012a1c6c78c402b805601960ad8159004a00a4078806381ea2aaa030c5870b1e2abc32d8bd8805711540158029004a056c0ac805f154e2aa41a8802502b2056c44a8737192d017e0788028805700a4012836106d203c4553402999c20094015815b02ba05644fc80f7141600a417e887102be266c003805f13fa090403080d7208a188429c842d14120d845028155140e0d44026811f1a520e8c506405f82ba056c012887102b227e4670802b01ee282c014800702be266c02f843100c6035c190823b13fe076c501811d1ef5018e0ad815d02be00944cd887102b227e4670802b01ee282c014800705fa1cdc031804702aa281c288851b141a28241d18c9880bf05740ad802510e205644fc8ce1005603dc5058029000e057c4cd8a05007e091481c89ff03b6280c5d585390a22146c06b8a0d14120d84031804706a2281c1d18d288053056c0ae815f133614c429780170012009c014824913f62814507858d00be27f408b81eb18da157c2b985ae80bf0924507858d048241145048b9f06a2202c3c383788057))) (q (q (ReplayFast.packedGroup 6 0xdfc44b44f3835215942ac863d1dd60b1638385ff0b9907862b281e111b6225c162837f81de239a162c56503c2236c0b5825308963a6a0f0c56503c2094c494889d058a18542b2853f123e186c075892710f60a7c5b48684858b1594494816b000a139c26f89230b6618a426f84e70aca227400282cb0c42049484f82a78aca246c49482c7099a1a2c15382c509a623d441d8581060e013c09641e18aca150429a855902d600142ad84f30882064c27384df0c5e05bc74d8e311d2e18dc1bf8129024a17542e685bb1d260a8416582f70486078415682150ee21ac433e879d1d320cf42ee836f06d20d8c74a462f8aca13340b580051252227449182c70d8a20ec183812d009e07ac47a8581059618a635a891702521a6471e44f38aca15640b5863d1c721c1c25b84f28c4309842ac84e709be1ac417c82ab0c330b2c2ea45c9859616022b2c7070ac9106620c81d48b43001416490988acb16842b285b38ab217522d0c1690d9e097a2c2c05100a623e22b2d08f0d9e0b442b2855902d218d414c82588b0315640b485cd0486080a2b2c4df0ac915de44882c720521b12015c4f9081a00aa2bac68b0d320ab4450456582d2430c12f456182d240da2a8c2f71f11153e0d88c3285130a242c5866c8a9b08d4060454b8a1a0ac20dbc0fb0202127c0db4545829203ea2a1c44108aa04d229ec125059a0ab2298c4f105b604e2297cd7d0a5b094c6d2452987120d22293c5130692108420d44ef8876194421f44bd8d9e18f225cc44d00b7016c21d44b19eb60642257c9550ab912b6001855c889f0f3c25c82b080b7016c84a441b80b63372043c05b010d104602d90b487df016c855420180b6080204dc05b0135077602d81dc87cb016c85442bb80b60aea1d9c05b07c90d7e02d835e8703016c392437f80b6113a0fec05b03f90df602d8d46865f016c654432d80b620aa016c05b00590ca602d84bc8553016c154432380b6154218ec05b08210c6e02d837c8567016c7dc42b180b60aca10ac05b0561084e02d855706ce14347e4843b042a1e6a106c62f093a201c344826f01fd06762ab8273033a198c2d0829d0c5e127434441f9809640ba054c0130152346c2b28ff50696171c2d785b30aea127431882990d0907660fc82470151053e024814f1fa906fe0a489f5037b03ec0dbc291021d066623884bf087d059e2b8841a82cb11cc7c841638ad20f4c56d800106910586006901482af159c83e4127809634da08ec6910c51041e1e18ba0820b3d2c60c40958f760e9a03ccf3b0a4501a60d3817280b7047402d81bf18bd016e08e812706460c6c02d82ab02c2058c18e405b98f2066403c83b300d20474194816702c2055c0b18323065a0c6c0b281b7043e073c02d8c25199630f465381a7016a274c4d9899f1376273c4e682c309fa088c1068143020a313202dc32d00f20ca40cc81b7039e0c6c10f8107012a0ecc034811d024e0a840b3816500b6328c61a81d9041602d465d89cf1346007c258837f13b9016e2dd816702c2058c0f581e10ee21dac38b8f3b00b630e410589d515ce2adc029854c80b707ac29e816702c2153c0b280b5095e016c5ee89bd13422734048820b0776084c66d801f08120dfc25641b78332041c03c811d024e0a840b58ce3195a30fc2dd81eb03c21dac79d8bdd1a96341a0ccc107012a0ecc034853d02ce05842a7816501f200341c080fb0072102422a903919c631e467d85bb03323012083c3b31a0102562a2854f0766013c1f3807900d20474093816702c2058c191831b19c60aac6808cf7195a31e409289d9078607ac00081b7187d01e61d98069023a049c2a5816702c2058c191854f0a8a0c6c03c809518de0aac68081bf187e33dc62f812500920f9c1e1800118f20fbc05a839f1a0e0dd44f3409582ce059404a800b0072072c083409582c2058c08e8ac102d20004197407982d20ecc03480130ae2061c03c81bd012a0cba0ecc5bb07d6082c7b381d90ed90cbe1d9811d024e14f40b383230a9e0cb418d8ce3055634040df8ccf065e30fc7de8c5f081233ec63c821f07d6082c05a89de80f30ecc03480130ae2061c0b4811d024e0584191831b02ca03e41558d071f7a40e463c810718de01e461f410786520cb4667832f03ae041c67d44b1834e06c466243b3823a049c0b0816306460c6c15583b3024912be05a81eb13a90476254816102ca338c64684c51a0216ec08e8c7901f611542968b0919f50476024811c895b059c0b189d715ae279c0288b7c87df159482f43b386460c6c02682aa86f30f4c2da4361812e20640c8410782ce05840b2800b01f203ec01c826508aa072c083435d889a2da20ccc16702c206641ae836100ae26f404889d486c3059c0b08163136a02444d8435d82c2058c02a808d00a62a8a0ccc21300a60662109c16702c6276c02b89b880d3084c1318068863b012409242638afe4002125c5bb03bd01e603c852d19f501e62a5853d0a9e0d3c1b98409073a01e2109c32902c20c6c0b280f91eae03ea083c32902ce0cb40b281a103ae27b408341d982c205943d18f0f06b2065422a89f0833305840b18ac301162aa208ec16102c60c8c18d858118d501a60b3816102c60c8c1968165040601a408e856900221d0403f80050aba066410985690aba07642a5854f073a1c3419481610636) (ReplayFast.packedGroup 6 0xa4c03a8003007e00e421882b10c3303fc2fbc51701f117265ab84d5169916ce0b5906884ff050c13f86d88acb140c284898682a732f40a9453d820203ec1798fda82a7054c0a8847102a600142a080b088f3001413082f50a79054e0b580050ab615940a9850b0a2e14542d985e9047a087c17a812b08f239522d9c55b02a614542f841538ab6054c84985f08acb17240a9816b0aca00142ad84550a16145c28a85e9047a087c17a86b70256378c1f58b0912ee25143508e5682a705ac2ad85b30a3a054c1ecc3d90bd117262ad85f10a2a424a1c1c383056116ce0b5855b01f6150408085f105220bfc13a45a98472087a2d3c6a90b9915de24d8d088aeb01d42ad83651f0e144c1fac3f5056115962dd8eb68a8305ac07d8fe7020114d6254812889db10ec285843c88db156c23683670a1a10fa274c16b02d2005c00d80191232236c2d481d289cb082c6a444bd976205d2244c16902d6074c03a8003000a00c414d810b03a20ac411f84210101112e07784ec860f15640b4825f052e429a162c5590ab610a421585aa854f23b4477858911c1078611f8f9680cf019c0aa40e5859e0ab203ac1e109d21564273807501ca175203ac1e109be0014275812900ea068a142c4771eb103960f084eb09d2139c26f80e5099a156416585c90b9a160434586b1009e0a142ee82a7114e22cc45283a309f20b0471142a7850a078427484e701ca133415f812d0e7a0c1c3e0883b09a625a44ba83a3081a0f1a142c1e109d613a426f80e5099a263445682c11665078603a843d096e068e0b48e2a81cb068c0f080e503c20a1415384b503c210f2153c261096e10f2142c07502d20a1425b8e2a850b159448b892900ea00140b4892302521ad434c8e2c83c3159426f84eb050a1594275889d09ce137c2ac82a680eb0b1403a81e104a6112c75a42c580ea078416282531d690b162b28559097907862b281e10ab20b1425e8eb4858b15940f0891f0006156402d84431d5907862b2855909ce13a427584df113a0784153c2a70ba907864918929000a245c35a81290d32391203ac07509d60396272843c80eb01d40f081a30ab2039427384df0baa0b14153c2cb0b921ac417c82a6858b159403a81a301ca137c142c923000a24a448b86b5025205da072c1e1034601d4072855902d605a4244823f050a080c18f82c503a10a162b2891f0a7e14d41d9828509e512262b28075123e078424484f381d621ea244c56500ea039401b89190a7e0a6c087803110b2107400b891f0ab207840d1863d12520b1c26685cf11ea1e540f581e7124e030c30d90750e4506960b482cb040501d60d1807503490a1614d8003000a021403f823f00623e5a0d2c559034901d60f081a301ca1594001855902d600140b4824700ea122414d8f9703a200c42d2886f0c6e094c077897d09ce25a403f82848913078403a81a301d2224203ac0e5048e07840d1816b02d201d42c381d1063e0a6c266855904a603a4077888709ce17542bb804f0b0101d60728247034615942ac816b02d201d40e8829d0c6e08261298eea80eb039412381e1034615942ac85a50b4e18dc1048075107612244b384e701de25ea244c307057e1504266812d009e014c436809d006203a444740758ab201d4269897b0d16139c26f898b0d3216cc4a7437f80a640a2104c4cd0006001430e8209091a1244244888112b20a6c2738f9712aa00c403f885f050b014c6e941e181ca1594266889d03c20dfc45982850b0e16942d388b111461234104428581ca07841bf84f309be22b42b2889d11660b041428247099a05ac0b481d103a60c5c13b829d0536005c2ba88b110e21b0c24888370e5e02ea279c8b3048e159444e853f099a15640b581690c7a22a43ca88b1091208242c381d1053613b6076887086ff03940f082850006001427184ed0b8a021444c86cb03d617240948db8850b091c2b2889d099a05ac0b4831f03a2161c2d285a71162228c24682090da622ca104c2850f9a187433741e18ab2068c0d2c7070b99039607281a389d2138c21e40e58aca15640f080e509ce137c1bf84f31252227446d82c702b6068c0d281a9041216ce30c85c88413159449486ef099a1a2c35886c3107220f47f58b89041223fc2ef85f712490a9e15382aa89e70dfc07284df09ce00140c981e1099a156427981a90baa0b2c2c085c9009e1a2c35885590b9a13342d988a5115a17fc77185dd0746229a2d9c5590b9a0afc09683071076134c4b4898d0bfe177477183a312e913ce4788897058213cc2d982cb0b921a2c59945c9800a4262279c04f03d6172446b437f81ca137c0f080050d6a04a41bf88f111be05dc475437f89ce15642ea84e709be068c0d2837f000a04a435a856509e624a4129844b1c9d13ce00284df0252139c2b284cd09e6056c1638621122e05dc49146218dde06a40d281a302d6094c3628831107220f43e28feb17120824310894b1286240482080890bee25342f0894509f20fb620683a307d918861518e5289e7137c2b2889d114222b4129869908963bca1bfc6b50aca133416f83150b02013c27986ef06fe227445088ad0582094c34c8d111f6a1b121bfc6ef099a056c163837e89e700140948565099a24a445982bf02b6323c1bfcccd025903961bf856504a62274072891e86ff07842b284f311b6)) (q (ReplayFast.packedGroup 6 0x16bc0c1848510b224940d5858d123106ae118816b1b1a06ac0c788fe83071b4c0c1884c89d3156c37385e88793000c0028742870f188443e40df81be17da135c8490e922ad206fc02b05320a7c13580df10f613a400f885908622462135c29f053a00e401580030ab200142ad82990cea24741c38363123209ac219842d124a16bc1da8349123616346d58dad1b5e0cdc49083a3123e10dc491426b853e0a6414e80390cea21ec1c38919091e0a4c48a840b005609dc42c826b04623c2c044870e870f0a7c14c829d007219d414989150a8e102c01581450ab610c42178859124a08c413581ab0bd2161c340865301fd09ae42c891d02d6001447f80af031e023c6af41ab9e1602241c34039800600e4218803e81bf102c0158145000a05a414e8293053e09dc135862f040a19fc214842f076a0f242c386770d5e069c0d580df1ce205a473b8e631cea16ec3078f1a81bf05a417082b719563dcc06f888c8d5f00141da816b02d2424474d8e9d1cb23a5c307816f0de90f261e4802a8cff0a74015816b02d20b0433cc5590ab618142d7462f805605ac0b48177058109ae43e866b003210c442d41778ab618142f6402b828a0a7414c8293053e236c015867d0d0205dc33f85f682ef19f4015829d028a15642ad8293053e18bc2a38423084a16bc340402b8cf20a740a280750006001414f831f062e09ac015803f08620ac435786e10a1e147436a82ad11d623c446f812b02ed1abe33c807504d60a7c001829d005600fc21882b10526156c23d8664805700ac14c829d11b619d60a2848582d214ba135c29d00560a6446d8145000605a414f80390a5d00ae14e829f10ea057414c88db0526237413b831f062e17dc33a88e50d7e18fc33b86c5086210a4217885311c623b411a86f31f9a194c47484850056237c17082b704d500ae15686af0d1600ac47546c590ea19d400185590ab60d8c470801b10a610b41a4872a8d7f0a7414f88750bee19d433e829911b60a4c0a286810cff161c43a815d11ba156c18f83170c0a17b44768d211e1603e437984310292214c1558235175a237c7f590088bef0a7c14980ff0cfa0a7c14985f68cfb0a7c149849701fd19d621384230c53214c30dc01b11c1051614f81450cfe01d414986290562186c14e829911b60a7c43a81450ab2109421085cd0c561afa337c5590ba118be03a82b10c53146c07c41458cea156414e8299062e051427a861b11ca141427f84f911e623a431488ea8c3719f430d83c90db918a637486a9086e18f21e4c16b02d20b021cfc9570862218a160cc7b034e06cc74c4183803a22020a2c29d053e0e7c43a8145110a2134209818311060a4c30d867d0cfe1b7400e8881085219ba0c1c29f109a0a7443a829910f60a4c43e861b0cfa185403a8003000a09dc18f831707760b0431588870306020409e844a8307000c0b5800502d21714363888d055a060c17082b70dba3dc40d98c7a85832134118815f02d209dc18f832711221bbc16084d9079221dc101804f0d8a20e441e8709171202fc17380891e1621e21e4c3bb0ab241da1cfc1450c3619f433f861502d20a7414c8277063e0c9c317862911b6239442984130e16080c46b82bd045a0e7c47180550dd618ac1e4439f80ea156c21482b1073e0e741a0836711ce0cbc28b8515091623ac45b88f3099e0b72385c29d0c5223940a2885308260a4c317861b0cfa19fc2ad829f0e161ce4471470b809e0a74429829911b60a4c46e815d0c3619f433f86150006001413b831f062e0eec04083c90c561b1c2e288e7055a23b424584d511be1bcc11a876087930eec2ac85cd079223c2314c6290c5e051430d867d0cfe18540018559000a0a64149829f04ee0c7c19383170032216c42c88630e16013c3aa8861010210343b1862b10de17341e4c2c109b210bc362839f10720cd43e083c88ec721640ae85590c7a219436385c509161354156886b10ba1bcc119876185c231ca3aac55b0e7310a41ce85f706cd1c2e42c816b02d2080c38588548c5318bc30d867d0cfe0a7414c86290c561b74375c8db0d7f03b447346298ab218f4226862908524282317c6bf0ab60d8c0a2861b0cfa0a74375862f10a6006c39c473d835236241b78d8a8e4b36046f38d7e8dd7186c33e8169053a238436986eb1af91c3647288e106a223a2369c019003e217a0a2c61b0cfa19fc2ad829d053e1b4c1b186bf028a220431788748c731454358462f8e4a1cac37541458cfe186c0b4829905260a7c18f8327062e1c34101806f00e61cf415681450c56191c279c89d09e6247a0a2c0750ab218f42e6843307360ac4044814507ca03fa0a2c43f0a2e18bc31c80e9114222b40a288948e7b01d42ac86c70b9a10cc15883290dc61ac2386c299053a19f430d867f0da6156c1b186bf0e1a236c48c801f0db91bae0b586ea8e1b1c34470873b8e561ce66ce8d9f06de368a395ccdf06e60dd4766472582d235f473783731ce51c360b581690dba007c47b870b82de31ea36ec16b0dba1bae6c381a91b451b760b48d7c8da701d4218839d08da0ac235fc0030ab23c72337c5f701fd19ae46e801f125d17de03a85f70561194645188ab06a2229a323c0ed01d222a231cc923117a051448b462f9252224407488b28c5301d4158846d0729188643a818f10f1186e14f829d0cfe) (ReplayFast.packedGroup 6 0x14ca126cb7f049a015c56c831385b613c440f803e861f2ef45348b8d17822dc45dd8bb909160574143822505de1bb4206850509aa1f6c3c987bd056a0b0c15c8ac7176613c486a8c81009e2efc141c3a3078d08461088bbd14d22e345e08b7117762ee4245815d050e089417786ed081a141426a8fa90fb614cc3c987df0fc61ef47f282b90f96212436d861300322784559839b009e02241e383ed074a1a9a00cc22500323eca108c5f304220c4c141816f061e360c6c085910ff61e9c792430f81da0c3a1bbcd7f1cfa06c472d43139566013c141822b04990a0e0768b7e849b0a0415e816f03ee1dec3bc824d01da2fea126c15d0dda1e3c1778b9d17322e6c24584d5081a14143f14211850229745248a89150a2a0c11282ef057a05bc376824d13522acc1cd804f011207dc3ba8f8f0efa3e6c108854f1985093620682250502057c047805521120c4a111c281151e292c52f82ef0625019e03380fa83df0a1c05d41718dda0bbc3c641118dda3d42077c57b053e26e414e89bd136e18b42ab85f30bb2170c2e285d70bb615f42bf8345030a03bc24b852b02e22d6c58e8b2d16222d5c11182bd0fee2cdc149811082e30a7c4dc852b134218b43338171165203b451c4171882a1354126817116ba2c4c58f8b2f16a61bb41778505135505c626a841503de05c41a88b0f16aa2c6c59582bd04460a0c4da4171866e3bdc73d8ef91d42345c2c987fd1e9e3d740b841ef89fe14045aa417189aa0cdc20a89af0fbe05c43d68173057a07bc1bb8c2b1675093626a8337082a28c451d8a2d148228bc51f850504460af437682ef06a21e4c1268e7a8a57057451d8a3d147228fc19b83511a2903be14f89b9134218b434386811ffa0c7c13b86cf056226fc20a85c901de05640ae852b142228cc51e8a410a2e0cdc4cf8a3e8b931bb45ad8b3101da2902077c41509ea26842e489af009e04f43f280ed01de27ea2e4c4f513662d6c58e8b2d16220af411185c90f252686243848f1479172626a89a1166e142c3fb85c8937f13d44d98b4b16522c6451c8b49161a2cd45a8848702ba103c11182bd0fee1bb43c98b4d0a1626824dec57b137212842e1857d014d0a762bd862d0aae091c2e2857f053926de4db85c3167d26de2bd829f146e26e45a1848b02ba18b426a85d90b8a175c2ed89b6937318ac6f9462d853218b4341429f894a0a7c343429d853a075c7e081d0936f2c2c5a08b47162e2c9c51b8505081a1bb417789ab84460a0c4d549b58dda0bbc280879293672c5417582e71649093e20a848709aa093c3c949b1857a05bc5ef49af89aa121c3ef87c1030126b672d8e5f06de39724d5c2bd0f250c3e4d5830f13d526ae00e8019150d269e5ad818f17c1268e0d381a91b3126864d084d109aa2d624d0cb4f099e2d2a4cfc5010dda0bac3258d231f51096e14c862d04b5106617886d8825b1064096499d865e142c00883df0835266e24a849720f5263628a9084931710ac158481584a6302c0d4905d102925f615883291e5d0f2e1e582b092f70dbc63849699b2a0cd46bd909102d636640e9839903520dbc47049598ace418a494cc0318b63ddc4948f7492af143428880b092ab15cc2fb49298abe15642ab8beb1c0524962618f16923f012c1af48e7836e10ea464c449056122e603f8bf9010122ce211843101591ece1b787b3183522b6233810b01fd1c6638c833e904319f441082cd027911be25f846e915303fc201cabb0cc50fd620183f4814b109c05248a7981217c411e8f6c9143142c2654883810617547d58530904b27a441289f490e7151c7c6483d88e61e1621f843b09bf0d9c7e4850d09be350c15842a5856e2d9c3c282a4862708ac15e831285770b2415d445d8f221f4422e483b8a1a1084158483987c6179241bc3150642087a418c57b0ea920ae1b7881987d60d52406c43d087612cc23282b0814b02946fc48058c1e19a4806424b83d6092a3ebc02b04de198a011cd3300450276055809d01611f563e485548e030fac38047cd888210fc2548f2c8f931e9c3ce83570f6711547d1833c8f373e442a18f108f2b110409a47878b6e3b223c1c321064e096a37dc7a70f3a0d5437d833a8df31fac71087a30df10fbe26283ef087d1dae7d78b44833b11dc0ce8b68842711d4109474b86de2c8c3a543ef898a01341f74767819a02b2109c213087d0fbe1f7843c8ec70b3c278813b103e3eb23b0c247051e08523aac6df0bd51d0e25a8cd480cb103c032466d973e00742c68e2489f713ec17586430db230ec336412d89ba0b1c096427d803609f424780ba8e7308ec06b470f86061ba2385c5cd1f4a174237ac49505611bae17982148a9b2eb43c5854c8dcf154c60246d38a0a103c3f146c58b462eba35fc62b0d111abe2de855c8cff18ac342467d9ebe3ef233bc4e708520ac233ac2cd190d105e20b85f880cb13fc032466b82ba12443f1462f8ca6308a2a6c41f0a99188639a80ba88df11bc21f45f78bfe17a218dcadb0ad23f6418d8378890b1114158409d884e027206fc5730abe418201cc57d1f7d00ae149829f0c32037c03a829d05260a7c015887d035619ac01c41ab8942051621182b080730a64149802b122a0a7c0a2800302d20a7401f852e8057037c015814500ea15642ad829d05320a7c33e82b10816109c21184250072))))) (q (q (q (ReplayFast.packedGroup 6 0x18d414c81c105a20504121821505de0be4842829f0a1a10942ec855d02d601d415dd0a305610a7e4ac81c10282090c2b386c70c6a0a64168821505de0aec17b81c10282159c4ac82d10d8e18d414c8243042a0b0c14f42ef8d8e1b9435942c386060bd4359429f838205042b3895905a21b1c31a8299048608542ff86e50be215ec14f905101f9093639e8724828325640e085670d8e18d40a0824d05850bae11985fa85bb1ad428786b2849b0b4414c859d04990b0e2b386c70c6a050433d843b1a961b1c2b385cd0ab601d42d78429065e2634158429d82b2057c4dd428385e609d20a0c6c70ace17344ac863505322da43439051216632dc0a0418589fe167c0c2414192b2070416885670d8e18d414c8141050614fc2a383e6850707fc12c418582be12040c2425b89c2142c158422589420e520e0c1570ace1b1c2e7842b0c6a2564112908509c2096c33d85a30b320ac40e085110a16040212dc157044a421427089590d8e159c2e7842b0c6a0a6412d82830d0e0ac432c86570a220402141c5670d8e18d4141825a8283050412c42838ce6125c2bf909c84b708944ac86c70d660b242b3863505320932112c1570ace1b1c2e7842b0c6a256412d84e10a1e0ac424b8673044a15740b5909c84b7159c36385cf05323e0c16482f90c060852126c80f04b108962b386c70bae173a0e0c6c70382130428786b305923dea0e0c2990ace14dc8428f8305fe1b8415d8ffd04ea182c0e085ae84470ddc6d581a91b1108466488330841f130c1d841f787a615a47d0837883e7195468240838e820f8c78681ff207a0e2c1c780a7006a020c16990b883e30dbc37c41ef808e3f7a0edc20b0dfa3062054c1cb072202a20dac6c703e106b6000819f8ada12e20c7c8450fa61182081c4d50205061620e87da82df067c0e84103882a0cdc1e240ef8af640047bb816b03a102e60508cf2804b00940b480b901db0b5412d40b9804a05a40b5802b02e2171400185590ab603b405c8103092e127425284a110f621dc43a83650696220401f80ee820700ac03a86870562194c32a851d020102e60158075020602e434382b10caa1862077c16f049d02e624b802b02d602e408184970caa03fa076c02501da01d40c284a5100e0ac423d80ee830b00940768185005601d42ad861919a619cc158418581da00ac32d80ef1bf61a220b8c24703a103be315843a81db00ac0b58bd90d0e02e684e8682804b1abc2ab857b0c5a26e414e89bd01de180c2ec85c30b8a175c2ed857d0afe0d140c281b5004a057410880b901da2dcc5bc8b7716ea083c02780eb17e62ae2076c62d1372088c247828702ba05c437682ef01da2e045c184150a0a063c3c987df057e0adc3e08abd16f613c45f98c81009e0a0c5c2418f85de1bb426684d109b62e1455e8c810a622dec08a878915d6403c0488ab482e303b45c340b9842218b44dc8223017205bc4d6818f01da05c44dc89a7181a0a4c5ec868318261b441a8821505e62fc40ed8e6482e30af437682ef207e3e3c0fb81f301d2013c0ed8bf315aa2b4416782930dd502e600f848f050e05744dc862d01722f145ea8bcb082a1bb417781710c420f1a0b8c4cd09a2136c5e68acd19022fcc5db804f0572076c0d640b9803e123c143815d0c5a07bc396872f0e6a1ef40b88bc90302015c05c417182e20b0c15c80b903022f0c5648bb5081e0f1c2788c81099e2f1a0f7c01f091e07ba107c40f0dda14144d740b9809e2fcc5658acf15920bbc37684d5066e105428283c70fba1f7c3c9877f0f561f040f680b9078a0fac10742118c5a26e4111815d042208945ca8b93171e2e4437684150a0a26bc027805717e62afa112c48f050e05744dc816f057a03b45d18ba9174a1bb40748ac505b613c409e804f03ee1dec7c786d31f3613441728ba719022e5a111c22b044a08465b780ed16d5009614f8025045608945214025937218b414f802514c6295c5328a5f1486298424382810dda105419b84d50a0a26c411189af05d60b9402b8a5914b627fc1498332804b26e4316829f004a093c61b824d02de292c1088a4e849b29bc1268a6a849f0ddc392837506e239fa126c415066e0ddc111821102de29c453686ed0a0a26bc027805501b62692108ca4514aa293414086ed05de14141274025937218b414f8025148a292c5278a55149a0a0420a8487066e135437682ef0a0a088c4d78793009e0afc15b89fd0ec6291a012c9b90c5a0a7c0128a6f14e229ac53683370dda10542828211135e088e6588cd103523472108c05706262802012c29f05020af40b789ad031e088c1088a9914f22a4437682ef052600945c48f9b17b21f3c7c7824d152d088e0c7816f057a0a0414f8a8f151629d437682ef052600941118f9b17b21ebc7c78a8d049b019410581f28423121c14f8415066e13546588e7b196a084453d8a9505260d445ec8a9a84230bbc16e89b50f2614145498a7701ee287a0dac29d0aae15ec31685c5030a26f44dc85c30afe15f42ed85d70bb203bc14f86b90cce084400b830f0502122c1268a5d14922a1c5448a8515060af40b784d50a0a10340da8ca1004a14aa0dac2ef0dda0a7c0b887930eca11fc0da8ffd0a57063c539448b845608945b6424d853e18b44dc830f049a03b45fa424d853e18b44dc830f01da09321e3c6ed0a0a) (q (ReplayFast.packedGroup 6 0xc9c0b48231017e0304027801d040623da0bbc80b0eee056c0c7807b00560c7c2ad840b00ea05ac0b4822d02ee108421482c50bda3c2c04480bf0182013c028801703a6052409d8897003a228a032c8e500ca23820eac1130d69017e0ad805f206a260202fc15b031e0c1429c808f00f60c7c19385470ab6075402f82ef204a0ecc81a896485df23ec47c8bad0852162447b405f845a40d4015840b000605ac0b4855b12ca108421482c50bda25c44ae8f0b06a2022402f88ed045f0a6c01d81d283ab056c5af83bb206a15642d3898882ef1564832415b80f600ac126818f060a14e4047831f064e151c20585590ab6219c435886d0906056c42a90250766173443086a910d213dc26881771016105c2fe85f50622215c2c48f0b0bce0e7c04484d482ef00ac436824d081619ac426829105360f9c22f885282b721ac20585590ab6079411785d10bf2108421488010bda218c42f87c51e160224032408f8866140203dc18f060a05ac3458275011e181428085050c2a05dc68c80ff01120fdc067821507261b2417785870ab6102c2ac816b02d210a42d781cf002e056c03d81858ab2173a0adc4cd030a21ac427886f10c6217c379815b09ba075427f8481203906162a688af132625c44ae84dd03aa1bbc0c24177831e023c182860502d6156c2ac8177084210a42f685af0472052410f4177831e023c28283050c0a15642818177042a1b242e64177846e08fc0bb84230cf10bbe17784348a07140c04745058c0a151c2ac855b0d0a34843998393084608e42f645038ab218142e845018ab6109c15a80a10bd90a9617082a489e300f4087408f831e023c267cf911a310ad60b5855b084e08ec2f642898bda09a621085d0846741042e8408f8a8e1a1c0b5818f060a09d42ad8fc902d202241fb80cf03a2085415a8217040a177c050808f130623a44c088670b1609a2047c24d02d605a4267808f1276264443682890c9208cc134c2c10a9908ce0af823304f600142c6895f08520ed4278878f05c209a40b590910d1e3a5a278cfeb20690a260b582891d3a05a40d48e76851305ac0b484f0811f117c0478933051225c222fc85b10d619142c58eec811f102c047842908be24bc4ae82898c8a0a2222fc23106a2017a144c16b02d21402047c16b02d2023c498850312c9023e0af84ff0906102c34584d50a0a1aa414486451272023c49e428989063ffc22f84d90fa2264c40e82888a0b05ac0b489371312140e32285018b1613c67548e83034e1532267c24d08161a2c46e88ef11ca23b442984830c8a13fc0af84cf0852238c04788f109aa1aa447544d587da134461444cf91c20a9c1a88efe842f0fdc002855b015e10cc2f640cf87ee001410b80cf015d13364c08867130a2eb445588030b3e07521c9c6050ab205ac0b4855b0e6616ac1c981ce812305ac00281690472073c3b3821e811f1364379901d0d85023604688bb011e2142046c091011a215a260c02b02d605a426043fb886600ac001816b02d212e41fd8170898316940b844b9800610cc217803c85ff001405584270161063e0c7810102d60bfc07d8291091f1b7c13a448b8ab2108421285cc847708ec10f447b86e22382230c00302d605a48334419887e15dc19443e78ab2156c2d8842f0f610f1e0b58169078e06c40d98de4878f05ac0b48def034e37f21e2c9130c82243a1a5c9530c82253a0c7c18f02020d2c07d829105061adc7fc832901f63fe421d80030ab237b40db838b071f0f741a4434b831e03ec080829105061b1c35943238c82191449f4313932e192c49d42e58ab60d9425082e4861f10cc2f442e580ea156c7e4854b06cd0a0e0b58282849f05ac29e418f831e093c2ad865f00ea03ec252843f107610ec07d84a5005618ac40b86be84ff000c2ac834912d6258c4bf81c1866e07020c7c55b0cbe093c0158665031e1adc16785f1082230220c7c24f0d5a1a2c31f818f01f6156c32f866502d600142ad8abb006602b4453418f831e261c46a895312ee258c28182e306a212040a184610fa61d120c7c30f05ca063c13f88c285cb09fc465418f80060014240827f21c2231c1728351031e1b62127c55b0cbe199431f80750d161acc35882f301f61294127883b06ce0d2c1a08323061e0e3c1898961130a234c4ba848106a2063c20c438f912a22ac187865111461064240818e8683046c86f430f8a420c3a189c34b0ab601d4358865f0cca1acc17980fb094a093c41d83670c7e1a2c26e832306260c3e29285010a0a0c3c4ad43138ab6197c35986b10cca0bcc07d84a5049e01d441d836706461374163815b06961bb431f868b062610643c088428627232c463831311850c8e015855908520c8c26082ab210e0b241c78689044a0d0431e438f8ab2168c2e7434b8ab601d4358865f0cca1acc17980fb094a093c41d863f130e23544cc89770a060564377834b05560b3445a84dd0626258c2148328862712041a8840f06250d2e3778075107625dc260811b06460ac445a896308161374240835106272f8c3c8427f8aca0bc413f430f92da231c4bb84810d2d093e2ac855b0cbe00ac359866505e6093c2ea42ef87262aea14fc3f70561093e16583810b0104461158110849b1bcc3788990838305a40b5824f038206cc0d38ea2838305ac0b4824d1b55050636389590ace) (ReplayFast.packedGroup 6 0x1d42ac81690aa21ad41f082b107ca125c096c63504bd006e0b4812d0036097a096c3e70006015c02f851700ea156424982b100360e3c229401b80be145c00d81e500f5014623382b08037006c02b805f0a2e04b4028831904860554281846702bb01d41588421049904b602f851700f605a412f81d480f7017c03a85590d8e05040ab85cf0926262a028c05100ae000c01d805f02d605a42ad807b204a069418f86cd039e1acc35a812d0c5e13340c18628825b017c22f8141092e194c1f286790d0d014600d8057000600ec0ae82c100be145c0b581690ab61a2c43e8881109a21c4028887700f621ec13c82bf025a40940d2831f0d9a21fc0e7889105c221d437784d304623ed2096c221047e08dc1218875070e19b4446407b82d20b442b0820280a3213443880030076014403d887503060dfa03dc16b02d20a542b081ce80a321344388051045a0794440841d000600ec0ae887b095e060c43a807b1f2e0c5c18f802b02aa3ec4447808910fe1bc405f8709201101ee19082391f620f246e4401b80ae000c01d82c102d605a4096802b003e006c43e884d10e221ec13c82bf00f612bc0c188750982073c0e98239111a161c43c82e71ee101ee0018057025a007c02f8497007601ea00dc00300ae04b400f805f092e00ec00d807b845e1524363802b000600ec2ac855b0d1201ec2e281e10b5d01ee001803b02d223dc47a807b0a5d08be02f851700ea125c158802b00ae1564329822f0d0e19e430281e10b9d007e0b4825f0c623c4200dc02b000600ec00d8919113a216400f837e8037000c01d827d095e006c074884e84fb03a4451412d80ae000c01d868b04fa0c8c163852b052a04b444088a301d22462096c0570d1609f419182c7000600ec2958295025a223c45880e9124d04b61608057000600ec345827d06460b1c2958277052a05ac0b481d30b0e091c2ad831f204a075426c815d0de212342578521109a149443d822d054a21fc090888b09f6224c117812d0c3a2242290c01b109e03a442c44d990fa227c0748914895f05a46be8d9103d63552163c0030076238443a8853112e006c1bf82c711ad0dfe0288d54858f17142e388f111c61364163837f09a50c8e13e8057000600ec2ac855b0342060c2d883230a4214fc2c788a310be014c02884af0b8e23da29fc86d1162014c02889670b8e23f2290c057000600ec2ac855b034216c40c18da284fb015c001803b058215642ad85ab04fa060c36e427d82d6000c01d81690ab2156c2d581d311ba238443a8853054e23b45d6880b202e09f2191c16b02d20c8a126c1690ab2156c02f85cd0726174436690250f060f9c0c7808680af017c28b80750ab205a42ad831d092a0ac4217842900ae1c2c2f6405780be001403a8517092a0ac4214842f0006156403f85cd00ae000c002805f0a2e01d424a82b10852020421785590b9a013c290824d01e60574205831d060a1aa429f81550112152c2a78d49132222344b8854d12c9153e0ae886d109a218c430854d892213e426a454b90d235244c4453f860a05ac2ad8149208217b2114c229046a215a290c02b00be01d428b8495056210a4217839308ee308a279c39304bd0f9e1f384f2825b22440968870858303dc02f418f800615641c78e1a821b0ac424f80fe80bf017c03a82c1056204340c7843b1ff21274290453d9dba094c737453382d2097c444888f10f6220444888850c3a0d4476e452b8ab205ac0b4855b1f2e074c12385aa803f005c00f801b11b621641228f968a43300c290444b8ab6112c2f5452590e221dc028884c82bb057c0ae884c8a43106407f4503800a090411b80ae8897171412182a90d6510660b5909a8583063c288851d08961ac417b82cf029a0aaa086c4190582017c0c78075021a14060a682b088330b0418f805f031e01d47d8844b021a0ac2160c02b064e017c00180ff051a0a3c22f8419007e0b043a080db09bb1334267c18310a6186c43a42c18056156407f828f0ab610642d88003007e0d94146845f058213362ac855b0b6205a429786dd11b50b060b581690e560b04470441980be1062241c5590ab616c4001803f10ea238415388530036368a22fc5590d8e18da225c5110a3a1ada1f3c44b0c8e221a1cfcdd304a636fa191cd531a1e354202fc60100bd015e191853080ab015402b88f8872715648384323822a044c35b405f80be156c0c7816b0bd617a41fb830108424104337431388521742188c3110626260a188c323130e190c49a42ef85de26442c6895e85df162c2c7895c80bf1b7c02f42c5884219ba117c0050d521aac09441d5913223d40748876838308fc2e8405780aa015c44c408f90a6238446d8875003614ba02ac05500a2023a02ac84f00aa22920bbc8ed11ba237c46d86f32011056e0018559069a218442f81c110c9030608a81d4811f218402bc58500ae215203dc855003621da032c55b0fad017e300818f00be0224267405f80f600ac02f899102b60c7c193855b00ca23f4812804f1a91019603d802b00be26440ad818f060a023c032896702ee10a41628bad12be08bc5cf82a680cb01546a4405f80be056c03d818f060a023c2ac817700ca1734354843e80cb202c3bb88010f8a00ac205855b084210a416285ed1e160224060822f00ca23a2117c00302d605a411740c1863e))) (q (q (ReplayFast.packedGroup 6 0x109c2f640a18ab205ac0b4855b03a6078401585aa811b0a3c07c401d8036001404682050156017c00e84950006126401d85370ab2151c20d8497092605a42ad80a10b62133c099817b02b6171405c86350b8e17c41b183b501821b7c6b08d671aca35746b48d6d1ade0dbc0d485bb100905ee6cc820b1ad504ce02f801d09321254001803b0142133c2ac84970ab616c400d8005011a0814055816b1b1a357c060815b0173000c05e8075000a17142ee85c70d621acc640807e811b017c00e84950006126401d8497003615640b580050ab602e4050808d0b62133c0998d8c82b70bbc15340b980be007424a8003093200ec24b801b000a028404680b9026704cc0e782ef0bc202b410b40b9811a017c00e8499092a000c01d80a1099e156424b855b0b6205ec29b85470836124c05e804f03ca006c22a80051b5602e41108089015a100420285e11b5e36b40bc84b107760ef400f815a844308dc02f801d0932006c0b58f6d01f102e648480e110f1023602f801d092a156424b855b0006126401d80a10b62006c00283e9015a085c46c808d039e02e210bc16b0ab6410416186e50b8a17a20e7c903121e163c46c417b892a000c24c803b0a6e15642a3841b092e05a42ad80a102f616c426783e91b260d8c4b4417b892a000c24c803b092e15640b4855b014216c42678d990266268c6bd413391ca23642f082a6814305ac0b4855b1336074a00ec0bd03ca006c02f845500ea15640b580050ab604cc2e2801d017e0284102904106061ca417a83e9063a144c35b85750b5e12a422781a102f612c476c81771d5d05ee0b590911d2e05de2dd832a8143017c03a855b0bda17ac3aa831d056634842108392803b006c0b58169003a08fc0e8828f1981007609982d90b8a02f400d8075000605ac002855b003a02fc82085ed0bd602841598421027201fa05fc0ad080e0a7a00ec0bf0266171405e804f0036017c03a80030ab61a2c16f83170dca17ac2f486c70b960bd417d831d0a261a2435b803d0aea0bbc158840b086e056c13f823102ee211c3848feb01860bac00e895c82ef1a3436b88d10c8622fa05fc1330b8a02f4027801b02d605a414e885311da08d405f82370d8e172c47184171a923fac04490411e163db417a8f7f02ed02fe476841f046a006c45b868b11b2022c05f8721107e403c0bd86a911d613f4176417b8d1a23ca099c07504060ac43008203026602f209dc6b106821aca099c5590766173205ec01b00ea05ac002855b017a171c2e58203026604ec158848b015a17b41619040827704cc05e85cb02f6171c001805f093200ec24b816e826705a41208347039e04cc168813a82f7017c24a817a8407017c285863883ab0c9c08741cf817a172c03a8241085a069416e82b082f7017c03a8429065e18e4158416f8ab205ac0b4855b0b5605760e98483099e1b7209dc05f092612641f340bd8036001405e85c5048616040d28315063e0b4435985df027609242ee80b082771acc35a82dd00360014055805f00ea000c0b581690ab610dc0a0862f08ee09d430085ff056205bc24c84951c4e137205ec01b00be1564002855b0b9a0b648128319017a142c28a86b7055604945f284ec8183023446388630116241a05ec5590b9a0b6402f8075017a0ac424c8495027a093205ec1690726156c2ac85cd05b240943c1823f04420c6400d870b000a030405580750816151c05e90870276073c0bd81d504060574428886b10b2056417186f3042d057600d808d00be01d40af815d05c6022c44d88ff121a241c15f8281063a3dc42c6890282bb006c02f80750d16233c45e88c70de60c740ae82a501ea22fa10bc281056e3dbc2fc420391822174045890083ab05ac0b48ddb1ab6069c6ec417b916e214c46c88e311da236c46f889701160adc26d805302f5073e02f80750006156c01e831d0bd902f60b4855b0ab2173416c9025064e1c2c050844a81730f1c6b540a18036001435586a90255006e0ea801b00be02840e780b91a3202f20e7c4c7039d075600d805f0a2e01d42138050839f000c03a805f0a2e006c05081cf084e03541588469204e102206ac2b1093203520e7c0a10036017c160851700ea073c219839b115a0ac20e7c1cf060a006c05080cf0ab617b20e7c01b01421adc17b80cf0179035606b80d5048a0df2067c16b0475028602f8467014103060b482d9068d02f62ad85f08143006c050805f0a2e01d410b82b08037017c079801a803f02f480d872312ba25e44b287bd0301006e00d801f019e0b4c03a81690272097c31980c0819f007c0b4814104bd015e00180050b8a170c040401f819e3c4400f805700be145c043818f0d8e007a0aac2c50869033e00d8531003f006c02b80030076017c28b80750ab205ac0b480c1003e124c15881550c6e00ac0ea86b31a32194c0678687039e19e20eac07504d90556060805f092601d40018559026e09b422986b5133a0d2200fc0030076017c03a855902d605a431e813904da0c8418f86b3039e18bc26e401b80ae000c01d805f0a2e001400d807f00fa007c0aa83e700be01d42ac855b09260ac41ef842b1c3618dc21b802b0d62078432985af0d0d05560028003003601f42e5807e803f0014001801b00fa01fc2e5805f0a2e055400f812d09260eca096c55902d204b20aac05f0a2e) (ReplayFast.packedGroup 6 0xfc40f042f780363e7a0dec1bd02010bc6273848481b700347de406d8562125c6fd4027848a10b4036802701b50bbe214839485db124c46442eb80224012173c56d20a6138c80f425b82d205ac0e9414584b61124107814506910b8e17c908684b70f441e5420187ae0f3412d820085bf142c28983b085bb0f741c5800d0b690b461b48740858f11340a042c58ad20e344be83dd0a510b0e30787e90fce302c160c44100b50ad65b484770f99088e1118377056a06cc75142bf8dd2087c2f8403987f200e20f0c4bb03c10af61eb83cd05610ade221882c856b069c1bb42af9d5a382c1058e92855706c42ca42a79b22358c1058d86854b082c29d421383d63d3c59e41878016061a0c9c19309360ac20c8c1910aae40046df41918426064214fc7e11e760dd40d98bf71a7d0a0633482810b2d0a760d98d3e84fb06a41058758849b05ec5b08c168323159c6e981911baa09f41268dcd06de1f24409906a851306cc1b98c41182d06460ce819085031fec3fc879d10361dac19e4191849a370c13e85670352374c6e6836f03221d3c3cc8173067a187c62087b284ff18442dc87e883233c3c0c882050fe21e8c2ab836f06aa2e2c2ca427d8ad2372a13cc44117d109de3d487b284db01341af426b993a407c22a84a9161109a600d8f7684b324a436f8c0908ca38643008328849b157c6e842498aae1d4c3b88cd91082092a121c0092009090624c825a8287141c0a1423d89fe0d44240845c84431c7c11d83e9044108ee2af86fe846f0f6c09342318cd2183c157422f9f320edc1eb82b0845b0ffc158422187760e9a10ec3d5024d08661fe82b0842f16e42dd8efa84070a842548f3883c312cc15841d9803615f432741cf9e5231c20c2c37303621fc45fe417b836605ca062c4230189020e41c8082829f14e40a74019882600620b7c5731335055624e867e828f127435f413b8ad23d1209cc01303b1027e211809e826715cc83d412d8a1a42f2088c4e11075036624d8676814b15e465940858afe086201ac431006a41b203dc20b07d606447bc83a680470dcc0d88023182d017e24b82b080530c0417d80f8803b096431d401b8036017c00e850b1319007600d801d00f5006e00e805f00ea15642ad8085028e00a400d851501b20ac41238288803700a40a380850036017c2ad80a50be2144c0c24029828e021400d823900520364052812d030903660a380850036017c03a85150dca1b7c0884029810a08e40a3801b00be01d406c8139027600a428a86e502230444158402980be021411c807501b204e409d81cf028e006c2ad868b014a061464082a9026613d4289820301a602242e180288277051c04286df014a0aa4015828f02dd03660a38085003a0c7c0aa813b0dbe03620a3c05f0932006c07c8147010a017c2d9831902f504ee18a813a81b301d400180050ab60ac406c8607064208e412285ed0842020409e41cf8056308a0c2c075000a156c15881cf030a04ce0b58132839f0fdc18780be82670bd42d4412d80be156c2898155026604b20bdc16b02d2156c147899b03a1051e02f84971c0d0296052807502f60ac2088c5b3198203660b581690a0a0742042c16904be0212014c029118a25ac135868c810b007400d805f00ea05ac2ad868b010a0c7406c853909ea142c28a8203014a055406985f105ea08f42fb85c3042a087c0128277011200a4088891a805300a40e781470e8e1d243e588490db625dc1f6898e8053231c46684d107da0e8c01487c6839f056418582f105d225dc4cb898f127e103426a82910922224a088c8c511f225ac4718159057a0bc408840d980be021424a8075003a1564158842901b1034e28985150bd1021602f807501a612640428315063e0554158810f031f000c01e84b9019a0ad20c2c5eb084a17c2042c0d300be126403a84710562063c00e801b00ea10f4788813902f61aa42458185086610ac2ef808482f700742ac855b0c0209a42f4416f8ab60ce2096c01b00be0014285812c82670bd42f840d38266034a0aac203059e029209dc2db027504ce02f855b02660c5437282fb05e617ac2f886b7084a0f9407a83e71e223fc2062c42708420312099c05f17d601d4001855901ea00fc099849308a60d2423882b1085a10ac0b7413380be03d403a816b07ce3c44298813902760c7c247412d8612029206cc42f0ba1034e00d80f8818b10940aa40bd85aa173a05cc49508620ac2052c05f0a16425a042c003000a021405880c100aa36d2046c49901f101ce27682b0803b006c02f8075000a02f400e824100de01cc18e849508620ac4285851504061adc09282d905563dec17a80b101b200cc07c4073803602e400180a5007e01cc0468460817302f400e80a501a6031402f80750ab6126415885130406085c2e285ec80e702f400e80a501a6000c03985590692017c03a855b017216ac24b82b104061b1c22984ec817302f400e80a50ab6017c06980750b8a080c4cd82b0814b02e400e80a5042e087405e80c900de017c03a81330b8a177c10183810d620ac401583e5093204b41f34133817a0074064806f00e6017c03a81690ab62fb428a82b10926126427983e68173007405c80bd003a01bc039801b00be01d4002816905fe02c428982b10926125c24c83e7025a097c2e28392817309042ad839b01b2)) (q (ReplayFast.packedGroup 6 0x4b6238810081d7127c18340d582d63082060c46b04e902b623b870e805317c40b5855b00520f62051c0fb0cba03e2029c075000a156c05681470182081402980a3076a17b42f8842b0a1e0d0415840a380a6051c056801b000a1434096834105fd014e056807501d608b47fc80eb02a6028c03a80d5028e006c05680eb045a04b4001830b026e05a421d844704be0bc46dc891b113a014c42c415381aa03ea075c0d5028e030410280eb015a00140d183b481d700144ab40d98ab2156c2d5800302d605a401d815c8183036400280ad01820ed4100846701b1030600d82610182051c06c80750a1610dc4a385590006016c22a8901015a05ac1f4812d0bce0c741f8894312a62504158830f066e118c24b8e931d9a3b54419894e81b3051c056807501b203ac28683f1022f37ec15840eb828e03640568005076a03ac250842903c103ae060801b04c225144a4814701b20b94149894081b3006c13080c1129224040a380ad0ab200142ad894f01d6143c2f385df076a0d9c4a2894d087603644a085ab06a2162476d40eb8036098406089490ab6197c1a58e508183051c05680050ab6030406a80eb076a068c288811702a6197c2a04153800a02b41da81a30a6e14e42ad83670672054c0c985c30ab60d9c00d826102de05520c9c5a30d3d05be724816f0d220d1c4c2416f930e0d444b141538ab617a208bc55b01d603042f840eb81aa03040a38339003601d42ac850d025a10ec07589130d22244408b849d0c560ac421290ac822f035448580c10ab6197c1e28e5081d7006c0a3812d0ab2000c056850d00ea10ec0c983491c8e156c26f8e4902d20fc4158849d088e03ac12f82f11c9a0dbc48c40d5828e02b403a850b01aa0fc402840eb8ab2156c2f085aa81ab156c0a38005015a0ed419783631c920eec2ac8003086e016c72384550e9602b406a8075028e142c158816f1c99035600283cd076903060a380ad0036000c2ac80050a1e054c21b805b1c8e074c1da80c10e1e119415e40c1828e01d400d850f0ab2000c0a9843700b6391c0e98005015a0ed4142811712123774060842d01aa01c4120889b01d621e20e9c075003610dc09685e7063a241448483371205054e0a3850f015a00140d183b502a603ec7fc82fe8327001421181928347051c21d80ad075a036415e855b028e10ec26f8e4902d2111c12f82f11241051e0a380ac82a7100468c4147800a0772056c01b015a051c0a984ef1c9210f4249807507e9054e00d80750a1a132a0a3ce4b015a01d400d84ef063a15640018513099610f424982b108420d242128427088211541f48339047a09840a383590f4a1dbc3db8e3f1c8e339c1d38135044a0f0c42e894d1ece406a056c2ed067208f400d82610ab602b40d1843d02a60df40a381d3128a252c1d18e49128611b406c836283a710fc21e849300ea156c72481d308da0e0c1b141d3887e10f42498441067201d40b581690ab63924726846d06c606a41588369070a40440e986a311d50df678b8ed882a702b421e8441087e1154176815306ef04d47264153815a10fc21e8493088211541768339003601d40028153044a25bc72583eb06ee1844309869d131e0a1428a82b11bba393c728860511661b021bbc0ad05da10fc22a843d0882054c1128e4b067208f4220801b0ab63cb41dd901106d217fc39490af12aa034c36086e8844b0ce411e86a30aaa20b43d383590746392a0a9c0ad087a11041768339047a006c13089451296054c112423d8b7216dc7584225828e13e419c87ef1e3220b4808882f0ede10341d184d106da1a9467f8eb10f223d9c3df4153803609844a5843d088210fc22a83390006001434d869312a62544142865d0a2a021c870892d08160ba45f4836d1c96056427c83eb0956323c393414782d638c2056c01b00ea12a4265850f0a22142c23684ed1c9611041768339003609842db80ad130e252434e8e49209a255472640ad867216dc22084f50a720bb4056801b04c2000c002855b02a618fc32f802b12aa051c1128155068e1bbc11e90e1128205641a8848108b61f4c6a28f2c868f2584149c3511c9108f619c8e490d2a0d1a0aac94512ee1a444ba415388820ce400d826102a608f44a289770d22192c3208975126625cc1498154847b0ce430985b705da0d1c67c8cfd1e6e40441de83c104790d1e1a8901085db391c056ce4b015a0ce4001855902d2016c222844d04be0ddc0d1843f023a0d1c491891d0d420e8c495891b0a2a0f741764377803601d426585110a1606f2178c11d034502b60d180ad1c960ce4001855902d2016c80f843f04be0d1c08e8923123a1a841d1892b1236145416e82f0868f006c1308917023b094c72740ad8346006c03a80030ab2132c28785110a16016c2368c9d0882392472583390b6e05a412f801b04c202b4727861104a61fa449587e7023902b60b4825f000a25144a4891707d60d446f88941015a00cc07d43419ff2119c03343398036394a195c3731eaa14ea193c57f02d6193a191c1eb03b50c6e0ff823a861f203425d843c8617011c45c421987620fc410c4163884a10bc0b143098ada113464e831d068904ee2b4813b1fb20c242e8422d87e608b2184c2d9208505462388151036d0c16008804706350c062598cd485bf11240f082b105be10fa17fc3b5076e) (ReplayFast.packedGroup 6 0x15640b581690c6e14cc00c8837019e104481c803b099e056c29780648033007c2ad8063004a03dc1b3801d0ab218dc2998053029a01d4158847f0292000c0b485ed00da00fc02b839b050e060c05d852f0e62247447f88590e120062036c01f0ab6018c01280f706ce00742ac86370a6600a4137863f00ea014c0a682b108fe052417e800302d605a409b8761048e05c400b803b0b0e035c09780650a7a03a43284065803e248448e892712320a2c2078fe08053014c0128149003e006c2ad802880c7009400f8053003601d42ad814d029203fc158846b00533d64014402580a6006c0028051024a04ac166802480a301d407d850b00a1015e0b4825f003e156c1b388db0e1a14f202ac50b0de9009615682f301f1007603a801d00de015c15880810936156c6a1808700361ba4012800500da014c039812300fe018c032814900e2110400f801b00ea000c2ac816b000a05a42ad86d506420b6441b81330bda118407785c3073611f402a84cf1aa635446ac852f0dee355a040c01d00de015c00d8b690dd101fe2ad849901e2198a039c02500ea007403780570562006c03986e880c7009400e806f00ae01d4158801b0dd201fc029855902d605a42bb84651ff201c425386d500c61114190831f026603bc230814908a2088c047407f80da014c00d8075000a048c039c2db0daa01c62bb84651ff2111c25340578a3a143c02b406f80e201d4037851700a101c621d807100de014c03a807f029a0432038c06f003a0094029801b00ea01cc18f80710daa053422382b080ff145c043407382d6156c13a80f70cbd01c600d80750ab20c7c146863b0da901be00e806d004a014c00d80750ab205ac002812305b61b5403882b100de021c31d8073051a0302039c08d00df156c0374071803a015c012855b0a1601be32f80d5020101b600d80e480af014c00d8005024a04ac16d82ac803b014c03a800500ae01b400e82b101f6142c09582f30c3100760368057003a124c07d401d80ea006c18a86d5062e00942ac8169003901b60a5805280af014c0a5807500360c5436a802500a6001402b82b100da12fc095406d85e604b202bc559093e03ac31d402580da18ac03a8025094201ca012c07500da18ac01284a500e5009603a807f00da00ac04090d5004a022c33d82b100ae01c4037823a80af156c001855902d600ec02b85af1f2e0c6413a861881170094036802b02d61a1c5ec909c804b01b400f80750ce619c4158802509d102060b480ed018601b203fc06d00a601d40b5800505b60b3c09181290a220aea036c053003601d400286d505b60b3c09181290a2201b200fc053003601d40b5855b01ea00ac03f801f010205bc04580c50562125c050854501f603fc36a88370832195481880250bd50316062807f003e020407a8169011603b400d807505b21b54061c62b07cd028685280f48117122c040816f01ea01d41588497022d020604080750186144c07a84970562108421285590115020603f801f000601d4061851301ea125c15884270076108421285590056014c002855b027a020405085af0d0e196c07c814b0701030e03f801f00a603ec08a843e80ff03d403a831d028e06aa00fc0f5094a014c00d80750006156400281530a2603cc15884250842109c00f807f0246122c2e882cf02b9007e03a80f5094a054c28982b1084210942ac801f01170b5c2e8401f80ea04f42ac807501ea12940a985130562109421085d103ca055402980f3000a046c09584a9084e102c001852700560fa40b58169009e07ec0878017007a07442c3801f10be21944358861090e060419b8103040a05dc756401f82be007c2f3808b046a17ec3c580c2811725e44ca895d119e25943768509135d007e00f8181119e022c486411b80ea03d425281530a260ac421280f300a6006c2ad82cd02360ab423c82f90bd5054e07a84a500ea068c1588147828e054c166816e8347055421d4181845217ec40587770f86030c42f8865030221820b7c053000a0534286812482ab108421280f500361564245862b2159054e029801b029a051c08082f3055904de147852a81eb03d423380f502a6014c2ad8365026e151454f8872826f3fe407ac15300a6006c03a80030ab2156c07a814b029a0ac42128421084e0d2406c80f301e20d940308663062204dc14d85590ab6054c03a805301ea053415884250b56109c06c800308420d24079836501e2198c0a5801b00c20c4409b816b02d207442ac81c0826f15642ad85ab000605ac0b4815b007a3a0c7548efd1dfe36cc0d3847a81eb054c029801b00ea156400280f5063e04dc0a3812b0562109421380d905220a5c08084370c761b5424540f582a6014c03a80030ab200142ad80f5028e048c1588425084e16ac0aa803d021e03620aac15300ea05ac0b4852b03a211841908489027903d60a9801b00ea15640b581690ab6055428982b1084a108421385ab01ea03e40b781d103270c6419082ac82df000c278415d834a0c6415640f58ab2156c2d5801b000603d4179803b055a096c16682cb0cea056c26780551ab1055600d80750ab604041798283055a197c167848b0565054e02980750ab60c74211857705660ac432f814d049e051a081c103066e0dea08bc075197a045a0a3c053000a143428d812a826f006c18b831f0559)))) (q (q (q (ReplayFast.packedGroup 6 0xf0c64141bd8ad209a2050c1a1014106962b4834483473b8c7db8eb0833b16ec0f58c1e83270dcc0c7c1b11f85060e48f826d0306130c21f843d0926391c22483d30431060e13681830302130c21f843d019605dc1af845508820fa4000813506b22a743d287a906d21c6c7ae818f0102377a0c7c20b0372025c0d080b3007a35d20c1c181098610fc21e8455088204d40408e42830309b44928e4882ef32dc107846708e20af203bc0eb00ee04320b8c0391c91057e0f581a718ce06e20adcd2f0f4104a61e984c88233139401040d386be32dc3cb8445000211c40a240cb996e1e5c22a84411821030e261820f0432178c065408d83d60d6a03ac2bd0b7e034a038c0750af601d4038818281170dbc08c40719c9601c40458e4b02b601c40948e2b02be023480580c2811b391c805808c82bf15f403a40c38182030a046ce511c9202341b787990fd60cec1d28d1e8253056c726407182b601d47258e2b02e239340bb818100e2160c718407182e239340388e3f0b7615543dc87a70fd21f9c79d816f1c8e057c72783970251060671f857b00e216ec0d4816f04fa06020bbce4b00ea38ac0ad81711c9a38fc0bb857b031e01c6038815f8c2a057c723418f8b7606a43a6827d1c8e37740728db882e305c40c1c57f1c6105c60b88e3f1c9a15ec1b7834f030601c4728808d0f322d940a041838b760dbc08c83eb035205bc0c0c74d00e505de2bf857d1c6905c62be8e488253155c0b8800d00b62044220812902ee03cc7f98dba82ef3fcc6f041718aae35dc6bc8d4f04a60044161416f8b7615543d387e90fc21c440d9837300421d3440c85c082d738ec3078e3882d305042208ad282c311144be415f858e393a0aec7430589056e2b9807482ab0dc408c415387c60c920a3cfc50ba504f62ff85ce80e301c47284075815a01d2090c3b30ba101d6090805300e904de3d18bd2825b3494673412182423942094cdbd01e6378a018c1b30ea61fec018817a8243391c0408e4b00560484091c5bb1c7d048600c80710fd61e8c3f48e2b00fe3934727829f1c9220ac039411b87d62f4a048c1a1012101d603a8e3082330d5454e87a508821edc622843c80eb02b403a4117835a036e006800680eb01d472340d79c9e1844729407581ae01d471580db107a392c04580191c9239340d4836f0f921d4c3fd85551e86165c30b8e4e81b701d42af80f48007000c06d411580060baa089c0031041043e0018928821b000c33e410b8006158a084c00302c1040e0018f6081ff000c79140fb8006405207cc00318b503d60018f7681e7000c64a40f180062f5a077c0030e6d03b6001883481d7000c7de40e980063f1a072c0030ee5036600186df1252031422a846507d212c406782051061035e03a80d5800611dc49440cf8b7a109419486b0818b000c12c40c38fe63d3c7268c071c9d03062268c9d203e0b9c45040bb81be0734099407580ea02b600185690ab9028e38f8519206102860f2809181be408c11d4073800601ca047c3c3056d02363f88e4d1c9206a4824408b8b6e16ec72240818006352a03fc3c31e4d01d6728802b1c8e392c03180191c7e01c42dd87eb0fd21e8c7948e490f66393202fc3bb00bd01ce6ee8d75192a36e2032c1a100c901c63078e4e80df069c4fb406d88820502032c36901bd018e0018f7c80c31fcc3f490111e9e1f842208e1f02e5017e0f2823a80af037c08c85ac80a7000c2c1819d0ab901467eb8afa807f0a24425824c8077000c2ae4033a08e2b7c29d40318c2e165a015c4750f0900a6001873e804b09cc841401f888e0c3a00ec4b52185006e00182428033000c32740078006001a002cf3b04fd000e00c8601003e014c2ac816b0ab617a42f68303000a000c0a482328007007c00d80190a72156c2f48003085210b401480ff03e60362002c0030036028a001c019003e000c2ad801d004a04240028429085610b401e85e90bda0c0c0484005803a0094084802b000a006401888b30066007c029801b000605ac002855b0bd217b441b8303055a410409581231f563532018c01f0032156c21a80310bd217b4181818e805700640b58169005500960128601003100960128029803214e400f801b0ab617a405685ec804b007400c85470379007600c8547003a075400e855b01e603c42018053029200a200ec55b01e6014c0a580f1029200743328025005100ae25c860902e100962ad8019003e18342f4401d803e156c00c8539003615640b5806107f617b410f904104720c4c0c7401980a601d400c802500560074080810b0a01007600f801d003200ac012805300ea042c07882b1097e147a00ec019052200ac0298075000a042c07882b10a1e04ac092801d066500ae012801900a601d4015849f056205340de402b804a10ea014c01f00a6006c0b5855b029a052c15f402580ea006424c84710561007600d81928033007400c8075004a0ac424b849d01f6014c00d8113024216841f34025803a006401580250506186200ec053000a007409580750a02007400c8497087d007600c807500a21444158849d003900962378052803b014c03a843d097e017c21d401980c6009407b843b004a014c0a68075056205a424d8019088e097a00cc063005209bc31f807500a600940a682b108fe007c2ad80f706ce052417e801d0006) (ReplayFast.packedGroup 6 0x3cb41678534830300ac757817b1b9a0c9c7708edd000b00141cb4035806a220a0bdc31100c600ac1948ecd015e3b6c0c08ed90b7609c47c281d11dbe183c12687e882d307ac1e1830c81ef09b47244057838a015c84140d18022067a057c02b1d5d02962dd8583029e084c22087bb057e10f204ac43f04f210f2030cfcf004f009c01580951cde3abc76f85bb17b609c40d08061002e08a43a6860f1f090186138802b012a3b7c6cf8f850c1e009c01580951d5e16ec03080631db5025604a80270742086c05280d0813b37543078dd2812b05ec04a8eb70c1e3f2c138409582f6154c0cd80270056086c2bf8ce517b609c40d081690652018c68682470bda0fa404a81910086027407b843f095202bc1d5409599b21d3c3d18095041236720b4ce770c1e0c9c73a40af82d21ed430787a3015d05a60158ce70f6a1e8c1048da503c605a46ce42098e560d520bdc17b04123adc10d8ce517b609c419480a504ca06847568eb306de0a047e5420982f603cc01385bb04362f6c13880a5034208243a68190841316ec3f487e10afe39dc7398327015a39d46f58e6c82f705ec75b8d9119ca2f6c138826503420ca475683711f9602041408eb282f7009c0bd802717b606842dd87f31e9e05cc1938081057605bc104417b9cc635f42dd857f05ce02b47364061805639bc3f98f4f036605ec3a68dcd198e094c29e8ecd1f0a0182194c57f0159066e0cd80270742034606880708337339410d80a2824b0dc467a40d197b6086c02480eb033605245904027804e01c41948063098e012410d857f19ca05240cd8e1d01a20492194c027062639c45ed80c71d6206843a68dcf00563b640798cc71b420b9c76743219b9e07ac59c874c84e315fc01d410d9f223c442638149046611c4233810d04e10c761b883159f2209e47884313853e3b9a122cfd719d107063d38030812b084c1e18094829f084c0e04027804e41fa063c26105a23ac2055c50d029d027668680ab018e02720cdcbdb0afe086c0248d0d048a2ffa013c57f0096100410d8027024d02be6d38bd31da9009e0578027033504ae2b581fd0ba10496095833302490c460158e6e836f03cc23b81b716d10c1e1b88306861f131481942e786e21f52089c3c31c4100be07d802f02250946223825080c715e40314015802a03aa0f6c1ed189909e622a8278845b13148134131898a38aa017c4c5005e3d7a089c4c500ef044c21e402f80ee04c454f802f08ce08b204ec09d033509ce30782e6822310b4088834284b3160c1398477115105161e9856918021e5c12c80010a720512184c3d3035a0c0418441e1996e150c3cb41dd9cf216e4731401f808e0f3c0ee801f03c10c261848ada85db0dbc1768c2686170dcc3af43078df61552181ce7105fb0fbc71542f387d200ba178c00d07a60b7412c84d68423184c10882ed9f5e4042175c04b045a0af41da42e7830a1faa172c4410f2d0b6e76185b91e050b667fb81b7829206da16bc71f0e1e2552168c5bb0b723ba2166c5bb0b723c12149c2931d810b161488e6685871e1c76142bf89520ea20e3c1c7030d0aee6be85231b490ade3078eb48567183c6d242ab8c1e384a150cf911c950a7e3098ee8848316e4120429b8c1e39d214bc5bb0b6e3af2149c5b71d8d0a462dd85b71cd50a3e2db8eca851b3bbc3088eea85173ad43088eb8851339d43088e7880c306cc1ba8060850f3b54142c6131dad019e2518066850731940d085f31fd909d62dd85b71d21074e0e98ed482ff01fc0bf426f80fe36d2130c5bb0b6e3ae212fc5bb1b35096e12d86110c1e3bd212dcef10c263bca0a2c4450289096622282de8187030c3cb424f889a0b9a09dc3d30275093612986268137125404d404182da0102121c4b72185090610987f2823306c41ba853b02320aaa11ecdcb01e63672062c0c501e908d60c28da0808301040c1806b00e108ce26381131e2108a66e680f31b3d0806300843883c737440798da283b301b477241cd83521d320d1c2691da90436072811280d73e447888493098e01240a480eb021a044c098806b017d044e08684eb0225067610085ac82cb373c1cb8ee482af16ec03f40d9889a3c42043c2691b4d0106040818300e201047088f1108823e4422a84c7035237fc33080871c26055c70a847301ea036470641578352183c402874d06d236d478b80ef0e823dac706408783b20b1c70681351c1501060d18081030601c40ce80870af602b40ab820b0b7601043ad876f03c60a842638f3882af05940e64087835208a410585bb06b601040f2875d0eae1d6c3d387b91e761dbc0f182a102ae131c7c88f110d6e1ad422a86e3010e1ffc2918edd0afa02b470d42299d6e3c442208229102a3ad2114c1d9058e07320abcf831e62055a0cecf9108aa131c23b8eb30b76082c77682291dd6183c60e819d1b4603bc6e8422983b21b1c00c90851db6175c60283bb0871073675681cd1d5d068e040818300e2383c77181a31d621d7404687a71b9e3e4422a84751db2306c1ab82d11d9d089629681748447157c17b420d87d617fc2b9855f041616ec7f4876d0f6a077c02f83a6840318c40a041fba072015a0b0c00d0ad20b743a1816100b507ce75a85970cd23ada0eac5bb03c5074e3078ed283a309a423b8b69041a300a0e6c3eb1a3d00ae2be802a8383)) (q (ReplayFast.packedGroup 6 0x70c1898d0319fe392c5b484770882111c19e81bf0f3e008470741d986e202540c2c4c501ea402a092c55320b20b0c1478eb080cb04946aa812500ca06140e28da10b760f0c71082f71b4507161368d74830b3644092c37100ca0d3c092818505ce16ec17b82691dc6080c77381b10f323c4c0ec833c830b09b465b879708aa110409a82f71c99049603281c5024a0bdc13487991d66061475b41c584da38fa032c065038a35540428da107863884104417d84fe110c0be41c580ca031c1734065838a0b1403285b91b5101960e28d75031a013401782a703e201946d141c5858a071409b85b91ca5071616281c5060e000402582cd95ba3772162cd91058704dc71f42bf87d6055214bced70c223b4a0c5c5550f721e74083818a824b36446e481251d61085e12d821b051e070a0a6c297042e3aea07ec471029a03f215dcd9f00663b6a15ccda50c2236a20fdc1fb1d5d05660ac853a85670acc6d342ab8116374214ec29d0c1e0bdc775429d85ee3bb214dc3c306de1d2c6928f2a85231e743dc8106851f0f0c15a428195ba377a0f1c3eb0655062e1768ee28313078c708410787863c7c08341438312050c0c54279878606420ebc2691dbd04e62b883e303fe40f467785d10272075a117c22f1d6107b67ae870303da06e213bc3e3063509c63f587a30e020d5c70883731ac5056e05a815b1031057e6d0815f1b9d097e0d3832284b303bc725424d81d635d2124cdff1f023ac2120c205104908d67ae81b8845f2b74707422b95ba3832113c3dd071216d2109c0eb1c95080e76c8ee7046a3b8a0fdc0391d6107b660a8c18835f15c40d741d58ae240b20d7c18b1a36050e0f281a103b504462a38110814f029c16d409780c20012013c0270009015e02b8de8812719a431280e70c45008605a820b0e2a1c747ae87030042025c0498c2f183208ac0d782e903da050a0d5c3eb1e6904ee1fe85ff0abe16b406f84a103560af482d822e80cb15543ac80650df5015e01580571cdd0096015800d0049015e17e8056821f0f4c2ff90af0276000426b405780ae043c2bd80ac821f0c0c08782c71cc616ec73b814f1ce9043e018810e82b33d74029405780ae398a087d04f0e01033e2db870080af00140158e6f02b203d42bd8057021e1b7c062845508ca0fa406783590bd61e94102876f060616ec584820303a9015e0ac80f90512015c1814159805605647374195853639da0acc159010206542dd8302832b3964181870107d6082c73b8e6d1ce6183c1b78e75160e0504324879482b30c0c0ac820d1cb105662dd83eb209e00ac4f98bef1e321fcc2aa8f3509ee134438d876f1eba1e9c40c89ad082a12041058759183e3d9c0ca809904f608ac15c82e102b232bc3c941819c02358401f8e0482ff0fac045414f8c1e1c02052c40905ad028e166828f1d89021604285b704bd02166d885b91b2d018e0fd80a2800b02140028de9029e39c41f580a502fe022c031417f8b76398a0a7c005010a02940bf8327029e0a240c081dd810239ca0c0c1f1009a38aa0bfc005010a02940ee814f898610fc3cb8455088204d4031c0631ce5029600283291cd9014e3cf827680630a4416285b91d01009616e8030800b014c01280a51c2e00141948e0b029e383c2db904b00e2422c137414f87de3772052c053065200947058005010a38540528e0f0cc215fc01d8fd30032183c0bf40a59c1637fc2bf8797003611046da81eb01020064708836f1be212f2012c329000a0214120908b07de053c0c0857f064e0094063821304b6086c14580a50385084e10983eb044e349c6e84181810a0014194824107de053c76b8ecf0b6e0c9c0c0414fa116018c1938f911e22115422082490afe00ec0c881351d663b8c2dd814e84933b4c6e58ead1d9e16ec38087ff0c1e1e9c76a82491a75090603880850afe00141938081049a006c1298e3f1b72394c06b824084a71e5c65b844108aa0dda126c3291c8d015e2dd8700804b009402b42478556385210dcdd30c22375a109cf190ede0c8475841b39be205d2053c3a10b760b0a018c37903ee0f4c16f80a6800b001404280311ac606cc1948f6b1c160c5470b85b7064e384c82b805083eb00441f190af09ad06ce018800507de383a018c005010a0ca401883eb036607d4109826102a9084e19383eb1b5236942db86111a4e08260408da283eb0d3c7c88f1100c61154220873b17cd06ce19383eb1b3a3b4c0d98ed70b6e184418581c181023b420d9c34f1f223ab403184551da21cac1a981c102dd060676986110e0100c61948085000a0c9c0c081f506e204dc772820901ea3d040d987c90ea61fec0188bf70b2a0b9c54e85f307d230240634209864e04dc7728ee70c1e08240638050841309c47888f4108820a720fac3ef1d9d06061f78da0826f060409b87d883a33bbc2dc8eb2838b013418341c39dca1844774419b83d6373a09bc3e9026d06062628f4703e904de09b8798800b0c9c00241158ada09c2002c08500e235d471f80051c8e032c72980d70301001672780711c7e05147298115000a36e20c0c5b905cd05ee7c182e3210904be07a8dd481db1ee41984085862205ec0158ee11d5e16e472481812116367c12c8edf045a3b64193808501da3b340228edd08860a7476d81c3190a085409783810abe08ec2ff83bb0b9e) (ReplayFast.packedGroup 6 0x18e02280630042002c56e80fb02063772031c0f504b6078404740598206391a022c0451d62011475a80bd1d5a110c02c802b1d5e018c6ff83eb153a278c1b78d9120e63aca031c04500563abc75a80bd1d5a016400780431e1a40f40ff81a1052a0974169809d00fa36440598afb06e2332201ac0630ae2003c81e81ff07c600d43a0406383fe054c031404580b2020c06e81ff1e1a3e2c81e829504ba0b4c0078e4b008a03bc23e40dd9e1a40f414a825d05aa0b4c7c581ff001e063404e8f490ad604f205ec0590153003c0c68571207a07fc03183e30e820c9401a409d80863822041c56b013a00ac2dd8059001e020c81e81cb015203a4079822b0b76391c140902d0fd20dbc0e78e1281533c3481e81c904ba0b5416481ff012a400435985d72175020e015800f01d2020a04ec56b00b20634786903d03fe40047c582951e9209742cd80bc811f09a414e405980b200842b5808f00463aca047c08f00b200ac7578eb11b92027475683c30e963e5471f409d81ba023e02c8eb11b923ad4010800b0ad609841458eb9011e3acc05480e11d59023e0158eaf0aaa1e7471f897b01d60924756405980b23b9404e8ecf011e00840158ed90ad603f401b8ee281fb110c052c13508aa0a8204ec0dd011f0164010800b0ad6070c0638213045d01660158059013a02942b580210b7609a414e80dd00fe023a06ec1610041029602c809d004215ac0528edd0b76075c30787ed0aaa1edc3ce8161020e3b32052c58700b20274010800b0b7615ac052816115ba062c04940a58b7615ac0b0829b1da6183c0d1409d804215ac6e6809d006e374204ec5bb0ad6374c04e85550f3a25ec0b08dca813b03d404e408f80463b4202cc021001604bc2b58059011e043c2dd8add012603f41e180a501ba384a087c5bb021d023e00580a9051a075470880eb1c9901662b5812f004216ec02c808f021f085c14b408f801616ec56e810f1dba023c766410f8226024e72380eb1c1501662b58095001604ec08781d50126016407ece1701d6394a049c0dd030901662dd87eb0fe21fbc40d87f50fe61c0c2aa87b90e2e19a404980fd0dde1af435d81e51e2a077c02c82a30d221a6410382310c9a2e84133845908ae0efc3c9410f801616ec2b5810f045504ee2b58095001604e472881d501d6385209cc56b01e904be010821b001616ec2b58add1b6a03ac6dc410f81d63922085c75d0e2642fa07ec57110460a0c0c340878ad6021a070c3c3014902d60058c48814b110c308882c810f08540fe81c680c7003c13b8138806f065c0e5819d0047002c0e581970376097414c85ac804300840118d9d006e004c2b88063033e0acc31f808680c7004c0cf82b8806f00ac01180211b3a004c6c88037028a36840ea824d1ac500de01180211b3a004c2b88d91033e35d40758d6303aa018c6d040238ad6008c0108037002602940cf828b056e38fc8638eb6814b00840118037014a004c0cf8553031a042c134829d036202d412381af03b63e2c0f28f4902cd02d6070860f01f902960118021006e004c0cf809581ea096a01bc18d1b963ab4723802b1d9a00dc1368233021e3b3a01bc28501ea3b52011c56b005600dc04a8145006e008c0528eb11d5e38fc08684c71f2237fc81984550ffe1e843f082f71d6606c41b981f2814b02540098037004609a4052812f0276373c707820b016a05740c98ee28277004c2dd81d51bba0bdc7c8845504e104be00982130b760bdc07e810d02b503f60868e4e81c3043472840a580263b6472485bb021a08aa04ac037004600846e580951d9e09b472340959d5a3b340c6810f021a391a01bc023004200dc031818d1b96391c01782af1c1602d404a804d098a0ee41f48361034204ea031c013015d00de0108037018e3ab475780131c7e03ac12440378046058c07080c7045e008c0b1802101c204bc01b81d51bb900de01180e1004204bc0b18185018e018c0ea80f51c2a00dc1398e10806f089c01b40638046058c07080c7045500de01b806301fa02920c2cee503aa384a0b1c02101c204bc06380dd01d6392407a810b02b739441398e4c825f06347668dcb1c8e3b3c075810e81c3031c010801301c23b4a087c2af1c1602d4106809481c303d476a80811da21cac0d8880481bb03ac72740af87a607dc0878379069a0e740b190ac806f2aec09980370b59008e01580330042008a04aced10e56063a011ce471b963b3407a80811da20e6439583ef03623b3c0ad8e0b00ee05244738455086e414c0118bf301c2037456c406587a60cb2019c013033d00862b58021012a02bc032802100563abc07b8032824b00041af40339b9a154c76c83c31c920ad478882331dbe1104706860f04163b7401980f11db502be03280210056154c6e68ee10c263b7c1478ed9030a40ca032c065004202560158d9e80cb0084057802100ca00ac07b8dcd02ae3b62032c02100ca00ac6e6406580ca008404a802b05a23b641e182450197020476d409580560fbc7244065815e00860108d550042019404a80cb1b420f0c6ba8f91046611543738d628197154c6d48da10c260f0c15a8da6812b07146d486131b4e0c3c6ba402180ca008404a831d1b7102566eb8613025d00861b880650aa6008418e80cb012a12a47958e4a80430dc40328553024a076404a84a91e56))) (q (q (ReplayFast.packedGroup 6 0x6ac40c8f531ece30bc0dc824b03d2079c04c84d109fa0db41b582e104f6318462e8792808b1fa479d85550e2e004403680170fd23cec2aa879d001e0e7c016cf4302ea05cc0508188804b008402080d7004201040e18009042e009482b83eb01160a342af806e804b06dc12d4021801e0c0c012800f004200b46df4021804a0084004800f078638840788e72804b003c17e8021001200940078e7500a235f40778e2a804b003c7388021001215543ce8e751b7e0f0c221833e804300240128021005b003c715800f0086015a010c00f00ae0a240ca81831ce203cc6be802102a90096004800f004a015c19a80771c5500960078289032a060c07a8e7104f20ad2008c1eb0786017407181748013004400483ef1c8d002600480111c16003c02b80411d9a3b3c012827d041a3b42012c297050a0092008c011008a003c0048057005a034408b8dcd04be367a022c011001e002402b802d008a09f476d820b0a7a04140f58dcd107230746cf404580823b8430886131dba0d7476f401180220c2400883d3027e003c008800900ae0114016830507a609f472685e500d90046007800900ae00b4008826b01a2045c0af4011801200b4022800f00ae15a413e8041183e07ac041801103ea3e0477140839b9e08346e8404580120114007805700820c242b48094808b00b4007800900ae01042b4804500df003c02b804101290116226826b053e2da4773402d801200b41e9813f1bb900b60048e0d1c1e00b40078057008a045c6b1816f00b302047084045801e015c0208e171c2609fc79d83970a4636d40d481a703ea0622016c00f00ae0104825835d20ad008e0d387eb00de1d643d1802c8013002402c80231d9a01140078e6d00820a1c767800f1cda020c11e816f0381020e0078e6d039a0702011c309004501ee36281468047003c03880d101b2008a021c0f30086090c0a488e708e2119c15880c9017d01de00a80498092090c03b8149097e094415880cd017d0166004800f00b2074c7368ed30fe63d3c03d823d034e148a03dc00f072e39b202cc00900b20424041821d030601ea041c00f026207e202cc009001e000c02c80e5008201ee12d806d8fe63d3c03681eb18b20892036c00f1aaa0e7c0344059801e39dc007806d00b235f2036c00f0007000c0384059801e39bc73a827303b900b613282408047000c0248077029202ac25b88e7086e119c15880bf07ee04444598ab301620d1438785570bd10026004804502120c045b48151088a0baa004c00f001201040de8e6c80430fa4062400981f200840168023001203d40408191052e07347684023804200b40078e6c80130024011402d801a008e5b484772066054416c402181fe15ec00780f501f2020405681911da239b414b81cc801f003c0f78023005a003c01080350986014e84282f91f0500d600580630ade021a016c00f0042002c0818e3f001e008c2b78021001600b408180fb2016020c166402d804615bc07a402581f23b52007c02b001e3b64016800f031a00d47678eb1207a068401280811dc500968108053046a383a007c00f011e008c2b782f6801f00b4047800f1d5e01b47248f11204203bc2208e0d04160162007c02d011e01b4007802501de38fa012c0f30b7601ea007c00f1b223ab471f90211e2237fc2208024801f408404e85bb001e024c05280e91c9902960ac820b063a377204ec18d1da20abc6ce81e31c15023e047809d005a03bc724409d811e00b4757800f00464084706819f0102082c6cf8edb0e5601640d8810b0549023e040809d011e031c01680f300f637fc0bf8eb280f7008c007856f014a07b403d40a581de377204ec08f005a031c04e8d9120420afc6ff409d804615bc81e81a12042024c04e823500f5027607a904b05cd024e6d1817f1ac5023e036802d1012391a03dc3eb0f521eec09687fe80db02a4016c08f005a373476c8ecd00f63b840498eaf0786008c2dd806d1059024e2a9802d011e373476c8ecd00f63b84011856f0042002c03181410882047c25490851f060be4043c1fd20aa021a03dc3c30b6e0ad476f86131e4d00b6047802d1d9e008c2b7807b05ee3b8c0a08441014901ee0168eb1011e3b3c6e780c700f602040c5407b804615bc07a8312806f154c6da83eb01020aaa016c0230042002c031802d0ade024c1e1809d00f61b1c0a0803701ea33ac12b808706321b9435982a91c7e39342dd8e2080f700b404e80230ade024c1e18021018e388400580230ade02047598e4d01d638441f5820b00f630540bc409d804615bc04980210016018c2a9809d0d8e050401b844101ea047c67584a904ae42143728086813b008c2b780930042154c1e1800b004615bc07a8081201603ac82583eb104e3d4c77780ed1dd9024e6e485bb01ea02046ea8dd106de024c1088dd6812705042208be908aa3e446dc402d811e008c07c8ed50ade0084756800b00c616ec04981431c8e095c0438319005a3b5c14280ce805b131c01640938016024a047c0330045018e0e4825480b30aec7664045805e391a012c3eb13c5008e0118025001601140818e3e804b01140f78020804700ac02281ef004215ac011802500b2018c136825301ed018e02281ef0042002c07d856b0046009402c80950106018c11540838b72040c72940598016016203ec30f01ad) (ReplayFast.packedGroup 6 0x17474e4011807600cc74d8e9f0c2200ac74a8011002603ac718403b80663a6c2b8801300b61104222844912fa0bdc134803b1d323a74334860f004a1f9c31186b907ba0802022c269008a3a72019c033193a11c4233870707ba0ac2019c44d105200cc5b4802680673274226856d068a407c414835d00660e2402a84e31e9a18d403d863c8067327480f850b089a15b41a2802b06ba34c4006882906121154019868b049e026c06080b90686015c034803f000e3abc025818080d3113480f835d00661a2c18480c1193a15b41a2809b0a16093c05c83431bee0c2474b802b00963a5201fc0071d6100ce08a82c700d206b42b6844d00563a9c06d843b0066363c22a8e61007e02047554069889a003c0348f11008238aa034c0071d71019e0038e9480cb3cec0124001828a000202cc3eb00b100460288df6800f001c0084009800e0022030c0071e4d017e003829a80bb001c0a74059800e0552029c0071f0101460038700809f001c3ea404d800e047a025c00704d501260038d26808f001c1d44045800e1da2021c007209900f60038c268073001c6024025800e1fa2000c3d3027e0bc41848569005602bc0938001004900de00382e6806b001c2aa403180a600d2014c01f00510016002801f1bed00be00382ec803f003c0208056800f007c0038e4b000e048a00dc01b1d11007e0038e3f0b72007c0038e52804b0f4c5b182ff08ce019c012401f8306001c01581450f2e05dc22083e9005e38cc00f89e31c6900be1af804b000b098c002400787de001c063802f0062010403080368063398c2dd8e70805f031c0028057008200da003c043000e00bc2b5857f095900be021800f007a01940178043007a007c1368039001e01940184043801e01341318036807b003c01bce970b763a12018c5b91d4a04dc753402f9d0e007c01c81371d1100961e984450349008e0078e96803f009400f8041001e0c0c02085bb001e398a00fc0c70102007c01780231c7e1f6409f83e90776209c0e84023874207ea00fc025001e00dc0428031029a15a400680f50146045c0538023003e0b0440a4037805e00dc6c983d3027e35ca01bc2f107de3902017c0c70b720fbc7294025804a00b61318096804b009401685bb1d2d00b601285b9005a00bc1368d70805f00bc13682f11c6500be01c826d1c6a02040f08e36805b0fbc71e4029866a1e5c092903b123e0d7c65b84c30882115424980290aae020403a820f04320fc404f86cb0d621ad42ee85d30e0a0b2c812823f007a04d46c640298076030c1d782f700720cd401d80c305de0eec2618125079a0af437186b70d62170c2f782f50e72087c11c803d0e963632012c02507de38ba012ce8b04ea36140128e8700563a240408e8d06de00a46fa88190f423ca419e844102823a3a014cd8501e600ac7448d85004a3a1c745827501023a346e083c30e9611547c88e2e804b0bc4745816104e9008e62883910266127405d40218aae41e200fc2930b760a4c2dc8f008037003c73280411d7d00561e18dc6802300ac004c011003e006c00480150fe63d3c0108edd00823b84007853d1e8605d40be805f1db5007e00d8015003e00440f58c1f02e200bc706401f80223b6400f8011002a002400d807f00430084706827d019500860088dcd0086392200fc0111db2007c00880150012006c2aa879d004238341058c1f04fa1d640f280911db5008600880150012006c3f487e10fe63d747a785550f721c4c1148c59183a04640f2820504423b6a00fc0111dba3b6400a81690011006e008801500823b843098edf0c2203e476e40158022003c7374011801200840088023002a007c0128047060e00a400d8d74805315543d384c5087a10fc2208455105a00b41ac40258faa0dbc1f78db903d6307c0788e10803f002400a801100461f541b7802f006d005600480210022005417387d500520dbc00f80590e02096200fc01f183e1c040cd401f84de383a00ac0230012004404482e70faa0dbc00a804f01020622008c01100460084020802507de007c805402d87760bca012c00f00e200440778025004600240108041005203e418982bf209500a66d08081012500960088023046e003c02180708023008c0108009004a00b400880291bba023401bc0f11c9900b6010800900460fbc00840298082375c3098dd5061e36e2012c0210012008c0128011005e07ac020900b16d200a42208e4d06de41ba012c0510023005401281eb00221d4c3a8879d0f721dbc0838c191c1d009601b8dce802b003c038800f00920052008c1eb00823ccc0ba8025078600440738718804b0c4c0148ee2802b0cd400a402380420024012802300ba01140f2802d008e0f6c0f8813f0476393202ec02d008e08b418380f31ae900b6016804503d601461f78db8808b1fa479d8c1f036500b60368017011200bc3f48f3b00e607ac08e8174804b008c010804100fa096a011c009004200943f48f3b0aaa1e740118ee50a4631c44bd81a106d2037c7714023801200940108045001e01c40048021009e1fa479d85550f4e008c02880ef0059014608d8df100d100b601087e91e7614b40168f43041a368a011c021009e02240798023005b002401087e91e7615543ce852d005901163f48f3b02ca01143f58f0f1e321dbc2aa87b9016e1e9c1058c1f07d6)) (q (ReplayFast.packedGroup 5 0xda400f4005800600ac004802d1cb215ac00280f52055000e0018007001600047568081005e3aca005c00520b203e41454003810205b404b8005000640ac07c8038800700040b680971d3200bc7494001865200140088e9f00663a6c308800b00020bc474b800f001a05b42b48053000637da008c007001e000400682f1001605b42b48033000a0a2c01f8053000637fa000c0130652002c0198005009600e40088001004a37da009c329000a00cc00580111d363a1401c80e51b8607ac0134011800e3ae46c88eb5034e006a007c3290095002e016800100163a5c0088e58801700ac0044005800a15a400580d3002601c2005c0050ad2002c00780d30075002e1948005802a098c00a80190042003c00980050952130c74b801d00163a6c022803500521ee46fb804701e636da002c0150032003c00980311d36005c0f780f31d2e00140149033008900a6007802b00a238d200bc015001e00640188e9b002a003c0108019002e15ac345803d0052012a00cc01d0032008400a9001001e15fc74d80450047361c01b804a803b04e400a40198282111c00e801512fa14e400c800a8043004c72340158056025c00a8049002a0084011802b0102001c1818e6500be39a2011c021002a015c04b868b00563974011808100be397a00ac0550082025c009802b0102005406a8e3500e205ac71b82e5008500a674b80230051005602a80410042025c0098141003a0944220897d0a72180400c81b51d2e00540264055812e010474940498012396a010c049002638aa00cc141088e1b1c00c84c3057a0082024c0970026012481d8070809301040098db6808b183c74e403d9d0a3a4c6e18291008900e614580071d3e184474d40239d2e247c74f400b8102003c00583271c610056254817a8017090c0cc8251056215bc300800b03fe0482005c327001e09440198e93064e004c00780f92056002c0cc8243002a0ac2005c00f0046017418b831f00160ab47848df700b200bc6c640158c0214e40078327002603e4815802300ba015400a8d0505f617bc1f480491d31005607c8327003201540a5800f002640ac011805d00b602d40808df708aa00e401e801480bb00ac74481571b89016e0a590b080ab003c0118013205604ac1dd8060809700ac0338eae8037184400d402780ca3eea012c0511d2d002e0058062803f072c06f401b80f20092009c2230025002600780091cc5004e015802d0026006c74a8e930f363a6200dc06b003d004e2b4804b004e04a4019801b021a007c0098e96804f34ec013401b80561a2c033801a809704a400783290077004474b40138ad203d40198e9b1bee) (ReplayFast.packedGroup 0 0x4016804a8003000c0158009005a39640008e93000a008c017804f1d32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29144 : (runProg 6 (evenMask 217) (s29144,get4 s29144 0) p29144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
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
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h50 h51 h67 h74 h75 h85 h89 h105 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u10 (R u9 (R u1 Z408 1) 9) 10)
  have u13 := (R u10 (R u9 (R u1 Z411 1) 9) 10)
  have u25 := (R u10 (R u9 (R u1 Z414 1) 9) 10)
  have u41 := (R u10 (R u9 (R u1 Z415 1) 9) 10)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s29144 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u118 Z1141 118),Z4908,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u119 Z2019 119),Z5786,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 (R u118 Z2869 118) 119),(R Z7109 u85 85),(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z296,Z4082,Z296,Z296⟩,⟨(R u32 Z1424 32),Z5006,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2247 48),Z6148,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3099,Z7545,Z3099,Z3099⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4378,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1606 96),Z5259,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2407 48),(R (R Z6502 u25 25) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3326,Z7807,Z3326,Z3326⟩⟩,⟨⟨Z927,Z4678,Z927,Z927⟩,⟨Z1848,Z5474,Z1848,Z1848⟩,⟨(R u113 Z2615 113),Z6797,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3860,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1201,Z4930,Z1201,Z1201⟩,⟨(R u112 Z2058 112),Z5871,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2965,Z7146,Z2965,Z2965⟩⟩,⟨⟨Z334,Z4146,Z334,Z334⟩,⟨Z1466,Z5057,Z1466,Z1466⟩,⟨(R u112 Z2285 112),Z6349,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3121,Z7588,Z3121,Z3121⟩⟩,⟨⟨Z660,Z4446,Z660,Z660⟩,⟨(R u96 Z1649 96),Z5336,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2456 48),Z6560,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3392⟩,⟨⟨Z989,Z4736,Z989,Z989⟩,⟨Z1871,Z5548,Z1871,Z1871⟩,⟨Z2669,(R (R Z6831 u25 25) u89 89),Z2669,Z2669⟩,Z3642⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3881,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1241 96),Z4951,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2136,Z5992,Z2136,Z2136⟩,⟨Z3005,(R (R Z7424 u13 13) u85 85),Z3005,Z3005⟩⟩,⟨⟨Z378,Z4210,Z378,Z378⟩,⟨(R u32 Z1532 32),Z5105,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2337,Z6372,Z2337,Z2337⟩,⟨Z3181,(R Z7661 u85 85),Z3181,Z3181⟩⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z4514,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨Z1749,Z5374,Z1749,Z1749⟩,⟨(R u112 Z2478 112),Z6662,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3460⟩,⟨⟨Z1022,Z4771,Z1022,Z1022⟩,⟨Z1929,Z5616,Z1929,Z1929⟩,⟨(R u118 Z2773 118),(R Z6959 u85 85),(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3675⟩⟩,⟨⟨⟨Z276,Z4014,Z276,Z276⟩,⟨(R (R Z1358 u74 74) u89 89),Z4971,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2214 u11 11),(R (R Z6059 u25 25) u89 89),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R Z3047 u121 121),Z7500,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u10 (R u9 Z463 9) 10),Z4274,(R u10 (R u9 Z463 9) 10),(R u10 (R u9 Z463 9) 10)⟩,⟨(R u32 Z1573 32),Z5197,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2376 112),(R (R (R Z6449 u25 25) u85 85) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3249,(R (R Z7704 u25 25) u89 89),Z3249,Z3249⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4582,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5412,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2550 113),(R Z6736 u85 85),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3508⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4828,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u118 Z1966 118),Z5692,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u119 Z2823 119),(R Z7079 u13 13),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1159,Z4913,Z1159,Z1159⟩,⟨Z2025,Z5815,Z2025,Z2025⟩,⟨(R u118 Z2878 118),(R Z7117 u85 85),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z300,Z4098,Z300,Z300⟩,⟨(R u32 Z1431 32),Z5020,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2254 48),(R Z6293 u13 13),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3104,(R Z7569 u85 85),Z3104,Z3104⟩⟩,⟨⟨(R u75 Z599 75),Z4394,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1630 32),Z5312,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2411 48),(R (R Z6512 u25 25) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3335⟩,⟨⟨Z933,Z4694,Z933,Z933⟩,⟨Z1856,Z5505,Z1856,Z1856⟩,⟨Z2645,Z6808,Z2645,Z2645⟩,Z3614⟩⟩,⟨⟨⟨Z180,Z3866,Z180,Z180⟩,⟨(R u32 Z1210 32),Z4934,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2067 112),Z5942,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2971 u50 50),Z7170,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z342,Z4162,Z342,Z342⟩,⟨Z1508,Z5065,Z1508,Z1508⟩,⟨Z2295,(R Z6356 u85 85),Z2295,Z2295⟩,⟨Z3134,Z7621,Z3134,Z3134⟩⟩,⟨⟨(R Z669 u73 73),Z4462,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1653 96),Z5343,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2462 48),Z6569,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3397⟩,⟨⟨Z993,Z4741,Z993,Z993⟩,⟨(R (R Z1896 u5 5) u33 33),Z5571,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2674,(R (R Z6838 u25 25) u89 89),Z2674,Z2674⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3885,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1247 96),Z4956,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u105 Z2167 105),Z6005,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3015,(R (R (R Z7435 u13 13) u25 25) u89 89),Z3015,Z3015⟩⟩,⟨⟨Z383,Z4226,Z383,Z383⟩,⟨(R u96 Z1546 96),Z5118,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2341,Z6392,Z2341,Z2341⟩,⟨Z3191,(R Z7686 u85 85),Z3191,Z3191⟩⟩,⟨⟨(R u75 Z761 75),Z4530,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R Z1761 u97 97),Z5382,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2482 112),Z6704,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3465⟩,⟨⟨Z1029,Z4779,Z1029,Z1029⟩,⟨(R Z1950 u54 54),Z5624,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2779 118),(R (R (R Z6971 u25 25) u85 85) u89 89),(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3683⟩⟩,⟨⟨⟨Z283,Z4030,Z283,Z283⟩,⟨Z1378,Z4981,Z1378,Z1378⟩,⟨(R u75 Z2224 75),Z6065,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3054,(R Z7506 u85 85),Z3054,Z3054⟩⟩,⟨⟨(R u10 Z471 10),Z4290,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u32 Z1578 32),Z5213,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2386 112),(R Z6460 u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3260,(R (R Z7711 u25 25) u89 89),Z3260,Z3260⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4614,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1818,Z5417,Z1818,Z1818⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6740,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3515⟩,⟨⟨Z1100,Z4860,Z1100,Z1100⟩,⟨Z1977,Z5707,Z1977,Z1977⟩,⟨(R u119 (R Z2834 u117 117) 119),(R (R Z7084 u25 25) u89 89),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3847,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1173 u55 55),Z4921,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2038 48),Z5837,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u49 Z2898 49),(R (R Z7122 u25 25) u89 89),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z320,Z4114,Z320,Z320⟩,⟨(R u96 Z1445 96),Z5029,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2261 48),(R (R (R Z6308 u13 13) u25 25) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3109,(R Z7577 u85 85),Z3109,Z3109⟩⟩,⟨⟨Z646,Z4414,Z646,Z646⟩,⟨(R u32 Z1639 32),Z5320,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2431 112),(R (R Z6529 u25 25) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3351⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4710,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1860,Z5513,Z1860,Z1860⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z6818 u25 25) u85 85) u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3618⟩⟩,⟨⟨⟨Z184,Z3873,Z184,Z184⟩,⟨(R u32 Z1218 32),Z4939,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2074 112),(R Z5970 u13 13),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2988,(R (R (R Z7412 u13 13) u25 25) u89 89),Z2988,Z2988⟩⟩,⟨⟨(R Z352 u67 67),Z4178,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5072,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R Z2319 u13 13),Z6361,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R (R Z7635 u25 25) u85 85) u89 89),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z706,Z4478,Z706,Z706⟩,⟨(R u96 Z1657 96),Z5351,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2469 48),Z6592,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3436⟩,⟨⟨Z999,Z4751,Z999,Z999⟩,⟨(R (R Z1918 u97 97) u117 117),Z5597,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2678,Z6862,Z2678,Z2678⟩,Z3660⟩⟩,⟨⟨⟨Z261,Z3982,Z261,Z261⟩,⟨Z1325,Z4960,Z1325,Z1325⟩,⟨Z2179,Z6020,Z2179,Z2179⟩,⟨(R Z3023 u51 51),(R (R (R Z7442 u13 13) u25 25) u89 89),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z391,Z4242,Z391,Z391⟩,⟨(R u96 Z1556 96),Z5131,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2350 48),Z6409,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u118 Z3202 118),(R (R Z7691 u25 25) u89 89),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u75 Z768 75),Z4546,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1770,Z5389,Z1770,Z1770⟩,⟨(R u112 Z2487 112),Z6717,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3491⟩,⟨⟨Z1037,Z4789,Z1037,Z1037⟩,⟨Z1955,Z5635,Z1955,Z1955⟩,⟨(R u118 (R Z2783 u117 117) 118),(R (R Z6986 u25 25) u89 89),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3716⟩⟩,⟨⟨⟨Z288,Z4050,Z288,Z288⟩,⟨(R u75 Z1403 75),Z4990,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u105 (R u75 Z2228 75) 105),Z6092,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,⟨Z3080,(R (R Z7514 u25 25) u89 89),Z3080,Z3080⟩⟩,⟨⟨(R u75 Z544 75),Z4306,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1582 32),Z5226,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2390 112),(R Z6484 u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7730 u25 25) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4634,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1822,Z5433,Z1822,Z1822⟩,⟨(R u113 Z2558 113),(R Z6780 u13 13),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3524⟩,⟨⟨Z1116,Z4875,Z1116,Z1116⟩,⟨(R u119 Z2006 119),Z5737,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7092,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨Z158,Z3854,Z158,Z158⟩,⟨(R u119 Z1192 119),Z4926,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2045 48),Z5859,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2956,Z7137,Z2956,Z2956⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4130,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1452 96),Z5041,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2275 112),(R Z6317 u13 13),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3115,(R (R Z7582 u25 25) u89 89),Z3115,Z3115⟩⟩,⟨⟨Z653,Z4430,Z653,Z653⟩,⟨(R u96 Z1645 96),Z5331,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2435 112),Z6536,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3380⟩,⟨⟨Z971,Z4730,Z971,Z971⟩,⟨Z1867,Z5542,Z1867,Z1867⟩,⟨Z2659,(R Z6823 u85 85),Z2659,Z2659⟩,Z3633⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3877,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1232 96),Z4943,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z5978,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R Z2995 u121 121),(R Z7420 u13 13),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z357,Z4194,Z357,Z357⟩,⟨(R u32 Z1521 32),Z5089,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2329,Z6365,Z2329,Z2329⟩,⟨Z3158,(R (R (R Z7642 u25 25) u85 85) u89 89),Z3158,Z3158⟩⟩,⟨⟨(R Z720 u74 74),Z4498,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5359,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z6617,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3452⟩,⟨⟨Z1015,Z4760,Z1015,Z1015⟩,⟨(R (R Z1923 u97 97) u117 117),Z5608,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u49 Z2699 49),(R (R (R Z6935 u13 13) u25 25) u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3998,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R (R Z1354 u74 74) u89 89),Z4967,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2206,Z6046,Z2206,Z2206⟩,⟨Z3034,(R (R Z7490 u25 25) u89 89),Z3034,Z3034⟩⟩,⟨⟨Z404,Z4258,Z404,Z404⟩,⟨(R u96 Z1560 96),Z5150,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),Z6425,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3234,(R (R Z7697 u25 25) u89 89),Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4562,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5398,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2510 113),Z6725,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3500⟩,⟨⟨Z1041,Z4804,Z1041,Z1041⟩,⟨Z1959,Z5652,Z1959,Z1959⟩,⟨(R u119 Z2819 119),(R Z7068 u13 13),(R u119 Z2819 119),(R u119 Z2819 119)⟩,Z3756⟩⟩,⟨⟨⟨Z292,Z4066,Z292,Z292⟩,⟨(R u32 Z1414 32),Z4995,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2233 75),(R (R Z6126 u25 25) u89 89),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3088,(R (R Z7521 u25 25) u89 89),Z3088,Z3088⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4334,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1602 96),Z5239,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2403 48),(R (R Z6497 u25 25) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7739,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z921,Z4658,Z921,Z921⟩,⟨Z1843,Z5442,Z1843,Z1843⟩,⟨(R u113 Z2605 113),(R Z6791 u13 13),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3531⟩,⟨⟨(R u118 Z1134 118),Z4904,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u119 Z2015 119),Z5771,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R (R Z2864 u54 54) u55 55),Z7098,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1142 u85 85),Z4910,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u119 Z2020 119),Z5787,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 (R u118 Z2870 118) 119),(R Z7110 u85 85),(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z297,Z4086,Z297,Z297⟩,⟨(R u32 Z1425 32),Z5012,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2248 48),Z6158,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3100,Z7555,Z3100,Z3100⟩⟩,⟨⟨Z565,Z4382,Z565,Z565⟩,⟨(R u96 Z1607 96),Z5261,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2408 48),(R (R Z6503 u25 25) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3328,Z7816,Z3328,Z3328⟩⟩,⟨⟨Z930,Z4682,Z930,Z930⟩,⟨Z1850,Z5481,Z1850,Z1850⟩,⟨(R u113 Z2616 113),Z6800,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3861,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1203 32),Z4931,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2061 112),Z5872,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2967 u50 50),Z7149,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z335,Z4150,Z335,Z335⟩,⟨Z1481,Z5058,Z1481,Z1481⟩,⟨(R u112 Z2286 112),Z6350,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3124,Z7591,Z3124,Z3124⟩⟩,⟨⟨(R Z665 u73 73),Z4450,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1650 96),Z5337,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),Z6561,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3393⟩,⟨⟨Z990,Z4737,Z990,Z990⟩,⟨Z1873,Z5552,Z1873,Z1873⟩,⟨Z2671,(R (R Z6833 u25 25) u89 89),Z2671,Z2671⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3882,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1242 96),Z4952,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u10 Z2156 10),Z5994,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3006,(R (R Z7428 u13 13) u85 85),Z3006,Z3006⟩⟩,⟨⟨Z379,Z4214,Z379,Z379⟩,⟨(R u32 Z1533 32),Z5107,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u105 Z2338 105),Z6377,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨(R Z3182 u54 54),(R Z7664 u85 85),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4518,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨Z1751,Z5375,Z1751,Z1751⟩,⟨(R u112 Z2479 112),Z6664,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3462⟩,⟨⟨Z1024,Z4773,Z1024,Z1024⟩,⟨Z1931,Z5617,Z1931,Z1931⟩,⟨(R u118 Z2774 118),(R (R Z6960 u25 25) u89 89),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3677⟩⟩,⟨⟨⟨Z277,Z4018,Z277,Z277⟩,⟨(R Z1359 u74 74),Z4972,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u105 Z2217 105),Z6061,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R Z3049 u121 121),(R (R (R Z7501 u25 25) u85 85) u89 89),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u10 (R u9 Z465 9) 10),Z4278,(R u10 (R u9 Z465 9) 10),(R u10 (R u9 Z465 9) 10)⟩,⟨(R u32 Z1575 32),Z5203,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2377 112),(R (R (R Z6450 u25 25) u85 85) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u119 Z3251 119),(R (R Z7706 u25 25) u89 89),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4586,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5414,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2551 113),(R (R Z6737 u25 25) u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3509⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4831,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u118 Z1969 118),Z5702,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u119 Z2830 119),(R Z7080 u13 13),(R u119 Z2830 119),(R u119 Z2830 119)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3831,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1160,Z4915,Z1160,Z1160⟩,⟨Z2030,Z5816,Z2030,Z2030⟩,⟨(R u118 Z2879 118),(R (R Z7118 u25 25) u89 89),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z308,Z4102,Z308,Z308⟩,⟨(R u32 Z1432 32),Z5021,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2255 48),(R Z6294 u13 13),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3105,(R Z7570 u85 85),Z3105,Z3105⟩⟩,⟨⟨(R u75 Z600 75),Z4398,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1631 32),Z5317,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2428 112),(R (R Z6522 u25 25) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3337⟩,⟨⟨Z934,Z4698,Z934,Z934⟩,⟨Z1857,Z5508,Z1857,Z1857⟩,⟨Z2646,Z6809,Z2646,Z2646⟩,Z3615⟩⟩,⟨⟨⟨Z181,Z3868,Z181,Z181⟩,⟨(R u32 Z1212 32),Z4935,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2070 112),Z5956,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2984,(R (R (R Z7400 u13 13) u25 25) u89 89),Z2984,Z2984⟩⟩,⟨⟨(R Z347 u67 67),Z4166,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5067,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2303,(R (R Z6357 u25 25) u89 89),Z2303,Z2303⟩,⟨Z3135,Z7622,Z3135,Z3135⟩⟩,⟨⟨(R Z670 u73 73),Z4466,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1654 96),Z5344,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2464 48),Z6570,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3399⟩,⟨⟨Z995,Z4744,Z995,Z995⟩,⟨(R (R Z1897 u5 5) u33 33),Z5581,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2675,Z6842,Z2675,Z2675⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3886,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,Z4957,Z1307,Z1307⟩,⟨(R u105 Z2168 105),Z6006,(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨Z3018,(R (R (R Z7436 u13 13) u25 25) u89 89),Z3018,Z3018⟩⟩,⟨⟨Z385,Z4230,Z385,Z385⟩,⟨(R u96 Z1547 96),Z5119,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2345,(R Z6402 u85 85),Z2345,Z2345⟩,⟨(R u118 Z3192 118),(R Z7687 u85 85),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R u75 Z762 75),Z4534,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R Z1762 u97 97),Z5383,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2483 112),Z6708,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3467⟩,⟨⟨Z1031,Z4782,Z1031,Z1031⟩,⟨Z1951,Z5625,Z1951,Z1951⟩,⟨(R u118 Z2780 118),(R (R Z6982 u25 25) u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3684⟩⟩,⟨⟨⟨Z284,Z4034,Z284,Z284⟩,⟨(R (R Z1383 u11 11) u25 25),Z4982,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u75 Z2225 75),Z6068,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3075,(R Z7511 u85 85),Z3075,Z3075⟩⟩,⟨⟨(R u10 Z472 10),Z4294,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u32 Z1579 32),Z5215,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2387 112),(R Z6464 u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3264,(R (R Z7720 u25 25) u89 89),Z3264,Z3264⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4618,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1819,Z5418,Z1819,Z1819⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6742,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3517⟩,⟨⟨Z1101,Z4861,Z1101,Z1101⟩,⟨Z1990,Z5715,Z1990,Z1990⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7086,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3848,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1180,Z4922,Z1180,Z1180⟩,⟨(R u48 Z2039 48),Z5842,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u49 Z2904 49),(R (R Z7125 u25 25) u89 89),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4118,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1446 96),Z5030,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2269 112),(R Z6309 u13 13),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3111,(R (R Z7578 u25 25) u89 89),Z3111,Z3111⟩⟩,⟨⟨Z647,Z4418,Z647,Z647⟩,⟨(R u32 Z1642 32),Z5321,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2432 112),(R (R Z6532 u25 25) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3357⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4714,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1863,Z5514,Z1863,Z1863⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6819 u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3619⟩⟩,⟨⟨⟨Z185,Z3874,Z185,Z185⟩,⟨(R u32 Z1219 32),Z4940,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2076 112),Z5973,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2991,(R Z7413 u13 13),Z2991,Z2991⟩⟩,⟨⟨Z353,Z4182,Z353,Z353⟩,⟨(R (R Z1518 u85 85) u89 89),Z5075,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u105 Z2326 105),Z6362,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R (R Z7637 u25 25) u85 85) u89 89),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z707,Z4482,Z707,Z707⟩,⟨(R u96 Z1658 96),Z5353,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2471 48),Z6600,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3437⟩,⟨⟨Z1005,Z4752,Z1005,Z1005⟩,⟨(R Z1919 u97 97),Z5598,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2679,Z6872,Z2679,Z2679⟩,Z3661⟩⟩,⟨⟨⟨Z262,Z3986,Z262,Z262⟩,⟨(R u10 Z1327 10),Z4961,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R Z2188 u74 74),Z6022,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3031,(R (R (R Z7443 u13 13) u25 25) u89 89),Z3031,Z3031⟩⟩,⟨⟨Z392,Z4246,Z392,Z392⟩,⟨(R u96 Z1557 96),Z5137,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2351 48),Z6412,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u118 Z3204 118),(R (R Z7694 u25 25) u89 89),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R u75 Z769 75),Z4550,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5391,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u49 Z2499 49),Z6718,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3495⟩,⟨⟨Z1038,Z4794,Z1038,Z1038⟩,⟨(R u118 Z1956 118),Z5636,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R (R Z6989 u25 25) u89 89),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3719⟩⟩,⟨⟨⟨Z289,Z4054,Z289,Z289⟩,⟨(R u75 Z1406 75),Z4992,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u105 Z2229 105),(R Z6112 u13 13),(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3081,(R (R Z7516 u25 25) u89 89),Z3081,Z3081⟩⟩,⟨⟨(R u75 Z545 75),Z4310,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1599 96),Z5228,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2399,(R Z6488 u85 85),Z2399,Z2399⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7731 u25 25) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4638,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1828,Z5434,Z1828,Z1828⟩,⟨(R u119 (R u113 Z2602 113) 119),(R (R Z6781 u13 13) u85 85),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3525⟩,⟨⟨(R Z1117 u54 54),Z4900,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z2007,Z5749,Z2007,Z2007⟩,⟨Z2840,Z7093,Z2840,Z2840⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨Z159,Z3855,Z159,Z159⟩,⟨(R u119 Z1193 119),Z4927,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2047 48),Z5862,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2958,Z7139,Z2958,Z2958⟩⟩,⟨⟨Z328,Z4134,Z328,Z328⟩,⟨(R u96 Z1456 96),Z5046,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2279 112),(R Z6326 u13 13),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3117,(R (R Z7585 u25 25) u89 89),Z3117,Z3117⟩⟩,⟨⟨Z654,Z4434,Z654,Z654⟩,⟨(R u96 Z1646 96),Z5332,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2436 112),Z6540,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3385⟩,⟨⟨(R Z985 u67 67),Z4733,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨Z1868,Z5543,Z1868,Z1868⟩,⟨Z2661,(R Z6828 u85 85),Z2661,Z2661⟩,Z3635⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3878,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1235 96),Z4944,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z5980,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨(R Z2996 u121 121),(R Z7421 u13 13),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z359,Z4198,Z359,Z359⟩,⟨(R u32 Z1523 32),Z5092,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u105 Z2332 105),Z6366,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3164,(R Z7644 u85 85),Z3164,Z3164⟩⟩,⟨⟨Z721,Z4502,Z721,Z721⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5360,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2475 112),Z6620,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3454⟩,⟨⟨Z1018,Z4768,Z1018,Z1018⟩,⟨Z1924,Z5609,Z1924,Z1924⟩,⟨(R u49 Z2700 49),(R Z6943 u13 13),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4002,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1355 u89 89),Z4968,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2210 u41 41),Z6048,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3035,Z7491,Z3035,Z3035⟩⟩,⟨⟨Z405,Z4262,Z405,Z405⟩,⟨(R u96 Z1561 96),Z5164,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2363 48),Z6426,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3235 u55 55),(R (R Z7699 u25 25) u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4566,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1796,Z5402,Z1796,Z1796⟩,⟨(R u113 Z2514 113),(R Z6733 u13 13),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3501⟩,⟨⟨Z1044,Z4805,Z1044,Z1044⟩,⟨(R u118 Z1960 118),Z5668,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u119 Z2820 119),(R Z7069 u13 13),(R u119 Z2820 119),(R u119 Z2820 119)⟩,Z3758⟩⟩,⟨⟨⟨Z293,Z4070,Z293,Z293⟩,⟨(R u32 Z1418 32),Z5001,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u75 Z2234 75),(R (R Z6128 u25 25) u89 89),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3092,Z7522,Z3092,Z3092⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4354,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1603 96),Z5240,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2404 48),(R (R Z6498 u25 25) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7747,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z923,Z4662,Z923,Z923⟩,⟨Z1844,Z5457,Z1844,Z1844⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z6794 u85 85),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3533⟩,⟨⟨(R u118 Z1137 118),Z4905,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2016,Z5773,Z2016,Z2016⟩,⟨(R Z2865 u55 55),Z7099,(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3828,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1148,Z4911,Z1148,Z1148⟩,⟨(R u119 Z2022 119),Z5788,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2872 119),(R Z7112 u85 85),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z298,Z4090,Z298,Z298⟩,⟨(R u32 Z1426 32),Z5013,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2249 48),Z6160,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3101,(R (R (R Z7567 u25 25) u85 85) u89 89),Z3101,Z3101⟩⟩,⟨⟨(R u10 Z579 10),Z4386,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u96 Z1608 96),Z5269,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2409 48),(R (R Z6504 u25 25) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3331,Z7817,Z3331,Z3331⟩⟩,⟨⟨Z931,Z4686,Z931,Z931⟩,⟨Z1851,Z5489,Z1851,Z1851⟩,⟨(R u113 Z2617 113),(R Z6806 u85 85),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3591⟩⟩,⟨⟨⟨Z178,Z3862,Z178,Z178⟩,⟨(R u32 Z1206 32),Z4932,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2064 112),(R Z5907 u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2968 u50 50),Z7160,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z336,Z4154,Z336,Z336⟩,⟨(R (R Z1489 u13 13) u25 25),Z5059,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨(R u112 Z2287 112),Z6352,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3127,Z7596,Z3127,Z3127⟩⟩,⟨⟨(R Z666 u73 73),Z4454,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1651 96),Z5339,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),Z6564,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3394⟩,⟨⟨Z991,Z4738,Z991,Z991⟩,⟨Z1874,Z5559,Z1874,Z1874⟩,⟨Z2672,(R (R Z6836 u25 25) u89 89),Z2672,Z2672⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3883,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1244 96),Z4953,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u105 Z2164 105),Z5996,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3009,(R (R Z7433 u13 13) u85 85),Z3009,Z3009⟩⟩,⟨⟨Z380,Z4218,Z380,Z380⟩,⟨(R u32 Z1534 32),Z5108,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u105 Z2339 105),Z6378,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨(R Z3184 u54 54),(R Z7665 u85 85),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z748 u13 13),Z4522,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R Z1759 u97 97),Z5377,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2480 112),Z6668,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3463⟩,⟨⟨Z1025,Z4774,Z1025,Z1025⟩,⟨(R Z1945 u54 54),Z5618,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 Z2775 118),Z6962,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3680⟩⟩,⟨⟨⟨Z281,Z4022,Z281,Z281⟩,⟨Z1360,Z4978,Z1360,Z1360⟩,⟨(R u105 Z2218 105),Z6062,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨(R Z3051 u121 121),(R Z7503 u85 85),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u10 (R u9 Z466 9) 10),Z4282,(R u10 (R u9 Z466 9) 10),(R u10 (R u9 Z466 9) 10)⟩,⟨(R u32 Z1576 32),Z5206,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2378 112),(R Z6456 u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u119 Z3252 119),(R (R Z7709 u25 25) u89 89),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4606,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5415,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2552 113),Z6738,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3510⟩,⟨⟨Z1095,Z4848,Z1095,Z1095⟩,⟨(R u118 Z1970 118),Z5704,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u119 Z2832 119),Z7082,(R u119 Z2832 119),(R u119 Z2832 119)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3832,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1165,Z4916,Z1165,Z1165⟩,⟨(R u48 Z2032 48),Z5822,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2882 118),(R (R Z7119 u25 25) u89 89),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z309,Z4106,Z309,Z309⟩,⟨(R u96 Z1440 96),Z5023,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2259 48),(R (R (R Z6306 u13 13) u25 25) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3107,(R Z7572 u85 85),Z3107,Z3107⟩⟩,⟨⟨(R u75 Z601 75),Z4406,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1634 32),Z5318,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2429 112),(R (R Z6524 u25 25) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3339⟩,⟨⟨Z936,Z4702,Z936,Z936⟩,⟨Z1858,Z5511,Z1858,Z1858⟩,⟨Z2647,Z6812,Z2647,Z2647⟩,Z3616⟩⟩,⟨⟨⟨Z182,Z3869,Z182,Z182⟩,⟨(R u32 Z1215 32),Z4937,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2071 112),Z5958,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2985,(R Z7410 u13 13),Z2985,Z2985⟩⟩,⟨⟨(R Z348 u67 67),Z4170,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5069,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R Z2316 u41 41),(R (R Z6358 u25 25) u89 89),(R Z2316 u41 41),(R Z2316 u41 41)⟩,⟨Z3141,(R (R (R Z7633 u25 25) u85 85) u89 89),Z3141,Z3141⟩⟩,⟨⟨(R Z695 u13 13),Z4470,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1655 96),Z5345,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2465 48),Z6578,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3433⟩,⟨⟨Z996,Z4746,Z996,Z996⟩,⟨Z1899,Z5583,Z1899,Z1899⟩,⟨Z2676,Z6850,Z2676,Z2676⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3974,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u10 Z1321 10),Z4958,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u105 Z2170 105),Z6008,(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨(R Z3020 u51 51),(R (R (R Z7438 u13 13) u25 25) u89 89),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z386,Z4234,Z386,Z386⟩,⟨(R u96 Z1548 96),Z5120,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2348,(R Z6404 u85 85),Z2348,Z2348⟩,⟨(R u118 Z3193 118),(R (R Z7688 u25 25) u89 89),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u75 Z763 75),Z4538,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R Z1763 u97 97),Z5384,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2484 112),Z6712,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3488⟩,⟨⟨Z1035,Z4784,Z1035,Z1035⟩,⟨(R u118 Z1953 118),Z5633,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R (R Z6983 u25 25) u89 89),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3686⟩⟩,⟨⟨⟨Z286,Z4038,Z286,Z286⟩,⟨(R u75 Z1394 75),Z4983,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u105 Z2226 105),Z6077,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3077,(R (R Z7512 u25 25) u89 89),Z3077,Z3077⟩⟩,⟨⟨(R u10 Z475 10),Z4298,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u32 Z1580 32),Z5222,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2388 112),(R Z6470 u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7721 u25 25) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z883,Z4626,Z883,Z883⟩,⟨Z1820,Z5421,Z1820,Z1820⟩,⟨(R u113 Z2556 113),Z6745,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3519⟩,⟨⟨Z1103,Z4865,Z1103,Z1103⟩,⟨(R Z2001 u55 55),Z5716,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7087,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3849,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u119 Z1181 119),Z4923,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2041 48),Z5849,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2946,(R (R Z7126 u25 25) u89 89),Z2946,Z2946⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4122,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1450 96),Z5035,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2273 112),(R Z6310 u13 13),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3112,(R (R Z7579 u25 25) u89 89),Z3112,Z3112⟩⟩,⟨⟨Z648,Z4422,Z648,Z648⟩,⟨(R u96 Z1643 96),Z5328,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2433 112),Z6533,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3359⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4718,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1865,Z5520,Z1865,Z1865⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6820 u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3620⟩⟩,⟨⟨⟨Z186,Z3875,Z186,Z186⟩,⟨(R u32 Z1221 32),Z4941,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2079,Z5974,Z2079,Z2079⟩,⟨(R Z2993 u121 121),(R Z7414 u13 13),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z354,Z4186,Z354,Z354⟩,⟨Z1519,Z5078,Z1519,Z1519⟩,⟨(R u105 Z2327 105),Z6363,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R (R Z7640 u25 25) u85 85) u89 89),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4490,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1712,Z5354,Z1712,Z1712⟩,⟨(R u112 Z2472 112),Z6606,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3439⟩,⟨⟨Z1010,Z4754,Z1010,Z1010⟩,⟨(R (R Z1920 u97 97) u117 117),Z5599,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2680,(R (R Z6890 u25 25) u89 89),Z2680,Z2680⟩,Z3663⟩⟩,⟨⟨⟨Z263,Z3990,Z263,Z263⟩,⟨Z1348,Z4965,Z1348,Z1348⟩,⟨Z2189,Z6029,Z2189,Z2189⟩,⟨Z3032,(R Z7459 u13 13),Z3032,Z3032⟩⟩,⟨⟨Z401,Z4250,Z401,Z401⟩,⟨(R u96 Z1558 96),Z5141,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),Z6416,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3207,(R (R Z7695 u25 25) u89 89),Z3207,Z3207⟩⟩,⟨⟨Z774,Z4554,Z774,Z774⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5396,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R Z6720 u25 25) u89 89),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3496⟩,⟨⟨Z1039,Z4799,Z1039,Z1039⟩,⟨Z1957,Z5637,Z1957,Z1957⟩,⟨(R u118 (R Z2785 u117 117) 118),(R (R Z6990 u25 25) u89 89),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z3733⟩⟩,⟨⟨⟨Z290,Z4058,Z290,Z290⟩,⟨(R Z1408 u89 89),Z4993,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u105 (R u75 Z2230 75) 105),Z6114,(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,⟨Z3082,(R (R Z7519 u25 25) u89 89),Z3082,Z3082⟩⟩,⟨⟨(R u75 Z548 75),Z4318,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1600 96),Z5236,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2401,(R Z6492 u85 85),Z2401,Z2401⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7732 u25 25) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4642,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1834,Z5435,Z1834,Z1834⟩,⟨(R u113 Z2603 113),(R (R (R Z6782 u13 13) u25 25) u89 89),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3527⟩,⟨⟨(R Z1119 u54 54),Z4902,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u119 Z2009 119),Z5754,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R (R Z2861 u54 54) u55 55),(R Z7095 u85 85),(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨Z160,Z3858,Z160,Z160⟩,⟨(R u119 Z1194 119),Z4928,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2048 48),Z5865,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2959,Z7142,Z2959,Z2959⟩⟩,⟨⟨Z329,Z4138,Z329,Z329⟩,⟨(R u96 Z1457 96),Z5053,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2280 112),(R Z6328 u13 13),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3118,(R (R Z7586 u25 25) u89 89),Z3118,Z3118⟩⟩,⟨⟨Z658,Z4438,Z658,Z658⟩,⟨(R u96 Z1647 96),Z5333,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2437 112),Z6545,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3388⟩,⟨⟨(R Z986 u67 67),Z4734,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨Z1869,Z5544,Z1869,Z1869⟩,⟨Z2663,(R (R Z6829 u25 25) u89 89),Z2663,Z2663⟩,Z3639⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3879,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1236 96),Z4945,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R Z5982 u85 85),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨(R Z2997 u121 121),(R Z7422 u13 13),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z375,Z4202,Z375,Z375⟩,⟨(R u32 Z1530 32),Z5095,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u105 Z2333 105),Z6368,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3165,(R Z7651 u85 85),Z3165,Z3165⟩⟩,⟨⟨(R Z723 u74 74),Z4506,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5362,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2476 112),Z6624,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3455⟩,⟨⟨Z1019,Z4769,Z1019,Z1019⟩,⟨Z1925,Z5610,Z1925,Z1925⟩,⟨(R u118 Z2771 118),(R Z6944 u13 13),(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3672⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4006,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1356 u74 74) u89 89),Z4969,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2211 u11 11) u41 41),(R (R Z6057 u25 25) u89 89),(R (R Z2211 u11 11) u41 41),(R (R Z2211 u11 11) u41 41)⟩,⟨Z3044,Z7492,Z3044,Z3044⟩⟩,⟨⟨(R u10 (R u9 Z460 9) 10),Z4266,(R u10 (R u9 Z460 9) 10),(R u10 (R u9 Z460 9) 10)⟩,⟨Z1570,Z5189,Z1570,Z1570⟩,⟨(R u48 Z2364 48),Z6428,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3236 u55 55),(R (R Z7702 u25 25) u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4574,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1799,Z5407,Z1799,Z1799⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u117 117) u121 121),Z6734,(R (R (R u113 (R Z2521 u97 97) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u117 117) u121 121)⟩,Z3505⟩,⟨⟨Z1046,Z4816,Z1046,Z1046⟩,⟨(R u118 Z1962 118),Z5669,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u119 Z2821 119),(R (R (R Z7071 u13 13) u25 25) u89 89),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3759⟩⟩,⟨⟨⟨Z294,Z4074,Z294,Z294⟩,⟨(R u32 Z1419 32),Z5002,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2235 75),Z6145,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3093,Z7525,Z3093,Z3093⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4358,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1604 96),Z5241,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2405 48),(R (R Z6499 u25 25) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3320,Z7757,Z3320,Z3320⟩⟩,⟨⟨Z924,Z4666,Z924,Z924⟩,⟨Z1846,Z5464,Z1846,Z1846⟩,⟨(R u119 (R u113 Z2613 113) 119),(R (R Z6795 u25 25) u89 89),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3536⟩,⟨⟨(R u118 Z1139 118),Z4906,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u119 Z2017 119),Z5780,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z2866 u54 54),Z7101,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),Z3829,(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97)⟩,⟨Z1149,Z4912,Z1149,Z1149⟩,⟨(R u119 Z2023 119),Z5813,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2876 119),(R Z7115 u85 85),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z299,Z4094,Z299,Z299⟩,⟨(R u32 Z1430 32),Z5014,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2253 48),Z6162,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3103,(R Z7568 u85 85),Z3103,Z3103⟩⟩,⟨⟨(R Z590 u11 11),Z4390,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1629 32),Z5309,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2410 48),(R (R Z6510 u25 25) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3333⟩,⟨⟨Z932,Z4690,Z932,Z932⟩,⟨Z1854,Z5493,Z1854,Z1854⟩,⟨Z2628,(R (R Z6807 u25 25) u89 89),Z2628,Z2628⟩,Z3613⟩⟩,⟨⟨⟨Z179,Z3863,Z179,Z179⟩,⟨(R u32 Z1209 32),Z4933,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2065 112),Z5930,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2970 u50 50),Z7161,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z340,Z4158,Z340,Z340⟩,⟨Z1502,Z5063,Z1502,Z1502⟩,⟨Z2292,(R Z6354 u85 85),Z2292,Z2292⟩,⟨Z3130,Z7604,Z3130,Z3130⟩⟩,⟨⟨(R Z667 u73 73),Z4458,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1652 96),Z5342,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2460 48),Z6568,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3395⟩,⟨⟨Z992,Z4740,Z992,Z992⟩,⟨(R (R Z1894 u5 5) u33 33),Z5567,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2673,(R (R Z6837 u25 25) u89 89),Z2673,Z2673⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3884,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1245 96),Z4955,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u105 Z2165 105),Z5998,(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨Z3011,(R (R (R Z7434 u13 13) u25 25) u89 89),Z3011,Z3011⟩⟩,⟨⟨Z382,Z4222,Z382,Z382⟩,⟨(R u32 Z1535 32),Z5117,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u105 Z2340 105),Z6380,(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨(R u118 Z3189 118),(R Z7677 u85 85),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z749 u11 11),Z4526,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R Z1760 u97 97),Z5381,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2481 112),Z6672,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3464⟩,⟨⟨Z1027,Z4775,Z1027,Z1027⟩,⟨(R Z1948 u54 54),Z5620,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2776 118),Z6965,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3682⟩⟩,⟨⟨⟨Z282,Z4026,Z282,Z282⟩,⟨Z1369,Z4980,Z1369,Z1369⟩,⟨(R u105 (R u75 Z2219 75) 105),Z6064,(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,⟨Z3052,(R Z7504 u85 85),Z3052,Z3052⟩⟩,⟨⟨(R u10 (R u9 Z469 9) 10),Z4286,(R u10 (R u9 Z469 9) 10),(R u10 (R u9 Z469 9) 10)⟩,⟨(R u32 Z1577 32),Z5208,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2385 112),(R Z6458 u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u119 Z3254 119),(R (R Z7710 u25 25) u89 89),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4610,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5416,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6739,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3512⟩,⟨⟨Z1096,Z4859,Z1096,Z1096⟩,⟨Z1972,Z5706,Z1972,Z1972⟩,⟨(R u119 Z2833 119),(R Z7083 u85 85),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3842,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1172 u55 55),Z4917,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R u48 Z2035 48),Z5834,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u49 Z2895 49),(R (R Z7120 u25 25) u89 89),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z310,Z4110,Z310,Z310⟩,⟨(R u96 Z1444 96),Z5028,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2260 48),(R (R (R Z6307 u13 13) u25 25) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3108,(R Z7575 u85 85),Z3108,Z3108⟩⟩,⟨⟨(R Z617 u74 74),Z4410,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1637 32),Z5319,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2430 112),(R (R Z6528 u25 25) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3341⟩,⟨⟨Z941,Z4706,Z941,Z941⟩,⟨Z1859,Z5512,Z1859,Z1859⟩,⟨Z2648,Z6817,Z2648,Z2648⟩,Z3617⟩⟩,⟨⟨⟨Z183,Z3870,Z183,Z183⟩,⟨(R u32 Z1216 32),Z4938,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2073 112),Z5960,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2986,(R (R Z7411 u13 13) u85 85),Z2986,Z2986⟩⟩,⟨⟨(R Z349 u67 67),Z4174,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R Z1516 u85 85),Z5070,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R (R Z2318 u13 13) u41 41),(R (R Z6359 u25 25) u89 89),(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,⟨Z3147,(R (R (R Z7634 u25 25) u85 85) u89 89),Z3147,Z3147⟩⟩,⟨⟨Z705,Z4474,Z705,Z705⟩,⟨(R u96 Z1656 96),Z5346,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2467 48),Z6580,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3434⟩,⟨⟨Z997,Z4749,Z997,Z997⟩,⟨Z1901,Z5586,Z1901,Z1901⟩,⟨Z2677,Z6857,Z2677,Z2677⟩,Z3658⟩⟩,⟨⟨⟨Z247,Z3978,Z247,Z247⟩,⟨(R u10 Z1324 10),Z4959,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2176,Z6018,Z2176,Z2176⟩,⟨(R Z3021 u51 51),(R (R (R Z7441 u13 13) u25 25) u89 89),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z389,Z4238,Z389,Z389⟩,⟨(R u96 Z1549 96),Z5126,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2349 48),(R (R Z6406 u25 25) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u118 Z3201 118),(R (R Z7689 u25 25) u89 89),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z765,Z4542,Z765,Z765⟩,⟨Z1765,Z5385,Z1765,Z1765⟩,⟨(R u112 Z2485 112),(R Z6716 u13 13),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3489⟩,⟨⟨Z1036,Z4785,Z1036,Z1036⟩,⟨Z1954,Z5634,Z1954,Z1954⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R Z6984 u25 25) u89 89),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3688⟩⟩,⟨⟨⟨Z287,Z4042,Z287,Z287⟩,⟨(R u75 Z1396 75),Z4984,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u105 Z2227 105),Z6080,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3078,(R (R Z7513 u25 25) u89 89),Z3078,Z3078⟩⟩,⟨⟨(R u10 Z478 10),Z4302,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u32 Z1581 32),Z5225,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2389 112),(R Z6472 u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7722 u25 25) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z894,Z4630,Z894,Z894⟩,⟨Z1821,Z5424,Z1821,Z1821⟩,⟨(R u113 Z2557 113),Z6746,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3521⟩,⟨⟨Z1107,Z4866,Z1107,Z1107⟩,⟨(R Z2002 u55 55),Z5724,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7089,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨Z141,Z3852,Z141,Z141⟩,⟨(R u119 Z1184 119),Z4924,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2044 48),Z5852,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2950,(R (R Z7127 u25 25) u89 89),Z2950,Z2950⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4126,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1451 96),Z5036,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2274 112),(R Z6313 u13 13),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3114,(R (R Z7580 u25 25) u89 89),Z3114,Z3114⟩⟩,⟨⟨Z652,Z4426,Z652,Z652⟩,⟨(R u96 Z1644 96),Z5330,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2434 112),Z6535,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3378⟩,⟨⟨Z967,Z4726,Z967,Z967⟩,⟨Z1866,Z5535,Z1866,Z1866⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6821 u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3632⟩⟩,⟨⟨⟨Z187,Z3876,Z187,Z187⟩,⟨(R u96 Z1229 96),Z4942,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u105 Z2110 105),Z5977,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R Z2994 u121 121),(R Z7417 u13 13),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z356,Z4190,Z356,Z356⟩,⟨(R u32 Z1520 32),Z5088,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u105 Z2328 105),Z6364,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R (R Z7641 u25 25) u85 85) u89 89),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4494,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1723,Z5356,Z1723,Z1723⟩,⟨(R u112 Z2473 112),Z6608,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3451⟩,⟨⟨Z1014,Z4758,Z1014,Z1014⟩,⟨(R (R Z1922 u97 97) u117 117),Z5601,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u49 Z2698 49),(R Z6933 u13 13),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3665⟩⟩,⟨⟨⟨Z267,Z3994,Z267,Z267⟩,⟨Z1351,Z4966,Z1351,Z1351⟩,⟨Z2197,(R Z6041 u13 13),Z2197,Z2197⟩,⟨Z3033,(R Z7488 u13 13),Z3033,Z3033⟩⟩,⟨⟨Z403,Z4254,Z403,Z403⟩,⟨(R u96 Z1559 96),Z5148,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),Z6418,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3233 u55 55),(R (R Z7696 u25 25) u89 89),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z777,Z4558,Z777,Z777⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5397,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2506 113),Z6722,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3498⟩,⟨⟨Z1040,Z4803,Z1040,Z1040⟩,⟨(R u118 Z1958 118),Z5649,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u119 Z2818 119),(R (R Z6991 u25 25) u89 89),(R u119 Z2818 119),(R u119 Z2818 119)⟩,Z3735⟩⟩,⟨⟨⟨Z291,Z4062,Z291,Z291⟩,⟨Z1413,Z4994,Z1413,Z1413⟩,⟨(R u105 (R u75 Z2231 75) 105),Z6118,(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,⟨Z3087,(R (R Z7520 u25 25) u89 89),Z3087,Z3087⟩⟩,⟨⟨(R u75 Z557 75),Z4330,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1601 96),Z5237,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2402 48),(R (R Z6494 u25 25) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7735,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z920,Z4646,Z920,Z920⟩,⟨Z1840,Z5436,Z1840,Z1840⟩,⟨(R u113 Z2604 113),(R Z6790 u13 13),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3528⟩,⟨⟨(R Z1121 u54 54),Z4903,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u119 Z2013 119),Z5760,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R (R Z2862 u54 54) u55 55),(R (R Z7096 u25 25) u89 89),(R (R Z2862 u54 54) u55 55),(R (R Z2862 u54 54) u55 55)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨Z161,Z3859,Z161,Z161⟩,⟨(R Z1195 u85 85),Z4929,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2050 48),Z5870,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2962,Z7143,Z2962,Z2962⟩⟩,⟨⟨Z330,Z4142,Z330,Z330⟩,⟨(R u96 Z1458 96),Z5056,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2281 112),(R Z6338 u13 13),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3120,(R (R Z7587 u25 25) u89 89),Z3120,Z3120⟩⟩,⟨⟨Z659,Z4442,Z659,Z659⟩,⟨(R u96 Z1648 96),Z5334,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2453,Z6548,Z2453,Z2453⟩,Z3390⟩,⟨⟨(R Z988 u67 67),Z4735,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1870,Z5547,Z1870,Z1870⟩,⟨Z2664,(R (R Z6830 u25 25) u89 89),Z2664,Z2664⟩,Z3641⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3880,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1238 96),Z4946,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R Z5986 u25 25) u89 89),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨Z2999,(R (R (R (R Z7423 u13 13) u25 25) u85 85) u89 89),Z2999,Z2999⟩⟩,⟨⟨Z377,Z4206,Z377,Z377⟩,⟨(R u32 Z1531 32),Z5102,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u105 Z2334 105),Z6370,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨(R Z3180 u54 54),(R Z7659 u85 85),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R (R Z745 u11 11) u13 13),Z4510,(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5373,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2477 112),Z6628,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3456⟩,⟨⟨Z1021,Z4770,Z1021,Z1021⟩,⟨Z1928,Z5612,Z1928,Z1928⟩,⟨(R u118 Z2772 118),(R (R Z6948 u25 25) u89 89),(R u118 Z2772 118),(R u118 Z2772 118)⟩,Z3674⟩⟩,⟨⟨⟨Z275,Z4010,Z275,Z275⟩,⟨(R (R Z1357 u74 74) u89 89),Z4970,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R (R Z2212 u11 11) u41 41),(R (R Z6058 u25 25) u89 89),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨(R Z3046 u121 121),Z7495,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u10 (R u9 Z462 9) 10),Z4270,(R u10 (R u9 Z462 9) 10),(R u10 (R u9 Z462 9) 10)⟩,⟨Z1572,Z5192,Z1572,Z1572⟩,⟨(R u112 Z2375 112),Z6448,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u119 Z3248 119),(R (R Z7703 u25 25) u89 89),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4578,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1812 u97 97),Z5409,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6735,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3506⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4818,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1963,Z5671,Z1963,Z1963⟩,⟨(R u119 Z2822 119),(R Z7076 u13 13),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3760⟩⟩,⟨⟨⟨Z295,Z4078,Z295,Z295⟩,⟨(R u32 Z1420 32),Z5004,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2242,Z6146,Z2242,Z2242⟩,⟨Z3094,Z7533,Z3094,Z3094⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4370,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1605 96),Z5258,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2406 48),(R (R Z6501 u25 25) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3322,Z7785,Z3322,Z3322⟩⟩,⟨⟨Z926,Z4670,Z926,Z926⟩,⟨Z1847,Z5466,Z1847,Z1847⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6796,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3543⟩,⟨⟨(R u118 Z1140 118),Z4907,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2018,Z5785,Z2018,Z2018⟩,⟨(R u119 (R u118 Z2867 118) 119),(R (R (R Z7107 u25 25) u85 85) u89 89),(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29144 ok29144)
