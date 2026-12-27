import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s18636 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 7822176178857304195102) (lf 1597579) (lf 1597579)) (node (lf 1482805) (lf 16778215474) (lf 1482805) (lf 1482805)) (lf 8120901705) (lf 2105597)) (node (node (lf 927828394321764490) (lf 7527091336166825705524) (lf 927828394321764490) (lf 927828394321764490)) (lf 16980091061) (lf 1827033) (lf 3178821)) (node (node (lf 981886983952621706) (lf 17248600134) (lf 981886983952621706) (lf 981886983952621706)) (lf 118211393167559) (lf 17114456239) (lf 3375485)) (node (node (lf 101716168319113) (lf 107761669537806) (lf 101716168319113) (lf 101716168319113)) (lf 44535523106831) (lf 113643749955257345633878072) (lf 7379481334988652527632))) (node (node (node (lf 900812294652559497) (lf 8043699237328807100446) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12819292327) (lf 134153707094086) (lf 12819292327) (lf 12819292327)) (lf 138003676356811) (lf 3293453)) (node (node (lf 7674638256168252833928) (lf 9372080996614564446262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819325087) (lf 1990887) (lf 3490125)) (node (node (lf 12819095695) (lf 90169080578056) (lf 12819095695) (lf 12819095695)) (lf 128107668906183) (lf 7986913395) (lf 878294296514854936)) (node (node (lf 12483674250) (lf 127553684439066) (lf 12483674250) (lf 12483674250)) (lf 5436465229) (lf 68727732002907) (lf 7600959361861928157208))) (node (node (node (lf 1207006484530069517) (lf 9297942731852075089960) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 12416639129) (lf 14832853205) (lf 3522845)) (node (node (lf 14362787992) (lf 9298239990318203011150) (lf 14362787992) (lf 14362787992)) (lf 1564861) (lf 66528037642281) (lf 3539297)) (node (node (lf 160532187643941) (lf 738667308058443788) (lf 160532187643941) (lf 160532187643941)) (lf 50033081294923) (lf 139104933028083) (lf 918841538581725238)) (node (node (lf 1433647) (lf 135250937036836) (lf 1433647) (lf 1433647)) (lf 14027399313) (lf 1135045111048782010) (lf 9371657643955939688476))) (node (node (node (lf 25840603766799) (lf 9371909852132142661672) (lf 25840603766799) (lf 25840603766799)) (lf 16845889723) (lf 14967070927) (lf 3457325)) (node (node (lf 50029859676187) (lf 10335035418) (lf 50029859676187) (lf 50029859676187)) (lf 1614019) (lf 16980517069) (lf 3506545)) (node (node (lf 22542605918217) (lf 9076707888363561631756) (lf 22542605918217) (lf 22542605918217)) (lf 12249052440094493458444) (lf 13798732086666477846582) (lf 7895891089861657165840)) (node (node (lf 7583703081) (lf 135251071254566) (lf 7583703081) (lf 7583703081)) (lf 1540295950055702615) (lf 14093889002893308837950) (lf 8855337961075482624028)))) (node (node (node (node (lf 40133852274697) (lf 8043555122140730982430) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416622757) (lf 1126035154961088562) (lf 12416622757) (lf 12416622757)) (lf 14564384969) (lf 3350935)) (node (node (lf 9346855575561) (lf 9297996782744185028662) (lf 9346855575561) (lf 9346855575561)) (lf 9298010295745849426076) (lf 1810649) (lf 3342661)) (node (node (lf 10478164998020239958028) (lf 15570575464) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 1646665) (lf 139654084542638) (lf 3473789)) (node (node (lf 6789194545579406164104) (lf 127552879132686) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 52232104501263) (lf 136905775325369) (lf 7896107262643771342864))) (node (node (node (lf 13624254603) (lf 8043744273325080887326) (lf 13624254603) (lf 13624254603)) (node (lf 1515577) (lf 127556905664586) (lf 1515577) (lf 1515577)) (lf 1126021967399051466) (lf 3293455)) (node (node (lf 14295670937) (lf 9298140900131284402234) (lf 14295670937) (lf 14295670937)) (lf 17114325175) (lf 1908967) (lf 3539285)) (node (node (lf 1318945) (lf 9224119709167897591816) (lf 1318945) (lf 1318945)) (lf 114912455598217) (lf 7986896947) (lf 900827138327379996)) (node (node (lf 11879686309) (lf 9076897047244492931098) (lf 11879686309) (lf 11879686309)) (lf 7583965261) (lf 69827243630651) (lf 9298059816646293913624))) (node (node (node (lf 95118293049483) (lf 7600959370658021179432) (lf 95118293049483) (lf 95118293049483)) (lf 16711622837) (lf 14832803997) (lf 3178789)) (node (node (lf 10330573028833030774792) (lf 9372026969911710318676) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 2105535) (lf 1621357445551554600) (lf 3309923)) (node (node (lf 12080971941) (lf 7305658327697637818380) (lf 12080971941) (lf 12080971941)) (lf 1486246157188956235) (lf 139104933028021) (lf 1135023667417153620)) (node (node (lf 11879702695) (lf 909818389160411174) (lf 11879702695) (lf 11879702695)) (lf 64327672045637) (lf 14020102025499227619388) (lf 7895963154052764991516))) (node (node (node (lf 1215997190170869775) (lf 7822239238048180518958) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 1548349) (lf 17114587351) (lf 3473717)) (node (node (lf 6107160603) (lf 1157560355171254308) (lf 6107160603) (lf 6107160603)) (lf 1459212463857270853) (lf 16913400012) (lf 3211639)) (node (node (lf 89464347826477860678565896) (lf 137448349712396) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13758980293) (lf 136905775308983) (lf 9297843639466133225488)) (node (node (lf 11879702673) (lf 13153894450) (lf 11879702673) (lf 11879702673)) (lf 135804653068487) (lf 17114816735) (lf 8855364982673246896156)))) (node (node (node (node (lf 1188989886728896521) (lf 7822239229252087496734) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16443154597) (lf 8560199085085080240196) (lf 16443154597) (lf 16443154597)) (lf 16711885001) (lf 3514795)) (node (node (lf 79724190736521) (lf 9298086854736732602422) (lf 79724190736521) (lf 79724190736521)) (lf 8523341883) (lf 1777873) (lf 3260743)) (node (node (lf 14832345229) (lf 17249026170) (lf 14832345229) (lf 14832345229)) (lf 57729259986953) (lf 13577380161131920359472) (lf 3383707)) (node (node (lf 8560118009301034123400) (lf 7305658335394219212826) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13893198023) (lf 9445854497302812360920) (lf 9298239956233342550032))) (node (node (node (lf 1269899) (lf 9150566932148176764958) (lf 1269899) (lf 1269899)) (node (lf 8120639543) (lf 134155988795496) (lf 8120639543) (lf 8120639543)) (lf 1126021967331803290) (lf 3375385)) (node (node (lf 116560313417880) (lf 8855365006862502707272) (lf 116560313417880) (lf 116560313417880)) (lf 516153) (lf 2023655) (lf 3539287)) (node (node (lf 270353) (lf 108860778528776) (lf 270353) (lf 270353)) (lf 128107668906121) (lf 16846348531) (lf 1135014318951071772)) (node (node (lf 11611185293) (lf 891802890870865956) (lf 11611185293) (lf 11611185293)) (lf 7583965201) (lf 140204713140443) (lf 8855392002071987912728))) (node (node (node (lf 112711552868493) (lf 7822347321140702724136) (lf 112711552868493) (lf 112711552868493)) (lf 9150418326558640242840) (lf 1826911) (lf 3162407)) (node (node (lf 1777817) (lf 9372081016405773746266) (lf 1777817) (lf 1777817)) (lf 2105533) (lf 132506789159081) (lf 3309929)) (node (node (lf 161631296618535) (lf 909804095509250060) (lf 161631296618535) (lf 161631296618535)) (lf 927853687049044106) (lf 1135043461982863540) (lf 5829855753602429288464)) (node (node (lf 1564847) (lf 7305793449980110340134) (lf 1564847) (lf 1564847)) (lf 14564368581) (lf 16980599029) (lf 9297942725255005323292))) (node (node (node (lf 87420906365067) (lf 9298086850338686091310) (lf 87420906365067) (lf 87420906365067)) (lf 4094009373) (lf 17114587295) (lf 3522871)) (node (node (lf 102815008792731) (lf 111059332055090) (lf 102815008792731) (lf 102815008792731)) (lf 117111747322053) (lf 16913105068) (lf 3342711)) (node (node (lf 128104447402149) (lf 7231871352502177021966) (lf 128104447402149) (lf 128104447402149)) (lf 14027432133) (lf 9372063017957968363734) (lf 8043492064049366286352)) (node (node (lf 16174686381) (lf 13288128562) (lf 16174686381) (lf 16174686381)) (lf 1108007568621101254) (lf 17114783935) (lf 8855401011470265925660)))) (node (node (node (node (lf 92369178460297) (lf 7600959365160463040542) (lf 92369178460297) (lf 92369178460297)) (node (lf 11437512784544570728498) (lf 137452107808836) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 67626206978123) (lf 3293449)) (node (node (lf 6493974569610265067656) (lf 9298140897932261146678) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228243487) (lf 1712289) (lf 3162443)) (node (node (lf 10671579279) (lf 78074452492296) (lf 10671579279) (lf 10671579279)) (lf 119310502125765) (lf 1974449) (lf 3539327)) (node (node (lf 12550774923) (lf 10335174682) (lf 12550774923) (lf 12550774923)) (lf 14966972615) (lf 2056315) (lf 8043483061248158040088))) (node (node (node (lf 24740957921293) (lf 9372026940224896368670) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639529) (lf 137455329034356) (lf 8120639529) (lf 8120639529)) (lf 8389369941) (lf 3490073)) (node (node (lf 14429905049) (lf 8043708269816829296716) (lf 14429905049) (lf 14429905049)) (lf 1056825) (lf 16577781927) (lf 3440993)) (node (node (lf 1319057) (lf 137448081276936) (lf 1319057) (lf 1319057)) (lf 8560262138234951729288) (lf 68727597867093) (lf 981891932693938220)) (node (node (lf 1417357) (lf 108862657576996) (lf 1417357) (lf 1417357)) (lf 14027432137) (lf 140204578857147) (lf 6346391615862070296604))) (node (node (node (lf 918828891648401546) (lf 9298113868637915480104) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685107355) (lf 8523604055) (lf 3326247)) (node (node (lf 14564139161) (lf 10805673996) (lf 14564139161) (lf 14564139161)) (lf 1450145) (lf 1080992019110232232) (lf 3408241)) (node (node (lf 126455515512999) (lf 107761535320076) (lf 126455515512999) (lf 126455515512999)) (lf 44535388921925) (lf 2023543) (lf 6862873421732043227152)) (node (node (lf 3288719377) (lf 8560181054193896308774) (lf 3288719377) (lf 3288719377)) (lf 1098999269854716100) (lf 16980549821) (lf 9371783744745506291740))) (node (node (node (lf 113810124955787) (lf 9298122879135705120814) (lf 113810124955787) (lf 113810124955787)) (lf 12685107357) (lf 761889) (lf 3473729)) (node (node (lf 120409073901723) (lf 17248583748) (lf 120409073901723) (lf 120409073901723)) (lf 1630279) (lf 17114734767) (lf 3506553)) (node (node (lf 128105521160359) (lf 909805195020877838) (lf 128105521160359) (lf 128105521160359)) (lf 14832738445) (lf 9372063017957162926262) (lf 8043537100045640073232)) (node (node (lf 3691421747) (lf 1126010965704917042) (lf 3691421747) (lf 3691421747)) (lf 5973401625) (lf 1056893) (lf 9371927859933582409756))))) (node (node (node (node (node (lf 1589386) (lf 8043537107742221467678) (lf 1589386) (lf 1589386)) (node (lf 33538661834789) (lf 1126027458379579442) (lf 33538661834789) (lf 33538661834789)) (lf 5973286937) (lf 2105593)) (node (node (lf 927837190414786698) (lf 7600878312461798129716) (lf 927837190414786698) (lf 927837190414786698)) (lf 12684992669) (lf 1827025) (lf 3195205)) (node (node (lf 1286173) (lf 13557309514) (lf 1286173) (lf 1286173)) (lf 1035941177416278210) (lf 139654084739278) (lf 3391869)) (node (node (lf 128105521160357) (lf 108861181181966) (lf 128105521160357) (lf 128105521160357)) (lf 52232104534087) (lf 136905775554793) (lf 9371765723749927010320))) (node (node (node (lf 9597722763) (lf 8043708244528061857822) (lf 9597722763) (lf 9597722763)) (node (lf 16577454263) (lf 135253218738246) (lf 16577454263) (lf 16577454263)) (lf 122610245001371) (lf 3326221)) (node (node (lf 417819) (lf 7600977394952135344186) (lf 417819) (lf 417819)) (lf 17114325179) (lf 1892547) (lf 3391829)) (node (node (lf 14966579343) (lf 747672308289945608) (lf 14966579343) (lf 14966579343)) (lf 119310502125705) (lf 8255348851) (lf 878296495538143256)) (node (node (lf 1417261) (lf 134150754304026) (lf 1417261) (lf 1417261)) (lf 5436465225) (lf 68727732002875) (lf 7822320290746845429784))) (node (node (node (lf 1207006484530167821) (lf 9297978760649094119464) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 16711622839) (lf 14832853197) (lf 3359007)) (node (node (lf 14362787998) (lf 9372081009808703979598) (lf 14362787998) (lf 14362787998)) (lf 1564857) (lf 62129453998121) (lf 3162467)) (node (node (lf 160532187676709) (lf 90169349013516) (lf 160532187676709) (lf 160532187676709)) (lf 58829174317131) (lf 139104664576213) (lf 1144021519950659638)) (node (node (lf 11879702695) (lf 137449960325156) (lf 11879702695) (lf 11879702695)) (lf 16174948497) (lf 1144052310303523002) (lf 7379454319987958022172))) (node (node (node (lf 43432789811215) (lf 9298239969427482083368) (lf 43432789811215) (lf 43432789811215)) (lf 138001528610971) (lf 17114587355) (lf 3506477)) (node (node (lf 6107144219) (lf 10805788698) (lf 6107144219) (lf 6107144219)) (lf 1630403) (lf 16980517037) (lf 3539313)) (node (node (lf 57727112241189) (lf 9224281840953506480140) (lf 57727112241189) (lf 57727112241189)) (lf 114912724082885) (lf 13798705064518622036022) (lf 8043465042451602014224)) (node (node (lf 7583703057) (lf 137450094542886) (lf 7583703057) (lf 7583703057)) (lf 12618104422856315822150) (lf 17114816759) (lf 9298059818845317169180)))) (node (node (node (node (lf 40134926016521) (lf 7379481342685233922078) (lf 40134926016521) (lf 40134926016521)) (node (lf 16443187381) (lf 7453376426261984362564) (lf 16443187381) (lf 16443187381)) (lf 16711885015) (lf 3416479)) (node (node (lf 82209907429036952849072140) (lf 9371783759039157452854) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1564735) (lf 1810641) (lf 3162439)) (node (node (lf 10537361549) (lf 17248878696) (lf 10537361549) (lf 10537361549)) (lf 48933166964805) (lf 139653413453998) (lf 3506557)) (node (node (lf 8560118009301034123428) (lf 135249460641806) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 114912858300615) (lf 136905641238745) (lf 8855337954478412857360))) (node (node (node (lf 10403045515) (lf 9298122870339612098590) (lf 10403045515) (lf 10403045515)) (node (lf 3825655861) (lf 134153975529546) (lf 3825655861) (lf 3825655861)) (lf 999920078253801626) (lf 3440913)) (node (node (lf 14295670941) (lf 9371927876426256826426) (lf 14295670941) (lf 14295670941)) (lf 12819226783) (lf 16577798375) (lf 3359063)) (node (node (lf 270367) (lf 9127215112) (lf 270367) (lf 270367)) (lf 128107668906181) (lf 8255332403) (lf 927848736091652124)) (node (node (lf 11879686285) (lf 747687701452734500) (lf 11879686285) (lf 11879686285)) (lf 5436448785) (lf 69827243499579) (lf 7822347312344609701912))) (node (node (node (lf 112710479093899) (lf 7896107275837910876200) (lf 112710479093899) (lf 112710479093899)) (lf 12416524441) (lf 16980353229) (lf 3195173)) (node (node (lf 10330573028833030774792) (lf 9372081013107238862932) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1548473) (lf 1621361843598065704) (lf 3342691)) (node (node (lf 12081004709) (lf 91268860657676) (lf 12081004709) (lf 12081004709)) (lf 1486246157188972619) (lf 136905641074869) (lf 1135024766928781398)) (node (node (lf 11745419407) (lf 11140481062) (lf 11745419407) (lf 11745419407)) (lf 1531274456747122756) (lf 114852675792889672658288700) (lf 9297915703657241051164))) (node (node (node (lf 1216014782356914191) (lf 7600959373956556062766) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 4094124061) (lf 14967038111) (lf 3506485)) (node (node (lf 50031738740763) (lf 11141390374) (lf 50031738740763) (lf 50031738740763)) (lf 178125984563269) (lf 16913399980) (lf 3252619)) (node (node (lf 97318121824421) (lf 84671925010446) (lf 97318121824421) (lf 97318121824421)) (lf 112713566560397) (lf 140204310421687) (lf 6198808649475800924176)) (node (node (lf 16174686383) (lf 1044942872669356082) (lf 16174686383) (lf 16174686383)) (lf 14967038151) (lf 17114816703) (lf 9298086840443081441308)))) (node (node (node (node (lf 1188989886728962057) (lf 8043600158137004769310) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1098981675520925860) (lf 127556503011396) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 16711884953) (lf 3547567)) (node (node (lf 114908697059465) (lf 9371873831031705026614) (lf 114908697059465) (lf 114908697059465)) (lf 4228309039) (lf 2105561) (lf 3293511)) (node (node (lf 8117414157133615939724) (lf 7453115184498247565320) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 57729259970569) (lf 13577380161131920359472) (lf 3408255)) (node (node (lf 8560118009301034107016) (lf 91269800181786) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14966972619) (lf 9445854497302812229816) (lf 9372080975723843518480))) (node (node (node (lf 13624369291) (lf 9298140884738121613342) (lf 13624369291) (lf 13624369291)) (node (lf 3825639449) (lf 135255500439656) (lf 3825639449) (lf 3825639449)) (lf 6241869909) (lf 3408153)) (node (node (lf 14228553880) (lf 8855392028460266979400) (lf 14228553880) (lf 14228553880)) (lf 499745) (lf 1892551) (lf 3318163)) (node (node (lf 1319071) (lf 111059801817096) (lf 1319071) (lf 1319071)) (lf 8560262142083443769540) (lf 137455464251635) (lf 981891931754414110)) (node (node (lf 1417381) (lf 11006263332) (lf 1417381) (lf 1417381)) (lf 14027448525) (lf 140204713140411) (lf 9298113859841822457880))) (node (node (node (lf 112711552966797) (lf 8855364989270316662824) (lf 112711552966797) (lf 112711552966797)) (lf 1531963) (lf 6376087639) (lf 3211559)) (node (node (lf 12416393353) (lf 9372081028500401651824) (lf 12416393353) (lf 12416393353)) (lf 1515697) (lf 136904835670185) (lf 3342697)) (node (node (lf 161631833489447) (lf 9395650572) (lf 161631833489447) (lf 161631833489447)) (lf 981896882577490058) (lf 1117027414004367540) (lf 6198790635077291409424)) (node (node (lf 1433743) (lf 107763280150566) (lf 1433743) (lf 1433743)) (lf 16443449557) (lf 139105067245789) (lf 9297978754052024352796))) (node (node (node (lf 113809185431691) (lf 9371873826633658515502) (lf 113809185431691) (lf 113809185431691)) (lf 8389107741) (lf 778333) (lf 3350935)) (node (node (lf 120407194837147) (lf 1318962) (lf 120407194837147) (lf 120407194837147)) (lf 112163609419970) (lf 17114734823) (lf 3408249)) (node (node (lf 97318121824393) (lf 7305658328797149446158) (lf 97318121824393) (lf 97318121824393)) (lf 14027432077) (lf 9372063017957968363702) (lf 7379454313390888255504)) (node (node (lf 11879653521) (lf 1044943972181000242) (lf 11879653521) (lf 11879653521)) (lf 1777753) (lf 9445881521099733975230) (lf 8855419025868775440412)))) (node (node (node (node (lf 109961364504713) (lf 7822320294045380313118) (lf 109961364504713) (lf 109961364504713)) (node (lf 11437512784544570728486) (lf 111063962566726) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 67626072629275) (lf 3326217)) (node (node (lf 7674566190327676371080) (lf 9371927874227233570870) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8523341871) (lf 9445732885817342951584) (lf 3195211)) (node (node (lf 12819095707) (lf 84671522357256) (lf 12819095707) (lf 12819095707)) (lf 128106595147973) (lf 16175145169) (lf 878285499884830736)) (node (node (lf 12483674284) (lf 107762474844186) (lf 12483674284) (lf 12483674284)) (lf 13893165199) (lf 69827377979499) (lf 8043492068447412797464))) (node (node (node (lf 42333143965709) (lf 9372080983420424912926) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639513) (lf 137455463252086) (lf 8120639513) (lf 8120639513)) (lf 6241820701) (lf 3522841)) (node (node (lf 12215107736) (lf 8855392031758801862734) (lf 12215107736) (lf 12215107736)) (lf 401441) (lf 15503777959) (lf 3473761)) (node (node (lf 1351717) (lf 7453124193896525578252) (lf 1351717) (lf 1351717)) (lf 8560262142083443769480) (lf 68727597867061) (lf 1116999921515298860)) (node (node (lf 11879686309) (lf 111061680865316) (lf 11879686309) (lf 11879686309)) (lf 16174948557) (lf 1144052860663513306) (lf 6862900449926877265948))) (node (node (node (lf 918828892453707914) (lf 9371900844932887904296) (lf 918828892453707914) (lf 918828892453707914)) (lf 16845873339) (lf 6375989279) (lf 3424553)) (node (node (lf 1269787) (lf 17248124940) (lf 1269787) (lf 1269787)) (lf 2105521) (lf 1117020816129196200) (lf 3441009)) (node (node (lf 126456052383911) (lf 7453376395475658784780) (lf 126456052383911) (lf 126456052383911)) (lf 51132458688581) (lf 69827109511223) (lf 7379382255796850196496)) (node (node (lf 7583703087) (lf 111061815083046) (lf 7583703087) (lf 7583703087)) (lf 1761367) (lf 9445872513900345000124) (lf 7600959364060951412764))) (node (node (node (lf 113811198697611) (lf 9371909855430677545006) (lf 113811198697611) (lf 113811198697611)) (lf 16980091067) (lf 729169) (lf 3506497)) (node (node (lf 837756402579759242) (lf 13288128545) (lf 837756402579759242) (lf 837756402579759242)) (lf 179225630408775) (lf 16174932143) (lf 3187075)) (node (node (lf 128104447402121) (lf 9529868302) (lf 128104447402121) (lf 128104447402121)) (lf 8117504253868195217548) (lf 9372058511608756486326) (lf 9150341744470226436112)) (node (node (lf 63225610018867) (lf 15570108466) (lf 63225610018867) (lf 63225610018867)) (lf 5973385289) (lf 1056889) (lf 9298239962830412316700))))) (node (node (node (node (node (lf 1122313) (lf 9297915704756752678942) (lf 1122313) (lf 1122313)) (node (lf 64324987412517) (lf 1108019656671526962) (lf 64324987412517) (lf 64324987412517)) (lf 8120901657) (lf 2105585)) (node (node (lf 927837191354310794) (lf 9371765743541136310324) (lf 927837191354310794) (lf 927837191354310794)) (lf 16980091053) (lf 2105567) (lf 3227973)) (node (node (lf 10478164998020239958042) (lf 17248632906) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 1035945575462789314) (lf 139654084739246) (lf 3416479)) (node (node (lf 128104447385737) (lf 111060204470286) (lf 128104447385737) (lf 128104447385737)) (lf 43435743043599) (lf 136905775554777) (lf 7600959357463881646096))) (node (node (node (lf 10403029131) (lf 9371873817837565493278) (lf 10403029131) (lf 10403029131)) (node (lf 16577388711) (lf 137452242026566) (lf 16577388711) (lf 16577388711)) (lf 138003676356763) (lf 3211535)) (node (node (lf 12147990681) (lf 8043699252721969889338) (lf 12147990681) (lf 12147990681)) (lf 12819292335) (lf 1990851) (lf 3424597)) (node (node (lf 14966841503) (lf 7453232278088559411208) (lf 14966841503) (lf 14966841503)) (lf 128106595147913) (lf 7852679219) (lf 878300893584719896)) (node (node (lf 1351112876781576228) (lf 135250265948186) (lf 1351112876781576228) (lf 1351112876781576228)) (lf 7583965263) (lf 68727731871803) (lf 7896107267041817853976))) (node (node (node (lf 95117487743115) (lf 9371765736944066543656) (lf 95117487743115) (lf 95117487743115)) (lf 12416622761) (lf 14832804045) (lf 3490079)) (node (node (lf 1253401) (lf 8855401042256591503444) (lf 1253401) (lf 1253401)) (lf 1564849) (lf 1621361844068098120) (lf 3195235)) (node (node (lf 99517413531813) (lf 747674507313201164) (lf 99517413531813) (lf 99517413531813)) (lf 1486237360290627659) (lf 134706483601589) (lf 1135017070347386952)) (node (node (lf 11879702671) (lf 882796790993535014) (lf 11879702671) (lf 11879702671)) (lf 1744981) (lf 2072701) (lf 7600815248872875294748))) (node (node (node (lf 43433863553039) (lf 9372026945722454507560) (lf 43433863553039) (lf 43433863553039)) (lf 16845856923) (lf 14967070879) (lf 3522861)) (node (node (lf 50031738724379) (lf 10335821850) (lf 50031738724379) (lf 50031738724379)) (lf 1663171) (lf 16174915757) (lf 3195253)) (node (node (lf 57727112241161) (lf 127552744914956) (lf 57727112241161) (lf 57727112241161)) (lf 14027432139) (lf 140204444672215) (lf 8855121781696298680336)) (node (node (lf 11879702701) (lf 891820483057057842) (lf 11879702701) (lf 11879702701)) (lf 14564384967) (lf 140204578889951) (lf 7600977378459460927516)))) (node (node (node (node (lf 40134926082057) (lf 8043564129339985739806) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685058213) (lf 108864805060676) (lf 12685058213) (lf 12685058213)) (lf 14564368585) (lf 3449251)) (node (node (lf 82209907429036952849072136) (lf 9371846809433940754486) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228341815) (lf 2105565) (lf 3211591)) (node (node (lf 12684861595) (lf 16509747233) (lf 12684861595) (lf 12684861595)) (lf 57729259987013) (lf 1974385) (lf 3539325)) (node (node (lf 8560081976655523119240) (lf 137448483930126) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14027448519) (lf 136905641238713) (lf 9150485859658302554128))) (node (node (node (lf 1171595) (lf 9371909846634584522782) (lf 1171595) (lf 1171595)) (node (lf 3825655849) (lf 135253487173706) (lf 3825655849) (lf 3825655849)) (lf 1126021967399051418) (lf 3457297)) (node (node (lf 12080873624) (lf 9372080998813587701818) (lf 12080873624) (lf 12080873624)) (lf 17114325167) (lf 15638257863) (lf 3424599)) (node (node (lf 270365) (lf 1125974681821003784) (lf 270365) (lf 270365)) (lf 128106595131529) (lf 16577896691) (lf 954870333855924252)) (node (node (lf 1450157) (lf 91270471270436) (lf 1450157) (lf 1450157)) (lf 7583965257) (lf 67627146502203) (lf 8855364980474223640600))) (node (node (node (lf 112711552835723) (lf 8855337967672552390696) (lf 112711552835723) (lf 112711552835723)) (lf 16711622825) (lf 14832738461) (lf 3309861)) (node (node (lf 1253513) (lf 9298239994716249522262) (lf 1253513) (lf 1253513)) (lf 1548465) (lf 136905372803303) (lf 3178857)) (node (node (lf 1368103) (lf 882782497342373900) (lf 1368103) (lf 1368103)) (lf 120410416455883) (lf 139104664330421) (lf 1144052856904466556)) (node (node (lf 1433767) (lf 1044926379994791974) (lf 1433767) (lf 1433767)) (lf 1531287651155116117) (lf 14020102025499227422780) (lf 9371702679952213475356))) (node (node (node (lf 1216014783430656015) (lf 7822320302841473335342) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 4094074925) (lf 17114587343) (lf 3359031)) (node (node (lf 6107389979) (lf 17248337958) (lf 6107389979) (lf 6107389979)) (lf 178126521434181) (lf 16107798700) (lf 3277175)) (node (node (lf 101716168335525) (lf 90169483231246) (lf 101716168335525) (lf 101716168335525)) (lf 14832738507) (lf 140204310192311) (lf 7379400270195359711248)) (node (node (lf 11879686313) (lf 1126007667169984562) (lf 11879686313) (lf 11879686313)) (lf 16577716439) (lf 140204578693311) (lf 8855392004271011168284)))) (node (node (node (node (lf 110512261177481) (lf 8043618172535514284062) (lf 110512261177481) (lf 110512261177481)) (node (lf 1499191) (lf 134153572876356) (lf 1499191) (lf 1499191)) (lf 9150562459341049888920) (lf 3178761)) (node (node (lf 97316510998665) (lf 9371900852629469298742) (lf 97316510998665) (lf 97316510998665)) (lf 4228309023) (lf 1777825) (lf 3342663)) (node (node (lf 1302559) (lf 76974940848136) (lf 1302559) (lf 1302559)) (lf 99135754527527676485877768) (lf 1974505) (lf 3441023)) (node (node (lf 12550791341) (lf 9224119719063502241818) (lf 12550791341) (lf 12550791341)) (lf 122609439694991) (lf 9445854497302006923448) (lf 5829873772398985314328))) (node (node (node (lf 1663115) (lf 9371927861033094037534) (lf 1663115) (lf 1663115)) (node (lf 8120639541) (lf 137454523727976) (lf 8120639541) (lf 8120639541)) (lf 8389369947) (lf 3424537)) (node (node (lf 14228553884) (lf 9298113886230101524552) (lf 14228553884) (lf 14228553884)) (lf 466993) (lf 1892519) (lf 3375457)) (node (node (lf 1319069) (lf 127552476479496) (lf 1319069) (lf 1319069)) (lf 7969930299079227113608) (lf 2007157) (lf 981891932425502760)) (node (node (lf 12684992653) (lf 1044925280483164196) (lf 12684992653) (lf 12684992653)) (lf 14027448521) (lf 139105067229403) (lf 8855401009271242670104))) (node (node (node (lf 774704907479523466) (lf 9298086847040151207976) (lf 774704907479523466) (lf 774704907479523466)) (lf 67624193450035) (lf 6376087631) (lf 3227943)) (node (node (lf 14563877001) (lf 88520082333708) (lf 14563877001) (lf 14563877001)) (lf 1515681) (lf 1117024664621465800) (lf 3359083)) (node (node (lf 161631833538599) (lf 1125976880844259340) (lf 161631833538599) (lf 161631833538599)) (lf 981897982089117834) (lf 1135041812513849524) (lf 6346364587667236257808)) (node (node (lf 12819226791) (lf 8560172046994641551398) (lf 12819226791) (lf 12819226791)) (lf 14832804037) (lf 16980599005) (lf 9371765730346996776988))) (node (node (node (lf 96217938927759) (lf 9298113871936450363438) (lf 96217938927759) (lf 96217938927759)) (lf 12685107381) (lf 778329) (lf 3408193)) (node (node (lf 120409073885339) (lf 2105394) (lf 120409073885339) (lf 120409073885339)) (lf 116561655931074) (lf 16175128783) (lf 3424633)) (node (node (lf 128104984289447) (lf 91268994875406) (lf 128104984289447) (lf 128104984289447)) (lf 14832738501) (lf 9372063017957968232630) (lf 7600815242275805528080)) (node (node (lf 16174686377) (lf 13556596786) (lf 16174686377) (lf 16174686377)) (lf 5973401685) (lf 2105473) (lf 9150566931048665137180)))) (node (node (node (node (lf 109962438246537) (lf 8043681222930297585694) (lf 109962438246537) (lf 109962438246537)) (node (lf 12416639143) (lf 8560199086184591867974) (lf 12416639143) (lf 12416639143)) (lf 138003542139083) (lf 3178765)) (node (node (lf 7674638256168252850316) (lf 9372026953419035902006) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819325111) (lf 942187) (lf 3244363)) (node (node (lf 14966579355) (lf 738665109035188232) (lf 14966579355) (lf 14966579355)) (lf 110514274869385) (lf 16175145137) (lf 878287699444989976)) (node (node (lf 11678351498) (lf 108861986488346) (lf 11678351498) (lf 11678351498)) (lf 14966972559) (lf 69827377979483) (lf 7379454317788934766616))) (node (node (node (lf 42334217707533) (lf 7379472340983537303592) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639157) (lf 9224480056511715786868) (lf 12416639157) (lf 12416639157)) (lf 6241755165) (lf 3391773)) (node (node (lf 14362591384) (lf 9298122896727891165262) (lf 14362591384) (lf 14362591384)) (lf 1056817) (lf 1908841) (lf 3490145)) (node (node (lf 29140078370853) (lf 78074720927756) (lf 29140078370853) (lf 29140078370853)) (lf 8560262142083443753096) (lf 66528305913909) (lf 981891933230809140)) (node (node (lf 12684992677) (lf 127554355527716) (lf 12684992677) (lf 12684992677)) (lf 14027432081) (lf 1144052860663513274) (lf 8043492070646436053020))) (node (node (node (lf 918828892453732493) (lf 8855401018067335692328) (lf 918828892453732493) (lf 918828892453732493)) (lf 138001394393243) (lf 8523603999) (lf 3391789)) (node (node (lf 2080612379) (lf 1157509776159227918) (lf 2080612379) (lf 2080612379)) (lf 2105505) (lf 8255266891) (lf 3457393)) (node (node (lf 126456052433063) (lf 108861046964236) (lf 126456052433063) (lf 126456052433063)) (lf 42336231399437) (lf 66528440148023) (lf 7526956208386795044880)) (node (node (lf 3288702993) (lf 127554489745446) (lf 3288702993) (lf 3288702993)) (lf 65426915254343) (lf 2089087) (lf 7822320292945868685340))) (node (node (node (lf 113811198828687) (lf 9298239972726016966702) (lf 113811198828687) (lf 113811198828687)) (lf 12685058221) (lf 106390194915959185433296928) (lf 3522881)) (node (node (lf 981871590655615114) (lf 13288874054) (lf 981871590655615114) (lf 981871590655615114)) (lf 179226167279687) (lf 17114652879) (lf 3219847)) (node (node (lf 97318121808009) (lf 1125977980355887118) (lf 97318121808009) (lf 97318121808009)) (lf 1695823) (lf 2039929) (lf 9297915697060171284496)) (node (node (lf 7717953587) (lf 16375513138) (lf 7717953587) (lf 7717953587)) (lf 8120901717) (lf 1056881) (lf 9372080982320913285148))))) (node (node (node (node (node (lf 22541666230281) (lf 6862963501421172195358) (lf 22541666230281) (lf 22541666230281)) (node (lf 11363716799950966136882) (lf 1126034055449444402) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 14564384981) (lf 3318163)) (node (node (lf 1187857) (lf 8043618185729653817398) (lf 1187857) (lf 1187857)) (lf 16980091037) (lf 1826977) (lf 3293509)) (node (node (lf 85837127663781805736280076) (lf 1126010965704917025) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1035945575865442498) (lf 131956832059566) (lf 3441021)) (node (node (lf 128105521160329) (lf 9224281842053018107918) (lf 128105521160329) (lf 128105521160329)) (lf 52232104534031) (lf 136905775456441) (lf 7822320286348798918672))) (node (node (node (lf 1155211) (lf 8043735266125826129950) (lf 1155211) (lf 1155211)) (node (lf 1107989974287311014) (lf 9224416980828165046342) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 138003407790235) (lf 3244303)) (node (node (lf 14295474329) (lf 9150566947541339553850) (lf 14295474329) (lf 14295474329)) (lf 12819292319) (lf 16242229442) (lf 3490133)) (node (node (lf 8191210140627843104910) (lf 91268592222216) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 128107132035269) (lf 8255365235) (lf 1135014318682636312)) (node (node (lf 1351112876781576204) (lf 137449289236506) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 5436465169) (lf 69827243630683) (lf 8855337958876459368472))) (node (node (node (lf 112709673787531) (lf 7527172394363048755240) (lf 112709673787531) (lf 112709673787531)) (lf 12416622745) (lf 16980353237) (lf 3522847)) (node (node (lf 1261056277933719577) (lf 9298239993616737894484) (lf 1261056277933719577) (lf 1261056277933719577)) (lf 1564833) (lf 1621361844068098088) (lf 3228003)) (node (node (lf 11544101029) (lf 7231871351402665394188) (lf 11544101029) (lf 11544101029)) (lf 1486246156383649867) (lf 139104933028053) (lf 1135020368882270286)) (node (node (lf 1450159) (lf 891803990382493734) (lf 1450159) (lf 1450159)) (lf 64327403610181) (lf 14020102025499227619420) (lf 7822176177757792567324))) (node (node (node (lf 43433863667727) (lf 9372080988917983051816) (lf 43433863667727) (lf 43433863667727)) (lf 1126004373065261210) (lf 14967038159) (lf 3391797)) (node (node (lf 3959676955) (lf 17248239642) (lf 3959676955) (lf 3959676955)) (lf 1613893) (lf 16980222125) (lf 3342709)) (node (node (lf 57727112224777) (lf 135249326424076) (lf 57727112224777) (lf 57727112224777)) (lf 121509793849541) (lf 140204444672183) (lf 9150269686876188377104)) (node (node (lf 11879702697) (lf 909834881834975282) (lf 11879702697) (lf 11879702697)) (lf 16577667287) (lf 140204578889919) (lf 8043699236229295472668)))) (node (node (node (node (lf 1188972293469110281) (lf 8043591150937750011934) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 16443220149) (lf 111063828348996) (lf 16443220149) (lf 16443220149)) (lf 16711885013) (lf 3482023)) (node (node (lf 82209907429036952849055752) (lf 7822347328837284118582) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4228341807) (lf 1810593) (lf 3227975)) (node (node (lf 12684861581) (lf 16509837430) (lf 12684861581) (lf 12684861581)) (lf 40136939708425) (lf 1657395039200477232) (lf 3359103)) (node (node (lf 8560118005452542083208) (lf 90170288537626) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 122609439695047) (lf 136905641107641) (lf 8855391997673941401616))) (node (node (node (lf 13624270987) (lf 8855419026968287068190) (lf 13624270987) (lf 13624270987)) (node (lf 3825655833) (lf 137452510462026) (lf 3825655833) (lf 3825655833)) (lf 1126020867820175514) (lf 3490065)) (node (node (lf 14228357272) (lf 7822347338732888768584) (lf 14228357272) (lf 14228357272)) (lf 17114325151) (lf 15638257831) (lf 3490135)) (node (node (lf 270361) (lf 107761266884616) (lf 270361) (lf 270361)) (lf 128107132035209) (lf 16846332147) (lf 963877533110681628)) (node (node (lf 12684992677) (lf 882795691481907236) (lf 12684992677) (lf 12684992677)) (lf 5436416017) (lf 114248139091603013226938426) (lf 7896161310237346398232))) (node (node (node (lf 95118293082253) (lf 9298059825442386935848) (lf 95118293082253) (lf 95118293082253)) (lf 16711622809) (lf 16980353181) (lf 3326245)) (node (node (lf 1515673) (lf 9372081014206750490710) (lf 1515673) (lf 1515673)) (lf 1548449) (lf 136905372803273) (lf 3211625)) (node (node (lf 30239724216359) (lf 891789696731332620) (lf 30239724216359) (lf 30239724216359)) (lf 981897982156300482) (lf 1135043461982863572) (lf 5756068777307456864272)) (node (node (lf 12819226767) (lf 1125991174495420454) (lf 12819226767) (lf 12819226767)) (lf 12544308438262711230532) (lf 14020102025498824769596) (lf 7822203199355556839452))) (node (node (node (lf 1216014783430770703) (lf 8855337970971087274030) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 8389107765) (lf 14966972575) (lf 3424567)) (node (node (lf 87421711769739) (lf 111055640870945) (lf 87421711769739) (lf 87421711769739)) (lf 178126521466949) (lf 138554572898476) (lf 3309943)) (node (node (lf 92919941079177) (lf 747675606824828942) (lf 92919941079177) (lf 92919941079177)) (lf 13758980237) (lf 135805189939383) (lf 7379409277394614468624)) (node (node (lf 11879686289) (lf 909835981346619442) (lf 11879686289) (lf 11879686289)) (lf 16577650887) (lf 17114783967) (lf 9371900838335818137628)))) (node (node (node (node (lf 110512261243017) (lf 9371783745845017919518) (lf 110512261243017) (lf 110512261243017)) (node (lf 65424633258023) (lf 135253084520516) (lf 65424633258023) (lf 65424633258023)) (lf 1794139) (lf 3211529)) (node (node (lf 114908697043081) (lf 9371909859828724056118) (lf 114908697043081) (lf 114908697043081)) (lf 8523341879) (lf 2105553) (lf 3457353)) (node (node (lf 10551960982613844549646) (lf 9224002615577585745928) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 114912455614661) (lf 1974481) (lf 3506559)) (node (node (lf 11745468555) (lf 891797393312727066) (lf 11745468555) (lf 11745468555)) (lf 13893197967) (lf 9445854496202495295672) (lf 7822122132363240767512))) (node (node (node (lf 1155085) (lf 9298239963929923944478) (lf 1155085) (lf 1155085)) (node (lf 3825541145) (lf 135256305746036) (lf 3825541145) (lf 3825541145)) (lf 6241820749) (lf 3473689)) (node (node (lf 14429708441) (lf 9298239987019668127816) (lf 14429708441) (lf 14429708441)) (lf 466977) (lf 16577781959) (lf 3408225)) (node (node (lf 1319065) (lf 134149546344456) (lf 1319065) (lf 1319065)) (lf 8560226109437932765320) (lf 64329148440629) (lf 1116999921246863400)) (node (node (lf 1548461) (lf 107763145932836) (lf 1548461) (lf 1548461)) (lf 14027448465) (lf 139105067229371) (lf 9298239960631389061144))) (node (node (node (lf 918820095555379338) (lf 9371873823335123632168) (lf 918820095555379338) (lf 918820095555379338)) (lf 67624193450011) (lf 6376054863) (lf 3309863)) (node (node (lf 12416393353) (lf 10805641224) (lf 12416393353) (lf 12416393353)) (lf 2105529) (lf 1117024664621465768) (lf 3285391)) (node (node (lf 100617059377319) (lf 7453367388276404027404) (lf 100617059377319) (lf 100617059377319)) (lf 1679437) (lf 1135043461982617780) (lf 6641512492847125954576)) (node (node (lf 11745419407) (lf 108862791794726) (lf 11745419407) (lf 11745419407)) (lf 16443416773) (lf 16980598973) (lf 8043618171436002656284))) (node (node (node (lf 96217938911371) (lf 9371900848231422787630) (lf 96217938911371) (lf 96217938911371)) (lf 12685107373) (lf 761945) (lf 3440961)) (node (node (lf 102815008776331) (lf 13154656324) (lf 102815008776331) (lf 102815008776331)) (lf 116561924366530) (lf 17114734799) (lf 3449251)) (node (node (lf 101716168335497) (lf 882783596854001678) (lf 101716168335497) (lf 101716168335497)) (lf 13758931085) (lf 9150697582724241866934) (lf 7895963147455695224848)) (node (node (lf 16174686353) (lf 1044946171204288562) (lf 16174686353) (lf 16174686353)) (lf 8120901719) (lf 1056895) (lf 9298140883638609985564)))) (node (node (node (node (lf 109962438312073) (lf 8855337962174994251806) (lf 109962438312073) (lf 109962438312073)) (node (lf 16577405111) (lf 127556637229126) (lf 16577405111) (lf 16577405111)) (lf 121510733373595) (lf 3195149)) (node (node (lf 7674638256168252850312) (lf 9372062982216054931510) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819325103) (lf 23757471850) (lf 3293515)) (node (node (lf 122608365592731) (lf 7453223270889304653832) (lf 122608365592731) (lf 122608365592731)) (lf 128107132035271) (lf 1990771) (lf 878288798956634136)) (node (node (lf 12483657866) (lf 111061009776666) (lf 12483657866) (lf 12483657866)) (lf 8191291231262545068174) (lf 69827377979451) (lf 9371765728147973521432))) (node (node (node (lf 1207006483456327693) (lf 7822203205952626606120) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 12416639145) (lf 8389369885) (lf 3490077)) (node (node (lf 117659959279768) (lf 9371909873022863589454) (lf 117659959279768) (lf 117659959279768)) (lf 96718788214909369626001440) (lf 66528037642313) (lf 3514795)) (node (node (lf 160531650773029) (lf 84671790792716) (lf 160531650773029) (lf 160531650773029)) (lf 1663051) (lf 13724918087124272185396) (lf 1116999922052169780)) (node (node (lf 12684992653) (lf 134151425392676) (lf 12684992653) (lf 12684992653)) (lf 16174948553) (lf 1144052860663316666) (lf 9297870667660967264284))) (node (node (node (lf 1171471) (lf 9298122875837170237480) (lf 1171471) (lf 1171471)) (lf 12819325083) (lf 14967070935) (lf 3440941)) (node (node (lf 32437673631771) (lf 10805690382) (lf 32437673631771) (lf 32437673631771)) (lf 9445588753034933305504) (lf 199019792785482) (lf 3482023)) (node (node (lf 1384489) (lf 111060070252556) (lf 1384489) (lf 1384489)) (lf 44535388872717) (lf 65428660084791) (lf 7600743184681767469072)) (node (node (lf 7583703085) (lf 134151559610406) (lf 7583703085) (lf 7583703085)) (lf 65427317907527) (lf 115457138711704186634616894) (lf 7896107269240841109532))) (node (node (node (lf 783713206245908618) (lf 9372080992216517935150) (lf 783713206245908618) (lf 783713206245908618)) (lf 12685058205) (lf 1827037) (lf 3547567)) (node (node (lf 981886983952629915) (lf 13288611910) (lf 981886983952629915) (lf 981886983952629915)) (lf 179226167328839) (lf 15503843503) (lf 3342715)) (node (node (lf 128104984289445) (lf 7453367389375915655182) (lf 128104984289445) (lf 128104984289445)) (lf 44535523139655) (lf 66528440393833) (lf 9371702673355143708688)) (node (node (lf 7717969971) (lf 16509747250) (lf 7717969971) (lf 7717969971)) (lf 5973385241) (lf 2105599) (lf 7379454321087469649950))))))
set_option maxRecDepth 524288 in
private def p18636 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17fc16e8497091a121416d82d105921ba401a8031005a06640cb842b0226027409380e110fe1e4c41d806111b91be629684ab094d0136550804d0dd11bd61eb80ae8dd318042ff874d0005191e171831d05e51606097823b080a031c37485808c7f1c2c075c6bf0c7d038607087f90fb203ac3e040e18dea205c07088aa8c27184c32346f581ca037c41a46f3863a006a23dc12f08f518d637b86348cef19dc15f46a78c0a2a72315c6350dee18aa308c6110d4d19c630986708cdb1c4433646e98df218e635f86388dbb0c3447c453b805e000a137c53b04dd1ad6302860109d518b632186b48c1f183c31646438e22190a36dcaa3073d02de05b80ae8d2f0b8417b4667806a000a23dc0cb08f6042232ec6fd0dd118f606680c0808b0114001463b886a0baa319c32d05e518361778435886a0502305c02d000517d6524849e8b47168c32e45398422052a289c49f148a0d1a249c2eb086a04fa23dc63d0e0a18ca200c60f0db90ff636f8696875b00cc00142558096000a11cc2fd046b0bb4053ca4d0d15014612a85ff0c06227c302889d0c0222842fa8493091a13ac274823508ee11ec1fe8401080a2254446879f05e20f6429a80a70faa09cc2e78703019a182c02886d90f06078c28942358c0a180427485ff0c06227c45085f50926123424282350a6a14e429d8895110a0f6405480ab06d21e7c3ea812f087e09cc11c860b0c7a1c0c08285cd01b610ac44d841b120908e62ff8603113e08ec0978633018d08d612a85ff0c06227c302889d0c0222842fa849705ba0b6c11a87d5025a10fc139863b0b9e0ad411c823b0e061c2c422879f0c16184436c863f0a2604241d683b1006e22343c18017014108d6302860109d213ac12a85ff0c06227c44e85f5046a160437986f50df2182c30686110e061b6c31c86670f3e04bc065800500a21e0c351c1e30762144a333c6010bfe22842fa80a7014a2254442843904df09bc2e74235847608d43cf80a5110918ee139843f0b02173c37985c98e0a1c0a028c49705ba0b6c02880a08a8b1a243278142897f29e40a944358c9a0f3e35986868797184c31d425584aa17fc302889d0c06227c25f888d0982211430088a10bea0b5c27584e91512221429d826f07960b9c178889507fa10e42e787070c1a1a941e743cb8bfe180c44f8605113a12fc44684c1108a12f424b8493091a0f6419e8017016509562ff8605113a180c44f84bf111a130442284bd0e86180424b849309d60f2c19982550c06180416d82d7094e154425d8145828a062a12ac5ff0c06227c302889d097e22342608845092e12f4249833d002e1e7c202823b002a1e0c1d881e30262001429a8601114217d424682dd05a21a8c2a2888504de032c31986350c16183433387030c5619dc10385cf0b92023c15f843f086a00dc12a87d51136222c07a81128d4717fc301889f080a08ec09885350c02228444a8439019618cc30586a307990f2e302860109d213ac2ff889d0c06227c25f888d0982211425e85f50926123424282db05ae0b9c1b482f10a9e155c44a852d0a5e051421481931136005418e878307e204c41d883cb112d1a0624f868115631bec3614aaf8062000a556c02b02012aae2588502955312cc1834aa7804a000a52cc35d14b12a960a88a738022194430ac6fb0c29196632c8a7305f92a8e01580029543181430084e8953f17fc236849a81ef0a8407b8126860f0b8c18344338866042254ec5ff0a092a6e1da80030af20b8419a4819826a09e414e82de869b0b841da8461152a206424d834d081a0bda54cc2f1088a0dea54ac44108860bda435c34d073d19d633a82be90330ed454a849a9017206403280631015206640c806110d52a5e17082f4952b0c641cf457985c6000a2bac575094215e2549c02500a91b0630986c0886711f431e87050d6d0f2e21983ca88a71c1432e43cb88a60f2a548c135089a014c08943cb87ea11f41e586b7151f1c1435146bd8c221af423e4a8d89020e7a350c6bf0d411c3e388870e8b2f134c2cb4a8b8a62129a544c14504fa084a543c27d03da0b7a542c4b503aa17ac2854a838bd61412540c20902da052253fc3851419299624f8a6502a101be03786270d1d234625984a6915b12c425346eb80de195632a86278dd6189a1aac2e506a91aae2f184b10af517862fb85e08b5b1c1431e45a98a220afc36e86df0cf1168e38286d88b431c44355459b8c0217fc2cd85a30b5216b4468459b8c0217fc2cd88ab0b4222b22cdc5a70b3622a2537ca6f05f529f6359869294f705440a08a7994be194253bc0cd015d294e52982fa8c13182432c4a758cb20bfc539c6090d29189637e862494e3181430184d509ae0c240af82fb02a229be34986b30cad29b60ca84ea868b0d141ab84e894b7296c24f469d8dd61a72535c8e7014623d2327c6090c9d298e302860114c529a63028601036613aa533c49f14cb194c37e86c494c70da42744a6182c6050252fc6fb0c91187637d861c8c0f181c1a44a45948a1a7252ec0910046020a52dc6c90d3e0d2a52cc34914af293c175469f8d661a7a303c69f093e181c3644a5585fe294e523869a94a30d241778a4f8d32293637d86809497008c0014a498d8a291e37e868c8d8f1b1c24f4a458dd61b1a521c6fd0ca5290630285ff039a141251fc3010665) (ReplayFast.packedGroup 6 0x1824369419784ca1212026c6a7009a1ad40cb85788ff30c343fc45458a8a0baa2b1c5210ac52bae0dc802703392ba62e486788d031a041764ae7806209940d04ae587de0c1a571c4bf027d2b8644586b90995294e529834695bf05bc0ac4add86ae144a531c3db14c52b6e186849295b300a41b78350832b0c340ca486b814e0bea0cac19505f51a9e43586a695af090c2ca42b5826211f433d860f0c6a023415a806095ab027404d81f3003d2b4e089827f01652b46224827902252b3e1558126898f15fc2634acd86121362565c08501022b260f480a0958f028c4f44ac5842e054a561c4a9094d2b0613e81e505bd2afe259830291cf085c4f448db91b6236416f48e391ce238c16f4a8383aa2a0a55ec57f09952aee1f880bc95731b1c24f869d14fa1afa54ec4af15392ade0518952956b028c4bd4ab3870a0d1a558c0cd00352a86051899a953b05c40ac4a99848a064254ac20902912a460c2832509b12a261968a96949f0e345274a878486164a18fc38d063e0c0a53ac30902be124a35fc3850d7e0bea364c3090d9129c6126859294df061c2c94a6b877e10341994a69895e29a246ec49f070a2372534c179043a056a531ca7d05f9188e25781c902ea0562020c2eb0082188c3444a5786fa0c2436f4a55863a2a5a527c317060529260b0813e948b17d417e4a41840a050a488c2e1094d242e066801e9203293c1a348ed861a0bf2474c57f0a7d226e1c28a55068d226608c807e8e230974388488d877a027a388c26305bd1c16106814a8bd317a428146fd896a07240b581588df7022402046c98d920c0a33bc167027d076e0ed86768def075c0ac46e986120baa2e9c52f0ba6170236fca57068d1b5617080028d9f0b8435d46cd85c612cc35d46c986fa0d1a35fc34706120d5c17946bb8a5e129a359c2e3154d1abe287840108f910ce096843283330ffc0cc40cb87fe032a2fdc5fd0e0916062fd858085ef0b8417b467f8bf21ba2137c5fb04dd180e1228a868b2f180c2cb4107825a041a082c12d0209177e2fb85de811f04c4047408b8262022a063c12f018d172e2fc85ca8b9f17e42e745c78bf2171a2e6c5f90b99143e2fe850e8ccb19fc33246418cfe1902339c6bf0d5d191635f86448c4719cc311461b8ce6186a310c6b30c41186635986188cc31b7c33046ad8dee1ab2352c6f70d4919be37b866e89bf1c4426f46b98dfa1b3a30bc6fd0c2d1ade37d86cc89bf1b5426f449f8d92127a23ec6bb08f919ee35c847c8cf31adc23e42bf8cf60afa300c679057d0236098808c822f04ac08b454d8c0215323ecc1390fb11d0e09c87428d4717f4351488785c22a5207bc13301ed1e0e1dc8a988bff091454440a18272028204dc1390135026609c8098813f04e404f42f385c20bca04ec1390139044e09a811286a30b941a8430585c60c12181c2e306050d3e172834e86a70b941a945958c0616522c9c6030b2516463018590824f04cc09345f38bfe17ca2edc6010bb512160138484867304e419c463385c218ca36ec28315211b1601a83548cb71bdc32d46c18a1a0df4283467d857e11f4360867c8d870afc33f867c8d270464040468d89660e6c183465382c6054a302c02b1135166e2cd8a3b0a5627fa2cdc5290a4e28022baca470c95125e361849e88f700b423d44858372067a16bc0a705f908d611a82fa85930c341764195814e0baa026c04d10d62904476404d9202125c2ff886b0c0a140c242850503a60e7c5358195122217fc43586050a060df428281c1009a074c16486fd0d8a226428f82d70c0a180424284e9093e1e0c2cd42d790d617fc30285050c0229b2164c6030bfe1a3432982ff0aea0552026c86b148223b42ff886b0c0a140c28281c106fa0134480886b14e1013648084970bfe21ac3028503090a14140e9839f14d601340cac6010bfe099444385be809b21ac2ff86050a060df4282848503a6125c1cf89110d6a242c026888d0d260bec53186dc809b21ac2ff86050a0a065452082c905ae089c281848503a601343c18aa0913321ac30185ff0ae615c444bc21507b6225a349c86b0bfe181428281c10d261acc32b815102c629a447446eb8dd60552314c6b30c51158e2bf85628aeb0f6c10a85748ddb05940a946d78dae1bb2443c42714d519260a18051893e2ac4324404d910e01343008051110e167c44c490594de055247cca430d0523d634082ee91bb29f417f48ab8232030a343c6b3061a1a1c17548a194ce054a435c86b113f128c001489b8232021244bca7502a9223610b88f48d971b2c24f488b8d8a127a444c3db05fd221e3008051110e1674444404d8b5616940264885861a0baa435c02d092e00d430286010bfe1214259839f0a12065c275484580c6019440647f9893e292417d40cb825a08dc06545438a86129a3ecc1ef01391e7e23483f08f27035c0594339878607dc04f4337866e124419c4783876621aa3a6c3b90886126a288c5fd0a211d0e1e0809c8e0b076c287454d8a9a111c2ed47038c0209242a485928dd309cc2e6462f8812119c1da849a8c5b11f4316811685ef139c17b4109826200ec21e810884e304b413880390211123632c815288f7072c0d042dd8636135216dc02700050b46066801880af0dac0148056833310ec23d40c98d7e18ba030c12f0191013635a804d0c02)) (q (ReplayFast.packedGroup 6 0x9c609c81330b3a037406f877104d61e6424a8129026a126430086c30cea0afc200870d0b5a18e4004881d0756183c138867d0f3610f421d87e700c2209c270800505e21fcc19e84bd0b5109c62ce80dd01be04cc09c877104d611cc28787f304e21fdc2e6859709ee13e4422882284e304e4099859d01ba037c3b8813509c609c43dc460f82520374135867507561804200860f027204cc2ce80df0ee204d4045803900761ee43f384e517c21fca1d5c1390266167406e80df0ee209ac09a83ab07621f9c3f984e50f7200e459145cf887e173a06ec59d0266037440a45a983c60ec42d447f3826604d43f980df105d229e24a82d50a2a16523fac59d0fea229a3fbc59d026604d43fb4bf18366066a3fac133026a1fd25f7c4b9094d2fb628085be97d712a44884bd1805a2f425f4c515095214125f3c5f317cb12c45e64be3872e0d522cec133026a03fc2ce4be183c6143a357c1e307621aba5efc185028d2b6e2c184d4906b160c26b459f82c62b6a2cec2c7059e0b5416c88e28b2f165c2d2859f1069165e2ce8814801318e420180088a97125409982370466200c407854b0b2d1ef624a82d502661c6438685df0ab2164c29a85470f792f5e24a848705aa0b1c2b2859517ae164a5eec1330e6604d4146829110262f6c07045cb8266037c09c877104d6125416a87030b2a2a1c3cd8833097a14d42e5870908021a8a5edc495090e0b5416385670b2a2f5c54347bd8b9620ca004c00900c1039e07387bc8cf719ec35683e090630f2c06347f58fea037c418479b81be10fc4194799826604d409b879b01be1e622d5c133026a16ac2cf87f68ba7110c2e94b8d979e2e325ecc4a3154529161868a4497af2c942f94bd5803e027a050c1ef01412f4e1b4835297a3074c0d0474d95521d3455f4bcf860a0ed41834bcd8a5a129a5e5c5310b852f2629785d10b812f1e35c864a966f13b459b84f0978b0c741824bc3878a02d25e0c4710be52efe0e781c505bd2ef618c8a9695f70bac1a182fa89ff2d8c27f8afa977712b418d84d889a7134c1994aab8bc62aaa5dcc133026e089405d4bb78612057c26d4bb591ae0c444844bb38612006a35ac1610d6a29225d8c30f092705842494baf8b0615425d6c2730b952eae2c184da9753091411e815a974f0c941814ba58032007c1e087d880830d74020462b847a0522046c0610c5602325d1c2e305ca119c1cf849107e12e8617082e30912122c1994b9f85c610241f84b9d85c60b941da839e97370b84171848309020cca5ccc35906b619ea0abc23f03ce055c0c84b7b881a101c182454d837a06ec16f43018502153217ac2e306022dec179844505e92e5e1cb8350972b18540084b93844205725c8c3c1013d2e3e0ad82a5047a01325c6c33d06092e2e1578b8988e2049a5c3c3b701412bd60d88af4970b06cc2764b1389562a2a57ac19d033e2c4c57a4b83855a0a8c57d4b8188da2dfe15485f296fb117c24d8409080e0bd25bdc62f08ce0bd4203849a96f31a5c1a982f3081a118422083b509351d3622f874c96ef0d741754b71836613c25b5c46b159d2bd60d88af516d62dc40a54b75838206725b8c27516e12dce259850692030d7448082ee96e3079c16f4b6f829609140a34181830205225b6c31305d52dae0d88af5048a052a5b3c089002127ce0b78b6683af12d40eb815c93d727cc18789ea96d3111424d4b67828e09f40a44b6587de03025b1c03506a1186e30d868896c30c3c1754b5f849602ea5aec4bb02b92d2e01681cb096a2d2c23d4b5b834209dc0ce4b59838607d40ac417b82f605623a6c4090e992d5e018826502012d560e68ae6969312ec5a44b53836e2d4612d819e969f110c1bd4b4982b22d240d04b4d806a12ec57d8b4b82b22d260ce829d047e2d025a2c1a11682067207bc1cd096a2d1c5a282a101ee06740ae8159043a2d025a2c1cd096a2d1c59681a1054e2d125a3c46f08e2142a5a2c031024d2d0e1be808701052d060f6827705bd2cfe14e81a0967b0c041cf4b3b827204dc0b78018967304e409981cb00fd2b9625b8ae4966f0a04270854d0d2d2cd627584ed05022cce22585da96630c3426482fb14fa1b42597c4bb06052cb60e684b502b92cae25885e30ae12ca65218a4705fa15740a94aff8142026c0f48afe964f102c2ca4b2589521aea2cbc24d0b2d2c8e22981a683bf077c287456d88d20aa42b685f296430da41a846a782ca132c3538152963f043c0564b1d88d603da58dc4a309ad2c6629888ac962f07345754b1586ee0bca589c0271623067414f819e961f12a428a850695831454276404d809a2b02388c04d0e211d36026874c8c5f0134317434d809a0d32301c04d0c05206602688188937013424d42df809a0b7a586c1ad03392296026819d02b205740d6823f05bd20263278140900f0d5c1be83508fef1fdc4194435886a0bb23f3c7e71042037c45247b98f72202407288069617024400d4b0984ca067a583c15f09951a4e01586929153149c24f47f79152037c3fb4b05804e0162581c05102812c061ae851295ff00b40ce4afd879e0bb240bc0250216016a314c6290c9916762ce881695f700d40d0436b80520dac1a84af9870a294a57bc35714a52bd60d8814695e70f5c54b4af182c60542577c16f028d2bb60b18a79827e1ad653c81508d4f) (ReplayFast.packedGroup 6 0x4c17680c516bf0f140594b59819a2e925a8c0ad016611240894b4d895a129a53dc16114f52a460e88a90969712d45ac85049693263c4e1841b13751c6633887189677113c575811283ef07dc04e4b39854a07ac16f4b2b88221642593c52f0aaa153c20882490b2917a625983990bd12c8e28a828589da13a414284470bb5163e20585850b1d2c761ae83488b1f163c20980c1017a0a9c1134b09847a090c2a84b038a2a140a57fca9705e6101c5b44afd861a2bea57ac21102912bbe085805a83bb17f40ee4179805a05e2419c2e51515173601385cc863f009c18f47b980661ee236cc0330db110be0188832864312b419041e3896e10ba0ebc1e303ad2b7e08580fa95b7108c1aa4acd85ca199a54ec1cd096a0562548c1c705bd2a0e00084a693e7105c2ddc5d10b7526d6189816716cd26ae0b18ae291d306cc29c439187222aa20bcc4af02f106c601381b091ab00b40cf453b85ca14ea453c52d175d22362e884f09053145426a46f78ba206e4278447b948e290c17d882902a105e60f181cb08f61bdc0ce826102f22d02357c30d0d4229f41e786ae84a3061c1284889880e15da435c30d15fa1a820b8c4af02e121162968bee8d47074c5e88b5b0d462fa221ec609087920d62e884e8906706dc12c819e905f145426c482982be2b32413c4851285208e11f8226904306e41b784ec8bb317642ab481d8ba2155240ac1c1161d204e0af8152901f26ec26e89c287d312dc1f446ab84021aac2a9480d864a246a004c2c7091e0b3c1338008883f0db420f80c8900714a44f047058346070457641af835e1c120b7cb3b02dd0ac60e682b08c2714b440145e18bc2045c30987189007160c2a946738ce619aa3fbc5830ae105be4f98adf02de2bbc0ad814903ca0a945d482de82e32a740b88149171e051a2d5cba9009906c657a81b10b551fd61248b268fe726943f3c527134d1f5e4e0852713851ef64ff852113f91a361f7868c8a8f08742a346418c821aa2364c3cf0d3e1b2417543e987d20e6418347bb8c7e03aa3dcc42706a510f60b1843c8f3709840d0479983a62baa3b8c6210c99020e0e980828e9b0df4444470b8e16125a386c0190e86007a1e5c3cb0e191cce0e6803a80df01bc17d470b949a2212383c5250a5628e2381c52513951b6621383548ceb0c3c33a46c393f614ac51a46af85f6201c44246ab8afa132a351c2a304cd1a860b1864d0cae10f609f843d15e105760ae823f02b119fe04880188cfb024402a41a787ce069a33ac86b16c1198e122818a8c6b05640ae823f032518ae4da81651355183e18782fa8c0f25ec295898c8c03058c0b389268b9b06ac0cf45cb821602ba02dc055111a016a2d6c21304fe02ba2d5c135027201521bcc1670282004c30c864c86e7058c581409786e6025c02c411186f2044402d45a9853a0b7a2cec0cd019e02e40ad815d03ce064a2cbc41b0c0d152e10e8b5f02b515262f185ba8a8f05dc0ad4511871a145c5b94501826e04d405644d183d2027a1b0c02706c111de08883d888eb178c2b94473861e0bb2190c32107ca0c1222cc163157908e6187823888a705845248151087b068c5ba443187220d443a68354885f0fbc182440591f20bb21d5c30d0d010e1e187816108690d860da8b50801310b4004431f8356071c0ce41dd82621aba01cc1dd00710afe1708b7c85632d245ae429196f20d42147c52111d1022e254808a851b08fc31540a181422bfa138cb4d16b909ae2558ada84af12ac41a418f887e2eb20c6c18f05a606320ebcb4b03ad078e0168b3881ef04cc07b41d98a621aaa0d3c5311655055e25a8a82821312b454840ed89660c7a075c43f0cfd03a625d830681cf12b45d340e3855e2f02070c4bb0609037e0188b0881bb2ca426540c9806a0d4a045c51509ad0186218847f085d0176066863d163a02ea01dc4b9044a057201cc03d034d00262ce800901da00242ce80e30b3a0024099813501d21eea004c13500121f5c2ce813301cd00262ce813301ba1e6406f80eb00ba09c4158825717ba1fd420280390fee1e6c33f87070c6a01842ce80dd01be04cc09c87710f3203ac02e82710562095c01c879b0fee19fc3858009103a1c24200828f101a0a344098005000e200c0ab84bd09a21a8c3f940398b3a03743cc80df01d601741388bdd0fea1014099813505220384147880d051a204c09c877104d604a427c87f3076200e43dc84e7104200ec21e81090dc2032435086bd01160d841c385011045042609c81330ee2023e1d88be080730ec401c81a70cc6114c06486d9011e14440028007097a055c401405d827204cc2ce80dd01be1dc409a85fd0bf21fcc41984e109c6208402e803b11a903ae09c81330b3a037406f877103b2078c40687f309f204e4099859d01ba037c3b881e30fe604d40ee87b909ca2084271879b0fee09ac2cb867f0e1603ac08442718266167406e80df0e6609ac3cc8129026a0b3c247827108ea11dc1fc83ff080a100c41488270fea20745eb854b01c21b0c3de85990b56151c2ed42718266167406e80df0e661e6409a8271045e08ec11988130fea203c5ed80e1057e1fdc3cd85ab0cfe1c2c380870f075611644148569114e172c3f943ab827204cc2ce80dd01be1dc409486bd0762177c3f98559114d0afe24a82cf091e1c0c2a48bcb0bb5))) (q (q (ReplayFast.packedGroup 6 0x18ea403ca7d079e0bec40382ea8c6f0c3431b4a3f9372081451049eb885e208a481c88505d618de189893087ef185c523831112060bea11dc167062205043258a470c2e1ae417e80130022132426583f70476031c04784010c6d0b5e18682d71109242656980ae920f0544481c0650021240653f898083d307a45c848fd83ea08fc16f43a786a20d3c01983a68bc309d414e826688bb178c282421b845a053c10d445b88ba019c2f04107887e09cc0834295852a116c08b48f784ce0a7c0ce48f3855a17ca301c29d0c05226e13d82de893b11bc23380bc857b127444d42b5856a0ae415e808c91d7128c26c84d503ce238e12682de91bf099c14f8aea91b70a8c5f345cf84e6173a46cc12d087e2ba407548d786562a5a1d3c465024d018e09583a700c6229622d862c9083104c127859283b717f40ed434185460d02417c275053e0b7a411c1cd034212d4596829d0add002625d815902b605240a382a500110ac601882b08fff08045af434d96422f4c1a680568fb31b64573842704ca2fb23ddc02d0242046403e81a116b6099a3cac4a9105d1dc608c80ba8ecf102c060462b8c5605840b389cc8ecb0fac247476393d60c4418989e48ebb03043acc46b07e11d5e23580ba8eab11ec34d438d871a123a227c44f024d18fe28c84ea831f18fc0c7454b8f760412141c1cd03ae03dc25a81a1033a05645c9854b0c05012606680ad00920a0c5a84753823202f23a8c829173a2c3a0bbc0cd017905ce0b9817705bd1c7e1d9871d864e0bca38dc46705e60ecc32d404585c62f7c0c280450e230c9400e46f5859609145a84661880e0fc22d5c3b5077e2aaa004c0090b55197e0048a908cb7002457f44ef801213ba223c009088d19660048b388b5300242d443a980120ea20b8c00902e10ac600482b088630024218454d8012153232ac009177d0bd600482f48c5f00245a2460380122d0215fc009057d09c6004827085230024148456f80122292026c0090099152600487108a030024317434d80120d3224dc009153d12660048602891f002424d42df80120b7a243c02f17c506ee0dd81f5028d10a624e8900878702743ec83c2866b1dc437d42d9805e2e5a16ac4fb09d90b3e0d98146858f12dc5e6413982c204de5398152826b05840a041338cb2055207ec84110aa019c4024009801223ca02bc36905e5002616a82cf0cbe0cd432d8bb911d619841708501042610a446b80091546237c02b813305aa0cd416786610a02084c170865b001204dc09a80af05e204e401880fc82730b3c24787b90bb62dc2099c2d5059e084c09c813505b20b1c179813302be17fc54988db01121264243849489330704018819c892b01b432a8150890f0e141b48902826712ac0a384e509b1015e46f88d711d60be424a848705aa04e4099813509320b644848bb5067606440b287730ffe022403188d91092015c1cf400996320022214c139026604dc05d80bd003208541ed81850a910cd632f82f9066a10a2246c16102a10cd60998137017602f42b4856f07b608545dc865f05f204d4475848d066a235a32dc65b0cbd1a9e18d8a968cbf197c47e4661892a123c1ec8135026e02ba32fc2e305aa0b3c16c82c701462abc4714009890e0022246c133026e02ec05e8215044a0f6c1f788eb11fa04e409b80190036057c184848c866b1bd447e8005092a126419a88f7061e12340af816509b6242232dc2f9085116ce18885a58afe1a9a2a4c2d502720b6409b815f03222ecc2464429892a121c0998137157503f62438133026a123c07e80fb04ca10a229ec5310a91142606883d3015d13be1e883d5093513860f6819082fb05f429e802089830d74528448b88222a1a23cc409147d111e20384470935113e15380c0868316cc2f942bb87660ade1bd844b09d50ace512841b133909be17283ac82d303bc09341298612007a03ac48b0139013e141804f00ea122c0894075809e1f6200ac0cd00ea00c4013802d025205a4095812f02621d440fb801515aa122c1de81a582260a0c14384ee802b04ac09781310ea207dc00a8743174a0b34089844d089e13ba0b4c12900ea00b40138031006a03340978131054e2e2c093847f090611942378ad302262b441668287013a1da42df801b0ec61d7c3ac85a50f06241c1a0875c825301d4016802700620334097812d026204ac3ca874f054e2e2c09381f7090611bc04e81e90a1101d6066812f02621c7c1538169090a06840cf81b703ca04a416f823f0e3601d45ac41698e3e03340948169036e06e40d685a9034a03c456880b2834b04b409780cd04dd05a638f80cd025e04b40ce882302d20694137c71d0005069603a82a701e220640938243047e120c5ea808b1736000a0b4c0cd08f20aec15b82b3025e04b40948131000a1d3c3aa80f104f220642d48243047e1d5c3b38753027a069432f86610cb61c240b4826f09821da43b2844f09c22c140894823825e04c40f4871b8e36000a38fc12f019a04ac38f8002878707a40ce41f7878607da334c1a902fa051a2fdc2a710450ea614182df03da0ea229ec1ef028d0ea60f780188463058c186819516620bec11a83a90d161a5452f86b70c120504265815302a209b4118853d03f2081c33484010bf516a611e85a8888317445e485bd08c6110421541d583aa2e4a5b0c619079e) (ReplayFast.packedGroup 6 0x31406880cd0676246c1dc83790d2e081403b44318146263c05c899b018208944c9816315e2194452f8141069b080410280b300ef0f5c4d1403b8146263c12a899d001202e44cd82e1097a0f6c1a6830908120bf434886950dae1824578899300060f7c1f8803b044a12e42ce8b45017601dc09343df88120f6c25e847f09060fb419d89a5019a1d5c10a856313460f5c34b80af0743012c569434d87b6028c12a899d0172266c1798af3152e268c1e2820506e2196c1f6846b134a0a3c3728a470cba0bf42b18311042a246c17ac0cd0175095605180b913360bd41f283eb04aa0bcc1b8865a84ab0c2418e8317123613bc2478697089a095405742f59552028c05c899b0732017c184831709de1a5c18c848f089a0c74057891b04ab03140688379091e080422680b480bf0bcc54b83b309dd002605180b91336070402f899d00120bcc34b864706120c5c1e283d7123613bc4d183eb04aa263c102834d06f226940628ae508de02f212ac0a30172266c02f899d00121a5c179831709de0fac12a80a9041202f4060846f024a2b94074822684ab028c05c899b00be2674004869705e60c5c27783eb0c8e070425e8149029607b412a89a515ca00ec2378191019e02f212ac0a30172266c0a5805f133a0024323891b0d2e0f5c4d182f3061207042d2899316ba0884540854c8013028c05c899b00be26740e082e1097a09541e282f107ae078c4d189a5135215fc1a6898f000607641c8891b00120e8429f82010292052c05681ed019e064459780e107660bd21d0c3d71346070437286b9098e14342598a4f16e60e64277439185e20334379817d077a011c04e84ef07d6024a1a6c0a3040a0a3c373864f0282057c4068993050f12ec0ac4255814602e44cd805f133a2a5c5de8a5506120c5c48d825513461494143844d091e0fac0ec898f040a0de406280c1016608f42d641d98dba113417080030296012c0ec4287816a02bc10080c506f2263c00480130c2e186444586d1050d00260af81650012264a143c9a305c2132c2bf89a507de2c641c889a709ba267a12ac0a30172266c02f899d14aa246c54b830904aa02d40578201042203141bc898e84ab028c05c899b05c2113436e8539131e0a1c107825502250a1e05180b91336017c4ce8a551236059c54b8309038202cc06280130c321b44265857d0aae0a1c59d405f814602e44cd82e100be0d0e305896a850b12240688908812703340bb801b0246024c277405f8382028c05c899b05c2017c14283a1069a267c1c2851309ba269c575834306120c44179891b06e20d221a1c0a30172266c1708b19134a0bec34586950d6e18241ef8993042e0d0a1efcb19134a12d435d81591346057c55e434d814602e44cd805f006a0d321d0c0a30a3e14a445689a48693033453f4285814602e44cd83570d2e0f5c4d182f3061207041428993007626942bf8acd133e0e1417d868b096a1adc5838158850b028c05c899b05e60c240e082850686195c53e82fb06fa0e145b1899e8687054c329815f059e263a142c0a30d2e0f5c1708215042e269458c84b1050a145c27783ed168e030a0ecc27f022502e656680b881ef00d421840b98146267c0ec899d06860d244d285290172144c5b484968173028c4cf81d9133a0b8c26e89a70966129c05c839b17a2074c2dc850a8173028c4cf81d9133a0b8c26e89a709661aec4d182db06860d244d282e7097a0e844c981cd01ee2cb410a8511067a0f6c05c85630dde0f3c175830906262b5400d891a867b0cf418243a18146267c0ec899d09660d0c1a489a5042e0f7c2b183db15520e641d043df8dde1bc41e7860905d61bb40a9830912360f760af890a8743028c4cf81d9133a0d0c1a489a505ce12f45e78305067a0c2422785a5019a246a1a4c2e314ae12dc26e8a8b134d0d0e051899f014607644ce82e306ba0b6c49f433d82ee02f4068833c85af089401d8acf0185076605188e511c20c340ec89a50a520b5c3858497148a0d6c1ac8a4d0d6e0f741ef82ed17321af435286e1079a15fc26584c503c2143a16bc2d706ba24fc0138b170686264a16bc885032a0f3c1c2896b005a075c0e98993033a1a840d9898e83b3028c1a484dd134e12c42f18a8b00022d4c411899306860b5c0ca83db06fa076432c8aaa86870c341a1835d05f624fc53e81b10d42263a1a4c559061a028c47288e106920d5c1ad835d127e1a141d0852b0a4a269c37b89a287430c34176888b148a291c1fa83a08d0b028c34183cf148e127c17d82fd0a5614941be83db134e268c44685e30962076455581bf0cb3142c10f86588693028c442870b0d0a147c29585250d3a269c4d183490bc627ca52bc1e314ae2b925b4ca4d06fa0bac1848abe9027085440949a98a5214944d44b459726088415580ba901b058c0b08b45101a26825a2c15f02c2242c48d43a185fa0bec1758457074219ea5a0c1f902812ce606683c09663085c5714abb82c22aea57fc59d016602bc5d48afe8783007c00c83c1066516b62d680b295ff09fc1094abb842e12fa528c10b004a06e45284a9f8372205a51ec52b0a4a28f22d2c2170b4912fe25f814093d700c44f54a91870a0652543c2cd05a6084a374c513092e0df452686e9060529fe56a801a94e709945e84a51863e016a191c3e506460c1231dc31302ce)) (q (ReplayFast.packedGroup 6 0x165c00a827d0a5e153c124858508260afc16f85e70b7a158c13184430856165c29785d10a9e092400a8175108a13a42c282bf028a09f416f85e70b7a098c36e856308860e9c150882f077e0a2c2ac85350b32114422f80fd03b608b409583f5052e04b421d821b022e20ec43f88d300ce17f41d288a4822f17dc2ef87150e2e1ab432286bd07c60e041d28117106d086e44888c310e2177c38c821a82570fd420587010e1e190c33685a10bbe0a5414d812b022e06641f1821b070221ca14dc5f90f8220e42198824852b17e444987d508662272116c27d04920b7c1458535045a102c380870f0c86177c45f882d10f6019c08b422d90f220ac467829b1179076e13e824905be0a2c14a822d083a177c3f7887711962324139821b0cde04b40ed441d8e261c542e4866f04361f3c0758874852b225440888690536223a07ec41d0872177c38987170b9219142058843100a03f414a885488732184433885710ca1f341fa85f908670e9446c441d90b6200441f829b10a1104e1b2836d091e10842f28562857f00540f282be88230fd40cc440b8872171a0ccc5f90872066215cc48909220dea134c4430856120c1bd41998cf217242e341758a5e17442cb854f04920054000810784fa06b416f82610b7a0684079c2ad0099027e2f585bc802b14bc2e8854f0b2e092429a8599111a13ac1dd817505ca000417182e10816116c23084f708e20abc20e85c10ba60dec247842b006e0fcc209841101b61d4c07980c100aa146404f82df000a005413484cd020e1d143a487470e961c9c0cc843b08ae0e8c15c8432899b1cb4398872f0e521cac2fc84390b8e115c1d18ae8883b116c446817505ca1184157841c88c3174429785bd0ac6110c23280f90855116e29785d10a9e223427583bb02ea0b8c20585970ba214bc06180bd0826116c2de8519077d116e2b3851515ad102e205845b0ac615943cf445b8886117c2474175911a174427583bb0a5e153c2cb84610ac6110c22d858b099e1334247817508ca117c061445b8d4a1744297854f0b2e092458c8594852f1fac3fe87bf0fa21f4c14b845a8d4b14bc2e8854f111a11842b185bd09d60eec209848108861a94215836f121111862978461094d1a9621280f5091e104c057441d8b2e09d429785d10a9e13ac124841c89e70b7c1df82a1017d118e22b83a30bf22362230c5d109e613aa20ec51905bd05d62e8852f02ea118c2de83bf035a18fa0bac2490902158c5e482a90bca0efc56b82270a3a05d426c438b88c210741c5848e85230da4148468584c20b7a32dc10b15251966256831b09aa103c353439986360e62323c5d109d518be30e8a4d00860bbc0818bc2846708cc1e688310d5118a60fa818a8b77113c05e45a98826093c2ca429b8536116a2a0c0f1017d063e2ed8541094d041e0c781068b3b1024205882886c70d8c24745978a5e20722c8c163097d158e29785ba8aaf12a4581453f821602b229cc0f50161144625085528a1f14b42c18577098f0f9c1f6848e87330c14181871f06d50e361cc838c898b2f1438d8302897311241ec4339841a0b7a04fc339013e0ef4276447f8c0a1d34455417f82fe051a22eca390a4e28da218c38515ba1a5a1efc491151901f623283df085a0184017807d08860d421efc465159d0efe13a85a8874f11841d9848e872310442c9437983ce0b4c162862e86d7119c32d434f85c62d3218bc40f11110bc625587f6857f12c422e428f870a0bea142caeb104213ec56c42558a4215fc57041ff847a089c160821283fb13742cb41d9806205f60d982cf033e06740a58b6f03ce20ba05bc0ef016d04962948525146d03a62598303060e0c643b240b98cbe2b9a05acb6f0cbe0672049c0df0e0a2b9a03bc1ff03fa12fa034c16300af222c24b8a4314be2d040a9403b86ba1b7a004c0a30172266c004869706ee002414280a30172266c004869706ea028c25e80b9133600ec0048a970d2e0ee41848909091e033448d833b07d6076405a821100ee268a004c0a30172266c074800900ae267a004c0a30172266c1708003014602e44cd8069133a002448d831107ae03a4179835707a2049457c8092824b246c4d182e1097a13744d38b1506e22c64050802d127e26942c8896b0afe02243c640e980d2002405180b913360f4425e833b077e0bc45c2803a812700b44b540698146002448d80b913360f5c4d1806905e60c2418b84ef07d601de1cc80a315ca03a44d285a5132501a6178804707d6017c55f404789660c12004c03b014602e44cd82e1000600244ce83910c8d002605180b913360b8400183d50012011c178832909de00b44b5806906fa0e144cf834f057e11940bb406986120be403782fb022a1a440bb86d707bd011e051803b0172266c1708003019a0bcc00d817d077a011c016809c8077002405180b91336263c12a899d007601dc5798a971346081411d891b019a024c0bb801f003625ac08a815f010e0504314806880ef00ec051898f04aa267400480b9133612f41848077051e11fc2418481067605dc08a846f024604944b5806f070a267c1b583a7069b0bc4484428f814602e44cd898f04aa01dc1a6803b001210c44d28379078a0f5c27789a306520a3c48d86e702ce20221bcc697015e11341bb8ad2869b028c1a640778612028c05c899b097a) (ReplayFast.packedGroup 6 0xe444c7810708b508ce4d080091331041e29785d10d7608cc5848001020e2c44113439193260aec4c782150722268c4cc8205097e057c14b43918a5e17440ed829d1612089a15dc9a5075e264c4cd82bb131e0e444ce89a1134626640b1830d040a10e21c8c007078a26744d0816302260bbe10b89988577266c4c7899d1332085c15d82ef1346081455d84bf1236057c2028331019a1d7405d42ef800e0f1410b899f07221d04177868314861454562864702be06e43c1879487230d5c1ae86f7127d0aee25386bb042e268c10284bf02be267c28a8795011611041848391090a2f44124893f12d60d741c288810a8a220c0d182ba875f26941d7899305c61aec4c7845b9346266410b82050b222682228c15f0f290d9e0af8366888314542dc85b714da2fa21d7c9a50822264c4c789a31332081455d891b064a03f43ca8187075d10461718b24857f085c450429982c22282143c1cd082102760e684b505320afc143812b013910465f48411161d0d9e18487948093009c0668049015a02cc568819a85af02ec5b580c080f72d7457283ef06ce000c03d846f05ad10fe0af808a86371b2c24b86810c9e1adc1e286ab02810a5e3ca848b011509fe1088af3002e0a5a0c2c5ef17d1012e17080cd00060f5c34b8a77016609fc02541098636078a073c2e10df101e618e843e80e701e42bc4045830a039c02281090e2201cc0fb41f3956207cc485443f9562242c21f81f383e608fc0c5443f8af218f417a83eb02d10dee225837a88571224240842a887b06dc0cd4439957a2f1c0a04433948e290c17e8bb702a510762ba8142880b007c42084da80f30fbc572822d00f205da0c0c20903010efe25588330a6217442c1826b03b6229c26d851d077e09d412285730bce0b7a089c153061a1012025c44d0096044a20dca630cad104e20d8998882311b4208417b836605ea1c5c927126a058c490436787de030a1b1c3bd09a10cce1dc8332820b0d9c1b140c996c60e2c06440b78c82041203ac1b3029501c62bc80cd05ea242c53b801b016e2b4c03881f300e910462b58b7e881f272c0518992881723e45b6436d86da0d94247440382ca1322200c17f05bd0f8e1ab86fa83bb077432f83cb8b0e0ec60c3808a83bb2fa42f785f1173a077416f824d0f2905b61528b3e82d705ac0b682de875f164c420876681cb22e43f280e511450e9e0f688e2874b091412580b0873310fc2a541cf805e0b642438397088618140428123085907160e281cf009a20bc46a436f8a4e1374365436b961a0b7a183c30d05f61b042644169819a2ac400f81f300e2062c161824502d202b2178c1c10c090aa61548570857f15b45c08306856b193432b8452853f0a7c44d42ad8806031a0b9c1b5004e067a0acc17302b10a860128ade85370c4c5b34299897605d214bc3d701650a56500841b13e90a2e327843c846f23dc0cf41e1840a0782119c5510aaa103c56b422d87de2b940bb80cd08de113a10dc3b306d6119c59e41f1804606841b0865483c3059c0a041dd89461d420edc441000d0666255850e83270ffc119417b966e052a0bac31d09890516254859c826314b4178412f8a5228f2096c4b3149d04ae0e18b4a822f0ed423c40fd895220a207cc23f0c0503ce257817a81d712d40ea40cb8b0614b42a782810c2502fe2bb84690ae5027e2568398813b064c0c6823f16b9023615582a50175019e23384690a0501961e9800680c708fc06040538aea04fa010c425091d00565338652800f14bc0ba8007002a13d42534015800e165c00a81f10a5e17442a7824904fa0b7c03183bf054214bc2e88597002a09f42a78249000e07c416f80530041018e2e8852f013d014e156829f0b79008600a80070b2e09f429785d10a9e09240f882df0a2a17ac28584b10b521fd405f400d814a02ea003c1750a5e2b0c003400b88ca0a8407c8126800f174427481750b2e005413e852f0a9e092429a859901fa16542d487f5164e12441f9811701e604ac029836f0db21b740318007028a2e0c24c40078dba057c0108007001604bc0068067011a032c04e8457074606640328790813b1fa404e88c080cb04bc22b81990ff621f421d80650569032e3f888cd013b032c1e580ea811b1e3c3f688c7118a22ec1d785f90119019e00680668017057c010812d075e002c3cb87b10f661ebc3d585fd011b115c46c400b875e04c400587b70f6a076c3d6400b8016019e2618934800f1b74003812d0f461ea43d287a70f4204c40ee406383de027416f802f055e0212003c007096a129a003c12f0dba086c00382af044e0302003c00711661e1c45788b510da206c2fe843f00c5001e21d80070f1622dc458886f103e17e4031c29900c5001e2fe80070f021e143b783a50532019c3c4812f08ae18b2003c1e1046e001c40583b10119086e3b687e10fb61f7c3f187dd03bb0ec40edc457082105160ee81db0ee6213c425884d109210fc0a241db8436076c1d785f90b9e23643848401011e217422b885284371ddc3ba84630ef907763e287c30ed61f1c3e487cb08ae0e8c098819883b7216442f885510c610ec0a2c45703b904b63b0874f0ebe1d6c231876880a7005457982b900a602ba095c1170a5e05d427e84a6822f14bc2cb85d10a9e092400a80fd0fea16f42d4827d035a13ca07ec5d109d2)))) (q (q (q (ReplayFast.packedGroup 6 0x57c53c43039216204c31e42dd86ba0cd409f42b9800e0f1411a8309045901be0378acd00e208cc04989fa85330aac150406f841e2b3403882330a2a0a6417c897b0062099457380df032e10bc0e081d108c60c2418182b90aae053c28a838500de0e9408a869b0202105c2d8834485332b340388233041e1454254829913e21b3416e89e915ce037c0cb842f03a2068c4a9846306ba0c24192849312550c0e00385d10f0613a215cc3b5073e10942378b56853314c41a789f081cb12ac072420f959a27d20eec20f05bd0696013828a80a70e14186823100a60a3a0aac18b0e1904c61668a8716a103962c18131112e15ca03cc65f0f360b7a038cab5159a01c40a6826900f2028c0a789fb01ca0a3c34a828b00022c620a7c53103ba2b0a03cc071159a09a41c282f901b6053405189ff00f227ec0b180e5051e1a2c52f86b7027e2af411889fd01a227a2072c30913f60c3418889e912560b8404dc299000501e60518071159a09a41c282f901b6145404d851f0a5e110403c8953029e195c53e828f06121e5407e8303049a164c4f4848907be10ac15c835d034a03920a7c3a50c9627fc1c2832306120a3c34786910c4e1b5c0aa8215088a07040a7833c888b01bc036811501120bd4495432385f21e5407e815f049a164c1918150874b0e1452383a503ff0c24147409b89520e140a68beb158608b44f4800106120a3c11a8a7d078a0ad4003892b013603340ff80b2874b12a417c879501fa1454126859308f60c8e1ef8814845b2b0c3ca80fd00020de41268b5305be197c2f58be8843712ac5d5409b819a0bd431e82d717162e8c285407180e20dcc17182da80f311042424071956a01c41b98ab7045a2b340a683410646028c4ff89fb13fa058c2bf8079031a24ac04484b3025a086c04d8b2b0ef50e2e0a6816107150c8e1168321895a145416e4269814627d2116c531096e2442038cac706e6028c4a980a3159a25ec05180db13ea0d7436689fd04d227ec259822d13fe01c410084611256033419180ad097202ca038c1630b2218ec21c860d042a24ac18483c500e218f2134c6cd05c60d3c5898321088203b428a85e9091e175427584e90dba06b40db8269088a16fc5c585eb05be033c1d282970175118e3ca83a701f911864da861b16d9116e18881651549113e07b89b8886b243c33d442186d21ee21f5cb950d150fa63dc80df09ce1f621c1cb5305be195458640c98706032214dc16505350efe1878806820b04540bb40c9820a0322094c15f02510a4601a829087570584307830f120d0e8601a86ae871f0b940014383871e10843624373814627c21acc02d03a606721a0c3d7000d08ce0838232867703cc083846506750cf622d813e867712cc4cb41e3896a12cc4c84107895203ce119833b01e6041c0f18bea813b0274596433b820e26640ae8464844b041c03d810701e61b3c04f8225039a18d40d685190256066c2f4834109d50c761eb8af30d2e0c2457b40d195e60f5c36a804b0d2e0ee419d848901a20e84284429f853e0c1628a84ea844b0c745978bc5013e033400d8aff07d60edc277415d8506057454140f3860a03ca03dc2e3044a01ea182c733020d03ce07982328397072c0168b9316b615ba079c107133e03cc18289a51336269c26e899d11521a7c23181d706790d0e1c2860e860b03cc08382e3050d03ce18280f313350cf6559896a81e72674083899f02f225ac1c28463039a03cc33a891a860b041c17184a702bb145431181cd0882055c0ae819b036e0b7a143c4a703c70a1c5964107820e264a0f0c3770d2d014602881e0820f041c119410996461a5a083c1e3020e267c16389a7086a1374445849f148e1a7c084899d05c21afc1a142c785c22c62116c3ef0d1a08b45e783e901a2113c19e41e393360c140838559133e078c4c788e111ca269c4d084dd058e267421a8358858f268417182c7077e268c1b9899883c7078c4d3899d09ba10d4230802d0d45078e17189a709ba2b940f1837d06120b6c01d893e86b70df411843598e160eac52287f906b20d6c1fa83830cf5119600489a0886b269c2958998877f269c29189a2845b0fbc346822d171907760008b530a620d3c2f185150aae2fa40e981d1038e0f7c47581dd15350e6e263863c860b0c141194373840a0dca182c107060a263c4d18531094e00045a98999040a178c2ab8be90382071c0e98a7b03ba246a182c1071336263c2c180070ba20efc1e288a70612080421f8434820f264c08389a4853307cc14c4303952e03f43ca83d114e10afe26e806885330bd431e846b02d1041e083839b131e0a644cf87e7134e26844cc84dd02c60afa14cc99f0fce269c4cc84dd042e0a64450891b02be0cb448542f3818a186400942dd97760b7432c8a7084370bcc182821b06050e6e11989a5020e0e6c4c743dd8f2a29bc07e439b8736246c19682e10d76268c4cc8217040a0f7425f439b85c21aec4d18999040a2aea1a4c2db06910bbe1cd81d3161d041e4d289930466041c4cf87f3134e13741b7860905de222a230c49f0d3e25ac1c28ab316020d5c230446386ae0d74230c93f08bf06e4560445b8346066a202c21702a90ebe1008b6087230d7444242ef8cba0bbc0aac15502a607040af8be9011617742be8560820f2694083899285770d7454841078576) (ReplayFast.packedGroup 6 0xada0f1c07b02eb03dc06c4103820603fa064c30908c501ee03d89f1013a053405189eb03c5027601a828280f705d44bd807b09760b8c064828680f70b8c07b82db00e605d449589f513f603244a9846113d20ac403d809c82eb03dc25d82b1081503a61ba83d50d2d03861c680e8819305d44f88175019225ec0ae80f700e60b8c4f480d913f627d449584610879032625d809f019201cc09589108193038406441c381ee01ca0bac0a308220894138803507d2070c19e8b5302e9089625d82b1044910465aa899c8817028c0794405941e01144f44319945e0114500429581460a520eec4b501e5036618c89b2816302c410581dc81630f4c05885d901b20b7a1f2c7071402148c4fe43958a9a13b2017c42d005e120c1ca8aca863301144dd40e186320f9407042dd85ba18121dbc3b701410fbe0d5819c82eb29a4257817483d30ddc58a81b915d607a458243b586ba1c2a1d4ca4b12850dee2fa860e86d72a8c06843678a56270a1a7c65f06d50b7656486928257073454e863503da04ac2dc819a83ab059c189867716da004426480390b46023a022c33f05c6011c051833b00620b6c36a8943136e0d7402284b715162b944e1880f06fa14ac2894045808e011419a896c808b011c19f8045124227040ea80a3067600c436a89b705c60b6c4a1835d042e102c4de80ed056e068c37d861f1486197416e41d5808e0cfc05181d506750b7602389c1069e101215ccaeb1285011e234809f06ce013423484ad067e01141d48335076a05842338367067e011423484ad07520ed40b080a3067600c402682e308220dec16e82b909ba0ad41f783cf008e0b6c1848b7712d10dee19f82e3042e2b8c0d18515158213ac07682db06f50b7619f82e301da0b6c4b382dd03460ada208c367067e011423484ad07520ed40268a1909ba0ae21dac14d05c611bc49784dd05b60ed448a43a9869e11a21b3c367013e11a21b3c47908d20cfc19a847113a625d423583a913c6137420889d3095a0cfc359894b01da1b24044864d056e068c09f836700810ade28a82b7158110461ab835d08be252a1d4c33512ea037c20881a30c9a188435983a91295104606f8411034629044ef434f8a3e0d3a234c47b009a11a451a84dd092111a623d833f008a0e2c19a846900ee1224026849308cf119c4c64493809a0b8c03484dd1432118416d896888d30cfc022814d08de11a449a4491867e01141c58056891714ac49c447b88f61226037833c88f711e419f804508e227744e9846b066a25d42308a51129511861ae846088e30cfc2384479867e01144938471856211aa237c927009a24e2235c2f90146078a039c04500e60b8c001803113310cee17c833a83c7078c079446982c6119e26e8056808b01cc1508045067909a62958a18808b011408341d5856226b2039c07304d105d60ea82de80e701cc259817482b3020c02689bc80e7056403982e30966129c33481af030223a432f82df0a6609845f8415982b22b1c051846700e7036c039446794020b8c2cd81fd06ba10f6001802712a505560aa83990e19056605189b3009a272c25d81cd01d6056412d843c88cb285c29489e882db00b43a988ab048205b4113440b88161bb2229cb0f11e6155a222c35d03f9110600180a30062267a215c0a3133d0f7e1ef899e80a3149402843df814627221d8c14909c2052a097c12f0761072616f81c902b10ce619c814a876b0d7437443b18762148c2908a08876328142938a06808b0b8c0228002871704ec1c5415d895e0572012c02515dd0e6612586f484e709cc1cc427f84fe2bd2026c13b00990ea61ae86fa8107013404189b3054200221d2c2e31631020e02689b3074a26dc4dc808317a225b41c2819506ba209a1d2c04d13660b84557800881070994004404d81060134566832381460c8a1c1c02d03410dce0518232867b028c2324083867a0134041879912a5020e026802d159a27d404189fb05161a241c886d513d10d1606a8332867b01344f8833585c6182a192c2e311a10c8e5398232805700ac36a42ef9082022a041c08314e6013215cc16100af01dc02b41db9486297c2294083809a020c0cbc02d0da9020e5668233158e013401682b9159a08cc0cb80a31256058418782b514fa1864307801106fa021c0414197959a01340cb80cd005a2d4c0ed8b510426092612483b0824b04943de42b9809a0bbc56683730465076e016852f16a6076c5a8826104160e0a0f8c3db06120c0a0cbc02d019a024400c8379030e01c61b0868503e101360268acd00e208cc037c2e1155d0136037804d159a01c41198ae701be07040d18aed131101360378acd00e208cc0cb8ae701be07040d186b5009a2462150c0310af101be56680710466065c037409382360a82037cacd00e208cc037809312ca037c0d18ae703821ad4026891480df2b34038823306462b9c06f809300de284c0d181c106ba0c9449a80cd16b202340af84990c5e19440a8406f959a01c411980df03462b9c0e0806f05720134497816101120cd44808494866b0b8c5898b31142d0ae6566807104662b9c06f81a3006201bc1928579066a0e1402682b9126e081419e8142857314bc15c433d8c96053c1d24335809a24c2192c16105b901360668b59011a061c1d4804d01590c8e57381c101be068c35a893316b2)) (q (ReplayFast.packedGroup 6 0x39c24382d9039e110c03e802e81cf0e5c01980e706a1017e019805f06a9039e1b282dc80bf108c229405d92aa13744a84051836206bc0ec805d005a05a432a805101ce04c2028c05d00a207640d78169005a08dc0d4805e82d308241cc814880bf195416f81210109017602f8131035e060432f8bf1053a01740be40e783420a740734085805a02141db807e80bf01d41088051029a05a4028821100bd05a60d982cf166a07d454c413993e214ac51240ed8bb613aa05ac0cf0ee1029e00489e680a32b34028800913d206bc053832503662dbc32f8bf104c216dc31f82de814f27d40d8895306ba06bc05389f513e225ec1c2819513f6060c32f80b4814f00b40be405180a20024053833f036207640d980ed0679029e02882e3159a1102028c051014d04de4458a43093e29f446e81f1051d04c60d7866903020b7a073c1af0cd206041b540518012060c0d781d9159a06cc167808d00a22f7c0af82df04c22fc40e081510cae028c4cf896b133a29f45508343044902d628a8be902122c3c2f5839f07660e52024c54d0671002602480b50012013414180c8816b02d4024c049065627c2070c3d1177902d619580a70092060c0d780a3016a2672053c1d9067901260cb8048811b06bc0c180510caa0b7c13083828093002402680c903b2002402680c903622b34004804d0192012404689f5014e27ec4bd892b12a60594068c311069101260c0827f035e19a416f826100910236053833c80930b840668003011a012438685ff033502a62a68400814f002402680c9015200240c18309035e014416f8261014d02a6004804d019206bc0c1805105be098454b807517e202a404640a7859e2fc40af81c105560a940a8841b018502862f585be8013002447482e10c1600240a680a1059e03a40ec8075036206cc0bd837107322cd40dd81dd03210286004807500bf06cc28a8b3480a306a40bf400985220022025c0d113e9002614382e1001201445f289f5145a085c579830907ae0b84305804b130a24cc09c808903c2257a025c2e1000600c402540518012017c143814d145228ac4fa8205014e24cc11d80e901c2286a004c05f050e0b8402882f900120f5c5798be50612166c05084dd0862039c0b1888b0d72132c59482691315039e17c8269131102861708a35140228ec0b18ac50cae182c53e828f1319002602f814d0012039c14380a109ba017c1f286cb05c206944fd80a3155e2682004c0a109ba017c143805107160f94365888b14ca04c4145802d0062002449583f712f504c61c5805713f50286028805f050e0b840a68a351472280409880a1127104c6102823a80a3017c14382e100a22f942cd832b143e289415f89f080a3017c170814d00a20286001802701cd014602f828707ca028450f8a21144a24c44f884dd00a102861c5814d031a0cd418c804709ba27ec495897b0d960a2c0138031025a254c0308413014202243bc40a7814e039e170860b0262000c2418329015f05a40f982f4814f0b8416d405f850e0b8405383d715e6039c544830900be28b44fa8933042e058409b81530cae18643058013130a03140518089015e041c085895e80bf029c579830907ae2a243538beb01ce147c14382f300be061449c891909ba2ae20c2caf3064e03a40fe810903820f5c184818485e724c451189f102c2085c09b805f03d2260c044895c830b058453d81510402195c17980b2814f0cb414380a7145624cc074834d03fa04240e08a7b040a27d2084cb0f08da2fa2053c0a717d612a4143832d0a660e3426e80e9069a145408481fd06ae17bc0c283470aad0e365f585331472280449c820514f607040c280e906ef0d340fe434981120fac14740a7850e0b8404f860b065a260c498816113e228fc0a080a30c9a041c31080e90a2a029c21785db09d613a44ae81a307c50cb6170860b065a18cc1a483bd15610d1e0e0837d0eaa0d1a1bac42b13e90dae16f812105e90d361b8871c865703a4070c4b3025a03845bd8bbc80bf074c0748b0f17d20e7438f805f09350a1e06489b305070b8455182718146263a134c2e106d507fe037899e816b197c01880b5034206a412f82de827709a44f440478276011a0e5c1cb00f5075e08889ac8307060c54a411183ae01ea072c52d01c903264b68111137603242274111819226e419f80d8812f044404b839a82ab09640b940c980f607fc4d68acd13760e140ac8155138226cc10b80c882ab26b456689bb029e0562064c37301be2b9c21781c103a20324482413185c201ec00180cd069200c4098832d02a907fe56689b303fe26ec1b38385136e203c3fc8513137a0d5c1ae8ac10372250a0ffc9b306ce01bc4dd880f16920e1452d41fd89de235c24741e386221692036c38500da1254313815f0d1e07fc26c41dd85c203341a68348839314ac4b4415d96be0bb203dc9eb00f612d407585470392073414181b7009209d40cd412b8ba214f2068c52b145d029e1bb810880bf0cac02f409d8622284203dc9eb03ba01ec0f1897a80f7078c03d809d0256029c17082f913ea0f5c34b80d106ae12bc07386bb0b3607f4500412b813a078c03d812b014f24ac4f489f5061e0e14141802712a6183c0538b76825712d439989110a66057409542258146246a0f1c0a303bb02740ee407b80f6078c4dc40ed81da) (ReplayFast.packedGroup 6 0xb40e98b5b04ce048414e82f4825f273c26e89c88227005c08984dd15d6245a089caeb1225042e26e8928802f2b34085801700a2026a085c0171502005c37e8065039a2fc2032c25b0d09005e00b8065009a044c02680c9005a00240e98ae7066a0d640a281b901ae04ba032c01700ca042a0a2cb53069e0b1403c412f8c160e6400f83c1081a2e8448440b9843e0b5a032c111081e044403989d700e6037c2178ae703a202e403281111396044457381d301be068c4ed80c913be277410281430c96193452383cf00de2bf44e9406581ae14bc2e8834100ca082c2a883a70781042e0888923064601ec49340178216005c4938017009a044e48f806d1239042e0bc807a802f005c05ec5150a5e001c41a8647045a06e43c1401780e612a40a78067039602f406a801707b902f605e80c1054e0a5c0c38226802f005c17741078b5a0924059410582c616443ff811281a305bc08840b58a9a2f7a043c42113a501b60368077809a014406481d315ce09c2036c0b5010e137406880a3020e269c018807700da04140bd8a34820b13741ab8a9f12d101b626e806d06ae2b040dc896880db12a426e80a3134e04bc0e98969131a042c0dc806d152501de26e80a3134e00c4083835d028a04bc0e0817b146a263403b83850ab2085c33a80670dd6041449c417b8d0e1a820aec30516662b02097c4dd0146269c0838031033a04bc0d04109821217cc5f4414586ba1374083835903a62f44097c1a30b3e028c51a8077134e04245f4855904be17ca083c0511385034604384dd144902d626e80dc810f0144022407780a60b9c19f804d00a200a405180451476289451a810700ee263403680b5034606e44b4835d176224e40668086816b1454018819d033e196c15b84ed030a0ee42c380fc810f01340d181b912d20d745d8893916b229d400d406d8a2a10bc018808700da07040d0819d161a2bac12f874308c501de01881d306b22f4444c8b5b04be07bc16f821f0169014e0b18077008e01a402684dd01a2037426e8163067e01344c6805302b903760048a1881a3058c25e833f009a0d640d189ab15da04fc10a81c10c96291c19e847f02b902be51384dd143900ce1c9803315b5026e0ec840e810713744e74029896a00a444f807d8062103a017c9270c020342014c009096201f40288029005e26dc50b804d143205140d78a0f09ba239c00a402f805212a45094029895200a44fd84a3155e0cf2014c07d01060134258859b010601f425484b1096600bc0578029009a128406e815d01360a2c0168031025d057651284dd1435026e369868902c60c341c882ed099628b41e28b290c96026a097c04d067a27c40bd89f481bb058c026831b0d96127c186828b0d3e286c01882b3163902be25484b1096600bc03e84a3010600a402684b5074200d4350853b1446289430c8983053624c406e830900a202ba06ec03505161bfc369868902c6128417582ed09960d5c1e2857d09fe0d4c2a9854f04a6105c10085c50b22156c2d74029809a00a45118a2512ba009c145836f050a286a014c163009a1284186831b005225a426e83a112bd00a6186816301ba00a4403864d15b20d6c09f40dd861a058c013886b05160f1434a86890da62bec265809b145a2ca4325408380fa014425884a9094603244de80830fae03741d4408380a22b3404189ba81bb01f402884a9137a032425989b90a7626ec40783b4813729840b18201099615f4288407d896a128c4e9809b0cce276a017c4b5005e274c03e89db013712d425489dd0966275c251860b05b625d415d894a80fb00bc25a826f081d00be25984b1095212d4251802f00a228345098a17142a01f41848311013624ba03ec051136e013450c8a1302c62af412a86d309ba283c01a828a805f12a402884b3096200bc5108a37146226fc186804d02c6117451c83a11456137424b888b0d6e0372017c4a900a200bc25984b1094604bc0d2815d00fa270449081e3136501f61d08a2d00fa085c4fa415d861a01440d98a2d137615fc0b184cb08721b440668201079e05720d9c0510a760e8406441a580a212cc25884a9096a128c4dc8a231436058c0d281b30871069602883090c6e02be29d8285000602bc55880cd09062b52097c05102b204bc0d289b9144628941b7864f14c206ce10289f0834b01440ac830d034a0f241e381b314fa0f3c5bb81c7075203220e3c30d05f60dfc476845702c62bf412a890d086906ce19f80510da2127c26e880f08b228ea0d2c30d067e01441648683079e291c24f828f09ba203c4c6802d10d500be02884b3096212a44de8a33143e01342908a35036624d40178a2906de137432781a5093d00be25484b3143e24d4187828500a212a44de893502c201344b2802f131202240088619006a0ad20d9c4a900a226f40268a35096228cc29084b3143e06cc4b281c7035e28a20e3c35d09ba111428989a1070a2f644c441b3895201444de804d146a12c451985210966287c2518285145213745258137131106be2518666835314ac4f140b7816e0f320d2c161061e0ebc09a4145942e149c50c40678a2a12a40a2806707e1066e13c8022830b071c14f418187b610ca0bfc119010905ee1ae81950e160e140b4c4dd12f904c605181fe81cf0e2433d4023804619f203eca2d145628a42d98932805f))) (q (q (ReplayFast.packedGroup 6 0xf60ec803c805f0764017803d807a0322017c1d9022200bc041403d804a06e400b80050073074c0bf402f83b204444ed803903b204440128047002e001401e81b915ce074c4a589d712ea00bc4ee403d834610bc57381d303a202f4231830912ea275c4ef828f040a107201cc1d90222272a019c04d137500960ec8017006210bc08880df033a03bc16981d3019200940198515095205741828ac10b1a135c26a844b06ae057c11f83090772066401c812f056a18641e7801105d6023a01ccac106ae005c018819d0382037c07b805f06fa00e403a808f154900e600b82eb0cea0f3c15a89c6806706740e980c90382044400b8005031a18ac01c82e7016200cc14280f7066e1d8c41e803d056a25bc0448944807b005c1e783bf05d600f44a74033802e04bc53d82b502a218641e7865114be1adc524826d03aa00ca058c2e7002e02c409782b50c32004418980328163005c002828501ee026419b87630ee500e600b819d00ea0ad453e8039016203dc07a89e481630024058408f833a074c00b8005011e037404480b103d20172058c9ed09ba279a01cc19d03a6070400b800500722a9404780b103d2031c06ec16912f1031e00b8089051e2542058c977051e279a047c19d03a6005c14280f512ee02244a64075825e03d44e2403985f2005c3b1831101ea00ce50184dd13ed0096018819d01de074c16981d90222005c0028025050a03dc04c80f5016201d40c68337020a00cc4a3897113aa274404483110ee500ce0ec81110062067407781d3004a0a1407b80f501620b4c03a8105002e001419b818d013200cc4b9894901f62762019c1d9022200c40ce819f01de074c012828501ee03d405882d30452033c03a8105002e001419b818d013200cc06483bf061e19343b9879d107a0504136820101ba213404786e10dc618e433280c700720fcc1b68846820b005c0ec80c902ce277207dc08906261dca07ac36905aa2c82058c031033a070400b81d901be067c07781d301920ad41e78a7d14f60804012841f085e002406780750162176c27580dd89f61b1407a80ac816300cc20f82e50062067c0ce80df085e236c01480b10a2e13ec24786c507a614e2058c017000a03dc19b82e509d613b4281818f0a860d5c1b6837d082a0f6c17f8a1f1206283203ac0ef019e037c018819f04be00cc20f82e505a610bc28a84a902ba2b042c686f908a6135c26a836d0162140411f8540804b076407782d30452037c018819d01ba13740e980c9038210bc00b800500ea0ad430c83cf0012009407d8a290a2a12a40ae8ac10b1a0adc1dc84d481f7002400b81d9019205840a886510d6e297c53d820303aa25fc4ab808908b61014505407581de076408882d3045201d406ec031033a074c064811101ba03ec08880df010503ee00b803101be001403682b502c2137c4c386190c6200944b18089001e0ab400840dd802e00c406f80f713c60ad400b80dd077e2892077c031033a10bc32f40e78a920b7c110811b017603ec052814a81af03ac024c6fd0091029e2eb81bd041a0434144408b848e092c0a44085851a082406780ad01de02ea041c9e300eb13744ed406f8c0a2e1c44c4017802e01bc26e811300de005c03a84dd13c501be0378075159a276a037cacd010a035c045808300de067c0d181a1038201440648aed13ed01be05382cb0586022c06b8051010a03240848083159a005c073819d038201cc47888ef12f227bc4fb826715e2195c3288a7d14be1adc037816310d60c3409f823102f623b41fa843709920e241c086bd0dc2077a073cacd00a206e40d180a705960b0c04580d7010a03240848083002e01cc47888ef12f227bc4fb826712a2039c037c06f13cd039e14586d30d4229f44d58163061a21ac2cf88ed09960bec1fa843706be157407340a7811601440428109010601d4053834f0cbe0b14575819d03162d62053c051010a032406b8acd0116020c08289f7021201cc4f781b716b609ec0e08af10cae13c41e78357110a029a045c1090106005c0458105020e06dc13d8304820f197c08b4105833e06840db865e8117005c56680510212061c3ca808b0b1a0b2c0ae81b9020a0f2c420810681af01440848083159a005c0518233085e035c08b865f0796061c3ca808b0b1a21040ae81b9020e04163c18b2281af2b345148acd010604240988a0f00a2021403980c902c61a841458a7d0da6035c0d18aed038200a41838a1a81af014404280c901062b340b181090262283c0518233085e01cc0ce81c10cbe2bc43288a5f028207e406b81051435045e07c81a0821714b42c18613114e09ac05f8577065e111a084cacd1266042400b84dd00da24b2041cacd0216020c018823301461374107410b82162b3400b8083006208cc05189f88217042c00b811380da2802085c01700ea042c0188075159a13741ef410b8062044c4e7408380a200c403a801702161374041811381462652085cacd00a200c403a83de821301d456680170216249203ac0170222073459689eb17e2178403a40f997d20a8c1a781870116161c084408586b200b40e98b5b17a214ec00b812104be2264302811903de0b7c089808500de034c3a987710ada03e45f48117003d044e01b80910225048601681d316b62f4429d801704ce04840a28113006e02120a2cbd1002e) (ReplayFast.packedGroup 6 0x30a05dc25d04c602a205cc11d017502ce17080b1954600f2057c4f109d60eec5a740938a3e166c25b84a680b3024c0dc853f00b2196c40b8aeb06c6071411e87708127024c06780af04b20c7c16f40af819e024c0b985cd05bd024e12f80928043221c01040ad954625d2005c00b026d02760058ab8802b002c00a40978016130204ac00b14b10246005831c811f002c34040578016015a041c00b156502060058b1c80ff002c5804079801622a201dc00b007501a6005806880eb002c529407180161c2a037c00b11e901b600586ca80cb002c24b406380161b1a030c00b0695007600e82da80bb002c1bd4059803a2a9a027c00b0c91008e00e8a4a803f129425182a90aed00760d8801d00ba01844ba804f00460b8417182e501a6274c02c801f0612002c4eb89db13960e140d487f90dbe27741ab845e80b3013c06980af00b10186011806c80b3007402e840e809f017400e840f02aa013c16f80950356196a027c00104be0a640d040238002008c1b0831f00f1008e03080d3004603241708063047e090c11e801f003214fc02c8793015a12f41988449009e0f6429a806500de04f439f85810e4901be39085810e6d019639185810e75018e06982c305c6030405d87590eae101c2e5812680c31294251821f011e11d2011c06101a6008a030c00100ea0fbc0384023803a0174000867f00c20de4038821f0ee2103a00ec01d00da2f4418f80650046034c0418061034e018a036c1d30122000452e87bb00fd018e33f8b0b05c2129417184a30bc616ac269857280c3024402e867f1616018c5cf80c100c201b411340638002048c24e8080803b002c17082e305ca128c0648017003a166c03180cd00de028c07985cb078a027404b898113162634340836f061218240338302812f002c2cd80cd013a0b841718097026e283204bc00b019a025a04ec00b05c20b9450780978d0204a402b406f802e166c172897b13ea002c171813713e1018e00e805880c3034c031405980ba033402c806100de1d5c5cd823f003602540c5406f80ba0b8c5cf8661003602cc04a866280c318f42fd817680b3033417082e31672007c2408409081a172c2dd401d80ba0b8425282e30946007416082c3058a088c02c82130c7a0bd41f382af0ae6160c0c58b3880b30074111805900ba007416182c500de062c17084a505c6025c0308552812f017400e82c3058a062c11182e1094a0b8c2518317167101be00e8223094a128c0378583114e184c0858577017e146c223406f803a088c02cc2e1094a128c06680b3015a0c5c23b401d80b201bc04b806f00b2007416f827d0139007600e8001043e034c06083db033a091400f83090346080400b80c90286002c171864b14be291c24b82fd027102761408304812f033458f82df043e023c128406f802e01bc04e805d05c20b8c00080cd0a7e172c180809709d6087c3148a6b003d027602c805d05c20b8c04e80b1043e03340c585bb09020f02058c4a50946030c5c4857a813b01641f683e7024e033402e82e105c60f0405d821f031501be02c82e1094a0b8c25181bf05be087c069808f0aee02fc05d83e7024e02bc1e040618b1e2ce202cc09500b207b41684059803a00040ce40558016228200ec01705c20b8c0008061059a02540f281e703d6006400e805900aa0354199844d04ae03b2030c0b90162070400b80c905ca128c16f8155036a05cc079806104ea02f404e806e817b005c1728294817302c400b805d094a0f9405c81e7017a160c0c540b9802e181c172804b05c604e41c282e107ca02c402e80b90b1e160c59c40b985c212941718001017202f404a81e5003200741a28058817b0b7c0b9827b04ea154205cc1c10946135c27c80e481630b8425282e30946087c069808f0ae615dc05c84f907ce02bc58d83c0815f091429f409d82be02660058a64811f0b84171824d049e16242c383c081070934127867e80eb000432a81b50336067a037c73d0e6a04f439c40238046090411f867e80470a7440c82df04ee008a036c001054a0a9c03f405f93a6275c18689dc80bb128c06840498016127a020c11f01fd00ce5408048805f002c445401780a20134064400f93b60144019400b959a002c1ba802f00a2003c02e806d00be0324016833506b2074c0d180c9002e26c44d78941061e0d740208b430ce9017e017804d00da1374500405b849a0622007c1b90362003c02d804d06b2032202dc017090a06e4013800b000a0c7c1ac805b021e237a007c1b1001d0176004802f8016103c0178110807b01ec017c011004b0b2c06b40118dfa03ac16f821d096a03ac0b5815a801f002c088840e80172b3400b802f004a068c0028031085e06e40d6803d009a058452482b515c6192c53e8619042a290c0a881c1034201bc12f82df0016017403682171276258400480cf16ca255c1d5895a801700940d68031005e005c01e8161034629243258a4302a207040dc800500de003c004800a801f013400b808901ba01b44c2400b804a06b40dc8017000a00c4017803d02c2068c524864b148605440e0806f0132068412f8ae3042a0ad430c804d085e076408880db001e0044062830908c6063402f84b316ca02ec00580e301e21de4282877f0ed6138c2d382730ef9017e00b876300da017c04e8a0a80bf005c189830f015d)) (q (ReplayFast.packedGroup 6 0x62013c001000e004c026803d12660004009804901ee00d40078025100e0c2449a845100ad008e00380130002013429d804b1266009429d80271451004e0008051019214ec4dd800100a203241ac8bd104ee0cd400781d3005a01dc1b389210046250c1ae807101f226f2003c00100a226cc000804d000e003c009802d06b22f4429d81d3034609dc015803d0096008c01f835d0b3e00a2015c01306b22f4413b81d3005a0004026806d051624ac014c0f913f5009e000835917a209dc0e9802d009a03e200fc001009a2b340254013841e001c007892b12f6003400e8952801b0e14000804d005201fc1ae84290076065428f859b07ca0af41e283090d862b0c2c183db019609ac10d801f11fa15da003c1c3125500160038005004d001e003801300620034002800f000e00040268040802700140078001000e058402680510676004c0238a010082000404c844503822bac4a940138002001c0b0805713e9001e002800f000201440ba40058002014417c830f0026001c06489bb03a600a41ac802b06fa141c002835d0571001600282e700a2053458784e5137a0cdc0c68165108d00ae0008051002603241ac800713760c3c0dc894306ba01d2009c02b061e00040b0805f0c1e017433a868b0d2a10dc30a8a5f0c12004c09a813f02a60ffc117853704da07ec019405f800200ac031830f00c20bac21b802f0c9604d429b81610326004c30c86150cae1a2c246815305fa0a4c115855f03f60fd422b805e80c70c3c0008161148e185c52182fd0026054c1ed80c5042a0302030c161061e1a0c34483cf148e185c521864f00920bf40098153026a04fc29b83f508ae08bc2af81fb04da0f84339820680570c3c000802b04720e1c0b0808f08e608d434184570c2e290c009848d02a60fe411782930abe07ec02fc3e1043219c4358402b8002014406481d30572000402880c90052074c00389bb061e0d7417480750d060df435c8507161e143420189bc804f03dc007c001001200040a6802b00be009c030800f00010186006801d1261017e50689f10002053401588ff11f62574007804d144a018c024806d0d3a0f3c3278acd14360d745bb807f010201bc1fd84550746106433c847d151e0ff41e6820514c204d418a4039861610ec05b4033840e0f34308866a80370004028801a8023028c008402580d20002010c0090001006e0188372801b0034000401180b208ca006c06503b600ba000c00100220094006800080230444000c07d002200cc56689db00020b843058975070a0242000c9d302fa272c0088033159a276c010840f00be01640668001159a276c1ae803880030d744ba8001070a065404189e30076277434f80790612278413581f7003500e60198bd103a629cc12c81a900e203e44ee4021881e00cc493830f159a276c02f805900760e1401c89748023277c00889d30e0600cc56689db004200440cb89d2802301844ef87031396026c0eb8033159a276c03f8017070a0042019c03313ad01864a58059081d005e102804e800301ec00b800080bf01644a5404185c6024a01fc1c912a500f6245892a806f04440b640338542103a015c9b900a2275a008c1a306b225d2007c051027201344dc40078a760322000c40f000e0044007800102e2272a003c011000205c400780068023003c0888011000f0fa400340118222272c007ca73002d00065aa800f00220be45aa8001139500465aa8011001e275a008c01116aa272c5aa8011000e1ee41ab86d906fa021c0ca89dc80232d54007c051159a0564007400d80220442003c0591296001c4ed802b12ea00cc08a8001070a00344e9835d0106065434d862500d602244ee89270236060c05a403393b600ac4ba894b000e00dc0008385001a274c1ae8083032a1a644ee861d030600cc05d8102806f276c015897500020e1420b80610d36291c00689d305fe0d0c1ed8177124d00ce021803f034602245ef89268057252c00389db001a274c000800d06ba0be404689dd00be01c404a85251006105c09589de800f252c4ed81d7001a00ac4ef800713a500ae29282050055001e00383c5012e105c1328bc880570214027400180020b8c1d680010562276c02381d901b100064eb811100660004015803704c6170c1578aad007900de2138a1a8057129405840018002044419f803304c617ac542815709c6145c2de85bf094a109436d4001822212d419f802b006e00cc00682630082052c00084a70b6a046c5a280a501fd000654082c5058200040734041815e0282015c05912b90036015800900820b1c006811108420d040928067138e01cc1908923139a019452f8677010b068c06f406780820024015800d022210844ed804713ad00ae006802b01910106004800d022201041a089de80830034088842113b61c0c0158021813a25d2006c05108420b8405989db0682277c0068703013a02b2006c0b300a2275c07480e1025a123c08e804101d204b4070848f001a097401082df037617a2010c0e9025a0384247828d011602e2006c12d01c200840808085025a038401080ff008202cc1d2842100e6019c1d8822700190106074812d01c2123c010842100e6019c05982c3058a098c2f68041076206442df80ab05ee051a033c09f030602ec0748377014e02a408f85ed05c22c4c5f48067054a) (q (ReplayFast.packedGroup 4 0x34026813b13d200bc0288011080a003c507899b0006015c0b18161142624bc255800b000e2602008c2e500420014557899a801b0004004800c8007001400080510012000c4db400d800a000402889b6800700040048003000a27a2001c01100020024002800d1336000410b80050012119402a802d0026000c0008335001e085c028815f006e033448583db173e0c2424e82f10265004e0008009000a004c0b0892e802700040048217000a119402a400d801a00040048005133600c4000800500120e3c507400d8002004410b80050012119419f8047001a003c0188059002a260448089591426002c000800500a20534497816101120d2424a830903821e5407e8b0d00b5004600280010012285a006c00100a208ca003c0cd0ee21d4c10a8569030100160028001000e004c00c8011003601241e78051008a003c012801700ae057c00e8b77001a0c243ca8988803b2454005893c802f004c0008025009a0d640e981a3009e005c10181a300a20114007804914fa0cfc0518233003a24544b2811908fe2fa42b68176803b01241e7862106ba2ddc021803900dd006e000804d0b360f942958053146a160c21f805680230064003800100a20cfc0084019800e004c0118027003a007c5668001004a006c514805702be242c066832f0786) (ReplayFast.packedGroup 0 0x8009000a2b1c00280210002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18636 : (runProg 6 (evenMask 217) (s18636,get4 s18636 0) p18636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h67 h74 h75 h85 h89 h105 h114 h118 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s18636 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z5201,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1307,(R (R (R Z7717 u41 41) u89 89) u105 105),Z1307,Z1307⟩,(R u48 Z2259 48),(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z348 u67 67),Z5589,(R Z348 u67 67),(R Z348 u67 67)⟩,(R u96 Z1558 96),(R u112 Z2473 112),Z3632⟩,⟨⟨(R Z670 u73 73),(R (R Z6576 u41 41) u105 105),(R Z670 u73 73),(R Z670 u73 73)⟩,Z1796,(R u119 Z2833 119),Z3873⟩,⟨⟨Z1029,(R (R Z7130 u41 41) u105 105),Z1029,Z1029⟩,Z1984,Z3078,Z4816⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5280,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u75 Z1403 75),(R (R Z7779 u41 41) u105 105),(R u75 Z1403 75),(R u75 Z1403 75)⟩,Z2335,Z3378⟩,⟨⟨Z405,Z5707,Z405,Z405⟩,(R u96 Z1601 96),(R u113 Z2512 113),Z3677⟩,⟨⟨(R u75 Z767 75),(R (R Z6799 u41 41) u105 105),(R u75 Z767 75),(R u75 Z767 75)⟩,Z1852,(R u49 Z2895 49),Z4060⟩,⟨⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R Z7468 u41 41) u105 105),(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,(R u48 Z2032 48),Z3113,Z5013⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5338,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u96 Z1445 96),(R u112 Z2375 112),Z3458⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5833,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,(R u96 Z1643 96),Z2646,Z3764⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6948 u89 89),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z1873,Z2973,Z4480⟩,⟨⟨Z1148,(R (R Z7550 u41 41) u105 105),Z1148,Z1148⟩,(R u112 Z2074 112),(R Z3156 u117 117),Z5072⟩⟩,⟨⟨⟨Z308,Z5407,Z308,Z308⟩,(R u85 Z1507 85),(R u112 Z2429 112),Z3531⟩,⟨⟨Z622,(R (R Z6321 u41 41) u105 105),Z622,Z622⟩,(R u113 (R u65 Z1695 65) 113),(R u118 Z2774 118),Z3831⟩,⟨⟨Z992,Z7014,Z992,Z992⟩,(R Z1948 u54 54),(R Z3021 u51 51),Z4745⟩,⟨⟨(R u32 Z1219 32),(R (R Z7616 u41 41) u105 105),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R (R Z2212 u11 11) u41 41),(R Z3236 u55 55),Z5153⟩⟩⟩,⟨⟨⟨⟨Z159,Z5217,Z159,Z159⟩,⟨(R u74 Z1347 74),(R Z7732 u89 89),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u112 Z2273 112),Z3328⟩,⟨⟨Z354,Z5661,Z354,Z354⟩,Z1570,(R u112 Z2477 112),Z3641⟩,⟨⟨(R Z697 u10 10),(R (R Z6630 u41 41) u105 105),(R Z697 u10 10),(R Z697 u10 10)⟩,Z1818,(R u119 (R Z2837 u117 117) 119),Z3877⟩,⟨⟨Z1036,(R (R Z7152 u41 41) u105 105),Z1036,Z1036⟩,Z1995,Z3088,Z4862⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5298,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1413,(R (R Z7797 u41 41) u105 105),Z1413,Z1413⟩,(R Z2342 u105 105),Z3388⟩,⟨⟨(R u74 Z501 74),Z5745,(R u74 Z501 74),(R u74 Z501 74)⟩,(R u96 Z1605 96),(R u119 (R u113 Z2602 113) 119),Z3715⟩,⟨⟨Z777,Z6817,Z777,Z777⟩,Z1857,(R u49 Z2908 49),Z4152⟩,⟨⟨(R u85 Z1122 85),Z7486,(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u48 Z2044 48),Z3120,Z5019⟩⟩,⟨⟨⟨Z281,Z5374,Z281,Z281⟩,(R u96 Z1452 96),(R u112 Z2387 112),Z3488⟩,⟨⟨(R Z590 u11 11),Z5849,(R Z590 u11 11),(R Z590 u11 11)⟩,(R u96 Z1647 96),(R (R Z2651 u50 50) u51 51),Z3773⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6962,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R (R Z1896 u5 5) u33 33),Z2985,Z4668⟩,⟨⟨(R u119 Z1181 119),(R Z7580 u89 89),(R u119 Z1181 119),(R u119 Z1181 119)⟩,Z2153,(R Z3180 u54 54),Z5082⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5525,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,Z1519,(R u112 Z2433 112),Z3568⟩,⟨⟨(R u9 Z631 9),Z6396,(R u9 Z631 9),(R u9 Z631 9)⟩,(R (R Z1734 u2 2) u33 33),(R u118 (R (R Z2781 u114 114) u117 117) 118),Z3852⟩,⟨⟨Z1015,(R (R Z7021 u41 41) u105 105),Z1015,Z1015⟩,(R u118 Z1956 118),Z3035,Z4749⟩,⟨⟨(R u96 Z1235 96),(R (R (R Z7690 u41 41) u89 89) u105 105),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2232,(R u119 Z3251 119),Z5168⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5251,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u74 Z1353 74),Z7742,(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u112 Z2285 112),Z3337⟩,⟨⟨Z380,Z5685,Z380,Z380⟩,(R u32 Z1576 32),(R u112 Z2481 112),Z3647⟩,⟨⟨(R u74 Z715 74),(R (R Z6652 u41 41) u105 105),(R u74 Z715 74),(R u74 Z715 74)⟩,Z1828,(R Z2865 u55 55),Z3881⟩,⟨⟨Z1040,Z7414,Z1040,Z1040⟩,(R u119 Z2015 119),Z3099,Z4899⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z5304,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u32 Z1420 32),(R (R Z7820 u41 41) u105 105),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R Z2347 u105 105),Z3432⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5764,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,(R u32 Z1628 32),(R u119 (R u113 Z2612 113) 119),Z3724⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6849 u41 41) u105 105),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1864,(R u113 Z2930 113),Z4184⟩,⟨⟨(R u85 Z1127 85),(R Z7513 u89 89),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u48 Z2050 48),Z3134,Z5038⟩⟩,⟨⟨⟨Z289,Z5390,Z289,Z289⟩,Z1463,Z2401,Z3498⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5868,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,(R u96 Z1651 96),Z2673,Z3799⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6984 u89 89),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R Z1920 u117 117),(R Z2994 u114 114),Z4734⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),Z7588,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,(R u74 Z2177 74),(R u118 Z3189 118),Z5113⟩⟩,⟨⟨⟨Z328,Z5564,Z328,Z328⟩,(R u32 Z1533 32),(R u112 Z2437 112),Z3579⟩,⟨⟨Z647,(R Z6503 u89 89),Z647,Z647⟩,Z1749,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z3857⟩,⟨⟨Z1019,Z7097,Z1019,Z1019⟩,(R u118 Z1962 118),Z3046,Z4779⟩,⟨⟨(R u96 Z1242 96),(R (R (R Z7698 u41 41) u89 89) u105 105),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R Z2236 u105 105),(R u119 Z3255 119),Z5179⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5269,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1383 u11 11),(R (R Z7753 u41 41) u105 105),(R Z1383 u11 11),(R Z1383 u11 11)⟩,Z2303,Z3357⟩,⟨⟨Z400,Z5700,Z400,Z400⟩,(R u32 Z1580 32),(R u112 Z2485 112),Z3661⟩,⟨⟨(R u75 Z761 75),(R (R Z6741 u41 41) u105 105),(R u75 Z761 75),(R u75 Z761 75)⟩,Z1846,(R u119 (R u118 Z2870 118) 119),Z3886⟩,⟨⟨(R u85 Z1076 85),(R (R (R Z7437 u41 41) u89 89) u105 105),(R u85 Z1076 85),(R u85 Z1076 85)⟩,(R u119 Z2020 119),Z3105,Z4916⟩⟩,⟨⟨⟨Z261,Z5309,Z261,Z261⟩,⟨(R u32 Z1431 32),(R (R Z7831 u41 41) u105 105),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2360 48),Z3437⟩,⟨⟨(R u75 Z548 75),Z5791,(R u75 Z548 75),(R u75 Z548 75)⟩,(R u32 Z1638 32),(R u113 Z2616 113),Z3760⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6868 u41 41) u105 105),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1868,Z2958,Z4352⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),(R (R Z7532 u41 41) u105 105),(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,(R u112 Z2067 112),Z3144,Z5058⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5401,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u85 Z1500 85),(R u48 Z2407 48),Z3506⟩,⟨⟨(R u74 Z607 74),(R (R Z6074 u41 41) u105 105),(R u74 Z607 74),(R u74 Z607 74)⟩,(R u96 Z1655 96),(R Z2677 u114 114),Z3827⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z6994 u41 41) u105 105),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,Z1925,Z2999,Z4740⟩,⟨⟨(R u32 Z1209 32),Z7599,(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R Z2183 u105 105),(R u118 Z3202 118),Z5147⟩⟩,⟨⟨⟨Z341,Z5575,Z341,Z341⟩,(R u96 Z1548 96),(R u48 Z2464 48),Z3617⟩,⟨⟨Z660,(R (R Z6544 u41 41) u105 105),Z660,Z660⟩,Z1765,(R u119 Z2822 119),Z3863⟩,⟨⟨Z1024,(R Z7120 u89 89),Z1024,Z1024⟩,(R u118 Z1970 118),Z3050,Z4794⟩,⟨⟨(R u9 Z1257 9),(R Z7711 u89 89),(R u9 Z1257 9),(R u9 Z1257 9)⟩,(R u48 Z2249 48),(R u48 (R u32 Z3280 32) 48),Z5186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z5203,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨Z1312,(R Z7722 u89 89),Z1312,Z1312⟩,(R u48 Z2260 48),(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z349 u67 67),Z5590,(R Z349 u67 67),(R Z349 u67 67)⟩,(R u96 Z1559 96),(R u112 Z2474 112),Z3633⟩,⟨⟨Z671,(R (R Z6602 u41 41) u105 105),Z671,Z671⟩,(R Z1814 u67 67),(R u119 (R Z2834 u117 117) 119),Z3874⟩,⟨⟨Z1030,(R (R Z7138 u41 41) u105 105),Z1030,Z1030⟩,Z1988,Z3080,Z4848⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5287,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u75 Z1405 75),(R (R Z7780 u41 41) u105 105),(R u75 Z1405 75),(R u75 Z1405 75)⟩,Z2336,Z3380⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5717,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,(R u96 Z1602 96),(R u113 Z2513 113),Z3708⟩,⟨⟨(R u75 Z768 75),(R Z6807 u89 89),(R u75 Z768 75),(R u75 Z768 75)⟩,Z1853,(R u49 Z2898 49),Z4064⟩,⟨⟨Z1095,(R (R Z7471 u41 41) u105 105),Z1095,Z1095⟩,(R u48 Z2035 48),Z3114,Z5014⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5361,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u96 Z1446 96),(R u112 Z2376 112),Z3460⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5837,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,(R u96 Z1644 96),Z2647,Z3765⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6952 u41 41) u105 105),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z1874,Z2978,Z4512⟩,⟨⟨(R u85 Z1175 85),(R (R Z7551 u41 41) u105 105),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u112 Z2076 112),(R Z3157 u117 117),Z5078⟩⟩,⟨⟨⟨Z309,Z5413,Z309,Z309⟩,Z1508,(R u112 Z2430 112),Z3533⟩,⟨⟨(R u9 Z625 9),(R (R Z6322 u41 41) u105 105),(R u9 Z625 9),(R u9 Z625 9)⟩,(R u113 (R u65 Z1701 65) 113),(R u118 Z2775 118),Z3832⟩,⟨⟨Z993,Z7015,Z993,Z993⟩,Z1951,(R Z3023 u51 51),Z4746⟩,⟨⟨(R u32 Z1221 32),(R (R Z7617 u41 41) u105 105),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R Z2214 u11 11),(R u119 Z3248 119),Z5155⟩⟩⟩,⟨⟨⟨⟨Z160,Z5225,Z160,Z160⟩,⟨(R u74 Z1349 74),Z7733,(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u112 Z2274 112),Z3331⟩,⟨⟨Z377,Z5662,Z377,Z377⟩,Z1572,(R u112 Z2478 112),Z3642⟩,⟨⟨(R u74 Z702 74),(R (R Z6632 u41 41) u105 105),(R u74 Z702 74),(R u74 Z702 74)⟩,Z1820,(R u119 (R Z2839 u117 117) 119),Z3878⟩,⟨⟨Z1037,(R (R Z7156 u41 41) u105 105),Z1037,Z1037⟩,Z2004,Z3092,Z4864⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5301,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1414 32),(R (R Z7800 u41 41) u105 105),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R Z2343 u105 105),Z3394⟩,⟨⟨(R u74 Z504 74),Z5746,(R u74 Z504 74),(R u74 Z504 74)⟩,(R u96 Z1606 96),(R u113 Z2603 113),Z3716⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z6832 u41 41) u89 89) u105 105),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1858,(R u49 Z2911 49),Z4160⟩,⟨⟨(R u85 Z1124 85),(R Z7490 u89 89),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u48 Z2045 48),Z3121,Z5029⟩⟩,⟨⟨⟨Z282,Z5376,Z282,Z282⟩,(R u96 Z1456 96),(R u112 Z2388 112),Z3489⟩,⟨⟨(R Z591 u10 10),Z5852,(R Z591 u10 10),(R Z591 u10 10)⟩,(R u96 Z1648 96),(R (R Z2652 u50 50) u51 51),Z3774⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z6964 u41 41) u105 105),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R (R Z1897 u5 5) u33 33),Z2988,Z4688⟩,⟨⟨(R u85 Z1186 85),(R (R (R Z7581 u41 41) u89 89) u105 105),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R (R Z2158 u10 10) u41 41),Z3181,Z5086⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5543,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(R u32 Z1522 32),(R u112 Z2434 112),Z3569⟩,⟨⟨Z634,(R (R Z6422 u41 41) u105 105),Z634,Z634⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u118 (R (R Z2782 u114 114) u117 117) 118),Z3854⟩,⟨⟨Z1016,(R (R Z7075 u41 41) u105 105),Z1016,Z1016⟩,Z1957,Z3038,Z4752⟩,⟨⟨(R u96 Z1236 96),(R Z7691 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u75 Z2233 75),(R u119 Z3252 119),Z5170⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5253,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1355 u89 89),(R (R Z7748 u41 41) u105 105),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u112 Z2287 112),Z3339⟩,⟨⟨Z386,Z5686,Z386,Z386⟩,(R u32 Z1577 32),(R u112 Z2482 112),Z3649⟩,⟨⟨Z721,Z6723,Z721,Z721⟩,Z1834,(R Z2866 u54 54),Z3882⟩,⟨⟨Z1041,(R (R Z7416 u41 41) u105 105),Z1041,Z1041⟩,(R u119 Z2017 119),Z3101,Z4903⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5305,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1425 32),(R (R Z7821 u41 41) u105 105),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2349 48),Z3433⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5770,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,(R u32 Z1634 32),(R u119 (R u113 Z2613 113) 119),Z3756⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6856 u41 41) u105 105),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1865,(R (R Z2942 u89 89) u105 105),Z4236⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),(R (R (R Z7515 u41 41) u89 89) u105 105),(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,(R u112 Z2058 112),Z3135,Z5040⟩⟩,⟨⟨⟨Z293,Z5393,Z293,Z293⟩,Z1466,(R u48 Z2402 48),Z3500⟩,⟨⟨(R u75 Z599 75),Z5871,(R u75 Z599 75),(R u75 Z599 75)⟩,(R u96 Z1652 96),Z2674,Z3800⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z6985 u41 41) u89 89) u105 105),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R Z1922 u117 117),(R Z2996 u114 114),Z4735⟩,⟨⟨(R u119 (R u85 Z1190 85) 119),(R (R Z7590 u41 41) u105 105),(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,(R u74 Z2178 74),Z3190,Z5136⟩⟩,⟨⟨⟨Z330,Z5565,Z330,Z330⟩,(R u32 Z1535 32),(R u48 Z2456 48),Z3613⟩,⟨⟨Z648,(R (R (R Z6506 u41 41) u89 89) u105 105),Z648,Z648⟩,(R (R Z1761 u66 66) u114 114),(R u119 Z2818 119),Z3859⟩,⟨⟨Z1021,Z7098,Z1021,Z1021⟩,(R u118 Z1966 118),Z3047,Z4789⟩,⟨⟨(R u96 Z1244 96),(R Z7699 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2242,Z3260,Z5183⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5270,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1385 u11 11),(R (R Z7769 u41 41) u105 105),(R Z1385 u11 11),(R Z1385 u11 11)⟩,Z2315,Z3359⟩,⟨⟨Z401,Z5701,Z401,Z401⟩,(R u32 Z1581 32),(R u112 Z2487 112),Z3663⟩,⟨⟨(R u75 Z762 75),(R (R Z6786 u41 41) u105 105),(R u75 Z762 75),(R u75 Z762 75)⟩,Z1847,(R u118 Z2878 118),Z3976⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R Z7446 u41 41) u105 105),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,(R u119 Z2022 119),Z3107,Z4932⟩⟩,⟨⟨⟨Z262,Z5312,Z262,Z262⟩,⟨(R u32 Z1432 32),(R (R Z7832 u41 41) u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2361 48),Z3439⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5819,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,(R u32 Z1639 32),(R u113 Z2617 113),Z3761⟩,⟨⟨Z883,Z6893,Z883,Z883⟩,Z1869,Z2959,Z4360⟩,⟨⟨(R u118 Z1134 118),(R (R Z7539 u41 41) u105 105),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R u112 Z2070 112),(R Z3152 u117 117),Z5062⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5402,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u85 Z1501 85),(R u48 Z2410 48),Z3510⟩,⟨⟨Z618,(R (R Z6076 u41 41) u105 105),Z618,Z618⟩,(R u96 Z1656 96),(R Z2678 u114 114),Z3828⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z7001,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,Z1929,Z3006,Z4741⟩,⟨⟨(R u32 Z1210 32),(R (R Z7605 u41 41) u105 105),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2189,Z3207,Z5149⟩⟩,⟨⟨⟨Z342,Z5576,Z342,Z342⟩,(R u96 Z1549 96),(R u48 Z2465 48),Z3618⟩,⟨⟨(R Z665 u73 73),(R (R Z6573 u41 41) u105 105),(R Z665 u73 73),(R Z665 u73 73)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R u119 Z2823 119),Z3866⟩,⟨⟨Z1025,(R (R (R Z7121 u41 41) u89 89) u105 105),Z1025,Z1025⟩,Z1972,Z3051,Z4796⟩,⟨⟨Z1258,(R (R (R Z7712 u41 41) u89 89) u105 105),Z1258,Z1258⟩,(R u48 Z2253 48),(R u48 (R u32 Z3283 32) 48),Z5188⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z5206,Z141,Z141⟩,⟨Z1316,(R Z7730 u89 89),Z1316,Z1316⟩,(R u48 Z2261 48),(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z352 u67 67),Z5597,(R Z352 u67 67),(R Z352 u67 67)⟩,(R u96 Z1560 96),(R u112 Z2475 112),Z3635⟩,⟨⟨(R Z694 u10 10),(R (R Z6604 u41 41) u105 105),(R Z694 u10 10),(R Z694 u10 10)⟩,(R Z1815 u67 67),(R u119 (R Z2835 u117 117) 119),Z3875⟩,⟨⟨Z1031,(R (R Z7145 u41 41) u105 105),Z1031,Z1031⟩,Z1990,Z3081,Z4860⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5291,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u75 Z1406 75),(R (R Z7781 u41 41) u105 105),(R u75 Z1406 75),(R u75 Z1406 75)⟩,Z2337,Z3384⟩,⟨⟨(R u74 Z497 74),Z5720,(R u74 Z497 74),(R u74 Z497 74)⟩,(R u96 Z1603 96),(R u113 Z2518 113),Z3710⟩,⟨⟨(R u75 Z769 75),Z6810,(R u75 Z769 75),(R u75 Z769 75)⟩,Z1854,(R u49 Z2902 49),Z4072⟩,⟨⟨(R (R Z1117 u21 21) u54 54),(R (R Z7472 u41 41) u105 105),(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,(R u48 Z2038 48),Z3115,Z5015⟩⟩,⟨⟨⟨Z276,Z5362,Z276,Z276⟩,(R u96 Z1450 96),(R u112 Z2385 112),Z3465⟩,⟨⟨Z565,Z5839,Z565,Z565⟩,(R u96 Z1645 96),(R (R Z2649 u50 50) u51 51),Z3767⟩,⟨⟨Z920,(R Z6960 u89 89),Z920,Z920⟩,(R (R Z1893 u5 5) u33 33),Z2982,Z4584⟩,⟨⟨(R u85 Z1177 85),(R Z7578 u89 89),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2136,Z3158,Z5080⟩⟩,⟨⟨⟨Z310,Z5414,Z310,Z310⟩,(R u85 Z1512 85),(R u112 Z2431 112),Z3534⟩,⟨⟨Z628,(R (R Z6323 u41 41) u105 105),Z628,Z628⟩,(R u113 (R u65 Z1704 65) 113),(R u118 Z2776 118),Z3843⟩,⟨⟨Z999,(R (R Z7016 u41 41) u105 105),Z999,Z999⟩,(R u118 Z1953 118),Z3031,Z4747⟩,⟨⟨(R u96 Z1229 96),(R Z7688 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u75 Z2224 75),Z3249,Z5157⟩⟩⟩,⟨⟨⟨⟨Z161,Z5230,Z161,Z161⟩,⟨(R u74 Z1350 74),(R (R Z7734 u41 41) u105 105),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2279 112),Z3333⟩,⟨⟨Z378,Z5671,Z378,Z378⟩,(R u32 Z1573 32),(R u112 Z2479 112),Z3644⟩,⟨⟨(R u74 Z703 74),(R (R Z6645 u41 41) u105 105),(R u74 Z703 74),(R u74 Z703 74)⟩,Z1821,Z2840,Z3879⟩,⟨⟨Z1038,(R (R Z7157 u41 41) u105 105),Z1038,Z1038⟩,(R u119 Z2009 119),Z3093,Z4865⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z5302,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u32 Z1418 32),(R (R Z7801 u41 41) u105 105),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R Z2344 u105 105),Z3395⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5752,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,(R u96 Z1607 96),(R u113 Z2604 113),Z3719⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6838 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1860,(R u113 Z2921 113),Z4164⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),(R (R Z7494 u41 41) u105 105),(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,(R u48 Z2047 48),Z3125,Z5032⟩⟩,⟨⟨⟨Z283,Z5378,Z283,Z283⟩,(R u96 Z1457 96),(R u112 Z2389 112),Z3495⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z5858,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,(R u96 Z1649 96),Z2659,Z3793⟩,⟨⟨Z936,(R Z6982 u89 89),Z936,Z936⟩,Z1899,Z2991,Z4732⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),(R Z7582 u89 89),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,(R (R Z2159 u10 10) u41 41),(R Z3182 u54 54),Z5087⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5544,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R u32 Z1530 32),(R u112 Z2435 112),Z3572⟩,⟨⟨(R u9 Z637 9),(R (R Z6424 u41 41) u105 105),(R u9 Z637 9),(R u9 Z637 9)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u118 (R (R Z2783 u114 114) u117 117) 118),Z3855⟩,⟨⟨Z1017,(R (R Z7088 u41 41) u105 105),Z1017,Z1017⟩,(R u118 Z1958 118),Z3044,Z4758⟩,⟨⟨(R u96 Z1238 96),(R Z7696 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u75 Z2234 75),Z3253,Z5174⟩⟩⟩,⟨⟨⟨⟨Z186,Z5263,Z186,Z186⟩,⟨Z1360,(R (R Z7751 u41 41) u105 105),Z1360,Z1360⟩,Z2292,Z3351⟩,⟨⟨Z391,Z5692,Z391,Z391⟩,(R u32 Z1578 32),(R u112 Z2483 112),Z3651⟩,⟨⟨Z724,(R (R Z6724 u41 41) u105 105),Z724,Z724⟩,Z1843,(R u119 (R u118 Z2867 118) 119),Z3883⟩,⟨⟨(R u85 Z1070 85),Z7422,(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2018,Z3103,Z4904⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z5306,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u32 Z1426 32),(R (R Z7822 u41 41) u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2351 48),Z3434⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5772,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,(R u32 Z1636 32),(R u119 (R u113 Z2614 113) 119),Z3758⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6863 u41 41) u105 105),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1866,Z2946,Z4296⟩,⟨⟨(R u85 Z1129 85),(R Z7516 u89 89),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u112 Z2061 112),Z3137,Z5043⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5395,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1479,(R u48 Z2403 48),Z3501⟩,⟨⟨(R u75 Z600 75),Z5879,(R u75 Z600 75),(R u75 Z600 75)⟩,(R u96 Z1653 96),(R Z2675 u114 114),Z3801⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6991 u89 89),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R Z1923 u117 117),(R Z2997 u114 114),Z4736⟩,⟨⟨(R u119 Z1192 119),Z7591,(R u119 Z1192 119),(R u119 Z1192 119)⟩,(R u74 Z2180 74),(R u118 Z3192 118),Z5137⟩⟩,⟨⟨⟨Z334,Z5570,Z334,Z334⟩,(R u96 Z1546 96),(R u48 Z2457 48),Z3615⟩,⟨⟨Z654,(R (R (R Z6508 u41 41) u89 89) u105 105),Z654,Z654⟩,(R (R Z1762 u66 66) u114 114),(R u119 Z2819 119),Z3860⟩,⟨⟨Z1022,(R (R Z7100 u41 41) u105 105),Z1022,Z1022⟩,(R u118 Z1967 118),Z3048,Z4791⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z7705 u41 41) u89 89) u105 105),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2243 48),Z3264,Z5184⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5272,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u75 Z1394 75),Z7770,(R u75 Z1394 75),(R u75 Z1394 75)⟩,Z2329,Z3372⟩,⟨⟨Z403,Z5704,Z403,Z403⟩,(R u96 Z1599 96),(R u49 Z2499 49),Z3665⟩,⟨⟨(R u75 Z763 75),(R Z6795 u89 89),(R u75 Z763 75),(R u75 Z763 75)⟩,Z1848,(R u118 Z2879 118),Z4052⟩,⟨⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R Z7454 u41 41) u105 105),(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,(R u119 Z2023 119),Z3108,Z4942⟩⟩,⟨⟨⟨Z263,Z5317,Z263,Z263⟩,⟨(R u96 Z1440 96),Z7852,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2363 48),Z3452⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5826,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,(R u32 Z1640 32),Z2628,Z3762⟩,⟨⟨Z894,(R (R Z6894 u41 41) u105 105),Z894,Z894⟩,Z1870,Z2962,Z4452⟩,⟨⟨(R u118 Z1139 118),(R (R Z7546 u41 41) u105 105),(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R u112 Z2071 112),(R Z3153 u117 117),Z5068⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5404,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1502,(R u48 Z2411 48),Z3528⟩,⟨⟨(R u9 Z619 9),Z6112,(R u9 Z619 9),(R u9 Z619 9)⟩,(R u96 Z1657 96),(R u49 Z2698 49),Z3829⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R Z7002 u41 41) u105 105),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,Z1931,Z3009,Z4742⟩,⟨⟨(R u32 Z1215 32),(R (R Z7612 u41 41) u105 105),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2197,Z3211,Z5150⟩⟩,⟨⟨⟨Z346,Z5582,Z346,Z346⟩,(R u96 Z1556 96),(R u48 Z2471 48),Z3619⟩,⟨⟨(R Z666 u73 73),(R (R Z6574 u41 41) u105 105),(R Z666 u73 73),(R Z666 u73 73)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R u119 Z2830 119),Z3868⟩,⟨⟨Z1027,(R Z7127 u89 89),Z1027,Z1027⟩,Z1977,Z3052,Z4797⟩,⟨⟨(R u9 Z1264 9),(R (R (R Z7715 u41 41) u89 89) u105 105),(R u9 Z1264 9),(R u9 Z1264 9)⟩,(R u48 Z2254 48),(R u48 (R u32 Z3284 32) 48),Z5192⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5211,Z158,Z158⟩,⟨(R Z1330 u10 10),(R Z7731 u89 89),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u112 Z2269 112),Z3326⟩,⟨⟨Z353,Z5658,Z353,Z353⟩,(R u96 Z1561 96),(R u112 Z2476 112),Z3639⟩,⟨⟨Z695,Z6625,Z695,Z695⟩,(R Z1817 u67 67),(R u119 (R Z2836 u117 117) 119),Z3876⟩,⟨⟨Z1035,Z7151,Z1035,Z1035⟩,Z1992,Z3087,Z4861⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z5293,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R Z1408 u89 89),Z7786,(R Z1408 u89 89),(R Z1408 u89 89)⟩,Z2341,Z3385⟩,⟨⟨(R u74 Z498 74),Z5744,(R u74 Z498 74),(R u74 Z498 74)⟩,(R u96 Z1604 96),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),Z3713⟩,⟨⟨Z774,(R (R Z6811 u41 41) u105 105),Z774,Z774⟩,Z1856,(R u49 Z2904 49),Z4116⟩,⟨⟨(R (R Z1119 u21 21) u54 54),(R (R Z7473 u41 41) u105 105),(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,(R u48 Z2039 48),Z3119,Z5017⟩⟩,⟨⟨⟨Z277,Z5373,Z277,Z277⟩,(R u96 Z1451 96),(R u112 Z2386 112),Z3467⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5848,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,(R u96 Z1646 96),(R (R Z2650 u50 50) u51 51),Z3769⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z6961,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R (R Z1894 u5 5) u33 33),Z2984,Z4644⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),(R Z7579 u89 89),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,Z2150,(R Z3179 u54 54),Z5081⟩⟩,⟨⟨⟨Z320,Z5417,Z320,Z320⟩,(R Z1515 u89 89),(R u112 Z2432 112),Z3564⟩,⟨⟨(R u9 Z630 9),(R (R Z6324 u41 41) u105 105),(R u9 Z630 9),(R u9 Z630 9)⟩,Z1712,(R u118 Z2780 118),Z3849⟩,⟨⟨Z1005,(R (R Z7020 u41 41) u105 105),Z1005,Z1005⟩,Z1955,Z3032,Z4748⟩,⟨⟨(R u96 Z1232 96),(R Z7689 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u75 Z2225 75),Z3250,Z5160⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5242,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u74 Z1352 74),(R (R Z7741 u41 41) u105 105),(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u112 Z2280 112),Z3335⟩,⟨⟨Z379,Z5680,Z379,Z379⟩,(R u32 Z1574 32),(R u112 Z2480 112),Z3645⟩,⟨⟨(R u74 Z714 74),(R (R Z6647 u41 41) u105 105),(R u74 Z714 74),(R u74 Z714 74)⟩,Z1822,(R (R Z2864 u54 54) u55 55),Z3880⟩,⟨⟨Z1039,(R (R Z7404 u41 41) u105 105),Z1039,Z1039⟩,Z2014,Z3094,Z4885⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5303,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1419 32),(R (R Z7802 u41 41) u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R Z2346 u105 105),Z3397⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5761,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,(R u96 Z1608 96),(R u113 Z2605 113),Z3722⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6841 u41 41) u105 105),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1863,(R u113 Z2924 113),Z4168⟩,⟨⟨(R u85 Z1126 85),(R Z7512 u89 89),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u48 Z2048 48),Z3128,Z5036⟩⟩,⟨⟨⟨Z287,Z5380,Z287,Z287⟩,(R u96 Z1458 96),(R u112 Z2390 112),Z3496⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z5862,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,(R u96 Z1650 96),Z2671,Z3794⟩,⟨⟨Z941,(R Z6983 u89 89),Z941,Z941⟩,(R Z1918 u117 117),(R Z2993 u114 114),Z4733⟩,⟨⟨(R u85 Z1188 85),(R Z7587 u89 89),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R Z2162 u10 10),(R Z3184 u54 54),Z5108⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5547,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u32 Z1532 32),(R u112 Z2436 112),Z3575⟩,⟨⟨Z646,(R Z6501 u89 89),Z646,Z646⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R u118 (R Z2784 u117 117) 118),Z3856⟩,⟨⟨Z1018,(R Z7096 u89 89),Z1018,Z1018⟩,(R u118 Z1960 118),Z3045,Z4774⟩,⟨⟨(R u96 Z1241 96),(R Z7697 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u75 Z2235 75),(R u119 Z3254 119),Z5177⟩⟩⟩,⟨⟨⟨⟨Z187,Z5267,Z187,Z187⟩,⟨Z1375,(R (R Z7752 u41 41) u105 105),Z1375,Z1375⟩,Z2295,Z3352⟩,⟨⟨Z392,Z5697,Z392,Z392⟩,(R u32 Z1579 32),(R u112 Z2484 112),Z3656⟩,⟨⟨(R Z749 u11 11),Z6730,(R Z749 u11 11),(R Z749 u11 11)⟩,Z1845,(R u119 (R u118 Z2869 118) 119),Z3885⟩,⟨⟨(R u85 Z1071 85),(R Z7435 u89 89),(R u85 Z1071 85),(R u85 Z1071 85)⟩,(R u119 Z2019 119),Z3104,Z4914⟩⟩,⟨⟨⟨Z247,Z5308,Z247,Z247⟩,⟨(R u32 Z1430 32),(R (R Z7830 u41 41) u105 105),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2359 48),Z3436⟩,⟨⟨(R u75 Z545 75),Z5784,(R u75 Z545 75),(R u75 Z545 75)⟩,(R u32 Z1637 32),(R u113 Z2615 113),Z3759⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6866 u41 41) u105 105),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1867,Z2956,Z4304⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),(R (R Z7524 u41 41) u105 105),(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,(R u112 Z2065 112),Z3138,Z5052⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5396,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1482,(R u48 Z2406 48),Z3505⟩,⟨⟨(R u74 Z605 74),(R (R Z6002 u41 41) u105 105),(R u74 Z605 74),(R u74 Z605 74)⟩,(R u96 Z1654 96),(R Z2676 u114 114),Z3823⟩,⟨⟨Z967,Z6993,Z967,Z967⟩,Z1924,(R Z2998 u114 114),Z4738⟩,⟨⟨(R u119 Z1193 119),(R (R Z7598 u41 41) u105 105),(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R u74 Z2182 74),(R u118 Z3193 118),Z5143⟩⟩,⟨⟨⟨Z340,Z5571,Z340,Z340⟩,(R u96 Z1547 96),(R u48 Z2461 48),Z3616⟩,⟨⟨Z658,(R (R Z6542 u41 41) u105 105),Z658,Z658⟩,(R (R Z1763 u66 66) u114 114),(R u119 Z2821 119),Z3861⟩,⟨⟨Z1023,(R Z7118 u89 89),Z1023,Z1023⟩,(R u118 Z1969 118),Z3049,Z4793⟩,⟨⟨(R u96 Z1247 96),(R Z7706 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2248 48),(R u48 (R u32 Z3274 32) 48),Z5185⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5273,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u75 Z1396 75),(R (R Z7776 u41 41) u105 105),(R u75 Z1396 75),(R u75 Z1396 75)⟩,Z2330,Z3373⟩,⟨⟨Z404,Z5706,Z404,Z404⟩,(R u96 Z1600 96),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z3668⟩,⟨⟨Z766,Z6798,Z766,Z766⟩,Z1850,Z2893,Z4056⟩,⟨⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R Z7461 u41 41) u105 105),(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,Z2025,Z3109,Z5001⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5333,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,(R u96 Z1444 96),(R u48 Z2364 48),Z3456⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5827,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,(R u32 Z1642 32),Z2645,Z3763⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6939 u41 41) u105 105),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z1871,(R Z2970 u50 50),Z4460⟩,⟨⟨(R u118 Z1141 118),(R (R Z7549 u41 41) u105 105),(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R u112 Z2073 112),(R Z3155 u117 117),Z5071⟩⟩,⟨⟨⟨Z300,Z5406,Z300,Z300⟩,(R u85 Z1506 85),(R u112 Z2428 112),Z3530⟩,⟨⟨Z621,(R (R Z6142 u41 41) u105 105),Z621,Z621⟩,(R u96 Z1658 96),(R (R (R Z2705 u21 21) u54 54) u55 55),Z3830⟩,⟨⟨Z989,(R (R Z7009 u41 41) u105 105),Z989,Z989⟩,Z1937,Z3015,Z4743⟩,⟨⟨(R u32 Z1216 32),(R (R Z7615 u41 41) u105 105),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2206,Z3234,Z5151⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5586,(R Z347 u67 67),(R Z347 u67 67)⟩,(R u96 Z1557 96),(R u112 Z2472 112),Z3620⟩,⟨⟨(R Z667 u73 73),(R (R Z6575 u41 41) u105 105),(R Z667 u73 73),(R Z667 u73 73)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R u119 Z2832 119),Z3872⟩,⟨⟨Z1028,Z7129,Z1028,Z1028⟩,Z1978,Z3054,Z4798⟩,⟨⟨(R u9 Z1270 9),(R (R (R Z7716 u41 41) u89 89) u105 105),(R u9 Z1270 9),(R u9 Z1270 9)⟩,(R u48 Z2255 48),(R u112 (R u96 Z3300 96) 112),Z5198⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18636 ok18636)
