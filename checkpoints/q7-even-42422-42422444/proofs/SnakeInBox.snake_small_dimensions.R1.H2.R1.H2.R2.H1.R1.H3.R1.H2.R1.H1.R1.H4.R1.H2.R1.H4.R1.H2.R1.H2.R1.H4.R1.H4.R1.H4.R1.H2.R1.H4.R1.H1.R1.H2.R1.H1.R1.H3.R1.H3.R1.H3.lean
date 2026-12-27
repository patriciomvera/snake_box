import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s36850 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3539285) (lf 2113540) (lf 2113540)) (node (lf 1351717) (lf 8855220868584682405918) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 141297579343898) (lf 14027399367) (lf 14027399367)) (node (lf 1958119) (lf 945833992576712718) (lf 1958119) (lf 1958119))) (node (node (lf 9887652997286160605188) (lf 7600842263873569800208) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1417357) (lf 9372062977818008420398) (lf 1417357) (lf 1417357)) (node (lf 131406606491847) (lf 1126008769299300422) (lf 131406606491847) (lf 131406606491847)) (node (lf 66528305913909) (lf 1126010965704917012) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29139004497941) (lf 6641611576436974796824) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691307031) (lf 8855419053356566134862) (lf 3691307031) (lf 3691307031)) (node (lf 6376054807) (lf 7305649318299359805448) (lf 6376054807) (lf 6376054807)) (node (lf 69827243663423) (lf 891797393312727066) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 102814874558611) (lf 6862900449926877265948) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341815) (lf 1157562552583929868) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029609626) (lf 8781388846397831544844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375389) (lf 9002956955159259398182) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3375473) (lf 11208351879) (lf 11208351879)) (node (lf 161631833538599) (lf 9297996769550045495326) (lf 161631833538599) (lf 161631833538599)) (node (lf 1486237360290627659) (lf 891802890870751265) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 131956832010408) (lf 9224443971639603740686) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 1171471) (lf 8043708236831480463376) (lf 1171471) (lf 1171471)) (node (lf 16040583343) (lf 9297996782744185028662) (lf 16040583343) (lf 16040583343)) (node (lf 14027448525) (lf 1126034058066739316) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982617780) (lf 7305649325995941199894) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 47832447049751) (lf 7822230218754297856024) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639529) (lf 9372081016405773746266) (lf 8120639529) (lf 8120639529)) (node (lf 5973401685) (lf 1098953083654127624) (lf 5973401685) (lf 5973401685)) (node (lf 2105585) (lf 9002956948562189631514) (lf 2105585) (lf 2105585))) (node (node (lf 1286173) (lf 8043555121041219354652) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 1157555955648282638) (lf 12819226783) (lf 12819226783)) (node (lf 14832853149) (lf 9002902897670079692812) (lf 14832853149) (lf 14832853149)) (node (lf 3391789) (lf 1126015363751493682) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740061028098951421956) (lf 3473785) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 97318121824421) (lf 7379517376979811090472) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724082829) (lf 141298384650278) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438094895) (lf 1071941381091704852) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 96217938911367) (lf 6346391613663047041048) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879686289) (lf 9371909859828724056118) (lf 11879686289) (lf 11879686289)) (node (lf 185823505596499) (lf 7748272096877392019464) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827377979451) (lf 1071939182068645910) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 118208171532423) (lf 7379535382582227583000) (lf 118208171532423) (lf 118208171532423)) (node (lf 67624193450035) (lf 1157516372826439688) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564270233) (lf 6051171644292049518604) (lf 14564270233) (lf 14564270233)) (node (lf 3547567) (lf 1098968476816916516) (lf 3547567) (lf 3547567))) (node (node (lf 990879889489084556) (lf 8855256896282189807644) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1515681) (lf 141300532297748) (lf 1515681) (lf 1515681)) (node (lf 14967070927) (lf 6124994650483552600078) (lf 14967070927) (lf 14967070927)) (node (lf 3350935) (lf 9003083075740035301450) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900812294652559497) (lf 5756068777307456864272) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12483674284) (lf 8043708252224643252268) (lf 12483674284) (lf 12483674284)) (node (lf 43435743043599) (lf 115459526115378) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 1098969576328445972) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 6641584554839210524696) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593337364) (lf 9298122885732774887482) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544200349672429731860) (lf 6124994647185017716744) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1144052860663513274) (lf 9224470997635414523926) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 972878685320454294) (lf 7896134288639582126104) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094074909) (lf 1157507577001721868) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139083) (lf 5682272791614206427148) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293461) (lf 891803990382493734) (lf 3293461) (lf 3293461))) (node (node (lf 105014031999119) (lf 8043744272225569259548) (lf 105014031999119) (lf 105014031999119)) (node (lf 179226167328839) (lf 1157533965952270358) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827025) (lf 738668407570071566) (lf 1827025) (lf 1827025)) (lf 3195211)))) (node (node (node (node (lf 9799024774) (lf 3408225) (lf 9799024774) (lf 9799024774)) (node (lf 3557072901) (lf 7822230222052832739358) (lf 3557072901) (lf 3557072901)) (node (lf 14027399367) (lf 1157536165243994138) (lf 14027399367) (lf 14027399367)) (node (lf 16040911015) (lf 7453376396575170412558) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743115) (lf 7822230214356251344912) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189316623) (lf 9371765743541136310324) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297862) (lf 1157555959674814538) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104933028083) (lf 1099009158747635732) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 46732801155093) (lf 7527055291976643887128) (lf 46732801155093) (lf 46732801155093)) (node (lf 104465954168998) (lf 9372026966613175435342) (lf 104465954168998) (lf 104465954168998)) (node (lf 119311441649815) (lf 9224110701968642834440) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153061709118554302) (lf 1098962979258777626) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 120409073885339) (lf 7895918118056491204636) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309023) (lf 1157507577135939598) (lf 4228309023) (lf 4228309023)) (node (lf 6241869909) (lf 7305658327697637818380) (lf 6241869909) (lf 6241869909)) (node (lf 3490077) (lf 9224471006431507546150) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 127004935774343) (lf 8855364983772758523934) (lf 127004935774343) (lf 127004935774343)) (node (lf 120410416455883) (lf 909817295487451172) (lf 120410416455883) (lf 120410416455883)) (node (lf 16980517037) (lf 82466727706644) (lf 16980517037) (lf 16980517037))) (node (node (lf 43433863667727) (lf 9372080975723843518480) (lf 43433863667727) (lf 43433863667727)) (node (lf 131404458745999) (lf 8043699250522946633782) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432137) (lf 6051162634893771505672) (lf 14027432137) (lf 14027432137)) (node (lf 8523538487) (lf 9002749780780306956310) (lf 8523538487) (lf 8523538487))) (node (node (lf 1252047979033116695) (lf 9297969744653746339864) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639129) (lf 88521021857818) (lf 12416639129) (lf 12416639129)) (node (lf 5973385241) (lf 8781541966586139164680) (lf 5973385241) (lf 5973385241)) (node (lf 3227907) (lf 9224470999834437779482) (lf 3227907) (lf 3227907))) (node (node (lf 33537051025421) (lf 6715425576528734748700) (lf 33537051025421) (lf 33537051025421)) (node (lf 466993) (lf 1157562552718147598) (lf 466993) (lf 466993)) (node (lf 16980353229) (lf 675618010907705358) (lf 16980353229) (lf 16980353229)) (node (lf 3359023) (lf 7748542346939895201862) (lf 3359023) (lf 3359023)))) (node (node (node (lf 92918464454791) (lf 3244411) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879653543) (lf 7822320299542938452008) (lf 11879653543) (lf 11879653543)) (node (lf 14832738507) (lf 1157536166049300518) (lf 14832738507) (lf 14832738507)) (node (lf 1648386740299874350) (lf 90163309215764) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 6420178585566483398790) (lf 6862900447727854010392) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1378133375436881971) (lf 9372026953419035902006) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 133605361361107) (lf 693629111150739464) (lf 133605361361107) (lf 133605361361107)) (node (lf 1702429936701104186) (lf 7748524306153106620438) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 7896026202252887867526) (lf 9150422813661565763608) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685107355) (lf 909815644542287880) (lf 12685107355) (lf 12685107355)) (node (lf 67626206978075) (lf 9002650696090946486284) (lf 67626206978075) (lf 67626206978075)) (node (lf 3178765) (lf 8781541981979301953572) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 7527109337371195686940) (lf 1302559) (lf 1302559)) (node (lf 2105505) (lf 141303216979988) (lf 2105505) (lf 2105505)) (node (lf 17114587351) (lf 7748308128972945932302) (lf 17114587351) (lf 17114587351)) (node (lf 3473729) (lf 9224471030620763357266) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13624254603) (lf 6641530507245635469328) (lf 13624254603) (lf 13624254603)) (node (lf 1417261) (lf 7896026214343152943150) (lf 1417261) (lf 1417261)) (node (lf 61028197523471) (lf 134151224066098) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175194321) (lf 115454224252948) (lf 16175194321) (lf 16175194321))) (node (node (lf 82209907429036952849055752) (lf 7527028270378879615000) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 103366442524836) (lf 9298140900131284402234) (lf 103366442524836) (lf 103366442524836)) (node (lf 14832804051) (lf 9002686722688942260232) (lf 14832804051) (lf 14832804051)) (node (lf 2072701) (lf 7453223280784909303834) (lf 2072701) (lf 2072701))) (node (node (lf 32437673631771) (lf 9371873814539030609944) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107741) (lf 1157516373094875148) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356819) (lf 6051225687487578062860) (lf 138003676356819) (lf 138003676356819)) (node (lf 3293463) (lf 1098969576328544294) (lf 3293463) (lf 3293463))) (node (node (lf 8191210140627843104918) (lf 9371927859933582409756) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 118210990497927) (lf 1157540563022135318) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810641) (lf 8781388847497343172622) (lf 1810641) (lf 1810641)) (lf 3342667)))) (node (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 98967590600869) (lf 7600878300367170224158) (lf 98967590600869) (lf 98967590600869)) (node (lf 14027399305) (lf 1157555956453589018) (lf 14027399305) (lf 14027399305)) (node (lf 16711999689) (lf 9224263827654508593166) (lf 16711999689) (lf 16711999689))) (node (node (lf 112711552868493) (lf 7896026197850478526480) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 7896134304032744914996) (lf 11879702695) (lf 11879702695)) (node (lf 8781650092566125265038) (lf 1157555960211685458) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104933028053) (lf 6125012669280108625942) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 46732801122309) (lf 8043564126041450856472) (lf 46732801122309) (lf 46732801122309)) (node (lf 104465886920854) (lf 9372081013107238862932) (lf 104465886920854) (lf 104465886920854)) (node (lf 122609976533143) (lf 7748380183268449107976) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105473) (lf 8781541976481743814682) (lf 2105473) (lf 2105473))) (node (node (lf 120407194820747) (lf 9297870667660967264284) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341855) (lf 1157516373229092878) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 9002758782482003574796) (lf 6241820749) (lf 6241820749)) (node (lf 3178789) (lf 1098987168514752562) (lf 3178789) (lf 3178789)))) (node (node (node (lf 22541129293829) (lf 3252619) (lf 22541129293829) (lf 22541129293829)) (node (lf 1035923583082487942) (lf 8855419026968287068190) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 113263389532298) (lf 1157540563961659428) (lf 113263389532298) (lf 113263389532298)) (node (lf 16913399980) (lf 1071939182068416532) (lf 16913399980) (lf 16913399980))) (node (node (lf 1216014783430770703) (lf 6641530511643681980440) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3288702993) (lf 9150512902146787754038) (lf 3288702993) (lf 3288702993)) (node (lf 14027399313) (lf 7453115184498247565320) (lf 14027399313) (lf 14027399313)) (node (lf 205617130815542) (lf 7453232285785140805654) (lf 205617130815542) (lf 205617130815542))) (node (node (lf 87421443301511) (lf 7527091320773662916632) (lf 87421443301511) (lf 87421443301511)) (node (lf 16711622837) (lf 1157503178686709768) (lf 16711622837) (lf 16711622837)) (node (lf 14564384981) (lf 8781559980984648679432) (lf 14564384981) (lf 14564384981)) (node (lf 3293443) (lf 7748380198661611896868) (lf 3293443) (lf 3293443))) (node (node (lf 85835946946058649289785356) (lf 7822230220953321111580) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564849) (lf 141297579147284) (lf 1564849) (lf 1564849)) (node (lf 6376087639) (lf 78068681179150) (lf 6376087639) (lf 6376087639)) (node (lf 3227955) (lf 9002956972751445442630) (lf 3227955) (lf 3227955)))) (node (node (node (lf 110512261111943) (lf 3375485) (lf 110512261111943) (lf 110512261111943)) (node (lf 12416524453) (lf 9371873823335123632168) (lf 12416524453) (lf 12416524453)) (node (lf 1810637) (lf 1157555957258895398) (lf 1810637) (lf 1810637)) (node (lf 140203773452463) (lf 1071946878649925652) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7600842271574581174406) (lf 7822131139562495524888) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1482805) (lf 8043681238323460374586) (lf 1482805) (lf 1482805)) (node (lf 133605361344659) (lf 891787497707831304) (lf 133605361344659) (lf 133605361344659)) (node (lf 140204713140443) (lf 7748542320551616135190) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 13745439023113) (lf 7822320290746845429784) (lf 13745439023113) (lf 13745439023113)) (node (lf 16845856923) (lf 1157555955245629448) (lf 16845856923) (lf 16845856923)) (node (lf 50033349713947) (lf 747674506507747340) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 8781559996377811468324) (lf 3293455) (lf 3293455))) (node (node (lf 52231030431771) (lf 9150422815860589019164) (lf 52231030431771) (lf 52231030431771)) (node (lf 14228750536) (lf 725164212468531222) (lf 14228750536) (lf 14228750536)) (node (lf 17114587295) (lf 693632411296284686) (lf 17114587295) (lf 17114587295)) (lf 3211591))) (node (node (node (lf 1269899) (lf 8043483056850111528976) (lf 1269899) (lf 1269899)) (node (lf 11879686309) (lf 8043708253324154880046) (lf 11879686309) (lf 11879686309)) (node (lf 131405666967751) (lf 909835987185123398) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315731) (lf 909835981346619412) (lf 16846315731) (lf 16846315731))) (node (node (lf 7674638256168252850316) (lf 8043537104443686584344) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134153036538020) (lf 9372081006510169096264) (lf 134153036538020) (lf 134153036538020)) (node (lf 1098999269854716114) (lf 7305604282303086018568) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 14020102025498824769596) (lf 9224110711864247484442) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1270046982769180699) (lf 9371909843336049639448) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16980091067) (lf 909804095509110796) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356763) (lf 7453178237092054122508) (lf 138003676356763) (lf 138003676356763)) (node (lf 3473689) (lf 8781541983078813581350) (lf 3473689) (lf 3473689))) (node (node (lf 270367) (lf 7379454321087469649950) (lf 270367) (lf 270367)) (node (lf 1035945575865450695) (lf 1157559254720086038) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 2105561) (lf 7305658328797149446158) (lf 2105561) (lf 2105561)) (lf 3195219)))) (node (node (node (node (lf 10134560903) (lf 3260783) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 7896044219945569435678) (lf 1368103) (lf 1368103)) (node (lf 14027399305) (lf 1157562553523453978) (lf 14027399305) (lf 14027399305)) (node (lf 16174882985) (lf 9224281842053018107918) (lf 16174882985) (lf 16174882985))) (node (node (lf 918828891648401546) (lf 7600896307069098344464) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819226791) (lf 9298113875234985246772) (lf 12819226791) (lf 12819226791)) (node (lf 5436448785) (lf 1157562557281550418) (lf 5436448785) (lf 5436448785)) (node (lf 1135043461982863572) (lf 7748326147769501958166) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1237015) (lf 6715425574329711493144) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 9372026971011221946454) (lf 3825639465) (lf 3825639465)) (node (lf 972895731106496662) (lf 891787497708077064) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1056881) (lf 8781559990880253329434) (lf 1056881) (lf 1056881))) (node (node (lf 8043618172539944263826) (lf 7379454319987958022172) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 17114325179) (lf 1157533965415399438) (lf 17114325179) (lf 17114325179)) (node (lf 8389369885) (lf 945832893065084940) (lf 8389369885) (lf 8389369885)) (node (lf 3260711) (lf 1098989367538040882) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40134925950981) (lf 3375481) (lf 40134925950981) (lf 40134925950981)) (node (lf 22542605918217) (lf 9372026940224896368670) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249052440094493458444) (lf 1098968479837356068) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1957999) (lf 84665750994964) (lf 1957999) (lf 1957999))) (node (node (lf 113809185431687) (lf 7600761203478323494936) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879702701) (lf 8043744286519220420662) (lf 11879702701) (lf 11879702701)) (node (lf 1522266157846528083) (lf 6051171642093026263048) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16712114361) (lf 9224119716864478986262) (lf 16712114361) (lf 16712114361))) (node (node (lf 118209782161559) (lf 8043600154838469885976) (lf 118209782161559) (lf 118209782161559)) (node (lf 1531963) (lf 1157507576733286408) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 9002956938666584981512) (lf 14564368585) (lf 14564368585)) (node (lf 3416479) (lf 891802890870865956) (lf 3416479) (lf 3416479))) (node (node (lf 85837127663781805736230924) (lf 6863008536317934354460) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548465) (lf 91270269943828) (lf 1548465) (lf 1548465)) (node (lf 6376054815) (lf 1071934784021889038) (lf 6376054815) (lf 6376054815)) (node (lf 3391797) (lf 9224471024023693590598) (lf 3391797) (lf 3391797)))) (node (node (node (lf 756688309946753158) (lf 3473789) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 12550791341) (lf 6863008545114027376684) (lf 12550791341) (lf 12550791341)) (node (lf 44535523139655) (lf 108862456250418) (lf 44535523139655) (lf 44535523139655)) (node (lf 1144046262788341934) (lf 891803990382395412) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 26939175854093) (lf 9297870665461944008728) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412517) (lf 9298086856935755857978) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089990970819895442) (lf 1098953083653881864) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 140204578857147) (lf 8781596017478249103382) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 101715094462601) (lf 9150485864056349065240) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094124077) (lf 88520081440780) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357895706) (lf 945832893064839180) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490065) (lf 9002956954059747770404) (lf 3490065) (lf 3490065))) (node (node (lf 86441664369572614550798350) (lf 7822347314543632957468) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630279) (lf 1157516373765963798) (lf 1630279) (lf 1630279)) (node (lf 1056861) (lf 8781343811501069385742) (lf 1056861) (lf 1056861)) (lf 3342663))) (node (node (node (lf 24740957921293) (lf 7600770206279531741200) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611185293) (lf 9150548926545760272430) (lf 11611185293) (lf 11611185293)) (node (lf 113813078204559) (lf 1071965573770756166) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867093) (lf 1126008766681628692) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161207443) (lf 9371702677753190219800) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 8855401038958056620110) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641470487) (lf 9002704737087451774984) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445872513900345000124) (lf 7748380193164053757978) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 87421711769747) (lf 6198817663272125448220) (lf 87421711769747) (lf 87421711769747)) (node (lf 12684992669) (lf 1157555955514064908) (lf 12684992669) (lf 12684992669)) (node (lf 138003407790235) (lf 738667308058443788) (lf 138003407790235) (lf 138003407790235)) (node (lf 3244315) (lf 8781559997477323096102) (lf 3244315) (lf 3244315))) (node (node (lf 1319071) (lf 8043555122140730982430) (lf 1319071) (lf 1319071)) (node (lf 1035945575865442438) (lf 1157515274522755098) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9445732885817342951584) (lf 9002758783581515202574) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342675))))) (node (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 29139809902597) (lf 9371729702649489375262) (lf 29139809902597) (lf 29139809902597)) (node (lf 14564270279) (lf 891801247240732698) (lf 14564270279) (lf 14564270279)) (node (lf 1892551) (lf 1071934784022134798) (lf 1892551) (lf 1892551))) (node (node (lf 9887797112474236461060) (lf 8043564121643404345360) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12684992677) (lf 9372080992216517935150) (lf 12684992677) (lf 12684992677)) (node (lf 122609439662223) (lf 1157562556476244038) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389566517) (lf 1071972167417741332) (lf 8389566517) (lf 8389566517))) (node (node (lf 46731190542357) (lf 6715398552731947221016) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107859607) (lf 9298140911126400680014) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839052823) (lf 7453223270889304653832) (lf 5839052823) (lf 5839052823)) (node (lf 8523735135) (lf 909811792090644506) (lf 8523735135) (lf 8523735135))) (node (node (lf 120407060603027) (lf 7526983236581629083676) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228341791) (lf 88520215658510) (lf 4228341791) (lf 4228341791)) (node (lf 9224362949183415074970) (lf 9002749775282748817420) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391773) (lf 9224317884044176670758) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3408241) (lf 13355835527) (lf 13355835527)) (node (lf 100617059377319) (lf 9371783745845017919518) (lf 100617059377319) (lf 100617059377319)) (node (lf 181424653697099) (lf 891802896977936420) (lf 181424653697099) (lf 181424653697099)) (node (lf 136354878521512) (lf 9224470993237368012814) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 25840603766799) (lf 9150512881256066826256) (lf 25840603766799) (lf 25840603766799)) (node (lf 16040452239) (lf 9371783759039157452854) (lf 16040452239) (lf 16040452239)) (node (lf 14027448521) (lf 1157562559563251828) (lf 14027448521) (lf 14027448521)) (node (lf 8523817047) (lf 7453223278585886048278) (lf 8523817047) (lf 8523817047))) (node (node (lf 1252030385236410391) (lf 7896017195049270280216) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8120639513) (lf 9372063014101892137072) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 1125974681821003784) (lf 8120901719) (lf 8120901719)) (node (lf 3162371) (lf 9224317877447106904090) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 9297933718055750565916) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325167) (lf 1098966829294845966) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 9224263826554996965388) (lf 14832804045) (lf 14832804045)) (node (lf 3440941) (lf 1099009158747635762) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9740205143287027277828) (lf 3506553) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 101716168335525) (lf 7896026211044618059816) (lf 101716168335525) (lf 101716168335525)) (node (lf 14832738507) (lf 891803996489564198) (lf 14832738507) (lf 14832738507)) (node (lf 1648386740367253582) (lf 1098962979258581012) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 113810124955783) (lf 6420178589958019465240) (lf 113810124955783) (lf 113810124955783)) (node (lf 16174686353) (lf 9150566945342316298294) (lf 16174686353) (lf 16174686353)) (node (lf 120410953392339) (lf 8781289765007005958152) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727731871803) (lf 1098960780235522070) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 6715326495144419672198) (lf 7600896311467144855576) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 67623924949019) (lf 88519813251080) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711884953) (lf 6124958620587021942796) (lf 16711884953) (lf 16711884953)) (node (lf 3383707) (lf 1125990074983792676) (lf 3383707) (lf 3383707))) (node (node (lf 990895282853224602) (lf 9150404801462079504412) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105529) (lf 111061479538708) (lf 2105529) (lf 2105529)) (node (lf 17114587355) (lf 675618012786769934) (lf 17114587355) (lf 17114587355)) (node (lf 3375425) (lf 9224444004624952574026) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597722763) (lf 6715299469142098378768) (lf 9597722763) (lf 9597722763)) (node (lf 11678351498) (lf 9372026947921477763116) (lf 11678351498) (lf 11678351498)) (node (lf 61028197556239) (lf 141301337702450) (lf 61028197556239) (lf 61028197556239)) (node (lf 13577380161132323012656) (lf 1125991174495322132) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 82208726765350394861289480) (lf 6715371531134182948888) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 93091568025198314593222676) (lf 9371909862027747311674) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632852) (lf 675614714251886600) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144052860663316666) (lf 6125057707475405668378) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 7969822190145161576584) (lf 8043708241229526974488) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 725164211797442572) (lf 8389107765) (lf 8389107765)) (node (lf 121510733373595) (lf 6051207673089068548108) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326229) (lf 909818389160411174) (lf 3326229) (lf 3326229))) (node (node (lf 122606218043535) (lf 8855419025868775440412) (lf 122606218043535) (lf 122606218043535)) (node (lf 118211393167559) (lf 909815645481811990) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105567) (lf 7305649321597894688782) (lf 2105567) (lf 2105567)) (lf 3244363)))) (node (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 10773132750418941878276) (lf 7896017198347805163550) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 14564270279) (lf 945844442769276954) (lf 14564270279) (lf 14564270279)) (node (lf 15503777959) (lf 7748524301755060109326) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787531) (lf 9371756716550672252944) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026184060967) (lf 7822257255745224917044) (lf 61026184060967) (lf 61026184060967)) (node (lf 8191291231262545068174) (lf 1098989370558283850) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905641320661) (lf 1126030756914511892) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 29139004465157) (lf 7600842268271616311320) (lf 29139004465157) (lf 29139004465157)) (node (lf 104465954168982) (lf 9372062995410194464846) (lf 104465954168982) (lf 104465954168982)) (node (lf 122609976631495) (lf 747672308289945608) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153061709118423230) (lf 1125984577425653786) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 102815008776339) (lf 8043492070646436053020) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341879) (lf 725164211931660302) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 7453232280287582666764) (lf 6241869901) (lf 6241869901)) (node (lf 3359007) (lf 909835981346619442) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 9150512888952648220702) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813212455051) (lf 909817293339967524) (lf 113813212455051) (lf 113813212455051)) (node (lf 16174915757) (lf 891795194289242132) (lf 16174915757) (lf 16174915757))) (node (node (lf 1215997190170869775) (lf 5829873772398985314328) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 8781505959783715618958) (lf 7896134305132256542774) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948557) (lf 6124949611188743929864) (lf 16174948557) (lf 16174948557)) (node (lf 205617131094102) (lf 9224110709665224228886) (lf 205617131094102) (lf 205617131094102))) (node (node (lf 87421443301523) (lf 9371756720948718764056) (lf 87421443301523) (lf 87421443301523)) (node (lf 16711622839) (lf 725156514947497992) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 9002902895471056437256) (lf 8120901705) (lf 8120901705)) (node (lf 3252619) (lf 747687701452734500) (lf 3252619) (lf 3252619))) (node (node (lf 51129237069837) (lf 6862999529118679597084) (lf 51129237069837) (lf 51129237069837)) (node (lf 96718788214909369626001440) (lf 88520752545812) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832738461) (lf 693632409685622798) (lf 14832738461) (lf 14832738461)) (node (lf 3457327) (lf 8781560015069509140550) (lf 3457327) (lf 3457327)))) (node (node (node (lf 110510650499207) (lf 3277179) (lf 110510650499207) (lf 110510650499207)) (node (lf 12416524455) (lf 7896107275837910876200) (lf 12416524455) (lf 12416524455)) (node (lf 13758980237) (lf 945847192018108454) (lf 13758980237) (lf 13758980237)) (node (lf 132507192058031) (lf 891802890870751252) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7600770206283894702214) (lf 7379409281792660979736) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 168228903354419) (lf 9298276005921082507318) (lf 168228903354419) (lf 168228903354419)) (node (lf 120410819158163) (lf 738665108095533064) (lf 120410819158163) (lf 120410819158163)) (node (lf 1702428837122097210) (lf 8781541974282720559126) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 7896026205551489900678) (lf 9297996766251510611992) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16845873339) (lf 945844441561317384) (lf 16845873339) (lf 16845873339)) (node (lf 52232909905995) (lf 675616911396077580) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244301) (lf 9002902910864219226148) (lf 3244301) (lf 3244301))) (node (node (lf 17044242358287) (lf 7822257242551085383708) (lf 17044242358287) (lf 17044242358287)) (node (lf 9445588753034933305504) (lf 141303619682324) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038111) (lf 9002686725987477143566) (lf 14967038111) (lf 14967038111)) (lf 3506497))) (node (node (node (lf 10403045515) (lf 6715317483540607893520) (lf 10403045515) (lf 10403045515)) (node (lf 11068316686594672459788) (lf 9150404811357684154414) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912858300615) (lf 141303619682354) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974449) (lf 130849266090004) (lf 1974449) (lf 1974449))) (node (node (lf 79724190736521) (lf 7600815246673852039192) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098981675520925860) (lf 9371927876426256826426) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16443416787) (lf 6051225685288554807304) (lf 16443416787) (lf 16443416787)) (node (lf 14020102025499227619420) (lf 7748371185964799000602) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 50029859676187) (lf 7896161310237346398232) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107381) (lf 88520081686540) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 6125012663782550487052) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 1125991174495420454) (lf 3326231) (lf 3326231))) (node (node (lf 8191210140627843104910) (lf 9372026939125384740892) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 127007083520135) (lf 1071945232067444758) (lf 127007083520135) (lf 127007083520135)) (node (lf 2105565) (lf 9002749776382260445198) (lf 2105565) (lf 2105565)) (lf 3391821)))) (node (node (node (node (lf 2483134469) (lf 3539297) (lf 2483134469) (lf 2483134469)) (node (lf 11544101029) (lf 7896026205547059920926) (lf 11544101029) (lf 11544101029)) (node (lf 1777865) (lf 1098966830100152346) (lf 1777865) (lf 1777865)) (node (lf 15503794345) (lf 7748542316153569624078) (lf 15503794345) (lf 15503794345))) (node (node (lf 112711552966797) (lf 8043600150440423374864) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702671) (lf 8043708256622689763380) (lf 11879702671) (lf 11879702671)) (node (lf 8781650092016033906830) (lf 1098993768604794962) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028021) (lf 693636809342795798) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10182836931263069331460) (lf 9150368770466037219352) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1515577) (lf 9298140915524447191126) (lf 1515577) (lf 1515577)) (node (lf 999917878962176198) (lf 8781397851398063046664) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1056895) (lf 9002902905366661087258) (lf 1056895) (lf 1056895))) (node (node (lf 120409073901723) (lf 9371657643955939688476) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 88520215904270) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 9224119711366920847372) (lf 8389369941) (lf 8389369941)) (node (lf 3309861) (lf 1126008766681628722) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40133315338245) (lf 3277175) (lf 40133315338245) (lf 40133315338245)) (node (lf 1035927981128999046) (lf 9150566932148176764958) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 119860459298954) (lf 1071946878649925665) (lf 119860459298954) (lf 119860459298954)) (node (lf 16107798700) (lf 1098960780235292692) (lf 16107798700) (lf 16107798700))) (node (node (lf 96216999387275) (lf 6715317487938654404632) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288670225) (lf 9298086854736732602422) (lf 3288670225) (lf 3288670225)) (node (lf 16174948497) (lf 7748263089678137262088) (lf 16174948497) (lf 16174948497)) (node (lf 2039929) (lf 7748380190965030502422) (lf 2039929) (lf 2039929))) (node (node (lf 100615985504407) (lf 7600878297068635340824) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416524441) (lf 88519813005320) (lf 12416524441) (lf 12416524441)) (node (lf 14564384969) (lf 9002920909869565952008) (lf 14564384969) (lf 14564384969)) (node (lf 3318163) (lf 8781397866791225835556) (lf 3318163) (lf 3318163))) (node (node (lf 85837127537679366701088780) (lf 8043591149838238384156) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564833) (lf 90170758299668) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 891790796242714638) (lf 6376087631) (lf 6376087631)) (node (lf 3277107) (lf 9224317901636362715206) (lf 3277107) (lf 3277107)))) (node (node (node (lf 92919001391241) (lf 3391869) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342749833) (lf 9372026945722454507560) (lf 11342749833) (lf 11342749833)) (node (lf 14832738445) (lf 1098969579348983846) (lf 14832738445) (lf 14832738445)) (node (lf 131407143362735) (lf 1098968476816801812) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 7600842271574514024582) (lf 7895918115857467949080) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 31339638579237) (lf 8043699252721969889338) (lf 31339638579237) (lf 31339638579237)) (node (lf 1089990970954121427) (lf 909801896485748744) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139105067229371) (lf 8781559988681230073878) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 84628054252200188107210772) (lf 7896107267041817853976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1126004373065261210) (lf 1098966828892192776) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072694811) (lf 76969169551372) (lf 67626072694811) (lf 67626072694811)) (node (lf 3408145) (lf 9002920925262728740900) (lf 3408145) (lf 3408145))) (node (node (lf 34636696838159) (lf 9297996768450533867548) (lf 34636696838159) (lf 34636696838159)) (node (lf 1671368) (lf 738678859641421846) (lf 1671368) (lf 1671368)) (node (lf 778329) (lf 7305604285601620901902) (lf 778329) (lf 778329)) (lf 3227975))) (node (node (node (lf 13624369291) (lf 9371648630159615164432) (lf 13624369291) (lf 13624369291)) (node (lf 11879686285) (lf 9150512897748741242926) (lf 11879686285) (lf 11879686285)) (node (lf 114912858267791) (lf 1157536168196784198) (lf 114912858267791) (lf 114912858267791)) (node (lf 137455330025682) (lf 945864778902454292) (lf 137455330025682) (lf 137455330025682))) (node (node (lf 7674638256168252850312) (lf 8855193843688383250456) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1098981675520925860) (lf 8043708269816829296716) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1761367) (lf 7453178234893030866952) (lf 1761367) (lf 1761367)) (node (lf 16980599029) (lf 747682203894595610) (lf 16980599029) (lf 16980599029))) (node (node (lf 1270064574955225115) (lf 9372026936926361485336) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12685058221) (lf 909804099200434188) (lf 12685058221) (lf 12685058221)) (node (lf 138003407855819) (lf 7748326142271943819276) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490073) (lf 9002902911963730853926) (lf 3490073) (lf 3490073))) (node (node (lf 270365) (lf 8043537107742221467678) (lf 270365) (lf 270365)) (node (lf 963883583378350214) (lf 1125988427595989014) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1777825) (lf 7453232281387094294542) (lf 1777825) (lf 1777825)) (lf 3227987)))) (node (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 1324087980348211239) (lf 8043618172535514284062) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1663051) (lf 1157516374705487908) (lf 1663051) (lf 1663051)) (node (lf 16711753897) (lf 8781596013080202592270) (lf 16711753897) (lf 16711753897))) (node (node (lf 7527046286980976582794) (lf 7896044212248988041232) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745419407) (lf 9372026952319524274228) (lf 11745419407) (lf 11745419407)) (node (lf 7583965257) (lf 1099009161767583854) (lf 7583965257) (lf 7583965257)) (node (lf 1135043461982863540) (lf 9002704744784033169430) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 30238650343447) (lf 6862999526919656341528) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825639449) (lf 9372081014206750490710) (lf 3825639449) (lf 3825639449)) (node (lf 999917878962077846) (lf 909801896485994504) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2105599) (lf 9002920919765170602010) (lf 2105599) (lf 2105599))) (node (node (lf 8043618172539944263818) (lf 8043537106642709839900) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819292335) (lf 909815644944941070) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 7453376395475658784780) (lf 14832853205) (lf 14832853205)) (node (lf 3309863) (lf 1126010965704917042) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541666230281) (lf 3408249) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786663433) (lf 9372080983420424912926) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495245659191222284) (lf 1125990077601628196) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 69826572574799) (lf 891797393312530452) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113811198713999) (lf 7895909108658213191704) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879702697) (lf 8855401025763917086774) (lf 11879702697) (lf 11879702697)) (node (lf 1522266157846528083) (lf 6124958618387998687240) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1153058410180837560) (lf 891795194289471510) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 100615985488019) (lf 9150404799263056248856) (lf 100615985488019) (lf 100615985488019)) (node (lf 33539064487963) (lf 725164211529007112) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711885013) (lf 9003083039456151584776) (lf 16711885013) (lf 16711885013)) (node (lf 3449251) (lf 909817289648783396) (lf 3449251) (lf 3449251))) (node (node (lf 103914386186381) (lf 7527091322972686172188) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548449) (lf 141298384551956) (lf 1548449) (lf 1548449)) (node (lf 6375989279) (lf 1098956382188765198) (lf 6375989279) (lf 6375989279)) (node (lf 3424565) (lf 8781596046065551425610) (lf 3424565) (lf 3424565)))) (node (node (node (lf 900803498022609030) (lf 3506557) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11745468555) (lf 8043600165833586163756) (lf 11745468555) (lf 11745468555)) (node (lf 61028331806791) (lf 141300532297778) (lf 61028331806791) (lf 61028331806791)) (node (lf 1080995317645164718) (lf 909818389160312852) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 44531361898509) (lf 9371657641756916432920) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987412501) (lf 9371873833230728282170) (lf 64324987412501) (lf 64324987412501)) (node (lf 1089990970954113170) (lf 1125974681820758024) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 140204578660539) (lf 9002956946363166375958) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 119309428007063) (lf 9298059816646293913624) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094124061) (lf 76974471151628) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 1071933684510261260) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522833) (lf 9224317882944665042980) (lf 3522833) (lf 3522833))) (node (node (lf 86441664369572614550765582) (lf 8043708243428550230044) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1468220762757857351) (lf 88520752775190) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 106390194915959185433296928) (lf 9002704740385986658318) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457353))) (node (node (node (lf 42333143965709) (lf 7895918111459421437968) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417381) (lf 9371909855430677545006) (lf 1417381) (lf 1417381)) (node (lf 131406606491851) (lf 1157555959406379078) (lf 131406606491851) (lf 131406606491851)) (node (lf 68727597867061) (lf 945866977925742612) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161240211) (lf 7379472332187444281368) (lf 14161240211) (lf 14161240211)) (node (lf 3691405351) (lf 9150548944137946316878) (lf 3691405351) (lf 3691405351)) (node (lf 5839151175) (lf 9224065665972369047560) (lf 5839151175) (lf 5839151175)) (node (lf 2089087) (lf 8781397861293667696666) (lf 2089087) (lf 2089087))) (node (node (lf 87421711769739) (lf 6346391615862070296604) (lf 87421711769739) (lf 87421711769739)) (node (lf 16980091053) (lf 1098966829160628236) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675210) (lf 7305649320498383061004) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277083) (lf 9002920926362240368678) (lf 3277083) (lf 3277083))) (node (node (lf 1319069) (lf 7379481342685233922078) (lf 1319069) (lf 1319069)) (node (lf 1646665) (lf 747686059164614682) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 9224119712466432475150) (lf 1990887) (lf 1990887)) (lf 3391829))))) (node (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 3557105701) (lf 6715425577628246376478) (lf 3557105701) (lf 3557105701)) (node (lf 1646791) (lf 1157533966220705818) (lf 1646791) (lf 1646791)) (node (lf 1892519) (lf 1098956382189010958) (lf 1892519) (lf 1892519))) (node (node (lf 9887797121270329483268) (lf 8855220860888101011472) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11611185293) (lf 7822239241346715402292) (lf 11611185293) (lf 11611185293)) (node (lf 131405532684431) (lf 945866983227408458) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727329169461) (lf 1098993765584617492) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29138736029701) (lf 6862972505321892069400) (lf 29138736029701) (lf 29138736029701)) (node (lf 105015642742935) (lf 9371927887421373104206) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748167) (lf 7748371176069194350600) (lf 119311441748167) (lf 119311441748167)) (node (lf 115457138711704186097745982) (lf 945840589646479386) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 102814874558603) (lf 7600770212876601507868) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341883) (lf 141296773791758) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956382669815962) (lf 9224110704167666089996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440925) (lf 9003083055948826001446) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3441009) (lf 11208417415) (lf 11208417415)) (node (lf 96218610196615) (lf 8043699237328807100446) (lf 96218610196615) (lf 96218610196615)) (node (lf 181425459003467) (lf 1157533966891794468) (lf 181425459003467) (lf 181425459003467)) (node (lf 136355549610152) (lf 738672804676943892) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 43432789811215) (lf 9371873810140984098832) (lf 43432789811215) (lf 43432789811215)) (node (lf 131404458746023) (lf 8043681236124437119030) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948559) (lf 5239505895649074839560) (lf 16174948559) (lf 16174948559)) (node (lf 8523817015) (lf 7748371183765775745046) (lf 8523817015) (lf 8523817015))) (node (node (lf 1252047977422454807) (lf 8043591147639215128600) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639157) (lf 9372081028500401651824) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 7453376393276635529224) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 9003083049351756234778) (lf 3195139) (lf 3195139))) (node (node (lf 33537051025429) (lf 9371720694350722990108) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325151) (lf 1157559254183215118) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 9002920912068589207564) (lf 16980353237) (lf 16980353237)) (node (lf 3457325) (lf 1126030756914511922) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205152083120300036) (lf 3187075) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 92919941079177) (lf 9371765736944066543656) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679563) (lf 1157533967026012198) (lf 1679563) (lf 1679563)) (node (lf 1648379043718479918) (lf 1125984577425457172) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 113811198697607) (lf 6641539518842936737816) (lf 113811198697607) (lf 113811198697607)) (node (lf 32439284441139) (lf 9298140897932261146678) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605092925651) (lf 9002650693891923230728) (lf 133605092925651) (lf 133605092925651)) (node (lf 69827243499579) (lf 1125982378402398230) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7895918115861830975622) (lf 7896044216647034552344) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124558541550665754) (lf 891801246032773128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 639588116256112652) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 7453376408669798318116) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615939724) (lf 9297978754052024352796) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1450145) (lf 115459526115348) (lf 1450145) (lf 1450145)) (node (lf 14967070879) (lf 7305586271203111387150) (lf 14967070879) (lf 14967070879)) (node (lf 3408193) (lf 9224471026222716846154) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10403029131) (lf 7600743184681767469072) (lf 10403029131) (lf 10403029131)) (node (lf 12483657866) (lf 9372080991117006307372) (lf 12483657866) (lf 12483657866)) (node (lf 61029271330887) (lf 130852689133618) (lf 61029271330887) (lf 61029271330887)) (node (lf 1657395039200477232) (lf 108856349179924) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 82209907429036952849072140) (lf 6862945483724127797272) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 134702591025317) (lf 8855419042361449857082) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262711230484) (lf 7305586267904576503816) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1135045111048782010) (lf 738675004639838234) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 972878685320454280) (lf 9150512885654113337368) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094009373) (lf 738678858970333196) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139035) (lf 6124994649384040972300) (lf 138003542139035) (lf 138003542139035)) (node (lf 3211543) (lf 945847186716246054) (lf 3211543) (lf 3211543))) (node (node (lf 7010483411371519295630) (lf 9150566931048665137180) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 127007486189767) (lf 1157536164975558678) (lf 127007486189767) (lf 127007486189767)) (node (lf 1826977) (lf 7453223274187839537166) (lf 1826977) (lf 1826977)) (lf 3260747)))) (node (node (node (node (lf 1409359877) (lf 3473761) (lf 1409359877) (lf 1409359877)) (node (lf 99517413531813) (lf 8043591150937750011934) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512009) (lf 1157540563290570778) (lf 13490512009) (lf 13490512009)) (node (lf 16175128777) (lf 8781541969884674048014) (lf 16175128777) (lf 16175128777))) (node (node (lf 112710479093899) (lf 6863008529720864587792) (lf 112710479093899) (lf 112710479093899)) (node (lf 61026049777679) (lf 8043618184630142189620) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781587041621250719886) (lf 1157559258209747018) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 136905641320629) (lf 1126034055449444372) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 46731190509573) (lf 7822203197156533583896) (lf 46731190509573) (lf 46731190509573)) (node (lf 101167352037526) (lf 9372081009808703979598) (lf 101167352037526) (lf 101167352037526)) (node (lf 122609976631447) (lf 7305658325498614562824) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445881521099197104318) (lf 7453376403172240179226) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 120407194820755) (lf 8855148809891132719132) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228243487) (lf 1157509776159227918) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 7748380185467472363532) (lf 8389369947) (lf 8389369947)) (node (lf 3408159) (lf 945864778902454322) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122313) (lf 3539313) (lf 1122313) (lf 1122313)) (node (lf 127005338427527) (lf 9371873817837565493278) (lf 127005338427527) (lf 127005338427527)) (node (lf 120410416439435) (lf 1157536165915082788) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980222125) (lf 909809593067159572) (lf 16980222125) (lf 16980222125))) (node (node (lf 1216014782356914191) (lf 6198808653873847435288) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 3288719377) (lf 8043708257722201391158) (lf 3288719377) (lf 3288719377)) (node (lf 14027432081) (lf 630578717978099720) (lf 14027432081) (lf 14027432081)) (node (lf 205617131094070) (lf 747680004871340054) (lf 205617131094070) (lf 205617131094070))) (node (node (lf 100615582834835) (lf 6863008534118911098904) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622761) (lf 1157502079175065608) (lf 12416622761) (lf 12416622761)) (node (lf 5973286937) (lf 9224263824355973709832) (lf 5973286937) (lf 5973286937)) (node (lf 3260675) (lf 7305658340891777351716) (lf 3260675) (lf 3260675))) (node (node (lf 51131384569883) (lf 7379508363183486566428) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564861) (lf 141297310679060) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 738668406630416398) (lf 16980353181) (lf 16980353181)) (node (lf 3162419) (lf 9002920943954426413126) (lf 3162419) (lf 3162419)))) (node (node (node (lf 92919001325703) (lf 3309947) (lf 92919001325703) (lf 92919001325703)) (node (lf 11342766217) (lf 9150485872852442087464) (lf 11342766217) (lf 11342766217)) (node (lf 1712333) (lf 1157540564095877158) (lf 1712333) (lf 1712333)) (node (lf 132507191861423) (lf 909817289648668692) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7600842263877932630150) (lf 7526983234382605828120) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 168229171789875) (lf 9372062982216054931510) (lf 168229171789875) (lf 168229171789875)) (node (lf 133605361377491) (lf 747672307484491784) (lf 133605361377491) (lf 133605361377491)) (node (lf 1702429936633724986) (lf 9002902903167637831702) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 7896026205551422750854) (lf 9371783742546483036184) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819325083) (lf 1157540562082611208) (lf 12819325083) (lf 12819325083)) (node (lf 67626341195803) (lf 693631310173995020) (lf 67626341195803) (lf 67626341195803)) (node (lf 3211535) (lf 9224263839749136498724) (lf 3211535) (lf 3211535))) (node (node (lf 52228882915351) (lf 8043618171436002656284) (lf 52228882915351) (lf 52228882915351)) (node (lf 14295867593) (lf 137449758998548) (lf 14295867593) (lf 14295867593)) (node (lf 17114587343) (lf 6051225688587089690638) (lf 17114587343) (lf 17114587343)) (lf 3522881))) (node (node (node (lf 1171595) (lf 6862891436130552741904) (lf 1171595) (lf 1171595)) (node (lf 1351112876781576204) (lf 9371765740242601426990) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 131405666967755) (lf 137449758998578) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846332147) (lf 134148203626516) (lf 16846332147) (lf 16846332147))) (node (node (lf 97316511015049) (lf 7822176175558769311768) (lf 97316511015049) (lf 97316511015049)) (node (lf 134153036562613) (lf 9372026955618059157562) (lf 134153036562613) (lf 134153036562613)) (node (lf 16443449557) (lf 6125012661583527231496) (lf 16443449557) (lf 16443449557)) (node (lf 14020102025499227619388) (lf 8781388854094412939290) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 50031738724379) (lf 8043744270026546003992) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 891801246301208588) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356811) (lf 693631311784656908) (lf 138003676356811) (lf 138003676356811)) (node (lf 3408153) (lf 7453376409769309945894) (lf 3408153) (lf 3408153))) (node (node (lf 8191210140627843072142) (lf 9372080982320913285148) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 127008023109831) (lf 1157555956185153558) (lf 127008023109831) (lf 127008023109831)) (node (lf 1810593) (lf 9224110705267177717774) (lf 1810593) (lf 1810593)) (lf 3490125)))) (node (node (node (node (lf 2483200005) (lf 3211631) (lf 2483200005) (lf 2483200005)) (node (lf 12080971941) (lf 7527109338470707314718) (lf 12080971941) (lf 12080971941)) (node (lf 14564270217) (lf 1157559254988521498) (lf 14564270217) (lf 14564270217)) (node (lf 16712081609) (lf 8781559984283183562766) (lf 16712081609) (lf 16712081609))) (node (node (lf 774704907479523466) (lf 9150404794865009737744) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16040468655) (lf 9298086853637220974644) (lf 16040468655) (lf 16040468655)) (node (lf 7583965263) (lf 1157559258746617938) (lf 7583965263) (lf 7583965263)) (node (lf 136905641074869) (lf 7305604289999667413014) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10182981059645284720644) (lf 9297942723055982067736) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825655861) (lf 9371927891819419615318) (lf 3825655861) (lf 3825655861)) (node (lf 8191327264458147414166) (lf 9002758780282980319240) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056893) (lf 9224263834251578359834) (lf 1056893) (lf 1056893))) (node (node (lf 6862900449933387776138) (lf 6641584557038233780252) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325103) (lf 141296774037518) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 891789696731332620) (lf 6241820701) (lf 6241820701)) (node (lf 3211559) (lf 945866977925742642) (lf 3211559) (lf 3211559)))) (node (node (node (lf 22541666164741) (lf 3309943) (lf 22541666164741) (lf 22541666164741)) (node (lf 1035927981531652230) (lf 9298140884738121613342) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119860593516682) (lf 1071946879925600292) (lf 119860593516682) (lf 119860593516682)) (node (lf 16913105068) (lf 738675003700232212) (lf 16913105068) (lf 16913105068))) (node (node (lf 113809185431691) (lf 6862891440528599253016) (lf 113809185431691) (lf 113809185431691)) (node (lf 7583703081) (lf 9371873831031705026614) (lf 7583703081) (lf 7583703081)) (node (lf 1728595) (lf 639585915219591176) (lf 1728595) (lf 1728595)) (node (lf 8121131097) (lf 8781397859094644441110) (lf 8121131097) (lf 8121131097))) (node (node (lf 118208171548823) (lf 7822239225953552613400) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622825) (lf 141296371138568) (lf 16711622825) (lf 16711622825)) (node (lf 16711885015) (lf 9224281838754483224584) (lf 16711885015) (lf 16711885015)) (node (lf 3326211) (lf 9002758795676143108132) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736280084) (lf 9297969746852769595420) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105535) (lf 90168610816020) (lf 2105535) (lf 2105535)) (node (lf 8523604059) (lf 909805195020632078) (lf 8523604059) (lf 8523604059)) (node (lf 3309875) (lf 9003083073541012045894) (lf 3309875) (lf 3309875)))) (node (node (node (lf 110511187435657) (lf 3416479) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416524425) (lf 9372080988917983051816) (lf 12416524425) (lf 12416524425)) (node (lf 1679501) (lf 1157559255793827878) (lf 1679501) (lf 1679501)) (node (lf 140203773255855) (lf 1125990074983677972) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1187857) (lf 8043492068447412797464) (lf 1187857) (lf 1187857)) (node (lf 33538661834789) (lf 7896134307331279798330) (lf 33538661834789) (lf 33538661834789)) (node (lf 981902380739747986) (lf 945830694041583624) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 139105067032763) (lf 9002920917566147346454) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 84628054252200188107210760) (lf 8043681219631762702360) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 1157559253780561928) (lf 1548349) (lf 1548349)) (node (lf 67626072629275) (lf 891789696731086860) (lf 67626072629275) (lf 67626072629275)) (node (lf 3440913) (lf 9224281854147646013476) (lf 3440913) (lf 3440913))) (node (node (lf 52228882882575) (lf 9371783744745506291740) (lf 52228882882575) (lf 52228882882575)) (node (lf 1736904) (lf 1157515274254319638) (lf 1736904) (lf 1736904)) (node (lf 778321) (lf 7453178238191565750286) (lf 778321) (lf 778321)) (lf 3260743))) (node (node (node (lf 1663115) (lf 6715326490739862650896) (lf 1663115) (lf 1663115)) (node (lf 1450157) (lf 9298086850338686091310) (lf 1450157) (lf 1450157)) (node (lf 122609439695047) (lf 945864784204152902) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007157) (lf 1071965570347876372) (lf 2007157) (lf 2007157))) (node (node (lf 7674638256168252833928) (lf 9150341748868272947224) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499191) (lf 9372081008709192351820) (lf 1499191) (lf 1499191)) (node (lf 48934106587159) (lf 7748326140072920563720) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980549853) (lf 7305658335394219212826) (lf 16980549853) (lf 16980549853))) (node (node (lf 1270064576834273307) (lf 9372062965723380514840) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685058205) (lf 945844441829752844) (lf 12685058205) (lf 12685058205)) (node (lf 120410684874907) (lf 9002704739286475030540) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522841) (lf 9224263840848648126502) (lf 3522841) (lf 3522841))) (node (node (lf 270361) (lf 6715389548831227346974) (lf 270361) (lf 270361)) (node (lf 1035941177416278150) (lf 1157562553255018518) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2105553) (lf 7748380186566983991310) (lf 2105553) (lf 2105553)) (lf 3277139)))) (node (node (node (node (lf 13355786375) (lf 3309935) (lf 13355786375) (lf 13355786375)) (node (lf 161631296618535) (lf 8855274911780210950174) (lf 161631296618535) (lf 161631296618535)) (node (lf 50033081294923) (lf 90170758414372) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355549855944) (lf 9002956941965119864846) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 918828892453707914) (lf 8043618164838932889616) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16040452263) (lf 9372080995515052818484) (lf 16040452263) (lf 16040452263)) (node (lf 5436416017) (lf 1157559260625666158) (lf 5436416017) (lf 5436416017)) (node (lf 1117027414004367540) (lf 6125057705276382412822) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 47830836387863) (lf 7379508360984463310872) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639541) (lf 9372026973210245202010) (lf 8120639541) (lf 8120639541)) (node (lf 999917328870719638) (lf 945830694041829384) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105597) (lf 9224281848650087874586) (lf 2105597) (lf 2105597))) (node (node (lf 8043618171440365453450) (lf 6715389547731715719196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819292319) (lf 1157536164438687758) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 7748524300655548481548) (lf 14832853197) (lf 14832853197)) (node (lf 3326247) (lf 1071972167417741362) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133852274697) (lf 3424633) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833174537) (lf 7379508369780556333096) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027432139) (lf 1157562554194542628) (lf 14027432139) (lf 14027432139)) (node (lf 69826572574767) (lf 909811792090447892) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96217938911371) (lf 8043483061248158040088) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879702673) (lf 9150548930943806783542) (lf 11879702673) (lf 11879702673)) (node (lf 185823237144659) (lf 7305550239107557474312) (lf 185823237144659) (lf 185823237144659)) (node (lf 2056315) (lf 909809593067388950) (lf 2056315) (lf 2056315))) (node (node (lf 118208171532435) (lf 9297978751853001097240) (lf 118208171532435) (lf 118208171532435)) (node (lf 67624059232307) (lf 738678858701897736) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564368537) (lf 9224470989938833129480) (lf 14564368537) (lf 14564368537)) (node (lf 3482023) (lf 945846087204618276) (lf 3482023) (lf 3482023))) (node (node (lf 121506572230797) (lf 7896026204447548293148) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105533) (lf 10804936724) (lf 2105533) (lf 2105533)) (node (lf 8523603999) (lf 1125977980355641358) (lf 8523603999) (lf 8523603999)) (node (lf 3359035) (lf 9002956974950468698186) (lf 3359035) (lf 3359035)))) (node (node (node (lf 900812294115631238) (lf 3359103) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12550774923) (lf 9150404810258172526636) (lf 12550774923) (lf 12550774923)) (node (lf 44535523106831) (lf 111061479538738) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144046262788145326) (lf 945847186716147732) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 26939175854089) (lf 6346436649659320827928) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987297813) (lf 8043735281518988918842) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 5682272789415183171592) (lf 1744981) (lf 1744981)) (node (lf 138005018534075) (lf 9003083047152732979222) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 828750302635278472) (lf 9371846792941266337816) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8389107771) (lf 141296639574028) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139091) (lf 1098955282677137420) (lf 138003542139091) (lf 138003542139091)) (node (lf 3178773) (lf 9003083054849314373668) (lf 3178773) (lf 3178773))) (node (node (lf 87421577519247) (lf 9371873816738053865500) (lf 87421577519247) (lf 87421577519247)) (node (lf 179225630408775) (lf 141297310908438) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827037) (lf 9224065669270903930894) (lf 1827037) (lf 1827037)) (lf 3490121))) (node (node (node (lf 42334217707533) (lf 8043492064049366286352) (lf 42334217707533) (lf 42334217707533)) (node (lf 12684992653) (lf 9371927869829187059758) (lf 12684992653) (lf 12684992653)) (node (lf 122609439694991) (lf 1098987171535028294) (lf 122609439694991) (lf 122609439694991)) (node (lf 8121131093) (lf 1071967769371164692) (lf 8121131093) (lf 8121131093))) (node (node (lf 115459056910483) (lf 7600833261072361553944) (lf 115459056910483) (lf 115459056910483)) (node (lf 3691405335) (lf 9298122896727891165262) (lf 3691405335) (lf 3691405335)) (node (lf 47834326425623) (lf 6125057697579801018376) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523833455) (lf 9002758790178584969242) (lf 8523833455) (lf 8523833455))) (node (node (lf 102815008792731) (lf 6641539521041959993372) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091037) (lf 1157559254048997388) (lf 16980091037) (lf 16980091037)) (node (lf 8191345281055680184474) (lf 7453223273088327909388) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293467) (lf 9224281855247157641254) (lf 3293467) (lf 3293467))) (node (node (lf 1319065) (lf 7600842271570151194654) (lf 1319065) (lf 1319065)) (node (lf 12101460473106039095304) (lf 1157516374034399258) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1982694) (lf 891790796242960398) (lf 1982694) (lf 1982694)) (lf 3424597))))) (node (node (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 2751766533) (lf 6862999530218191224862) (lf 2751766533) (lf 2751766533)) (node (lf 13490512009) (lf 909815645750247450) (lf 13490512009) (lf 13490512009)) (node (lf 16040911047) (lf 1125977980355887118) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797121271134789636) (lf 9371729694952907980816) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1433647) (lf 7896026217641687826484) (lf 1433647) (lf 1433647)) (node (lf 131406606491791) (lf 1071967772794011722) (lf 131406606491791) (lf 131406606491791)) (node (lf 7852433461) (lf 1126015363751493652) (lf 7852433461) (lf 7852433461))) (node (node (lf 46730922074117) (lf 7379481339386699038744) (lf 46730922074117) (lf 46730922074117)) (node (lf 855785096552431766) (lf 9298239990318203011150) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311441748119) (lf 8781388844198808289288) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153061709118554334) (lf 1071941381091901466) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 120407060603019) (lf 7822131141761518780444) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228309039) (lf 725162012908371982) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 747674507313201164) (lf 1810525) (lf 1810525)) (node (lf 3473693) (lf 9224443984833743274022) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 13355901063) (lf 13355901063)) (node (lf 100616656707719) (lf 8043708244528061857822) (lf 100616656707719) (lf 100616656707719)) (node (lf 181425459019851) (lf 909817289648668705) (lf 181425459019851) (lf 181425459019851)) (node (lf 16980517069) (lf 747680004065902612) (lf 16980517069) (lf 16980517069))) (node (node (lf 43433863553039) (lf 9372026932528314974224) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403384938639) (lf 9371846809433940754486) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448465) (lf 630578715964833800) (lf 14027448465) (lf 14027448465)) (node (lf 8120885303) (lf 8781388851895389683734) (lf 8120885303) (lf 8120885303))) (node (node (lf 1252047979033067543) (lf 9150395792063801491480) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416639145) (lf 9372081032898448162936) (lf 12416639145) (lf 12416639145)) (node (lf 8120901717) (lf 7748524298456525225992) (lf 8120901717) (lf 8120901717)) (node (lf 3219847) (lf 9224443978236673507354) (lf 3219847) (lf 3219847))) (node (node (lf 51129237069845) (lf 7600842270470639566876) (lf 51129237069845) (lf 51129237069845)) (node (lf 516145) (lf 1125988427059118094) (lf 516145) (lf 516145)) (node (lf 14832803997) (lf 9002956940865608237068) (lf 14832803997) (lf 14832803997)) (node (lf 3506477) (lf 1126034055449444402) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9740205152083657170948) (lf 3219847) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11342766245) (lf 8043618178033072422952) (lf 11342766245) (lf 11342766245)) (node (lf 13758980237) (lf 909818394999078950) (lf 13758980237) (lf 13758980237)) (node (lf 13503584177088541343790) (lf 747687700647411732) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 113811198828687) (lf 6715326495137909162008) (lf 113811198828687) (lf 113811198828687)) (node (lf 1378133375436881971) (lf 9150666024534118629430) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 118211795902611) (lf 675614712372822024) (lf 118211795902611) (lf 118211795902611)) (node (lf 1702429936701104218) (lf 7453376400973216923670) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 7896026205551489900690) (lf 8043618169236979400728) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 11585104751533025091610) (lf 1157533965012746248) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 51133398278219) (lf 7748272099076415275020) (lf 51133398278219) (lf 51133398278219)) (node (lf 3211529) (lf 7748524313849688014884) (lf 3211529) (lf 3211529))) (node (node (lf 990895282853224588) (lf 9371765730346996776988) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105521) (lf 130852689133588) (lf 2105521) (lf 2105521)) (node (lf 14967038159) (lf 7453160223793056235534) (lf 14967038159) (lf 14967038159)) (node (lf 3440961) (lf 9003083080138081812562) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1155211) (lf 5829873768000938803216) (lf 1155211) (lf 1155211)) (node (lf 12483674250) (lf 7600878309163263246382) (lf 12483674250) (lf 12483674250)) (node (lf 52232104501263) (lf 141303216980018) (lf 52232104501263) (lf 52232104501263)) (node (lf 1974511) (lf 111055640870932) (lf 1974511) (lf 1974511))) (node (node (lf 82209907429036952849072136) (lf 7379454317788934766616) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 134702859460773) (lf 9150566947541339553850) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564368595) (lf 8781325793804024987656) (lf 14564368595) (lf 14564368595)) (node (lf 1144052310303523002) (lf 7305649328194964455450) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1269787) (lf 9298086838244058185752) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 1157515273583230988) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066955) (lf 675616913275142156) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 1071947978161668134) (lf 3277079) (lf 3277079))) (node (node (lf 8191075032088930599054) (lf 9298140883638609985564) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 113812943986823) (lf 945844442500841494) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810649) (lf 7748371179367729233934) (lf 1810649) (lf 1810649)) (lf 3293515)))) (node (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 98967590600869) (lf 6863008537417445982238) (lf 98967590600869) (lf 98967590600869)) (node (lf 1712329) (lf 1071945232335880218) (lf 1712329) (lf 1712329)) (node (lf 16175128745) (lf 9002902898769591320590) (lf 16175128745) (lf 16175128745))) (node (node (lf 112711552835723) (lf 7379517363785671557136) (lf 112711552835723) (lf 112711552835723)) (node (lf 11142328850567662002190) (lf 7822347327737772490804) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 8781650092566125297806) (lf 1157562556744679498) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104664576213) (lf 6051225692985136201750) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46732801187861) (lf 7895990173451506008088) (lf 46732801187861) (lf 46732801187861)) (node (lf 855785096552431766) (lf 9372026969911710318676) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 118211661586583) (lf 7453232278088559411208) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061708313116862) (lf 7748524308352129875994) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 102815008776331) (lf 9150296715071022415900) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341871) (lf 738678859104550926) (lf 8523341871) (lf 8523341871)) (node (lf 6241869853) (lf 8781397853597086302220) (lf 6241869853) (lf 6241869853)) (node (lf 3490079) (lf 1071965570347876402) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271621) (lf 3211639) (lf 13745036271621) (lf 13745036271621)) (node (lf 1035927981531660455) (lf 8043744273325080887326) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 119860593524939) (lf 945846092506480676) (lf 119860593524939) (lf 119860593524939)) (node (lf 16913400012) (lf 945838390622994452) (lf 16913400012) (lf 16913400012))) (node (node (lf 1216014783430656015) (lf 6420169582758764707864) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 7583703087) (lf 8855364996966898057270) (lf 7583703087) (lf 7583703087)) (node (lf 16174948553) (lf 7305541231908302716936) (lf 16174948553) (lf 16174948553)) (node (lf 205616728162358) (lf 7305658333195195957270) (lf 205616728162358) (lf 205616728162358))) (node (node (lf 118207768879251) (lf 7379517368183718068248) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622745) (lf 725157614459142152) (lf 12416622745) (lf 12416622745)) (node (lf 8120901657) (lf 7748542312855034740744) (lf 8120901657) (lf 8120901657)) (node (lf 3285391) (lf 7453232293481722200100) (lf 3285391) (lf 3285391))) (node (node (lf 51129237020685) (lf 7600869292068403839004) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564857) (lf 88521021014036) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 747675606019375118) (lf 1826911) (lf 1826911)) (node (lf 3195187) (lf 9224281872839343685702) (lf 3195187) (lf 3195187)))) (node (node (node (lf 110511187370119) (lf 3342715) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879653541) (lf 9298059825442386935848) (lf 11879653541) (lf 11879653541)) (node (lf 14027432077) (lf 1071947981584711718) (lf 14027432077) (lf 14027432077)) (node (lf 140203773452495) (lf 945846087204503572) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7600842271574581174410) (lf 7600770210677578252312) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 168229171806259) (lf 9372080996614564446262) (lf 168229171806259) (lf 168229171806259)) (node (lf 120410953375891) (lf 74770146295816) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204713140467) (lf 9224263832052555104278) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1253401) (lf 7600959361861928157208) (lf 1253401) (lf 1253401)) (node (lf 16845889723) (lf 1071945231127920648) (lf 16845889723) (lf 16845889723)) (node (lf 67626072694859) (lf 738667307118788620) (lf 67626072694859) (lf 67626072694859)) (node (lf 3244303) (lf 7748542328248197529636) (lf 3244303) (lf 3244303))) (node (node (lf 52228882915343) (lf 8855274910680699322396) (lf 52228882915343) (lf 52228882915343)) (node (lf 14228750536) (lf 141304022384660) (lf 14228750536) (lf 14228750536)) (node (lf 14966972575) (lf 6125012664882062114830) (lf 14966972575) (lf 14966972575)) (lf 3547567))) (node (node (node (lf 13624270987) (lf 7600761199080276983824) (lf 13624270987) (lf 13624270987)) (node (lf 11068316686594672459788) (lf 7896134300734210031662) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912858300559) (lf 141304022384690) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662547) (lf 137447141163028) (lf 16443662547) (lf 16443662547))) (node (node (lf 7674566190327676371080) (lf 7895963151853741735960) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 134152768102564) (lf 9372026963314640552008) (lf 134152768102564) (lf 134152768102564)) (node (lf 16443482325) (lf 693629112761401352) (lf 16443482325) (lf 16443482325)) (node (lf 114852675792889672658288700) (lf 9002749782979330211866) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 50031738740763) (lf 9150548914451132366872) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 1157533965281181708) (lf 12685107357) (lf 12685107357)) (node (lf 122610245001371) (lf 7305604284502109274124) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424537) (lf 7748524314949199642662) (lf 3424537) (lf 3424537))) (node (node (lf 1318945) (lf 6862945487022662680606) (lf 1318945) (lf 1318945)) (node (lf 118211393151111) (lf 1098966829831716886) (lf 118211393151111) (lf 118211393151111)) (node (lf 1777873) (lf 747675606824828942) (lf 1777873) (lf 1777873)) (lf 3162451)))) (node (node (node (node (lf 9597689991) (lf 3244399) (lf 9597689991) (lf 9597689991)) (node (lf 12081004709) (lf 7822257243650597011486) (lf 12081004709) (lf 12081004709)) (node (lf 1646729) (lf 1125988427864424474) (lf 1646729) (lf 1646729)) (node (lf 16712081577) (lf 9002920913168100835342) (lf 16712081577) (lf 16712081577))) (node (node (lf 918820095555379338) (lf 9371765723749927010320) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 131403519221927) (lf 9371873829932193398836) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465169) (lf 1126015366369067090) (lf 5436465169) (lf 5436465169)) (node (lf 139104664330421) (lf 7453178242589612261398) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10182981059645553156100) (lf 9371729699350954491928) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8120639543) (lf 9150666042126304673878) (lf 8120639543) (lf 8120639543)) (node (lf 999917878962176150) (lf 9224119709167897591816) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1056889) (lf 7748542322750639390746) (lf 1056889) (lf 1056889))) (node (node (lf 8043492070650799079562) (lf 6862945485923151052828) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325087) (lf 891801246435426318) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 909804095509250060) (lf 8389369933) (lf 8389369933)) (node (lf 3227943) (lf 1071967769371164722) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40133852209157) (lf 3342711) (lf 40133852209157) (lf 40133852209157)) (node (lf 1384489) (lf 9371927861033094037534) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 1157555957124677668) (lf 1679437) (lf 1679437)) (node (lf 138554572898476) (lf 747682203089190932) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 96216999387271) (lf 7379400274593406222360) (lf 96216999387271) (lf 96216999387271)) (node (lf 7583703057) (lf 9371900852629469298742) (lf 7583703057) (lf 7583703057)) (node (lf 50033618231379) (lf 5534662808028219293704) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710125068344) (lf 9002758787979561713686) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 118207768879239) (lf 7896026202248525037592) (lf 118207768879239) (lf 118207768879239)) (node (lf 16711622809) (lf 725162012505718792) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 8781596009781667708936) (lf 14564384921) (lf 14564384921)) (node (lf 3350935) (lf 9224119724561060380708) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280076) (lf 9371756723147742019612) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548473) (lf 141298250317844) (lf 1548473) (lf 1548473)) (node (lf 6376087583) (lf 945833992576466958) (lf 6376087583) (lf 6376087583)) (node (lf 3326259) (lf 9224444002425929318470) (lf 3326259) (lf 3326259)))) (node (node (node (lf 110512261243017) (lf 3441021) (lf 110512261243017) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 7822230229749414133804) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695823) (lf 1157562554328760358) (lf 1695823) (lf 1695823)) (node (lf 1144046262788341966) (lf 91262820859924) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 9346855575561) (lf 9150296712871999160344) (lf 9346855575561) (lf 9346855575561)) (node (lf 29140480991253) (lf 8043708259921224646714) (lf 29140480991253) (lf 29140480991253)) (node (lf 1089988771796639890) (lf 1071931485487005704) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204578857179) (lf 9224281846451064619030) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 84628054252200188107194376) (lf 8855337958876459368472) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094124085) (lf 1125988426656464904) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357961242) (lf 909804095509004300) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3457297) (lf 8781596025174830497828) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614550798358) (lf 8043699236229295472668) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1736908) (lf 747686058896179222) (lf 1736908) (lf 1736908)) (node (lf 761937) (lf 7748326143371455447054) (lf 761937) (lf 761937)) (lf 3293511))) (node (node (node (lf 1155085) (lf 6862900443329807499280) (lf 1155085) (lf 1155085)) (node (lf 12684992677) (lf 9371873826633658515502) (lf 12684992677) (lf 12684992677)) (node (lf 131405532717255) (lf 1157540566243360838) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389599349) (lf 1098987168514752532) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403111059) (lf 9297915701458217795608) (lf 10403111059) (lf 10403111059)) (node (lf 31339772796951) (lf 8043744299713359953998) (lf 31339772796951) (lf 31339772796951)) (node (lf 6376054867) (lf 8781343808202534502408) (lf 6376054867) (lf 6376054867)) (node (lf 16980549821) (lf 7453232287984164061210) (lf 16980549821) (lf 16980549821))) (node (node (lf 1270064576834289691) (lf 9372080980121890029592) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091061) (lf 1157540562351046668) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855771) (lf 6125057699778824273932) (lf 138003407855771) (lf 138003407855771)) (node (lf 3195163) (lf 7748542329347709157414) (lf 3195163) (lf 3195163))) (node (node (lf 270353) (lf 6862963501421172195358) (lf 270353) (lf 270353)) (node (lf 1035945575462789254) (lf 738678859909857306) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1712289) (lf 8781397854696597929998) (lf 1712289) (lf 1712289)) (lf 3293523)))) (node (node (node (node (lf 10134610055) (lf 3342703) (lf 10134610055) (lf 10134610055)) (node (lf 161631833489447) (lf 9150422816960100646942) (lf 161631833489447) (lf 161631833489447)) (node (lf 1486237360290627659) (lf 141298250432548) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 136355549855912) (lf 9003083042754686468110) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 918828892453732493) (lf 8043681215233716191248) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819226767) (lf 8043618185729653817398) (lf 12819226767) (lf 12819226767)) (node (lf 7583965201) (lf 1157562559160598638) (lf 7583965201) (lf 7583965201)) (node (lf 1135041812513849524) (lf 738672805616582678) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 47832447000599) (lf 7600869289869380583448) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825541145) (lf 9372063002007264231514) (lf 3825541145) (lf 3825541145)) (node (lf 1777753) (lf 1071931485487251464) (lf 1777753) (lf 1777753)) (node (lf 2105593) (lf 8781596019677272358938) (lf 2105593) (lf 2105593))) (node (node (lf 8043618172539877081226) (lf 6862963500321660567580) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325175) (lf 945844441963970574) (lf 17114325175) (lf 17114325175)) (node (lf 16980353243) (lf 8781541968785162420236) (lf 16980353243) (lf 16980353243)) (node (lf 3424553) (lf 1098993765584617522) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724719606218145800) (lf 7822230227550390878248) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027432139) (lf 91270270042150) (lf 14027432139) (lf 14027432139)) (node (lf 62129856700463) (lf 945840589646282772) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 113811198697611) (lf 6198817661073102192664) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879686313) (lf 9298122883533751631926) (lf 11879686313) (lf 11879686313)) (node (lf 185823505580115) (lf 7453124191697502322696) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827377979483) (lf 945838390623223830) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 118209782145171) (lf 9371765728147973521432) (lf 118209782145171) (lf 118209782145171)) (node (lf 67624059232283) (lf 747686057956655112) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885001) (lf 639588114242846732) (lf 16711885001) (lf 16711885001)) (node (lf 3514795) (lf 1071946878650040356) (lf 3514795) (lf 3514795))) (node (node (lf 846764701413228684) (lf 8043600157037493141532) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1515697) (lf 108862456250388) (lf 1515697) (lf 1515697)) (node (lf 14967070935) (lf 6051207674188580175886) (lf 14967070935) (lf 14967070935)) (node (lf 3506491) (lf 9224317903835385970762) (lf 3506491) (lf 3506491)))) (node (node (node (lf 900812294652502150) (lf 3383707) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12550791307) (lf 8043618180232095678508) (lf 12550791307) (lf 12550791307)) (node (lf 61028197556295) (lf 141300800766002) (lf 61028197556295) (lf 61028197556295)) (node (lf 1144045712428351662) (lf 1071947978161569812) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 44531361898505) (lf 6420223625954293252120) (lf 44531361898505) (lf 44531361898505)) (node (lf 93089501971846011145191444) (lf 8043744288718243676218) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135158293) (lf 6051207670890045292552) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144052860663513306) (lf 9224443976037650251798) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 972865490711134344) (lf 7822347312344609701912) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094074925) (lf 725162012774154252) (lf 4094074925) (lf 4094074925)) (node (lf 121510733439131) (lf 1125976880844013580) (lf 121510733439131) (lf 121510733439131)) (node (lf 3277077) (lf 9224443983734231646244) (lf 3277077) (lf 3277077))) (node (node (lf 105014032031895) (lf 8043735265026314502172) (lf 105014032031895) (lf 105014032031895)) (node (lf 179226167279687) (lf 891801246972297238) (lf 179226167279687) (lf 179226167279687)) (node (lf 1827033) (lf 6125057700878335901710) (lf 1827033) (lf 1827033)) (lf 3539273))) (node (node (node (lf 42334217805837) (lf 9371720687753653223440) (lf 42334217805837) (lf 42334217805837)) (node (lf 1548461) (lf 9372026949020989390894) (lf 1548461) (lf 1548461)) (node (lf 131405532717199) (lf 1157559257941311558) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121131061) (lf 1098989367538040852) (lf 8121131061) (lf 8121131061))) (node (node (lf 15944596496389) (lf 7895981166252251250712) (lf 15944596496389) (lf 15944596496389)) (node (lf 4228309015) (lf 9371909873022863589454) (lf 4228309015) (lf 4228309015)) (node (lf 5839151127) (lf 738665109035188232) (lf 5839151127) (lf 5839151127)) (node (lf 8523833407) (lf 9224119719063502241818) (lf 8523833407) (lf 8523833407))) (node (node (lf 120407194837147) (lf 6715326497336932417564) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 1125988426924900364) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675162) (lf 7748371178268217606156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326235) (lf 8781596026274342125606) (lf 3326235) (lf 3326235))) (node (node (lf 1319057) (lf 8043564129339985739806) (lf 1319057) (lf 1319057)) (node (lf 1477229061658451976) (lf 88521021210650) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 958501) (lf 909805195020877838) (lf 958501) (lf 958501)) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p36850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42fe45780a7117142f617183ab21771ee442a87c4a1731c5c27287fb0e72202428085daa1571fcc83bc8310ef11e1e3c3873d0f4a09aa4b1c31d20d5090e83b81cb02ce0464019802f00620284006800b001e00b48558963075e427485c88bf1a9e090c6a850b9878204648564963a15641dc0e58119005e00c4006800b001e00b44b1909f117e353c85bc2471aa1057608c815ca16b186c46b50b3842e353a5b3c2bf06e608345b38b65079542c608c909ea14f0d848534c3d800e41b261dcc3b187a0f2a857c1fd211617c41e550ad86664262855c1a101aa019c836509b8cda17f24b1c167014207e40f28167213605b44b150a9841a0dcc17550a7858a0e042ecc5d905bd429630585fca1470dcc850c2bf0795427e0fe815c92c70ecc05081e70742177c2e285cf211624440538962a13b07e40f2509b876602840f383970742177c2e7908b120b250c0538904a13327c484bc54102bd27be4f783331191425623083dca1271e241d5873f0f952eee5dc8bbb0795293e47b908d149d42460348447012d423e30285fc93f727ec84688c2991b32343b2422f8c1208ba846c1fd0a82058a845c1fd02c542260fc839703c91d363a688470fc1421e0158008a10b32343ca5083884a420658f87f2a0ff201c426507d816241ee27c87d2a0f33f3c3f0503d89fa40f41ef5077806200bc0e58766a0eb02c43cb84f990621d3a27ac4f909ea176a839c3dd20e31f44393906f8fc2108a3b3c3010ecd41b622a80968e571d3c3958797043941ae38a8599075606e43e288550f0541a61d5882710521f22397c1770ef61cbc3f28426a0cf1fcc424c83110911eee20283f08f0b019c13c80948ecf048c3b3872f0f32087a2ecc7b90f761ce439d87c50f0a0eac2ec81b88437086c09190658f32418e40d8766960f1c8438e871b161a18f4583418d8bd6178c1e483b5031a15fc07c81e8a0c3154c820505f900e1f5a39bc79d09821cdc3fc505d8022416e818800120b33fdc3bc4733839205da398c0010e661cc282bc7370f3941563ce83e1209f1cdc3ec4bf9908e1d323d9c50f004e053233ec67d0e421c6c8228bf90cfa1c8438e871b0f661b8c36f83390bf6196414382fb201b403455a4fd18e421c7c30e861f07f608dc1ee821d0fae201c3cd47b388ae2fe410c83b507860c2433e8545209e15cc21684771fa21eca829c6010c39414626e83d69fa31c8438f871d0e360bec82887270f5e0b3c19c86e10bf6196414382210f361ccc3eb8fd107b94146390871f0f2a1f4410f83dd046e0fec31247b38cfa1c8438f8c7705f61ecc55a87af0e4e180430f879520211ece38e871b06721b84336826718fe0a1c3d982210e5e1e62827c67d0bd6178c823857ca09b1f4439387e1084d412e0e4814ca09340dc1f04bf98cfa2fe463190478ce2410e30085fc97f319f48238bf9096a17ac2f18545208615f2823c7210e3641163008656a087115c23b8c5b208313ec81fc3e1207b130481bc7d1191b211c3f84bf98cfa1c8438e871b0dc61b7c2fd90250cb12c7e41887e28cfb1c7438d8bf90dc61b7c2fd866d0ce219f464a90210bfe30c233ec3390cfa1fcc3fb872b0e661f8c3da8ab50e421c74317901d086e40f42128c5e956b0bec167467d8cfa0bec38f871b203a40f426086a70d522c7a33ec339206e0ed410c83c306122ad426084bd203a40f433e8c8d0aa2305281ecc5f0aa2300233ec2cf0f5e1c9c417867d0d5d2ad680e8ab4a07713c455b4ab58e421c7438d903b158e1a8c5648ab50c7e4094536503b89e617d42f18489091e008c81c503784320ed41e1830918ce324464e82fb059e1ebc3da87270e6620bc3fb903709e613ec27f8c7b17da009c81cc40507ed40de64887210e3e1c742f885e30d5e12f433c8abf0c3a10142894bf98bd6178c5fc901d0af940d622383d6a0671c8438e84470c5d4086390871d20411d76422875ca063068c0ba4aaf8c8218f4557502f85a240a2816c2fb205713ec80c5029859a405c25f5027900e1fda812c2590c61408e40d87f4a04309ec3184ac78e421c7c38d8acd158e18ec558501f880a1872808c237043d1ece38f871d0f661fd41659011097d4076390871d20371114317501989820b3c80bc7f7100e1ed280ac28d0441307e42387ae97f31c74338872117f218c413d8c1f200a17fc63550138346004408b4bf98ce215cc38e871b17f21b82808c6810d0a2b2a807c21f0f2a1c9c3d782ce985b0be46164bf98a8a2fe2806c22120173f3c3d74c2d985a0b1a804c2cb185b1ebc3938795043d2fe6390871d17f218c413d8c2d200a17fc6464791908a1e425fcc3390e421c745fc9007886e18ba802c71f0e3a0f0c1de900185d21a6a5fcc4250fc61f94395872f0f621dec390871f0e3a0f0c1de863104f60a04174869b20022fe42ff8c14a00305d48008bcb176e400e16c82cca003068c5be8fff85b60b323a4c8450e913ff640d87b29ff710947fcc0010fc63fde41887289feb012c0794ff381d6005c03180cc95031aa45404ff18d4e2c2a7f7c4271fdb201c3f34feb804600227f4c45f1fcf109c7f2c3e11fc73f643f04fe1803e00227efc0631fbb005c0044fdb80c600227ecc8470fa13f5e6088c890aa232427eac50f09b53f4e1ef8fd187f618727e7c8470f293f3622f83e09f971c8438d829d0cb1) (ReplayFast.packedGroup 6 0x1a140fc8119006600bc06e80df03ee0284006802d068a173c0f3817902f605fc114895d1282241c49789550e261b143b387bd0bf221744abc6a512b1217629d853512a213844a947bd8b6a1c4c25289570c7a1c1442e87431042198a3b3c5a70b560f42114c4a32126124400487a3045243721a2c02f0d0a093c1d0839d074a00cc86590c52186186c35290ea85ef093c1d283a1073a0e5c1da837f0d0a07e40f28033005e00c406e81f7001a002c3b388e7115a23e447288e311be1c4c1ad80a7036223ac3c087830b9e128c3a187390f7a1f141d5831705ee23d41a2853f0d8a1b042fc88f10b3e23da3b3c24f075a1a140fc81c903ca0464019802f01ba0284006800b20d643cc2e7876703cd43ce1d283a1073a0e5c1bf90f2a1ef22dc4ae8941125e1c4c1ad81b10f021e0c3a187390f7a1f141d5831705ee25641a286bd0d8a1b044aa895b0d26167c37c50f585fa24da3b3c02f00620354006800b05d2083412389490ece3542879c1f72186432c8628905217e1c4c1ad81b10f061ce43e283ab062e43b630d90eb92ca029c489506b849e0e941d0839d072e1a14019802f01ba07dc050800d0016003c39390e50b9e41aa872d0eb12b9429e2228432a147100c24550a188520f5a849c3e7001141ae25186130c3210144bac6590921249e202848a8e4f07dc8618905217e4304141c315214d093e34281f9023200cc017803101ba037c0fb80d501420034005800f005a42740f685dd0bc617142e585cf0ba20a0c0bc817b02fa1c9c1ba83cb049e239c47c88f111de23ac38984e1014e23b446f82b9215a071a127c37507960dd412782e88e4f07dc39388e111f223ac47280090e26029c16f88df11c608ac187472792ea07dc39390cb21d2439a393c1f70142249c15d90c1120a0b7c3934927879606ec8438d4e8507046405081f903da17442e585c50bc617742d7868503ca00bc01880df03ee00340058283124e22b447c88f111de1c4c2c784e1036623b43c087830e861ce440188090bb613d4291855711ea1af436286bf0d2a239447b836b0df125d6389894b0c362572493c02f006604643428283124e028484e81f903da178c851807104c9258e0fb90c5217e430c0d8838b05ee424a4a4c0650129249e05081f903da17442e785cb0bc60dac1e582bb2196431430d90c90e4f0c2c8614283823202840fc81ed0ba2172c2e285af0d0a0794019802f0062037406f81f7001a002c00790ed12960a0c47088ad11ea23c447783610e4d0a0e0178685023202840fc81ed0ba2003c005800d01be0374018803303ca43b44a585cb0b8a178c2d7909d03ee035487282831292249a4a5c7130e2e25d24a4c1190615249e87890a106aa249c1bd894905be24fc49d88b3127a0e144b14949916a2524496894d12960c741c5906aa1e3001c60f4927924a22c449189270e4f163c0d885230e4d204e3a088128507003c005800d01aa028408c909d03f207b42f190e50b8a0a0a876c119014207e40f685d10b9617142f185dd0b5e07dc87688e1115a23e447888ef06c206c4389858f0f021e0c27087430e7223b4401880909ea155c35e86c50d7e239447b837121df1a4437c50ed814207e40f685d10b9e178c84e81f701aa439430d90cb12ba43a4875c71321cd43a61118306a1cf24bc48e82df12810a0e0ce80652166353c15f8283079543960fc818f183e0afc1b683ca983f0254859468583f20464050802d0d0a0ebc0f685df02bd1d9660f8764a1c71cec41e477783661c9e2ed878310aa2022342c1f902b913862c484e08487424c0d841e5823200cc017803101ba037c0fb80a1001a003c0b381cb048607941d783b70782427434288ab117e0cb41938335118a231c46b871705be05c43bb87270eca04940e190b18b0e16842d388d511a213862d884e0a15b0f3404c42df87020b7a342c3c1023200b485642ff8e2e0b8c3dc87390f8a0bfc1d541e58486072c0b3802f005a42c40f288ab03f61a141d681c321c3169c86fc5ab07ad437630c8658a1b707ec2d580930389138629084b70bb6138486cc8090ff721543fd480f8e7e203c2ed50d5872a23241bf839b0746231c46d8e538e260b7a342c1cb005e00b4007800b01be03740188167048642c40f288ab03f622fc34283750386169c2d585ad0fda233446c88c106ce10ea5b3c5df09151e8e1f3802a84df1c7438f88d911ae164c1b386790a4e139413787fd107e1e8a3f6cb6701260f5a342c02d001e002c00681f701be0374018802f0066059c0e582432162079446588bf1156231486a90d906aa0de41be88c111b210ec46683cd11a21a1410b87ed1ca543660fd81c3079616ac2d682bf119a2364460836308751fb630d86a08f4f147c299853f0a72234c46b88d10d02164c85c443b8b2e09bc21d87a710221fb286bc85f10b94356006800f0e221c6c38e871f11b6236446b83630cf60c7417187b90e721f141d58385071605c4091877721a7211c3b250d18e221c6c38e871f11b6236446b838f219f0d8c18e90cd8cf642f20f2c02d005e059c12190b1023202840fc81e503ce0e841d685dd0b9e070c85f50cb920e029c4a750c98d4a1aa44b750bb9eb615447aa42df86ae0c5416283ab21760b7a863c8550f71431648b80a712d1430e48180a71265421e1238405210d430648080a7123d)) (q (ReplayFast.packedGroup 6 0x86e25181fb0b8e43842fc415d83f605720c5c39b21d105ee0bd857c82ff05e40f28033005e00c406e81f7001a002c0bf83130316086c47389f113320cbc19b81d3147a0e2c526421b86260cb41998335123a232c45b84f512b1062e0bf831302f2079408c802f006203740fb800d001600b40c58777117e22b40e980a511d62174121836111c20c9410d485d8e2e1c6447a861511e51dde1e085958232425a0c5c17f07860f04189817903ca00bc06e81f701420034005800f065a0c9c19983350316165442e8d4f0eee085a42ec0d500ca41b23bbc259120606622cac1f7036616540518387115623141c588d68b2b230c4578901122613d60e9838b86c21c5c1214283814e0294461417f82f2079408c8033005e00c406f81f7001a002c016817f0506239c4f889992116075428f853d0a86292452685950e2e1dda141c17f02f2079408c802f006203740fb80d501420034005800f005a423445f80a3014a237c475838b05062d746a78b59042a084c4678373057206641f5c39507950a0e007800d005a046484688bf11d60e2c2518065012e0a0c47083eb07660ed41ca839b0332238c2e0859d024217e429988ee87d725241b982b9001a003c42e4283915a0034005800f07d60e541cd88e50506238a1f5c949057222b4006800b001e242c47282830616238a1c5c119175e38d45d8821504260ae41b983cb0736086e471812111de06c6299819b8b8e0f8c28d417f82f2079408c8033005e03740fb80d5001a002c007817f0716066c46588b70146074c48381b116ba353c5ac821b075a13d210dc2bb07d60f2c13b88fa836300340078949036225342ec41b1916e0034005800f04820964874891d12820a0c497419b871605fc0bc802f01aa0284006800b0362066c1d983b5129a086c4678199072a241210dc1b101aa0e2c0cd894d02fe0034005800f1a9e00b40178033023205e4393839b050e00c410d8d5292ab1f441ef494d875a2524495c20d05d1249e2e085f8833700b40178033023205e40bf819b0e4e0a1c0d8800f0016003406a838b048225246a780311aa643a410dc21b216d1e1e29c84f08e4f1c9c2d74241857e1e1a0cdc1b105a20e2c0bc803101aa0284006800b001e066c1e283c7057e25246a78241119e35440cc8339185a354a0cdc78712922d745ac83cb06d6233c0ccc19b000e0662467c4a3129922e629c83d68f0f08341b9878683630e2c0bf8179005e03740fb80a1001a002c00781b1000e24ac49383b3076a0e541cd819b12aa029445c84a30b8208a41eb8803119d08a62e084a3076a0ecc2ce84290451249e495800f0016003406a817f071606c487882bf000e05e408c802f01ba07dc05090e9124e2d745ac83cb06da066c481c9551006029445c84a31205249e01780dd03ee0354050800d0016003c04b84a904b2066c4aa80a5124e22e645c891f12860a0c49949559156231c4648283118924ae016800f0016003406a817f071606c4878800702f20464019802f01421c9c2d784a312560ecc1da8963120a2552481c5c11205258e06a8c3d036124ae25182bf001a002c4958b5d16b20f2c1b68955833625362e088031207240c127492b89460afc04b890b0336249e2e08429124d242e006800f06da21763c287868e4f029c05289fa836305fc1c5817903ca00bc06e800d00161c9c0d883950f7b01c40ca41b1876a0ecc05087bd00ca01cc5ad81b1120a21740cc49058726354c17e81b28f7b0ed41d980a1032e06541cc87bd0946424c2e0848b0ac6240e85088cf8a7217e23dec1b10e264312393c17f071605e408c802f01ba0354050800d0016003c016872700e20aec0ca8c1f06da421c3c34727823202843de806500e62d748598b59057e0f2c1b681990e4e21762e0824f1007166c2ce83d68e4f353c3938247060d1ef606a8195183e0db415f8787050a2d745ac83ca8f0f2edc5d983ca8ecf12a484985c10d0b10a424545d987460e541cd90e48b5f233c051890a8aaf1f141d544f587460e541cd90f721c9086e17c821b014a24ca1bfc121126506c61bf81f7217e43041b081b10f061ce43e283ab063a43b21f5c3650f0e06c21c5c1e5001a002c007818a868b0bf4165424f894608a685185f88367231c05189028317035471a87851a9905fe08c802d213d05ee26a84d70ce216020bcc1e5023200cc017803101ba037c050800d0016003c01681f90d0a05fc1d7909d03da172c2e785d1031605f40bc817b036623e44778229045f0cac35188f4845323e447786a911c506ce1df83af03ee02841968327066a43944a581b30012089401582ab07d6186432b41b383ee430486182df1209062e08c80a103f20ebc0f685d10b9617142ee85af07860edc0fb818b115a23e447888ef0e26163c27081b311da1e043c187430e72200c40485db09ea148c2ab88f50d7a1afc87788f68317046405081f9075e07b42e885cf0b96171484e831303ee03541968327066a252c1148327066a252c196822f0316093c864893705ef1a8c49d424f9256253416f893e845f01c4196819d04b2307a114c1f7218a42fc86090c306c20e2c4b185d882ff1a140fc8119006600bc01880a1005a093c1ce83a105ee05fc47388df014e23ac2e784a303ce05e40bd909300121244117802a82ff0bdc12783a507420e741cb83b506fe) (q (ReplayFast.packedGroup 6 0x23fc1ab82591289079619a8327065a0c4c48f893312ca257c38b868105be0bfc4a1835f04b223f20d9c1fb09e604841f58933123224ec293868121721c5c2c385910fda24c42e0876683370cd4193832d076e046429c81e5041e066c49b892312de1c5c16f81b31289083e19a8327065a0edc48f893312ca1c5c16f81b31285079629c85a7066a0c9c1e181fb024224cc49d84a30bf2173446141d3866a0c9c196831303ee232c46288c711ae1c5c16f89ef03a6234434082ff06be096446041d3876e03540d9c5a703f6070c0e3818504b242b20c5c32702f6046414181b30b5e062c0518121120e06c4487418b82f60a0c2d7832703660cd419683c3076e0c4c0fb88cb118a235c38b82df13de062c46885270d020bfc1af88c103a614cc46984e1217223542c881890715074e251821b0486234c27088d483170a0c2d784a3064e06cc1e181fb0b4e14e42fc821b0b9a234c35488da82f707ec08c83330652062c0bd8a410242292c29b815e83170ccc0fd8119213105ee0fd859482bb05fc0bc81e5006600bc01880dd01be07dc06a80a1001a002c007802d0316057445f88e70146074c05288df11d6083c0bd8b5d176e061e142821282f70dd40fd811910ba08a447682270bbe179c29988ef0242138447188f1073613d41e582b902f6061c004822b0f4505ee0fd817b038a10b4214809884530dd425181fb0b4e14e42fc81c3038e171c03288ef0242238c1cd83cb057242b2107c11911c2083c388871d0e3e293c86788f4841f238447384a303f6046442e820f11da089c28f85df0a6614fc47788f50242138434088e311e242e41cd85930b2223dc474837d08520f2c2478297061d089e47684a30486089c47884e111dd083e4738539041d089e25181fb0b8e437c2fc420f91ce128c0fd81190b4e17e42e388ef0242238c1cd822707960ae410785a703f638d41e681c700ca0262113c8e706aa0de41be88dd149e10ec1e688e8831705fc0fd817903ca0464019802f01ba07dc06a800d0016003c016815d044e232c05181d3120e0aec0c5837504820f2c11483a307362574497812112a614d44ab431587de089401542f783f6070a120c3b516ba2ec4120806508aa0262114c375057607ec1e583a307362574497822912ad09be25083d284530f5434a86ba83170aec0fd891d0bb2062c1e587110e3a1c7c4ad90cf12b1062e1b7837d12b61c540c590e6844f00b4007800b001a037c06e802f006605e40bf815d03f6079408c822906ea09bc18a85df0bce17c4299853f0a72089c15d83cb07460e6c45683a307360bda113c0a3023207dc0508727121e244c48681210e2e06cc270891109ea089a18ac0a503aa04640fb80d50eee0dfc388871d0e3e0c54457819b12ca259c4af85270f4d22be08c818b0e3e1c6c456871f0e360bde09082f7127d0fae49a812112d50c561da8b5d062a2ec21bfc2bb06ea07ec08c83cb07460e6c30d837f033625a449986a512c90dfe1ba81fb05760f2c1d1839b0c36252c1bf84a304860fac3f688ad926e43244b847ed824224d427089388eef0754051811903ee0354393819b121e0fac48685210eee1c4438e871f122a244c3d3c6790b26176c86c84e48eef128c121891109c21c5c30d891284df09bc0c588c70f4e1c6c38f877711b51e9e0c588c705760dd40fd83cb0746236c30d87778d4a235a137c1f701aa0284393826f0bbe179c299853f0a72234c46b88d10e2e138446a84f50eee089e1138187085a05ea3bbc8d711a61a9c46344f586ea07ec0c181c284df128c0cd88d30c36235c38b83eb11a2138446a8243076a09bc3f688c087d70dd40fd85a703860fac0e34227a1260024113802a87d70194174820d21590c5612080652159090e0fd88b6845300b4007800d01be0374017803302f205fc0ae811903ee028412181d3014a13d43bb851f0be214cc29f85390f4e0dfc0c582bb03f608a449b896f12d60c5438b868105be0bfc4a2835507d508a615d81fb024224ec49a8717115e1a0427083cb217224e42c8822912610dfe08c896103160dfa3d3c1190f4d1dde15d8119115a1ddc30d819b031607ec466893712de1c5c16f894506de0e541e5871b0d4a25c2466c121127622bc466871b118523360fd83cb0746230e351893e916f168449348af863a1c5c1aa837d075624f43e2867b0e721ee41714777857607ec0c58933062a22bc30d89650e2e0b7c4a1836f07961c743bb8966915f0e8c1ca89691ca6250a456c119123e066c3d3c9230242062c48c44f5814607ec08c81f701421c9c48084f50a3e177c2f385f10a6614fc29c890f1226243438b868109c242e4488859112121d9e214824e89eb128c05181d3023207dc30d89130e2e0c740cd890f0ece13d438e89150eef0d8c86644f583f613d42fc47678b42169c48884e1121913d62e686a3122d090e016800f001a037c06e802f006605e40bf815d023207dc46282430576435487488c7216a05fc0fd8179005e03740fb800d001e1c5c18e82df11920dbc1e5871d11b20d8c33d82fe848723140fd811903ee028439389fb0486147c2f385330a7e14e43d388d311ae234446c87170d0213841be90b911aa070c2c88183030e1d9c4664243918a434425181fb0436234c30d88d70e2e090a1c5d0db1199090e12190b10bf1090e2e686a311b5) (ReplayFast.packedGroup 6 0x47458480a5171108fe38d8721114e001400188c312e607d403b8a5300760acc1358745047e1cec3aa80e901c6125c0508b092126232a11fc2b300761c6c38f872116460c8c29781f50ede1e7c0aa811905c608fc10c88cc85c7001400187210e36178c1e483b52126008c5848b3103da029451c426b8e361c844538a530566230c4b9803b0e3e2c8c191852f03ea01dc00b8019003a006c13580e90eaa1cec3b788cd02a909ae38d87210e3e17d42f1849716121244300861e82fb1c6c39088a7000a000c461897302fa09ac24b849d030a2c2457790930bce294c01d8b350032006c17145e78e421c6c0018005212617d42f180511196184c06284470cb212220bec71b0e42230c4b982ad05660ac453f8a5314c608940be8b3500320074171c8cd175909ae38d8721114e000c38f8b23118625cc191852f00ee1c7459283c707862344016803d00762bbc52988d704ae05f4531809904d619e41e68b0e84d71c7438d8721164a0d9c100871f1646230c4b983230a5e01dc38886b710761ce43d0826a82fb00b41e183c70e361c8401d8a5311ae095c100871f16460c8c297871d164a1c440be817b153619ec2f382e291af1c8438d85e307920ed40108025044a2e140f68a7f014628e20bec71d0e361c8459285eb07920f0c1de836906c60d744f58a9b15da070c0bd817d0042089451c8b85014629fa468c1f502ae03a43b7883f0ea92336390871b0be2178c1e183b50a360c3c3ffcb19023e024a39fc73f0ffd0fbe390871b0bea0f241e383ef003a0fa458480f315de229c01e80a51661232e38d87210bea0f1c1e480f3114e178c24b8b09118f0614223848a91870b7c45788b711831c8438d871f164604bc09688bf96321a9c04948b780ce00222d7c5eb07920ef42d748af87920f0c2f88160915b210c42ec8110ee521160378021001106e61b481b8850719ec14145b198d631541e183b517e20c1c2d841318be2178c1e483c3076a04c4845801703d920be3c581d88feb217c3c547ed8c0219623edc6b10f5e1f1e423882e8f7312f480b82ca8f4f01940194089811200223d1c71f0e3a1c6c59386a716351dde2ed86b721c6202a3b3ca830c7e2c323a2c7210e3e18923a0c3c3077a0ed4185822301ee1c9e1a982668bcf1adc3dc88551075176620b83d28baf1c8438f8605049a187a2d8c2f9012516be03281c28b2b0eac3e3873b107a1ada2c9c7110b0f20ec35b451f85c6431c3b644f58e421c7c30282470c3d138617d809288771e0c42a876c885b1cf441343eb8e421c7c30f80570c390ea6390871d0c610e2e35b83ff108220a43ed437f8212040c4db4375841a0bca1afc0730011023e047800881271c6c38f8acd0e421c74317835f01250bfe15b849f0cc90a0e1b186f081270a0c390871d0c5e18c438d85eb07920ef417f8375138e024c0e343758e361c7c566872115921c7456787110be20f241e1859906d21bc415a885307520c841918739148a24fc41181650cca015c24d8aa685ff1c6c38f8acd0e3a2b3c2f885eb0cea19e481d42b586d2166435b86f110760a5e42a885285071c8438e862f0c621c6c38f8acd15922b3c38885eb07920ef41418a4506420ad414b83750d6e20ec41e87390e76214c41286650bae127c378889706d2024417f43758e421c74317871b0e3e2b341afc5270a562adc1e68aa6852f1c7438d871f159a19dc56742838e3a1c7c141828b8cde13ac34c42838e360a0c390871d0c620f0c14590a915110a2e38d871f159a2a9c29587211592126c38e862f0c622b3c38883c7076a19ec1b1831d0d6e18743028601107620f462a8c9d0e721cec42988250de219942cc828b056e271c536889701260aac05b829685071c8438e86310e361c7c5668acf07860d7c8548a890cf61c8438e8631078e0f0c8108281052e2df402882830042095a1afc66f0c2617f21aac7410ee90c561de83c305d90b7e2f883c90786058400c8164852f0a5c16f831380e2002214bcb7d0e360c4c14b89c6862717ac1e483bd038d0bfe0e389c6852f0a5c38d85f107920f0c1de80f705da05845e58a89020224fa14bc29718290b7e60a8b7d0e3617ac1de83c9038a271c14bc1a317950a0e5d2871b0bea0f241e38b5501e6035c44b4243877a0ed433e835283cb19c40f242419906117c64f422f80d6067a114c4c1044f00043fa881b0e59086e30383f8841f21143a241e58e3a1c6c36f85770cf9074e3ce904f07bd06ce17c900c8363143c1fc419b804e0fe20c7c0fb00d600220c5c54f097d0616390871d0c5d05fe1cb818f03d505ee15f820d04ad05e60bc835d06b2268a0bcc99f06ce274a0aec7170a4616c42ed40df8bc61c6c4ba4033876a178c0f5402f806600bc01880dd01be07dc050800d001e00b40bc817f03f605741e1817b030a22fc47380a511d621740c588ed044e147c2ef85e70a6614fc47788f50242138447188f1064a238434090b90b221d9c474418b89460f0c0fd85a70a7217e42e685c711f223bc090822f11c506160bd8313023207dc06a80a1065a0c9c19a818b03a602940cd892f129e24744ac81210e2e254c8738315030206144a8868105fe0d8c4ad85ad036106162d381b0830306140c0800883630edc17b419b866a0c9c19683c3062604640cd81b303ca06c41f58937124625bc34082ff06be)))) (q (q (ReplayFast.packedGroup 6 0x4ae2f18119076a0f240f687210e3604c40118021025505f61e183b50615057602a81190e421c6c2f183c907860ed40f48a39027204f62c389728273015408c88ae826704cc09bc16112e504ce38d8721076a178c02a8119079207a451c85f1026504d639d87fd09c904ce08e8b190986145a095c8cd12e5037600b80be80ab015439c88530e3a1c6c3908b2506d2166438f8b230e220f0c1de82830de208fc54d40d980ea002205fc06d0011015638d872103e6030c38f8b230bea0f241e3876d00aa25cc297832302aa054c016810301ea2c3c453803d15de02f61e6818480ab17c41e483c302c2030c38d871f0e4217d41e483c7017a229c07a805300aa189205ec71b0e3e1c8459180dd1632036454d8135017a0c840958a52817b1c6c39080d91536037458c87c503e61c7438d8721164a0da438881350756202409582df07920f0c2f8816501aa017405e88c1001102f638d871f0e422c8c291871d164a16640f987110bea178c05e8a390b720e342ed8a7f092e061458480bf0856101c24540bd8e421c6c2f183c90266024c1c0838715da29fc05e817e82570f241e185f102ca00b416f871b0e3e1c84591852310121d4c38e8b250b3207cc388805715de12742ed815d01ce16e458e80a1147204ac0198191001104d6390871b07860ef415982b114a624ac53140dd8e361c843e2871d164a0da40f9871f16461c4409a812f027204dc51c8093062e0e241d5871b0e421c7c2f883c90786059406e813d114e014c312413d8e421c6c15882ad14c629fc12d800881bb1c8438d805500ae229c1598a5281b31f143c6876d0e3a1c6c3908b2506d207cc061871f16461c442fa83c9078e0c7409e897302fa174c291852b16322bbc4578135027228e404983890756076c05080f1114e0374390871b0be20f0c1d382b301b2294c0ed8057147204d484540dd8e361c8438f8b2302fa14ac57785231632174c3b6813d12e60c743e2878d0e3a2c941b481f301861c445b08135027228e404983890756076c15980dd14a6015c596417d8e361c8438f8b23063a1c74592867b0b2504f618e81f30a5e04040a940c38e3a1c6c3908b250e3e2c8c03b88c312e607d4297832302fa2a6c2d881b90b621c6c390813d1472030c461897303ea17ac1e483bd0386059c032818106c60024576885103060e0c3a18b1d0f1616dc0eb43638e3a1c6c3908b250e3e2c8c0be8a9b0cf60d8c061871100ca06040048aed03062c742c686c30ddd16c638d8721027a28e4461897307860ed408c858782360c2c049417d82fa0f0c1de84f505d10a2e38f871d05150fbe337869886ff03dc0dbc065001104f60db80c307860ed409e813b861604ec004413d812606dc061813d001106e64f58599020206e421d8152827b1c6c38f8721164617c42f183c9076a1a9c58c813d0a2e03ec0f441b78792018c3d3417d81861c8438d871f164605f40338009036e28e409d813d117d06de38d872102fa030c0338009118625cc1bf86750e3e2c8c191852f0e2206dc39c8586836f1c7438d8721164a0ef40be80c300ce002407b85eb0792070c4f583690b32230c4b9837f0cea03e40fa80770e22178c3c18853036e1bbc0b586bd0afe2c721bfc71d0e361c84592871f164617c42f583c907860ef407c80f705da13c40e18a9b161e0dfc33d8bca82fb030c38d8721118625cc1e183bd02fa019c00485b105da1c8438f871d0e3617c42f183c3076a0fbc18386990126047c58c84c70a2d16c6390871f0e3a1c6c54d85bb0e3a1c6c3908b250e3e2c8c33d85b08b771a6c1f7c7210e3617c42f183c3076a19bc18785170ffd08fe33a82ec82fb2f641e183b5060e13845ee40c38e361c8400180c30092008c00f80b701722c2432e817d17c22fb422f8be504c60244218417d8e361c8406188c312e601240118021003e2332024c71f0e4217d41e483c701e6012c024862481871c6c390871f078e0ed4453823f0186005c00c801d003601440be8a7f20a60aaa0bec71b0e42178c1da83c903da28e44618973014623345c440e38e421c6c2fa80df0cb9030e38d8721114e230c4b9826b01862bbc01e80e302fa0d9e390871f20a505f65988b470e421c6c2fa85e309222d442348b0881c7007c01088cd1671030e11f817d0e361c84453871f1646230c4b983230a5e07d438e8b250e2217ac1e483c3077a0fbc050801f0042030c58484970baa29fc0608a390b76038c1d382b114c605ec54d867b02021adc4f5883903861d0c0b3882e81c71c6c39088c312e607d403b83c3076a03941b3838901c5175638d8721118625cc0fa807707860ed415680e506ce0e1c071c30f0125030e1f78021014208fc38d8721118625cc453817d0e3e2c8c191852f03ea01dc38e8b250e22030c0628a3914fe0e34156836701ca038c2ea8151030a076c1e6878b161e1d0c33c88390d6d0d9e38d871f0e422c8c191852f03ea1c74592871107861d543ab873b0e7a20f43e486b7075619ec1b38a9b02f6298a1f7c71b0e42230c4b988a7047e09ac2fa86130006178c1e383c307de122c06f8447044a026413c825687df08fc38d8721114e2c241718a7f0cba029c5d08b9908be40cc5ce42e38e421c6c1e383b5044a195c155426b800a000c390871b0e3e178c1e483b5004e008c0f68a390c060fbc30e8b192126) (ReplayFast.packedGroup 6 0x178c1da83c901be00640f68a3b03e2006c00e802d00aa1c7c0278af109361c8438885f5078e012431288a9009a0adc4bb80e70cc618e4028c49105560142073c71d0e361c7c59383230a56015424d85f10bc6209c415882910221dc43ee815507fa140c14140df8e3a1c6c0278af1079217d42f885e3078e0f0c1da80f31152037c014802702c607b44bb8a3b007a2cc4051836705562a0a06fc71b0e3a17d41e383c901e622a402787210e3e178c1da862506ce124402882250555014638e871b161a0154541863f05c5013e390871d0e3617d42f181af1152039c22b83e709160754027860102f6037a027c0e703aa18e41f380550e361c740d788a9093e0adc0fb871f164e1c441e485f10bc60ed4016801900a2013c0f68a5512ee28ec190852f0cc6209c4148771062e05520bdc287035e1c8438f83c70786187c112825702f60c541b18fd11682035c5b44363968e035c5b74315800609e4223809882f72e647e88b9081cf1c6c38e81af11521c841e383b5161a05ec073802505c6411415542e38e3a1c6c5868721150619740538ba081cf1c7438d8b0d01ce05ec0d788a90e420f242f885e307860ed40b181ed12ee28ec0528b31174200ec32e8a550c260b8a073c17b00aa125438d871d035e22a415b81f70e220f242f183b5005a00640f68a3b014a198c073882b05bf20443ac41af879217d41e38ff482f71c7438d80550be2178c1e383b50c7218fc54182ab045600940148315159d023638e871b0e3e2c9c02a87110cea023416f897703ea0c8c29786b7107a20fc3aa882502f601dc0d7804911520adc24f866301d218e401e803b15e2295430981d5161a0b8c1ba41d58bea178c1f38490835f05ec03b871d0e361c7c5938675011a0b7c4bb83230e2214bc35b883d107e20943aa81f500aa028407288a9016e02e45418b0d055e125431f866281cb0adc24f80e482f71c7438d871f164e19d404682df12ee0c8c388852f0d6e20f441f875503ea01541e485eb07860ef40e389ed03b622a415b849f06c606bc050802101ca039c03c807b007a00ec5328af515e229540bd83cd0d4106be02a871b0e3a02340ed88a9056e1c4438f8b270cea0b7c4bb83230a5e1adc41e883f104a127c33186390bea178c1e383b5035e0754013802509220aac3b343758c7e2a0a0eac1d501ae2e140a88b8883ab2d740a88b60835f1c6c38e808d03b622a41b18055093e0ef42f583c9038e27b438f8b270cea0b7c4bb83230e2214bc35b884310221dcc41e883f101607d42f183b516622cb459a8155035e04642ed81ed03aa28ea1b1c055056e1c4438e871b0e3e2c9c33a808d05be25dc191852f0d6e20f441f8825093e198c31c875503ea0f242fa85e3078e0ed4016801d0036006400b80e703da12441558a3b161a02a454141db879217d41e380f5002e03c2046c08d082e076a18bc11d0507146c58d41db811a1c7438f872107860ef4312861d04a617ec800408d862e02f438e871b0e2219d41e483c30be205944bb871f164e0a0c08c81db0bd60ef458883d7020627b40e181c7011a0c7607b800885070c5c202828b050505f638e871b02f90c5e38e871f07861c84312861d0bf6181434d817b07510c5628d87a28567126c295838a855b19bc80242838e3a1c6c2f885e30a2a05f60be87a3159d09ae2878144847f101c1e941db83ea0c8c2978153115a1ada0dcc8110f11064630183f8830b101c02f4133826627a44ea816f132504ce0998a2302d62baa0aec6030bf904f61908139a0d2199209bc40700b904ce0b68169146d04ae301840507e901fe095887300fe21fa095c07b00fa2692061c40507a90156390871b0bd60f241de80c300aa071c4f54055830a1c6c38f872116460f1c1da83bd0786015408c812b215e25cc2fa83c9018603d4453871d164a04cc09b86790cf62c3c54d83cd15de1d1401e8b2d00f20dd453141378e361c7c3908b23078e0ed41de83c300aa046409590af12e60c8c297871d164a1c4415a41338bea030c38d871f0e422c8c1e383b5077a0f0c02a8119025642bc4b9852f079203d4453871d164a0da42cc81f30e2217c42f1867505161bc442987391012145c58c84ff0a022ddc5a680e10bb504ae38e871b0e422c9438f8b230e2204e44b9852f064604ac33a82b482571c7438d8721164a16641b4802d02562c3c099813912e61c7c591852f064604dc0808315153504de0f9813c8267015408c87210e3617c42f183c907860ed40b381e9147205ac0998b1c825704ac02a81190e3a1c6c3908b2506d2166438f8b230e2217c42f585e307920f0c1da86790a4e05740b381e9147205ac58e85810afa1af425a86ef10ae1cec3fe84e3020604da0aec71b0e3e1c84591871d164a015408c83690b3217c41e483c3026e149c0f98323020604f60ab843b036904ae095815d0e421c6c0c88b1d0aea01cc02a813d02321c8438d85f10bc60f241e183b50012005c00e81ed0a2a28e458c811d026d04f62bc81190e421c6c2f883c907860ed40c68161027a28e2095c15d0e421c6c0c88b1d0af2015408c83c707860ef41da90af12e604ac0c68587147104ae38d8721078e0ed41de83c300aa046485789730bea0f2406180f5114e05740c88b1d0aea01cc2f885e3001209ac28a812b1632047451c41918a8a0574098c073214d)) (q (ReplayFast.packedGroup 6 0x17c42f183c7077a098c133835301f6140428d85930cf6136c24481930312033c06981db002e09e412b813d092a0e3c63d44958bea178c24486a701250e3e2818bec827b024c390871f0e3a1c4455f8aab14d22af455d8a13137a290c24a838f055e07c41b4813c8e771ce439d44b78e421c6c25b8a6e8ea72ea430086788e8b0a1c806474395561a9457d473d8e421c7c58b86a515751cee63b84ff17c11ce627d850317d11bbe27e85ba8b27164c5ec82fd18811a9e3518ac68d0b1b3483384c08cf717ec2ba84da8a03007c2804679876a0f0c1848ba117222e54270c6fd09c1199607b81dd0299194e64187210be2178c28d8bf50a060bf455d463f8a0616ea2f3c4f30b75175600f85d381f200222ddc3e10b7300043e888470e4916c642389548b5f1a6c62a459385f60c045ee45878a062aaa293cc730e3617c42f1849d17ca146c2818a7a8a471bf432444c78482131c6374501814e0022263cc830be2178c28d8bf50a060bf455542b38e3e1c6c15944b795fe18f457c42b3856612dc35286a314d112de38d871f0566024c3538a7a893b007c0ee80d28937211c40a4497a0aa088221dcb130d822c521ffc4f307c10ff638e8093153e1afc550404d8d8a1b0c026438b84be2c143608b0284bf1c7438d8ad715b61afc56c40558c8218fc02a425b9822155464f40a78e3617ec38e80a70dc209741d440a78c0201d42f580710bc616041e4806d00660ef403381c5078e17d4078871b091e096c6048c8f173a3224053825f070f1bf409940a78e421c6c053838718920a3444288810c76221a1c3c71b0c1631cc23486fd1149029e390871b071602940538a010c76280a12dc0750bd601c42f18581079201b40198067078e17d407883b504b60e1c23184611822327c63d85550c160aac1f3c38d074f21f40548882871b029405389fe870f1c6c1e383b517422e345d4845f0aaa2e6430582ab0dfa0e0602a863f14f9096e03a85e300da17d424785eb00e216041e48033077a019c0e283c701e21c7438d825b18222de45d08c9f0aaa2c0c4ed8b051142289c360807901462b5c530825914e1096e03a85eb00e2178c2c083c900da00cc1de8067038a0f1c2fa80f107022ea460c83a904b609741c3838b113205a4437438b870e028c4d3816b14e10e1e390871b145a28a431e89fc870301c438f871b07860ef41c085550a9e30341458c15070e0134585867b152e408417943878e3a1b1435f8b0715b2097c53a43818e421c7438d8b0116062c1431e86c114e2097c56b43758e3e1c6c026867716150d9e0e580b100023fdc3a743218d1e17f218bc2c101e10c567f6881c85c7170c38742b394d62a0453c428389660b0c079422589421a12106c4a90b3a17e20eac7190cc5071e34b85a50df1070e0fd81c6830302dc0c041af8ba20e94387417d8a66171c25185f882c7007c06440e783e60d6c0b681b481bf0b6416e8e64811b000482c8170809b0134036808d00120f0c026801f00420ed418780de81c7074c10f40df8e361c74026801f009e2b3c3d185f10bc6146a046c0e3011a1c7438d871f164e0f0c1de8bcb01be2c4434082ed1539038e002871d0e360f242f885eb07860ef4071841702ca25dc06f8b11020627b40b181c681bf02342f885eb01bd038e04685f10bd60f5406fc4f1098e03e40be40bd8536099a028c603203d0136026840500a1014e0a1807103d5013e202804e80a30134027c7210e3e180c30e404d8e3a1c6c1e485f50be217ac1e383c3077a013c07988a9009a05940e3897713da014c08180df162202f438d871d0bea0f1c1e4804f01e622a4390871f09ea0142029cb5d166a035c5c2404d809a1c7438d83c90bc60ed40298a3b03da0dfc0f540538e3a1c6c07180770bea0f1c1e4804f01e622a438f8b2700aa17c42f183c302ca25dc0d78af100a600ec52a80e7170a02944638b0c80a7013c38d871d0bea0f1c1e480f31152038c2f880550e3e2c9c03b83c302ca25dc0d78af10e422cc45a38b350146029402980e715062c345a886530c3d06be297849f056e07dc01e80e907fe1d6c3e787de81c7013407185af0011038e38e871b01c62bc42fa83c70792013c07988a9009a023438e871b079217c42f585e307860ef40b281c312ee0dfc07d8183007a13c428a8b21169a2c4425b8b1a81c7013402785f10bea058c38d871d078e0f2407988a90bd6178c1e183bd076a059459a8b851782070c4bb803b00a60dfc52a8bc903da2eb430980e31476046c8748ace82c7023438e871b079217c42f583c3077a05940e1897700ca002407d878705da2c440848a9c82ab03ec0db40e7811a1c7438d83c3077a27b4081810116222a741e682f3041a027a06fc08d0e3a1c6c1e485eb07860ef40e382f313da040454e404f882e013a029c71d0e3617d42f1863908d21244586404f8e361c7402789770e3e1c84312824d00a622a4028d0530bea178c1e383b500a1013e02781190e3a1c6c38f8b2715e214ac02a849b005a07d419181550eea1f3c3ef83fe809f1c6c38e88af12ee2bc401687210e3e1894129804f0e3a1c6c38f8b270646023402a871107860ef41798a9d01be0aca027c71b0e3a22bc4bb85e3076a0f240f68a3b009e2f5206fc71d0e36178c1da83c903da28ec16e8bad009f1c7438d85f10bc60c5a026c71d0e36) (q (ReplayFast.packedGroup 6 0x9640cf879d839202c2350c0491f961d44622871b0e4200cc32b84570e3a31343ff83e10fa2211c3d787f1098212f42a284dd0d421e561a886e28d433104024871f0e3a315c02682cd05a21a8433985fc8ea300cc2fa871b00921c8432b85e30cb20a8c245828708ae3f2c1e183b506120fac0bd8c8318b60bec110879b0f2a201c42387f70f5e1d442ba83fd067240323a8c2fb01261c7c38e8c77156a013436084c10d462b2a1f5c71d0e360d4441286e283b740842ff8c2482f701247e840338792012438d87210cb20a8c01985f50cae178c2458075050e115c7e5871f0be20f0c1da830903b62e446228bfd0c3a0fec1ee87d310621d3c05780b103962f640bd800901f2144c0a583eb02c905ee024801902f5076e024871b0e421964143865708ae3f4433e81da8d4b154c25f41db9906316c0ed8c048cf741d411042b3900e1d4209ec50307c1029e2a984c08093180c30282b3027a028405385f50bc60f1c1da860109220aac13380490f4e1f8c41e82428093029c09e80a1076a0f1c30082ab04ce178c2fa8491056617ec1e4867b01f60d443b9804903da064c26d8141001107963ce84270f821fa2024c3b507860c2442983e10fae201c3cd83b507860c2409e80a1078e0aac14581e5046e1c8438f871b009221cc42b86a5155e087c6284049827a02840538049001119ee1da83c30612029c09e80a1078e180415582670bc617d42488243188a19ec4298fe490e728b405188a490af28ac05188a290a71c7c38d88531fe2024a429c6a30d522ac20f2c60503c91ca6394800083cb04f405083c7076a1f7c0f2484b9096125a0f2c60303ca04f405085f50bc60f0c1da88530c0212443f183090515214e0f280a704ce0acc09e80a10bea178c1e183b50612090c300849105161e9c41ec57508690a2e533871f0e3629dc3528a7283cb029c13382b3027a0284390871f0bea178c30086030c4a12441fd81e5188a31443f183dd0fa2211c3f0867b06a2315c37e83750516315233dc5fb0e3a1c6c1de83b506a61b7c41e8545084e31220f2c3b507860c2438f87210c4a0fec301860106720acc09e81e5051a090c3b98c6705f619ec27983df0fa2211c3d78ab48cf7024c15980fb0bc617d409e80a109221c7c33d87a71556212e3518ab0907f03e40a6483d856617ec38e871b0ae61b7a41cc3e10d5e1f54419c81b106520be40d884a8567180c15948258af219f2159c60505651ff663382fd17d91d0e3a18afe856704f405083b5078e180415585e307860c242f885130ffa1dcc40b85010ffe0a3415947fd814e04f405083b5078e1804155826706a21ff412187e2902f02841da83c70556178c2fa84910be2144c3b9850108d212da3eec7dd19051ff62fd871d0e361b7c1a8854504861ff462247e3988a11a462847a78fc61e9c63d481582ca05123ffcc4509f631323fed04118991f8e231846918e51f7e30082aa8fbb13ec64c47c58bc617d40508491193e31ec64487b108c21e7a3d8cc7b09f632423d3c461191104f6302813c8f4731ec633902b192104f6301813c8f4317ac2f185810ef303ec2bd46798cf22ea21fec3fd009a1c7404983fd0d822b122c3c3b507860c241de8c9f18a2319c64482fb0b0e324407d835318220d0c1fe458781261c7c38e854f158a2b0c36086a3203104f62fd871d0e3604f437083510cfa2e4438d85fb0e3a1b841a8867d18822ff462286df0a8a0ce42f885e307860ed418485870c021e842b98513189a13ec26090190fe6164c418801f029a1de439947a198a2310462280a71892117c21387e310621ec416785af9fc2164a2c3c71b0bf61c7437083510cfa310462286df0a8a0ce438f83c707860ef41da86010b0e15cc62684fb09821fdc40387b517760b3416882db0b5d161e62883b507860c2462285f50bd6178c2be8489189203e4267845f0b26161c5ec463d8c7a18ec24b479f8e3a1c6c57e8aff0d7e2bda21dc71d0e3610ec0268ae30d7e2b823b7c76f07c11d6e3ad87d28f1b20c440b478b8aa22bda3bac7750482323a3c4c54f0f073fe421347759932306464787538aa2410239ccb81179e004464f8c570e420f0c1da830f17ea140c18085bb012618ec55d44c78aaa109a21dc71d0e3610ec56f413d8ea61c842f885e307860ed418486010ee604f428984c70a0219942c9873901262aec37e863b0c7a125c62b4665803e1992280c3b507860c2438e8c9f18a2319c64882fb09f6024c55f86c10d7e4062263c5f10bc6144c3b980a70e3617ac1de83b506a615fc1338287092a131c3ba82fb18ae31342808bfc8eeb178c2f5857f0e3631bc6008c630a031bf427d85531629131e05383bd076a0d4c133828707860c243ba413d8ee60ed41e183090bea17c42f1813d050e1e0c07d85010a36164c33d809309121e1c37e84c7191d1e1e1da83c30612164c049871d193e3144633838f157e1b048064783827a0a1c1da83c30612029c24a87750baa164a3bac5fb0e3e1c741e383c3077a0ed404986fd18ae31bc1108795108e1ebc16582d10d36328c16c902118751dce1da83c3061231ec6418c4509c2316a3b8c2fb07c231bc3b7c7d30ecf1bf43adc831102e19223acc44508611d5e22b85ba8eab0884353c7310f35125664f8c5118ce30440edc2fb0686403209ec3b507860c2405385fb0bea) (ReplayFast.packedGroup 6 0xef41da813b00ea024c24882ab107a1c9a049c13b00ea015402480c5086a1f8c0198055027601d40bd80c5107a10c421a83bd076a0d4c132818d0b5e0ed41e18309063a024a0c6c3b507860c2400280f9099e063406585930122024c37e8738818b0ed409d807500aa0ef4111857506a6099c06288570011088e09d807500aa17c42f18241027601d402a843300921c8438f83bd076a088c1a980fb09aa0f3430e422382f60ed41e18309027601d402a8267018a031c41f83b507860c242c983fd18de18f462b417b827601d402a8033077a0ed40bd857506a612540edc28704cd05ee0198c510446327c1da83c306120124390871f077a0ff41a9861d0c3e0fec11b80e309e619941c7413b8bea00cc2f1848900aa01241e383b502760aac33c87a702f6076c3f180330bea178c24483b5078604ec184867905171e9c3a141db876a0f0c18481db0446012414586fd051a0dd462a825f8cde17f2111c75118a1076e38e809315661afc556417b876a0f0c18484e0827717d401985e3091217c42f5806d027616043d08fe10a36088c6448c9f076a0f0c1848c510ea2024c37f80a10e2219943a18787071e116439e82af0cc60a3c410885f0f5104ee03685f50066178c24480550be204ec0ed80fb02f6088e1da83c3061219942c987430126117c37e8c8e83b717d401985e3091201b409d81db076a0f0c18480550be20ef41a982230483175428d42238e86117c6478c4905f60ff20edc3b507860c241de8c6f1882317c37e845f0126214c02685930ee2097c1a9413b876a0f0c184806d0066178c02a85f1077a314464f87510b0e0ff41a9813b02f73f8428d413b8e3e1c7426d86650cde0e3c64e8abd0cee2afa02ac055027601240ed909b18fd04ee01985f50bc604ec03a822b027601d402a817b009202f43d190a6827705ec2f885e30a26015401980490e421c7c2fa85eb091204ec1c087f7048215f4038835104ce187c1118742848300cc0bd805502760e043fb85f50bc6122427a85f10a260124390871f0e3a1c6c1e483b50dc61b7c1a8866d03d61e2c30f85d7004a0e2c11184b709f609021c5c3c90be20f0c0b2814a870305ec3ca805482f717c42f1851300aa00cc2fa83c3076a0c240bd8c7b18b6311417d867d01260fac244831d8e862b1c31d86a30e7905ee02a83b507860c242f885e30a2600cc2fa831d00ea05ec2488435104a31445c884690e8505ee1c0831d00aa0ed41e183090be2178c28980490e421c7c332867d0ffe31341c5854502f510ee1fd83de8717310403a80490e421c7c38e871b0dc61b7c21a83390cda115c30e8c5507f60f6c3e888470f5e400c8108c1a87030c7402a83b507860c242f885e30a2600cc390871f0e3a1cec2c98093157a2afc55d83810a8a20946288c4d0c7641021c0c71d0e361b8c36f83510cda19f433b8c54863b01541da83c3061217c42f185130d7a00cc02487210e3e0f1c440838b00e20d4413382ab0c3a187c33283fb046e1cec2c980e280ab00cc2fa85e3063a015403a85270455015618e8055190600cc63d86fd18ee1c6c2fa85eb0bc61224639857b110a153c5cc8b0505360e0218ec05500661dca121c00f0b75090661885ff192905ee26087f1108e1f447e94055848605ec02a803300ea178c2fa822b89221d6202ac5e30bea00cc24885f10a260f0c1da843b0fee01543ee82410e8612dc038822b063a0c2a02ac03308761fdc2f585e30af617d424885f10a260ef41da8055009a1cec1a98775804a01c418e4501893e176c4068829104e0bfa21dc5eb0bc615ec2f885130f8a2e820bdc5e30066090c2f885130a0219e440b84690ffe0a340bd4243a03a00cc2fa85e3077a0ed42448243017a10ec1a942438bd6178c2bd85f5006612242f8851307860ed428083090486138662b8c6f05f61dd2121c3b507860c243eb824308be138462f42438be2178c289879f009a1cec3328242910b320c63b871b0bd6178c639857b0f4e153c582488380da0a6c01080d2817b01b405e47b1886a064c06947a38dba17f23c5c5e30be2144c1e183b506161d0a09dc5f50066178c244804907860ed4036829b0042194c09d874e848317d42f18489191e09042f185eb0afa17c42898c8f19321f743c58c188f2b00cc38e871b0f6232443d18ba10f4e40fc2a287951fad1e8e2fa80330bc61224024806d0536194c21d826705ea3f5c19c87a2910317d401985e3091201242f883c3076a31446248c5708be0c243a1851310ff19c42fe474390a61c7c38d874290af012426885fc8fcf1b3483f87e690970a0413247f78f4e117c5ce47e3899a17f2052ca1915aa029444d443b80920f0c1da865308760c2a3a0c469207d149e024829b0042194c1188741001110ee038829b093901562fa80330bc6122435e83bd076a1e7c21d87a700aa117c1a98b9d00e20a6c37e85268faf17ac2f186bd0af617c428987ff1892117c3cf472d8e5a0002329c29b004208d231ec09317ea194c281863c8eeb024c64f87210e3e17d42f18489191e2abc120884a871719f43ba425f850e1272026c25f009a1c7438d838a8ea30bec633474f80da034a350c0d7015d0ea67ec87ae806700cc2fa871b00921c8432b85e30cb20a8c245807508ae3f2c38f87511722311435080fb0aea18741fd83dd0fa620c43a783a9050e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2485c28d0439242600e83f6920f0a040338262809f0a5c1e34033809e00ca482c07106a2099a029c54f00a5240e353821e9203117c83948ff8fb2002c1de48fd80161cc247dc069089610c247cc01b046123de32a838e91eb166c2c048f3805208d2478c3a103d5015e02b833302c923be29c853107e116e62dc83dc91db0fec31048eb8d661aba474c45f0845239e1d482ca91cb053c02f48e3801a16ea46fc4ff0ea1237632086b091b7068c04384590e51236607c8ec091af15dc07d880691a30bf416741738e5a124c0b9437386e60ae41e548cd8c0e0fd2465cc0d18160f2a463c2fb0595230e16d874691830cbc45fc53d02c122be1688214915b20cc3cc489b8c0a226a383d0e303e510ee3838663086e1fc41e98fd9087522a627f83010251229e27d83de914712941fa489b848e08c244cc3010ea1221e12882e5042922162568316909713fc425488184a61034310485f8612050a42bc43707ad215601480231bbd214e281875090970bf43a848478c060fd241fc45f027920f628781b107ee128c1fb880708161572418cffd0e5920a6195838a904f11c43d846eb88c21baa412c4d309e60c4621d83d4861b0c441d7830c8dd71bac1ee4821850e088240dc16f0161205e27583d4902b10141e948138a8a13cc4034811866a0e2a406c2550715202e1fd83d28abb15742b485f8901313ac1eb48078ce2136a402c24b04611ffe302824b060608ca3fec00d0e591fde16882ca8fd7117c21187e11fb23f323eec3fb079d1f5e21387d1a10212fa3e7cffd059d1f3637d86b08f9713743e147c9832e07ec0de85f88f8b137c25e47098aa21c223e1c22709791f0601487a88f6f105c1ea47b188020fd23d5c405079d1ea630190388f4f117c1ed47a5801e1cc23d1c3010441014e02984248f43115c0e480d28f3f151421345f5906617d2388c71107c11c3e22b870e8f2b175c3df478f87aa0f4c29885a30bf11e2e29a838a8f0f0a5c411477f867206523bec2d905951dee25e877387f613741ea477180221cc23b5c545084905ee8138fed0aa205ea3b4c23704651d962308fe508451d8e1e983d707f613743b0c3df0ebf40dc25e475182a200343a5c12720c61cb23a3c7310e871ed4165473d89ba12f239dc3bd0e731fa42114735801a0ef2393c1dd02c51c96193830a8e470b2c08484bc8e4312b4079471f8d9e17f238ec2d1042d114e22983d68e370034398471589f613fc750471188ae1ac4387c6fb0cbd1c3621384f308ae0fe2385c55107ea0fdc22b84f30e13109c84086628e0f154484186628e0b137c16d87b88dff0a1c11a46f9846e017a042c0d700161ca422c80848de30ce42fa44cf899e0f0a376c06b01ee3f82375c4230d770fec21b83d28b6316c41da46b78222041c1658765024d1aae203801d00b519f616785d30fd119e637d86aa8cc71544260463d804e0dfa31dc46107c10fae0ea842d07d517d635884c10df6151437345f180e61ec215ac715056906be38d81ae83e71c5c35b41b583e606d22f5c7130e09178e38a86ec81d307dc074415783ea055a0a9c1f502a5178638a86f08bb71c5437545d790221e3a1dec7c10779174e3e087b68b5f1f043bf45938f821daa2c3c7c10ec5149e403877c89eb201c3b444e1900e1d82267c8290f5512de41487a4893b2154402449590aa1faa249c81b0ef5123640d875e88b320c43a543fd908e1d1a1f5c80d0bb50f2640585da878f20242ed43ab8f960eaa1e1c7c9075500063918000877b1cd400043b58e4a00020ebc1f103ad07660f881d8844b170411242e38e360b8a0e3c71d038d0c5e0ff831681cb07dc07240e78b1e039a17fc71905fd06c601381b082ff07e40bf40f583fe03d2077c1ff01dd03ce0ff80f281e307fc07841c183f607020dfc1fb037d07160fd81c483db07e40f641e983f207a20b2c1fd02c9057e0fe815e82c307f40b0438f8e361c3a1c5c71f0d75079e0fc81e683d707e40f543818e361c321bac71b0e150d8e38d8708863b1c6c38342eb8e3a1be2157c06710950a0e0ff8282855b01d421a428b8756176c40987cc84b71f0c1d5424187561f3c3e6422383ba032a0c6c0f703ba08ba0bdc425097e031621b9050812701ac24e4055884e014e84084c0809b13ec2a7903e8093124c2f0848c80670154024887f00661c8438e871b079217d42f183c701260314248804d173231ec64186fd0bae03cc317901d08aa1e9c1b188a4809b013403a85e30bea00cc062822a809b024c2f185f50066031424883c3076a014c185818d0fee088c279805500921c8438f83bd076a18742fe817b07f61334262807107b60f5c1a987d1086e0134423906f191d088e012805501f20f242f885e307860ed42eb817b00e207ac40a418d8bc617d4019849117421e9c01984f5186e322463380550bd6178c1e183bd055a05ec1758c9d00e20b642c0825b152505ee02a813b804a174a029c5e3018a024c02483c90be20f0c1da813b02f60094119824d031a0594029418d812605ec012813b001105ee2f185f50066031424885f10a3605ec2f185f509220a2c5d0413b8bc617d401980c5092201542f883bd076a03e407d87a10a360d4c09d817b8fee1d0a09dcc9f0ffa0ff2062c09300aa01241e183b500da008432985d30615024e019877300aa00cc2fa85e3078e) (ReplayFast.packedGroup 6 0x2322519c0e50346054a4f2c9e502d228ca51ac1690b3228d246ac1f903f607f446a8169117928860fc81fb0d8a1b044a446bf83f207ec35f896792ce2882598c0290e1710143854abb888e23ec2198abb07960f4a3e2c4fb0f891f9e1a18555098e1bf43f347a788be0f541eb83fb086e41c43d34b2d95860eda593c5a105ed2c962d08998964714f40b24b21853608c258ec375132a0e3a07ac2c101e92c6e27684ef076d2c6615182668607118c1468302962f0fdc25183f8962b10cc2508434962719b437986e496231cb42468ffd161f045c586c16d0599242620389089617118c3c145d18ba20dd253ec59d07aa12a453e4b09853e0a4c17841818502241c1578455128a060404e494d88be25347e649a7894219c44678671100e269c26c4b0789ce0f52580c7590b8210ca328c66d0de61b9437085fd0746194417147958046032a0ecc383068e1e540ec4aff8c0610143104afd867240a2405c80b07b92bee14385228ed30bd43b4820a95f30b5c8144af7878207e41d981fd004e217a57ac33905992bc6304829d0cb52bbe27f901895db050c0a380270a252bae00f80ca95c713f417c901895c30fec11b862295b717cc2f684f1079d24be4978c74948307fc0fc802308f2032a497c57518051fd616b82cc8f032cdc11c8bd284d707e40fe80f904d506d60da81d70fea1e02163c101058d223e0ff81fd148224bc01d888e95b30ff41da4953865208ca196c32d064a08ca068c59b0b7e254a067c0cf0006034256ac06b03ba063407b8acd832a16840e1468d881a00741fa453f8c3e188429f83310d1a0e2a28ec4610b75146628e85df0a310f2624c859107912b2e2e881ec959300640a64ac7888e0f4a562c6970c5d2b0e29c853107ed2afe2ee85e9091d2af62d0857e838f0ddc0e34abb80de11e42184ab788fe10c2182c025060a08d2559c4fd09792ac625880f2955f170424849118c0a08ca122c2450036181444d821512222ab6119839b064a00ca555c06704f2099254eca9d154f2a9c23184691f152a9e7cb84611f1d2a8625380f4953b380c6fe845f1bfd298e13c8a629537094c54cc27b0425298e131826512ee298a549c3a30732249a544c53f0a760f5247bc3a311ed29be03a8a65042e084c132836b14dd0e7e2e6839e95071734540c39906e929fe03a8a7b94f6293253ec5bf076e14cc29883d494f70f5c21983d30a7217042cd84a3076d29e652682ad07ea0fe4106c5bf041929ae13d86348b97172c4784a6384f2061c5318a6b042d1f5e2a787d694eb0a1c1314a73800629b613282630426085c532836b14d929ae1b58a6a94df24ac1318a6d872a29ae15d82f094d316ac0e14a678b4e070a532c217065a084a531c279030e0cb410b49eb805227aa52ac0210c120a9c11a4a5380520fe2527c27707720eb4130826500da084c12382aa949b01d42184a4b8a9e1302524c4a1091d23de2e688f691e7182c479404782a2011a02ac54f00a9288e036829b0042182451180bc948b15cc4034a4384ce0db41314a3f8c12197a106c533041928f62318426947701c41a886e304ca06641bd82af038528e614e8904864f182c0148326946f09fc516c34b04c90c9e118832704cd026e14082af01360dbc0c482f69457110c20183b6945301d43058029124e288e118832784c60e4c1938a009407172c0f64303884e1d34058417f853a18245118a03072e05fc0f68263004a08d411883031401280e14e860914462754133839d1405288e2e785d10cbd280e03881ea94030afc1b682f093ff155436649fd848e18143114587897e161c3fc49f1804227c24fcc1ff03fa006c4fc49fb9756068c5e849f9848a01624fbc1ff03f227c614d80c893df13f481f49ed86ee189c0e383d68b5318c431983770b520baa4f5c60b07e9275614e860904ce000c11a49d382520f844e3c5930fb126d600c837e934f14c44d2c5c7076d268e2b98432933f0e5c2e2819303d1240e17c890293330de417b494381ea03bc15e8942932b180484d439f873e0dd22a1c543066e05924c9c2c301e923862a1816081b7175c40780db03b1052e4708a3f020626520a3c147000a052a4c4c29d120d25ee22a83d292ef019c131839504c925d6333860112e60e8c32b49738c02199c32d48cf8b3a168c26c483d813a025c16080f286e7199c319403380660dca3e4c03310791e3e019878e8bf300cc3e4455d80661572106c033041905f6019817c879700cc467424f8066093a1dbc0330bf10bc601983ca85df0bc41db82ee92e313ec1ed427584ea098a4b7c03304c608c411a8275064e0f2a354c6a90c9125ae2a28457086925a6146900c9293252451a4929953224a408189b492cf05ac4e9496590620b3a4b1c5d30599258622b83dc92bb11e421a48bb9312046c45d495b85ea13cc3824959a1ae17aa4abc0fb0aee065a4aac97b13f205b44fb4953898615f24a8c0eb00b5253e1a88264929b1554826494b8a060c04071422380d6088a3e7c3390f9d2526574816913cd25160338098928701b413149418aa212fa49fc029046524f60e4828701a524ee37e8684926b005c0c7493380360022498c0730aea10ca495c07504c9249e03a8266923b0fec48bc46120e5245601483f692270bec24b4137803a04da488c2450425243e1a882ae915f08dc457490d8396)) (q (ReplayFast.packedGroup 6 0x7e40fd828502da05bc4c886770716263a142c1d5077617b40e782eb01b617cc1e088c90cee0e2c4b341d5839e32841dd85ed05d6036c2f281f903f60ecc6348343050a18e433381d50d7e0d1e1ba813283ab07fc0fd89cd113a2ba457283690b32178415b849f0f0e0752142cca101b617940fc81fb07660e041c38c9a839f073c2f283b30ce2152a0e7c34701b6324c3518c39050a073c38f85511226322a0e7c405039d1c7e64980db0be617940fc81fb18fa144c27d89e115be05a45174285868e324c1e085f30716036c14286010cce18743198417080a11145a98c7d1916003c38ec4fb0baf15441144285868e324c06d85e507660e3c64d86e70bf60a1464585d7166231f4371c45f0ea50a162228285080a2b6a351c34718d20f042f9838b0d4617ec37186670c3e08dc1238c5305f6087c3cc8ffd04f61c7416546e3878217cc1c586a30bf617941dd83b3071e1b8c38f82470c3e18a417682108e3f09ec2eb4347878217cc1c583bb05da0d1a351c5e50766152a2ebc3c507660994130806d055516ce13d82608a971b9c821838e8a8f404c3ae8000868f036c0fc81fb068e151c0b6816f12fa19fc4c7454783f207ec1d5867f141a05a44d943ab83f207ec4f2434781b60d1c573867f15190d1e0fc81fb12ce19fc503816b13550a162f285f7214e111403781b5892210ba06dc1b5162607e40fd819901b62d8c60981ff068e0a1404f434783f207ec0cc80db07550a16142882883af01a421941cf878217cc589838b0bca0ecc301861d0cce18a41c786e281b707e40fd819901b606d42f681cf0ce22c4c1d983bb07820f1446585f30a8e304c0eb84f107a9075e1a387f103ae12f21a3c3fb068d151e27984ff09f62f4460180250f510d1e7ec840507be300a164c4fb0ec5075e26f8bae839f1b9437385e507661c7c304838e81b7036c0fc81fb033206d45898c13088a073a06dc0db03f207ec0cc81b51626304c21b81cf8bfe2fdc073c27b04260f4c30c863281b70f042f981b516260e2c0fc81fb03321e546038bfb0d7a2ca42f281ef076607f45ff830905f6036c1c7863901ce073c45989c312fe14bc2db86672086270436782c90b1a27120e7c5e507660e3c35e83c103f20eec1e2858f039e16dc2d9854b1422232c327887e839f0f042f9838b039e304a073c1ff03f207ec446887510d60d6c2db8383068e1efc33386010c3e18742eb823707f610140eb894b1805036e1e085f3036a2c4c1c581f903f6066460986bd03fe0eec1e283b30dce1b8c33888cb0a8e152c06d888d10ea21ac44a889706b60e0c35183470e0a039c3df40db965207e40f781fb03fa073c45989c3137625fc4dc852f0c5a036c1ac899c839f2ca40e7827b1051073e03c81f903de29744fa81cf14b11e560fc81fb03322fec0da83c103fe0ecc3ca86e317fe0c2417d8893155226fc316807914b51e560fc81fb033206d45898c130bca0ecc1c785ff17ee09ec33386010e3e18c20dac1f903f606643ca81b517f51e560fc81fb0332305c2f283b306ea07fc2fb80bd1716229414389270fda303c24786fd0f2a21ca452c0bd0bca0ecc1ba88a5053a1fb2452c1f903f606645c585e507660dd41578b63182e07fc2fb8c0f0dfa1e54291881d1fda244c603848f0846229403d89dc8f2b115c23182ad180d06d62f283b306ea07e40fd8199182e17cc1e081ff07760f144968b8b00da2c641338c0f050e27b422b82ad0f2a032c603854f000a007c01188cb036a146c26d49ed83f207ec0cc806d04ca09ec5fb8c171632303c133828713da429c60349ed8a4620747f683c107760f141d984270846153c2ff843711962024609492d843217941d9837503f207ec0cc8c17122624b44f685fb051a410c60749ed8bf6410c60380a10bca17dc1e283b3181e0aac24786fd08c629da496c1f903f6066460b8913180e17941d9837507820eec1e2892d0a9e232c4f685fd036b086460b85e507660dd41e083bb0bda19bc1758bff06120bec11087991ffa06d436286c3159d24b60fc81fb033217941d98375125a27b6143828d0fda303a496c1f903f606640508913180e08642f283b306ea0f144968bf704f609841558217042608dc10e879b1fda109c2128457086e195c4f68634925b07e40fd81991226301c2f283b306ea24b422b8463181e276e3338656925b07e40fd8199055e2d8c00989130f06301a489c075214d1e560fc81fb03320abc5b18c1703fe0ab4603891308c6117c5c58c0300da1e52489c1ff03f622845828ad713b61b0403c807b160629843168af2814707fc0fc8a271142028c538485d86ea1fb633387ec905317fc5fb46598cce19623afc47f08690fae2f283b306e90b2615b849f07d50b1e37e86b0836b23441e081f903f60ecc0fe8bfb06120bec4968a0f15460b244dc82c70b6e0e441b0858f03691ad6034844b08650eae22a8b628517094c02c41d184a6084a06dc38301b5073e1c1835b0d6a036e06d87bf068d07361348264837313ec0d3c75f07c1054e27d891281cf06e407340e5839a127c15b828b0756069c0d582df10ba03940e58152839b0adc0e881cf039a0eac16f885d14650e260fc8a1b03f60e441c48133153e17cc2f283b3163a20a24e8c67503e5259e0fc81fb143e05ac4e848c983f207ec4b348b583f207ec0fe88b502d6) (q (ReplayFast.packedGroup 6 0x1ac0c0436581ea250a1b0ca2911e50d6e0108b2086b3104c583435584f629ca1a3c0f91fa90cfe5118a54866f01b44fb417f83f205fa191c06d13e10c7e14e8a3e85ff180c44042e18c0e209a16fc06d163109ae013826a856f01bc52042b58c16294a158c6030d190a5e1d285d0850b0e94565426d8c162452122c9f904890906259899283e701c44a741ef866e238202bc54100ad075601287fe839f002402d80f702c30ccc0b041ad80ea10ca0d5c6670c3d06a61738210834b128c1e9417988d20a3424b41358b0a17742c141338a060f7a074c78d0f2d03962cf82ea81c30dc436982ea81b70efc1dc82e880fb10f41e984a3086101ee0ab84e50ff61db2027c0db03fe07e40f781fb03fa073c33a8b1301c201f41d5871701d201ec50d8947113a0fac29781330b7a013c1b28361035a06941b48a5f151a2ba434b862d15ba2b4c09a83c8809f01f40fc807b143607ec06d81cf16260fac099839101c20eac0fe8947064614bc0ff889d0e2e19d40f7804f14be0ac42ca404f80fa01ec0f780db03f2286c0ff889d01d207f44a380e107561c5c19181fb039e2c4c1f58133072214bc0728ae50b7a19d4314862b070e2b4c2cc85e10932013a03dc0e901c201f41d581cf0cea036c46a852f064601ec15a838680f7036c03e81ef01c20eac074835b11aa0c8c0ff81f902d221f40fd81cf16260fac099838502f206ac38b86270c5228944aa807b05620f0c25b826c82f31c5c09cc2b7093e04e2074c0e100fa0eac38b81cf162619d406d81ff03f207bc0fd81fd139a21c445e898b0a5e0c8c1f581330b7a03a41ac835d06ae26844f389b30c5a1a5c4eb89df0e0e0f22074c17903f207ec03e898b01b6073c58983eb026616f44e6838301c20eac0fe88bd064614bc0ff88710e2e19d40f781a905620adc07489a103560e1c31585e313ae0a5c24c8597078d06a638b81ef0b2905e60fc81fb01b6073c589807d07d604cc4e6898b070603841d581fd117a0c8c29787170cea07bc19f8a210b2a03a60fd81ff10e2273406d82b1056e268431481aa80fb073c58980db0bca07e40fd83b300fa03a4362834681d3036c03e816d03f207f40fd816f115603844c783230a5e1c5c0ff8867039e2c4c33a85e503de0ecc07489830932162c0f98841108610b440782ff0b6a26340998667070103a60fc81fd03f622ac4c783230a5e19d40f981fb03fe07e4433883b10820a5c21681a91322189c17f898c80fb03840e7867501b607fc0fd88b512ce14bc191807d10da03a40bc89c903e620ec4208297085a0bfc4e78627119206a62c685da82f307e40fd89810b6e07fc43688b5064614bc38b81ef0932162c3bb40e983f207ec03e89810b6e07fc43680db116a03844b383230a5e1c5c0e7867503de152407489c909321dda074c0db0a9207e40fd807d130216dc0ff886d116a03844b3852f0e2e073c33a81ef01d220ec4218297101e127c4e786270c5623240bc85e081d3036c45a80e112ce0c8c29789d1039d01f606d88b501c2259c191852f0e2e07fc0fc81ef02d6163c43b80e9119201f42aa854d035228543138501143906a624c807b078e125421c407d83f207fc43b81cf162619d406d81fb03e6210421682ff143a189c314809f142a255403e8b7e81d3036c45a80e112ce0c8c29781cf0cea0ad2070c1cf1626036c0fc81fb01d206a445a81d502d60fac09980e10d7e090450b8103179909060fc8695140e04045e640e183f207ec06d8b13035207540b583eb026616d438981ff10ee163c45a867503de1a443498a17140e14a4081831b01c1075606d81a9116a2c4c33a81ff03f207bc0fd886d13020fac2db81330e2607543488693139626ac2c4852906360424070cbcd0aaa154c5e184e30d6a20043fd8b5906aa0f1c070815683ab07e40fd8981072216dc0ff886d116a07f446486bf0b1a176c428885921ae10b42f5863905fe273c30b8615050a265a0d4cb130cea036c0ff81f903f607f40b6816f10ce22ac1f581330d8a16d41c281a913220d742f1885110b2435c21685eb0c720bfc4c686170c2a0a144bc41a983f207f40fd88ab0d221a4c4c3897d02122f32074c1cf1626036c2f281ff03f207ec1d980e911aa06a40d5871906ea04cc1c2824110e20adc17f81d5105a208c14b82e106ba0d5c16f89e684831c6406d88d50cea07fc0fc81ef02d20d6c43e82b705fe20b44118241052e0c6c5068693070e28d42f042e18cea07bc0fd85e30482279c18d82df8d2626ca0eac1f903f6036c58983eb0266262c1c188d50cea07bc19f8a2106861a4434989df13660c6c0848557218e0b820d4c0e9039e2c4c0d441ab83f207ec4f18169146106a60fc81fb01b617941d98375026623540ff81fd0cce185c30a80610352075401d803f113d06a60fc81fb133605a44f940e9839e2c4c06d81f903f60fac09980e90a962b92074c1f9143607ec06d81cf16260fac09985bd0e260e240ff889d03fa251c4e681ef056e127c17f882b105a0b7c0d48a470c362b4401e852d01d206ac40741a980760c7c07481a90481152e0ff889d03fa251c33386170c2a291c142c061007607565ab86fd169d073e1dd85ed039e0bac0ea8285070e19dc2a583ab81b60eac573454b878217cc1c5438781b607e40fd8948850b07541dd85ed039e0bac06d85f30782) (ReplayFast.packedGroup 6 0xcdc14d80bd06b6098c1a7824b14012ab613d81f2955313ec30d84bd0fe21fe47e785d3142a231a28fcf1501ee3b3a0abc51f02ad2a8e35783fb0d66188a488c24712212a7e78080f71d75285616882c514292a4e2a7902c8c3713ec30d8ab483eb3b9c07b8ea083e33b1c07b8f0c824707c40fa8122951b153c22f89ee93830be44e049e189f60bec4f084bc94ef089c2e84a7189f624ea516c2811459226e302889a8d3f3ff441782cd0d3e1b2a2cac5950d6929b617e8aee94c70bf427f89e494c31814126835a94bf154c7d742e395260b8a433c60910cd127e24f890494bb1e6c4854a5b8de618ba52cc6fd0d8d28ce27f8a3294a7046407e4a4784fe29061a48264947f15442134a358b920c72519c3010c6d25fe4bf8264946320c455a48ed846e23b2516c44b0c6928ae14082af0d6a112c36a863494530b4411b9008944f0ce455a458b886e162a512c0070ca2099a511c7311039288617e84ff0f71287e74e80f71dc528763539014943742ac81849bf8de626fc5894a1785f6405250ad011042925e614389728c6f153c1638979098118660a88126881b1b4c31a41858c3218da097c40d1212094c0978184942315f40274a0f967e27da3e8c7ad022905de0e581768b1715443e8858a941b0be44b2470d877a08a43f4870c941713cc1144a079ff2131a502c5510f0527de003827b14d927d60b380fc87930ecc2f683bb06a60f224f9c2ed13e309ec10b49ed8a9e2c2a4f5c5511ef916a62d4821693cf14241f9499d933a3a0a4f2c1cb13bf277c39649e38aa60d0c4c3c1cb130e1cb24f0d02710d5277e8318128934315144d049dd90660b1a4ebccc701ee33224e8c4ff0c3623424e7c343059d273676280f71e15272e16789c9850e0ce449349c59ba20c0480a49c1843e22bc165440d84a610344e081849387155421249c183de188a44dc89b048e08545568212865b0c0410f4033865a00ca4dfc6df13770e641c749b994c609e4314469f8dd20b4434f49b385f21d524d3ce2b01f239ca4d2c2db1e95268621b81ac933b03e4718499b86720b3a4ccc2f90e8d265e14680b093270dac176497d920e25f4157499185b60b2a0dfc36f037d263e353890a931b120c23983b690b3216416741cf839e01724c5c5510ff21fa4386866291ef15e4219449f91ee15e424f498982420b3a4c3c49302ed260e1a18f369303115c058497f84c625f619c874492f3409c41a496b88f20adc53c496785f221aa4aac2f92029254621a89430861253e3cd87b50929252619c88d0928f267c3a74943885227ac10682b4925b0bf416349239e7a03e474f491589be12fa489cec301f23e7a47acebd01f23e52472c4610f05238675e80f71e05223644680fb01f23a4a46cce6901f238a246ac4611fcd232e7ca80fb1e05232646480fb01f23a3a464ceeb01ee3a92459c2a3116522f675180f71dd122d671380f91cb922ce002800704ce1d3c19c87328ba313f433142858ba2422414286e691573b5407c8fbc914b389407c8e4e913f03ec727489d8546241a39cc3bd08c21ce244bc7e911d1225619c82de9077072c41d488d9d7e03dc78248819ab203e46a541e98b9e07a243ec0fb1b31070676180f71e11060e0c181c090ef1a8c81b8ab28f5b1d743d64875837e0dbc1bcc37904c921ae3cd87b510d521c66a580f71a9921b626f8ab290d7001c24a486785ea1a5a056cbf9015921660bb85270f69214683e83dc908715cc21a46c5800e1b1421a48418a060bf44e9436788d20a341b3483b8a0604a2416c579086920ae11b88e4901f1c5c0e5880e904f0e641a948238a8a40a2407d07b015920062dd896b045114fe3ec87f90a7d1fee3fd8ee48fff053c08a47fb81ee3a7a3e4cea701ee3bb23dfc8d91f391e5637d831e8f1b0bf43ed478785b604523bbc3bd16221fe425f472181d60014390476d8aa207da390c95102c3058402e46c5800a001c07586c50b8a032a362c005000e1b1238fc2871fe51c5e27e83e08e0f13f48248ab28d8b03ac7f980cb074207a235fc551077a1fe425d46a389fa0f7a34bc29d046916ae27d83e0812b025404c85ab05ed1a4e2e088f48d23143c1fb468d886a10c42df859d0afd19de04a87210139061600281848b2b112c2ca88fa8c5307ec0ff80948c4f10c42e0857e8b2b17044c485950bd2124230dd0170979185e1c982f08c2b266404c45f986de0bda2f5c435162a26922f1c01b0465176e5438a05023a24622e8c5c503cd16f600d8154823f047c505811b1245047e090811f118916de22f87e68b6b0e840f64599857a03ca16ec2dd1b760b5c702443980ce10e22cbc29d148516562e089890136129c248458f84d20ce449542dd85b20b746d8458d86720aba2c5c5510849161664681268b07093402f4557804e102c28483f68a9b0ae4155454b8b36168c219434585b20d122a4c2d9118d1106034846d088210c229fc3e112d61302297c26914e914062b989a3134e10d2271c5511ff512de01383f6893f0d4437344998df61b3224ac2cf0442076e19c81da887309f4516442d8686154c80c43c98afe013a1e1c5df0afd0efe27e87c283ef089c25f413983ee04e21d5c5fb0a7d0e9630187c8872301942fc438980d22aea04dc06701350e1e2008a2a864f0c9c47941ab8c0206aa0d2c4a103490da62228b008303)))) (q (q (ReplayFast.packedGroup 6 0x940a2413f80f2009c57b8009162226a203cc5f30bda13c403c80c3177d01e609f81f903fa01e407b839105ae0b6c61c8c7d0c7a009c57b8b7b028605144fc801105ea13cc5a98677097a1fe42e982cf10470ce40278545045119de0ff81fb03fa0424087886101ae1bb45d1439181ee04fc2f985e503fe07e42fb81fd0cee31f40138143028a0bd427982cb0f6a409c260854507221aac5bd88fd16a519de07b81f903f6137c33b8003032a065c19c88228cef07e40fe814312b6051203cc3bb07820bb42f685f309e204fc33b8c1305b6137c41481ff111207ec4d8878516c601e413d8a568cef04fc33b82db18fa17b42f984f1018519de1dd83c105da17b42f984f103fe07ec0fe867709be31f43558b53111e22c4434803d080a26b2447c5e503fe07e40fd85ed03fa040c0d188c516f605ac848857d124919de0fc81fb136228240b58169205104fe1e081ff03f207ec1dd83c503fa31d4447813f05ea2ddc00380f718160f245e28b110d56324c1768b4b05b60c8c5cf8a8516ea19dc3c283e7174a30ba542c1ff03f6035c0d18868935301c41e4413f978a07f40ff86ab1696223c0fc81fb001a04fc4d48b11079201c40ca833912c926a62f983c119260e2c20289fd0bfe30ba09fc88f0c1603dc09f8919a1360f262f283c8827f009c2f983c1077617b464984f105da0b6c48c813f0f5124660fd81fd1231223e2f983c103f60eec2f683b303fa2bdc62580f718162f1418482fb080a223c64984f105da0b6c48cca851232040c4d4488f98960bec0fe81ff0d562d2c1ea84dd111e08dc10f86030f323ff416783432136325a447c00d111e2fec16587af0f6a3f3c270821f007e04525fdc2d105ae08546174bf783fe07f420b805a965700340088b2a97eb00441de4bf198ba2f0c16d8c8a97db01ac0cb4be9969205445e14863972e2c2c63c4035805e16ea018c1ff03fa00d4018886297ab2fa46388bd518f12fa62308469190d2f961fd85b897c3006402d4bdd97ae0bec5ed4bd9882e25ea1f3c1ff03f6001c04b40a383fe07e41f380a297ab117c2318b96979f07fc0fc845708c6032c5974bcb8986013a5e4c5e503f207ec2f68197032a0d442bd4bc797062c2c5e34baf91aa3162508cb83178623545df425d8bca17b412e807114212e96007843701f203dc5d28c6117fe11142718c5c974b03e40078269175e2f1416b873117492ebe007826901ee1cc45e48ba505ae2eba5e4c43709c61cc45d282d7088a2f0a5d2c7b50f2603e401285f30bca07e40fe820b059608dc17a8233174a051a575c1ff03f22baa5e0c4fd04512eee16e8b8e976f094c03042a78bca07fc0fc85f70042032406582a709112ec62a28339009d1b762f281f903f617b42be857b0dba06525d6c53d02bd2ea62d184f0974b182c2894ba18b8e145a5cec5a70bf1271e4e383de9733181411a439d9be637dc22f8df083cf0e740a481e687df0fbc1764a5f8032050a2acc49d1e1a297c7d4449d893a3ecc2aa8f0e893b15442a78f14878f0f1c24e8558972b199c3008620972301a40044b8d838629a42d383d687a313741e84b8b87360e4c13344b3857a098a161c4b305852e262d384f0970b11341e94b8189fe12f230bcab30ee61a8a192c3250c2d26264c482288fa3137c16d87d11321161e26f858720252c4e3798b130dc2170c2cd857c9033148c37e88188bb7047c2ed4b0d961a12fa14ac2a105292dfe5be8ef11dd6153c7744b7da17615542a98f4e96f33d7c77685551ea12cb6596849096ef00940a149eb93d63e0c77c85551eed27ae4f585530a9e3bda4f5c9eb1dfd2dbe03a826296d33bec0e58eb490331b34417881886330c6409a4b618fc2126c291437980e20de40ca43c38b360f0c27845ad88ae1d6218cc57f0b3a29320f4c0c903d2033212dc35704b507162d681c484b70c6412d42c3858603c25aec66f000a2c8426b4b5b8cde13625abc2cb0f5e2d567ec813296a3025c25380b910792d360a8800d0229169633386330c5e0dec2d282ea968f19bc27584d68bd717ec21984d909b6168c29885ea9683166c29885bf076d2c8659083d48d8f153c363432b864a0cac34d4b398d2a188a106c831059905f6106844302fa10d2590c3d7041a1362451c5c1076d102620488a30c39261e2a98986905b0ae459046a189f21a8224fc49f10592126424849893971e6c3da89cb04411c66301896a82731c6409c43a5804e0e9255dc06d157526e603389b8825f180c0974047801a011a2c1c01b0b0529f653e83d68d2f182434b48f780e623da416c0731059291e0388a468aaf180c2ab433f8c06242219bc33f00420cda59ac0eb002e0172598c4ff04512ca611e823b21792c860cf83a105552c761518972945315140cf40bf804202fa392c2171452084a1adc65306b602f41c9872496330be44be4295852a0bc2588c66d21492c1637986de843711dc10d49c98d4e0be450689c904412c0e5808f4a864f00a414d833700da0c9a580c6052135178e302824d0bc52aee3028aba95e7076c4684aef850e115c4b94ae984a60852573c06d04c925ae011896a95cb1bcc31a4adf8cce187256ec55115af13ec46a4ad38de62b461408634959f17fc7664acb88ae069a50ac7d50fb23ff482b88c7142a2ad2476cfd91f9e0f74476821c8daf10d436b86569577) (q (ReplayFast.packedGroup 6 0x17b41fd83d510d213c209dc13b0be614bc2f2851309e601e41218b43177a00342978c5902d601d42d885bb07f6115c492843482770f040fc83b303fa04ea0fbc4dd03ed14be013852f01b205aa297c62908ae01e41218b4302d60adc5c9807503fe07ec07b8bbd17fe00341da800121222fe43a48b6b01ae068c057852f010118a603c8243168605ac15b8b9303fe07ec526843721222dac00580d70c5203dc5de800117fe1d240d180828c5305ac01380d883a7074c11044c38d4e0872174c4450bb105ae03c816b16d60a2e03382810c5109ae21b84e282d701e462e85e50bda05ac07b80f9177a2ffc630857d00221544027833920b505ae03c81ff03f205ac5c9832315ee217a0b5c16b0a8a01e462e85e503fe07e42fb81fd01420a2c5ff8071179209ac62c848b08c20ba42138147028a1f8417a802500323f647e78c3f1686087c06b84c307b90a2e0b5807918ba17942f681670afa15141e081f9076607f4174813a82d701e462e81ff03f207f41f78bff051630fc0128323028a2e4c279816b04d631842a886630fe62c7c3e68c65053a028c22b8a3e8f9b118c51f416b83fa07e403c828b187e00940a284f303fe0c8c5c983ef17fe31742f285f718b2122c230816b01ae2d0c4fc8c1d002616ea145c07907de2ffc62e85e50bee086457b8c5910be2e4c245846102d6035c5a1828b183a004c3e6416b83fe07e40fd886f10f205ac450485f8bca07fc0fc85f700da2bac0b187df854612223e6c07904322bdc62c83ef17fe0ecc1dd804f06a60ce41e081f903fa2ef41de905b0fb21544630880709e60c2431d8143003e2e4a36ac1f903f62fb2121c4170485184e6018bbf03462db2266c1ff03f64242261c03f10c90e4642b842485d313cc03c826b175d04fe1fd85b080f304fc03c40d185ae404a03cc0d100f209ac07c81f903fa0ba40128b77028a13cc17a81f903f6130c1c88c03099a0ce43de44cd85ea13cc1c88c03014212d42f281ff03f217dc1d983ef0a8a24bc2bb848b19020dd418f8c7917aa1bf4439881887232d141c88965014217942fb83390686013c64085450ae631c42458863077a0c7c41b87cc898707fc0fc8323172d0e460068bbe85d30e4400f82e8872301e407c83c103f20ecc0fe885e85d301e413580d118860bec5a28bbf001a1cc43da82cf06721f7c027424383fe07f45f0414b85ae1d1a09fc07901f20f040ff81f9076607f400c8a5f00b2093418440d181a2105c03c80f9078207e41d981fd029604fc261813a827f013c1dd807901f20f040a584eb05da03441e68391027e0fec1d981ad07de0d4c33885fd100e184c27983df042a1f541218ffd17860ba464543ef83f207ec1f7414b80f203e40fc81fb07760ecc0a5804f09b219c41a983ef80e2065a0a5c8890a8a01e413580d1072204fc1e081f907760ecc0fe895b06120f5c0a3843709e6133447183530ae617f436a86130c220fbc34c899b042a052a471c4370a8a15d42fe8601133628445ea88e31691256e03c80f907760ecc012860510fe0c4c1a9488980f20e4407c81f903fa1f7c0128145099a423a3efc07901f20f040fc83b303fa0c240a38143099a000c1e283b30bfa1f7c13344c591122cca1c8c07901f20f040ff81f9076607f400f814306460c2209fc0d107f62cbc5c1800d027d0ba616d807903f207f44c882cd05ea0ce45e58146827f01e407c83c103f20ecc0fe83bd0fb20f7c279813b8722051a068c07901f203440fe81f9000605140a183c107660c241ea84c5211d034603c80f903f20eec1d981fd027e256c09d81470286297c00f80d1009e0ce41a988290ce2136427582e9048630a45a486771915090e279846104862ccc59e80150b75090e12188e317650ba65978b8f0cee2e8a068c0d107a9052e1e283c104ae0eec17481fb03fa311c5e18c2916922fc411c814a9337118431d8fe3084104ee09d83c107660c224b8c44507a5256e09d8079078207e41d981fd0612051c853892589860f52444c00b16b104ee09d807890c30094004483197060b5c5c7413f80f207e40fd80f9032e0f040048025076607f41ea84c3027d20a61e083bb07aa13ac4f9472b8e5602ba3e2c33904190a2e0ff81fd00320a2a33bd003001e20c21edc2290e6215143da899b009d01e6430807907b217cc2f281f90bda07f42898829028e009417a84f10cee115c3e284fb07aa0fec1ed87d51ffa408c1678bb111111f160ff81fd19262f144c887af0f6a3f6439883dd001a0fec02d8b4a8cef17b443085f300f20f640fe81f90bca144c0a384f105ea19dc6498bc513221ed439887b7001a2d2a33bc07907b207f40fc85f30bca144c0a38677000e1d6403c83d903fa07e42f985e50a26051c33b88290c0a00940ff8007019617b443084f101ee0f2417a857d0bfa013c36c8339063e0b3c3d787b51fb2409c1ea83fb124a0f644b887c517aa2e0a492cc13191613ec331488989f61302430c07907b217cc2f281f903fa222407b8860911f08e410e4889879201e41ec8869960220a2430c67715d920a62f985e5078207e41d981fd0a2604fe184814680f320a409f80f700f2180c48c4829827e03dc03c83c103f20ecc0fe89191052051c3028308905317cc2f28512827f17cc2f281f903fa2bb409f86778be617941e081f9076607f428983918612) (ReplayFast.packedGroup 6 0x3fe636842503f207ec2a2854f032e03ec63040a38bca07e40fd85ed009e1de40ca409f8d421ca2043c015045101fe03c8087086e01fc07f8bef013e202407e409f80f2021c21b807f07ce2d7c36080fb17ce0f5c26e872d204612fc2a2804f035a0d445f1810717e501fe043843707ae027c03c807f170e03fc5f783ff17c617942fb85ed09d62f9c12e8bc917a215f42a8804f04b2028c245848f0c0e246204fc07900fe2e1c07f8bef07fe2f8c043843715ca2fcc31a830709ba13ac1908be7021a1f5a03fc07f006207fc0fc832300da09ec1f5807917ae2fcc07f8bef07fe2f8c04384370bca0f042fb83c50bb204443c082570c0618045ef848917d6117c37e8a5080ff01e40188bf300da021c21b81ff03f6027c5af83eb04c601fc151816887ff01e4043843701fe2fbc4048079099a2d7c3608be70e5a408c0438437060e137425f854503590c1e42b8086820712fc1ee84dd0fb9021e03c83ff17d6040c5f1808704d2111403a8263149a1934319410181f6040215bc29d04c5021e03c82b7170e18a45af86c103fe07f43818b370d562f7c1de80010fb21fe43a480870e362f9c18387458ef6229a38dc07901fe2fbc3148b5f02062f8c33784eb104a15d44fd470380f218a40428b5e87ff01e415b810317c618e403a85e50bee11141e98759080a124215bc1ff03f20c8c03c810317c60adc5ef862916be0ffc360c07900222eaa1ffc7310f3601e45eb81ff03f21b0422b80cf050e0ffa360c07901fe2fbc2dc85bb07f6205c18343ff87fe0882314c079020613345f143818c06426a088c5fd0cde2f241e4410380f20ecc1dd810317e6041c21287e90fca3ff4811882f0222106c2f285ed061f16041a9804e82d713ac5ad411180f22fcc083841b0bca17b45ed816b01f62eac5f3857b097e013c19c82cd02220ef20b5c07900e2041c07f8bef083607e40fd819517920ce433786cd0bfa18040b4c6fd17d5043603c846108c62f7c3038bea820f01e42a285550a9e2f445f380fb07dd040e03c8031170e03fc5f7866d02062fac23184230fc23f3c8478bd707fe4052081c07901fe26545f740ff81fe19d41e083bb05d904060fc81fb0e3503fe03c8bab0c5201e45ed80ff09ba01e41878be71756040c0808b5e820701e40fc81fb00220004398875d0f6a404c1668bd1067203ec3de410182d607ec0ff878481ff01e41878be7175603fc5ed810105b62e1c08387df0f6e2cdc08680c30205043603c81ff03f642442ba8b5f150a2f42081c07917be2e1c2f281fb0bee07f45f1848b08c2247c08189ae820303fc03c830f17ce2eac33a81f903f607f45ed82db020e04040868103118a05a448d410d80f217940fd83bb0bda0ecc0fe89ab00620b7c5f982eb070224a436089b6820f07ec0fe810d020e22c2080c0790e8903fe03c830f17ce2eac0fd81fd02022e1c38189b1124203fc5ed87c503f228240fd89b100f22a2c0b4c16917a203ec0358194806301b4018470380f218a45d5410180f22eac38180c302011f7e03c804f0e8b0ce45ed873785b60832381c079061e2f9c5d581ff03f207ec8488b5f0e06068c5e880fb0e3715d403981968e0701e45d581fb136218a616d8bda820301e45ef80a10bca07ec2fb81fd17c6122c230895f13b20404547430f80f22f6c03c8bab09be17b433a85f3096a13c40fe82db124207ec4d880ff05b6137c11384bf0a8a1f14027416b8bfe2f4a08ec603213617cc2f680c310fe13c2018c031002e2fda018c031004600ee30180790be617943d4887f0a2d00c608e803103fe07e419180790be6179428d816b0f361ed441a86290076076618082fd187d00ee31486bd03fe07e419183c1076601e418780a103f600ec19c826705be0a1c1108c3f189e140c35882cb142626f4381835702d2076201dc3c1076601e418781ff03fa140c4688891126e30fc01d821e8c5307fc0fc832300f22f5c3148221050e099c5138bda8c5307fc0fc832307fd05ae0b5811c87ff01e45ee416b82d61cc2183c07909f6140c5f3424380f2140c5e84031823a00c4121879a806301e45ef81ff03f20c8c6218c5905f20f041d9830707fe087c3da80310e610ffe57987a284871c6c5df411d80f22cdc0fc811d03fe0c8c59f8b4305f2090c2a2857316920ffc5a28629019e115c7f380790a062cda314c1ff03f20c8c59f8287054608845a7879b08be3fba297c5e503fe07e42fb80cb0fbe03221ffc1ff03f2008c06580c908ae0a1c0f28220848701e459b81ff03f20c8c59f8b4305f204740278339059e1ebc7ec8fcf04862d1401187450191090e0ff81f904420a1c06480cf000a115c1ff8806823b01e459b81ff03f20c8c59f83c1076607f45a58243009e0ce41a8830716862cec17c82cf0ba604745a482b7168a13f429f411d859e1ed481385510cc6216408e8938848707fc0fc8323167e01e459b8545048615e44828b4316922f241518005169e2f3c7f78966848715145a581ff03f20c8c59f8079166e17942f6857d056e2d14121833915c62d0a121c079166e0adc5a284fd03fe07e41918b3f0a8a099c14382430e6e0882121c07906022cda022cad9008905ae005800f001a07fc0fd8b590f0a2eca09dc2f5028501e603c8243168614bc62c8bbd001a04ec07c8c61076a3f64453813b01f203dc1e4852f0be6))) (q (ReplayFast.packedGroup 6 0x1c40808437078a01fc01d8243006213f441183d90bca17dc08e84b517920014297848b00f217cc28a807f09fa0f141de87e90e621ed40fc81fb03fa013c1a8811b01460efc1ed82cd1176043c5e1854f1799028e07f811c809f0f1403f81ff03f2013c50c80a50a8a26245c94031820210dc01d8243078a01fc1de87e90e621ed4018833901460c3c08e80fb0ed60fba051c3c500fe1cc43da8320806304740fc81fb009e0654051854501f600c46428b9f08c2108201dc03b0202090c1e2811d03f207ec2a283bd0fd21cc43da8199086e0d4408e825901ff03fc62e4259823a07e40fd854503320ce4468807e84871114080c243020200ec2a28815054d04060ff81f904860c8c0188101078a01fc2f285ed07b20a9c2a2857b05e609644e48c4a854f047403886d5035a0014297425980fe13f4153424382020f1403f8243173e096408e81f903f615140cc81ad06a22e6c2a78ba68487047408083c500fe07e40fd82430e621ed4185803b0a8a066419c83510766153c4688c6c876704740fc81fb007615140cc8339020201fc190c8d118c10c2e1e283bd0fb211844054243823a0f1403f824306a223dc0278c850a8a09665e0803a848704741e2807f03f207ec121803b0a8a06640d68339021a3172121c3c500fe0ef43fc82430a8a06b464283d709fa1cf2121c25904862932179c07f18c213f41f6425980fe321427e811a8203047403883c503f207ec08080fb07de06542a283390e620ef412c87b50fd20c2c1798321059a20245f84321823a03ec1f7854500760f1447242f380763174230842684b307fc0fc832300fe047407d81fb00e2065419c8101078a096462e8a0d188d096608e80fb07de151403882f3163e07e40fd89570bda0eec40482eb084e04740fc81fb00e206540ff8457019e096431a430b823a03ec1f7854503f207ec03881950672255c1e28b93174e1cc43da884d059a1b2c41886e914d5090e22b807f078a18fa01dc03b0486316401d824309e60c2c63a84ff00fd0c2e5df811d00fe01e41e081f907760ecc0fe80fb168e31f4176830b0641090e12184f300061ea2121c4f30bca17dc12183ff0f521224183424389e6090a1ffc11d03f207ec3d480050186065c82184c90db90f9627983078c061eea145c3e507a5090e3d4811d03f613cc0fc8005032e180c20283f108520f4a0ecc0230f5100ee08e803b020207fc03f81fd03b21aac14583ed060e0ffc0a8824287ff0f143a5807e87db0f141148c60860f0bf403f41d98076047408083ec8077047403881f903b207ec4ab8307000a00ec1f6c3c5045231d2188c33902190a9e1e2822885170f141148b4a83b30f142f285f705160764638848b172e0ef43f4884f084e2f54640811d078a01fc03880a318b20ce43668a0d0df60c7c62141d980fe0474153807101460ce41e287310f6a0764187c8d118b907661798b1f03fa07fc35583c500fe1cc43da842708ae07644688b4283b301fc3a884c503b10a9e08e807101460ce41e2807f17862ef45e38731141a1ed45dc82cf0052219a145c11d023603ec03f81ff03f207f4035828b054e1aac0118be907fe032a179c3c50e510a9e03f8bbf02a203745a2428b823a01ac1e2807f05160a9c621874b05f23162145c11b00461ea408e806b03fe07e401180cb01f61b541f687e2823717942f6857b0235090e1e282291789046e03f80790be617941e081f9076607f428b896d145e046c1858ab8823b17941dd85ed0766090c08e830e82e3153c114411d83f607fc848828b023a05c403782430bca17b422290a7101215fa08ec11d04860a2c1dd85ed05d631f42228a6b0bfe308a145c07f078a140c2d883fb12e1090e2f980790bca047428d83c505160c4460182430bb61d5c17945db851601d4188811d1806090c1e2880118150c460188310879315148534311851607ec0ff9091062205c403f83c50a0616b42dd4311851607ec0ff909102e217cc03c85e5023a146c001807f0622072c0ff83c503f207f428183c913ca234c43d83fb05fa00f402d8b42862301fc14585f300f2179408e851b078a2e5c28183b50e5a16ec7ec902308ae0bcc5cf84bd09ba01fc281831085e729142b9800708690a2e14582f28afb118421142f38c260f1403f8629076a3f6409982f307f620a2179c62900fe140c01883c5023a01e430983b51fb215f427585f30bca146c1e081f907760ecc0fe82f30616176c5f8863b177518a601881708c2715f426e811d078a01fc3098c75180631c427f86be8c2701fc28183c5076a1cb47ec90230c2612f431d8031173d184e25e8c8487930f141e4807e8b0319c4269457d878a01fc1ea83fb006205c41e4cb55076905c608e83c51806184c0b88b96823b0eec1d983c9009e04741a943c98bca17b41e485810afa1336338815c8793180c1e485e500f217cc2b985170bfa19b42028adb08520fc21e4c3c9018613240ae44c5805204aa244c023091d0ffe22b83c50f050fae22f84c687cf153c21243c585160f141f3801100262eca1f3c3c516ca00545ac43c5878a2cac26243c583fe07f420b8bb686430b6c2ed411382a21ff4246811282e301fc396849302e10c1e0fc81fb00e2255c5e44171839605c45d8811084bb15547fd417380de2ada0b4c54f166104460e58172821b1cc4083c7b511a1) (q (ReplayFast.packedGroup 6 0x49417c8287039202a40698db0935b434c7ec83df05fa00dc09342bd857a25dc15546578c0e12da1d1c6f3074517262e385c90cad263616d898c935717fc70f49a985f60bf475a49a58bfe3eb24cdc5ff1ef5106620c824281bf256c7c880df1e71263616b8f5c85ef0ee417b4989846e1c6a39ec73d09fe140c7b7474585f60c043a2496f85f63afa4b6c2fb1d21257e2ff8ec292bb13744a8495b92b60b5c16c8e7692b72694725441188222e124acc28b100d0e8e1d183950dc1255e2e489ba92a31bcc33686990bfa18441ea49438dca170c370493f8b3a16fc121493d8ad6090a49bc027162d24be2a88b0a925315cc21748b9888a22e44b84547800a151c1fb489b8aa6286c35241fb92d601d40fd81fd214e0da43ac81f91136166c24448c18bb21edc20b81d115d2094c048806191820182492c34f03fd0336151806d04c603d406648cd80462332490c01700c603ac0f44113801a044a48fc2fb043d247630184050c3a14ec061491b8a060c040bc48bf880a22fa48cc0070ab903060388351120a00240cf80c10742280a29ac5351c551c4e7548e9f05b6389229ac4fb1c5d0e167278e8505b239a212dc713070a256412d45338a6614d247cc43d048503c647d8ac7206a128c07848e38cda2c12469c60113b50406080806f078211bc3ac48cf8a161a762748242864b0d0c2aa84270fca1fa42498ffd02ea0b3408583bc812f025c592809881b7036c192460f8c1e18c2294c5fb0d3901ee294807a838f13fc0e348c588de10c245fc3f7094312841fa45b587ee2e841fa40c78b9e031c2da42a789560a9a45dc02507fd22c600f8fda88e3120423848a989ba030a05dc4a7017517be27d84bc8b33151446a458b85f605e22b6c5ef16cd093682f8fed0dd5022e126808a815b035c05683b486d701bc4ae432586d60c922a3c5c7054d132619f87b7047e0ac429885a30b8e069412143f189ba162a096c0110a8d03c61e083cd0ada10ca059c2cb0f5a2d32045c60511f2006c20b87b70bb204b402e84ad126602cc04580f0808f085c10982d1046e2d343b98046875304f41d488d087d3067c0cb836f14d10d7e039857509920d7c1f883cd07d213521f8c43d08860f5427382430a1611d41f840bb81761662451c6b511f617042258971034a0f5c29c88030485226e3038477062d1eae03882bb84f62a641328263042e299415d87aa9123181c43c819b08061444121488994ca0a54131487b91e205321e2c075078905060a0819e90f3009c1fa487386a20b7a437c57309b121a6005872c844b08941eb4867827a140c3ea88331259219615e8ab081e30af4078446b804e101409587a90aae171c23583c10486110c1e7486386a60e54131485f87460dd242bc2d705b63bba418c4e907ad20a62ff8f90904708e4405c2fb0e35200617d87468d2b1bd434a47e38c0e17f21d9c53304850e4e1c983b286e30dc40ff47df8b8615ea25cd02709711f7619a81fe8f7b104c1ea47bb82ca090c19485c7029903d625680f48f570dac1ca81fe87370a7413386090d2e0e4c17940338052182c118893f042a084c1cd8032832312040c8478f8eb2429c12c89708f1b01f43c2c4e704851e0612c84328ef70c0428181268a0313ac280474189f61d023bcc78d11a11dae234828d0e551d9625182428ebf105c02f47579a0e347c16c8d3a8e8b3aec27d8ebe8e7b3abc27d8eb28e470d0c106471b85ae402229ac53515bd11c623882428e0711541eb46dd8826090a261c239001e130a0f3c1e703d51b5616d8f528d833bbc16d8e348d7f3d4c16d8e4c8ac3158421946ab9c860b5c78446a19cfe0b5c7cc46958cce18ba335c66b0c611a4e78d8f210a9e3ca2348c5c10321193630582b5162e17041214629839641d2137c5c10b36139c1e5824304b209ba088c01103460442027c145029a14f402745db803e07740a2455f804e1a42178c603004e06c41a3850f05e2155c2e085db162e157c121461385f20884832812886f30d241bc45f78f5e1fc439145f388c62d8421345ed87de03622f5c4fb0f5e1ed47ec90270e89179681a88fb09ba2b2a2f1c40f07a512862e383d309420a9a2edc4d70d26136a2c1c2d10415157633784eb0061022600e81d104a604bc04481368a5f118402a40318062135a28bc3d707aa10dc48e4515a0aa0872018c031164100ce0188032852b00c414a450180622d72264c0310bd512ce0188b40864b00c4192417d806205f2244c03116590ffe018889a87df00c44fb43ed8062250a1edc03112a10f2e018898c878b00c428043c180622c6a1c4c03107110d560188354877700c458443b7806229f21d9c03114010e960188a72870f00c45374361806229fa190c031070d0c5e0188a78861f00c41b0430b806229ea179c03112dd0bc601883a4854f00c43c7428b8062157212cc0310795093e018824e848700c41db41ff80620bc20fec401087a0f4a0fdc445000600143ac909307a507e622287aa838f1e8c84284bc830b22a449e87a2825b178c2c1812d065222fa08ec06f0ebd03d604880f48237084c10a83d307aa18ac312853b0d2a0cc41c5410180de0da207fc1c70309029623085b8814713ec3b2407f81e20c5c2594079828a013e1948164807700c407c84070a1e0fcc1fb85fb05160f541a388cf0942139c4514031823a) (ReplayFast.packedGroup 6 0x19bc2694a1185f202ca4c9c21714ca264a4e6c50b0a0a11244e6840107a5273628585050892233c1eb442f83fa159c21749618b3e1a624abced51a66054473f445389d2114a494c83509ea186236fc6e512ae1b7a3c5c40107a90cc6198878a8ecb112427489290eca0f4a259c405102d0f8e0fc844503fa12cc21783e312e124262df85c7085d231603788c491f320c412143c78b120f1a45cc0270256155c1e548ad89d62542423c45110611f8e1ac87e30bc711342f147e38ce2090c145850d09b5066e1a3850f0bf6066a36bc4fd11a91b3e00880130016332a2b3c5671211112622488f88b87352c0098e2488ef391c0098d50887f0c0419688ad0d61102e18089e4843711dc301897311a6199c10d885f0fc61b3c36b862f000610fc22488470816090a10dc4770b92170c10d80030869200e2028336820301bc22288b9214e0f5c401810109e11dae06b876a92370f545d483d28fbb27ec4e68f050a9e238215fc2bf0fb915fe0378173023a11fc2ce8093095a078c2bf488585f6272a421c4fb0c750dd633a82db070907a62e6837481db07fc1dd801700da03b40f447df8a0625322cdc0290b351f3e27984b68f1b09d40ff4781850e1f543e782668ec300343afc4fb09be1f0a3aac46100991d4603a871589f614fa2cccb4702d613cc2cc4629851a18a44aa46f983961b7627e81288b270bd4825452d8a8a41721b8c39506e112b600f80d281230244442432f865e059223ec06b01a503be25680ee867701d408e817308fe0b7c151899f04c603d4067415793be0ef43ec83e101521d5203ec297032a067c2d087de806f001c03e8037158e111c47d82e30f0100de45f803712e20cec26e847d09be055c20b83fb000e13ec29f852d0e6a32a2296c0110b61055e6bd81571e96184420b85291a020b444348ffd118e3ce223ec8bf1c9625c41fd80370c0a391c72482fb114e417c435433b92e20fec01b88bf0676132c725433b806e22fc2968d7b02ae0cec17d847c8a5b25c41fd8037099713ec3b0449f88d216e223ec77113950cee79c84fb1c9228446bc4037917e001400380371246392479c807d0c02181479f8f2b1236140c1808de105c635e43b880110b621d2c3a8879b07f6053c37c8cfe85c7001c81a8ac711f6152c29c817d88fa090a01bc03702fa1814798417d800e05f481a8447099610ca0bec8bf006e055c07c86051c8e3a746bb82fd0a061dc400885b10f6a0fec4c883d509d63cd20abc6051e5900de45f80371e8e392c17d815713961dc46bd4037800e00dc17d8221050e05f43008f571396099c82f833905c635fc3b888a50a06289c09e42e3958e23ec1fd896082fb17ec003807d05c60f5c1ea844302fa134c2b386dc85c7001c1b4878c82af40d422384cb035900de17186010f323ff455a834305f61e6c82f800702ae04f401b84571eae210c7af41578f323ff43cd905f000e22943b8899102ae0fec2d683dc82af2b1c1ea8d7f09d6360a01bc7991ffa2ad419d82fb059620cc3cd84f520be04cc3bd8503027a14b418d86b10d5e19044d9867f020a00dc0ab42e3917e127c46482e30c02181407d8eed1dc63b947738e350602164c3cd879920be3ff409982cb07f6205c42b45938602140c2fb87a30f5e3f643e388dd0279127e45f8005000e127c77386051dc613ec29f85eb0b26415c2fb8e490ff60c043bd832d0c32053c11b875f19d517de003849585f6125224fc60501ee22fc00280070e2a127c79c8e9f1c923cac180853f0b26415c3bd8619043e053c67f82370ebd127e07b88bf0e2a18143008a2f1e923cb47258ea105f617ec24f89cb1e9a13d449681270f8e17da517c0f7117e1c543028007145e391c29f85e514a32fd46bb4a2f81ee22fc38a800705f614fc82b85d309290b8e2fd88bf000e23247a38eeb0232410c30285191eae3cc479e830d0a060c0424f8f5b10ce1bf422b8ac105c610d2513c6410ef126f64de80bd08ae286e19c83a8943324b441a87c709ea284e2fb8126942300443e14a09880614141fb4a038666427a3bbc00d0eed254e23d824286670ccc4a94a01802a399a4fdc9f91f4215547ca49f98aa2154c7cd49f789fe198a4f9c0110e59258e16b896293b7154448a49d9961a045a37cc6f906592486002800701d624841cb80c8937f1ff42468b4c937b0ab4441899f017926ee43182649213156c121464d8c0e426a031c06304ce10e41dd459b8b362b0c32644a19212101c250478d89d21e324dbcb1312a125b617e896c818315dc06040f180d203c2056c00b015926c60018b50935f046438a46d78bf61b5a07fc0ff042d0d7e07d835e8737165c1cd42f181f20bc2326c0290c9914ce300853290df19c443745db81ee176a2f6c3550bd900ee00e803a919b180456f448580422aea118c60904610cde24288cc82ff0cdc0bf49ad84722ca2344c66d137d0a4614882748c3f181412586b90c3d084e2fe86890c5d03fe10983d701fe0f4a45fc005100b180c45f403f9fb200fc1ef44b1800a001c15180d280731fe401c83bc872712c40774231800a001c34b829d056e08c4402839304cd00fe7e790d3024e00fc10f4039801e00343f884fd007226b472440398072049600283fe80731fc427e800d007226b472b4039801a3f3c8698fd9000a001c1ef83e1007200dc22b821f043a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ca43498a0b1e2601343aa896d08ae376c58e8f24941713242028cf9001e2cc474d8a0b096d2a2e21b85d892a71edc4a985d8942b13ec05a49c1830e270448ec91d13fb17fc67c8f0917b20bec6ba801310ae390a4e0c25f1e0a0bec4e08e3e93bb0bec4e0c015029525d611c8f0b1016391248ec5ff11e708e4721880b1e11237e4118e3e8d4f1a9c19641878d8223cc77880330a9e3b940c38ee70eaa40b44b68dcd06720b7c776418785f613242028ceb1c6a003446f81870451204657f901f123a20424b6c45f009923ce77282fb1dd6097c2fe88f301c311542298281055e038431a48f39ad238d4008885790ae1d1a250c01d0941230e22a81488d831b0447988c28a2b13ec28a48f3a13623cc47f480d972a2034466492989f61d8a47fc5ff1e2613ec3b18d75002602d2479c4c90bfe3c2467c88eb8472003c32948c390fe1f3e84d85ff1e411c162a284f31fd10fde3e383f685ff0bfc48f46c190fe3bac77282fb21363bbc3608ee709f61c1471a46c185f613242028ceb12f635a400586c10e8d1e5e10287468ecf13cc0b846f78442087c36cc287046e1fb40d586fb0d661ab230dc2fb06023a4a2e5c7670f2d0fde4758a8a87eb008c1fa83f6881b12d43368951136e137419c861a873f13cc3f542ff846e2e52109c6670db21b4c81287ec830f1f3c7474149850210341574143853a046e3f6839f12e502ce0a185cb029100ce10982ff048e00cc78680b309f6084c17f824519e6046c0c383fb1ae223fc1ef403384260bfc12380328c3f13fc22842a58fde1d745a6424989fa1d8a109cee912da084c78682ff011633cc774800f0c0a02cc27d8f032136230c78c86670c3e23cc12486f703fe0a944ba87ed073e0e644ea46f78dee09fc31848f3827e2e52461c0b309f60bfc302909b1e3a3ba446182f505fa3a5c0128b99050e1dbc234829b1ba91d8e22a8762918702cc27d88c311e524464ee87d491e702cc3dc82cb09ba1ebc4a887c7058e3c72228c929058d084e77482ff005238f409584050f82182c5888f1d1e060b5c4798f190cce2334299821308a211c2479c2ff005204ac22b87c10b8e13cc059863911e613743c58327091d23ce25e87b90fe20bd424d8afb11e523c622883ce81c713f417c80e28eb713f417c87b885ff1d6c54d82fe91870b5c71e47f785ae1ee23adcee905fe02cc3db84c909ba3c342f787f9077a005471e42ff8eb60bfa282ca150a091d6e679875b1e361fdc7868e3d0ec202ca3fbc0b301860edc26e8e9709fe1f0c4dc800b1ae11d6e7818ef701661d6c11b891f0f36417c81385051e1a030c1db84dd17023a5a3adcef70166085416888c70f5e3f642828f0d080a030c3018b388a0b2aa43b988a6876f009c40242ff9dee33cc2828ee8858713fc18086190497419419640b58f861dcc2d8408984a60ac404482ff026e02d416140b3876e2a6c78183b701663c34679824b1dee1d6c74b82fd0a0638f430c90d3048e1ebc3fb82148eb722ec1db424b876e33cc78180b31e1a0bec1258e970a0600fc3d789c10f3613d43ad424b9e060bec679824b1e2e03e45a38f1b1c7a003446146538d4e247a1dbcee91e060edc4b64641804a03e4119814902ca015c58343b7849602cc7868f17168e205c71e80f907f60b5c74b833185fa2d5a125c6530c82092c1db80b31e1a091c45d82151d2e0b4419889fd07f62d5c78146539dd225b4320c3b70c0a097c78b424b84960bd478183b705fa3a5c012891084973ba44b682f51e063c5c28083b7011618145cc82330496190417e8e968c83140407c850d0a0e05940a1865311e10ede0598f0d1dee13cc1db8f1b151e3c0c55886011e3238f44c887af1fb23f3c3e3864095630edc78d85ff1dd227c40598f0d076e3c6c54784f306622a2c3d789911c792a3e17d8f0295173f647e783df15c2087a282c5051c79190635883e10c8208821dbcf170cde02cc78684eb0a0224643db83b7001238f4679882501f21f5474b9063127f05443bd45058472202c781444d889a24fa1fac50507e902ce0598f0292db17fc78d40b39e2e030c26484dd09d620146798e3d1e3600a401382db12da02cc74b4a8584f61c923adc6191c7919e67e6845f0eb5106646688d30d6619e220ac415083114f6275880907aa10dc1fd890082c30fec40b405b82c2016a29cc53d0a72016a53fc4fb0f95055e180815694fb0b5c10643b38b7e0eca53dc6670921141628283ca94f3415410f4a738bfe3c22537c5ff1cd9079e0f3814494d704043c74a698c12097a52fc8e30b9a1a2252bc4ff000a001c7ec90d31f9e0f8422b8184945f09ec57349718186254e21b84dd084a1a76840818a88031f0409584f308ae015207fc27b01fd0fce80589908337009c07c850f03620fcc0cd85fb0802171434e84d68f67143c07c802700f10df60b2815f06521eca0e2c37d03890ee61dc82aa927b11b44a944af895e25c22cec3430599039680d90a701ca18ca0bec46f02f90dee1718fda81cb0dec072414d8b3a05323d9c0f90f6523e6034878e87270e4c4b844f18bba177c2784785949a09640d6465b8bf6196a2cec4e7085f100c1e7414d83fa10bc23a88f880f301e40a644a981f6167425483cd080624f426a45a38b461e122c0c28b0b01088e00f82228b3b16742d184d4944f139c2b344d389d6) (ReplayFast.packedGroup 6 0x2654355405d80261ca427c8469051a19044c785b9015e017468e49d1888a268a4ddc0130ea30ef43a8405d846e00641fd80d500b925ae11c865292c7004c50a491d802a329a484c4dd0f6d23fe3fc87d9114f229c3b985ee8817140c20548f390163802462cebf060220ea37bc2fb0ded03c607881fb8c0607ea3d6c4c9194d0b8e22388c505c503c645180f10026003c1748cae882b10541e94187859a1eb480940f191be03c40378759088a429c2b0854502fa104c0c348e38bfe34aa46fc0750f1d18466fe86411a3103c6308860301e103b607683bb069e099a078c61b1f1a186c2fa861b01e23674409c01310171cc4442476581f20f1230dc573078a001c85345318a62111448487648c23184484d887f0c3617d2378c2fb1439186e4b5909b07121bc430d87cf8bfe387230dc61b0dff1e6c50b46f19c0213243208d1c8d5717fc7cf464184721e9452e461b8e621e9400984a11965184684d887f0c22086c2ff8fc68c23426c2fac5ff1f6117ce03682a304c5127614685f286570c043d187990bf6408c2fa41af80ce24ca077c03d0bf600cc30286010c06184424e80ef1df63bd477c896d09f63bfc7798ef90bfe06bc77e833912a2137425e8e3712c61fe20d7c5ff136e3bf2077c033007a17ec30286010c06184424e81af0c361804301832b09f603bc405896d19ee390478387b705ae0bec409432b8c3618041958f1e8c37180c78a8f0f1e02202c678861b0f6e081426e88c7202e062a206c01514f906be3008603035e180401985ff0c823c7c783840d1e491906301845f065623fc1a5c4fb06962542316c239123d0d2e26e81a686573c1446f8cf50bb238fc21b801503ed06be7808f0f05f63c442fd85ff0c5a3c4c19c834b12a21bcc55a84dd0f5e1ed43558e3b1f9e1384813801505ae405425e84bf022a374c2798545029e007c52f88e3035e1d3c0a3832b077518b62ff89b71e2512767718eeb1dce3bb424e84fb1f9a1f547fe902310663b9417d86f11569184601e86410dfe18b4308469980320022308c6050bfe184477e4523851a148a316c6ff0c8200f448e86118bf624642758529902e1844294869910120ddc31689ba8dff00f471a86031dce00cc3008eed08be181477186411de212d477282fb10ce23243e789d11ddd190601e8605006623cc37f8033007a19044794705968e1c140b548f38c0a3b8c71a88f31dde3b9417d89d192fa26446b489618ee21ed2479c6010c0a3b8c3018ee71c6a3bb422f84eb0f6e3b9467582fb001a1cc4435835a8f971f2c4a84857802a1f0a429c95109ba17ba3e7c5fb09d6205c0b58b47081e18444b083b28dff17fc4568efc8c8317fc45688f313f912767788eeb1dce25b4776403d95061f3c01e803301162a9456d864115be1bfc08d849c8d573a544e88f0e893b1274355846110a6013478f88671d311bfe0128143004a022c24e86ab10a611843aa8cf51e3e38fc00782d70e621d1c40e82f50dfe148a429cabb1e451aae6ee8dd912da375a24eccf11e2212746e9800f1615190655b8aa5007a2a0c320808b0bfe097c42946418f9e00f40128143154a2b6c02487cf006600f40ea8a83156e022c2ff825f1e523c4c6ed8cf91e4a118400786fd05de390c3558857152e0bd451a8640956f12d456d8aa5007a022c54180331dce33ac6e684611c6a003431f851d1d1e13cc0ea8ab70c820bd442b4a83807a1f3c547808b00662b6c7728f0b1e0237443aa8f05159603e42cc8a7282370a7408d89730fda2a0c4ea4adf9de23b9c6e687551dd52b6e179803c95b313ec28e4401805210023d3c45f034e13743d348539d360bf44294acb9e0a3c047498cef0a06003c539813f827e205a55dcf1519f62aec27d800f07f60ed42dd87c708ae117c20c8f2695773c5467d84fb001e16c255bc03d004a046477588c9123200221e8c43707a12ac6333863095531aec81e48539e2633e474d88531c85295627f8a4a8f9f00f401987cf154a426c554808b14e617fc7898cf91c8613ec007851d10ae16ec6ed82f508be29547924aa99dce426c7778e3501161d846754aa5807a2a3e01488048f9f21fc3e78eea902713743dc435b8b76204c3c142f386b6009414d806d060a290c1794a0b88ae0fec20c49c185fa1d1a0a1c1430d2d25d600a873092730f54276872089330ce424c489788aa0a04157809d173a0f5a449c02310091a4e82f8fcc8c47008c0954227844e062a25cc2d7059507de1de889680b3095402c403d807a00cc3498ced0992105c3db8ef509ba07dc77c84fb0c463bfc4f5804d12da12e422b8efb106a1062349c03d1dc600cc0fb8ef90c463bfc4f5800f0d263bd4360c4fb04511a4e2028227149613cc27f84b71d21188e77185ff21363bf20fbc03d1dc617fc12f8efc830f07dc1e7403d8d82061c4e08693096a04d4019803d01de188c30dc61b09f61d8c0b88013002a3532311c2371016081444984170f6e188c34585fc912733bc5059017118d202e11c800f0c361fde27d81708c373c044058e3a81df3c2c78a82fb09f625d467d87b709ba1fdc722403d89921014547803d19de332416b88c70f6a409c52584f309fe12dc66e403d8a9e10144bd84050992030c40283b7102a2eb4011861b061a03bc4498939007a2a92547c97519f5282e67884fb14951a4e25a80330bfe)) (q (ReplayFast.packedGroup 6 0x410c4bc433f867e14c4564c40b160914c619f8531208e1e7651a8e7c8a630ed45fc84690f390cfe3388ac9067e0574763433f876a3f3c4aa853109e60cfc8238faa960b28d47164ac985e228d4738474581a201743a28ac908c22c1400980151aa6019c34c8e29160f072c57d4b0595ca2b267338015160a005482383b517f20f645538f970f3b0a343ce8ac8960b3af41b390471f2d2bee281830113a52b96230835a959311a42dd8a1d09e60bd456448ed97b235523a2c0d109921edc275882881a30344009800f0e8a23b454bcd4717b23302476c74501a2003c02e8a9715ca32fc4768cbd15ef13ec101866295cb1d14068805d15c9012e140845512f6012c4a24249849236a2572c01507e236d254bc74501a200546d848c3a10a0cb23a2c0d1001e004c3a28a9711861f3465948c3952e1d1406880150026017457288c295db17fc7424ae59cf6356423080670d3238bc569c1cb10812a5e0688745002a39a2461c0150eaf132473947458e8a2b7402e80d111861d5c00780130f9a32c23abc0d10e8a1d5c4614a0188d218a24bcce7d1aae11a403386290d3238b20bcc00f09f60bec1018179097a242469848c380ba2804068475789f6080c48484bc8e8b1d1447687450eae0344007801320860fc44618cae87e317641f887b684071fe42e987f11f9e247c10188c691db20541f880c28e8b0344007801300ba1d123abc75701a11f3617d897c8eaf003c00a805d11da1f3473a84c901860edc1c08d1f09ba339c3ab8a209217019c3e748ed801e004c3a2c745102a132422a8cb08f9b1f343f08fcf040e242a3a2cd9b0def2f6469240d182ce017437b80d11c021cb47fe86a9956a0bec3be856d86722b8c70e433588c23f6419a838b87f64252068c0d100ba1bdc54b86a9014a0fec1da8461208619b419ac60107b22e544668667066a0e2c476856d12f11aa61da8fcf17f21cb47fe851d08c2059c354828d1f3a0bec3be8fc70cda1aa41468f9d05f62ad43be8339136e3f1a354c4f307b2130c11080b105ea0bec3a281c91592347224dc28d08c23f647e7849b0c761aa480a4a979f2a1cb41da8ffd1f9e288e17d8a170efa3eec4ca8fbc8def034437b805d0e3a13ec3e184dd12a2385c3af8db48def0174068897714461cc43da8a7f15da2a5c41a879b0ded2a5e7cc875f1ccd29fe1de87d90b5711a42d54a2394fe25424bbc55111c919ae2308a3e81a32b94068821912ee19ac0ae49778bfe3ec422a8ad28beb11542fa47cf803a0022369c76d09ba09ac1eb466b85020abc483897704261b4c33582aa8beb2a5c1eb40d195ca034470583810f9d034657280d100ba0e0426486031022198433385f514463e744b58d3694470a342318a230c8917d67ca86f11f7503466ce8f8d00021d742fa895109ba03447394ae580ba2b9457b88a907022be62ff8e1695ef2b940b3805d1c1215446fe8aeb0cda25444db84dd06722be46d94aeb8bfe383a572c05d15ca2bac454c8a90ed92bae39887b515d52bce2ff8f9895d7132430183811022199c575864115db3e5c2a48fc095d7346c2a48d3295cb2b94398879b0eda13743db89510bfe18b67c8862d1a552b9639887b502ce3e2c2a48ab51f5a0ce4571c66d136d2b7e4a88a9789ba1db215fcb95057e2332515c6411f2d276616b89d893cb0e046d249d190661062479c00713a114c617c89e480bb017447984d98ce215cc01b84db0a6213624b1c4690b7523ce515896300ba35fc221805d12c62b6c775880b11e5110e0088e4e80bb017403784430202017647c8adb00b9204e222814c80bb01744b18a970c36204c6b94a9780ba258c30d8f0492c7228c4b149c584b22b1a4b1cadb12c508be19c822e92c7258c54b8d69138a004471a49c5877a1f643fc88a715b62a5c4b18ee71ad23b94405800b099233aa4b1c963067712d408040cd8676007c066496395b6258c4e28a9713fa35b24b1c963138b2a5c4e28adb15bd2b8607b869895bf07ec4098d6e938b271456dc44511ed271656d8adf04362a5c7498d6d00261cc43cd89c51e0d2b7e54b8f0095b72a5c1db8f0095970c0450e40cd88fe03340b94a97896a040454b4275946e07fc1dd8274952f2a5c4fe88f295771f640814ab794ba221254bc8f311f2017454b880a954b000c4024a978d8a132453c4a839bc6086c6f448f3820223ca53ecd810022394253cc6cf195200346a74a5da04e417c08148f391f2017479e88f300ba268e6bc88ff077a00447244037806e17f2479c05d03f63ce2362cd7b0022392a1bdc0eb0a710bde180850314f107ae1d781ea817301a422388fb034a075c1bd80b9012d03ce41e82f701e5017602e806902ce111c47d81a503ae025c36280b906f51b1647c805c81e31b147ef405d91e603c452e805d11e603c46cc806f088715cc4d18359088605f415648f380ba01bc00989d111e6202c0378e69088a429c2ec85451a3a41740ed84c28207111485387590a8a115c08140f181e201740378a5fa14e1d642a28457208128d616b880091e70174078801300de1c561de871480bb03c402e88f3146a2976405801500ea27446ac4a3580ea27446cc48f380ba23cc4fec8851377417c81388a691e723fc1de88c5802a354a02ec05d002601d44e889bb11e501760098075137627444058013076a434c462805d1f3a) (q (ReplayFast.packedGroup 6 0x1e6c48282870f45074e02e80d101de05041e681d28833017406880ef028203ec20c845d08cf004c00a8d5888bb0014402845d089f1cc4227445d81f6232c43e888d1f1a1184009863e88330504002880500ba0344077841908ba004c00a84671aa9117602e80d101de05041e6841983a609ae00988c483a7001440287310f360ef43ec80f7120a0a1c0e988430f463aea0e9c8ff1f15050624d814104d6074a1d1c97b08aa10620e9c141093600540098d3e8283126c0a0805d01a203bc29881d3002a0e8c0608e7a83a7243c0e943ad84060eb445341d388ba074a1d6d05f0759074e00986bd16e62dc4482828703a5119e6ab845d920a1184143815283a7080c17d84fb02a617bc26081d308ba119c29283c68a63126c00780150a6215c42b28cd08ae3005400984c911d915962668cd48a63050424d800f002a004c02e80d101de080c2988cd101860edc26e8b81198d14c63db84c909ba2e046aa89b51215128e0388ae089371e5c0a04421996a13246d94419881e20f21d1c3a308c20bec110867b0f3607247f6807106a21e7c0cf43cd80ba03440778731075b1e6c17d822107470a1c4824335839228a20a0c141057f003c00a80131aa60a865ec8cce84d7003c00a84188283050402e80d101de09ac1d183d90cce01c41a8890503e6291c14382a1057e0fec1e683ad11a60e84333846110a20cd40e487e1033e1514368900708410f364a886f3079a18ba1d6c9050caa128c24585dd0ae2173c51d43a380ba0344077826b0cce18041d1864d10210e8e300909b10510e862ff8e04871f01c41a88905105a07ca1b3c2391a410aae379866d06a224144a186e105560e3a15cc3510ca22412158c5ff1f450aae33683a28283017406880ef055603062bb88d700e20d44060814100110aae0bc805d01a203bc7ca890504d60a840f98a47057e0fec27d85b084d724140f982b906a201c410c82ab075a0e840cf81950aca243c0e1417980ba3e2c301909b15e5052622a8907050205242fe864b0c6504de3cc8ffd04120b2a068c0d100ba05e407c904704d604dc1588013002a003c1b3840b093634fc20ccbd91969102e6ad8bd919ad0d9e1ec8a9d1b6238a47358ccf082e0f4c1468437121a1d3447442b1826e09ac0688179208e12d402e82b106ce2c4c0fbc45f03ee1aec2dc43678de2102c51a899c85630f6482380f9153a184431f8dc2826f09ac0688179208e12d402e8137002a0ac417883670c5222fc6d94367800a201473a42f1800a20144d342b1800a2014732413781f204dc158867105e2240c102880085e305746e242b1899a37f209bc531208e03e43388137099a3e3a09bc72909f20a342318641131e2434057823705e23aec06a813684d703440bc904701f2017413582b1002a36d47168e7d1402399a158c05d01a205e413580f9163a411c07c84b5159223d41b38f9684d70ac41358015117e39c2158c4cd1c1109ae82384b50e5213e43ce8f8b145623d41588f9682f3034402e826b02f21d5c3548013001e2a5c00a855109f641047f4866308ae1fc47ec87c707be0fec20c8db88d531d5c0bc81670e621ed438e86a91c01260622f8a3e8eaf05e47098dff1b6a152616b833f8bd6231a0bcc167067e00540bc8add0a92294c24d899d132a2bb22a4cadd08c2005458388d882f30cfc00a8e7b067e00547338179132a39fc2f58548867f0cfc308c3bd0bef1fa43ec86ea867f1cc43da879b142a288c7ca426b81a2017419f826b117e003c1de87f90f4a00b42278f8d0c2226547c889db1cc909ae068805d067e22fc13580150bee1d5c69345f7802a0fc4668426b917e1cc4135844f8f6a1e6c2fb439f88c6108a135cd191f1a09ac2ec433f800a0cfc4028e08867f0cfc01688bf16190cfe002833f002a2014738433f800a1cc41de80010f6a1fe43ae88051f5234947c587b709ba276473842b18562072c146898081a32c241cf800f15ca0cfc068844f162226aa227c8ad01a10e7e572833f01a2017458b8013002a32d46da8d3f0bb20d648238437089e36e41cf8958962f0cfc57280d1162e0cfc58d805d163b36d46e38b051bfd26ae82389aa96372b9419f80d116122c5c00980151a7e32d400c88b6962f2c448238b139b7228d47014b1188be0d6a584c33f00ba36d44ee8dfe95cb034419f8ae5099a08e400787310bfe383c3cd802d132a087c17d861095cb0cfc0688ae5099a32f2572c33f01a213343db84eb15d50cfe5848ae5001e005419f80d100ba334c2ff859919b12c26068833f15ca005400784cd19a10bc667182f11a312b96068805d16122c4457290470f392c460688b0915ca034419f9047162128ae5158d1a96230174515805d1a352c26068853116111e761da8fcf142e1e72586cd250c8217fc7d589951f592c2606884cd01a2411c19f86118c223e3a4bcd0570ba612523cbc3b51f9e0bec3cb891e8e8b13cc5a3433f92f20054009833f0e8a0344338805d1612118424d8b0d15a6410c7184b0d8ce2006445b90431ab5126e23082fb051a403433d849b02de1f8451e4b099612242c31484c9208639d2314c4630c51242e2e1890b1c552c261788019116e35524bcc33f0e8a25e40684b0585ae26624bccae50a631bc4338815d05f61d1c16b90471ce90cfe3a280d100ba19c419f8013002a355c03387cf1ce2) (ReplayFast.packedGroup 6 0x1e2c247425b8f8204ac2858a49091e12944048810840734140058d7e83c7096c35641c789fe041635b87b9097a04142c2417988e61ec209bc00d19fd03d614381c681a3001407a40cb8faa3f648318a12818313fc17c89990e9604243e1409581f60302031c4dd0ffd01060a8804080b3034404a80590196078c0098015001e04dc0e7817901f60d440314179823205e400380fd208e102c22e8147a0be3fb40a341cf802a004c3e6888082f30bc408c8005117e05e466841378196025409b81cf12ce417c8138616839f04dc06581e3001e0054009809500b2034402e8af7039d04de06581e300b2017414582f9040603bc4828287026e0882145c1e3001e00540098059012a034402e828b039f073c077428b801e0fc4298427585f2081a0e7c005000e21c44eb80eb0f6e105c1bd81ce83c71e5c06541c1899e0a3a0bcc1791aa903d61bd872081b70b7c109904280c7356466a841700c5032e06d8059012a034407a80cb03c60464355904706b209d40098015001e354c0e08cce84eb0ef43ec87e9028e0ac20f1c0cb00ba025402c80db01ea26540f180ef01f63e74734845f002a18fa0f1c995023227d440484eb06b210dc1ea87b707f6103c48085811cd6347c279889882f303ac3db84170a721c82065c09502f2032a0e0c4170e4105e606d8095117e22b47c640f581ea17fc48940f591b200544ca80f5077a1f643f487bf028f117c47486bb07b903d61c08f8d01f23aea06dc059012a034402e80db02f203d40a380ef06a2241416f82870a2a1edc26e81c681eb05e406d809500b2034402e80f501de241414388bf1cca3e4426f81c682f3036c04a8059038205e4065414794ae1fc42e840db828e025484d805901a2017407a80ef06a2036c48240f5800a001c07a4147812a0e044ca805900ba078c0a38249855603ba0a3c9950aa2051c2a88e6b03e3117c82041e3953e39940e9c0150da507062ff81c082f315445378147802a1b0207ac4ff0cc61c243f8845721a63f3c0c240cb917e20a202cc09501a2017402c8179028e001400382fb117e2694435897f20be13d40e98503027a04cc3bd812908ae0fec0a781c907a61d3c06580f5053e017c12a827483a717fc455414785f622fc4d289bb10d5036e27f832a80b3036c02e809500b205e4336800505f621ac82f84e1028e1064275835907aa2094207828a828f1edc20b84dd09d639ec00a82d70e3620ac08a40db80ba02541c0805902f219d47d482fb01f23b1c73889670e361dc411c86f703a501660bc8095132a19b4068805d096a016437989510556289427680fd04920a8406d832f0a8a1b7c34481e3028d016602e809502f2034402c87b709ba278202cc38108720e043db84dd1ce20b5c4638a210f6a3b1c0f884e101ee01648098d9a8873349417d82390e3639c20bcc05d02f210e47ca417980ba11f42b88a1502f10cae143832a8ae300540078cd288fb1edc26e817900ba13ec42b8e66812b025406880c108fa18a42bb857115da17fc4118d388ae3034404a835105be241402e847d0c5215dc14385710b6a17fc26181531a7516d604a80d106a207cc31480c10aee16d44878a4715aa05642ff8d2b1d9a08e416145b58046180c20286ed102216d43158ac3079d15c62b885ff104634ca0a9c45f02a518a604a80d10b0701ac7ee447d812a03441a882df055611f228ac5ff1a4214547d1447d81821aac0358fdd14de17fc69082390dda11f228ac23908be1452031c06304aa2cd22bbc35105be0aaa2b8c5ff1cfd081e1038209201115964ee8cd48a6300544498cd08a4b13f405a447d85863b0a1e6c205043d09ce14381c908f90256068809504e60054007806d079a03740048501084317fc66c43cd80da003c0098fdd19661f3468e427381a201b47ee8273099a108482380d100da149458887310f361ed424a83cc8a4b0174068806d0872126e398845d8f361ed424a44398bfe22b47cc44218e621e6c2ff88ad0c5909ce068806d1fba025402e87310f6a1e6c03684950e621e4c0368d1d0472130c2ff828704e63e7a20ccf951a5e0bec11c871b1cf50f362ff88ad1f450eb62ff8e88869f17fc6d041598bfe39da04ac05d01de034404a834f02b22bdc449800f00260fc465788b119ca080e10189f682b30d3c02e80d1001e004c00a8158869f1e5c04a42a18cda12d44a889b70492137419c902e84e7098c12482690b050926336806d0de626dc34d834f0d7209d20e9c9e51b3505666ab8fdf19a502560688095002600540078d531fbe333a04ac09500ba03bc0ac85510d8215444548b311d75056604a805d01a23af4398879b065a08e406e8d1a812b017407780950aa222a436085ff15be3e420a0c6030e15025602e80d1003e01b47ed86991b2e346c43485ff20463e641c088531f15016621c806d003e03ac04a82730282056402c41418872249403140d183a6017406880ef028203dc07d82a1002600540078d3f1b6e092421042a183a6017406880ef028203dc07d82a11c0236dc5828dc88543074c02e80d101de050407b8797000a370c6d88805077a37f43fc86ef10da2a744ca8e0483a7106402e80d101de050407d81d3002a003c1508bd919a90a8607b8015001e0a840028805001e005410183ad1c5633444848b8083a7017406880ef0282074c227888d0e62)))) (q (q (ReplayFast.packedGroup 6 0xfc43e446ef8e4a1bbc72847259ca21f2400686d28daf154436b405389fa153c55480528e434174728470b801a3942145c50305151bfe2798a8b0fd51bde4b68dec8de71d4c07746ef801a1492370c2db1001063e010818e813f002c04f46df9bce093437f46d980223932354c6a91a111b4627e87a68d9f13e45fc87d30fc21baa35bc4fb0f4d191e27d87631afa191c72646ad8dda3792354c00d1ca9159e3268445214e03942578567144e1a6e20983ce85931114164469189f623741f040b5801602d230fc3430c3d1a260398ae08cfb0be435184fd019519d623490608cd3140c491462989f618a2027c04f079d1996234828d0edd198e1e4905c8a4711a42914655800e29aa321c6fd0c86296433086e92035193622288088c8f13ec31980110f963d4a319c0110ebd18b614a878c8c53004405a461f8aa6417230bc5530d8110c6037817d089210c2259c439096517460c585cb8a9e16d626e8390896712cc00785a386920c1e06184dd102a10dc1de87c30fd213cc2118457060d159617e861e87a313cc22b83bd0f861fa41e8455f85562b8a259c4c9100a00a40138ce1095633321e8c3d10845114611c890286930d24228847d954a126a228c02f051e13241e2c3c51a090d26017828f151e3cc20e1c3490386065a147c28f099223ac01785648873081c3cb428f8c0600bc21c800f080a2a3c3969063051e115c183887909e63acc17e86191cb90a3e21c800f077a1fa41478422887313240178a8f1a210fe6202897a87eb1ed457a43e5815a0cd43c143c5801a393a1dcca1720f20e7a1cac2d71441030617d84ff020a03021afc2d113e10d1e1a1889a860b07fc14c8304865f0bf44b78eb28653118c3f343098a8a2162153c06d0bb619941948b8b06110a2e180845084df0bec5424179877a213c145415f92e6217c469402f805e008c3018178807700ec16b815e82f305e4202826f0f510a2e37e89fe84df0fd421c88f082f3008c0bc41918dfa1de20a6c07516de24ac1ca83b910c505161f783c4805f04bc017410d88ae0f92017c813021a00bc6f284b315f10436409814d021a00bc30184c9028a340c7518e4d060200340a884b3032209bc279874a832300bc0a684c91a0639340068603028a3a8c0868301143a3d420a6c813065e00bc26485710c060514086805904320a9c145830708fa115c33085a3077a16d437e881f051a191a086c3f903220d7c4e6814d068e111c15a85d11e563cdc7718e9d1aee0434215c0111c8d06461fc802f151e3cba0a2c19102890fe640985ca868f05344e681fd01f20fe42fd8347144e135a1fcc02701f20fe42af842b21250ad613682b508ea0c822e8c8f31489172e01784b3151e266a2dacf971cfa3b4c255c0150955168e7e18ed715963df2086c3430219166e16b87228b0b37943788f2e8b0337cc02c8de48a733a8c02c8eb08a1f003c79b43038396155418144cd899a00340088cac899b333c0058d52826f04dc667800f1c9104de00a8136805f1334017450b9aa2002c66644a994f21b3c007891c85b300ec00a815f85b63cd201dce4705b23982017c15f007600ba0afc02f004e03e4287841b0322057a017c50b0112142c01784a9137214e4652800d1a7d14e6008800b1969142e264802f0952136e26d8cb9002a32d226dc00f001a36b2159c2b3001e004c65242b39972002c6a0427599c2002c6b2402f825e00ba12dcd170016364a0aacced001635aa017c4a9005e055474f80151c5105560aa8207099208fe66f800d1c49081e17d820682ab05545478e9c82ab003c00a84c9198d00be254832f02aa00bc11f8f3f1e86118c14685cb0f4508fe285802f84ea096c7af8463051a25543cd82b31fda02bc1cf802f086e08fc684425b85f2106c26d80ef0626007412d431381f60c4a12dc2f912fa29e20aac32f0836055429c825b1e5514e625481550a17005400784c9199d0556197841b0a16055412d8f3682ab12a429c841b05fa136c0778155005200742bbccfd001a391a29cc41b05fa136c07780fb0a720074189453994f212a2285c50b099212a4298c00f002a336a285c4a9002a004c00787ad08360bf426d80ef02aa00a400e85010a1514566c2800b1a11142e2ff8d1489b7072c1bec3430aaa21620f5c2fb0e4906c603882668323181c0c8419b8e620df20afc1450bf6136c0cd8030828b00ec01380f90a1e24dc0d881eb14122afc2e7815f028906462878027032207aa267c66708f90df641a879b049d0cae2318996849f0c043d186d9065907ae0d8855f004e03e4287803b1412093c0f3837d03d605920edca0d03b626ca137c47d0cd20caa0cdc26f09ce066c03c44ab85ae2702254c40507a6030c4028501086e11f439d84ab08ae10e4183412f86aa2012044c12f003a022400444a581f21f8a153c9cd054d12063c283d281cb1114072447d8c06204222ec43d07ad0e4e47c83928873139c46744198b7e1a42205c60b0b350d7e1af8930830716840c14059840201620afc7bb02bd10261a1867d098d0a9e301828b1022142c153428b8a020a2a153c405054e20521bdca0701dd0cbe333860309662042195c307102a12042d180c285e3180c20442a193860a3e21b8814849f009c287803b141212a43d985cf049d096e014860b04b5093e418824e85171ea409584eb0a16) (ReplayFast.packedGroup 6 0x1bb42a68ea281b3063c01a40798bbe171c2e7807881971ad4140844b120e0af404d40c588be3f343c08496807f01b451b8351121e2b5201ac0351eae3cfc0628f5101b23a9c0ef80351e7e03647538f57007e07c479982f909fa295c72887f10196229a0f8c0351eae03647538f3f05fa17ac16783390179036601a80c51ea23d5c377803e818b195401fc0351eae3cfc01f8f51018a3a9c06c81df9bd213f417e88430196394206cc06d1fba341c7538f3f10963942062c035007e3d447ab806f1bd21184062807101b103160628de881b31d4c77640c59ea23cfc4308f33108625e43ec406f80da3f8201fc0351eae00fc1178ea6807f00d401f80751eae3cfc34c806f1dda0364799805d029a3d7c0ef83430aa61c846c0406f806a01d434c8d071eae0f643bc8d8100161c5201fc0351eae01bc21e8ea6806b00fc01a8f3d0caa3cec22f81f109fa14ac38b87d30faa2c7c81189811c9203bc4368351120a3d04143866d0cf21bec37385450976031420f41f188be1d4c3fd4035807e3cf401f81f1006a1adc79d403580ea017456d8f2b1dca24cc67f858b1d3e13f42c98de108d200d4407459380ba2114795458b80ba3cac06cc02501b107c60f88f3c827b140c1808911027915361458e4c8a573d0c5468f3a83e30b247a1896d1e75054e27d85ba817f3cac3328de0807f00fc29581f102a63d3c05f8ea50a9a001c51b8305852207560ea86050609153679882fb028e21aa0a9c1f102a61b4417e85eb05960b3c19c8a250d7d054e0f8864708be1d4c1ec80ef06a2241407b82ab09f60a1c28c871305de054c54880bd009107c60f8858b03e21b4427e8f551c9a0bf450c41f183e23d6c45288c91e9e2df41a183eb0fca124c41790310d9635fc374845515a107c635680f701de2dfc3b781f11ea914ae32a803e88cb1dc4452445b85fa20ea1e4c00b1af908be03a822f079110f6036843d08ae0f261e489ee887b01b43ac43c78e5e164c167433580223952111c45512f60a044838865128905be00f88b100ea1a640b7822285e71d641b4827d81ca12bc24841df84fa2e420c9c1df0326249c2a6892a845f01d42d6422380ea0ab434683190bbe171403c416f949a088c21e8364816b027c6b4403f816a0bcc117803f017f3d3c17e850308be20fc41c83a90fa61f5419c8b1f1ffa20cc16586b10cfe1bec7ac866d0f3e1b9a01fc4fd0d7a0bf419a845f08ca116c2db8c2b184e01b47ee80bf1a063cbc4bc803f0fb21fe441b87af0d461a4455984c10d5e2344295861302de0f1a19ac9ef10820ea40b7833901de01c419a45b788be11a46f2433593de0cd4420422f845e162e7ad8f4f08be219a117c3d90232146427e82fd0b1616dc37b830d00da08bc5bf8135157108be08c830d09fa19d47aa8f3708be27bc57d83a90a8a0724117467585fa0f6408c85190dfa0644560833900f916de2c586f7017a0ce40c883a908be3d522c5c46910ce1b447aa42f3816a0bcc02e8adb059204647988eeb137a379c2348ad285e702d403a82f305fa0b247ad8f310a060b1c4bc883685e704641648f5b10ce26f42348de683cb181417940b58b6e02d433a81e501de162c7528f311e9e1b8c03686de8dc71a641e2849a8b171dec371806d09f6162a371c4fb0e72162e3718de50b163cba39cc699116212a42eb849b1e5d079605a83510e723a947988f4f0e120bec22f838f1bce40542a281e48e732414143835102a61c241c785450e82410422f858082a73a740a98ea28e1301c445881dd031a0de456646758b6e02d433a8ea51e9e009422f800900da019c6f38d7f0e12002c0458d048e1316e435d87388ceb02d433a80ef0f0a01b403384fb01de1e3438486d98db235f23c6c4fb12c61b8c6f2478590c21dee3718ea28ec7117c5024675816a01c41a88905126602f414386751d4a3d3c6828de7004a117c0db809f1afd19d600480250d6e3a8a331c9630b76117c6f240b580ba01d433187631e621a6427d85e50169198e03a893301b200940108ea519be36fc27d8963001623e46b14643850e09a45b745e790d20ef48118aba8b6f179c33186ad0b6e19d4012801f0c8519d62db8b7d001201b43a086f68b6f3d6c2db8f4e8cc7179c0b380750cea1d8c34c866301b201bc0a6827d016a080a13ec44711f609f40d68b271361198e331801f11bd19d606c802500423a9475586751b7d198e03a8b910e2a3d6c6bf8e4f0686198a3b7c34314e1179e2f380ef0d5a01c43768009004a190c7ad876f1e611a2626e85168c8713ec37b86b71eaa199479745e78bce03643218eeb1d1e00944fe8ee28c87036403a86430d121d8e3b18ea48d130f6434486ed0ef20acc05a8f5b01d23cc23bcc6ed088e23ec0d681a5155d02d627d89fd19fa02d46bb46439266009411f45e78c8603bc356877b0bcd1ab63bc8ea48bcf1ab47ad8f311e9e03a422f8de70bce0a9a3bdc0710ef62184752477b8d5a1de6755896d1d451bde37b8de48d5b0ef43ec86b70b561ab2321c7510c851dbe0748de68c873d6c03a83bd103e213c3ac90a708ae1514321476380ea2adc74e475f949a0ab42b784488e13117c38447578b6e3a8a0c8c50303211c96230872481d3285c07485228e9f36fc6f688671bc11d36302887e80df01bc7f04725877a1fa41ad84c71ebd1bbe3778d070232)) (q (ReplayFast.packedGroup 6 0x340c0c685651d4506366f2802901ee06dc6be84c508ae2afc05681c902fa17042bd417d80e2070c0cf40c78052182c0fe8389061e0c5c23a817d018e06342b183ed04861224217418d88ea07f403881ad07d20c842a3417d8c1600a418b847503fa05f40d685630486100c284826c82fb0ad4284844882df00a43058ded1eaa34241c4830f062e36141438457013d04ee05e813b0e323cea09dc0bd02761c647a7413b827602f40b787191c9a340c38c8f2f00e2059c37e82fb0aca22f475181dd054e05f427985110a8a15ec2d0877f127505f60c682a7067213cc3ed82ce82df1c647aa413b864e02f60188f45006234047a38e4b00e202f46f181310ade056c09d8d7a82b723ec0d28490827700c46f181310a8a27cc81184bf09ba11741154131835a0ab421b844708ae35ec0428643013d02f60188f391a023d1c05e8f2d0262158c09d8ea105f2272c27a89af0c3104ee03880f702de22c400f81dd0e1211bc0be837906720d940b18287077640340ad813a817b01c414d8021017a228c2f8846f06ca0c8c0ee899f214d063e79e8f4313da37820a7c76703b1042e7a28e4d0992003468140ed9c96003468040c587c61ea205fc07307c6429c20581f880b7136c2bb8303047d00c601a80311e7e02fc7a8804b012a3bb406280f91d4e016c6f4846115a5016e0188035018a03b453e8e51001a341c07c800501d6016a076c031006a031407c8ea71e7e1cc407689671e6503b60188035018a03e47538f3f0096025477683b521a61cc43da80ed08b637a2076c031006a031407c8ea71e7e252405e40c581da00c408580ed00623cfc01a814f031e02fc7a88de908c20314799804b012a3bb434c8ea705f2072c33d89d3050e13cc133880706720c220c7c03101b1053e01880ed01ba0362085c06714f903b601880ed1bd200d402580951dda02fc3928f5081db00c479f806d018a126c79940c5806a1d34025c031017e3d4479f80351ebe031402580fb01f2394453e8eed1d4e00341a183251a0e115c2308de91fe60a1c14d81b31e65012e06280311e7e3d7c05f8f5100963bb45bc834301da37a423084c70fca124c7fe81750b3a042c72840ed80623cfc062806d01ba00246838021003e002c7998ea716323602025c031018a01c40048e5114fa00340258d0681b31c2c68340c580623cfc7af80bf1ea200d406280fb01f239447768b791d4e0d0c4728325141a37a439684571e66124c3998882818b02fc0188f51018a37a406c8b7911c90366018807101b23ccc018849b1e7d036601880bf1ea203146f4846101b218fc75340d9806200d403889331a0e02fc7a880c51bd2118479f8025036e39446c089f307ca3ff419c8599131a0b32062c0311e7e3d7c05f8035018a3bb45bc83430e5a3ff42ce8e51131a13ac337869e818b00c40368fdd1a0e028479f8f5f186630d406c8f330dda3a9c4d98a0d12060cf41a0823b047a070205fc03509b20bca01bc4d1006d02de0f0835280ff140c4964031806a053c05b8031017e03e40028007012a077c0f3841100fe016e1ac841700b502fe05f814708be207407c8005000e02540f38a37095203b42ec841704aa017c0f786250cc218ac53a8644817f001c04a861b1c9a00440f38d7c8063063c05f80c50ce2077c018841109ce1bfc4ac40c580da3f74004801f047e00842bb82f90a0603120c7c61b012a39340088d7d00ce079a05bc14f006a02dc0c740bf9c9200446bc8191026d02de20d84b5016e08bc7a181371c9200446bc8067017e03ec49187df01dd02fe4998699017e140c74f422f816e117c20d82bd01f603e4077822f15a61d3a15ec0b708be106c15e80ef092e145c12684e909ce077c3cd87b50822090c04585d9086e23a43f2849305b215541a1832b02ee1d5a195c0190a1a0f1a16cca171e6d0af638280b708be01c40048a4703be2b84499841100961d3c12685170d9e1ed427484e714ce090c2b5819d032e0ce40e482cd06560b620efc223095102de20d84b503be03bc05b8f43026e253433480dc816f106c0ef80ef08be02dc07c814703ca08bc4b3843c845f1d5c75541e788a6115414082af0bf2027205bc06d1fba00242548455120e0a0405b809883bf24d40c084a88323012c45b418f829e00d40c781911eaa3cec2db8de501d2219c7978ea3004a03e400480670db1064601a83d900ea0af20c7c03500da063c1178f551e760d0c0c885d51d45063e01a822f01de3d540c781df1e5d053e20f81f7006a025430d80ef0ce23cec2a685b71bca2b4c39886631d461e6c39684f301f2285c2468807168e135c79785691ea61374726802503ce053c3c3454d806a186c04a80ef0a9a156c751458b932239322adc06d03b61214797454d80da03e434c88b11afa39340d1849b1e5e02f429583390392023220fc1f7083d14ae44183230977129c1b244979bc21f9c6f6443d90ce3cda218cf3705f23aaa20fc03505e63cec7aa86fd083e16dc6f2886701d23a8c797877501de0d0c398849f0f6a21341fd859d0d92205c3418f52883f3cec036841f1d4606442818339125a02f441b89791e5d107e79d803501f222c46be8e4d0dda03bc1a189f320ba3ff42a2859d02d61b52179c03507b201d411782bd8c9a0bca117c03503e301d48538369088a156c21884e70d35077e01a89351a06) (q (ReplayFast.packedGroup 6 0x2c3a15ac63f1d890ab60078cda8097012c7a442a1802600546ab429b8cde423a136c03104b3182443f42558026003c658423d821e3d420e2c013001e32ba0dfc015001e33520c1c1c5037e060c372423b85fa0d1425c8e76845f0b5c3b484b8845717fc1648f1283df0bf4473883e83cf043c7ab41db802a07da0e1c10f1ebd07060458d28837b0b3481487b509ba3fb41c841bb811604da0dbc0f701dd06ce00980151aa906b600980151abd067e09d8f3c806b00d47a3419386923eea0c8c5ff1d19063e27f8ebc831b022c696417993f21b020bac5030c7e1e844ef416f85ae1672010c0211e91053e2818aa3026505364e38618826313b41e7410f8c720082086c6c5077903d60088ff8817b1fa415040b98a9e1e0c08682288163118c1f2405b81da1b1400d8b908043016c017803101ea378c05c8f39004202c4796805d017a3d1207ac05b005e00c40588f2d0172037401780f91e721edc20b84eb01a2037c063c6c51001031607c855c817300c402d802f1e72008407680b91bc61d343788f2c8173016c01780b88163016c3a6802080b7016c26480311e72016c01080b11e8a03147a380dd01163cb41f887b71dce07d426e80f5120903166f1808b1e5a02f62ec8437077102c602d8031004201740458f2c80b702f40628de1026e3cf402d802103f63cec4978b0b08c63b942a283b506a224140388bf9050e02c40e488bf033d031602d80c5017a0d240ef8306818b02f402d8021151e07ec1c08de51c9a3d4c79782db142e402c46340bd9126016e01080311e723d1c07680b91bc6016c796805d051a3d144978b0b13663b9c2a281f5071d016e0188d011bc603b4725805b1dce24bc1de8f450ff202f42a28130817b2454581405b920a0a1c038835102ce02f47a2846316160ed42a28bf90162072402d819e817b15e409840b980623ce4076802100da121405e40b59602256a02dc84b03e9013e26f8786804300c4010802f1e723d34027805b1dce0d0c05a8de301163cb417d8968816b00c4010802f1e72016c0278a611e5a01b4018802f1e9a3b9c1a18e4b03e23f747a280f91d420c9417c8a0d08ae403438f86c480b7013c0188021005e3ce4725805b1bc601c405a8f2d01f600bc2ae8ae11e963a844aa82f907e502d607d893280b7008407d8583009f00c4010802f1e7203b40278f2d00b600bc01886f11bc5016e0188021005e3ce4076804f1e5a3d3402d8ee7068602d40bc8f44816b07c4010405b805e00c407680fb00620ef441b802f05f62004163874512b5013e010802f006234040f28de301da3d3479c804f1dce0d0c3968ffd0b3a256c275866f0d3e15142aa81311e89013e010802f006234040f28de301da3d3479c80fb00e2013c7a280491616118c39885450f6a05ac17780df059a0ce436183e5033a2a546bd81bd03760baa027c02f0aea04c2010c04f0992013c01080b900b63cf47248f43026e063c6f08ee51e76154c1de87f90d4a245426e8f41206a35e4088846b1d3d016e05c804f004202d4077813b018a03bc0188a8f021e031c08583b700b5043e6f284db1b5a187c2fa8d40818f24bc05f8e4c818b1aa46f6892f1ea902d605c804f004202d47278f5b1a0a379c775800d06861cb4394849308b203141c48d7e818b00340d180d72062268404140bf8686154c1de87310e5a1fe43da8493017e1a9205ac04f0172031c05a8343071212a40878dad130e0314712410f8952043c30f880b1aed043e1a1855300ea0c3c1ed828708ae206205ac021009e02e46758dcd016a05347718269051a043c5268457013e0e246b4410f886e111c0428d68816b01d418783db07120a1c22b80b4818f1aa46f6841b02de063205cc04f004202e40638f3d021e3cec09b814e818f013c010810f018e04ee1a48f4e821f008c23c836b08320c62063c0210172013c38c8b7f01de0d0c0ec84f3127502fe06381748173013c0108f5b1de2008c38c81411ea9013e01080311c963ce47a68f471dce013c05c8de3017e0ca47a240bf8902111c05f40c7821e167205fcd7b12120d1a05ccee71e8e04041f88f44809f00c479c8e4b1e9a3d1c0108ee71a0203b40278de3125e187c7a28d7b158e23ec12c8130809f00c40768f391c963d347a380211dce187c6bd86d301723d12010c021099200840188f4d1e8e013c36280bf1e8a031c6f1846312121f5a063c07115c2160c3db841701a102fe22381ad0ac615bc20a404f80623ce4018808b1e5a01c457081db1d4100860278021017e04dc35484a90c7a0d242a7823f018e15dc44984db147a41e44aa40c7809e008405f81370692100435440bf8042013c05f8f43031e3cf42a783271e5608a427982a714663a7a05fc04f0b46008602780311c963ce47a380ed00623d340388021017b126c79640219a02153c5858de302ce008405e8fdb0aca07d205ecd010a9e2c2c6f180bd0aca3a8205ec1dd0a55013e018804f021612a41c480ec809f02f402781fb1e75013e09d80bd018e3d3c05f8f31009e272475240c7827602f406385850322202c67e41918322013c0c981b30aca0bf450e8e468367202c74e41939b5a15946df404f80e2429c0d9847501ee009c0fe8563032610a412184030a12013a0d9c0270ebe100c4f341919bda063679b80c508622872062c0270189031e0b780c71c9a) (ReplayFast.packedGroup 6 0x1814059411f997e330c41f8cb6816702cc16b872d1ffa17fc43f856d0599044670b8b111c3d02ce16b85ff01661d9484d8e1c8157181425a82d70096010c1ec872d00021d1c2ff8ffd0f220bd4166823506720a64090909d1406426c28c8dcb05de047a025c043009618241cd869700ea0bd439880ef0f6a1df40a5816d0f6a1df44bb909b1cfd012e02580ab0c0a05da055c1110c0a0b5c39887b50f261d1c16682f5067208cc0558237000e073410541118c0a04420bbc5ff02db21fc84d8e848223012c05982d710fe426c1c240b38bfe21fc84d874705fa3b6a025c0430096044430280b306721cc43da8793077a1f643a88977024216ac73e4121845e12e413482f504ca001c05540b38e621ed41de87d9059a400c16b8605213616ac74440ab846a02cc19981650bbe14dc43d404b8086012c05581118c0a03bc1ec909b045502ae302872d091a1cc43da83bd0ff225dc19c80ab022238b44ec84df21363b52088c72d20c613f45e086f912c605b41628d31022639f2055c7310f6a1e4c25a80fd1256249c1348287045e17fc5c8909b19b20eb46ae8469013d012e02183d90156012c2ca80ee8157010c05586052136048416b8111059a25846b041218bfe390a088c2d7059a1ed47fe902713e621b46ba40ab8086012e4bb84b507b20ef439887b5059a0b5c5318e2d0a6a01d429f40438156012c00d8043151e044202dc0670735012e0218a8f01da010c547804b1e8e3ce405580710e621ed4010829d04ce0ce4166829b12b5012e0218a8f00b6378c46f8f45015601c47a680ed0a9e27b43c18731038a012a088c07107360082055c04300b62a3c7a688df1e8a3ce46f18ee70686155405580251d42072c0bb872f0a4e115c231884d00961e5436640ab951e010c46f8f4500b63d3477385551e720d0c725802120ba06bc1cd40838a8a00043a483b517f2035c04f80ab083a072404181a1033102c60d0819680872a3c0588dfd0382016c0908111008616f4111404380e23654021839b056e006c1348d19010a17fc21b88091f21010e6ca8e65002a3e2c5538313004a006c1de83b51d7634643f483fd02a2035c21186bb0085044673280151f1604446ca80671f263c042aa8b0b0f063e3c22b829d0b2e0c7c413826682233e2c7c98f010aaa399400a81111d7600940c4839b123220a20c4cf931f163c042aa81d68243016c54780b11f1a3e4c7328121044a3e2c2a7801503110896039878e83af2c2c7c741c5909a115c14e831f0932099a0e0ca8f0162016c2ff83291f21048654780b11cca016c78080151f1a3e4c46f8f8b026a022c2a98dfd13da28147c7845702fe0a74578838d05060e9a058c0b1151e048430285ff04be383a090c08b151e02c402d8121197a003c7058e111b66166c0778071148e0c1408d8dc50aca3832090ca8f0162016c2ff83291c1d02c6045812106562a3c02d85ff03ae0cf42ff8225001e1cc43da80b10b1a1fd2058c2d7044a07040e287310f6a166c3fa874701de0ce417a80fb00e2275414d8fb50162368219ec29b1ced089614d8d2a83af0a6c7dc41c185363eb20d8c54f03130ef43fc87e902b716d40c54121811604841958a8f00b639e42ff8e71044607140ad8731109a39cc1de87e90ff2153c525818b0f06109429084570b220c7c27286fb0e7e1b1c366885b06ba17820adce7313da39d2090c01505ae04843e282ae8243022c0ad832b151e016c0c48071148e048418284ab1d91048616b801503621cc43da87f505960ce417a89d504ce0a1c0e0854f13da0ed41148d9f17f2035c18280ab02423b2a0e0c30510963b1a0d8cd250a9e046c58581c0831b19cc847418981de15641a1816f0f6a149c3d29031195d056e1958a8f00b6368c7d9818d1f5e0b5c00a87310e8e1ed417a82cd067227547db8463125e027c07782870361025e034844711f6056c0eb8931044a289c253809682b701a422388fb047624cc5c8833d03ae26c42e0818902b60a74493433d80d2111c47d823b12662e440eb89b10b822af2195c075151e016c072832980ea18142fe811b06d21d64248845d081e12bc345861c81cb03941b48759095e29ea193c07507350c8e01e82f506862592190c02506fd0c662388890862f00540078cd0861f1acc0d5406580ca25ec22a83a308262e241eb43098c12426a022c0d7008902d6254830680b7016c54780b516023e4205ac5ff1e71016e02d80b5117e08c401040d9821e036211dc00711f6111c4e28432816b022c02d88bf044607140038a370bfe181484d83050e623b343da823a80b702d402d41af80ce35ea02dca8f00b61d347a3405b951e016c7a28e4b0042182414e909b120a037c7a58ee709be15443bb85871a0206bc6bd405b951e008402d8609053a426c398892701be0fd2109c3c91a0505660878e50816b2a3c1098309016a056447c8b01069d056603a893315b6004c0ac8b0111c6035c3d285ff0e521ed47898459059a068c2c780808427084c0458605213617fc1118da084271d3404582130613181484d8aea842702d40ac8b01211e084c0778905050e0a742ff8d2b1f6a027c2318fac8427084c7d48d251f5a0c0e26f87768427004c2ff8fb1125e1d1c7da82f5042627520acc605213605620c3c95115c6137419c818685e7241414e82aa85b30b5c4df42bd85ae))))) (q (q (q (ReplayFast.packedGroup 6 0x542ae842080cb012c0078015007a010c032851709ba12a4190897b07f606fc43b8cc680cb012c01e82250ae1012e043811700ca012c53483a082971154072c5a507ad021e032804b1c02045c07280430296381c2a784fb010e36c20a5c3090741045e01e811701f60394032804b1c06010c38283a0822f01940258e0101ca010c20d83d9153a045c0268e06822f012c03285ff16023812072c065009637fc08b803d00e6010c1ec8153029603920a9cadb1bfd045e032804b008600f42ff81611c09012e0218065007a012c08b815302d90626038839a82db2c042308071148e05b431f83051d7d05b618284610eaa0ad208bc04b0536010c01e80650096045c0a581771f29045e08b816187b201cc1b4875909221174257901b0d1e423a08bcf9514fe3e5a03fc34d03d1012e0258065008600f40388291148e075423085ff0c7e3b0a032c065053601fc08b803d008605840b6417789f60ed42dd85b10f8e282a0b6c11b00e2291c182816d1c361fdc710416d88be1adc31f8dc882c32c04032407f80ca0a6c08b8065007a01c4179807f197e384c70c8a47060a046c6e38e150aca36d203fc07f0085054e07d8598822f019408b803d01f615720a5c0730eb21114853836908da158c1218131882604c208bc0430c22045c0328043007a0bcc08d82f300e201fc7df8fbb148e11a418288671da1045e0218ad9008600f403282f3023601fc1da8fd902961dd408b414b89fa27044b182d71cf9045e2d58ed280ff0f641944065807a010c03281170bfe1d347118cc500e2088c5238d49060a046c47e8dcb1c3e20d403f4117807a0194021804b0bfe045c2308071148e0c1431f8e32822f118407d82d70e621cb43c1851d0f6a12342a284f3059a135419c84dd022e0684038819c8097010c01e8065009617fc3a68071148e0c1408d8ed5029618fa032c03d008601942ff8e1d00e2291c18285251b9501962ff803d00ca00f4021804b031a054c4828287053a052c04f8da515b2369a0a9cd3315b234e20a5c46908c23f02025c043007a01cc1ec8adb01c900f601e8137009504e60bc8f94809700f4025813902960a6c782414b8096010c3a880ee827300f4539804b807a010c0258139029637fc38e8e010a0224641cd81f71c05052e09c8043007a193403a87151c0104e601e83a0809700f402188df0272054c48c850107360ef402587e91f2e052c0bb4153877a1fa40a9814b160225dc7d0415387b23e540a98aa7061205e20a9c1531f2904e646f8139007a010c0b085ff02d905de3a68fa482db0ef43f48f991f46052c8238fa682c3010c0a1c5ff03ee3e6209cc03d0d56010c01e83bd0272050c1de87d910861d847334143877a1fa43358f9882731f6468d88431a39047e30d811180ea159a079c0f30c2a20f2025c161093d00f60ef804b007a0014021811f027203bc0a1855d05ba000c088829d0f8a099a0a1c025028636a46db8a771b69050e3968ffd05ae009400185ff02861d1c0b782cd05ea0ce413389d5045a426c71041439c2e387453b8dca823f012c01e8005008604e407783bd0fd2047c2ae81430bfe3a2473f814b04b23a320a1c0050aba00942ff8142823f05b401280030bfe05dc08f8609053a165c184826706a60e6432c41779cfe25dc742416d804a17fc0a1859b05ae1cc43da802500061d1c16682f50672099c4ea822d0956426c76f414385ae1cc43da8747059a0bd419c89d509563b7208fce8314c638c208ac2d715ea2b8a025c0430c7200f402580ab01de0454088c0050aba001439685ff02223ff4711816f1b75045631c8025076a3f6408f81151c2620fc6e441158ec636d44258dc68097010c01e813901de001402581430aba1cb4246849f07f60ef43f480250bfe0f541e984dd086e0e7c4ab8e7f0d4204520a1c49f07f60ef43f48963004a13ec1ea83d309ba10dc1cf8e7b05b23b42025c0050286157400285ff00962c4469941438e5a123424f83fb0e621ed41de87e90ff20f541e984dd086e0e7c66989d91a5d04e601e80ab80061e3a025c5ff1a7a166c66c403d83be00f4055804b00860f6409c8cb51b560d0c39683bd0cee3ff43f48dbb059e0bd434b8db907d60ca46da4139815604e4304839b0d2e01d41914139808600f402583d9027203bc2ff83291c8504e6302804301560ef43f4814b06861cc43da82cf05ea167416a82d3076a2fe440f803d009608d41438143027239f20a5c461098d050e02187310f6a167416a82d3076a2fe41de881f07b204e419483ac827311a43228649015e1c0409c403d807a02aa090c555206100f6398859b0f261ed43028121007902ae02585310086012c0558dbd02860ef43ec8e8b093e0fec2ff8e8d102e16ac74340ab81561a5c17a814a8157012c02180ab1bba38843968001077a12347fe87910fd218140908e1908be23a42dc8783086e0fec1e784dd057902ae02580430c0a0ed45fc87310f6a1e4c16b80ab024200f42ff8747059a0bd411a828702da118440d88e482db3efc12f8fc482430b5c3a382cd05ea0ce4119892b046e09a410540ab876a3f6439887b50f260b5c11782cd04d20ce449580ef12ee16ac7e1404b83be012c05586090d2e0bd43a3909b05b902ae02580ab02421d346db41218086012c0558db91b561d8c6da80b38ea2010a055c04b0156) (ReplayFast.packedGroup 6 0x33a0e0c2f9201d06ee0388277148106ce17c894e835f01b425684bb02c5069e33385a8834b230c52a419f8992346a0ccc79b1041065e14a83390b6506364b985cd0fd9056e7f6902702b5062627d843a82ff27bc0b6c70f0d09058614a80711112099c138834d03fd057e07b87088297211c252414985421b62022c00b008904ee12a8212826700bc09d4041801a010208bc2fd038d04360d986c4816b0b8c11d40a9840212ca043c0311e9101960258f3080430284010404b83ca006a01ec03d0096379c0328671010d0196032803d0096379c3378087805e021c6f14065807a37ac00d8ddf1bc203846a08dad00221b82025c03d0096378c054806509f625446d684dd09961f0c1fd801112f63502032c03d0096378c6f58dad0c660192054c03d0096378c05482c91bc902a601e8dad1bda012c6f1854f09f608a4008806592523502025c03d0036377c025805d0b021324183840512f60aca025c03d1bda0f640878a83018e379201ec03d004201947a381e70436067a010c065003600840878f331e5a181c02584a10aed012e796810f1e66086c1838f2e8043019402580a9016a265401040b59c963d3405a8f451e7201d444282fb0ee225fc1408d7a816b06c405980ec815302a408780b51e7e042e40583071ea102d608780d914fa101c4bd40a98096265410d80a900ca3cec085847c81530c1c26480c70d51012e032804b004202a4032804b016a052436240b580ca012c79c8065015201740258f450e6220d43cd86391e96308435e80b51dce1db42eb8a3105f6200427b891f04421a0414481e2816b01c424d404b8152012c05a805d1e761324109847c816b1324111404b8096132405a40f389920364183404b821e02a402e80f31ca23d742648f3f01b2341c4c6804b133203bc31e8ea681e700f430384c9080a0edc40a80c3123610dc26e88ef08ae108c3f287e920460ef425e84ff047d02ce2a78952815302a405980f30386181c250814b0a2a0c1a079c0a90166031e2a78971102902ce05480650042052c7a58f4d021a153c3fc89151c9502a603280a91e8a133c11e40a983f6019404b802080cb00f400d80650166031c7988f3d1eb603cc7a7824d0f361ed417d8495015201c477540f380ea0bec4e5905f01e60fec1ee813308ae3a9447d8d7f08ca1cc434c820281e72b1c72787711afd02ce079846101660d2c03240b38166006c07987551e6d03ce00d80b31e5e13ec00d85e51aee10ac50a40b3813e02cc03280c78cda021a059c0b31e7623e44d140b393fa3d5427d82fb085a03bc03880e480cb02cc01e80651eb200f400d8f3100623cf40a480c706ea2002032c01b00ca0b2404f8f2e80cb24a4059805d013e0192072c97911fd03860338455055e0a041eb809d0c6a169c1b782ea816700f405940c7888635fa059c031016319cc821403d807a02c4337802f20860082058c03d005e006c796802f016102a61a1840906fa02a480640b19e720bec06f897d018d00f601e861b006200f4057c64d012f1114072408b8cde410a01ec08b003602bc01e8f2f05f6025c17d891912fa1b6424d40979c9a045c3da897d0ee235f201ec461015e006c058808701c202cc07d8071007a391c6bb803b13e600444e08ffd1d3a025c34c833907ca33f201ec0af006202c4017803c816700c4057801b016200bc077824d0f6a00f44c18096815f006c01890471e763cac01880b108c2021c2fd80e11e8639246bc8667002218fc74f837b00e22b8467f80d7015e01fe143826712e601fc3f640af88c202bc39584f9046e1f4c1c58620816313ac28b40aba08e3cda04bc46107520b3474e803b01f21662045c671010d00f620d8667011610dc1b9862f04fe00f2045c57d122e1f841fd8fcf05fd021e821803080b73a940178ea080ab00c40104043821e3a9a01ec2eb0bba17a4245815e804b17140f6401b807a016c05580431bc2006c0dd8f3b08c21cec21b826d00622024072401b80b600f479e80870036009474f8de1008600c404580971e76015436b8a391dc9025e01e805b1e7a021c00d8cff0116002c6bc804307b202c404b408b808600f402d8f3d010e009474f84fd1bc202cc28e8f3a810f010c01e805b1bc200c419381891e762b74077405b8116016c04384da80b7021c01e805b000600946df804300620a74188826680b7022c01e808702da379c043803d1972010c055803100b6350407988fd1bda1ed40b0416d807a021c0558de5008600c40c4871d01dd02ae055803d00860c9c01840878116021a08dc3351b09045e2c58f52810f021c021803d023600c2043c08701e7010c01e826c813f118404f405588c213f402a86a8810f03cc01e83c5008624a404340f3810e045c47c8043007a18447a740b1808600f4018844700d2110447b856101e5021e2548086813f13ec34481a6810f00f4043816d1a0a35fc0218461083600f401883d9013e0a1c4b987ed0b9a02c20b6cad9008502c60d2848a810f00f404388df1eaa3d3c6be8d0311fa035c3da80430e52116401e8031046205fc0b08003004a0adc751826913c62f0404080ef0a8a02c20b0c043007a00c40c4869701de0bd44e7415388f6112208bca150085021e021803d00620c2446f8f4f00cb35f472686331ea5012e16d8302807b022c02584db007a019407d804b001e)) (q (ReplayFast.packedGroup 6 0x5a60be8173080a05a455284c9032207e40548d23080a05a411c81730c0613240be8aa5032207e4054815f005e3e8416181ef1d8907e669a81f590463e6a0c8c1fd03f105f6264840502d2057c66d82390ca639ba0b9c40502d20644264840502d2057c0178173047205f47e481f505863b820fac1fb1f8a10140178fc90c0607be25b83d110f105f620285ff02d105ce2028169099217fc69e415f802a057a0b4c0a503860cdc01e415f80b20ab20adc0a5156a29b43da817b03e9033615182df02b6033423f811d0afe005c4a3415b82e611fc08e82a30be61b6c315865c828f3abc5528147039a3ac20a3c4c919c200bc7598307001a389a09fc627086504560c0822281973fe41cf403f8402012c06581151ec600fc01784c91eca342c09f8ead028e003c0b4413f8402012c08a80cb007e13246858f671ec604fc0a3cf6b0bfe0e047b4413f801e00bc7b289ed1bde17fc1098f68807f080402580cb022a3d8c7b38f6108be00fc756813f0bfe3da415588ad1de61d4c7b2413f8402012c2818f6b12da25342ff8f651de63da407d8704807f080402581151ec2032c7b18f6708be08040258e57002a051c09f8f6509f61d4c28e8ef3007e37ba0a3c20100963dac4b68f650bfe03147b4413f88be03e41ad4115819608040258115005e13240548f771a1e3de400785ff1ef60e043018405117e3df44bd8e5b0aca3ac425b88790a2204fc10888b8827f115c6c58e5b1efa3ddc6f98abf017e02b42bd817d006504562ff80cb0402012c08a8f711eda080472c801505ae04fc7b781471be2057c0ad8eaf0e7a0bf431b415b9ede39640ad8f6c82bf3dbc7b98f6d1eea08ac15584dd01de2b8c2a88afc82b70b5c100815b0f6a1fd42ce83390475056e2a7815a828f3dcc7b88f6d08c61e247ba822b05561374077877707e2343209fcf7304be04fc4e08eae827f19bc27580f909ae05ac283844d079e103c30683b30dea18ba08ac0cb0402012c08a8e5f002a0b5c09f89a90e8d04fe16b80150bfe3e147bc813f1efe13ec28e8df700da1cc43da82cd0672099c0af86511df605bc7c3413f81f22d1c279813e822b17fc06582010096045472d8f7b05ae051c75882fd06620b2c1fd87b512f61dc46c541479cb60b5c00a80c51eee13ec0a387b5059a0ce44b18df302be00cc571816f1ef9051e7bb84fb20be409c2d585ef098237cc26e89510dda27aa08ac2010096032c2ff8115028e07bc39e86930f6a20d411782cb059e0b1c16b83390abe398a117c45f05fa0cbc4b6875304923ae20f7c2010bfe14f40a3c03b03de3ada08ac45f0402012c06585ff046a08fc11781151f0225b43a98f89007e03ba08ac2010bfe08fc117845f028e1ed403780f701de1d4c3f38e5d022a3e0a096c4dd025908be1178df8847f1adc1188e5c845f117c1178df505561bca11ac0f900de08d211dc15f01dd08d607c85ff0402012c11a87051bf108d607c85ff0402012c2cc82339cc208c600a8610845f37ec4b68df484573dcc4a88f74819707ec0658201009601d47b081f114be3d92065c1fb0176080402581f101963dfa0f8c0750eb20da430d864d03e209f2065c0750402012c04d80bb019617fc222875906d236347c085d91a22040411584911bea0e4c18e8f83095e117406b86fd158a222a116c201002a11da065c20105ae00ec3268e5c81770cec46f409b920e28b422586b511f6167c04d80cb01d602ea115c61b15b6363472e8ef905ae17fc096895d1f0108962ff8f7283f30da41e081f8842722e4202821189de23c20e1c0a5038507fe0598d1883db1b4c02c8015062e02cc73c41eb8cce180429985c90a2507a605280ee83cb140c196894b05ee1e641fd845713a1058e154839702c506b60528ea31c4a3aac0f28cde8353092c49f419986021cc40cc8174823706b408d40f188fe03c2052c20b014904be1dd80d2814b0294097826f1ccd04be09781e8830f09ec0c38a2f00da098c14983bb06e2183c0d441e984f607ac05281e91cca0fbc2ae87ab057639a471c806d0aa22b5c6d840a5825e02920cbc339145d02964dc80a4830f0b940f640a583d202940cb8f8b1b360fbc4f887ab0aba0b440198fa90c3e061c7d74197814a07a413d83ef0aba07ac6cb86291f2902960f480a5042209ec4f882bb0f562994173806d04de07fc6ca8f011bfa1544497905d032e3e3a108c0a50a0a18a415d806d0f5635b456e8d44814b09bc0f480a504223e32052c1e9042600441f789f105761eac2ae82d100da3c14700812d0ee60292109cd9904230fbc2ae40c3805e030a0bec1c902f9082e03a81cc8407004446d41ff899a00442648d9483d309ec4f8899314ca0bb452783771561074621b80fe811f09ec4f8899314ca09841768377149e192c3184019918207442ec801901f2023a0eac1d503d233520f6c251042101ce0fd8072836b001c0e64073839a01cc04b84450bc604041eb84f1078606d20f4c1d5002232ca061c603112610140618815123613c454488ef119a29220f2c00d0e6a089c3f485ca83c7137c152886c83bf0ce4090409189e619e2030c25303a22ba420b85d90f6e0244030410585f213f408241d799ca33c43768cbc83ab00340058d58835725cc0c6848a80af150c466805703550736222830a838f1a741f341c585163af2067c2970482) (q (ReplayFast.packedGroup 6 0x32a056c02f0c36031401481b90232354404a8e37039602b4666806108ee18fa0a2cbf50bed031606281450d7a246433784eb02d614a412f41918dfa3e3a0b5c66f09d600bc07d816b09ae16fc3de851a828b0a6c0a2417587fe012a0a2c14502ea19340194175828a22b40178f750cde14f48218f8682bf396416b8f60828b00bc052814500b2411c02a4145805e05147c9802f014a05147a68e7909d61edc4118d2c828b05d40a284eb0f6e336c0af8a351a4505d60a280a509d61edc6844145828a00b4275815f0c9a20241ea843707f616c427984d30a8a3fec0fa8e80828b19bc82181c2827726e46c641078e520ef458f87d904f6085c1c382d10066083419c83a515ce201403486eb1edd027e02c8080810717fc0a640818bfe005a00fc5d9088a00ca00bc0531ee6132468a8017001a398200bc01f00a63dcc0178f81007e3cd40a280330992345400b80691f0a118c0414053803e00fc0298f34803f020479a801f1f0200bc7b981450066005c11980688103007c7c0802f1ee6014e0a28033002e01a44dc8d910bee04ec1de401f828a00cc300801f01020ef40298f73013e3bf45568f890a9e0d54386409f828a00cc1aa898a81070514019801700d21e0c50287891dfa3e241a8890515560a1c0418d908103007c0298f730992345400589b91b21014e0a28033002e027c034401f9ed20514019801700d23cd4054809f1ee5005e0a28033032e36440c88f731cc2004400b81f71f09005e0298efd032e364400b8eb700da007c73081a300220b7c2f982a3067209a40404017820e005c16f410780da00fc15d8f34802f0a8c0c88f73032e36440368f69020e345400b8e6100220bf40ba41078672065c6c88f6911fa041a029c145006606447b981cd1f021bb475b86d11f0a0b7c1a880531f1107360cb8d91126a34547b488fd0f6a073416f85f305460ce403588d11d6d073601f87ab1e6906764908fdc832f26e479a889d007d06463018023100600bc7c0803f1e6a39840a2803303223bf44c585510b5e26e46c8819720610646401802f007e3cd413d85fd03e619ca0c3c06d057505160ce811103223cd40c381451f0106760c38f80832300fc0c38f81208e04420c3c0750eb2429c0fd84570a8a41047b9413b80223982096c02f03e101462ff8064806704b40198f7700a219bc4cd4051808a3cbc821803e80670114797899b02760144019413b8322343c0ce8d8b030e3df47b1861f1cb501460228f2f007e06440ce813b00a205dc7b64051948e01c4333805115fe1ae412b83b10c5904b679780459372362c54d8d0f05761eac54c89f100da00cc11b82d100d201141fd83d5025a396a0cec19d1eee1c0c26e897b07f60fe42658f6c833b13ac3814191882e1edc54d8f2f0bfe3dec01f8117a0861a2c4664109822e0bf427e83bf0e8e04243a54187932a3de400583811eda13ec4b180690322061c84d41958a3243d2012c19d004a06520dcc1b91eda118c7b841b988d211847bc41ab807e05360188f2c812f02943e78d1080e709ec2d44069805201a41088df500e637ec4ca8951070213746f8839d037101ce0348df3042237d40638daf00e632ec00680691be608446fa87f71be101a61088df5039a01a46a180731976002c50a8aa51be101ce26485d9012e053422280731be505364ca80298052000a04bcdfb042237d417480b31be501ce6f882111bea1adc6fb4029805232ec2ff822a805308446fa8daf00521d846f840299bde00a46d782db042237d451083b71b8100a61088df509be36ba00dc50305fa0532001c003014a37e41228cc5003600346dd401b800602946fc8247042a0b4445d8dcb13823812001c0731c3a00a4707803d1b760054001801b0f6e105c27381f7101a387a00dc03d003637e466284c3050e00a4707803d1b760054001841b0bc607dc0d58e1e80e7006c6fc803d1b76005400183bd0fd21fe402c85d11c4500a6001803d003637e402c8e23005e031c70e40039c2e000c70e802f03fa025c0f8400380e6388c0fc8df9003608d46e583ff048e000c01482151c1e38141688a5d05fa1d0a11ac1f91bf222ec00d40738d7a12d4039422f848e2a62108c22f007a17b4108422f842217fc3268df8842308bc6fc82111b9e17fc3d5803c845f19bc1088dcf01f637cc0178df102d62d1c2a284f31fd2410c6fb42119bde37cc6d781fd1bf615541a1905d081a0842115ca9b007907f63a681f90ce200bc6f881fd000e03e46e08def045615cc58a843508ae08d424885cd045d08d622b887f0ae600bc0fc8df10ce2193c117ca1b0dcd08ae82381f91be637dc0fc8daf005e37c40fb80150022084601e89b91a8507f60fc81fd1bf226546fb802f1be213ac29e886f1be507f60fc802f1be219c48218daf0c360e742ff803d1372350c0a580110c7e37020fcc0a500b200f20e4cf77014a01647a740938756410a035c06b01260b04393409381262a8439341578c2e3e52064c50302ad02363f6839902e50206000808d0e92072404080d501910176052805c83df043c7994191807e3cba0c6c3f70f5d05f63db8417119a14ec40640db814a0be401e83cd0595036602c80a50062036c01e4087810e029402c803d01b60152043c0a500b2043c0528059007a200c0528059007a01b404384c901b2126a0b9c18d10b9) (ReplayFast.packedGroup 6 0x17c03181b50285018e100804b018a020402f80c50562008406285ff02fa0d9c0f2405f818a00bc414405b80b6005445f8f8d00be3e7432a81f71f29017e45f8f8d0402012c7b2802100be08140f2405f80420464100804b1eca22fc7c68667061a1464180850303ca2a1c11b809280b70b5c00a89c10041010e00284170f6e018c02f403585ae00544cc8021808603e432a805b0042010c07c8099016a02947a38035008603dc05280ef01f200847a7803d1c9e001400380d905be17cc5bf833906da41741a98d7f075e058c0f0812f01d6115c1e28782816b0264010809d008603e445a8f6500ca041c008813a8133027402180f7040203bc04c80330042027445a8015008603e47b2805b1ede07dc3968f7f1ffa05bc0798f828133008402180f701f20804077805b00b210e47c688d911ea1f7400a81f70e521e0c4728f9d20ee115c4598e0080b70edc02140539f2a0b5c73d402180860edc02d809d024a00cc0218021013203dc0038897045a1b4a010c0070576016c04e8125006602d404c8021008603dc0038e47007a00c40bd82a305be1ed452183391ffe014c4ca875306a6115c0f084b0817f2c8c0b2854107a902d602d8099013a395c79580bf00660e1c1b080b504d210dc1018d86817f016c04e8e57013202fc006815a817f1b4c04c405b8132008402180f9014a016c01e8031019a02fc79d86d307e204da05fc0e50041016e0528099008603dc0038059027202fc2a886d30412016c08940bf8272008404c804301ee001c44b854900b2029405f81490c2e3a0209cc0990042010c07c815f027219547334139802a016407c86550271057e04c804301ee001c369889704d5026604c809d000e057c15d8a1e82bf010c07c82010caa06dc021415b87e2342a04cc0a5008603dc07c8098824b010c05fc0f90ca9008602180f90042195402180f7013a07a477a4021808603e432a8020813f00f406680548043027402180f701f2001c1f780211e8a00cc7c58e7100b20b5c2ac8faf0b3a0d0c3da85272062225c6cd402180420fbc2a8809f03da00f479c805505be0ce40ad409f813a3cb47b0815f007e37c444a81bc80430fbc010809f013a00cc7c58e7100b2005405f8fae813f02740e981ed1cb1016e1a181bc808b08040254043808a05d402280050086201475d4043814a016c021809f089e00542e1409f800e2f640c08222808b011402d83ef006200fc04f8ec103b638a2022c04500b60fbc018803f013e049407081a1002a17fc0fb8edc834338c42e181f6824b0314092805b07de00c401f809f1db2073c0fb412580b60fbc018803f01cb001c072409f836a001c75e85ff1daa03140728ed0808b052c0da809f008a012c29c4045836a02943a68044813f0684092805b0062012c04f41a180b6001405289b915360ffc13a81f71d69052e01d80fc824b00ec06280fc80b706d402d8125007607e40d0814b03ae012c07781ad0a71052e12c814a83af068402d812503f200ec0da800507fe011474881ad9b822b7475941a180b604940fc8175800a05d40a3412580b606d400283ef009600f40eb80c5034204940d684391d8a3aec063811a824b06d402d83ef0096075c06281a1007a07ac0ef8dc3024a37220f5c1d7018a06d402d83ef0096068407e816711c2049476841df8bee0ef400a82091c520cfc71741a1828e3ac475c81a11b81075e02d83ef007a012c040805b07de00f421c805b07de257c01e41ad900a3b1a0d0c7551d65016e00382bb0342012c0a381df01fa00ec02d81d710063aea02dc1b51d42016c26481ac83af0684025814703be0284002880501fa00ec0b381b51d8e3b24715851f0166208c0eb41df896a00bc0628acf00b5068600381a10303060444b41a1809606846b18d650872359a0d0c04b03423a740098a1503963aca0d0c1b503423af474f8e2904d6016450a87291d8a0b7c446907703bd068617d8125087238947528011018a1c4c3a3412585f613ec4dd879b106a087c3578237061d046e75f802f1d75044e44b811a81ab1954019409d824a012a04cc65501dd010604c809d01aa068402088af0225078e01783491ec901ce333807280c326e4796897b08aa078c030808083c73dd40f581e313723cb40078f6f114600cc38184dd044d07ae4dc81cb1e59078e5ec8d0c839b1b4c01941cb818a02020e1c0171372065e2ff8f2c8307031400b89bf05b63d820b5c065005e3cb204ac687008f17fc0068001041e1ff424689c11e5609ec023403b8076025401f803b012a1eac02580f3932a020201dc09500761eac0258f2d00ae07ba04ac03b012a1eac56d805902d6060c02a80f303cd060e43981f882d701647a2823d00af2654267403b807607e43d583d900b221cc02a403b8f56012c01d82b9002d00ee2ff87ab009602541ec8f2b007a01940a6899503d605f400b803b1c8e015c67e81e30bb63a720a5c1f9005200ca056c0ad0a15018684d860d14b500a606280170ce200bc82180290bfe01544dc814b00c2389a014c671208603140148017005e17fc2fb8055077a2a6c4dc80ad801a00446554061805e186c06280290372012408c80330ce2018472f8d8f012a004477d828516d20d6c0d181831309018630d8033015a07dc0088061001a32aa030c61b00660314014811900c217640878437002a)))) (q (q (ReplayFast.packedGroup 6 0x20c2f982a301660a0432d80cf0cbd02ce051801905be0a8c24380ab95021fb2051d0470031022e00c8083011617cc00b85ff04f605f467e4083803201e4338866f002e17fc039803c80f3410c00cc019005e020c0c38a9b1372082c01980690bee02b41de4005800a01e204bc005012d0096002802480df001403740a1800a22da04fc0050b0502760028fea813300141c7407d800a3f7203dc0050d31016e00288b0809f001403e4045800a0372004c005001100a60348029137201144dc84fb1a22363400581071ec9011601d88d50c763f641da81550aa234440058d8c808706e41ce403980ce225a01bc1bf078900d618b80ec804300ec571401f90aa028401e401b80960a9a00cc0c5002d001e00f8f83003600cc00c8d17000e3bfc010825b0da500864dc850f0da5007e00c801f04b600bc7ba801b00660ef43f480c5002e17fc79b80ff00e610dc4748f86803f0314070401b8036047c7c1401b80ea001c25a801f003600d200fd035088e152c09f401b8032345c03a8d9304b6179a00cc01f000a037403484c91eea176421b857d0fd2006c7c18e63077a004400a8d9300323cda00dc00707e23bfa003c00500e2006c7c18021006600dc7ba80071fba176403484370145001e00d8f83000e00dc7ba825b142900de01080330f563cdc0548f6a8043008401ac1fb1ee9008600d8f8300e2297a00dc0c5002e1eac2ff8f36800f2f6408a4005808a02740218035096a035402d80350166001400d8043013a001c15d8cfc800b0274021805b006a12d40108039013a010c00288051cb20274021807b002e016c01b8035096a0084006815109be013c3ae87ef0316035203dc005100a010c04e8037006a12d4010811900f600b404c8887017e027c72c8151061a1cf40ca409f806a12d4010807b00b6010c04e803989fa00e452580d48133016c00d8005100a010c04e803500423cb40a68039013101ee02d801b000a2014021809d004204641f78f2d029a00f467e8099082e1fe449c8a511c8d016e04e804300b6008401a8005100a3dd4084803680b702740218e62803701ec021809d006a008401b805b013e2acc26e87b71a2e0f541fd801b1cc5027e04e804300f6016c01b8035004200e468b87b709ba0e547314099804200d427e8043013a001c5598a4b09821374019854507ae1ef40a9843480f7008401a805b09fa010c04e84b50caa00cc2978069008600d425a8021023200fc15182df02e60d3407e405b800a2014021809d006a12d40108f750caa01840198d890a9e004c5984045806a12d401081190295010e01b803501560084022867d000a201417c84b500b6016425c801505ae1c6c3da82370472138481380431a5a195452a8d2480b700dc01a80ab0042011433e8005100a029425a807b1a02105c02d407b814a00144028055006e00d40558021008a19f417c8151001a1f447a589951e9a26bc01b802105f2029401a84b50c32434c3f88a4b013e3d12022c0ab006a12d4010811901fa00dc17c80a5008a13f404c80e307be40f43ea858920c63ff409186dd024e0b2c167838306361a1c102835700f62ed44d64045806a12d40108005100a00dc0528e4b0caa011420b8cd1062e1142055c035096a0fec02dc655008b00d425a8021023203f41ea84dd01320014402803705f202940228e711e8a12e400a82d70f6a28442708d251312010a022c005100a011402d4099806e008417c8035000a13f455987070fe21fe422b90d31f9e174c094822104e6036a02dc3d3086e0f5426e80350042029401b8005000e071c02d875b15661c1c29287f108ae08248698fcf030a00f202dc0a51c96016473c404587a610dc1ea84dd000a201401b802105f2029401a8119038e011402d8747002a03b408680d10079016e01b82d701be01544ca8f4c808b00dc01a8021020a149201bc037006a00841f781370a4a00d40108005100a027401b83ef1ec23ce468c82390586399201bc005100a0fbc04e8035036a00dc7b08f391f1601640598f92806f0fbc01a84b50042046407e8037007a00c415182df10e6023201bc03500422f641358524806b00dc02280a500b603ec017802102320014003803500aa00f479c8e4905460b7c0cc8137002206746bc403580b600dc01a80c514dd00de02280a500b600bc04c8055007a02ac01b811c81570114052805b01f603bc04c803d005e015401082f9000a001c16f85f305460ce41b680ab0d7a0d4c1cb80d308ae10241d48f448157026402280a500b600bc02a803d05be0ce401082f9000e06cc16781c120be1ebc11b87c701320114052805b005e015401082f9208e18040a78f4c813310e40224047840e202a022c09d008a011c1f78e46808f026402d804501f600bc02380cd00aa33f4055803d1dc6008408c834301ca00cc078811d0a5a35da072c343007a0c942aa845720ba35dc1518ff281b32a6c4dc80ac819b2a6c50740b5953633b2023c09900b6031400b82db018a005c02380208133011404e83ef1e55011602281cb00b5024e7a380a51edd016e1f780931e7a016c73440938132024c1f78021023203f421c889e8133016c01083ef01260be40f3805f059e1ebc7e787c7049d024e1f7809d1cba016c0324063843604ca02fc895007900d602d805f006a0314100804b0101017e02d8015018a) (q (ReplayFast.packedGroup 6 0x31401788290045004e00980010046007c0178029133200ac1de85ff0fb203147c8883f1f4500ae0008013033500a6009800100460ed41028fcf0659004e01180150026000402c80c50bfe03846ae40238002029401e8023004200c2011c02f0002029401e8023113a0152011c001014a00bc79c803d00aa392c08682df0672031439b8f4a803f007c000805d015e004400fc0c5003e2bcc0008439003f007c00080a5006200f4010c2df054601e200fc001014a00bc08f8f450bfe03147d64019805e064c7ce4017888a04c2008c12d0202237a007c4390001002e0058075001e297c00582e90016000410c809b014a05640088e6519a2000405284a912d500460fd800b800202940ac800f001639f40088e710992334c2b8896b1ccd004600080591d021bf405284fb0cca36d4036807d19a615c411c8617087e03bc3768e2c801f002c0038e7b000202940ac80471cd1002e0038001014a05640058e83001e000402c8e871ce6117c09e8e2f1cd203a43f38db70dda38fa007c28f1cd1002e00080a502b217fc005800f0022000405281590152002c007854f12da12741038db300da126a008c54f1cda25b4519849d1cca38a41098db0801f000420d8059014a05a473c845f09f61d4c1f080ef0fb201c44bc8e6e801700040528159001639d40548e6a80170004052815900b23a2c20d87551b7201b403e8cd7001e08e438e81a501de1bb47184007800202940ac80c5075a0314000802f014a056400380450bb210dc09680590bfe3a3473b8e7f000615f418a8522800f001c062802f000202940ac80590bfe044466c8e771aba39fc11c845f0ed6000c17b806f1c65001e0628001014a056402c80e080030004117804b0003008c00083d90356004400589950042001a008c0230022002c00083d9041600cc00b806908c206ac026802a802f008c00b801100020f64105803300323cac0a6887305be001c01283390a9e007a00cc017002200041ec8019041600cc014803f0c0221cc16f82a3000e0ce42a7802d19c2003c39e8228805b153c27e817e8053005c01f802583ba0a8c48381ae80471eac00bc0110002082c0198029137200946b580171df6008c71b814500d10096012801104160732012c0291372004400083d9041600cc00b80ad008a01a40218024802f002c00b802b932a001a00bc017005226e40568021802200041058021006500a60088001041600cc0c480ee804301143aa8068803f29b474e40178022082c0d880328023006400b801f0276004472e401f802e006403280151cb9005e00b806d0041005e00c8f6500120aec00b801f00de0086034800104161844019401f80020f6400c802b0e6206ac3da82df06720cbc167401780020064105803300f601f4759806908c218fa005c01700160064028801f1536008200fc00b0032007c3d58ef8803f059c00c800b041600047bf89b91b1a00cc22f83d90576178c54d806d06ca344403480490052035c4f581351141002e00f800107b202040a68187003e082c00083d9008601a4019800b004b28fc3f290230d122502005c0010016007c1ec8081029a02d402b8e368047000410580330da201bc748401f8016020400f803d1dc60b7c2f98339041600cc2a882811aee4174723401f803e00b4010c001041600cc13d81a70be600a200fc00b041600cc06c86d30169002e00f80810f56082c019807700020f640a6803d013e21cc15185f319fa001c035800b0a9e2f0474e401f81021eac01d80e11aed00060108041004e051c010804100460074000801f0446013c01080410002007c0408041041600cc0108025077a1fe4000801f007e265452a8006809f003c0098caa808300941058001008203bc0198141004101060388008804b0004010820b03c600ca000c0210992008444980690002006410580331372009472e80ad125e38dc034820b0066118c31c878900c22c2a012c0210002006472e80211372000410580331cbe02b401286d31c6d00064dc8001112601a402780410f56015a030c5450132001a020c20b11261324034804f0066010403080110196344a030c0891955015e1058033001a0ef43f48041073e138c77d4001803200046c68011041600cc0278f7f112601a41de87e9073e010621b80e68003013c00c8f7f041600cc0338279012e0274004800d00d2009c0008eb3041e032c21b8040809f013c40180190c0226e42508d1103aa015c00381d100d200644dc8d8d041600cc12e80851df209a403881bb1111013e1058033018e001c4ca80c2804b26e41058033100601c40dd800902c22e3401383af018e00941a880068043082c01980191ede013c77a85511cb201846c4807320ba0ce401080070c3e3d82027ce59041600cc00c8f6f00e21eac01d8f2d000e3d8401f854f0106109c22b840d0672013c46940839cb2018407a8d8880e7005c039820b006600647b780170386362477a85511cb208942c3835f1e5901ce3d58196803300bc00c80c500e6070c6c44073803200bc039800b0026343454d8f2c80e700bc00c80c5002e020c33883bd0fd2072c796807300d201b403e806f1a1a39640a38095030501ce00c802f041600cc0398f7103a20e7a039c0c500e5020e0628017003212d42fe808f0bfe05aa03cc60110fe023200cc08b005a006405180790bf6) (ReplayFast.packedGroup 5 0x8e400d8e0100b201c41ec81fb003e009c0508d9901ae04ac22b80050e560a1c14682670156006200fc0031cd200040528f3d002a1a9c08d401b800600040528f3d00b23e84003809f1a3a08e42ff8f9f00360f644018f9d0dfa188c0ec848308e613cc1e0843f003e046a00dc0030002029479e809f1a3a08e4734801303521bb475f400d801e000c00082fb0016029401e81e71c9e3bac03182df013e004c19c8d05059e1ebc869893f004a3a92005c001014a002c00d8207007a008c022806f001a030466f401b8002029409b802917b209aa005c0bb000200840148059005a002c017801303d200c4015801b04720b0c3768ec112da3b12018c01309f6002c0008f9b1f2e19946ff801b0dda0712017c02d004200a401885ff001600040cf8f9904720574202860305863af4013801f0aae21e425b84ef0d16171c1788242805b00840148001005a00c4733819f047217fc1618f991d7a009c202855705c200ba018c00100b2031c0b48000805f045c4788318805b05dc009402b89f6000402c851d02e2381a014c001014a00f40878ee5000e3cfc79d860110e6200c16f82a31e86004c19c854f009a13ec0b64021801e0004052810f0042042c02a40218002029401e806d05f60082011c001014a00f40118e4d0016021c40182df1caa004c19c8a92804700040fd89fd002500864bc860110060a8c3ec8837002613ec388401f8f6e009c2028557025623c43c580050796123a009c0230002008400589dd0006008400080230016004402c801f014a3e4c7c78f8b0a9e0644519849d1d7637f402d806d00fa365400986ed053e03bc09a887506c6068c4f44023800200840148e65002a008c02c8f93003e005c7c581ff12ea08e43cd878915de0872014c0010872008200bc075002e1d6422286951279008e00180010042016405840218002029401e806d00fa00d424d8f38803f000c0008219012639cc00a8a351f19006e001801b00da01f468e401b800e01b400d807d1a35006e036801b003e01f40528cff00b2348a00fc4fb00da153c026896d08ae01f468f84c10c020b7c151865f0fe60ce4424401b80da01f468c40078202000e00080030872008a001c01f000600ac0148023018a08c47364003800e00ac0628002802701b41318267148601ac05b81ae800f01bc003806d0056004c0118001018a01f4719882319d1001e00d8021000d006e00080a5003e106c01680ef00da00ac01480130046016401080c500fa3b0c7d38fa303ba016c0d7801b0dfa0a1c048402d8046005401580010052016400f83bd0fd200840628fa707d63e8a015c5ff004500a600080230872))) (q (ReplayFast.packedGroup 4 0x4a001c00b00020164001800d001200ac009400980160024000400d801a004c00583bd0ff21f6400780750205003e002800b001a004c000805902f10036000800300b2001400581fb033e27e46ff8641045210147cb84f30cae063a001c003000a002c1de87f900020164003800d1f36029c27981d902ae004a006c0050016281422b800100b2001c4fc800d0c46004a006c6c10017000c0028001014a002c007800d1e7a39a46cc8059002227ec00a8e0100da01f468e873120ba1e6c19c8267050e223a00ac003001a00447ca8001014a3cf4005800500b227ec7d0800f11ca0ef405e80128023000c0068001014a3cf400885ff002e3e7a006c0030002002c007800502ce003402e807503f6004c2228759027e115c2a58be511e1003e0018001014a119c01b804500790036001800b000a0004052800d010e1cb4249800f1c9e079c6bf8f5b00be0482006c0030002001405282191e9e07247df80530e45002e00281670071002605c8168800b000c00080a5001600347828e691e7a01c400a801b1c02001425180091d7e00740648012800b000c00d8001014a3cf42ff8f9f000a004c00c8f95002e004200cc0031a3a380400c82231b31006600184610002029479e823900b201c43b580d71f3a01fc3954005800600040528f3d1a3a) (q (ReplayFast.packedGroup 1 0x1e00080a5000a224c01e4005800210e4001c003057e000c00080a5007a01b403e81368007002c0028001014a000c01e8007021e3cec79f88030e3a) (ReplayFast.packedGroup 0 0x40528005007a002c00180070026015430082df06720bec27d818d1569)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36850 : (runProg 6 (evenMask 217) (s36850,get4 s36850 0) p36850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h59 h66 h74 h85 h89 h98 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u118 (R u113 (R u85 Z2714 85) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36850 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3715,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z883,Z5231,Z883,Z883⟩,⟨(R u98 Z1845 98),(R Z6308 u89 89),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z7121 u89 89),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨(R Z268 u5 5),Z4818,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5585,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z2020,Z6598,Z2020,Z2020⟩,⟨Z2962,(R Z7271 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z471,Z4966,Z471,Z471⟩,⟨(R u59 Z1380 59),Z5828,(R u59 Z1380 59),(R u59 Z1380 59)⟩,⟨(R u59 Z2208 59),Z6797,(R u59 Z2208 59),(R u59 Z2208 59)⟩,⟨Z3226,(R Z7435 u89 89),Z3226,Z3226⟩⟩,⟨⟨Z650,Z5062,Z650,Z650⟩,⟨(R u32 Z1573 32),Z6100,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2345,Z6955,Z2345,Z2345⟩,⟨Z3451,Z7615,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5266,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6365,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7169,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z300,Z4878,Z300,Z300⟩,⟨(R u85 Z1189 85),Z5661,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u112 Z2058 112),Z6706,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2998 u114 114),Z7311,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z531,Z4984,Z531,Z531⟩,⟨(R u32 Z1431 32),Z5868,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2243 48),(R Z6836 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7471,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z671,Z5097,Z671,Z671⟩,⟨(R u96 Z1606 96),Z6156,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2378 112),Z7006,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3528,(R Z7717 u89 89),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3862,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1016,Z5353,Z1016,Z1016⟩,⟨Z1954,(R Z6408 u89 89),Z1954,Z1954⟩,⟨Z2807,(R Z7198 u74 74),Z2807,Z2807⟩⟩,⟨⟨Z343,Z4922,Z343,Z343⟩,⟨(R u96 Z1241 96),Z5697,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6741,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3109,(R Z7349 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z556,Z5002,Z556,Z556⟩,⟨Z1479,Z5980,Z1479,Z1479⟩,⟨(R u112 Z2286 112),Z6887,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3339,(R Z7519 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R Z719 u74 74),Z5134,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1653 96),(R Z6200 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2429 112),Z7055,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3613,Z7812,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4733,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5483,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1990,(R Z6506 u89 89),Z1990,Z1990⟩,⟨Z2840,(R Z7224 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z366,Z4939,Z366,Z366⟩,⟨Z1330,Z5741,Z1330,Z1330⟩,⟨(R Z2158 u34 34),Z6766,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R Z3153 u117 117),Z7396,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z614 u74 74),Z5030,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1531 32),Z6040,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2329,Z6917,Z2329,Z2329⟩,⟨Z3418,(R Z7579 u89 89),Z3418,Z3418⟩⟩,⟨⟨Z767,Z5178,Z767,Z767⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6260,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),(R Z7084 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3759,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u50 Z903 50),Z5240,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u116 Z1850 116),Z6320,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2614 113),Z7137,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z276,Z4831,Z276,Z276⟩,⟨Z1154,Z5597,Z1154,Z1154⟩,⟨Z2024,Z6616,Z2024,Z2024⟩,⟨Z2973,(R Z7287 u74 74),Z2973,Z2973⟩⟩,⟨⟨Z475,Z4970,Z475,Z475⟩,⟨(R (R Z1408 u89 89) u123 123),Z5834,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨Z2224,Z6805,Z2224,Z2224⟩,⟨(R Z3259 u123 123),(R Z7441 u89 89),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z654,Z5067,Z654,Z654⟩,⟨(R u32 Z1578 32),Z6108,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2349 48),Z6962,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3456,Z7631,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z972,Z5288,Z972,Z972⟩,⟨Z1899,Z6370,Z1899,Z1899⟩,⟨(R u118 Z2775 118),(R (R Z7177 u74 74) u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z320,Z4903,Z320,Z320⟩,⟨Z1194,Z5675,Z1194,Z1194⟩,⟨(R u112 Z2067 112),Z6717,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u59 Z3018 59),Z7317,(R u59 Z3018 59),(R u59 Z3018 59)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4989,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5895,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2255 48),Z6852,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3321,Z7487,Z3321,Z3321⟩⟩,⟨⟨Z679,Z5115,Z679,Z679⟩,⟨(R u32 Z1636 32),Z6168,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2388 112),(R Z7037 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3536,Z7769,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z173,Z3869,Z173,Z173⟩,⟨(R u116 Z1022 116),Z5375,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u118 Z1958 118),Z6420,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7204 u74 74) u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z347,Z4926,Z347,Z347⟩,⟨(R (R Z1276 u17 17) u57 57),Z5704,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2115,(R Z6749 u74 74),Z2115,Z2115⟩,⟨(R (R Z3127 u53 53) u57 57),Z7363,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z562,Z5009,Z562,Z562⟩,⟨(R u85 Z1500 85),Z5998,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2305,Z6898,Z2305,Z2305⟩,⟨Z3372,Z7535,Z3372,Z3372⟩⟩,⟨⟨Z724,Z5139,Z724,Z724⟩,⟨(R u96 Z1657 96),(R Z6220 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2433 112),Z7061,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3617,Z7831,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4755,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1095,Z5526,Z1095,Z1095⟩,⟨Z1996,(R Z6522 u89 89),Z1996,Z1996⟩,⟨(R u116 Z2872 116),(R (R Z7241 u74 74) u89 89),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z379,Z4943,Z379,Z379⟩,⟨(R (R Z1354 u74 74) u89 89),Z5745,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u98 Z2167 98),Z6776,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3158,Z7403,Z3158,Z3158⟩⟩,⟨⟨Z621,Z5035,Z621,Z621⟩,⟨(R u32 Z1535 32),Z6052,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2333,Z6932,Z2333,Z2333⟩,⟨Z3428,(R Z7585 u89 89),Z3428,Z3428⟩⟩,⟨⟨Z773,Z5186,Z773,Z773⟩,⟨Z1800,Z6268,Z1800,Z1800⟩,⟨(R u112 Z2478 112),Z7091,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z931 u81 81) u114 114),Z5250,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u98 Z1857 98),Z6336,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u116 Z2662 116),Z7144,(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z289,Z4843,Z289,Z289⟩,⟨(R u85 Z1175 85),Z5626,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2028,Z6640,Z2028,Z2028⟩,⟨Z2984,Z7294,Z2984,Z2984⟩⟩,⟨⟨Z479,Z4974,Z479,Z479⟩,⟨(R (R Z1412 u89 89) u123 123),Z5852,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨Z2233,Z6811,Z2233,Z2233⟩,⟨Z3264,Z7457,Z3264,Z3264⟩⟩,⟨⟨Z659,Z5071,Z659,Z659⟩,⟨(R u32 Z1582 32),Z6120,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2359 48),Z6968,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3488,(R Z7702 u89 89),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z153,Z3854,Z153,Z153⟩,⟨(R Z985 u81 81),Z5303,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1920 u97 97) u117 117),Z6376,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z7184 u74 74),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4908,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1215 32),Z5684,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2074 112),Z6723,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u59 (R (R Z3025 u51 51) u57 57) 59),Z7324,(R u59 (R (R Z3025 u51 51) u57 57) 59),(R u59 (R (R Z3025 u51 51) u57 57) 59)⟩⟩,⟨⟨Z543,Z4993,Z543,Z543⟩,⟨(R u96 Z1452 96),Z5960,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2269 112),Z6859,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3325,Z7494,Z3325,Z3325⟩⟩,⟨⟨Z692,Z5120,Z692,Z692⟩,⟨(R u96 Z1645 96),(R Z6176 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2402 48),(R (R Z7042 u74 74) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3557,Z7779,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z177,Z3873,Z177,Z177⟩,⟨(R u116 Z1030 116),Z5396,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u118 (R u98 Z1967 98) 118),Z6436,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨Z2831,(R Z7211 u74 74),Z2831,Z2831⟩⟩,⟨⟨Z351,Z4930,Z351,Z351⟩,⟨Z1307,Z5712,Z1307,Z1307⟩,⟨Z2128,(R Z6755 u74 74),Z2128,Z2128⟩,⟨Z3134,Z7370,Z3134,Z3134⟩⟩,⟨⟨Z567,Z5014,Z567,Z567⟩,⟨(R u85 Z1512 85),Z6016,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2313,(R Z6904 u74 74),Z2313,Z2313⟩,⟨Z3388,Z7542,Z3388,Z3388⟩⟩,⟨⟨Z740,Z5145,Z740,Z740⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6234,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2437 112),(R Z7071 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3644⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z4763,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u85 Z1122 85),Z5561,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2009,Z6570,Z2009,Z2009⟩,⟨(R u113 Z2936 113),(R Z7257 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z403,Z4947,Z403,Z403⟩,⟨(R (R Z1358 u74 74) u89 89),Z5788,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2185 u74 74),Z6784,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3184 u54 54),Z7410,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5046,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1549 96),Z6069,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2337,Z6938,Z2337,Z2337⟩,⟨Z3436,Z7601,Z3436,Z3436⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5198,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1812 u97 97),Z6284,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2482 112),Z7098,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3822,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,Z5262,Z936,Z936⟩,⟨(R u116 Z1863 116),Z6348,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2673 116),Z7151,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R Z296 u66 66),Z4851,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u85 Z1185 85),Z5636,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2045 48),Z6652,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2993 u114 114),Z7300,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z512,Z4979,Z512,Z512⟩,⟨(R u32 Z1424 32),Z5859,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2239 u123 123),(R Z6830 u89 89),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7464,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z667,Z5078,Z667,Z667⟩,⟨(R u96 Z1602 96),Z6136,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2364 48),(R Z6985 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3503,(R Z7709 u89 89),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z157,Z3858,Z157,Z157⟩,⟨Z992,Z5309,Z992,Z992⟩,⟨(R Z1948 u54 54),Z6390,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2787,(R (R Z7191 u74 74) u89 89),Z2787,Z2787⟩⟩,⟨⟨Z333,Z4913,Z333,Z333⟩,⟨(R u96 Z1229 96),Z5693,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6734,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R u116 Z3093 116),Z7331,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z548,Z4997,Z548,Z548⟩,⟨Z1466,Z5968,Z1466,Z1466⟩,⟨(R u112 Z2279 112),Z6866,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3331,(R Z7513 u89 89),Z3331,Z3331⟩⟩,⟨⟨Z697,Z5127,Z697,Z697⟩,⟨(R u96 Z1649 96),(R Z6182 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2408 48),(R Z7049 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3564,Z7795,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3877,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u85 Z1070 85),Z5443,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1978,(R Z6498 u89 89),Z1978,Z1978⟩,⟨(R Z2835 u117 117),(R Z7218 u74 74),(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z356,Z4935,Z356,Z356⟩,⟨Z1316,Z5730,Z1316,Z1316⟩,⟨(R Z2134 u97 97),(R Z6761 u74 74),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3144,Z7379,Z3144,Z3144⟩⟩,⟨⟨Z599,Z5018,Z599,Z599⟩,⟨(R u32 Z1521 32),(R Z6034 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2319,(R Z6910 u74 74),Z2319,Z2319⟩,⟨Z3397,Z7549,Z3397,Z3397⟩⟩,⟨⟨Z748,Z5165,Z748,Z748⟩,⟨Z1765,Z6244,Z1765,Z1765⟩,⟨(R u48 Z2463 48),Z7078,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3651⟩⟩,⟨⟨⟨Z261,Z4776,Z261,Z261⟩,⟨(R u85 Z1127 85),Z5574,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2016,Z6586,Z2016,Z2016⟩,⟨Z2958,(R Z7264 u74 74),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z447 65),Z4951,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1374,Z5824,Z1374,Z1374⟩,⟨Z2202,Z6790,Z2202,Z2202⟩,⟨Z3207,Z7416,Z3207,Z3207⟩⟩,⟨⟨Z645,Z5057,Z645,Z645⟩,⟨(R u96 Z1559 96),Z6088,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2341,(R Z6948 u89 89),Z2341,Z2341⟩,⟨Z3445,Z7608,Z3445,Z3445⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5217,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1817 u97 97),Z6296,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2487 112),Z7104,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z897,Z5234,Z897,Z897⟩,⟨(R u98 Z1846 98),Z6314,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z7124 u89 89),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨(R Z269 u5 5),Z4821,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u118 Z1139 118),Z5586,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2021,Z6600,Z2021,Z2021⟩,⟨(R u50 Z2964 50),(R Z7274 u74 74),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z472,Z4967,Z472,Z472⟩,⟨Z1394,Z5830,Z1394,Z1394⟩,⟨(R u59 Z2209 59),Z6798,(R u59 Z2209 59),(R u59 Z2209 59)⟩,⟨(R u59 Z3228 59),(R Z7436 u89 89),(R u59 Z3228 59),(R u59 Z3228 59)⟩⟩,⟨⟨Z651,Z5064,Z651,Z651⟩,⟨(R u32 Z1575 32),(R Z6102 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2346,Z6956,Z2346,Z2346⟩,⟨Z3452,Z7617,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3827,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z967,Z5267,Z967,Z967⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6366,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z7171,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z308,Z4880,Z308,Z308⟩,⟨(R u85 Z1190 85),Z5662,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u112 Z2061 112),Z6708,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u59 Z3005 59),Z7312,(R u59 Z3005 59),(R u59 Z3005 59)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4985,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5870,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),(R Z6838 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3317,Z7473,Z3317,Z3317⟩⟩,⟨⟨Z676,Z5100,Z676,Z676⟩,⟨(R u96 Z1607 96),Z6158,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2385 112),Z7008,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3530,(R Z7727 u89 89),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3863,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1017,Z5357,Z1017,Z1017⟩,⟨(R u98 Z1955 98),Z6414,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7199 u74 74),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z344,Z4923,Z344,Z344⟩,⟨(R u96 Z1247 96),Z5699,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2110,Z6744,Z2110,Z2110⟩,⟨Z3115,(R Z7350 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z559,Z5004,Z559,Z559⟩,⟨Z1485,(R Z5986 u89 89),Z1485,Z1485⟩,⟨(R u112 Z2287 112),Z6888,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3341,(R Z7521 u89 89),Z3341,Z3341⟩⟩,⟨⟨(R Z720 u74 74),Z5135,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1654 96),(R Z6202 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2430 112),(R Z7057 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3614,Z7814,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4739,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z5505,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨Z1993,(R Z6508 u89 89),Z1993,Z1993⟩,⟨(R Z2865 u52 52),(R Z7226 u74 74),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z374,Z4940,Z374,Z374⟩,⟨Z1333,Z5742,Z1333,Z1333⟩,⟨Z2159,(R Z6768 u89 89),Z2159,Z2159⟩,⟨(R Z3155 u117 117),Z7398,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z616,Z5031,Z616,Z616⟩,⟨(R u32 Z1532 32),Z6042,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2330,Z6918,Z2330,Z2330⟩,⟨Z3420,(R Z7580 u89 89),Z3420,Z3420⟩⟩,⟨⟨Z768,Z5183,Z768,Z768⟩,⟨Z1796,Z6262,Z1796,Z1796⟩,⟨(R u112 Z2475 112),Z7086,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z904 u17 17),Z5241,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u116 Z1852 116),Z6322,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2617 113),Z7138,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z277,Z4837,Z277,Z277⟩,⟨Z1155,Z5601,Z1155,Z1155⟩,⟨Z2025,Z6618,Z2025,Z2025⟩,⟨Z2975,(R Z7289 u74 74),Z2975,Z2975⟩⟩,⟨⟨Z476,Z4971,Z476,Z476⟩,⟨(R (R Z1409 u89 89) u123 123),Z5836,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨Z2226,(R Z6807 u89 89),Z2226,Z2226⟩,⟨(R Z3260 u123 123),(R Z7443 u89 89),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z656,Z5068,Z656,Z656⟩,⟨(R u32 Z1579 32),Z6110,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2350 48),Z6963,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3460,(R Z7697 u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z139,Z3831,Z139,Z139⟩,⟨Z979,Z5289,Z979,Z979⟩,⟨Z1901,Z6371,Z1901,Z1901⟩,⟨(R u118 Z2776 118),(R Z7179 u74 74),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4904,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1199,Z5681,Z1199,Z1199⟩,⟨(R u112 Z2070 112),Z6718,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u59 (R (R Z3020 u51 51) u57 57) 59),Z7319,(R u59 (R (R Z3020 u51 51) u57 57) 59),(R u59 (R (R Z3020 u51 51) u57 57) 59)⟩⟩,⟨⟨Z539,Z4990,Z539,Z539⟩,⟨(R u96 Z1446 96),Z5954,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2259 48),Z6853,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3322,(R Z7490 u89 89),Z3322,Z3322⟩⟩,⟨⟨Z680,Z5116,Z680,Z680⟩,⟨(R u32 Z1642 32),(R Z6170 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2389 112),(R Z7038 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3540,Z7772,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z174,Z3870,Z174,Z174⟩,⟨(R u116 Z1024 116),Z5376,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u118 Z1960 118),Z6422,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2820,(R Z7206 u74 74),Z2820,Z2820⟩⟩,⟨⟨Z348,Z4927,Z348,Z348⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5705,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2116,(R Z6750 u74 74),Z2116,Z2116⟩,⟨(R (R Z3130 u53 53) u57 57),Z7366,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z563,Z5010,Z563,Z563⟩,⟨(R u85 Z1501 85),Z6002,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2306,(R Z6901 u74 74),Z2306,Z2306⟩,⟨Z3375,Z7536,Z3375,Z3375⟩⟩,⟨⟨Z735,Z5141,Z735,Z735⟩,⟨(R u96 Z1658 96),(R Z6224 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2434 112),Z7065,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4756,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1116 u21 21),Z5529,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2004,(R Z6524 u89 89),Z2004,Z2004⟩,⟨(R u118 (R u116 Z2879 116) 118),(R (R Z7244 u74 74) u89 89),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z380,Z4944,Z380,Z380⟩,⟨(R Z1355 u89 89),Z5746,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u98 Z2170 98),Z6779,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3179 u54 54),Z7404,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z622,Z5036,Z622,Z622⟩,⟨(R u96 Z1546 96),(R Z6058 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2334,Z6933,Z2334,Z2334⟩,⟨Z3430,(R Z7587 u89 89),Z3430,Z3430⟩⟩,⟨⟨Z774,Z5189,Z774,Z774⟩,⟨Z1801,Z6278,Z1801,Z1801⟩,⟨(R u112 Z2479 112),Z7092,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5252,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u116 (R u98 Z1858 98) 116),Z6338,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u116 Z2664 116),Z7145,(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z293,Z4844,Z293,Z293⟩,⟨(R u85 Z1177 85),Z5627,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2029,Z6642,Z2029,Z2029⟩,⟨Z2985,(R Z7296 u89 89),Z2985,Z2985⟩⟩,⟨⟨(R Z480 u9 9),Z4976,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1413,Z5855,Z1413,Z1413⟩,⟨(R Z2236 u123 123),Z6814,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7458,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z660,Z5072,Z660,Z660⟩,⟨(R u96 Z1599 96),(R Z6126 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2360 48),Z6970,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3495,(R Z7704 u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z154,Z3855,Z154,Z154⟩,⟨(R Z986 u81 81),Z5304,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1922 u97 97) u117 117),Z6385,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z7185 u74 74),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z329,Z4909,Z329,Z329⟩,⟨(R u32 Z1218 32),Z5685,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2076 112),Z6724,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3052,Z7325,Z3052,Z3052⟩⟩,⟨⟨Z544,Z4994,Z544,Z544⟩,⟨(R u96 Z1456 96),(R Z5962 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2273 112),Z6860,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3326,Z7497,Z3326,Z3326⟩⟩,⟨⟨Z693,Z5122,Z693,Z693⟩,⟨(R u96 Z1646 96),(R Z6178 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),(R Z7044 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3559,Z7781,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z184,Z3874,Z184,Z184⟩,⟨(R u116 Z1031 116),Z5414,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u98 Z1968 98),Z6438,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2832,(R Z7212 u74 74),Z2832,Z2832⟩⟩,⟨⟨Z352,Z4931,Z352,Z352⟩,⟨Z1309,Z5720,Z1309,Z1309⟩,⟨(R Z2130 u97 97),(R Z6756 u74 74),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3138,Z7373,Z3138,Z3138⟩⟩,⟨⟨Z588,Z5015,Z588,Z588⟩,⟨(R Z1515 u89 89),Z6018,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2314,(R (R Z6906 u74 74) u89 89),Z2314,Z2314⟩,⟨Z3393,Z7543,Z3393,Z3393⟩⟩,⟨⟨Z741,Z5146,Z741,Z741⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6238,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2457 48),Z7073,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4767,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u85 Z1124 85),Z5563,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2010,Z6572,Z2010,Z2010⟩,⟨(R (R Z2942 u89 89) u123 123),(R Z7258 u74 74),(R (R Z2942 u89 89) u123 123),(R (R Z2942 u89 89) u123 123)⟩⟩,⟨⟨Z404,Z4948,Z404,Z404⟩,⟨(R Z1359 u74 74),Z5791,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2189,Z6785,Z2189,Z2189⟩,⟨(R u118 Z3189 118),(R Z7412 u89 89),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5053,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1556 96),Z6071,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2338,Z6939,Z2338,Z2338⟩,⟨Z3437,Z7602,Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5203,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1813 u97 97),Z6290,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2483 112),Z7099,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z5263,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1871,Z6352,Z1871,Z1871⟩,⟨(R u116 Z2674 116),Z7154,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z297,Z4853,Z297,Z297⟩,⟨(R u85 Z1186 85),Z5649,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2047 48),Z6690,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2994 u114 114),Z7304,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z518,Z4980,Z518,Z518⟩,⟨(R u32 Z1425 32),Z5862,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2240 u123 123),(R Z6831 u89 89),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7465,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z668,Z5083,Z668,Z668⟩,⟨(R u96 Z1603 96),Z6138,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2375 112),Z7001,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3505,(R Z7711 u89 89),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z158,Z3859,Z158,Z158⟩,⟨Z995,Z5312,Z995,Z995⟩,⟨(R (R Z1950 u34 34) u54 54),Z6398,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2795,(R Z7193 u74 74),Z2795,Z2795⟩⟩,⟨⟨Z336,Z4915,Z336,Z336⟩,⟨(R u96 Z1232 96),Z5694,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6735,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3101 u123 123),(R Z7344 u89 89),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z550,Z4999,Z550,Z550⟩,⟨Z1472,Z5970,Z1472,Z1472⟩,⟨(R u112 Z2280 112),Z6878,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3333,(R Z7514 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z705,Z5129,Z705,Z705⟩,⟨(R u96 Z1650 96),(R Z6184 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2410 48),(R Z7050 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3566,Z7799,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3878,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u85 Z1071 85),Z5449,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1983,(R Z6500 u89 89),Z1983,Z1983⟩,⟨(R Z2836 u117 117),(R Z7219 u74 74),(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z357,Z4936,Z357,Z357⟩,⟨Z1317,Z5731,Z1317,Z1317⟩,⟨(R Z2135 u97 97),(R Z6763 u74 74),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3147,Z7380,Z3147,Z3147⟩⟩,⟨⟨Z601,Z5019,Z601,Z601⟩,⟨(R u32 Z1522 32),(R Z6035 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2326,(R Z6913 u74 74),Z2326,Z2326⟩,⟨Z3399,Z7551,Z3399,Z3399⟩⟩,⟨⟨Z749,Z5167,Z749,Z749⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6250 u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z7079,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3656⟩⟩,⟨⟨⟨Z262,Z4778,Z262,Z262⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5576,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z2017,Z6588,Z2017,Z2017⟩,⟨Z2959,(R Z7265 u74 74),Z2959,Z2959⟩⟩,⟨⟨(R u65 Z450 65),Z4956,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u59 Z1375 59),Z5825,(R u59 Z1375 59),(R u59 Z1375 59)⟩,⟨(R u59 Z2203 59),Z6792,(R u59 Z2203 59),(R u59 Z2203 59)⟩,⟨Z3211,Z7419,Z3211,Z3211⟩⟩,⟨⟨Z646,Z5058,Z646,Z646⟩,⟨(R u96 Z1560 96),Z6090,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2342,Z6950,Z2342,Z2342⟩,⟨Z3446,Z7609,Z3446,Z3446⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5225,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1818,Z6298,Z1818,Z1818⟩,⟨(R u113 Z2512 113),Z7106,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u50 Z898 50),Z5235,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6316,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7125 u89 89),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨(R Z270 u5 5),Z4822,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u118 Z1140 118),Z5591,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2022,Z6602,Z2022,Z2022⟩,⟨Z2965,(R Z7275 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z473,Z4968,Z473,Z473⟩,⟨Z1403,Z5831,Z1403,Z1403⟩,⟨Z2217,Z6799,Z2217,Z2217⟩,⟨Z3235,(R Z7437 u89 89),Z3235,Z3235⟩⟩,⟨⟨Z652,Z5065,Z652,Z652⟩,⟨(R u32 Z1576 32),(R Z6104 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2347,Z6958,Z2347,Z2347⟩,⟨Z3454,Z7627,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3828,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z968,Z5280,Z968,Z968⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6368,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7174 u74 74),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z309,Z4882,Z309,Z309⟩,⟨Z1192,Z5667,Z1192,Z1192⟩,⟨(R u112 Z2064 112),Z6713,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u59 Z3006 59),Z7313,(R u59 Z3006 59),(R u59 Z3006 59)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4986,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5871,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2253 48),Z6848,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3319,Z7483,Z3319,Z3319⟩⟩,⟨⟨Z677,Z5101,Z677,Z677⟩,⟨(R u96 Z1608 96),Z6160,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2386 112),Z7013,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3531,(R Z7729 u89 89),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3866,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1018,Z5362,Z1018,Z1018⟩,⟨(R u118 (R u98 Z1956 98) 118),Z6416,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7201 u74 74),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z345,Z4924,Z345,Z345⟩,⟨Z1255,Z5700,Z1255,Z1255⟩,⟨Z2112,Z6745,Z2112,Z2112⟩,⟨Z3121,(R Z7352 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z560,Z5006,Z560,Z560⟩,⟨Z1489,Z5994,Z1489,Z1489⟩,⟨Z2295,(R Z6890 u89 89),Z2295,Z2295⟩,⟨Z3351,Z7531,Z3351,Z3351⟩⟩,⟨⟨Z721,Z5136,Z721,Z721⟩,⟨(R u96 Z1655 96),(R Z6206 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2431 112),Z7059,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3615,Z7816,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4743,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z5508,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨Z1994,(R Z6518 u89 89),Z1994,Z1994⟩,⟨(R (R Z2866 u52 52) u54 54),(R (R Z7239 u74 74) u89 89),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z377,Z4941,Z377,Z377⟩,⟨Z1348,Z5743,Z1348,Z1348⟩,⟨(R Z2162 u34 34),Z6770,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z3156 u117 117),(R Z7400 u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z617 u74 74),Z5033,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1533 32),Z6046,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2331,Z6919,Z2331,Z2331⟩,⟨Z3424,(R Z7581 u89 89),Z3424,Z3424⟩⟩,⟨⟨Z771,Z5184,Z771,Z771⟩,⟨Z1797,Z6264,Z1797,Z1797⟩,⟨(R u112 Z2476 112),Z7087,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3761,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z920,Z5242,Z920,Z920⟩,⟨(R u116 Z1854 116),Z6324,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2660 116),Z7141,(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z282,Z4838,Z282,Z282⟩,⟨Z1167,Z5603,Z1167,Z1167⟩,⟨Z2026,Z6620,Z2026,Z2026⟩,⟨Z2976,(R Z7291 u74 74),Z2976,Z2976⟩⟩,⟨⟨Z477,Z4972,Z477,Z477⟩,⟨(R (R Z1410 u89 89) u123 123),Z5837,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨Z2228,Z6809,Z2228,Z2228⟩,⟨Z3261,Z7453,Z3261,Z3261⟩⟩,⟨⟨Z657,Z5069,Z657,Z657⟩,⟨(R u32 Z1580 32),Z6112,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),Z6964,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3462,(R Z7698 u89 89),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z141,Z3832,Z141,Z141⟩,⟨Z981,Z5291,Z981,Z981⟩,⟨Z1912,Z6372,Z1912,Z1912⟩,⟨(R u118 Z2780 118),(R Z7180 u74 74),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4905,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1209 32),Z5682,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2071 112),(R Z6720 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u59 (R (R Z3021 u51 51) u57 57) 59),(R Z7321 u89 89),(R u59 (R (R Z3021 u51 51) u57 57) 59),(R u59 (R (R Z3021 u51 51) u57 57) 59)⟩⟩,⟨⟨Z541,Z4991,Z541,Z541⟩,⟨(R u96 Z1450 96),Z5956,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2260 48),Z6855,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3323,Z7492,Z3323,Z3323⟩⟩,⟨⟨Z681,Z5117,Z681,Z681⟩,⟨(R u96 Z1643 96),(R Z6172 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2390 112),(R Z7039 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3553,Z7773,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z175,Z3871,Z175,Z175⟩,⟨(R u116 Z1025 116),Z5379,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u118 (R u98 Z1962 98) 118),Z6424,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨Z2823,(R Z7207 u74 74),Z2823,Z2823⟩⟩,⟨⟨Z349,Z4928,Z349,Z349⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5706,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2121,(R Z6751 u74 74),Z2121,Z2121⟩,⟨(R (R Z3131 u53 53) u57 57),Z7367,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z564,Z5011,Z564,Z564⟩,⟨(R u85 Z1506 85),Z6004,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2311,(R Z6902 u74 74),Z2311,Z2311⟩,⟨Z3384,Z7538,Z3384,Z3384⟩⟩,⟨⟨Z737,Z5143,Z737,Z737⟩,⟨(R u98 Z1749 98),(R Z6230 u74 74),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2435 112),Z7068,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3619⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z4757,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5531,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z2006,(R Z6530 u89 89),Z2006,Z2006⟩,⟨(R u113 Z2924 113),(R (R Z7245 u74 74) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z385,Z4945,Z385,Z385⟩,⟨(R (R Z1356 u74 74) u89 89),Z5749,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u98 Z2176 98),Z6780,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z3180 u54 54),Z7407,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z628,Z5042,Z628,Z628⟩,⟨(R u96 Z1547 96),Z6066,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2335,(R Z6935 u89 89),Z2335,Z2335⟩,⟨Z3433,Z7597,Z3433,Z3433⟩⟩,⟨⟨Z775,Z5192,Z775,Z775⟩,⟨Z1808,Z6280,Z1808,Z1808⟩,⟨(R u112 Z2480 112),Z7094,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3820,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5259,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u98 Z1859 98),Z6340,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u116 Z2671 116),Z7148,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R Z294 u66 66),Z4846,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u85 Z1178 85),Z5630,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u48 Z2038 48),Z6644,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2988,Z7298,Z2988,Z2988⟩⟩,⟨⟨(R Z483 u9 9),Z4977,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1414 32),Z5856,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2237,Z6815,Z2237,Z2237⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7460,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z665,Z5075,Z665,Z665⟩,⟨(R u96 Z1600 96),(R Z6128 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2361 48),(R Z6983 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3500,(R Z7705 u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z155,Z3856,Z155,Z155⟩,⟨(R Z988 u81 81),Z5305,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1923 u97 97) u117 117),Z6387,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z7188 u74 74),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z330,Z4910,Z330,Z330⟩,⟨(R u32 Z1219 32),Z5686,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2083,(R Z6731 u74 74),Z2083,Z2083⟩,⟨(R u59 Z3055 59),Z7328,(R u59 Z3055 59),(R u59 Z3055 59)⟩⟩,⟨⟨Z545,Z4995,Z545,Z545⟩,⟨(R u96 Z1457 96),(R Z5964 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2274 112),Z6862,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3327,Z7498,Z3327,Z3327⟩⟩,⟨⟨Z694,Z5125,Z694,Z694⟩,⟨(R u96 Z1647 96),(R Z6179 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2404 48),(R Z7045 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3560,Z7791,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z185,Z3875,Z185,Z185⟩,⟨(R u116 Z1035 116),Z5417,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u118 (R u98 Z1969 98) 118),Z6440,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨Z2833,(R Z7214 u74 74),Z2833,Z2833⟩⟩,⟨⟨Z353,Z4932,Z353,Z353⟩,⟨Z1312,Z5726,Z1312,Z1312⟩,⟨(R Z2131 u97 97),(R Z6757 u74 74),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3141,Z7374,Z3141,Z3141⟩⟩,⟨⟨Z590,Z5016,Z590,Z590⟩,⟨Z1519,Z6020,Z1519,Z1519⟩,⟨Z2315,(R Z6908 u74 74),Z2315,Z2315⟩,⟨Z3394,Z7545,Z3394,Z3394⟩⟩,⟨⟨Z742,Z5147,Z742,Z742⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6240,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2458 48),Z7074,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3647⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z4772,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5564,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z2014,Z6574,Z2014,Z2014⟩,⟨Z2946,(R Z7261 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z405,Z4949,Z405,Z405⟩,⟨Z1360,Z5816,Z1360,Z1360⟩,⟨Z2193,Z6786,Z2193,Z2193⟩,⟨(R u118 Z3201 118),Z7414,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5055,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1557 96),Z6074,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2339,Z6943,Z2339,Z2339⟩,⟨Z3439,Z7604,Z3439,Z3439⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5210,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1814 u97 97),Z6292,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2484 112),Z7100,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3824,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5264,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1873,(R Z6358 u89 89),Z1873,Z1873⟩,⟨(R u116 (R Z2675 u114 114) 116),Z7155,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨(R Z298 u66 66),Z4854,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u85 Z1187 85),Z5652,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u48 Z2048 48),Z6692,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2996 u114 114),Z7307,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z519,Z4981,Z519,Z519⟩,⟨(R u32 Z1426 32),Z5865,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2241 u123 123),(R Z6832 u89 89),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7467,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z669,Z5090,Z669,Z669⟩,⟨(R u96 Z1604 96),Z6140,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2376 112),Z7002,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3506,(R Z7714 u89 89),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z159,Z3860,Z159,Z159⟩,⟨Z997,Z5342,Z997,Z997⟩,⟨(R u98 Z1951 98),Z6400,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2796,(R Z7194 u74 74),Z2796,Z2796⟩⟩,⟨⟨Z340,Z4916,Z340,Z340⟩,⟨(R u96 Z1235 96),Z5695,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6739,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3105,(R Z7345 u89 89),Z3105,Z3105⟩⟩,⟨⟨Z551,Z5000,Z551,Z551⟩,⟨Z1473,Z5974,Z1473,Z1473⟩,⟨(R u112 Z2281 112),Z6882,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3335,(R Z7515 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z706,Z5132,Z706,Z706⟩,⟨(R u96 Z1651 96),(R (R Z6190 u74 74) u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2411 48),(R Z7052 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3589,Z7800,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3880,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u85 Z1076 85),Z5451,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1984,(R Z6502 u89 89),Z1984,Z1984⟩,⟨(R Z2837 u117 117),(R Z7220 u74 74),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z359,Z4937,Z359,Z359⟩,⟨Z1327,Z5733,Z1327,Z1327⟩,⟨Z2136,Z6764,Z2136,Z2136⟩,⟨Z3150,Z7392,Z3150,Z3150⟩⟩,⟨⟨(R Z612 u74 74),Z5020,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1523 32),(R Z6036 u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2327,(R Z6914 u74 74),Z2327,Z2327⟩,⟨Z3412,Z7561,Z3412,Z3412⟩⟩,⟨⟨Z761,Z5171,Z761,Z761⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6252 u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),Z7081,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3658⟩⟩,⟨⟨⟨Z263,Z4779,Z263,Z263⟩,⟨(R u85 Z1129 85),Z5580,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2018,Z6590,Z2018,Z2018⟩,⟨(R u50 Z2960 50),(R Z7268 u74 74),(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4958,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u59 Z1376 59),Z5826,(R u59 Z1376 59),(R u59 Z1376 59)⟩,⟨Z2204,Z6793,Z2204,Z2204⟩,⟨(R u59 Z3222 59),Z7420,(R u59 Z3222 59),(R u59 Z3222 59)⟩⟩,⟨⟨Z647,Z5060,Z647,Z647⟩,⟨(R u96 Z1561 96),Z6092,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2343,Z6951,Z2343,Z2343⟩,⟨Z3447,Z7611,Z3447,Z3447⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5227,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1843 u52 52),Z6300,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R Z7119 u89 89),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u50 Z899 50),Z5236,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u98 Z1848 98),Z6318,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2613 113),(R Z7127 u89 89),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z272 u5 5),Z4825,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1148,Z5592,Z1148,Z1148⟩,⟨Z2023,Z6614,Z2023,Z2023⟩,⟨(R u50 Z2966 50),(R Z7277 u74 74),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z474,Z4969,Z474,Z474⟩,⟨(R Z1407 u89 89),Z5833,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2219,Z6802,Z2219,Z2219⟩,⟨(R Z3258 u123 123),(R Z7440 u89 89),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z653,Z5066,Z653,Z653⟩,⟨(R u32 Z1577 32),Z6106,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2348,(R Z6960 u89 89),Z2348,Z2348⟩,⟨Z3455,Z7629,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z970,Z5287,Z970,Z970⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6369,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u118 Z2774 118),(R Z7175 u74 74),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z310,Z4900,Z310,Z310⟩,⟨Z1193,Z5671,Z1193,Z1193⟩,⟨(R u112 Z2065 112),(R Z6714 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u59 Z3009 59),Z7316,(R u59 Z3009 59),(R u59 Z3009 59)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4988,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5872,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2254 48),Z6849,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3320,Z7485,Z3320,Z3320⟩⟩,⟨⟨Z678,Z5107,Z678,Z678⟩,⟨(R u32 Z1629 32),Z6166,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2387 112),Z7019,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3533,(R Z7731 u89 89),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3868,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u116 Z1019 116),Z5368,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u98 Z1957 98),Z6418,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2811 u53 53),(R Z7202 u74 74),(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z346,Z4925,Z346,Z346⟩,⟨(R (R Z1275 u9 9) u17 17),Z5702,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2113,(R Z6748 u74 74),Z2113,Z2113⟩,⟨(R (R Z3126 u53 53) u57 57),Z7362,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z561,Z5007,Z561,Z561⟩,⟨(R Z1490 u21 21),Z5996,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2300,Z6894,Z2300,Z2300⟩,⟨Z3352,Z7532,Z3352,Z3352⟩⟩,⟨⟨(R Z723 u74 74),Z5137,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1656 96),(R Z6218 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2432 112),Z7060,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3616,Z7827,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z4751,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z5524,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨Z1995,(R Z6520 u89 89),Z1995,Z1995⟩,⟨(R u118 (R u116 Z2867 116) 118),(R (R Z7240 u74 74) u89 89),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨Z378,Z4942,Z378,Z378⟩,⟨Z1351,Z5744,Z1351,Z1351⟩,⟨(R u98 Z2164 98),Z6775,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3157 u117 117),Z7402,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z618,Z5034,Z618,Z618⟩,⟨(R u32 Z1534 32),Z6048,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2332,(R Z6921 u89 89),Z2332,Z2332⟩,⟨Z3427,(R Z7584 u89 89),Z3427,Z3427⟩⟩,⟨⟨Z772,Z5185,Z772,Z772⟩,⟨Z1798,Z6266,Z1798,Z1798⟩,⟨(R u112 Z2477 112),Z7088,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z930 u66 66) u81 81),Z5247,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6334,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u116 Z2661 116),Z7142,(R u116 Z2661 116),(R u116 Z2661 116)⟩⟩,⟨⟨Z283,Z4839,Z283,Z283⟩,⟨(R Z1172 u21 21),Z5625,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2027,Z6628,Z2027,Z2027⟩,⟨Z2978,Z7293,Z2978,Z2978⟩⟩,⟨⟨Z478,Z4973,Z478,Z478⟩,⟨(R Z1411 u123 123),Z5849,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2230,Z6810,Z2230,Z2230⟩,⟨(R Z3262 u123 123),Z7454,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z658,Z5070,Z658,Z658⟩,⟨(R u32 Z1581 32),Z6114,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2352 48),Z6967,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3465,(R Z7701 u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z152,Z3852,Z152,Z152⟩,⟨(R Z984 u81 81),Z5298,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6374,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z7181 u74 74),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4907,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1210 32),Z5683,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2073 112),Z6722,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u59 (R (R Z3023 u51 51) u57 57) 59),Z7323,(R u59 (R (R Z3023 u51 51) u57 57) 59),(R u59 (R (R Z3023 u51 51) u57 57) 59)⟩⟩,⟨⟨Z542,Z4992,Z542,Z542⟩,⟨(R u96 Z1451 96),Z5958,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2261 48),Z6856,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3324,Z7493,Z3324,Z3324⟩⟩,⟨⟨Z689,Z5119,Z689,Z689⟩,⟨(R u96 Z1644 96),(R Z6174 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2401,(R Z7040 u74 74),Z2401,Z2401⟩,⟨Z3555,Z7775,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z176,Z3872,Z176,Z176⟩,⟨(R u116 Z1028 116),Z5380,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u98 Z1963 98),Z6434,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2830,(R Z7208 u74 74),Z2830,Z2830⟩⟩,⟨⟨Z350,Z4929,Z350,Z350⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5707,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2122,(R (R Z6753 u74 74) u89 89),Z2122,Z2122⟩,⟨Z3132,Z7369,Z3132,Z3132⟩⟩,⟨⟨Z565,Z5013,Z565,Z565⟩,⟨(R u85 Z1507 85),Z6014,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2312,(R Z6903 u74 74),Z2312,Z2312⟩,⟨Z3385,Z7539,Z3385,Z3385⟩⟩,⟨⟨Z739,Z5144,Z739,Z739⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z6232 u74 74),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2436 112),Z7069,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4760,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1121 u54 54),Z5560,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2007,(R Z6532 u89 89),Z2007,Z2007⟩,⟨(R u113 Z2927 113),(R (R Z7247 u74 74) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z401,Z4946,Z401,Z401⟩,⟨(R (R Z1357 u74 74) u89 89),Z5785,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u98 Z2179 98),(R Z6782 u89 89),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3181,Z7408,Z3181,Z3181⟩⟩,⟨⟨Z634,Z5044,Z634,Z634⟩,⟨(R u96 Z1548 96),Z6068,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2336,Z6937,Z2336,Z2336⟩,⟨Z3434,Z7598,Z3434,Z3434⟩⟩,⟨⟨Z777,Z5197,Z777,Z777⟩,⟨Z1809,Z6282,Z1809,Z1809⟩,⟨(R u112 Z2481 112),(R Z7096 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3821,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5261,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6346,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u116 Z2672 116),Z7149,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R Z295 u66 66),Z4848,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1181,Z5631,Z1181,Z1181⟩,⟨(R u48 Z2039 48),Z6650,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2991,Z7299,Z2991,Z2991⟩⟩,⟨⟨(R Z484 u9 9),Z4978,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1420 32),Z5857,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2238 u123 123),Z6817,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7461,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z666,Z5077,Z666,Z666⟩,⟨(R u96 Z1601 96),Z6134,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2362 48),(R Z6984 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3501,(R Z7708 u89 89),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z156,Z3857,Z156,Z156⟩,⟨Z989,Z5306,Z989,Z989⟩,⟨Z1924,Z6388,Z1924,Z1924⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z7189 u74 74),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z332,Z4911,Z332,Z332⟩,⟨(R u32 Z1221 32),Z5692,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2084,Z6732,Z2084,Z2084⟩,⟨(R Z3078 u52 52),Z7329,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z547,Z4996,Z547,Z547⟩,⟨(R u96 Z1458 96),Z5966,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2275 112),Z6865,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3328,Z7500,Z3328,Z3328⟩⟩,⟨⟨Z695,Z5126,Z695,Z695⟩,⟨(R u96 Z1648 96),(R Z6180 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2405 48),(R Z7046 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3561,Z7793,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z187,Z3876,Z187,Z187⟩,⟨Z1036,Z5436,Z1036,Z1036⟩,⟨Z1977,Z6448,Z1977,Z1977⟩,⟨(R Z2834 u117 117),(R (R Z7216 u74 74) u89 89),(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z354,Z4934,Z354,Z354⟩,⟨Z1315,Z5727,Z1315,Z1315⟩,⟨(R Z2133 u97 97),(R Z6760 u74 74),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3143,Z7376,Z3143,Z3143⟩⟩,⟨⟨Z591,Z5017,Z591,Z591⟩,⟨(R u32 Z1520 32),Z6026,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2318,(R Z6909 u74 74),Z2318,Z2318⟩,⟨Z3395,Z7548,Z3395,Z3395⟩⟩,⟨⟨Z747,Z5160,Z747,Z747⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6242,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2462 48),Z7075,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3649⟩⟩,⟨⟨⟨Z247,Z4773,Z247,Z247⟩,⟨(R u85 Z1126 85),Z5565,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2015,Z6576,Z2015,Z2015⟩,⟨(R u50 Z2957 50),(R Z7262 u74 74),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R u65 Z443 65),Z4950,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1363,Z5823,Z1363,Z1363⟩,⟨(R u59 Z2201 59),Z6789,(R u59 Z2201 59),(R u59 Z2201 59)⟩,⟨(R u118 Z3202 118),Z7415,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5056,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),Z6076,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2340,Z6946,Z2340,Z2340⟩,⟨Z3443,Z7605,Z3443,Z3443⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5211,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1815 u97 97),Z6294,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2485 112),Z7103,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3825,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5265,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6360 u89 89),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 (R Z2676 u114 114) 116),Z7167,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨(R Z299 u66 66),Z4863,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u85 Z1188 85),Z5658,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2050 48),Z6700,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2997 u114 114),(R Z7309 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z522,Z4983,Z522,Z522⟩,⟨(R u32 Z1430 32),Z5867,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2242,(R Z6835 u89 89),Z2242,Z2242⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7470,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z670,Z5091,Z670,Z670⟩,⟨(R u96 Z1605 96),Z6142,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2377 112),Z7005,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3510,(R Z7715 u89 89),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z161,Z3861,Z161,Z161⟩,⟨(R Z1014 u52 52),Z5345,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u118 Z1953 118),(R Z6406 u89 89),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2797,(R Z7195 u74 74),Z2797,Z2797⟩⟩,⟨⟨Z342,Z4921,Z342,Z342⟩,⟨(R u96 Z1238 96),Z5696,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6740,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3108,(R Z7346 u89 89),Z3108,Z3108⟩⟩,⟨⟨Z554,Z5001,Z554,Z554⟩,⟨Z1476,Z5978,Z1476,Z1476⟩,⟨(R u112 Z2285 112),(R Z6884 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3337,(R Z7518 u89 89),Z3337,Z3337⟩⟩,⟨⟨(R Z718 u74 74),Z5133,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1652 96),(R Z6198 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2428 112),Z7054,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3595,Z7802,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3881,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u85 Z1082 85),Z5459,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1989,(R Z6504 u89 89),Z1989,Z1989⟩,⟨(R Z2839 u117 117),(R Z7223 u74 74),(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z360,Z4938,Z360,Z360⟩,⟨Z1328,Z5738,Z1328,Z1328⟩,⟨Z2146,Z6765,Z2146,Z2146⟩,⟨(R Z3152 u117 117),Z7394,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z613 u74 74),Z5029,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1530 32),Z6038,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2328,(R Z6916 u74 74),Z2328,Z2328⟩,⟨Z3417,Z7563,Z3417,Z3417⟩⟩,⟨⟨Z762,Z5173,Z762,Z762⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6258,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),Z7082,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3660⟩⟩,⟨⟨⟨Z267,Z4812,Z267,Z267⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5583,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z2019,Z6592,Z2019,Z2019⟩,⟨(R u50 Z2961 50),(R Z7269 u74 74),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z470,Z4960,Z470,Z470⟩,⟨(R u59 Z1379 59),Z5827,(R u59 Z1379 59),(R u59 Z1379 59)⟩,⟨(R u59 Z2205 59),(R Z6795 u89 89),(R u59 Z2205 59),(R u59 Z2205 59)⟩,⟨(R u59 Z3224 59),Z7422,(R u59 Z3224 59),(R u59 Z3224 59)⟩⟩,⟨⟨Z648,Z5061,Z648,Z648⟩,⟨Z1572,Z6098,Z1572,Z1572⟩,⟨Z2344,Z6952,Z2344,Z2344⟩,⟨Z3449,Z7614,Z3449,Z3449⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5230,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z6306 u89 89),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7120 u89 89),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36850 ok36850)
