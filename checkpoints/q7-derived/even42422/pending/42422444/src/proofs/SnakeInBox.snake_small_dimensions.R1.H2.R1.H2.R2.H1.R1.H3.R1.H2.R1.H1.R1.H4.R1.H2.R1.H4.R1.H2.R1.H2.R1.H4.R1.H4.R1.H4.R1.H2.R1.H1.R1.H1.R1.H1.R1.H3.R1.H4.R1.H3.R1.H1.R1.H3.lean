import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s32046 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3522875) (lf 1138823) (lf 1138823)) (node (lf 32438747504683) (lf 7896134288639582126104) (lf 32438747504683) (lf 32438747504683)) (node (lf 128106595147913) (lf 909835987185123398) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 6272640667264605274138) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603766799) (lf 3309929) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583703057) (lf 8043537107742221467678) (lf 7583703057) (lf 7583703057)) (node (lf 14027448521) (lf 891787497708224520) (lf 14027448521) (lf 14027448521)) (node (lf 1135037413930401964) (lf 8560235096289913225252) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 84628054252200188107210772) (lf 1135014319085289502) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8120639513) (lf 9298140900131284402234) (lf 8120639513) (lf 8120639513)) (node (lf 118211661586583) (lf 9002902898769591320590) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440295481) (lf 8707773023381373927466) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8191210140627843072142) (lf 8043699229632225706000) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564859) (lf 909815645481811990) (lf 1564859) (lf 1564859)) (node (lf 6241869909) (lf 1107994367903711252) (lf 6241869909) (lf 6241869909)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3342663) (lf 13355835527) (lf 13355835527)) (node (lf 11068316686594672508964) (lf 8043492070646436053020) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 120410416455883) (lf 639585918440816648) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803241) (lf 1098962979258925082) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7600842271574514024582) (lf 3252619) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1482805) (lf 9297978755151535980574) (lf 1482805) (lf 1482805)) (node (lf 119860996235458) (lf 9076707886164538376200) (lf 119860996235458) (lf 119860996235458)) (node (lf 1695919) (lf 8707628905994274553894) (lf 1695919) (lf 1695919))) (node (node (lf 1270046982769180699) (lf 963882483530252364) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 67623924883483) (lf 765700456466169864) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973286937) (lf 945840589646282772) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 945864778902454340) (lf 2056315) (lf 2056315))) (node (node (lf 12080971941) (lf 7379409281792660979736) (lf 12080971941) (lf 12080971941)) (node (lf 1056817) (lf 909815645750247450) (lf 1056817) (lf 1056817)) (node (lf 16980353237) (lf 1126034055449444372) (lf 16980353237) (lf 16980353237)) (lf 3408153))) (node (node (node (lf 92919001391241) (lf 3195219) (lf 92919001391241) (lf 92919001391241)) (node (lf 130304812884133) (lf 8043600157037493141532) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832738507) (lf 1098953083653881864) (lf 14832738507) (lf 14832738507)) (node (lf 15906726091) (lf 9076545771971115532324) (lf 15906726091) (lf 15906726091))) (node (node (lf 14026940553) (lf 3309947) (lf 14026940553) (lf 14026940553)) (node (lf 31339772698647) (lf 7896161313535881281566) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771155) (lf 6051207674188580175886) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727597867061) (lf 9076689888258703278118) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1286173) (lf 6420169578360718196752) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 765700456868823054) (lf 1548349) (lf 1548349)) (node (lf 67626206978123) (lf 765703198936973332) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732019293) (lf 1126015363751493700) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1035927981531652230) (lf 6715398552731947221016) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 46734412161093) (lf 945846087204503585) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827031) (lf 9076545764274534137878) (lf 1827031) (lf 1827031)) (lf 3490079))) (node (node (node (lf 11476885643) (lf 3375457) (lf 11476885643) (lf 11476885643)) (node (lf 105015105904807) (lf 7896161312436369653788) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027448519) (lf 8560027915313891016712) (lf 14027448519) (lf 14027448519)) (node (lf 13429734148749316948012) (lf 1098968476817063972) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1252047979033116695) (lf 927848735823216664) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16577454263) (lf 9150485872852442087464) (lf 16577454263) (lf 16577454263)) (node (lf 47834326425623) (lf 7305676343195658960910) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440148023) (lf 891806189405896746) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52231030431771) (lf 9297870661063897497616) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685058205) (lf 10805084180) (lf 12685058205) (lf 12685058205)) (node (lf 121510733439131) (lf 1098971775351734292) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056383) (lf 9224317903835385970762) (lf 2056383) (lf 2056383))) (node (node (lf 101716168335497) (lf 7600878297068635340824) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486430125394151096454) (lf 909820594022334506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1826977) (lf 8560181045397803286550) (lf 1826977) (lf 1826977)) (lf 3309867)))) (node (node (node (node (lf 172041) (lf 3440961) (lf 172041) (lf 172041)) (node (lf 1342130966965354539) (lf 9150548914451132366872) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 972891882211819656) (lf 1044943973859000390) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16577781959) (lf 7748380193164053757978) (lf 16577781959) (lf 16577781959))) (node (node (lf 1215997190170869775) (lf 3309933) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16174686383) (lf 7379481342685233922078) (lf 16174686383) (lf 16174686383)) (node (lf 14027432081) (lf 1062924286098440200) (lf 14027432081) (lf 14027432081)) (node (lf 1974503) (lf 9224317882944665042980) (lf 1974503) (lf 1974503))) (node (node (lf 119307280507017) (lf 963877534184423468) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711622839) (lf 10805583892) (lf 16711622839) (lf 16711622839)) (node (lf 8191327264458147414166) (lf 747680004065902612) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955257345633878072) (lf 8560235099588448108586) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270361) (lf 5829873772398985314328) (lf 270361) (lf 270361)) (node (lf 12819226783) (lf 1107974029086474262) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 1062960569982205972) (lf 6241820749) (lf 6241820749)) (lf 3293455))) (node (node (node (lf 7305658333200028598407) (lf 3244363) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879686315) (lf 6862945485923151052828) (lf 11879686315) (lf 11879686315)) (node (lf 8634058123378647646346) (lf 9076437670186895654920) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1117024664621465768) (lf 7748524308352129875994) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 44533509398537) (lf 3375481) (lf 44533509398537) (lf 44533509398537)) (node (lf 11363716799950966136852) (lf 7896044219945569435678) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327403610195) (lf 675618010907705358) (lf 64327403610195) (lf 64327403610195)) (node (lf 62129722695729) (lf 909818389160558630) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 102815008792731) (lf 1117009268907638868) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107355) (lf 945844441561317384) (lf 12685107355) (lf 12685107355)) (node (lf 14564384969) (lf 1125984577425457172) (lf 14564384969) (lf 14564384969)) (node (lf 13946297033705294348346) (lf 1107994367903711300) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1324087980348211239) (lf 7895918115857467949080) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1564849) (lf 1107974029354909722) (lf 1564849) (lf 1564849)) (node (lf 16980353181) (lf 738672806824542230) (lf 16980353181) (lf 16980353181)) (lf 3522841))) (node (node (node (lf 756688309946753158) (lf 3342675) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1433647) (lf 7822257242551085383708) (lf 1433647) (lf 1433647)) (node (lf 1062970472298815690) (lf 675614715459846152) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1925291) (lf 7453250307880231714852) (lf 1925291) (lf 1925291))) (node (node (lf 46731190542357) (lf 3473789) (lf 46731190542357) (lf 46731190542357)) (node (lf 65425170161703) (lf 9150566932148176764958) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098999269854716114) (lf 693632412504244238) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1675407239156768820) (lf 9002920926362240368678) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10478164982626875818004) (lf 7600761199080276983824) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8389107771) (lf 945844441963970574) (lf 8389107771) (lf 8389107771)) (node (lf 67626341195851) (lf 945847186716147732) (lf 67626341195851) (lf 67626341195851)) (node (lf 114852675792889672121417788) (lf 1108015258624950340) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 57727112241161) (lf 7600842268271616311320) (lf 57727112241161) (lf 57727112241161)) (node (lf 1459212463857270853) (lf 1125990077601628196) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1826975) (lf 7453250300183650320406) (lf 1826975) (lf 1826975)) (lf 3227943))) (node (node (node (lf 11611119755) (lf 3490145) (lf 11611119755) (lf 11611119755)) (node (lf 12819226795) (lf 8855419025868775440412) (lf 12819226795) (lf 12819226795)) (node (lf 13893197967) (lf 9224110701968642834440) (lf 13893197967) (lf 13893197967)) (node (lf 132507057873101) (lf 7748524313849688014884) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118209782210711) (lf 878288799225069596) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 7600959373956556062766) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426780905495) (lf 9224137726864941989902) (lf 65426780905495) (lf 65426780905495)) (node (lf 205616661053494) (lf 1062942977796112426) (lf 205616661053494) (lf 205616661053494))) (node (node (lf 86441664369572614550798358) (lf 7895981161854204739600) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980091037) (lf 115459526115348) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066907) (lf 111055641018388) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056893) (lf 9224435001823744327762) (lf 1056893) (lf 1056893))) (node (node (lf 128104984289445) (lf 9150404799263056248856) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535120453701) (lf 1107978977626996778) (lf 44535120453701) (lf 44535120453701)) (node (lf 1777873) (lf 9224281846451064619030) (lf 1777873) (lf 1777873)) (lf 3457325)))) (node (node (node (node (lf 565269) (lf 3547567) (lf 565269) (lf 565269)) (node (lf 1053944579064430763) (lf 6641539521041959993372) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1044953874766045320) (lf 1062960573539254346) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 66528037642313) (lf 9224119719063502241818) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113809185431687) (lf 3457393) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879653521) (lf 9297942726354516951070) (lf 11879653521) (lf 11879653521)) (node (lf 50033618231379) (lf 7453376393276635529224) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974447) (lf 9003074047650059616292) (lf 1974447) (lf 1974447))) (node (node (lf 972878685320454294) (lf 981891933230809140) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12416524441) (lf 137449759055994) (lf 12416524441) (lf 12416524441)) (node (lf 9076798001593970114710) (lf 909809593067159572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775325369) (lf 9224317886243199926314) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1319065) (lf 7600761203478323494936) (lf 1319065) (lf 1319065)) (node (lf 516153) (lf 738675009941438490) (lf 516153) (lf 516153)) (node (lf 6241755165) (lf 1044950569250865172) (lf 6241755165) (lf 6241755165)) (lf 3490065))) (node (node (node (lf 4899086345) (lf 3391821) (lf 4899086345) (lf 4899086345)) (node (lf 130303739125925) (lf 8043555121041219354652) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710789) (lf 747672307484491784) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255283307) (lf 6272640672762163413028) (lf 8255283307) (lf 8255283307))) (node (node (lf 82209907429036952849072136) (lf 3473785) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16443187381) (lf 9297996769550045495326) (lf 16443187381) (lf 16443187381)) (node (lf 64327135158293) (lf 78069889138702) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175177961) (lf 1098969576328691750) (lf 16175177961) (lf 16175177961))) (node (node (lf 120409073885339) (lf 1135026965952036954) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325083) (lf 1125988426656464904) (lf 12819325083) (lf 12819325083)) (node (lf 16711885013) (lf 891802890870751252) (lf 16711885013) (lf 16711885013)) (node (lf 16980598971) (lf 1062960569982206020) (lf 16980598971) (lf 16980598971))) (node (node (lf 100617059377319) (lf 9297870665461944008728) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548449) (lf 765702107411333156) (lf 1548449) (lf 1548449)) (node (lf 6376054863) (lf 8560027923010472411158) (lf 6376054863) (lf 6376054863)) (lf 3293467))) (node (node (node (lf 900812294652559497) (lf 3424599) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 34637770711055) (lf 9150422815860589019164) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523106831) (lf 7305604282303086018568) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 9002776810074652622884) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 878288798419763216) (lf 1237015) (lf 1237015)) (node (lf 11437512784544570728470) (lf 7379481348182792060968) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 1761367) (lf 738668408778031118) (lf 1761367) (lf 1761367)) (node (lf 139104933028021) (lf 9076743931454231822374) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14832345243) (lf 9150287701274697891856) (lf 14832345243) (lf 14832345243)) (node (lf 4094009373) (lf 88520752545812) (lf 4094009373) (lf 4094009373)) (node (lf 50033349713947) (lf 1107976775717404692) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245757) (lf 1126035154961088580) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 89462576903014139050622984) (lf 9150368770466037219352) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 179225630408775) (lf 91268122705958) (lf 179225630408775) (lf 179225630408775)) (node (lf 761945) (lf 891795194289618966) (lf 761945) (lf 761945)) (lf 3424553))) (node (node (node (lf 13758734481) (lf 3195235) (lf 13758734481) (lf 13758734481)) (node (lf 12819226767) (lf 6420223629252828135454) (lf 12819226767) (lf 12819226767)) (node (lf 8191291231262545068174) (lf 7453232278088559411208) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307900154029) (lf 9076689887159191650340) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 963870386419859607) (lf 878294296917508126) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1515577) (lf 8043681238323460374586) (lf 1515577) (lf 1515577)) (node (lf 135804250415315) (lf 1044913185855406094) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775440055) (lf 7453376411968333201450) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 122606218076311) (lf 7600842263873569800208) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228341807) (lf 135250735710228) (lf 4228341807) (lf 4228341807)) (node (lf 138003407790235) (lf 134148203773972) (lf 138003407790235) (lf 138003407790235)) (lf 3219847)) (node (node (lf 128105521160329) (lf 7896044216647034552344) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874311) (lf 108860308766788) (lf 57729796874311) (lf 57729796874311)) (node (lf 2900074) (lf 738675005847797786) (lf 2900074) (lf 2900074)) (lf 3391797)))) (node (node (node (node (lf 11208302727) (lf 3211591) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 7526983236581629083676) (lf 1417261) (lf 1417261)) (node (lf 1486237360290627659) (lf 1126029660020228204) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1621357445551554600) (lf 909811792090791962) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 7600770206283894702214) (lf 3178869) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12483739828) (lf 8855247890182446678046) (lf 12483739828) (lf 12483739828)) (node (lf 185823505596499) (lf 7748542312855034740744) (lf 185823505596499) (lf 185823505596499)) (node (lf 15772278959) (lf 9224480012531250675748) (lf 15772278959) (lf 15772278959))) (node (node (lf 32437673631771) (lf 963877535123947578) (lf 32437673631771) (lf 32437673631771)) (node (lf 67624059232283) (lf 693629111620550664) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401625) (lf 747682203089190932) (lf 5973401625) (lf 5973401625)) (node (lf 1121531563521933496) (lf 9224434979833511772202) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1315079681447624741) (lf 6420178589958019465240) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 499761) (lf 88521021358106) (lf 499761) (lf 499761)) (node (lf 14832853197) (lf 1062977062656868372) (lf 14832853197) (lf 14832853197)) (lf 3227927))) (node (node (node (lf 40133852274697) (lf 3408207) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686309) (lf 8043564128240474112028) (lf 11879686309) (lf 11879686309)) (node (lf 12249124504285802504260) (lf 909801896485748744) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 8255266859) (lf 7748380198661611896868) (lf 8255266859) (lf 8255266859))) (node (node (lf 14026940559) (lf 3195259) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025317) (lf 8043699237328807100446) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762089264516544363790356) (lf 1044913185855012878) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175145137) (lf 7748524314949199642662) (lf 16175145137) (lf 16175145137))) (node (node (lf 981871590655615114) (lf 7600743184681767469072) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16845856939) (lf 738668406630522894) (lf 16845856939) (lf 16845856939)) (node (lf 16711884953) (lf 1062939679260966932) (lf 16711884953) (lf 16711884953)) (node (lf 1135045110511911098) (lf 1044950569250865220) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 819750800968704134) (lf 7600815246673852039192) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 855787295642878112) (lf 891802896977936420) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 14967070927) (lf 747680006079299606) (lf 14967070927) (lf 14967070927)) (lf 3440925))) (node (node (node (lf 1663115) (lf 3391835) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 8043699236229295472668) (lf 11879702699) (lf 11879702699)) (node (lf 52232104501263) (lf 738665110243147784) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129722466349) (lf 909817289648930852) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47832447049751) (lf 878288798956634136) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 7600959370658021179432) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 747675608032788494) (lf 48934106488855) (lf 48934106488855)) (node (lf 138555110105268) (lf 9224416963235979001894) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 34636696870935) (lf 7600770206279531741200) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685107373) (lf 91262015512596) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357961242) (lf 909820588183601172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548160517701820) (lf 9002920943954426413126) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 92919941079177) (lf 7600869289869380583448) (lf 92919941079177) (lf 92919941079177)) (node (lf 113812943986823) (lf 1062940782329954342) (lf 113812943986823) (lf 113812943986823)) (node (lf 106390194915959185433296928) (lf 1107967979624628246) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3162411))) (node (node (node (lf 112161729937546) (lf 3342691) (lf 112161729937546) (lf 112161729937546)) (node (lf 3288719377) (lf 7379454321087469649950) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 765686708007419912) (lf 5436448785) (lf 5436448785)) (node (lf 139104127393965) (lf 8707773020082839044132) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13745439023113) (lf 927848736225869854) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639449) (lf 8043735281518988918842) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631495) (lf 1125977980356034574) (lf 122609976631495) (lf 122609976631495)) (node (lf 1117028512710705334) (lf 9002902914162754109482) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7010483411371519295630) (lf 7527109330774125920272) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228243487) (lf 747686058896179222) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029609626) (lf 945864778902454292) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3416479)) (node (node (lf 8560118005452542083208) (lf 7896107267041817853976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259970569) (lf 115457378631748) (lf 57729259970569) (lf 57729259970569)) (node (lf 15705358530) (lf 8560027925209495666714) (lf 15705358530) (lf 15705358530)) (lf 3359035))))) (node (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 1342104577880981547) (lf 8043708241229526974488) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 128107132035209) (lf 945864784204152902) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023655) (lf 747682205102555162) (lf 2023655) (lf 2023655))) (node (node (lf 43432789811215) (lf 3342697) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702701) (lf 6862963501421172195358) (lf 11879702701) (lf 11879702701)) (node (lf 16174948559) (lf 909801896486141960) (lf 16174948559) (lf 16174948559)) (node (lf 1135039063399170220) (lf 8707809048879858073636) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 84628054252200188107210760) (lf 954870334661230632) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416639157) (lf 9298113888429124780108) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164759) (lf 9224263827654508593166) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528306077785) (lf 9002920928561263624234) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1318945) (lf 9298077826646756917264) (lf 1318945) (lf 1318945)) (node (lf 12819292335) (lf 945844442500841494) (lf 12819292335) (lf 12819292335)) (node (lf 6241869901) (lf 1126008766681628692) (lf 6241869901) (lf 6241869901)) (lf 3383707))) (node (node (node (lf 11208417415) (lf 3457353) (lf 11208417415) (lf 11208417415)) (node (lf 11068532865974057410602) (lf 8855148809891132719132) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 129207314784459) (lf 7305550239107557474312) (lf 129207314784459) (lf 129207314784459)) (node (lf 132506789159081) (lf 1107970178647883802) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1187857) (lf 3277175) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 7379535385880762466334) (lf 33538661720085) (lf 33538661720085)) (node (lf 119861130453186) (lf 9224281838754483224584) (lf 119861130453186) (lf 119861130453186)) (node (lf 1080992568866095278) (lf 9076563787469136674854) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 1270064574955225115) (lf 963883583041880142) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 11585104751533025091626) (lf 88519813398536) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 8120901657) (lf 1044919782924828692) (lf 8120901657) (lf 8120901657)) (node (lf 68727731871803) (lf 1044943972181000260) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12081004709) (lf 7526983234382605828120) (lf 12081004709) (lf 12081004709)) (node (lf 96718788214909369626001440) (lf 945844442769276954) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832803997) (lf 1126035154961088532) (lf 14832803997) (lf 14832803997)) (lf 3424537))) (node (node (node (lf 110511187435657) (lf 3227987) (lf 110511187435657) (lf 110511187435657)) (node (lf 15906218149) (lf 7379535384781250838556) (lf 15906218149) (lf 15906218149)) (node (lf 15906480331) (lf 1107960283042840584) (lf 15906480331) (lf 15906480331)) (node (lf 15906726059) (lf 9224119724561060380708) (lf 15906726059) (lf 15906726059))) (node (node (lf 7674638256168252850312) (lf 3391869) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 65424767508519) (lf 8043735266125826129950) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206611) (lf 6272568603073497448462) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528305913909) (lf 7748542329347709157414) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 33537051025429) (lf 6641530507245635469328) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124085) (lf 88520216051726) (lf 4094124085) (lf 4094124085)) (node (lf 51133398212635) (lf 91264028819476) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727732019261) (lf 1062977062656868420) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1384489) (lf 6862972505321892069400) (lf 1384489) (lf 1384489)) (node (lf 5167980613) (lf 945846092506480676) (lf 5167980613) (lf 5167980613)) (node (lf 14967038111) (lf 9224119716864478986262) (lf 14967038111) (lf 14967038111)) (lf 3178789))) (node (node (node (lf 13624369291) (lf 3408225) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 8043735265026314502172) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448463) (lf 8707601867903835865096) (lf 14027448463) (lf 14027448463)) (node (lf 110016824881924623630434348) (lf 1107975676206022692) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 118209782161559) (lf 954870333587488792) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282290327) (lf 7896134297435675148328) (lf 12282290327) (lf 12282290327)) (node (lf 65426781003799) (lf 8560054940210190172174) (lf 65426781003799) (lf 65426781003799)) (node (lf 205616728432726) (lf 909820588183814186) (lf 205616728432726) (lf 205616728432726))) (node (node (lf 34636696838159) (lf 7379454313390888255504) (lf 34636696838159) (lf 34636696838159)) (node (lf 16980091061) (lf 8657600532) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139035) (lf 1107978974740693012) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846151871) (lf 9224434997425697816650) (lf 16846151871) (lf 16846151871))) (node (node (lf 128105521160359) (lf 7822239225953552613400) (lf 128105521160359) (lf 128105521160359)) (node (lf 8486466154191170060422) (lf 1044928582843695146) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1810649) (lf 8707754997987748134934) (lf 1810649) (lf 1810649)) (lf 3326251)))) (node (node (node (node (lf 303113) (lf 3473729) (lf 303113) (lf 303113)) (node (lf 1342130966965370923) (lf 6198817663272125448220) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1044949476249747592) (lf 1107994370789785670) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577781927) (lf 8560036932408750424090) (lf 16577781927) (lf 16577781927))) (node (node (lf 1216014782356914191) (lf 3342701) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 11879686313) (lf 7895990176750040891422) (lf 11879686313) (lf 11879686313)) (node (lf 16174948553) (lf 1098953083654275080) (lf 16174948553) (lf 16174948553)) (node (lf 16175128783) (lf 8707908128071660404772) (lf 16175128783) (lf 16175128783))) (node (node (lf 119309428007049) (lf 981891932693938220) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416622761) (lf 88521021857818) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571222) (lf 765694402843820052) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554793) (lf 8707809052178392956970) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270353) (lf 6420169582758764707864) (lf 270353) (lf 270353)) (node (lf 1564847) (lf 1125988427595989014) (lf 1564847) (lf 1564847)) (node (lf 8389369941) (lf 1098989367538040852) (lf 8389369941) (lf 8389369941)) (lf 3375377))) (node (node (node (lf 1122313) (lf 3260747) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 7379454319987958022172) (lf 130304007577771) (lf 130304007577771)) (node (lf 8634058124478159274122) (lf 675614712372822024) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080992019110232232) (lf 8560181047596826542106) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10035244966473436872712) (lf 3408249) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 11363716799950764670996) (lf 8043618172535514284062) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 64327672045651) (lf 738668406630416398) (lf 64327672045651) (lf 64327672045651)) (node (lf 13577380161132188794928) (lf 945847186716393510) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 120407194837147) (lf 981902379597906006) (lf 120407194837147) (lf 120407194837147)) (node (lf 16845873339) (lf 1044923633363648520) (lf 16845873339) (lf 16845873339)) (node (lf 16711885015) (lf 747687700647411732) (lf 16711885015) (lf 16711885015)) (node (lf 1702428286225432634) (lf 1126008766681628740) (lf 1702428286225432634) (lf 1702428286225432634))) (node (node (lf 161631296618535) (lf 8043492068447412797464) (lf 161631296618535) (lf 161631296618535)) (node (lf 1564833) (lf 1125988427864424474) (lf 1564833) (lf 1564833)) (node (lf 6376087639) (lf 7305649325995941199894) (lf 6376087639) (lf 6376087639)) (lf 3195163))) (node (node (node (lf 900803498022609030) (lf 3391829) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26941189349415) (lf 7896044218846057807900) (lf 26941189349415) (lf 26941189349415)) (node (lf 1695823) (lf 7305586267904576503816) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 7748398213060121411620) (lf 16846250187) (lf 16846250187))) (node (node (lf 46732801155093) (lf 3506557) (lf 46732801155093) (lf 46732801155093)) (node (lf 65425170161687) (lf 9298140884738121613342) (lf 65425170161687) (lf 65425170161687)) (node (lf 134154915848402) (lf 7305604285601620901902) (lf 134154915848402) (lf 134154915848402)) (node (lf 1675405039931916340) (lf 9076707902657212792870) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10478164998020239958042) (lf 7822122127965194256400) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4094074925) (lf 1044923633766301710) (lf 4094074925) (lf 4094074925)) (node (lf 52232909840411) (lf 1044926379994693652) (lf 52232909840411) (lf 52232909840411)) (node (lf 114852675792886373586534460) (lf 1126029657402867780) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 57727649128485) (lf 7822203197156533583896) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 765703206922960934) (lf 1630279) (lf 1630279)) (node (lf 778333) (lf 7748398205363540017174) (lf 778333) (lf 778333)) (lf 3260711))) (node (node (node (lf 13758603403) (lf 3514795) (lf 13758603403) (lf 13758603403)) (node (lf 11745452175) (lf 9150566931048665137180) (lf 11745452175) (lf 11745452175)) (node (lf 14966972615) (lf 6272640657369000624136) (lf 14966972615) (lf 14966972615)) (node (lf 132507057873069) (lf 8560181053094384680996) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118209782145159) (lf 878304192388087836) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802505322663) (lf 8855419035764380090414) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151174) (lf 891790796243107854) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 1098971775351947306) (lf 16712130791) (lf 16712130791))) (node (node (lf 86441664369572614550798350) (lf 8043555114444149587984) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9298010295745849426076) (lf 127550328414228) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138003407855819) (lf 115454224400404) (lf 138003407855819) (lf 138003407855819)) (lf 1056889)) (node (node (lf 101716168319113) (lf 9297978751853001097240) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964805) (lf 1125993376136511530) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777825) (lf 9224434968838395494422) (lf 1777825) (lf 1777825)) (lf 3506477)))) (node (node (node (node (lf 565285) (lf 3178821) (lf 565285) (lf 565285)) (node (lf 1053937981860438154) (lf 6715326497336932417564) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1663051) (lf 1126010968322555978) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 765696603612069914) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113810124972175) (lf 3482023) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686377) (lf 6862999530218191224862) (lf 16174686377) (lf 16174686377)) (node (lf 1522266157846528083) (lf 7748524298456525225992) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16174932143) (lf 9076861023945032040484) (lf 16174932143) (lf 16174932143))) (node (node (lf 7969822190145161576584) (lf 963877534855512118) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16711622825) (lf 725157614459142152) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 945838390622994452) (lf 1777753) (lf 1777753)) (node (lf 136905641238745) (lf 9076843012845057409066) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1319057) (lf 8043483061248158040088) (lf 1319057) (lf 1319057)) (node (lf 516145) (lf 747686059164614682) (lf 516145) (lf 516145)) (node (lf 8389369885) (lf 1062964968028782612) (lf 8389369885) (lf 8389369885)) (lf 3522833))) (node (node (node (lf 2751668233) (lf 3457357) (lf 2751668233) (lf 2751668233)) (node (lf 12684992683) (lf 6715398554930970476572) (lf 12684992683) (lf 12684992683)) (node (lf 59929625469003) (lf 765686706262409224) (lf 59929625469003) (lf 59929625469003)) (node (lf 7315742795) (lf 747687702660694052) (lf 7315742795) (lf 7315742795))) (node (node (lf 10035389090458612408328) (lf 3506553) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 12685058213) (lf 7527172388865490616350) (lf 12685058213) (lf 12685058213)) (node (lf 64327403610133) (lf 891790796242714638) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175177937) (lf 1107976775717650470) (lf 16175177937) (lf 16175177937))) (node (node (lf 102815008776331) (lf 6346364587667236257808) (lf 102815008776331) (lf 102815008776331)) (node (lf 16845889723) (lf 88520215658510) (lf 16845889723) (lf 16845889723)) (node (lf 14564368537) (lf 909817289648668692) (lf 14564368537) (lf 14564368537)) (node (lf 139105067032763) (lf 1098989367538040900) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 96218610196615) (lf 6420223625954293252120) (lf 96218610196615) (lf 96218610196615)) (node (lf 1515697) (lf 90164517175329) (lf 1515697) (lf 1515697)) (node (lf 6376054815) (lf 8707601875600417259542) (lf 6376054815) (lf 6376054815)) (lf 3326235))) (node (node (node (lf 1171595) (lf 3539287) (lf 1171595) (lf 1171595)) (node (lf 11142112670088899674126) (lf 9297996768450533867548) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 52232104534087) (lf 8559982879317617229832) (lf 52232104534087) (lf 52232104534087)) (node (lf 68727060930667) (lf 9076563786369625047076) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 30238650343447) (lf 963877532305375248) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639143) (lf 7379508369780556333096) (lf 12416639143) (lf 12416639143)) (node (lf 65426915254355) (lf 7305649321597894688782) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905641074869) (lf 9224317884044176670758) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 990895282853224602) (lf 9297861653864642740240) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8389107757) (lf 88521021014036) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694811) (lf 1125991174495322132) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067180221) (lf 7748542346939895201862) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 89464347826477860678565896) (lf 9297942723055982067736) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 179226167279687) (lf 891803996489564198) (lf 179226167279687) (lf 179226167279687)) (node (lf 761937) (lf 909809593067536406) (lf 761937) (lf 761937)) (lf 3457321))) (node (node (node (lf 13758734493) (lf 3228003) (lf 13758734493) (lf 13758734493)) (node (lf 7010555477762724118670) (lf 6641584558137745408030) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465229) (lf 7748380183268449107976) (lf 5436465229) (lf 5436465229)) (node (lf 139104396091597) (lf 9224263839749136498724) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 963870386017198214) (lf 878297595452440606) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3825655861) (lf 8043699252721969889338) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 1062927584633323534) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775308983) (lf 7748524317148222898218) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 105014032031887) (lf 7895990169053459496976) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341791) (lf 137449758998548) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675210) (lf 135247849619476) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3252619)) (node (node (lf 6789194545579406164104) (lf 8043618169236979400728) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57730333745223) (lf 111061479538756) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925351) (lf 7305649328194964455450) (lf 1925351) (lf 1925351)) (lf 3424565)))) (node (node (node (node (lf 13355786375) (lf 3227975) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416811) (lf 7600770212876601507868) (lf 59926672416811) (lf 59926672416811)) (node (lf 1486246156383649867) (lf 639585915219591176) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1621361843598065704) (lf 945840589646626842) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 7600842263877932630150) (lf 3277173) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1491124) (lf 6863008537417445982238) (lf 1491124) (lf 1491124)) (node (lf 120410953392339) (lf 8560199052099731406856) (lf 120410953392339) (lf 120410953392339)) (node (lf 1892559) (lf 765703200681836582) (lf 1892559) (lf 1892559))) (node (node (lf 50029859676187) (lf 981891933633462330) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638576050203) (lf 725164211529007112) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901717) (lf 84666958954516) (lf 8120901717) (lf 8120901717)) (node (lf 1121531563521802424) (lf 9224471008630530801706) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 99517413531813) (lf 6641539518842936737816) (lf 99517413531813) (lf 99517413531813)) (node (lf 1056829) (lf 891797393312587802) (lf 1056829) (lf 1056829)) (node (lf 16980353243) (lf 1099008059235991572) (lf 16980353243) (lf 16980353243)) (lf 3277079))) (node (node (node (lf 40134926016521) (lf 3457359) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304007577765) (lf 6862999529118679597084) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 945830694041583624) (lf 130306155323595) (lf 130306155323595)) (node (lf 7181262891) (lf 8560036937906308562980) (lf 7181262891) (lf 7181262891))) (node (node (lf 97316511015049) (lf 3219847) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702859460773) (lf 8043708244528061857822) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632852) (lf 1098956382188765198) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085497268139327664) (lf 8560181054193896308774) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 981886983952629915) (lf 7895891089861657165840) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16845856923) (lf 738678859104550926) (lf 16845856923) (lf 16845856923)) (node (lf 9150562459341049888920) (lf 1098968476816801812) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2072701) (lf 1062964968028782660) (lf 2072701) (lf 2072701))) (node (node (lf 1035927981531660455) (lf 7895963151853741735960) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1630403) (lf 891802894830452772) (lf 1630403) (lf 1630403)) (node (lf 1827035) (lf 7305658333195195957270) (lf 1827035) (lf 1827035)) (lf 3473693))) (node (node (node (lf 10403045515) (lf 3539291) (lf 10403045515) (lf 10403045515)) (node (lf 97318524477583) (lf 9298077833243826683932) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322848423588720623686) (lf 7305649318299359805448) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 68726792233005) (lf 945846087204765732) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1252030385236410391) (lf 878297595049787416) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 135802102669479) (lf 7822320299542938452008) (lf 135802102669479) (lf 135802102669479)) (node (lf 65427317907539) (lf 7748380186566983991310) (lf 65427317907539) (lf 65427317907539)) (node (lf 136355885252788) (lf 9003074048749571244070) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 52228882915351) (lf 7895918111459421437968) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685107357) (lf 91270269943828) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357895706) (lf 945849385739436052) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1139544861982818492) (lf 9224281872839343685702) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 128104447402149) (lf 7896017195049270280216) (lf 128104447402149) (lf 128104447402149)) (node (lf 118210990497927) (lf 1107976778603741222) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827037) (lf 1125982378402545686) (lf 1827037) (lf 1827037)) (lf 3195179))) (node (node (node (lf 112161730035850) (lf 3178857) (lf 112161730035850) (lf 112161730035850)) (node (lf 7583703087) (lf 7527028273677414498334) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 7453250292487068925960) (lf 5436416017) (lf 5436416017)) (node (lf 1135039063399416012) (lf 9002920925262728740900) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 48929945346069) (lf 963877533244899358) (lf 48929945346069) (lf 48929945346069)) (node (lf 8120639541) (lf 8043744288718243676218) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068499) (lf 7453376396575170412558) (lf 135804653068499) (lf 135804653068499)) (node (lf 2039929) (lf 9076689890457726533674) (lf 2039929) (lf 2039929))) (node (node (lf 8191075032088930599054) (lf 7822257235954015617040) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325111) (lf 765700457405693974) (lf 12819325111) (lf 12819325111)) (node (lf 9224362949183415074970) (lf 1044943972181000212) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3449251)) (node (node (lf 8560118009301034123400) (lf 9150485864056349065240) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527527676485877768) (lf 127554154201156) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908967) (lf 8707601877799440515098) (lf 1908967) (lf 1908967)) (lf 3391803))))) (node (node (node (node (node (lf 1597579) (lf 3375425) (lf 1597579) (lf 1597579)) (node (lf 10994736881380318609451) (lf 9150512885654113337368) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 128107668906121) (lf 1044943972181000225) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892551) (lf 7305658335394219212826) (lf 1892551) (lf 1892551))) (node (node (lf 43433863553039) (lf 3178861) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702697) (lf 8043555122140730982430) (lf 11879702697) (lf 11879702697)) (node (lf 14027448465) (lf 945830694041976840) (lf 14027448465) (lf 14027448465)) (node (lf 1974507) (lf 9002956954059747770404) (lf 1974507) (lf 1974507))) (node (node (lf 84628054252200188107194376) (lf 981891932425502760) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416639145) (lf 88519813898248) (lf 12416639145) (lf 12416639145)) (node (lf 135804116066455) (lf 8560235084195285319694) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950812216) (lf 9076707904856236048426) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270367) (lf 7896134284241535614992) (lf 270367) (lf 270367)) (node (lf 12819292319) (lf 1062938032812687382) (lf 12819292319) (lf 12819292319)) (node (lf 8389369947) (lf 945866977925742612) (lf 8389369947) (lf 8389369947)) (lf 3211535))) (node (node (node (lf 13355901063) (lf 3162443) (lf 13355901063) (lf 13355901063)) (node (lf 11068532865974057410596) (lf 9150296715071022415900) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 120410416439435) (lf 7748272096877392019464) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835670185) (lf 1125984577425801242) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 26939175854089) (lf 3309943) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987297813) (lf 7600896314765679738910) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 8560235080896750436360) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 9224137740059081523238) (lf 1974385) (lf 1974385))) (node (node (lf 1270064576834273307) (lf 963886881576763476) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 11585104751533025091610) (lf 891801246032773128) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 103972048106303450790821912) (lf 1098962979258581012) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1702428837122228314) (lf 1062958370958917700) (lf 1702428837122228314) (lf 1702428837122228314))) (node (node (lf 1368103) (lf 7600770210677578252312) (lf 1368103) (lf 1368103)) (node (lf 1564861) (lf 1044923634571608090) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 6125057705276382412822) (lf 16980353229) (lf 16980353229)) (lf 3473689))) (node (node (node (lf 110512261177481) (lf 3277139) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906349229) (lf 7527109337371195686940) (lf 15906349229) (lf 15906349229)) (node (lf 15906513101) (lf 1125974681820758024) (lf 15906513101) (lf 15906513101)) (node (lf 2056427) (lf 765702101170208804) (lf 2056427) (lf 2056427))) (node (node (lf 1946361877) (lf 3416479) (lf 1946361877) (lf 1946361877)) (node (lf 65424767508503) (lf 8043744273325080887326) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269854716114) (lf 675618013994729486) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727329169461) (lf 8560199068592405823526) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 51129237069845) (lf 6862891436130552741904) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094124077) (lf 891801246435426318) (lf 4094124077) (lf 4094124077)) (node (lf 67626206978075) (lf 891803990382395412) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727329366109) (lf 1108013059601662020) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 22542605918217) (lf 7379481339386699038744) (lf 22542605918217) (lf 22542605918217)) (node (lf 5704851525) (lf 945846090358997028) (lf 5704851525) (lf 5704851525)) (node (lf 1827023) (lf 765694404588814358) (lf 1827023) (lf 1827023)) (lf 3162407))) (node (node (node (lf 13624500363) (lf 3440993) (lf 13624500363) (lf 13624500363)) (node (lf 11745452199) (lf 9298113862040845713436) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 9002749773083725561864) (lf 13893198023) (lf 13893198023)) (node (lf 13429788191944845393964) (lf 1125990074983940132) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 100615985488007) (lf 963877532842246168) (lf 100615985488007) (lf 100615985488007)) (node (lf 16577388711) (lf 8043618180232095678508) (lf 16577388711) (lf 16577388711)) (node (lf 52232641372183) (lf 8707628892800135020558) (lf 52232641372183) (lf 52232641372183)) (node (lf 205616728432694) (lf 945849385739649066) (lf 205616728432694) (lf 205616728432694))) (node (node (lf 52228882882575) (lf 7895963147455695224848) (lf 52228882882575) (lf 52228882882575)) (node (lf 12684992669) (lf 108862456250388) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066955) (lf 1125993373518610452) (lf 122610245066955) (lf 122610245066955)) (node (lf 2023615) (lf 9224471026222716846154) (lf 2023615) (lf 2023615))) (node (node (lf 128104447402121) (lf 7896026202248525037592) (lf 128104447402121) (lf 128104447402121)) (node (lf 8486466157489704943750) (lf 1062942981353209898) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1810641) (lf 9002902903167637831702) (lf 1810641) (lf 1810641)) (lf 3391789)))) (node (node (node (node (lf 565257) (lf 3506497) (lf 565257) (lf 565257)) (node (lf 102816082665643) (lf 6346391615862070296604) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044953874296258696) (lf 945866983227408458) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15503777959) (lf 8707610884998695272474) (lf 15503777959) (lf 15503777959))) (node (node (lf 1216014783430770703) (lf 3285391) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11879686289) (lf 8043564129339985739806) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 1107960283043233800) (lf 16174948497) (lf 16174948497)) (node (lf 16175128751) (lf 9076843009546522525732) (lf 16175128751) (lf 16175128751))) (node (node (lf 828750302635278472) (lf 954870335063883822) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622745) (lf 91270270689318) (lf 12416622745) (lf 12416622745)) (node (lf 9076770979996205891734) (lf 82467935666196) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775456473) (lf 9002956957358282653738) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1319071) (lf 6862891440528599253016) (lf 1319071) (lf 1319071)) (node (lf 1564831) (lf 738675003700289562) (lf 1564831) (lf 1564831)) (node (lf 6241820701) (lf 1107996566926999572) (lf 6241820701) (lf 6241820701)) (lf 3440913))) (node (node (node (lf 1677860873) (lf 3293515) (lf 1677860873) (lf 1677860873)) (node (lf 103915460059301) (lf 8043537106642709839900) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 693629111150739464) (lf 1679437) (lf 1679437)) (node (lf 1117020816129196200) (lf 9002902905366661087258) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10035389081661512728584) (lf 3424633) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 93091568025198314593222676) (lf 8855274911780210950174) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135158341) (lf 747675606019375118) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577380161131920359472) (lf 1044926379994939430) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 102814874558603) (lf 1080981571400237142) (lf 102814874558603) (lf 102814874558603)) (node (lf 138001394393243) (lf 1098966828892192776) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384921) (lf 765702099425329172) (lf 14564384921) (lf 14564384921)) (node (lf 16980599019) (lf 945866977925742660) (lf 16980599019) (lf 16980599019))) (node (node (lf 161631833489447) (lf 8855148807692109463576) (lf 161631833489447) (lf 161631833489447)) (node (lf 1548473) (lf 747687708901818404) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 7453223278585886048278) (lf 6376087631) (lf 6376087631)) (lf 3244315))) (node (node (node (lf 900812294115631238) (lf 3424597) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 26941189349391) (lf 8043618171436002656284) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523139655) (lf 6051225685288554807304) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250155) (lf 8560054952304818077732) (lf 16846250155) (lf 16846250155))) (node (node (lf 5704491029) (lf 3539325) (lf 5704491029) (lf 5704491029)) (node (lf 65424633159703) (lf 9298239963929923944478) (lf 65424633159703) (lf 65424633159703)) (node (lf 134155184283858) (lf 8559982882616152113166) (lf 134155184283858) (lf 134155184283858)) (node (lf 1675407238955171892) (lf 9224281855247157641254) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 10478164998020239958036) (lf 8043483056850111528976) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 4094074909) (lf 1107974028549603342) (lf 4094074909) (lf 4094074909)) (node (lf 67626341195803) (lf 1062940778772611092) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067245805) (lf 1108019656671526980) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 57728185999397) (lf 7895990173451506008088) (lf 57728185999397) (lf 57728185999397)) (node (lf 47834058006599) (lf 91264028819489) (lf 47834058006599) (lf 47834058006599)) (node (lf 778321) (lf 8707628897198181531670) (lf 778321) (lf 778321)) (lf 3309863))) (node (node (node (lf 13758734475) (lf 3539297) (lf 13758734475) (lf 13758734475)) (node (lf 12819226791) (lf 9298140883638609985564) (lf 12819226791) (lf 12819226791)) (node (lf 13893165199) (lf 747672309497905160) (lf 13893165199) (lf 13893165199)) (node (lf 139104127639757) (lf 8707755005684329529380) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 819742003801809030) (lf 954870333855924252) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 135801968320663) (lf 8043618184630142189620) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 909805195021025294) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 1107978974740906026) (lf 16712130775) (lf 16712130775))) (node (node (lf 86441664369572614550765582) (lf 9297933711458680799248) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564735) (lf 127554154201108) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 127550328700948) (lf 120410684874907) (lf 120410684874907)) (lf 1056881)) (node (node (lf 128105521160357) (lf 7379535382582227583000) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 108856349327393) (lf 57729259987013) (lf 57729259987013)) (node (lf 1712289) (lf 6125057707475405668378) (lf 1712289) (lf 1712289)) (lf 3522861)))) (node (node (node (node (lf 9597689991) (lf 3293509) (lf 9597689991) (lf 9597689991)) (node (lf 1053944578930204810) (lf 6862900449926877265948) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 50033081294923) (lf 1044950573076250706) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361844068098120) (lf 7305676349792728727578) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 113810124955783) (lf 3506545) (lf 113810124955783) (lf 113810124955783)) (node (lf 16174686353) (lf 7600869293167915466782) (lf 16174686353) (lf 16174686353)) (node (lf 185823237144659) (lf 8707754990291166740488) (lf 185823237144659) (lf 185823237144659)) (node (lf 1925327) (lf 9224434976534976888868) (lf 1925327) (lf 1925327))) (node (node (lf 972878685320454280) (lf 981891933365026870) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16711622809) (lf 88519813005320) (lf 16711622809) (lf 16711622809)) (node (lf 5973401685) (lf 1125982378402168852) (lf 5973401685) (lf 5973401685)) (node (lf 136905641238713) (lf 9224416965435002257450) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1351717) (lf 6198817661073102192664) (lf 1351717) (lf 1351717)) (node (lf 1056831) (lf 765700457674129434) (lf 1056831) (lf 1056831)) (node (lf 105181121517887267174711324) (lf 1098993765584617492) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 3162391))) (node (node (node (lf 4899282953) (lf 3490125) (lf 4899282953) (lf 4899282953)) (node (lf 130304812884139) (lf 6862972507520915324956) (lf 130304812884139) (lf 130304812884139)) (node (lf 12249052440094493458500) (lf 74771354255368) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7315742763) (lf 7305658340891777351716) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956873) (lf 3539321) (lf 9731956873) (lf 9731956873)) (node (lf 16443220149) (lf 7600959365160463040542) (lf 16443220149) (lf 16443220149)) (node (lf 64327672045589) (lf 909805195020632078) (lf 64327672045589) (lf 64327672045589)) (node (lf 16175177905) (lf 1125991174495567910) (lf 16175177905) (lf 16175177905))) (node (node (lf 120409073901723) (lf 6420151563962208682000) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001528610971) (lf 725162012908371982) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885001) (lf 945846087204503572) (lf 16711885001) (lf 16711885001)) (node (lf 16846250171) (lf 1107996566926999620) (lf 16846250171) (lf 16846250171))) (node (node (lf 127005338443943) (lf 6715371531134182948888) (lf 127005338443943) (lf 127005338443943)) (node (lf 1515681) (lf 90170758561828) (lf 1515681) (lf 1515681)) (node (lf 6375989279) (lf 9076536757075279380502) (lf 6375989279) (lf 6375989279)) (lf 3375389))) (node (node (node (lf 1269899) (lf 3211609) (lf 1269899) (lf 1269899)) (node (lf 11142112670088899641358) (lf 8043681221830785957916) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 43435743043599) (lf 6125057697579801018376) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930637) (lf 9224137738959569895460) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 47830836387863) (lf 981891930814890000) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639127) (lf 7379517376979811090472) (lf 12416639127) (lf 12416639127)) (node (lf 48934106587159) (lf 7453223274187839537166) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104664330421) (lf 9003056034351061729318) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302559) (lf 6862900443329807499280) (lf 1302559) (lf 1302559)) (node (lf 8389107741) (lf 90170758299668) (lf 8389107741) (lf 8389107741)) (node (lf 67626072629275) (lf 93463052107796) (lf 67626072629275) (lf 67626072629275)) (node (lf 1139548161054703804) (lf 8560199086184591867974) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 97318121824421) (lf 6715425574329711493144) (lf 97318121824421) (lf 97318121824421)) (node (lf 179226167328839) (lf 909818394999078950) (lf 179226167328839) (lf 179226167328839)) (node (lf 1056861) (lf 945838390623371286) (lf 1056861) (lf 1056861)) (lf 3506473))) (node (node (node (lf 94568470151306) (lf 3260771) (lf 94568470151306) (lf 94568470151306)) (node (lf 3288719405) (lf 6715371534432717832222) (lf 3288719405) (lf 3288719405)) (node (lf 5436465225) (lf 8560036922513145774088) (lf 5436465225) (lf 5436465225)) (node (lf 139104396091565) (lf 7748542328248197529636) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 963870386419851398) (lf 878304192522305566) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3825655833) (lf 8043708259921224646714) (lf 3825655833) (lf 3825655833)) (node (lf 119311441649815) (lf 1098956382189158414) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 8560181056392919564330) (lf 16577650871) (lf 16577650871))) (node (node (lf 122606218076303) (lf 6862999522521609830416) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228309039) (lf 725164212468531222) (lf 4228309039) (lf 4228309039)) (node (lf 8191345281055680184474) (lf 137447141310484) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3285391)) (node (node (lf 8560118009301034123428) (lf 7600959361861928157208) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259986953) (lf 115454224400417) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892547) (lf 7453223280784909303834) (lf 1892547) (lf 1892547)) (lf 3359031)))) (node (node (node (node (lf 10134610055) (lf 3260743) (lf 10134610055) (lf 10134610055)) (node (lf 59926403964965) (lf 7822131141761518780444) (lf 59926403964965) (lf 59926403964965)) (node (lf 1486246157188956235) (lf 5534662808028219293704) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 128108608430249) (lf 1044919782925172762) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7600842271574581174410) (lf 3309941) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1523892) (lf 7896026205547059920926) (lf 1523892) (lf 1523892)) (node (lf 981902380739748034) (lf 8707773004689676255240) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1892527) (lf 7305676356389798494246) (lf 1892527) (lf 1892527))) (node (node (lf 50031738724379) (lf 963880284506996808) (lf 50031738724379) (lf 50031738724379)) (node (lf 67624193450027) (lf 738678858701897736) (lf 67624193450027) (lf 67624193450027)) (node (lf 5973385241) (lf 891797393312530452) (lf 5973385241) (lf 5973385241)) (node (lf 1121531562716496056) (lf 9224480015829785559082) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 98967590600869) (lf 6715326495137909162008) (lf 98967590600869) (lf 98967590600869)) (node (lf 466993) (lf 891801247240732698) (lf 466993) (lf 466993)) (node (lf 14832853149) (lf 1108015258624950292) (lf 14832853149) (lf 14832853149)) (lf 3293463))) (node (node (node (lf 40134926082057) (lf 3539279) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906250925) (lf 8043591149838238384156) (lf 15906250925) (lf 15906250925)) (node (lf 14027432139) (lf 1044909887320129544) (lf 14027432139) (lf 14027432139)) (node (lf 1941739) (lf 8707610890496253411364) (lf 1941739) (lf 1941739))) (node (node (lf 114908697059465) (lf 3244411) (lf 114908697059465) (lf 114908697059465)) (node (lf 1098981675520925860) (lf 8855364983772758523934) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 102762974726246480931749908) (lf 1107963581577723918) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007157) (lf 8707755006783841157158) (lf 2007157) (lf 2007157))) (node (node (lf 981886983818403978) (lf 5829873768000938803216) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 138001260044443) (lf 738668412871671822) (lf 138001260044443) (lf 138001260044443)) (node (lf 1794139) (lf 1107975676205760532) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 1098993765584617540) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1035923583082487942) (lf 7600833261072361553944) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1663171) (lf 909817295487451172) (lf 1663171) (lf 1663171)) (node (lf 14967070879) (lf 7748380190965030502422) (lf 14967070879) (lf 14967070879)) (lf 3490077))) (node (node (node (lf 11476787339) (lf 3178845) (lf 11476787339) (lf 11476787339)) (node (lf 11879702695) (lf 7896134290838605381660) (lf 11879702695) (lf 11879702695)) (node (lf 12322848423588720590862) (lf 7453223270889304653832) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13429788193594314408012) (lf 1044925280483311652) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1252047977422454807) (lf 878300893584719896) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819292327) (lf 7896107275837910876200) (lf 12819292327) (lf 12819292327)) (node (lf 52232641470487) (lf 8560036925811680657422) (lf 52232641470487) (lf 52232641470487)) (node (lf 138554908508340) (lf 9224434977634488516646) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 34636696870927) (lf 8043492064049366286352) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091067) (lf 93469293232148) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439179) (lf 1044928579017981972) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056439) (lf 8560235114981610897478) (lf 2056439) (lf 2056439))) (node (node (lf 97318121824393) (lf 7379517368183718068248) (lf 97318121824393) (lf 97318121824393)) (node (lf 118211393151111) (lf 93469293445162) (lf 118211393151111) (lf 118211393151111)) (node (lf 1827033) (lf 7453376400973216923670) (lf 1827033) (lf 1827033)) (lf 3244331))) (node (node (node (lf 112161730035856) (lf 3211625) (lf 112161730035856) (lf 112161730035856)) (node (lf 3288702993) (lf 7600815249972386922526) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 8707628889501600137224) (lf 7583965201) (lf 7583965201)) (node (lf 1135039063399415980) (lf 9076707901557701165092) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 48929945346057) (lf 981891931754414110) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825541145) (lf 8855419042361449857082) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631447) (lf 7748524301755060109326) (lf 122609976631447) (lf 122609976631447)) (node (lf 66528440393833) (lf 9224263843047671382058) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8191210140627843104918) (lf 8043618164838932889616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325103) (lf 88520752922646) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956382669815962) (lf 1062958370958917652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3482023)) (node (node (lf 8560118009301034107016) (lf 9298059816646293913624) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485861384) (lf 129753177489476) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 9076536759274302636058) (lf 16577798375) (lf 16577798375)) (lf 3440955))))) (node (node (node (node (node (lf 13020250246) (lf 3408193) (lf 13020250246) (lf 13020250246)) (node (lf 1342130966160048171) (lf 7896161310237346398232) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1044953874766045382) (lf 1044943976006484038) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1892519) (lf 7453232287984164061210) (lf 1892519) (lf 1892519))) (node (node (lf 43433863667727) (lf 3244397) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702673) (lf 6862972508620426952734) (lf 11879702673) (lf 11879702673)) (node (lf 14027432137) (lf 1044909887320522760) (lf 14027432137) (lf 14027432137)) (node (lf 16175161519) (lf 9076743930354720194596) (lf 16175161519) (lf 16175161519))) (node (node (lf 101715094462601) (lf 954870334929666092) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639129) (lf 88520216551438) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571270) (lf 738672804676943892) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445145505848) (lf 9224281857446180896810) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270365) (lf 8043708236831480463376) (lf 270365) (lf 270365)) (node (lf 1564855) (lf 1098966829831716886) (lf 1564855) (lf 1564855)) (node (lf 6241869853) (lf 1044946171204288532) (lf 6241869853) (lf 6241869853)) (lf 3244303))) (node (node (node (lf 13356032135) (lf 3195211) (lf 13356032135) (lf 13356032135)) (node (lf 97318390292645) (lf 9297870667660967264284) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634004080183119200394) (lf 8559928836122088685576) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117024664621465800) (lf 7453376403172240179226) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 44531361898505) (lf 3342711) (lf 44531361898505) (lf 44531361898505)) (node (lf 11363464596172608667668) (lf 7822257243650597011486) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 48933972369477) (lf 9224434961141814099976) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129722695761) (lf 891803990382641190) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1270064576834289691) (lf 981901280086278228) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685107371) (lf 909815644542287880) (lf 12685107371) (lf 12685107371)) (node (lf 14564384981) (lf 1107970178647539732) (lf 14564384981) (lf 14564384981)) (node (lf 1702428837122228282) (lf 1098987168514752580) (lf 1702428837122228282) (lf 1702428837122228282))) (node (node (lf 30239724216359) (lf 7822131139562495524888) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564857) (lf 1062938033081122842) (lf 1564857) (lf 1564857)) (node (lf 14832738461) (lf 6272631657866327261206) (lf 14832738461) (lf 14832738461)) (lf 3490073))) (node (node (node (lf 110512261243017) (lf 3293523) (lf 110512261243017) (lf 110512261243017)) (node (lf 8707709976289488486564) (lf 7600896313666168111132) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906611405) (lf 6051207670890045292552) (lf 15906611405) (lf 15906611405)) (node (lf 1925323) (lf 7305676355290286866468) (lf 1925323) (lf 1925323))) (node (node (lf 29139004497941) (lf 3441021) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638307581975) (lf 8855419026968287068190) (lf 34638307581975) (lf 34638307581975)) (node (lf 120960776315090) (lf 6051225688587089690638) (lf 120960776315090) (lf 120960776315090)) (node (lf 1675407239156768852) (lf 8707773021182350671910) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 10478020867438799962132) (lf 7526974222785304559632) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4094124061) (lf 909815644944941070) (lf 4094124061) (lf 4094124061)) (node (lf 52232909905995) (lf 909818389160312852) (lf 52232909905995) (lf 52232909905995)) (node (lf 114852675792889672658288700) (lf 1126027458379579460) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 57727112241189) (lf 7527055291976643887128) (lf 57727112241189) (lf 57727112241189)) (node (lf 5704884293) (lf 1107975679092113444) (lf 5704884293) (lf 5704884293)) (node (lf 14966972575) (lf 7305676347593705472022) (lf 14966972575) (lf 14966972575)) (lf 3211559))) (node (node (node (lf 11611021451) (lf 3473761) (lf 11611021451) (lf 11611021451)) (node (lf 105015105904783) (lf 8043744272225569259548) (lf 105015105904783) (lf 105015105904783)) (node (lf 113813078204559) (lf 9076536749378697986056) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314162220) (lf 7453376408669798318116) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 118208171532423) (lf 981891931351760920) (lf 118208171532423) (lf 118208171532423)) (node (lf 16577388695) (lf 8043618181331607306286) (lf 16577388695) (lf 16577388695)) (node (lf 65427317907479) (lf 9076563774274997141518) (lf 65427317907479) (lf 65427317907479)) (node (lf 1684412239320891446) (lf 1044928579018194986) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 86441664234464075638292494) (lf 6862963493724590800912) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 16980091053) (lf 111061479538708) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356819) (lf 108856349327380) (lf 138003676356819) (lf 138003676356819)) (node (lf 137455464071358) (lf 9224480033421971603530) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 97318121808009) (lf 8043600154838469885976) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 1098971778372239402) (lf 1646665) (lf 1646665)) (node (lf 1810593) (lf 9076689879462610255894) (lf 1810593) (lf 1810593)) (lf 3440941)))) (node (node (node (node (lf 303125) (lf 3522881) (lf 303125) (lf 303125)) (node (lf 837765199746654346) (lf 6420178592157042720796) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8560262142083443769480) (lf 1044946175029739594) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 9002758790178584969242) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365063) (lf 3408241) (lf 87420906365063) (lf 87420906365063)) (node (lf 16174686381) (lf 8855220868584682405918) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 1125974681821151240) (lf 1728595) (lf 1728595)) (node (lf 1974479) (lf 9224416962136467374116) (lf 1974479) (lf 1974479))) (node (node (lf 972865490711134344) (lf 963877534318641198) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16711622837) (lf 134151224172660) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061472918) (lf 891795194289242132) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775456441) (lf 9076743933653255077930) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1319069) (lf 7379400274593406222360) (lf 1319069) (lf 1319069)) (node (lf 516157) (lf 738678859909857306) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 1126010965704917012) (lf 8389369933) (lf 8389369933)) (lf 3457297))) (node (node (node (lf 2751602697) (lf 3342667) (lf 2751602697) (lf 2751602697)) (node (lf 11611234469) (lf 6862963500321660567580) (lf 11611234469) (lf 11611234469)) (node (lf 59928820162635) (lf 738665108095533064) (lf 59928820162635) (lf 59928820162635)) (node (lf 1925227) (lf 9224263834251578359834) (lf 1925227) (lf 1925227))) (node (node (lf 10035389090458612408334) (lf 3449251) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12416622757) (lf 9150422816960100646942) (lf 12416622757) (lf 12416622757)) (node (lf 46734814781461) (lf 765690004797292558) (lf 46734814781461) (lf 46734814781461)) (node (lf 111225898279994892218925104) (lf 1062940778772856870) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 120407060603019) (lf 1080983770423492698) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819325099) (lf 1107974028146950152) (lf 12819325099) (lf 12819325099)) (node (lf 14564368585) (lf 90164517175316) (lf 14564368585) (lf 14564368585)) (node (lf 16980599003) (lf 1044946171204288580) (lf 16980599003) (lf 16980599003))) (node (node (lf 161631833538599) (lf 9150296712871999160344) (lf 161631833538599) (lf 161631833538599)) (node (lf 1548465) (lf 747687706754334756) (lf 1548465) (lf 1548465)) (node (lf 6376087583) (lf 7748371183765775745046) (lf 6376087583) (lf 6376087583)) (lf 3277083))) (node (node (node (lf 900812294652502150) (lf 3359063) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 25841409253391) (lf 8855274910680699322396) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523139599) (lf 693629113969360904) (lf 44535523139599) (lf 44535523139599)) (node (lf 15772246187) (lf 8707628904894762926116) (lf 15772246187) (lf 15772246187))) (node (node (lf 5704687637) (lf 3383707) (lf 5704687637) (lf 5704687637)) (node (lf 11437260579666835849238) (lf 9298275992726942973982) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 134155184308437) (lf 9002704740385986658318) (lf 134155184308437) (lf 134155184308437)) (node (lf 139104933028053) (lf 9002956955159259398182) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12684861595) (lf 8855139796094808195088) (lf 12684861595) (lf 12684861595)) (node (lf 8389107765) (lf 1125988427059118094) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694859) (lf 1098969576328445972) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245789) (lf 1126034055449444420) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 57727112224777) (lf 8043564126041450856472) (lf 57727112224777) (lf 57727112224777)) (node (lf 1468220762757857351) (lf 91270270189606) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1056863) (lf 9224137731262988501014) (lf 1056863) (lf 1056863)) (lf 3326247))) (node (node (node (lf 11611119761) (lf 3162467) (lf 11611119761) (lf 11611119761)) (node (lf 11745419407) (lf 6346436652957855711262) (lf 11745419407) (lf 11745419407)) (node (lf 14966972559) (lf 7305658325498614562824) (lf 14966972559) (lf 14966972559)) (node (lf 139104127639725) (lf 9002902910864219226148) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 963857191877664902) (lf 981891931620196380) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9076653869361651826838) (lf 8043618185729653817398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 945833992576860174) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130743) (lf 1125993373518823466) (lf 16712130743) (lf 16712130743))) (node (node (lf 87421577519247) (lf 7379481334988652527632) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341815) (lf 129753177489428) (lf 4228341815) (lf 4228341815)) (node (lf 138003407855771) (lf 129749620391956) (lf 138003407855771) (lf 138003407855771)) (lf 3187075)) (node (node (lf 128104447385737) (lf 7600896311467144855576) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 108862456250436) (lf 40136939708425) (lf 40136939708425)) (node (lf 999920078052524192) (lf 6272631660065350516762) (lf 999920078052524192) (lf 999920078052524192)) (lf 3359023)))) (node (node (node (node (lf 10134560903) (lf 3162439) (lf 10134560903) (lf 10134560903)) (node (lf 1053944579064422538) (lf 7379409283991684235292) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 58829979639883) (lf 1108000967859552338) (lf 58829979639883) (lf 58829979639883)) (node (lf 1621361844068098088) (lf 891797393312874522) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 6420178585566483398790) (lf 3539313) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12550856885) (lf 8043591150937750011934) (lf 12550856885) (lf 12550856885)) (node (lf 185823505580115) (lf 9002902895471056437256) (lf 185823505580115) (lf 185823505580115)) (node (lf 1925295) (lf 9224471005331995918372) (lf 1925295) (lf 1925295))) (node (node (lf 1269787) (lf 954870335869190202) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 725162012505718792) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 738675003700232212) (lf 5973401673) (lf 5973401673)) (node (lf 136905641107641) (lf 9076861027243566923818) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3020234789) (lf 6346391613663047041048) (lf 3020234789) (lf 3020234789)) (node (lf 499769) (lf 84666959011866) (lf 499769) (lf 499769)) (node (lf 14832853205) (lf 1126015363751493652) (lf 14832853205) (lf 14832853205)) (lf 3211543))) (node (node (node (lf 22541666230281) (lf 3359055) (lf 22541666230281) (lf 22541666230281)) (node (lf 15906218155) (lf 7600842270470639566876) (lf 15906218155) (lf 15906218155)) (node (lf 12249124504285802504266) (lf 891787497707831304) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 8255266891) (lf 7453232293481722200100) (lf 8255266891) (lf 8255266891))) (node (node (lf 11879456911) (lf 3187075) (lf 11879456911) (lf 11879456911)) (node (lf 16443154597) (lf 8043681222930297585694) (lf 16443154597) (lf 16443154597)) (node (lf 64327135043605) (lf 945833992576466958) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175145169) (lf 7453376409769309945894) (lf 16175145169) (lf 16175145169))) (node (node (lf 837756402579759242) (lf 6862873421732043227152) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12550758555) (lf 725164211931660302) (lf 12550758555) (lf 12550758555)) (node (lf 14564270233) (lf 1044925280483049492) (lf 14564270233) (lf 14564270233)) (node (lf 16846119099) (lf 1126010965704917060) (lf 16846119099) (lf 16846119099))) (node (node (lf 100616656707719) (lf 7379454317788934766616) (lf 100616656707719) (lf 100616656707719)) (node (lf 1450145) (lf 891802890870751265) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 9224110709665224228886) (lf 14967070935) (lf 14967070935)) (lf 3391773))) (node (node (node (lf 1400971) (lf 3359067) (lf 1400971) (lf 1400971)) (node (lf 97318524510351) (lf 7822338307344378200092) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232104534031) (lf 6272631650169745866760) (lf 52232104534031) (lf 52232104534031)) (node (lf 68727060930605) (lf 891802890871013412) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47832447000599) (lf 1135014318145765392) (lf 47832447000599) (lf 47832447000599)) (node (lf 16577405111) (lf 8043618178033072422952) (lf 16577405111) (lf 16577405111)) (node (lf 65426915254343) (lf 7748371179367729233934) (lf 65426915254343) (lf 65426915254343)) (node (lf 138555110105300) (lf 9076843010646034153510) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 17044242358287) (lf 7379409277394614468624) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685107381) (lf 90168610816020) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825608357357961290) (lf 891806189405683732) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1139548161054572732) (lf 8707773038774536716358) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 101716168335525) (lf 7379508360984463310872) (lf 101716168335525) (lf 101716168335525)) (node (lf 118211393167559) (lf 945847192018108454) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056857) (lf 1044917583901917206) (lf 1056857) (lf 1056857)) (lf 3522857))) (node (node (node (lf 112160656195722) (lf 3309923) (lf 112160656195722) (lf 112160656195722)) (node (lf 3288719401) (lf 6862945487022662680606) (lf 3288719401) (lf 3288719401)) (node (lf 5436465169) (lf 9224119709167897591816) (lf 5436465169) (lf 5436465169)) (node (lf 132507057627309) (lf 8560199067492894195748) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1253401) (lf 918841536971112478) (lf 1253401) (lf 1253401)) (node (lf 8120639543) (lf 7896161328929044070458) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415255) (lf 1107963581578117134) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805189939383) (lf 8707755008982864412714) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 105014031999119) (lf 7896026197850478526480) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309023) (lf 738678859641421846) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029675162) (lf 909835981346619412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3350935)) (node (node (lf 8560081976655523119240) (lf 7822320290746845429784) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729796874309) (lf 115459526115396) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925315) (lf 7748371185964799000602) (lf 1925315) (lf 1925315)) (lf 3506487)))) (node (node (node (node (lf 11208351879) (lf 3293511) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723179) (lf 7895918118056491204636) (lf 59927477723179) (lf 59927477723179)) (node (lf 1486246157188972619) (lf 6051171642093026263048) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 136905372803273) (lf 1062934181703090202) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7600842271574581174406) (lf 3211639) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1523894) (lf 8043600158137004769310) (lf 1523894) (lf 1523894)) (node (lf 117661972979906) (lf 9002920909869565952008) (lf 117661972979906) (lf 117661972979906)) (node (lf 15503843503) (lf 7453250308979743342630) (lf 15503843503) (lf 15503843503))) (node (node (lf 50031738740763) (lf 954875284275494988) (lf 50031738740763) (lf 50031738740763)) (node (lf 67624193450011) (lf 747686057956655112) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901705) (lf 909811792090447892) (lf 8120901705) (lf 8120901705)) (node (lf 1121530463204868280) (lf 909835981346619460) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 11544101029) (lf 6862900447727854010392) (lf 11544101029) (lf 11544101029)) (node (lf 1056825) (lf 891797397272313882) (lf 1056825) (lf 1056825)) (node (lf 14832804045) (lf 1126029657402867732) (lf 14832804045) (lf 14832804045)) (lf 3326231))) (node (node (node (lf 92918464454791) (lf 3162451) (lf 92918464454791) (lf 92918464454791)) (node (lf 12684992677) (lf 6863008536317934354460) (lf 12684992677) (lf 12684992677)) (node (lf 130306960629963) (lf 1062924286098046984) (lf 130306960629963) (lf 130306960629963)) (node (lf 16846266603) (lf 9002758795676143108132) (lf 16846266603) (lf 16846266603))) (node (node (lf 11879456905) (lf 3277179) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 9298086841542593069086) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 1125977980355641358) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727597867093) (lf 9002902911963730853926) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 981886983952621706) (lf 6346382602065745772560) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9224227824150619963546) (lf 747686058359308302) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398278219) (lf 1125990074983677972) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084797) (lf 1108000964973576260) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1035927981128999046) (lf 6641611576436974796824) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1728707) (lf 909817293339967524) (lf 1728707) (lf 1728707)) (node (lf 14967038159) (lf 8560036930209727168534) (lf 14967038159) (lf 14967038159)) (lf 3359007))) (node (node (node (lf 13624270987) (lf 3318163) (lf 13624270987) (lf 13624270987)) (node (lf 11879702671) (lf 8043708243428550230044) (lf 11879702671) (lf 11879702671)) (node (lf 14027448523) (lf 7748371176069194350600) (lf 14027448523) (lf 14027448523)) (node (lf 13429788193594314407980) (lf 1062939679261229092) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1252047979033067543) (lf 900827138058944536) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819292311) (lf 8043681228427855724584) (lf 12819292311) (lf 12819292311)) (node (lf 65426781003847) (lf 765690006542303246) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 9224480013630762303526) (lf 2023543) (lf 2023543))) (node (node (lf 52228882915343) (lf 8855148803294062952464) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685058221) (lf 4563673108) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139091) (lf 1062942977795899412) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056415) (lf 9224317901636362715206) (lf 2056415) (lf 2056415))) (node (node (lf 128104984289447) (lf 7527091320773662916632) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486466157489772093634) (lf 891806195512819754) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1827025) (lf 7748524306153106620438) (lf 1827025) (lf 1827025)) (lf 3260715))) (node (node (node (lf 1171471) (lf 3260777) (lf 1171471) (lf 1171471)) (node (lf 3288670225) (lf 7895963155152276619294) (lf 3288670225) (lf 3288670225)) (node (lf 14027448525) (lf 9224137723566407106568) (lf 14027448525) (lf 14027448525)) (node (lf 1080994218401956012) (lf 9224281854147646013476) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 84626873552489231146975240) (lf 1080971123556745246) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8120639529) (lf 9150566947541339553850) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164807) (lf 8707754993589701623822) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440295513) (lf 8560199070791429079082) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 8191210140627843104910) (lf 7600959357463881646096) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 891801246972297238) (lf 12819325087) (lf 12819325087)) (node (lf 1810525) (lf 1098987168514752532) (lf 1810525) (lf 1810525)) (lf 3514795)) (node (node (lf 1400875) (lf 7822347312344609701912) (lf 1400875) (lf 1400875)) (node (lf 128107668906183) (lf 135250735710276) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257863) (lf 9224110711864247484442) (lf 15638257863) (lf 15638257863)) (lf 3506491))))))
set_option maxRecDepth 524288 in
private def p32046 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc43cb80dd09a216c426e84d50bb1198e004882710561dc43ba87970f5e22e2275c009001a14f42a8855509d6015c6aa44eb805e00b43ca81a501a2028c005802b00ea155c11787c51d123a641df800709d600a22abc009001a3552275c4ff09450b1e1248141001200340058ff7058e13ac3188ffd00ea01dc10c842d0aae0f446aa822f1cc6395c72c86090776173e32385f88aaf002440b8819103a1dbc3b88775110a1eac3cd812701b60d1c160855720121db433144eb828200340058fe107a213ac2e7807500ee1e0c117884f0846199c10b4fe18012206440e87710eea1eac3cd88b9824e036c1a383231fc21fe646787f88f2b0b343ca42c78a7a06940a080d100120034005802b1ffa01d416383cb005222e41178007077a396245cc8b9077a3b8a45ccffd000d0b1e03a82c7045e34c41dd8d330c9e22e2163cee107763b8c16386470855173e27580750b9e08bc427864f1cae3f961dd88b988ca10aa427ce7f0f8b192419c82168b9f13ac77083bb0c0a1f1423285ce8f8b116c78344eb800a015c02c8ef11e0e181422dc6450bf10b1e2328ee2835317540a08157005a00bc053818b01460024006800b1172161c163839b035206ac3e487cb0ee61dd43c3879b011a03742d6841708b63fda0d4c02f02ae403445c802f005a055c0d482cd0baa05040518009001a002c2758ff70aaa1f1402b87828f8b01d43c1822f046e3a4c3ae8e948f073bbc3ae8eec89d700bc27588850ede403a333c3391cc913ae1638355073622e40058009031602942ea802f005a055c0d4900109d6105433245b189463c443ae8f0e89d7161c005800903160294017802d0352400416681410356112c01680a70316028c00687cb0eea1e6c06e84d10b6213ac7fd45cf8856192c77744eb8002001402b80591e0a3bc430483e4858f22e42c3800b0012062c05285d5005e00b40ab81a920020b1c1608141014e028c00690091fc205343c187b70f76213c3bc877d100e20cc7fa876d09d606ac3e287c90ede1dcc4428787011a402c20b86671fed13ae0178157201a1db42eb85cf005e00b40ab81a9059a029c0518009001a002c805900f0ede22143318ff709d63f9406e44eb88aa1544275500f8f8a06aa805c415086922e60c580a50baa00bc01681570352028c80588b8a01b02343c387730f9206aa805c2c702820024006800b03561f1c3b887ab024e0d1c7f087830ff20c8c31886371fef3ff403a80771fee08bc11b8e5e9ffb015c02c8d58917300bc0ab88b9068e3ff27cbc3bb07bd22e62ea802f02ae3ff4004818b014a00bc01681a91fc21e0c3fc82c1058e402419187251f2e22e27fecffd024d3f863da88051fc140263b48593074605344039007918a1eda802c76d0d5a400e1d188911126202a800c35104421f943f487790efa201c3dd8fe19fc23fd27fbcee90486110c7244fe78ed21db432f4859824e1ebc3ba882b083d1e5606d879b0eea1f2c0d6455780120b347fa8805100e1e0c3bc87f9109e1edc0a685cb0ba2161c2c685910b26155c1e887950646049c3d58fe70f591e56318885909d61e5242cc4970e4a20e64218837914222f22abc81710321dbc3b888850f56049c7fb832288b718c47ff845b106e20e43c1877910c221642ec84d50aad3ffe27084d90aae176442b88cf10c13fee7fd80768b6316c422a84d90bb2218c3bc8831086a19927fecf970f553fee21686649ff3015c11780749fcf1dc43b9879710863f9c06e47958cca037444288b70f293fde31886649feb0b0416383a29fe7233c4274fef919e20da2eac1570baa0c5c7f74ff18c0617e27f7c02f005a093c0d48fed857e0a7a7f5c8b711093e661278f99040d17562ea802f049e3e6410145d5805e00b40ab824f03520b1c16082bf028202940c58009001608641a885d5029a1edc3dd87790efa201c3f483a3044a18d43b68769014601f4216829f062e3f643ec876f110a19722eac157005a00bc12781a905820b1c1a8800b031602942ea83a3100e1de43f282250c6a3fa67d881aa90e321c42f84fe7892e13aa7f2c79b0eea1f2c0d54fe38fe21fcc3bc877b100e1ee41d18fe18baa05320d4c1a901b63f7e3e5888d0f353f762a98fc49fb70efc0034fc99f920f4240fc85f103d21ce43987dd8ee61f727ecc24f04151f8e00a80988eef1ddc3f14fd78c763e4a7eacfa104153f4e7c783d09fa31ddc3e74fcf8f9e0f547e6c77710413f2e45d87849f7711547dd4fc9903e217c3e64fc79f7e0f527e2c4df1f870f547e0c4991f7f20647dec8bb10813eee3198f92905322844144fb9895a3eca7dbc017000d211e42f884690eb21d42f84fb58d8a3ece2f8849710eb21d4422c88d10893ec62f887c7117621c27d7c1c703593eb643a85f08f8722dc3e14fab8c663e6a7b7cf6f10513ea605a80151f4f014c04d4f9580a63e527c9cf93083d3e967cf841e9f470efc2fc4fa18fc23e7e42f882c9f3b10c420e4f9b9f2610727ccc7db1f2f1dc43e381aa9f2b00840034f939eee20a27c8c3d51f1f3df44134f8d80a63e2e05a809a9f130b340d64f87803a001a7c2c053002a001a7c1c053000d3e062f883d51eff21c47bec8bb10311f763ee82089ef717c47b8820a9ef322843ee4f778ee63dd643985f09ee71ddc43c4f718fba3dbe45088729edb1f6c7b5c8bb0f8d) (ReplayFast.packedGroup 6 0x2d6c1dc477597960ee22d8c027000d105e54490011331036e0d481410146002400580db00ae01d41178d3f1a5609943e241138f5e22343ef40db882e06a40a08157005a01fc004800d022620c406d80850f3616c206dc11701a200b401780a3001200340058775057e036c3cb87710f561f6c4138127062e0a7445c830304320d7c3cc882b8c76081a3ccce3117620b740bc879907711dd60518009001a0a7c18b81270f5e1dd43ef882b11720c5c004800b04322aca418c113082e06a40a08157005a028c03f80091062021447882bf01b61e5c3b888270832107c216807d04863d5a478c009001a0a7c18b879b10b120c6068802d014600240068831057e036c3cb87710f561f6c4138127062e0a7418182b31172086412182391eae081c5df8d409063045c01780a30012003414f829b062e206415781270f5e1dd43ef882b106222e603e842d0f361072418c357062e086411c819b040629c41be8a7a8f0f1e7c7b985f08227002c089878700b2205e0048d328f330a0c1458a708f0f044c20b81a90282055c08b80d1005a00bc051807f001a002c03a80770432391472c8bb51c660ef422180071cbe18d43c38207010a205c16e81b702f22a042108a7c8f0f1f6c3ef87710eea1e5c3d780db024e1dce15f8317053d044e20b81a90282055c03f8ff7022e0344018802d005e028c004800d005601d411f823902260afc06d87970ee21eac0938317053a0c0c6a18b610f0d105e3b98551082e021408e853d035205040ab811700fe20c40008799010a092401680a30012002c696863b11720afc06d87970ee21f6c41388f0917322e4695479982ae050408e8417010a1dcc01680a3001200343cc82bf01b61e5c3b887db104e355431d88f191e2106c10c8fa1885a01f27abc63b0c66357a5dfc2dd14f72d741dc48f18c7608223ccc07f022e055c0a081a90a7a047420b80850ee61544418800500020924068802d005e028c004802b0f3201f421688f11a8229ec0dc48f1849218ec20d88270ee21e5c06e84d10946352445cc607038120c60518009001601d403b8219085a20c469688858c76106c427cfa1041120c60518077085a01d4068802d005e0024006802b0f320afc06d87970ee2209c20d879b8c7635523ccc29f053620640cd88f1177d1dce20b8249023a06a40ab800900161e64000800500b21dcc3cd8e370f0a39fa3cdc79b0346067c18182b31a8e2d9c16e90088f370a7c14d8357055e351c6c78b67106206e23b9c085006200b4004800b0432213c15f80db0f2e1e6c3b887750fb620744428e371c9208243178772910b086411f824304722214104862f0c6a0f447ab8ec70c1a17e2442ce9f17c20b4c3c34799882e04740d4814102ae00b4051800d001601d403b82190f32205c15f80db0f2e1dc43ed8e451cb2082422186351cbd205e124829f06b239647198443048e0a2c30381ba8f33050405180750432105c042811d0a7a055c08b80d1006200b4017807f00120034015824302260afc06d87970f361dc43ba87db103a3554104862f0c6a0f447988fe51e491e1e16e83b882270a7c14d881903360abc53c899516c2044a3c2c6450ee7181c2fc44179ffa04740ab802d001200343c282bf01b61e5c3cc87710ee61f6c3c3808d082e082c6aa47859ffa154444280050002047429e81a90282055c08b80d1005a028c03f800900160a7c14d88190f0a01f4216900b1a5a18ec10588170fb6112c22a87710f2e037426884a31c7222e4734500b80120a6c157829f06ae067c53d863b04161f6c3b8879701ba13442518d971a922da4418500983aa0ee253dc29b055e0a7c1ab8d4116ba3594418c1d510611e16002853d006200b40178009001600ac10c806d177e29ec20a808d0f0a1dc43ed8ab3840634b253dca7b13462acc18590018322044e29b8112977f0abc5df819b0942128c4ca85271fff06440894ffd910a3fde02c8ff69ff718d473c4ff780123fd60068d689fc318d410548b98c1a0f92427c84f1a6522162c3811d035205040ab802d014e062c0518009001a002c03a82190aae080c3ed87710f0a1e5c04680dd01b60afc44283bb077a0efc45c85511f7b115479048b9909e3962442c4d10b5a112c29e8007117222142a8845509460a7c14d8bbf1c72009c7344bbf86b208e41578d9716d220c245cc42b0c9635d2442c885109f0a7c427829a910b38dc5df80271ffe399a427c35904720abc6c78b6710630ccc1dc4819831a0dfc0bc4817811a106c3c288bb104d1f1e7de87c68f2b20a44214783824e1ca43d8876f90be23021cdc08d0736206a333c4e11f820f4a331c6050bf1175632785f88b63107c42c8827062e1dc414f8797057e036a275c6490bf113761aa900889ab19247f8439b91421e1a163c2490f890b0632383bd1fe109461de864f085506a6017802d02ae1e542ea814100620294053818b014601fc004800d001606a41248251010a0b1c27582c10cc60e6c20f84190c6610b42c8843900fa01dc41980570efa1eec0a68347024e1eac3b8879701b60afc14f87371e32090c72a42c1801218dc42c841f068e209c41587710eea1e5c45f80db05824024392439b805e00b43ca81410316028c004800d0cc6107c20c8633085a164421c8077106220cc00280570ef21df443187bb029a0e6c1a381270f56)) (q (ReplayFast.packedGroup 6 0x344018802d005e029c0c580090056051c26e89b714f228ac7ff81650a2614cc29c8adb15c216343b5814889bb051c3d580db01a200b401780a3005640044ca8081010613744d944e786fa0ee226ec00d001200ac0689001132a26e468d848100aa01dc26e83ab06fa0e0c09d89b50b72166406c85ef0a5226ea26ec79b0506015426e8136828f1eac018802d014601fc4f68ab5028e268404089c511be0a1402a879b000e04dc106c37d0419051e55a87ab09ce051a20bc5b90bdd0aae20b89a4828f051c55a80a30012002c155828b0f350aae3cd819b06be0aaa245c48b0d751dee2dc84810756166421085ef08e20ffc7f144dd8012003426e4417810a020c20b4147956a1eac0a384e780aa0e0409b414793da2ad43d580db005a028c004800d0016051c02a8285026e01d426ec35916c20ee20a3c055028e04e2155cb550771051e03f80a300ee051c153c48707b216e42108470828f062c26e84e7069a051c3dc877b0fe60a9c15582fb0d7a1f9429a9014934b269404089c89fef201c1d14f718be23dc41034fe384da07ea574c0d913c12ad606d8009001a346a544c24f035527064ce8081138129d615983b894e308fc1dc49ed81a200ac5df4991932202140418a8893232ad40408ae88f571eac478c38506fe0a7a456cd3d033601e2455c1510bdd1dfe3de83250efe1ffa3f2ca05010a27421ecc3bb07b2001a3d5c18d01a201fc2e481808f37015403a47978f0221b23b8c9dd13ae08844f646c58ef622b20a4c1490a2b17643db88c510c510d62c0843486a71e6c0a34179918a1f9206dc0d1006200b401780a5014e062c03f8009001a002c08b815701b605e41d383ad076a29f41a98989132a0c2c1828313133626744d7876b044204843d587710f2e03740a984b98afe16742d189ab134e10d62d584b884430dbc110420d841a06cc1394353876a0344015900a85971dac15687f10ef2201c45583a305961c120bcc0db02ae045c018802d005e02940538009001a002c015900f02f226244ca89a1031e26441d283a9086a054c2d185a70b52269c4d189b11a5e066c4cb83530b123f8c4d6848b0c461aec32888f0886b26441d28157005a00ac0068009014e045c06d900f02f226240c7899b02a615fc2ce85a30b4e16a44d58435134d12f67f189a2886b268c4d88a710ed21b1481087230e8e231c464877b0efa213441984bd0aa210d225cc5150922176425c88631097231442548698efe21a42ec4a71932205e4015802d02ae403c1a190209323055c016802b0016003405380a5005e045c06d900f02f226240c7899514e20d840a985a70b5229d44d189b1132e0d4c4c84fe38b1219644784ab3890201ac00383d91566077c2054b578bba11c2559c3d9005129d61b0828b0336407a538c02b0016003400480a7014a00bc016811702ae036c8078179132a26244cd8a7106ca29ce0d18d2e94e3063c0a983b90b4e16a414589a31362265c1a7899094df144c29485350a5e26a44d789a705f61b0c2c581409323163c32d88f1844a10e43f5883590d620d23f4c7ab0fcf22ec3cb4179805600b408b80db201e034403f818d02f205ec1c483a50bb6171c0a984dc8f5b3a242a88e7e84430d0c17983a304420a9a273c9bf010a276226ec98b010a2642110c7f1118a201a0a0c76b097e212c3bc886311561764273870481b7055c08b80d1005a00bc052818b00fe002400580db0e42050417883a7075a29f426e899506160c144cd899d069a3ff43ef833f03fe0a9c3f98fe30ef60dd43f38999044208344cb44dd875a0e9c178830d06220c1c8048a7714ea29cc19f834d03fe0a9c3f98fe30ef60dd43f38a7104420834537436d8566068a17bc127108606a645087ac828300ac01680d111e2055c018800b001a00240c5802f01b6403c4d089950352029480d836d074a0ea47fb814103e607f45ab82bd0c1e189435e82dd135e267417b901d09ba269c36a89b08283028c0c5815701a223c48078995134205040cd807d132e2acc1a889a70b1a05343dd877d0fd2088419090218702267a7fbc02b001600240c580a5005a00bc4ca803113420ea41d2836d0e42266c1a68ff703fa18944d782fb09ba3f8c15689b10d7a1b0c3ab85a1134d3fde016899b069a0db40a080a50316028c004800d00163fe46aa8321133e0dec4ce82f31fed407628d858d097e212c42687790ef622ac3dc8709072e053280dc02b005a23c4017814101460024006800b20364074697501f976a0ee280ec99502823fe4159901ca03700b4017899501460024006800b1a5e3fe40d1828b047e406a80ec721022e0cfc80d899f03aa0c846a0501b8e42045c53d833f0642267a130c261042d4066199901785ba0a7a086c0d102194056312871ea02718fc33f501186b20a72807c0d1177d3ff61a68ffc9567121c2978ab31a85403645787f2a0170c4445c4a038c9a17e2478c11700fe06340bc811711e204745015009868e0bc41868311060e29cc53a8ffd86de3fde7f182a69fcb18042fc4f7386be0a2c1dc4bbf83220432501c3ab00fe05ec1c485dd0b7a171c7ff89cf010a280a559c1db082129f60c68178938718fc2fc48f1875601fc0bd837f071217742e38fff13de02144e148b994f220c629b810e8fbf29dc188899e8f5f11541e8479b8f7a0e8c3bf880c8f33) (ReplayFast.packedGroup 6 0x1e8c457878c8feb233c3fa47a790d61e9a28ac05f0a291fce1aa814c869f1b041a7478f8bb21e8c45788648efb1df43c747bf919e1efa3bcc1050ef205323f8c8bb113d1f9615f86e88fbf07640d0479380ce001a3c0c7810f251f5e00c80068f9f3dfc2f847b78be20c5c43947ab8bf618a23d4c86f0be11dee2f88f6f08351de63db88c50f411dc63be88908d87224c4114539807e001a28ac01f000d144e0ca82bc89cf1e043eb44bd83de067a21ac18b08fa02ca212c28108fa1aba1a7c34f0e95105e46288c287cb217c40a434b8c3a17e218ac19b05790b2e3c087a8855717c440988b710dd0a9e19d829e8443016c09f420d867604da0f9c605014906ce02a800682a73ec40d741478f9e3f341e941418a020292099c05b000d04b610c8f70821f0dfc099817e821b188438f40a78516066c0f940a587760f92035c487081101a628a814c80631204418402f806200b401780a5014e0024006800b00561eac0a3806b021a1fcc08682f101a2062c03f830b060a0c4c0878153010601a446f89dd13ea275c4fd80d90ed627e43b881b3025a08344fb851b0d860b2c1a789fd0b520502106c5a3028104b6096800682830eb4097406982821a84189830506160ecc17888e113b2278450289ff0ed6146c3618221059627bc1a5806913790506189830506160ecc1d680d10a5e0834153898f11ca27944ed8a090ed608840a089f0854f0c4c182830b07660eb447089d913c228143b58221028227ba106c52f0b460c140c780d913c212044dd415380fe0c4c182830b07660bc40c588d9133626744d7876b04421f7c0a989a70a361b0c165834b132e01a61068069000d054e46c807f06160ecc1d681418b46063c0a9812d000e0834539410f860a04340a489c1134a043c04080d9138a27342948314821f04340a489a5060a2704189830b05e2062c4d0899b135e1dac11087df021e269c28d86c305960d2c4cb82a70a5226a40a085890fc90a9e240831502c626a421a89aa821f05244d285a30a5e262a086c18f01a20c4418382a7021a2b5406c8add0a5a043a153c311031e034445c410d831e14e2035c1470f5600b4017802b00d604343f940db80aa01e2035c1470f5600c4016802b021a01ac4d08081138a105c06d41b387ba06cc014412f831e054a06dc285031e0e2c1dc835b053901ae015800b001a002405380a5005a00c43d58147021a063c06d80d100d60d8415384250bba178c29485350a5e04bc14287f0825f0204068818b00fe0aac46d89cd13a2272c06c876b138210d409789ce884b105c21244b980aa04fa212c08101a2062c03f82ab11b60c544e680d91382139c4e5848102c6273c21a87690ed6274c4e886d120290a9e1538417850a0d8440342a791b2062c051807f055612e42ee85e30a5214d429789a9135e269c3b5843513560a9c25e812f882e04bc2128164897b26bc4d488d9133a1b8428942a7934e23641b0818f07723dcc1498997135a1de4098812f133e0a9c1a284bc8ef3059402c8ab300f1144e289812f054e1d94456451382ca0164210807903361d946fe44e786c2063c2d1815300aa105e1ec8007036e00a20b1c18f082d01ae015800b001a002405380a5005a00c43d58147021a062c03f899502c6020c03582851346144c29485350a5e23744d984e709ba0a72273c285031e1de44f28a09140e0bcc3b586c304420b2c4f8834109cd1de6142818f01b227a44f1876b05f61de43618435077205044f385890ef6277a4d9c8e1140226d457448dd91ba26e24d1c9bf0d42268a4c7c5bf07ae263c1df8508900f063c3f8c38b0771105e2ce84168ef30bec3b5834106d20e8c4f588070d821de43f882ac93470a140c788e1136a27841c589a3140a1dac11089b313dd26fe06888dd13b2263c4dcc9db01b227544dac3831371263e24085bf07ae143c20785fd0d3217e2035c08101a2062c03f82ab137e263c28985290a6a14bc4e689d113961dac17d86c3086a05044e78589138e01ac153498f890202040c5898f13a21dac18a89cd136a063c4ddc5c50bdd26d62ce85a3139e10d44e549958056003400480a7005a00c43d58147021a01fc46c899b132a0a141c589b9133a26d44d189ae936b051c0c787ab005a02940c5800900161dac4da49b9850a06c413981fb136f17ec27549b58442267c4d9c35b0771268e0c78625077207f41b281a2932b266c0c780d1031601fc15584b90a26178c29485350a5e29bc4d489af134e26c43b582fb0d8610d41b481411356054c2c4812f054e268a25cc481031e0c544d4898f135e1dac25c498f89021894208498b86b612040c78153025a20c61ec84088fcb01cc4d144b98b8a12e42f744dd831e0d6c1a9c37b07710c5624083d7081104360c7810c82cb127c2ba41478f56036c018802d005e02940c58009028e0bc426e8353136e29e4515830d062a058c569816515c10d4e178830b06220c4c4eb89a1131e0d4c4fd44dd828e1eac016802f005613743f287f3932a020404189b30d4226e23f2c3b50a73034441844dd828e0bc43d580db005a0294004800d00160c2c182831106261374051807f0a723fe4697453987660e9c13981d71a5d13760c589c109ba02041ba8989133605944d744dd9332262c4df89d106a7058c0b2c34d0ed60d4a0a4c085010626620a3c7ab01b6))) (q (q (ReplayFast.packedGroup 6 0x22ee43887f10dcd228617988a1119e17c442388bb15d212542f8884711323dd443684a5137e0adc36e873b118a19925acc4ad09292ba644c84311c0522ee2f88f9f09be198c7028551117526fe70784b11a31233e46789a590e21fc413b49a3857e0a9a4d0c9c1156a092418b820a91c30adc44d46638c8a198a467c4df0f5221943228663119d23662488a04919f226c15082b71d7e351437e84b10d95231610c81a2917710742188ea6914317c44238f9f10e21fc40c388a11bda154444c841f09a2137c271844b1c6a369401281f291430a9c15f8dfd0dd1203e225841a85e7061c71d880f1136382c17987f691370cec14e480f856e3b546a584b10be20bcc3fec84709291fde43a889887bf11541e98f8f08350bce26884df09c63aec6df8605004a029422585f105523e7c5748e0a859f1e5420e42a9804a09ee1dd81b2830f061c43885f10fe2211c0e688991c1a09de3f282a6839b191426f86631d79061e10e88a1057e21c42f88f750f52219c3f88f9f108e3de443687c3040e08247f3824906ea073444c8187059d072e1ba82f306860aa419286fd0ff220140e5827b0c2d061e39086e311321bf438082a90e02066400782770932151c0c342a986860c943fe900d001e0aa2167c2a71c15073626f84d309c6136c370880f115e13441ef844b1136107c20d81990a7e10bc00781cd16b221a43fb82ce914321c43f8880f11421ba245bc53d137d22be0078d449143136c10e8f751ef2081c104837110da1ea43e188710fe2226c0cc800f04ee07343728187830e184c1a4865e91370c5c150829c9133154424c489388aa0f52446c00f1a99221e355887d8ee22182407c00f1a95061e7f386130dfe203c3304069830e01a243dc47b13411fce0c387f290d7147446c41498292269242fc51d134520463b488e0869f1dac1a7480386163dca384c76b0e111c1e3b587068297061c0a5414d830e0532055c18b015502b60c580ac8e0b1dac38240b3831602ca057c18b015d1abe3b686ae820b062408241018312040207fc18901fd040e0c481028e8f1da43a3474b8ed21d2a3a4c7690e911aae3b686aa9003204440047ed90221fb23e0c86b0f811ece40187b28f3f200c3cf47b190be1ec23cec85f0f3920ee449883a9067224c4194851915e2142426c8af10991fee46287fa90af233c42b4877911a226a436c8a1110d149645d852490cf22ec43e4595916e1652432c8b71131218e45b887a8be321dc2f845d990da1762430c8670bb1217643285d890ab218c2ec480d90c217622cac85d0b29149642a8524874720341d1480b90160e8a0b3c18502cd05a60c2816882d706140b540b1831602c20b6c18502d922e60c588b8884b1db42124141804a0502035c52f00d5043e0c6810e814f0c2c05340c38326030a213c3bd084d06060c6818082fb06340be449f877e127a24ec3bf0939281631d841c87c70eec1f143e187760f82250c3bf0941128e1df84a288570ef4215411583220452088c191022110a61de842882f706340bd417f831a05fa30ac057140910360c9840c81c70644071425180ca09421efc6450c0a0eec35183df0d4a0f9c30a47d1915e1f427b8c73b0e71203e219880e9edf1a9422586a2901f10bc5ac8797874617643cb880e9bfb134426f84e31c6a36943028025014a112c20d84311c652ba62a8841e900b20141d14ae1874620444074add838e271a56dc16f01312b56302846d00420292569c053016a01e255ac16f04412ace20e8499092e10cc21884d3097d2a7631b86390c623c024e0c05b1381282626f8a0894e710c47d547ef919e1fba537c1c3138d237602e88dc9413153c7e14a0789c23e02416c5511f251dbe3b7882c940b190c11b821493ff3e3c20f49fd802e06ca4fdc3ed07911e2642f878893f313a41ea49f78aa612624fac3bd0bf125de54e808312ed27c600d800693df1bf437349ed804a001a4f5c3d50dce2074451c88d114522fe44688be93d3070c7f449e7866e0a7a4f2c1c915a1278e117821493c30a5c0d149df827e0396072800693bb14f424c49db8aa23f124ecc6370aaa107a45ecf771179275e2a989c8939f00744e749d584923dea4e9c81f07a920e63958839093127462748f80939f05bc07a49cb89c212624e4c8750931271e7d881ac938b17d400349c1803a05bc05049bf8896107a4decfcf035d21e643c85f0937713441ea49b98c761dea4dac24f1ee126ce0418085151926be2aa86371f35269e2f88f7f07a125fe4c8897e9347061c06482fd0209268601c827d102526762e08506840b3db4102448d85be0a7c1bf80ec881b123414a80c28817102c2f4840c9337121c2cc85ee8d5b1db43564997861e1b4438d499581ea03c400b830d022923861aa874881c7038c18388e0931f007404b498b830e0d440a648e18a5a044205dc0150176079c02648df828e06b246ec263042d236e02b800685ff0bfc0e948d9819216343bc48c3912a1e46435879091730a0423e80ae913f17f42fc47f38b261fcc44f874a915b1404077489f91961ef643587bc8cc70eec3314891a0061aba439c321041121be00a87d29063019400347d380ba001a3d2c1890b26031c3f941d183a21e9444987d28ef306243bc48098746040c40487a3915e1e8a411c8090745205630284ea9027062408280b3100f) (ReplayFast.packedGroup 6 0x136c009902f203e0f8a817cceb17da37444068fef08ba107c29e8551156a385a80fc4d103e610042368dfd8016308241dc45d107621825cfc1cb203e2e7c6fe8e351c6640b643885f11efa40ae4238495078a0f4a814c7cf07a537f62fd8645043a21c42f88f751efa211c7bc886d1bfa409c1ea8ea69bfb112c6fe841509312e7e0e585fb204a2e7c1f0844b1c66409e218877a973f10045cf50258026003c6a150238c56189c18990218a561c6a80fc1cb09be407c4578e34a03f13442fd83e30802406e5748b9f98aa00347194ae98026002c63641cb8ca2072c0c347e58fca0a7a0e5c72115d221c42f88f750f523df47b588670fe2211c7bc87c317362e7c44c866304ee072c64b8df09f9f37c468bc0111a2d2e7e26f866320052e6e0e3821d1f5e066410482bf05330a8418b8298839737cc5cf8b9b038e08747d78199040e072c1044ae99f9e004c5744fcf9c163972716c6a90a7a1072667c24f040d325e1f683d29143126420a83d48e9f0fd41e946a98412199418b8f7087bf22847ba8f790be2211c7cf88710fe23df40c286070c8a203c35488991f560924136826f040e082c18b8ffd0dc61bf47e7874f1c5a406c66783ed08620f7a3a7c2190bf2001460281a30576325c20e853d0e9e0ee4097901d832601d27e7c6e30dfa3eac137826d101e3f3c80d8431002235fc7c88cbaa0373c9c4498cf49f9f086432286070bf2001460281a30576325c20e853d027a063c3a84c97843210b403c8193077121361dd845a8d53191430387a910ca3dd44368f790be23e7c1f284df09c6198c4268c971f9e107420d85510922112c7168e17079237f437e83f904321b2c3548c509f9f17c442384311e4e385c2a884970962359a64bc80f0c0e301464b8431083a15442488b9d07921f7c1fc8c50992f37445d9c2b716ff0b8c14d484d8c0e203c33184db09c6134c26f84d10c8a1ea44328f7510da3de42f888471f3e0f944268b7f083a106c248844b1bfa086464b86fd17661b2a64bcf2707920fe40cf81d9192d2dfe2188bef20352ace37e86ca909b203c602884d083a14f43a88191031a03bc5bf4751865a1d42426c607180a1af44078433086210bc5f78bf117da0cb43ef885d0ea23204426853d00122aca7dfc7fd0be13e4622a8f9108351f7e3ef81d9057606f40df838307713e061e98f7f9f7e1252715c16f131d22860c2880f1ffa3dfc45088710be23df43f888471f5622641378f811c55228626f8c0711413dfe0c28ffd07f621c47ba87f11ef23eac12482070432067c0d882a69eef0cac14e4c099e4638ac21883358aa23e6a196c32d06691d4632287390ec21d441dc4c058572075c0d043fb89be134c26d8c09180a3c8c7e785f107ca3e7c20d841d0a7e12441e48475001a218436183fa972f21c47ba87f11ef22e5a4dfc44b0ef5228630384d11eee3dfc17188a104da03cc14d832b137d406e153889b05a60b7453a500f8912030a19ac33507713f3e2188f2297670a840d148cf862e0822407c60704ba07540de46a983b20a840ce42f3870a06020c2c2f3030a007c01380230d511c0643886e78fe21ba2354c8711efa1aa41fb85f1108e22643738cc7112637ca373c3f7134919661f783d28c2f311c0068da887ef137c2718daa830b0bcc3548f751ef217c442388710fe2219c7e58f7d0c0e233c30b86591f560924137820b0dd20afc1b786e30e021bfc0df81c3043e086c24c876b0a8e14fc37381850c320fb41fb8bb70f2d06163b581848dcf395c5d98cd10f2e11541f883ce8cb3233c7e7461785e617c442388cf11321aa47ba8f791f3e21c43f888670c0e2e5c10d821f1f560924137820b04ee331c5c68b910c2e1bfc3808df10862106c20e8457089e14fc3cb836f0dd1185e37382bf037e070c30d861707ce196440783e0a01712b42588d2ea01339842578d3a830b1a9c3cb81850316022459c4fab8c0e3eaa5cbc20704922e5a467c6a91eea3de426f84e31ffa36ac467824904160c5c45050039cae3ffe0088d30919f1aa426f8ffd09c636ac30388ce9ffb19143038f73877617e2354cf751ef217c442388710fe23df410e82070492002c3548899172e37e400f80191ee609dc6284f7387a60f541f68455184137e610e8fce972f181c0138faa8d531ea43e1821d00163dd47bc8209040e0dc4124886d1fce17c47cf887110ce134426f84d309c6136c6fc86a91ffa181c0e0801305c63742354c607004e0f8c0f981bd07ce112c0e1861b0c32107c20d81990e021aa435385510a7e10c41a18b970f2d37e627184df0016181c6fc8f731ffb008c00c8c4a9bf3181c0138f7285e7382c2f88f9f108e0bcc6fc85511132107c26884df089639ac7f1c02703e53f3e3038fcd90e23dd43f88f79040e09247d5c6e9057e0702179ce0b10e21fc417982a709c61f927c0c3d508aa33327bfcf770046233a7bbc4df09c637827b9c1bd03860664150889a9edf226420f84d10896029276dc41f0f2a226276ac55111321e545024e0b801e382a707c26f03793836103841b0cc209247b74e0b802635b2702c249040d1d3e3a787389bfb081c3308db184921a943514ae9802234da4dfc30d0771233e17181c091430b8c14f42f39b62073617182a6830f061c17988a11c7a073446787f71c19233e153889b057e0adc76d88c58dfa)) (q (ReplayFast.packedGroup 6 0x1b9a5c8c3bf0be2207c4e98f8319a11fee0c587fa8977005400b84ba971b0f4c1e884e908aa36bc00e8cd68dff062c626444f89a20f4a1fec18b07fa2e344388f6b089e0084012801b001a307c5cf8c468977335c5cf8dae889f3dd441484310c0a409c20e85ad0a7a17c41f2844b00620f841f383c9001a12942c080110942181422580a509a20f8443887f107762f145e08c5f08023a0437186fd0dfe001c25d80531096335c2278854971b062c0cc87fa95d307240d647fb8062396a3e1c24f0ff50ff60c580311c72066632286051f45062e009819907fa145c10e818b1eea21c43d48f791ed61f0c103824f171a00545cd8cf08317062c2f8881f1d4e002c4e98c6d002a33624e9c4551f760f54361c53d09a2128a0c5c21d0042006c5748f751ef2062c10343fd833208740188f751ef2081c0058185002a32120ccc0310cc6066428b83fc8a8f07c438d45178bf6158a1fec60f043a3dd42f88f79105221b440f82071fce09240c28bf51e4219142fd800b1c1a3214219842f1f1a112c20f83d507a2145c2d583fd0d8621820ccc547033208747ba8f79040e093c12487a90f8621c47b5882913a614f420f844b171a2e6c7c68cf0971b002c5cd8c8693a73dd47bc821d04120c5c43887f1094613443f249bf801e306a1e7c55f0ace17ba0ccc21d0cc63dd47bc82070492082418b88710fe217c440f886d1052151c32281991d5a3a9c0058c6d137e14f420a87390e76197c25184d10dc618441e749bf9eea20a420f8fbb08963e3466c45638c8a3e8a2a3c0311eea21c43d48f791ed61f0c79c8b9b1d550aa60078d4883c73fac3d4418b849e37f20c2ceab049e33ba018c2a90062158c0c58185003e009c00c89bf03c63e44253c00d183d078e0068c5a830b26fc01885631daa0aa40c58721030a183c30090271eea17c47e6882910da211c10d841d0a8e14fc24a84a7095a078c5c68b910c8a17e41dd8df3089a215443084170ee21ab466041e38ac626fc2f88f751052107429e818b030a00c442380110552274c24a84ad1a623e440f14751816e01d20f1d03b0c022d5469d8cab0ea209bc0f181bc93a7180442649bf8ac600c4154818b137e007c0138cd11f22395a4dfc0310ac60aa40c581850c0226fc72b8f9119a209bc0e082bf0e0126fe154818b0062158c76a83351be1228622a89d28ac70aa421885631cae17c4423881f00622282416c14f026d158e7fe818a866b009c13d40318062137c154818b030a20b41fb83351be6008c81d8e571772180402a8563083a14f40068c5b03ca06f40df826d05b20ee4196814f0279158e6f98055004640ec5dc8e570c021944209882f0eee003462d81e5037a06fc124826d05b2081c1dc832d0432053c03d879b027a03042b18448905b062c0c286010062134401389bf014900c60c582a909be10c472b80270c1a13441f180a50896061420083ff006220b46f8403180aa00c25cbc41f0f2a125a154c18b030a0aa410e8f751ef237e400c801f172e21b42f88f9f10e23df430086451c1a10c40058fed112630825cbc21d172d40ee300825d2073077c0de4fed80263fb281ace210962346a455c139031e22aa817c4b109293b6e2a88eda8553134426f84e30be23e7c0098fed0c02009c05283e30896100420f8551001631241548c4e9fdb003c6b34f8b8f121f82716c6fb0c51334e16680e09983198432e821f0e8d268e3bb820683970c043cb4199843a38b20c5c721039617ec0cc8d2b134621c42f88f8b1ed6086c10f8fed207221c47be818b205e334c6d58cc11b520f4c00a83ef188d334e00e801719a6334432c8c1ea05f00840128cc083173dd47bc824f03163f627f6cf9f09be134c27184db1fda0fdc72b8bbb176e0074218902719a61074227824f0a7e22dc0d74fed804a006c30b4f8b9346191443885f11eea1fc47cf8f7910da08241038fe71c1a0c5c1278433086210bc6688fed003a40c46d449a38c8a087443885f11eea3df43f88f9f108e3de44368209040e3f9c70683170492093c2198431085e3fb444c90311f16268a7f6c4df09a6138c26d902f1f1700840128cc49a574094626ce33002234aa5cfc24f0fff0b340d74199839606645cf47fb859a054a0c5c5f1108e226443887f11ed63f2c81a81af08ae0b2416183250ffe1fec3e0816901121b8c0c5876b1fed06660cc8f751ef2082c18b88711ed63fb40d7419983323e2c6269039859a1c0281bc7c1074531360cc8f8b049e092481b88710be23df4373884707a60f5415f889908960a9c6f88cc707de3e9c05a8c4ca06f06647c5824f049217c44238899203e395c6d58cd31be6409c22589c0a03f17ec4264f8b849e092426884df206e395c6698053204e407c2258f8b18b540de0f9844b08da409c66847fd8ffa229281ac8710be23f2c7b58f9f011a06bc20f8377059a151c19281690f821ffa819c24f035d407e26f80091a6122de16482c30f2d06662fd8645043a21c42f88f750f523df43f88f9f108e3de443687c30412081c18b8249049e383480f8431113240c40cc88b7134722840d348b787c211b437489a31991066612483e703320f4c0d3ce1719d6374455a88b71381066620086e9034e066400582a11136313a818c2cd0dd1407e32285fb043a38342178433040e093c10483171fce134426f84d309c6) (ReplayFast.packedGroup 6 0x112c66e8f8d001a31d24e2c3bf0265213627490308fbf0d7c14183b887bf07640cf40bb8c0a0f8205cc031017602e409640bb8c8a02ec05c80310ca2104c1ef85fb0fbe40ec0ed884d09b51f7e7558f751ef2081c10c819f03de27121efc645017600c41ef8bbb03b2198c61287df204e00346498c0508aa09bc60447df8be2309440f8f21180a1f7c22a826f19dd2eee7558ba3802235221efc0b907bd2c665d183b88fcb1b5439c40bb817602e47ba88711ef21fc4105831709be1f9253ac4ad0d99269637e86c8825b27a409640bb817602e4373c9e907bf00c4096c12d033d02ee32280310ca2104c05d85fb07be1b9c81d81db109b09b40d0819f055e0d7c1dc85f90bce17b40c78193000a2132467c5e70bda063c0c9884d889201da373d01f16790f7e2fd803109b6213459e41a7895a353a0c3c2b31eed02ee32883df030d02e633180b90176069a269c5330221069e12488cf034e17ec01886df1eea21c47bc882910da3dac5dd86e7059a26940f681e916321d844ce84d30bd629d25ddc5fb09a213a44d28b19838607b40f481ad057e0a7c199832b077206440c680f11705269632281a1033e08641af8e0d041210c418b8bf71baa08e414f82af05be0ee20d3c03109b626940d349c5801a31ca4d2c455204e3aaa467c0310492136c75c824f19fa3c84813844b17d91f2e0f781a08a7f228c3e544db8c022eea269c29d0536068c18b82bf04321b9c3ed820887f70adc46740bb8062092405c85fb177619147ba85f110e23de4414886d103e211c3f880bb09be22641fd824b178a1b9c1ea83e708ea0afc22584530d461ae43b086e30df61dac28f862d03de07b415384d308620fbc5028e0d163214fc10f88b689a72e641dc832b053d0fee2f8884709be22641fd84339c060ff60088d1887f7137c4d2411799b2004465640bb8cc602e47ba88290be2211c12480bb022e0ff466989c5089610cc2a88899083a134c26d83fa886710cc70b49c5a04e107c2a88e1687fb17c43ce80310bf62eec626805b07fa112c4e080a102aa311c6e880111a1d0ff67ba8829189a016c01886df083e14f444d833b054e04fc1578ab502e60bba08bc0310bf62eec59e40bb806209242fd8bbb049e2cf205cc663049200c408b8f750be220a440f864517e231441fe824f017630bc22586450ca2014c7d380b9016e1aec4e286a2985f33bc0088cb68177409c20d89f90fbe0f445fb8cef1baa10b405a83e700a6263c0268079017605dc0f58a7087fb314460283fd034d301643887f110ce17c440f86071f5606f40e181d9185e1f7e8138c8507ea0f421fecc5110e21fc42f8881f08aa409c1e88bf71d560ff41fa8607101e30143ef8c8498a33ce4628902708aa34125f8c87110ce09247ae8f21204e112c5f88607037a1a8c0e181d90d4a324c1fc861898a33ce4612902708963e32617c44b079a1a8c3528618984b3ce40068ca4981333bc0068c24834f3aac66d9027089600340d34bf19d72093c67e8bed9f1a003464948d982aa038241dc4550835069e7c68c72822f19441ef8187049e09242f8881f108e330408b81a7113220ec1e983d5089623641f683f51f1a313a46cce1d1f1a0fbc629483b9c2e409c22584339f1a003462841a79eea20a426f84d309b630240d38551083a107c1fdc433086210bc5f68bf11075069e2f883e51eea20a470b902711b20fe42258f8d18a1045e4d281171eea20a426f84e307f630bc19d81a6985f17c41f28f751052409c46c844b07f2270461748d9886223641e44cc18be2211c40f8f75105219441ef8187049e330466984df07a6226466683ed1991334e6658ceb0aa23e72660c8710fe219441ef818704ee093c26f8c4d99d6312e0088cb2988f138c6694c2f9f1a312a5e2c4df07a5120e24183e09777076c0de43fd9d563ce41fe8f3c919f068c14e8219119d2ede18581fa97370adc14d4b8d8aa23dd42f88829108e3dba59ecb3d1d4d0ae615c81a0967b00446a24b399f0633624d1c9a3105d27460078d78934311544e843cf8a0205041f18481079d20f6303856287fb1bf41fe43cf87c6128c1ff83ce8317062c0068785801234ba0c5cc59002230ba018c031077e1e140c547fb86121c6a018c031097600c437fce5b09af004469a44bb802611360078d6a87fb181c0e082bf0dc9062e37f87fb204e0ff422a844d09763dd44148431083a14f42d685f1103e21b47bc818b0c8a1aa410d821f13420b3416182c909ae0efc29e8431094613441e983ed07de20f47c1801d002a311a41ecb3d16721e5c80285850cb90ff625d86ff1eea20a43fd8431083a14f481385ad0be20f944368f7907fa062c32286a90436087c4d08bbb176e0afc16482c315c220f414f84a1062e12947ec83c908ea11724d0c8710fe2128c26886e889771fec37f88711ed617c440f83fd031600c473486451736268425d8b8d07de317a5cdc18b00621fec81383fd1cd2115466b80530be2207c2fa85fb1d020fb41e9800d09d2317c7db8dae934317c440f84d7204e115466b844d17822f147ba88290862107429e85ad089621b47bc88711c1a2e6c10d821f059a22dc6d78543134237da26bc3eb09ae0f4a5cdc45519ae112c7b581af04923e345c8c00d18bd1fee37f88710be2207c1fe818b0ff6395c4e98cd1172200746d482cd09d2)))) (q (q (q (ReplayFast.packedGroup 6 0xf7c879c1bf07060c0c3ef49e380ae278a878d0a9014a14a428550ef871a17240bf50ed8b361d62875c4e92145436e11790da8e6f16ec39b8766a1d3193c1c1837b20754376032864f21ae068c0cf821506ae4372873c5c5070e1d9a4cdc5b713352fb62e18beca1b308bc7e990d121b2068a872c73d0d992e5e2a78b96a1c7153c24b50e18002436e10a8213033e068c86b835721b543661ab90d8a1bf192410950dd8c9e3f0c10990db86fa436614283b8a1af068c185819ea1ab07ac0cf50d383d60682868c22f1fa60c2c0d150cf803a433625184a10a4e143a865c5c302fd42a601390a8a193076486250c7803e181c13781c0a18b067c1af81a0a187141407950c183b6067a85fc065084d42f61ab81a2a17714ac38f435b86b601d2858c31101d92fc63068bf0a15f1bf4440861a91bb153c85846258c4a07f2131c05d04c6007c3248607215e237285cc4df1db542de10b8359042542d63248214a167181c0f28c5090ff228c43f499b8a52266a858c41f0f2b1e5424c504d8c1a009c0de904d042d04c61ad8131025d42be0de904d84260dec81fc30516ed03a61c280e90b860602087c64904ca181c2e4903f06fe043c0c08213004607040de82d916ed40fe32482650b92429c10b838500c205fa7e1c64f207d2dde145835907712c5e0ed86010c5928065bb8b1712ef064c0c8801912ed26a60c68191209926160c6818f066e04da4bbc1d9009125960c9818d04c6025a4adc4e11f8500ce0c98985031a256c04389731276034c4bb80d1076a0eac17781b10066259249dc193031a0644500893b010626a2856c67d0cfe0d8c855c5a50ead220640f8880a15318341f050a784ca181c10b8001038142962e1817aa14703841ea90a18f3e208284fc527213b16fc2f7509b85ce1cdc14f50998ad610a284bc431083542561bf85bd026a05f2370cf6b1efa0f4c37081ac86cb014c05a8ad300ee0d9409746f18ff61bc44e146f38de61fea849c52b0e3942463228474a11f140c24f501586264052846c593082e401c0bc874902960c8411142fb85f61b0438250898b824222845c09f0136170c074838500b605f2844c3870dea1d9a843c635040d220e0e4861b110606b2842c363210717e43228758a10317d4314507f84ca33f283ec38b20f717ec35886a2a0f316642cf84a0a0ef01ec03b828d851a030a83ac6b10cfd41ce1158212a0e3416c0a5506f8a7a0942836d055159541ae08d8a52913b211c44e506988960f42571c44b15c5419e2588fb2a0cb296455c811915e52a162b78138950718cc05c4a0d941a2a1408e8a828937126c2ba5063810602044d15061816a012a82fc64d067a085282ec14b1172416e3be87ba855710c41555059839206aa53dc01114f5196e41b8f790412196c394420b8642082a571c249134529fe27482cd11bd259653f8ae30106259282bc05b15b5334e3268cd2a0ab2c0408c8a6c917b1cf445e8728a0a7018409f50518c6a3dd2827c5010945413617180eca097154424b50498d8a2172823c155049202823f4c157024e1fa4070504589c627223c3c78701c1410e0ab820b1f160232820caa91536035c4cf503f80ca085281ec059000d40ee0328216a063091c03a501f88aa269a7fec45519253f9e26f8fbe9fab009c1f14fd3845e067a0f1c1e30cc93f3643287a89f573e8c2ba4fa79faa106a7d2c1c7035526f622589bc85570aac1e449a38c76268a441cfd111053e7615f82a10535268e4d1841a9f1b18f42fc4f5d9efe0f52706c3ed134d37f637e86e29bf3055c0464d05895a3efa249c4ad092533f6321823700ae084a66ecfa50fc1336e2a7849899af153c4e446e58dca228c7d64cd380c20cf410b4ccd866e085a660c0130315329643888670c35324e7e9841a98e707646284c538c820164221842698a300640de4c4d802a0132617c3090e3905962f185dd0a6614b40b24c258b2e15e2604c05f000d2fc601381c097db0e240bf4b6b8a5e149c7cb4b398ade12824e9c3e70c5522de63680091a85213626f83d48fbb004468446e78fba206a096c24f0259147e268824b894a127a05cc0b9077e191412584758bf617e2125c24b017200c423a8f751ef2082c09683171eea20a443688710fe217c41f286450ac61814303851f0862107429e87390e761b9c32e475f802232ea373c4a30942134425286e30d5318441e4447584961b9c23a457f8ade128a23ac4750c0a181c34e8bec88eb158c05c43fb818601e2125c0b9049611d41278f7510523de443887f10be20f9401885630c0a15fc218841d0a7a0fec35484a10dfa12941e4801107da35fa2bfc6051eea3de41df803107f6001c029857e8d531b9437182bf09a20a7c39b84a28aff301443887f119ea33ac37e875f0ec21b8c372884d02fe134415f80f5198911d67ba882910e21fc42f883e5006211d42b186050c0e147c218841d0a7a128c25084d1094a1b8c1e486fd07da3afa28fc5f1103e0efc59c89d31d4d11d67ba8f7907f5092e05c8bf1049e092c7ba8f79105221b443887f10be20f943228031181210c4813841d0a7a16b43548219043e068c15b84a30942134429384a50dd21b8c26783c90ed615fc00884750a3e2dac45b4c09877e3e0c6784bf184922fc405c4c05877e06ca5f8c645077e198c2fc860717db3ab475d902708aa) (ReplayFast.packedGroup 6 0x1dac35e818d1442060c5708805074622d444b87bf0fde1e4438491010c22184c52a86ab0b661cfc12988538102020c51c86a114bd094e0c788ef04a61d0c51c45b3831e064c4a6818d144217ac2f685b50b66057c52f8a6701620f5c428c02b081d1cfe31a873f10f11d0e34e85f88e7f063c0c9894d050206345108fd10e7e28e43508a5f010622e239fd10701023e2412a4707831e179c1d8875911de424228dc5e107561cb444f913a85a306340c78a2106e6454c1a482d114d60c04291851b0e0b1cec18c451b8bc20eac3b38769031e064c4a681830dbe146c3078707116a2b8413c828114721a44534451b8dbe1da40c78193129a17ac0c185ed0bce0edc35d8a6905022b8445a87050a361af453184c509db0a7c37a84a285a31cec2f083ab05a21d9c18cc6450e710b460c6818f1442454c05481910dde1bb452080f101a61d745c540a98bc206340c783ab03221c843b3860305a21bbc37680f101520c6419091530e7e04644778a6714820364276473f831a064407888fd153e2b1406b84ed89d62dea18cc18d032203c42f383b10e421d640c98183031e17b41db8aab12fa2c0452689f315f62bbc3b4859306aa036428c85b305ea0ddc5c2873d170e1c2c35d8afd050211f43cb40a98e4217841d587670dbe179c1d88759031a060c0c885450aa6153418c839520d61da4054811b11524104554851910ba214427640a98ed206340c880f10326060c0c78a15128a28fc52580d305ea0ddc28c84ed170a214c7f987430596201440680a902050c660c6818f0e7d0b462f383b10e421d640c6818f05a20c6439fc11f023a1c8c51343198e4217841d587670dbe064c0c7915106321cfc454811b128a11f423b8a4f11671a3c523473f872a148c18085e707621c843ac906b0ed215342a281930306063c2f683b7209221a430788b30d761c1439f87971466046c4a28281149d28ce0c9818d12aa0a0455643198bce0ec4390875920d60e542f083ab0ece1b7c5198318a2a306340c78aaf02362942835c18d031e41aa519c193031e22a408d8379128a28d423e8691149d22a60c9818d12aa1d0623e8477155a1a3c5524395831a063c0c8898d0236267a18cc39307220e542a68545031a060c0c785ed076e148c82488690c1e22cc44a86bb0e0a1cf43558aad0236293a168c7210bc20eac3b386df0bce0ec43ac8193031a060c2f683b703220b4435d8a3306322aac4be8b0113e62bfc57e876906aa0c04291828108fa1d043c08ae102ba22e218cc193031a060c18c831f22a604645648acb12ba22a45634a338326060c0c78191149a29b4535894d132629a418c831f11531da41808523050211f45708741916a225c382873d0d550b4639085e107561d9c36f85e707621d640c6818f0c1e454418c831f0e820b443faca6b02322b22168d1530dbe064c0c1818f0ed60c042918707115222c445a87f50ee22b848ab904922b604642da85b302b6253452f8a6705a209e435086f51465456e0c9818d12ba1ab413c9159958e1a445465157832606348ab811912ba1ab423b8ac70d1e2aea8abc193031e2534356847714d21a3c52f47418642179c1d887210eb206340c7915511de29b43a08be50c92227a8aac1190b262b2a8a9c18d031e06444d58119132541263b583010a4641243835151832606340c1818f03222aac4be8b01149a27cc57f87690b260c042918707116222cc3b886ad15fa1a3c57a85b508ee21a28a7c5ed076e188435d514d81621df4405503781a60bd481b816ca0d741ac558514b8326063c1d883b7048e015c03b5149853e0a741c3914786060bba8a2c4df205d40c61db83b1031e064c81851438b3a04ba804d00b2011450669c80111cbd44fe194829ca0530fb4814513d861a14cc08a451b8a361afc382513ba1221d9a85fc64f217d44ae18786d30e3d266e324912a83e707cc4cd80ba89030f8c24080a485ef27dc2a982f6a27310a423f842aa26f18fc3a68738a26b0cdc7e151338b921d9a898c2b70db944be1338257077144b614e8303053d438632190e0a07f0dec0d1903f034144ae1358216a13f11fc83c84a3213e1282894c6470855449e19982e1053d44960c9818f00ed448e15b81a0a24303b407880250a0d447e00e80989713137c2708b88a23b0fbc4d347e3832606343f14c1596520fd460a511b832606440244467832606340108467013144661f3804a915b06340c888aca22f000c7f851158e7a078a427ca050c76213a889c7a3104544461aa8746a21f17ac2f0860b0c1a143a1fcc3f907da2c92886c30b060606fa24dc2430345027e2cb85b70935027604e8001013d442e19483b8a213100400d83e0a103000c0028291050a026a403c28505124202356c28108fa1ab2288c3010a46040c40380b08a1b14442ee850ca20f02041bc816ca20b0eec1de848108e116961de85a50e9a1122881c305050a06c40fd510186021c12815c81f205543fe2e481809033005c07a40e981d20a7c40c837f02fe13f487f40e9870a03a40bf90ff8b7a128a87ec553092d29c6297852707c50906120823b077108e611c8a708917029435186452111120e24584830d7542a630680272152029429484109c1f007c3038e0ea1f7191c234842685d3008c17481c0a1f3138424a50f78886090c03c50f583b2006430084db0342)) (q (ReplayFast.packedGroup 6 0x144c5084823831a06440c789890a42148c50b82cb14491d060da818d014e047c08e818f032624f423b82ad8d1e286a0dac193031a06d44aa87411046029c1ca82ad22a2148c0c6818f036a28542c38183116a17643c0819312aa294c5528a4b0d222a1c13c8085015d292e0c681b51046029c1ca82ad22a2148c0c78a150b0e060c45a85d90326292c4aa4a539046029c1ca82ad22a2148c0c6818f036a28542c38183116a17640c989550d1e292e519802d148f1e0405948b5814e06340da88f50b5a22c655288058d2a1fe634d85f88c4b06341eb84651546184460742ad904606340da88f5014e189440282ad0b561fe2411c18d036a23d405485ed076e1db43b48b11155a2ac428d86ba900b06340da88f5014e0e5428c87f98dda2aa2165c5ed076e0b2a312c18d032625542f683b708fa11ec5568aa30597187c35d42ad814e06340c781b5142a161c0c98955072a060c2f683b710d221542ec88cb200e1e0416582ad155a1aec8a7861f14ee2a8c13f82d0855b029c0c6818f036a28542c3819312aa0e5405483b10bce0a0415686bd0eb641ac4088657141a18943d28a928c4b06340c98955076a0ec40598037057a066c53b42ad831a064c4aa818f142a0ec42f3911115621d6c36786d1154e2a4c17c8624836b064c0c780a70236251447580a9031a17b41db81b5149e1aec348868f146a02740409091169d06d60c780a7023623ac1ca80a90bd617841da818d075606443fc81b522a20c8c3768a3f01e2034c5c5875d055906d60c9818f0236251451a808108fa0a043b685af072a060c29181b50bb21e0401680b0836b063c47585eb032606341d885ed0bce161452987590e0e1cb40da86050d3602745a58611080e290a3fcc0a702361a5c34e81b5831e23ac2fc415b805a1442053c18d036a2aac0538afd02b61cfe1bc82538d222b9a0adc18f036a29340c68aab123617b41db80a715fa1aec383905506aa164c0c889f302b62bfc291830104a61cfa3cbcaf50d262b9a39fc19312fa063455581830d221a3c5738af504f216d423b87968e0f0ec42f390910eb1029e0c881b513e6056c57f85230602094c48d818f149a064c4be818d15560ed40c183b10bce0edc140847d086a41543ac87070ca60d341a8814315da2b94409802b006e2b5c0cd80a703fa091c3008a028e0f246c0c889f3032625f40c68aab02ba05641bc83770a222b9c577851b005600dc8818ad68ca7194c23e82810f2e0e8c0a287910f4e22e40ab81008ca70a04329443585020c041aa84350ca705840af83a30f2222e221ac3550b2611f4140852306021e5c2ec815d0f0222e20adc253036a246c0c889f302b60bd439f4253836a246c0c68aab0152063c3b6876916222bf482a872d0d1217e20adc1b50fa2194c129819113e6063c526819312fa063455580a90bd60ed40c183a31fee1e443d38709082e2bc40ad8ad7006e217c57c87070e3e187c21a8afc82b706d43e8865304a6064c4be80a9229e056c23e8afc8fa3246c0c68aab06ee1cfe1918aee8ca7063c0da8a4d031a2aac1d885e7069a0d54576865320a9056e0c889f3031e29340c9897d031a2aac2f5818307463fdc3d384170e122bc480a870715f2163428e80c90f2e056c08047098f220b42383c6bd0d9e41542c9874684a7064c4be827f05022b5c8a78afc836b06348a981b5023223f412985190a462b1456486ed8bd617841da83ab0dda0ab232ac18d11fa0dbc1918a9e84a706340da81190326257447e834722a60ed40c183b104a62a0401b827f05fa1954563876d08fa1c1c1b78a9f06462b2430988130166031c3c68a970d8a1f4438482ff0d7a144a383c2fd04fe00dc1d186d58f2202ca32ac193031a25740c1868f0d222aec04e8a8d08ee26cc1b88b072299094e0c681b5023223f48a9825305ea0c0454f83231591194e368875a864717ac2f083b507561bbc156d13b0e39094e0da8119031a23f4054825306e20c6c5468691158e0ab456586a10d2e0c8c2f083ab0e721d9a191c75d18322fac329865504a23e6c60942ad8762179c3ac872d0e85094e0da8119032606344ae825304f20a048ac4253836a04641568193031a25741a39153015217ac0c18ae1074623343c882d1156e094c54b83231592405435e86d122aa1d1c5654323836a04640c68253152e454c0c9895d03060ab41a388230f460e8c3c882d1156e16cc56388050ff22b8446683b10bce0c8c3ad86d50c4a2b0a129c183036a0464156834710461e8c8a980c704a60412312c0c9005a0412191c1b5068e0464054818d031e0ec41db9155159620443a386c10cae2a5c506819b048e07fc19145b38bda0edc31186ba85a300e423d80b2855b06343b6876b158e453c5644253836a063408c9153032600b44ae41b5a2a60ed40c9818d0306063c1d885e7076e28844a6837305a229b43ad86bd036a1b443678a3d14c60d0c17c80cb0a3a2c241298a2d229e29a414088230f46403408282ad005600e40ca862514a9094e01b827f222604120dac5e70762063c1688a6d0eb21d6c35e818d14420dcc0c9894d11de454c2f683b714d60c0429187070d7629a4140847d0e5a094c1a28343146228f42fc81b5145a00dc309870911621df405941b5876a0ec41db819b048e07d402b81b5042d094e0c78193129a11f414085230602) (ReplayFast.packedGroup 6 0xc960c9818f0762179c1a4834312a6250c15b875a82d702a41b98721014e161c1a3877f029505a607e80a7031a063c09d80a90bd617840c981911266259c4b5893f06e616bc0b58587068e052c39087b50f7e215c0b4855901a2035424789690eba142a0dac55b10b62004192416b83260ec42f3875917561c8c4b640fd814e06340c7813b055a02a407e842d174e2e5431a8193031e01f410c807700a62cdc0408167840e3de482840fd831a063c09d80a7174e0ab45ca86350152064c07e821900ea014c02c8b371742020c3bd40fd814e06340c7813b055a2e540548ba7032618445d09063166e014c07e8b1b002a1f8c571809681fb2e548318b370c6a064c0c680fd140a209c4178f7d1ed61ddc1038249036a025c4c78021003e2dd45ce8b9307a20f5401d80d9035903f65ca863502ce418c58585af0cca19842c280fc82cf22244458f9f0eee106c0da820681fb060c0c7819108fa22e43c5877d0f7e21840b3816b01fa0e3c1b9905d131918460c6818f0276029c5cc8611001a2c6a308c18d031e04ec0538ba7055a0edc1d885a50c2201b41238b950c6a02a41d5802b12ee2e4c2338b3704e6020466787d91fd61994330828108fa02cc32b8a3915ce0d242c990708caf06340c7813b014e2e9c1568b950c6a0edc1d885a5048e25dc5c9861100da119c59b8ccf0fb23fac332802b0152195c3424467832617ac2f6819108ce0054830804903de101a342cb93172a18d40c783b707562cdc13980811fb228d43ec85871fd619943308355050211f40a5905b016516960c9818f0b49195e39186570c962eaa32bc18d031e04ec7b88baa8c23029c0c6818f02760ab40548b95224a014c02c8b3720c62e822d9c1930762179c39087230eb2260a156c18f0326063409d80a71ff20ab217fc79508390bee2a78f9a855b0bec5c741e38c624452054c0a9055a078c39682fe8b4b016403a42ff877a17e434d805922510bee0098b9883c706340c7813b014e02a415682fb172a0bfc39681e30432084410a869d0a3300142fc42ff8326063c216807d1ff2452a0f1c18d031e04ec05382ad174e2e84319873b03c50bee5d385e707621d6c5d0875d17520bfc3198519085a0bec89245198cc62e74396818d0bda14642fc85a511ed14660c9818d0c0e1a7434d8b93013a2cdc289c455063b093c4d142ff8c66064c0c7821900ea0bee00080b8855b0c64054c18d031e04ec0538bab01520ab417f88f505f62a1a17fc18d0e4623f454682fb8d3a0b2e34b85f8855b06340c7813b014e2eac0548193055a1c8c47e895d036a201455d42ad831a063c09d80a7032623d44aa81b51161056e34a85f8815306340c7813b014e2eac2f383b10eb2056c0548b0b0bc20ed41db83ab15962ac42c383470ece0ab4165837106de0c745488aa1172a1a8437a84a304a22c642a78ba0859706340c989610502060c1d187bd02950ab60c8818d1362240417a830115420c8c56741b58492064c0c6844b0369056e053818d031e04ec0c983b10bce056c3ac8bab055a0bec4b086910d1e0b2c0da8a9085f70edc2f6818d0bce0ec40ad8759014e063c09d8bab055a1aec2f083ab05fe23d417d42ff8bc206341d5872311fa0bee3b38685113d0ab65568ac70e462b320adc2ad0152029c0c6818f0276179c0c88705059626b447f8abd159a1a6c0ad42cb831a17b41db86bb0d1e23e43838abe855b02a4053818d031e04ec382844b032606342f683b7055a1aec348809d166e0b2c4b0808515210b2e0c9818d059602144688706859723cc84842ad8896064c0c6895f055a2a3c0dac09d03690ab62f3818d159a23fc0c889ad0d3a056e8428a99018e2d4a054c18f0326063449e80a7027602a4513815b0d3a1a6c507809d143606d60428b3682b7179c1d887590c8a063c0c688e90bf102a60c6818f1442285409d80a70e761c8c18c8baa814f0b2c0c780a7036a047c0c9818d023a24f41568a2308fa1db447481830762179c17f815b01521ab444a88690b0a420c51340a9814e06d408f811d05fe0b2c0c78193031a24f41568a2308fa0a043b68191131202a42f583b503060ec42f383b70c1e144c36f875d0eb2306451385850692195c42a885d10d2283420b86c50e8e1af438f8a250602184c17d83a3141628441b7819b14260b940fa451382b6063c0c688e90bc20eac22d876682b7063c0c9818d127a11f41408191131217ac1da85fb0c0a181c301869d0d361c74507809d143628940428b4d168a2d2c59f86110c2629fc0ad42ff831e06344748191131214642918a1f0dda2892165c18f014e06d408e811f031a16b450d88e90bce1a6c16583490686289c8428a10859706d4053811f023a06340c785ad14361a8450783710322262447485ab143e1bb45128301032624f41568a2308fa0a043b685eb030617b480283a30c1e18443c88a1707ae103c01580b2855b029c0da811d023e06340c782cb0b5a0ab2165c0a7036a047c08e88230e8206340c788e90bda0edc35d8707144e0d242c28769032624f40c88989015217ac1da818310d2232c3ea87470d7a0b2c50b803905fe28948a7871b00a21d7459842ff8d7a06340c785eb0bce1afc2678a1c85971af40c6818f11d217b41db86bb0e0e289c3078193127a06444c483b507620b2c2d98a2514161b0401b827f05fe))) (q (q (ReplayFast.packedGroup 6 0x88c3f581790f22223c05986af005600dc30791031501094e0c9818d0152031c08c80a7031e1db43b486ed159619cc33a807c844b064c0c680a9018e04644ae82810dda029c0c7827d141a19ac13c8a8d11fa1a342fc4159831a02a4063811911fa454c0ac82f506022a7c0e5c3230d51056606383470306202c7fb877102b2072c05480c7023206340c9895d014e194435586ed0d1e1a444d98aba8397060c06383471fee0564405877d032606340548119015e25720acc193031a02a4063811912ba0d1c0538651031e11e423e90650dda19cc33b86c5211a2832063c0a71236053406341438d1617e2080c80b0efa02ba063c19113e6072c35485230ed604040a1819312fa0634555891b0152029c0c183b10bce031c57e8435050211f43298b0102ba05641bc83770eae144457386850c7e00ac01b803915ae2bc41a59102818f0634555873f03961aa43b58101018e050c0c980a70ca2060c0c7822515c20ab4466807d0ce61b142c9874a844b064c4be827904a5072e08080c70286064c4be819113e6029c32885eb076a060c3e881cb161e1c7c307873b15fa043430f8ad700a200dc59641cb92360586053814da26e1c8a080c0c7028606444f980a70ca20e7c18082f90d522bb408086d10da61b1457c80c90fe504060c889f306021aa417a868505fa2b5c1ce891b014e17ac1da83b10bce04343788afd0eae072c36240c7832227cc48d80a70bd60ec42f386bd069a2c043ab80c705ea0c0434286f10d51031e05383b10bce1af41a68b010eae18fc0c9897d029a2b9413e8143032227cc0c68aab123602a432885eb076a060c08081450192031c57c8aed09920af436681950d5217e4112876b0a4605e47fb869d0d1205841bc816b15d504060c9897d029a2b9413e8143032227cc0c181010bae1744291898b0d521ef43e883a28203029c1d885e70d7a0d3458087570c7e064c4be814d15ca09f40c889f3123617ac2f6887b15e204042e98813005600dc56b834b082104060c9897d032227cc0a68ae510f62bc413e86bd0286063455580a90bd6060c4c587790f721ef401b87a315ae040480a81590d521dac1d1434d869a1aa435f8af90d7a0d562f585e7099d0d3635e819312fa0534572827d03962bf43b48143032227cc2f583b503061c7c3e8810d0c3e2b5c57882fd0e120e8a0a6c6bd032625f42f583b50762053436282ad04fe0a0456b8afd021a1aa4360831515d90ab60a686c5032625f40c68aab014e072c57e867715e611e4156877d015e02040418796855b029c0a686c5032227cc1da83b10f761e9457682430579072e3b48143032625f40c889f3031a2aac48d80a9014e19442f583b5030610d4354871f0fa2183c212889715c20bd41918684829b050c0c9897d032227cc05386750cde19e457e8af3050211f42c882ad0f7605340648af90396031c57641cb8bce17ac264819312fa06444f9891b076a0ec415e819b15ae17e436680fd006e13b40e586a92292034428842ad832625f423e8281014e194415641438152029c1cb839906a20d340a1835515ca2bb4580867515fa1d040c9897d08fa06444f980a70ca217ac05988130f221474291889515f21aa4357860f22551d060c9897d032200b44f9473b850211f4448472d831e064c4a68a4d0152029c13e8281146219d437647238bc20eac383c55b0ecd1c1623e887d08491b3e37980a7226e063c47586ce8de7029c89b80a9031a063c08e811f11d21b3a376c18d031e29a408c8ac68d9f17841d587670dd63e32354c0a90d522bfa366c5eb09461bcc14f46c5815206340c7906c8d7708c410846a9831a063c3fa4685815206340c78aef1536046c51f46618f5204ee43286cc815306340c7813b0151195e124809c8c2301744cd45b389fe128a2adc63d1fe1156631e84748a3711a489441b5832606340da432585021aaa156c7710d55072e0c68aab0106020457a869f15cd06d60028003013105ae140847d110d052e29181ca81fb0efc14f85f909460b8c88740b98c820164221842881532e640088b52814f063c0c980a9043201f40a5818d031e04ec05380a90432064c5d382ad172a01d402c8ba1000202e2054c0a9085a029c0c6818f02762e9c8928059174210c45cc40b98c6a1d7405c8ba8815303f4053818d031e04ec0c980a912f226042d9894702d62eaa054c0a9029705a42f083ab02961d9a0b4c5ed0bce0ef4224414b8c0617b42f385f90c8e1122054c16900da052c054864b0856192c07e819311aa1fe2054c14b01fa064c0b4806d055a06340c7813b014e2e9c5ca8635015217842f68ba1140a20bc3bb820704921d745d481b5166e021c6678987172611c401380b8836b1d740c68193012e263c00f9148829705a415683b1076e091c07e818d031e04ec0538b95015206d40c9818f128a1c845d3863504121f647f5814b06aa19920a5c193031e25142c38191126e16bc2f585e702961ed442b8559091e2d4c06380c912ea25ec15b84c8836b02a42d7872102d201b415683b1076e091c07e80a7031a063c09d8b950c222e84325842b17321a3c0da8587068e052c2ad88570f6906d65d083bd06e616bc3908ba70c6a064c0c78325129e06d45d38193031e0ec42f385850b02254c332894b0eb62224367851b07ca25443548ba48c2317b42f384130891) (ReplayFast.packedGroup 6 0x1042080c06b0152021408d818f032604044a24037814e02a4035811b01fe064c0c789450b5e031c1ca83010a461dac0c18037020311dc45940ff831e16142c1906b0ce6291201bc03704fe050c2ec8781016102160c6808514ee031c03580a9014e22a41ca818d0326255401b827f031e28542c385230ed619440c18a47112e17642d68aa501fe1a3c55640ff8c261092042c18d032625540428a3304f21a44543408580d606340c78a150b0e064c4aa80c701520e54291876b014e19440c180ff010a183c3588705155902160c6819312aa17ac0c185ed02022ab434788a90d222a9440685d9150e3fbc3c08a47010a1174168802b0796103c55141018ca2060c0b540ff831a02a40358395018e029c32885cd0a9616b42d58aa5155203fc3478aad031a064c4aa85eb0bda18941928895112e1c245238851154503fe0c685cd0ca2183c07f86af0d622ab207fc18d0a9a063c50a858711ea064c4aa83950ca20ec42f38895111e1c2420b8aa31022187483589c30ead031e03580a9014e19442f583b5032606340c880c7023604744aa899f155e03fc08090150e3e0434551860f155a28cc0a5410180d602a4063811b031a047447a816081ff01ac05480c70236063408e88f5014e29dc0a680a900d6031c08e8191031a046c4cf819312aa00dc13f8aaf0bd60ed438f80ff016606340c989550bd606444cf80370bce1e343d1885f099e2a9a07fc47d08f62ab430f8aa2818f01ac05480a70ca217ac1da8193031e0404367871f018e040c1ca894501fe056c23e847b149e187c521415b8326063c4a28a29006e09fc0ad80b081ff064c0c78945145200dc13f82fd031a28541da85eb0e3e183c32881830762055c0ae86b1149e1db4212873b112a225c3d384e701fe074c0ca82a3057a28ea0adc193031e2514514803704fe063450a85af076a17ac38f860f0306179c0c887910f0222543578a4f0c3e01445218b050a4217642c084cf1491040e1da85eb00d61b3c38f860f0152029c0c6818f023e282c08186b11445040e0c68191031e02a4035811f1312064c49e803704fe029c328847d02061092063c0a900d604041da85eb0d9e1c7c30780a70ca2031c80a815f0326063c1ca8945149e056c521415f876a17ac03586cf0e3e183c05480a70ca2064c0c6818f0322047c49e89891446285c0adc281029711f4212803902071b5444a4101831a063c8a8811f1449031e03585eb076a063c0638a510d9e0432063c06b015217ac1da818d031e047c51286f3021901ae05480a70bd60ed40c9818f018e23bc526894d00d609fc1408a2d0dda040435486210ab61c72080c0a7018e01ac054818f149a064c4a682810dda040413e8a310cd609fc516827914720e740c68a210322264c47783b50756148c0a5810301a2034c06a8a4114ce06c417786f70bf1052e063806b0e5a1b140c78193129a09f451880a70152293414086ed0cee29642c7847907320e840c68a210ca2060c3d087a3082e21743a485b502b6297a0a1c15702be1e3c0814101831e064c4a6827f145a09f4518819113260ed41db802b00722954311824303f901ae0c6818f018e28840c9894d10a601aa07ec52306022022035c18f018e23bc0538159031e031c0c8899303262534016806b0286063c0638a4d031a28841b98193129a029c2f583b5030602c43c8814b01fa1aa438d8101132e44dc51e8b1106860e8a07ec18f0326031c4a6814301621e440358a4d031a28841b981911326029c2f585e1076a060c1d5876b060214441d180d101a603541a28a4114ce28c4177850b0cde03f20a5c18f0326031c4a6814301621e440c68a210322264c0a586a90a22034c06a8a410dea299a0a5c06b031e031c526818d14420dcc47780a7030604040b683a3068a28c4337814a82db063c06388ef014e2c4431f814b8dd617e2080c191031e031c4c988ef05ea0c8c520406b831e06340638a21032625340808a5f00d602043508a3880d7031c0c7810114be1b140a5858b14c60634054858f20ca172c52683490ed2050c51083730322264c0c9894d11de060c81b8a4106461aa4180880b07461df43e080b102da00ac01c80d514aa299c1eb806a8203063c06386c5029606342e58a4d06921da40a18a2106e606444c98193129a23bc0c18083206e290419186a9060204020acc5e107561c84383414b831e031c52686c506921da40a1818d14420dcc0c8899303262534477818302f2056c52f80830b6a40dc0a5815882b71c842f083ab031e031c3b3860311de056a0bcc18f018e29341a48769031a28841b98191132623bc053865103061d244668ae105ea0c040acc1cb1481050e0c780c7149a06340c9894d11de02a4053847908fa11dc83286ed14be19a40a140c78152029c328818d018e454c08c822504a605641c8831f0caa1aa429181790d8a455440888c70f460ab40628104855b02a40638119031a064c4ae9153044a094c0ac80a70ca20c7c0bc91550d8a20444658709156e23243b88371151a0dbc54f802b006e2a04881860f0c46109437641798152031c8a98119044a094c0ac86550d52148c0c6818f06e22a341b78a9f0636064c4ae8347014e19440c186910dda11f40bc8a0d0cf22ae42c882ad112a1e4441a8869015e10dc22b86a115750ab60c9818d12ba11f4192417988fa)) (q (ReplayFast.packedGroup 6 0xb3c3c7479588aa0d523c7c4ad20951e368348fa88eff004468f47718c62363a3b6c0111a651cb60ab872c8ed3171c0be474b889626ea341c0130d051d2625690f88e8f13842568f7f0ce91d0e31888bc8e7f12bc39f4741896243e239fc4ad1ac11cee6f8800f1a350e6e1cd83d08e6f35c40078e608e6707ec0ce472d89d20382394c013002234ea391c00d002230ea38fc44d1cb51c2600984d68e0f15c421547058c6a18e474a46f79a6e004472e468d88961a32379c6310be11bc60078e448ddb070418281bc8dd7002c61a41fd852207f2370c0b500911b5605a80748da7208442484568da3369c31a8db28d9f0fb463041fd837a070418281fc8d9b32040088c368d9734c40048c5a8d8b002c0098c808d83274473446bf8026374a35dc0131ad11ace007800b18711abe005800f18751aae19c82148d530fd44d3468f8016004c347414b82960132350c66900911a760088d96850f0a1c1dc469180161a3e0078c348d1b09247d4468b89c23f1c87c4389871205f2342c26b1f511a0e0088d068cf312c47df467589c20f4a339c14319a119be13281c08cdb0e44668866b801e32c2334cbbf022214dc02646618a4e131a32dc07500f2169c0974655888e17ba329c5b9184918962688fe28c430f9c26881b08c3f0c9c1af82148c3b10ac21385b70b3215da309c075201e01ea2ebc35f048d1756341840d00f1174e0c7901c8ba318e43d445cd84ba06ea21ec36106be10f41d7836106be030c03a45cb8a4e133a2dac73d0c6219822d7c2e5037516b61af83571f8516ae24484488b0f1cf4394458587061f7a2c1c011196910f603d848900e90e5621e83948b031ccc1ae87568afb10ac89c909c85b3008c16c90b1037d15ee2ed85dd099d15362f285e9099d152e00c81be8a43006460244ed893e13b4251451188c21acc1a444f5850e030a276c597099d139e58980091665133623885b90b7e128a265c245047a0ee2232c219062e3f0a20ec551083907ce232842b03e6109a264c2e505350ffe19c861487c700941ff84f507c512fe2cb859f0851122e0e38479859a06b429f89ee88ef016422f843d084d1176279849e88af0f5421bc44b13ba10aa21ac339053905661f6815885eb15ac17a909f0855109619b829c882f00941f143d7899a178c26543cf89a240a21d0c4e120510e7e31984310be20f941e48355079a40aa1cec54f0c6e3eca1cbc44b20dd0e5622085ee8727227436543918026050a1c7c00f19650de6114825904250dde31d812c831318d432d40ff8a3a03fa07ec18901f90dce1bd910a86df008486743558c66409a1a7c5ff079d0d3602a88aa86931814245434586fa43621a1d04d17e100c63198030823b17ec08e40af850202ba192c6451fe10c8e319909683f3190c35d41f783f20ecc0fb431f8462438218dc05921ed0c5631e907a84c7098c86343018c7a41f217ac64b21310b4602e8964821f063408742ad8c92429a151c33720a509fe31d841a84fb018466642538a6244aa112c0251159088e2ff910883a70e3489941cb871a43fa0d8c60d1fa905e64bb90f482db01844c2416b80c2417a0b0c3810e6d057e327903a82bb0ef42ea415b8dc2186a0acc4ad029b2f1426f8f7e82970c440884143802232aa08fc3670b421d6208ec6b10c510436193912e815f11f405788c30649040e2be85db0af5040612e81c0818f13a41e940a985ce0a6a053c59b0ead01ae1418272806f090c0cf402d831a063c054806b005a047c08e80a7018e00dc2d68a1b0d3623a44e18722818f06340c7811d023e23a40ac4037831a063c05480c700d600b408e8191023e26242918193127a1dac0538651030604041c78371141e040c01b8a270e92232c434847d0d22288a01bc0a7018e1dac054806b005a047408f818d0322063c4c4852302020e3c1b88a0f020600dc3f6831b0726064c49e86510306088c0868a0c820706340c788e90b0a160c5138a190cda1d0a080c18d031e02a4063806b005a04740c8811f1312148c0c9893d0ed6029c3288101112e040c506834504fa00dc2e985850b06289c50c86730d56288a01bc8cd0ca206340c1818f0bb21d2401b8a268207063c0c9818d127a060c08185d908f211f450c86771445040e0c6818f0285040606380a900d600b408e818d0322063c08f89890602064c49e876b014e060c0818a0d0202050e2c28583144e19e450c41018152063c0c6806b005a047c0c180c70ed604740c9893d032226241808103141a148c05386510202289c086c67502d6288a081c34504fa2b82080c0c7015201ac016811d031a06440c7811f13120c042918193127a1dac053865103060d243a48ae111960a0413e88691446283423c8677143100de0c78193031a24f423c847d143219cc511402d80d602a4053818d005a44dc01b811b11ea1c8a07fc0c9010b041425f884b0f4100de0c780a7005a44dc4758722805b02a4035802d010a046c0c7858106aa2922016c193031e01ac05480850236251401b8a4f08fa0a042d780c7072a0c04291876b030617643c0802d028602c201bc18f00d602a4042811b0b5e031c1ca85230ed6029c0c180ff006e28a408085d910d21e04465810d020628ba086c0ff031e19441da83b10cea41ac1a783151475040e0c9818f128a17ac2f6827d016600ac01c8a430c46) (q (ReplayFast.packedGroup 6 0x16c218ec5e70bda104c22486770ce208dc1218219085a0eac272806b0a26112c0098bad17620c7459d45138d4618140098bad17622cec2898bb889cb179c2f6841300da11241218a1d0fc6004c2724a1d885a17b42f384130892090c11b806d0432112c50e82491346004c5d84a1d88da112c2168193031a025c00a801317622c745dc863b07de324a50cc0131779285e01290c2942b00546044a1387020cfa508c1d7055e0682440c3f50c3622041e94a0d8c161be2505c2b70db50446296811092d306845bb81a28b5f182c2d745bf8946128429385bf0a1d1d6e4b481bb037a0b94013850e8b431d543ad855f0b4212824ffc50f09d9094e4ff84c904a60adc85d849e93ff1c7484989f38a62127a4e9c1dd04b631421a4c02704ba06f4149834893371d54876899b0eb114b62968533093d26ee2aa87e89367149c2d085ee9363015402c8578935b0e14079817a8eaf0d8c3ab49a9802e03b245cc9a91c4e22e47a949a993523d7c2aa8e28935315442a78e2e850f0e0c14349a780ae08bc107499f83ce067a4cdc4c30941264e0e483f514fd0d4e18183528c9b18f435a90ac8b0b0c0c32685850f89263689b85bb0b2e15d2174c26d05d1252e14d829d060a1372176c2ed004606fa134c2691295262e4c5898d0aa2154c79b498d9e821554796498b9c4a386c2a78e1893131eb46ff8df70a9e37d23d6c7ad0aaa154c73a42618c9e0194197826090bb128c2e584a08afb15f47698e090aaa3b0a2bec57d0aa6153c703457d90ba384225fc4bf0af9261e032864f0425261615782d70535260e847850305ce02a440c8981a27a03c22bbc577020525f614f9147053925ee0d38eab1d6212c46a141a792f6069c6a4497b896e12bc767497985aa0c3407645778aee166485f4975826e0e1414f496d845a0db24b3c1d512cd1da604b8769013525ae2d1812e92d3008c17181b892cf089c0cf4965856e0a6c81f829c8d0f076c0d0448583b6180434381ba812301dc242809120ed258608a80ec86cf1ac433f867b06ce16843ab457d8a4e15f23f6c4ad0fd923e60ab808890fb18d43e841fd8c0a07f207fc58d01fd0d3e012834e906b015c47c4805877a201239bc01910691ca6394873685eb192c17a446780b2119a439c63910e5202e31a887c8d57007c405466f8c0e19ba105c6390415193632686aa86f3015c1bc4707802a418223bc0630e0d0f8e2ff83e285a3191c23b426384c6007c168495f804626a24aec0b5189925560088d4a90630ef44184953804e183441a495187763e524a7c0111a810e2600d80b500a62b5423680991f52170c1c441f380b207ca4a6c2650c0e06f24a5c25907710116013860d1016383c02284838526120a4a3c63b118d152e30081e50a95203602b880c9023015c40849459cf618ec728494380ba085249fc00309b524f60088b54926f14f48944933801a31c248dc00d18d1240625784ad1b1514561de851491ff1ac4313411995ee298408c8ac091f3193440848f78e9a19f247ac3ed029922a67be8f6b07a222a40d548f3895a3e02383c64b0e0d23be37d862c91d717c440f84df07a60f147df42058342068c0e18219040a06aa474c1a10346075c11c48d189be1252466c53d0171232e40f88470cea0f1487c480190020f42452c2371149136e30084da8b0f18c42c348c98c6e22d2463c4e11f7e21c47be83c50ce922f645e8f5b0c763bf245ec6390c6e3bc245ac551116a3eca45cc5531eb505762fd815c916b0f1c7cd48978c86225a424c0111ab114460ab82f687c31544424882f1edd01162368ad5218e09bc02283e10a52144420848b3856e126a458c6051f1922b631d86371b9d22ae358862a9153070c4e948a588861a0244ec00d18cd225e11b84430cfd22560098e3083fb07f4358880a91231d3436e488f9cea18dc744488b8c7218ec7b0488982ae049a443c87d153a3c6243ec6390c763d8a43dc2a1093521a631b854f1f71217e2d184c690bb1544766485b9aa618dc6a348598c7237a242bc3211fb1215615f80f08cbf3fac32f483592ee20d2429c0111a8d1c2e38586da90470044688480d901a208a428c22f0345212e349862a823f1b6c08f86d8906b432463981d907be06fc0d08283070644341dc44db89b6076c0d090f3033d20960068c3a9047192486d481382ae2162408d0db101b08bc2e9480b88da09bc1a490c685770aec0d14809861e424a0f9c64703e5201632585f89003112c21690be8ed7219455940fd8ed603f23fec0111aad1fe60088d2c8feb00446a647f38022356a32ac4450ca91fbe10e82068fdb12dc6ad47eb816a196a3ecc57101711f5631d8d2c8fa33ec481947c1843238123a2c6330e891efe05a807683fb2b54236826f218e383c02281fd2115011656a846d04de431c707908b008a0f823bec55114e5165627185948e8b18d46ac45958ffa27ba2a1c847114913960068b1c896b18cc3df43658bc617a4224836487e3004c68641458962125a045c15708aa18cc7c88ffd0836139426c83f1104e20947e5808b011a09e4059877d10c2150c25a81450e8a16523dfc431059d1ef60078d868f77003c68647b988aa27fc44947b5801e35a23d3c4d111251e960048c8a8f47112c05047a188aa3b6a1cfc4310be23e6c8158491073d09563f782548f2f0fb433a42cf8aa2) (ReplayFast.packedGroup 6 0x66c0a4829d062e012c1f38219035608245bd863b040a093c0298b348413138417c82bf053506ae5e58b790c761b9c33a41498bd617840c6819101de02a428340d5876a0ec41db83ab0356233c0c188cf016601ac4bf8001043217ac2f083b5031a0eac0c8847b07460354301850701de0bbc0a4829f0c760c5c10487db1efa0f4c3f18b8917ed11ee00285fb08b6289a126c2e701d901ae059806b049a014c5a3424d80d6035449e85fb0c0602cc467824d057e11ec0298b3e88f700040c8818d076a0eac17780ef09a2064c23d863b17be2fa45f182f90092448c5908be707ea1bf4441424d816600040c6819101da093223dc3b5000206341d5819105de03bc23d851980a62d1223dc4d10bd6064c2f6819105f206840248297081e00b429e83a311be0f4c40d882110523f4420f81af08960924845869a87470fe45fd83f516450be61da8193076e06440e181fb2232237a035c18d016600040c8807f049a03b415f88cf0bc217b423883ab00d6035449e86030bf608642f581930486015450c847b053a066c02482f9081216c41fc8bf307462f7223dc0b300aa286449e80d5119e0edc12180010322063412680ef09a203b415f85fb076a180c10c8193052e06840e181fb00960f9c17c88df17be30041d1c63b04050be65ea8bcb17b22a0c5ed424d919e17841d580d50c0617ac287897d02c2128a101cccf036b3db481940d58166036406a41ab8f32002458f418396ca002459240d98bc2179c32289b10ce1035628c80b3919e17ac2f08193031a064405980d5003a263c4ab86990d3e03b407782e71f46141a06ac0d507560ec41db83b50f3200445e740d5919e03545b2801117dd035606c80d482932dec5908be313262fa206cc0b3002a289206ac0b301aa24f410c8193031a063c04b809904921a7c349844b0d3203640168139062e28642fc83bf029218ec10182050fb6066c7be88a922361d741ea83d1171230520a4cb5d00222f7206cc5e10bce3eac0c6818f026e3e8c50f40d7849226f206ac0b30326063406a8249012e00544bf40d58166233c6008bd501b22f8406a87db1ed606ac0e18b67032606440048b27002a012206acb810432064c0c682070c72304c0a480d7012e000c06a4149840e18e460981b501a9035e1018317005a14f410386391826112c34f80d70ade256c60640d997c208640c9818d131e255c124844b0d3e03643ed818d031e081c1018639062e304c09b80d681b306340c88f7d1ed60f540d784d110a9035e2f085e704060c5c01685630ae903561d58203062e0c944be40b381662d1c06a8bd5049e24f410c80d7210e090c60840d781662d1c06a8bd5049e233c60083ab00d61f6c7be8f6b206606ac0e1897f032606340c8805100920f9c00b83d31702035c06c8998816725c449e88cf075601ac2f085ed08e2035405982190bce052429e884f062e060c50c85750c8a0efc2fc80070c062ccc4be8009002e2c4a0c1c18d031e04da0a4c63b043206340c7802d062e08243f081391f3e17ac2f08a19166e191420e8b3316920efc25185f90012180c5898fb70a1d02ce0c9818f032202cc22a8bd3049e05244a08183126905261278455031a063c0c881490106283c0c1c0c516c902ce10c894912b225c444289a304fe418c1a38371049e09344138bd31efa06340c8814907a22c340c9818d030606441f3803908f62c7c05980510f22066c1d182f9152925c6216912492b306340c78a370102286a4a4c193031e06444b889391292093c1da83b1076e0eac062879881ab233c2f085ed08e20eac035893d076a064c0c6818f07620edc0c88be10eea2f7c5a08455145e256449c824300ee2f9421686331ffa3e4420d83e709a203544138b7b1ed603c415f81ad038600f40288b20945f06340c8814908aa064c0c78191048601dc5f2842d0c663ff47c8841b07ce00e44138b211ed6012c028801703862dec06b81ac945b005c02548cf919e198c50c4a298c0a270a467c93d0486233a4bfc97f164d233e02a88ce944f17842f385730ce128963f18a2396c200245914a1f8bc2179c2ba833b0ae5287666e8206927b24f450a4a198bc2179c2bc8670942b2ed40078b60867b17840c6818f0bce04e409b833d0ae526461d883b70886091a4bfc00916cd25be036822f127b004c49e49578326063488f48cb8bda179c11b84488d370eac03585b1167e2d2c0e48b128b63064c0c685b0863b0ef450a406d84320eac036831d0486233c0b4867712ae1f8c233806b0d36232c467856d0ad6119c00383ab07620cfc1da83b7002e29ec00883b5031a0ec41db83ab16661e645b98b5116a6093c1908157150d232e4678467000e005c00d897f132200444b78b5116ca232c3f04991876a0ec41db83ab14f51a6e12188cf0d3619c24bfc01116d11a6e215869b100919c601685eb0bc206341d885ed075619c24b7c3b507620edc1d58b6f16661e6431a8cce92af0c744bb87e287f30fe459583ef180d1f8e0068011162919de2f585e1031a0ec42f683ab0846192c0168671869a0cfa2d8c9910b6225bc04389568b63064c0c6897e863b0c741d883b7048e110c50c431d843210b42f085ed0bce104c2248243046e19c433b806d063a13940098bb11772144c59d847108aa268c12486070d45144e0c9818d003e09bc04b44e58776)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36601c800b0012064c0c78ff916a901b6036802b00120822036c0d900da0f2c07c83bf023503e62f585e1031a064428380f91651051e7fc83a28237046c00b8b1500222c8a08dc8db0071036603683cb007205b42f585e1031a0644247850701de005c06c814716350366036803901b2046c26f8193031e002c7fc8bc6823703640c8818d0bd60f2c2f0806d091e141c077800122420afc4af803907a62074410884511463f4408d87c50dd209240d78bda81b306440c685eb07961784036848f0a0e03bc00b800122420afc4af8039163e2cbc26f8bc5103a20844228fd113ee06bc1638b3080db00e40b6818d03221b7c17380f113520a7c268833900da20744228183163603644fb8b30830706344c180390326063c0c1800b1ff22f0a0c1c18d03220b9c07884d100720a7c19c806d103a211408d8147807205b40c9818f00163fe45c7411b8326063c4fb800b1ff22f22036c18d05ce064422780f08077051c0d7403980da00ec1fc895f00da0ed41d883b7075600e45d6800f0f3100e603680391762003c5ae403980da046c01c802d031a064400080ed00a611ec15f83170c7606d208dc03b01a9035e1dd89ec80db00ec01985d3007600cc01c802d031a064400089e101d900ee01c802d031a063c1d883ab077a00ec4af80b30002009400b8139067e192c214847500da17ac2f6840f076a0edc0fd818d031e04e41d58273040a035c08d8183179e0724591418392de067a08dcbfb00222db206bc18d031e29e45158adf01ae046c59b40d7832606345688a790102258a036c0b3000200e401683ab076206340c78139067e192c21489910ba500f640e88a313dd00ee0c9818d007900e60c9818d007600e401ec01d00be11a404c403980760ec41d580390ada15ac19f829f00da035c000801701d600f206bc03b01670ef481e406d92be00ec1de8253163e01647db403d8ada0eac1d8856b067e0a7401e85eb17ba004c5d882b709d900f62b683ab076215ac19f829f057e00f40368b42807b093c81987c91ef202ca01cc191031a00e426880ef004a000407882e7007a01b45ff84df17dd02ce0c785ed20ee174c03684430432421c5fe403d80da2fda01cc3b70756257c139803b031a064401c82e70166285c4d48001077a17ac0c785ed20ee01b4204842108462d0c2d885f90bfa081201cc3b70756257c139803b077a17ac2f08193031a063c2f681912242016403b80071f6e01b4210802501d62f745e78b431646102449d824f0b6200e44b9403b8bc206340c785e7007615d42b98055041900ee4af818d0322089401d8c0117aa035c0c6895f044a00ec6008bd517c200cc0c88b47007a13440c180ed057e40cc3e6881f07a60f9c1268c01164e19645f9418380661a6a01ec18d03221a7a01dc2250066257c29e83b5032606341d885ed076e0eac0c8818317be1dd434c84cd1682115437384190596209c2688f7d1ed603c407783d1057e005c0d68b21007600f449c46e78326063c7d0469987560ed41d8895f076e1dd41128bdf031a064406bc01d01da0afc07784d100a600740c9818d131e035c04c4183830600cc02985d2830718ec112818d0066257c29e819103061a645e987b909a21a7e077869b8002174a34cc63b0a7a064c0c786971f42281234bc827105e19d67b585198eee144e81987731fb1060e0198225168a257c59f818d03222ccc2e9800101de03b400484d1057e060c58941b5836a3f62036c193031e174c036807689cf0164892447b9666003c59d43f996ce003c5de43a3801e2c72165c45511263e3c20c425380122d6a126c193032228b2104c7e316c1060e0c981910092012c0e183e711bd03e600b80ee81b32cbc2818b2881ab063c019901c816706340c8824c80d7093c7f4403380d600cc305893d0bd617841da80d50eba02cc00180d905ca094c2fc84c90df2066c34b875a816700cc3ae8a1901f201ac019860b0165036650c806b0066182c2f0818d031e179c2b980d9027103e62f0818d031e179c00283bf0ae604e206ac06b0066182c49e81db01aa0b940df40d581aa01ac019860b00060b2a06ac93d00d6076c2d78033806601ac0298512806701ac019860d004e0eec059c0d9000d00ce035895f127a065406a893d00d6257c05985eb0bc2143c2f6847112ee063c07c818300662c9c5898b29162a115449d8a5d01923d72019c183001200cc599418389c213a460b40f9964a2d146058b65180603e4271893a816701ac49e8977030624f42f5806b12be178428784a30a7a25dc10483a309d202ca1d1c06b12be2cd45c08b7b08aa3f5a104c5eb00d6257c2f0850f094614f41048b3517022dec17cc63b0f71082649e85eb00d6257c2f0850f094617b4238853d077e25dc10485f90c5e139c49d87b9164e03e45b342098c0e01aa102c3a307f22fba0d5c6071f1900ce01780328293076c30081ba81b3001406c40d5940200245a840b3965e00245b8406b81660004467893d0326064403580d50092066c0f7814903562e046008bd5041230320d5c93d119e02cc000819103260354024819b053a0c5c0d58bdf17a618ec102824f0a3106ae46780b3000201ac49e819103260354024819b0292012c1f381c3000a06ac5c18bd714fe305c30180d981b217e20d5c0d5127a02cc0c88001032601240f7806b119e) (ReplayFast.packedGroup 6 0x70c008800d0fbe30cc31c8323077e30c47f48871049e3dac60d81ad00a61f8c0039117003a310c1668c2a8fc700440068cc10fbe30cc31c8fad10ee0a84191863d0c8e30fc61c8a730a7a1284252802d21ca31023efc64910223302191c00d00221c8c1918c33198200340088835102231143278643187230fc2a78a728fb318ec31a8c39187e1d2e629844304860c6c234840d0cfd0c8e3918011001a0c8c61844f7939e03b427b8114879b27043a589ce864700440068cc1012200b462084ad0fbe0afc7dc8d0510e217c429e8f6b07ca3e7c81981ad1836070c08d8951006e30e461b8c3f08620c8c1e683c8812318ec31c86351872311461f83bd00b2061c05c87d901211f7e008800d053e0a6c1ab87df0c7618e431a8c39188a30fc1de8059054e02e4048cc530886001c8a180908fbf00440068cc1005a310414f83171f7217c47bd853d108e093c60d811b1872153c3c78c45054e30b23e4c18f04721e660f4819e8f270bbc3c8c1d5031d1dd63918c85001235aa1c5c38b142209740c782b3076117a62f48b568413014c0b78775031e0824416477580a6097c05b898e8ee7182427f875b89461cfe24f8351814a12042dc859714e20642034c35100d11b9e321907286a70d5c1a946cf844e063c1c0838b042d1ab629a871a876b0ed47f242f580b20bd21a2c37b0346068418283448d3f0e941d782728d370ce40afc29d02be0a7a349ccfd112e1a4c629469982ae138417b42eb8dfa32920afc30302be3f0c87482fe85b70b6c175823881f3190c11880f9042a084c0d190d7050a0cf20c0c139030204f2073c0010afe2ce427980e7099e168c54246778c6e3c6a2d5d0790b5519c631b90288cb33ef467743f989460fe42504657826a03a44c1465585c62fc2329c29d225a0bfa2f7c061054e0ee421245ed85260c140c74043808640022f5c3330bcf0e1c14f45e1800201ea2e9c38b0ecd170e1bd834481631ab446180b088fb000c0028ada83030dfc0c040b188fa02c22d8c4fb09450cf61ab837d031d098619e822d12ce0984508818e8b5317cc81145a58f9e2f122c2c5fb115515ae0b780ec8a67316c3678c588a3736ec6e084df1b79136e26d8db488c311840c844e7801e358a26dc0131bb105fe4d6817e899b18ec7dc44cba012396c74284b71a69131e3f68ee50962355225fc73f1dd50a06145867c81630a04058447b861a2efa1f1c60d1fc612042dc8190819303bc07a853301910b1e00e816f01dd04d64c1850302d204d425141418bfe00940a0904f0a020b1c1f185b908ce12042b0819086d316f42e184a283c306bc7ef80e083bb07740f0818e825f16a41b4812e88cf127c32984a2889f0efc4e1442b80360eec25e81ef0f26100400d804c8847153c7c9442190162a7444386331e0d107e22a8f5c88331154129440f86ae063a016c02d12c90a1e016828684d300b41344409805a26ca1fcc02d097d0ee6016858486a700b41a943b7805a25a21dac02d127d0ec601688e8875700b432a43a3805a136a17ac02d05e90e56016839483e700b40f94373805a132a086c02d021908e60168238869f00b41b94241805a090218fc02d063d0d160168b76868700b41a2433d805a4372196c02d06850bfe01687de858f00b41a74209805a0cb2101c02d1329064e0168802832300b42f7418f805a0ee20c6c00d18ad060e31b854f05fd05b662390470ffd05a6173829e8237017c28d40d585ce2062064c307022900e631d841e806713a423c402d80660e8c016896f0b4900ce51285e70bda0e8c016818300ae01542f5819303220004025896f0412112450c863f023628a4203402d874600b401985d3058e014c0648b42805b064c0c7820317ba00e429e802d062e0e8c0b6818d031e016422186710cee2ff4818842b0c6a112c1068b9916c20024591897708ce2f3c5a1824f208500e601c8bf70746064c0c7833d168603545cc816900661e6a19ec3a300a6174c0198b610012003c5918467176903560b6815701932d8403f8193031a063c1db83ab032200240078b23176a3fe44bb8bdd04e62f3c1278a0f018a266201cc3a3007203540648033058f05b40c9818f0f36174c5cc8053058d00ce465803281ab179c01c848f0bc215d402a833d01a90326247818f031a28840c889ab0bd6179c5b084c701922b0a01cc3bd00722d0c7c28a22807301642e982190746110c5fe803907622f7481886351446064c0c8897700922f3c0e18f988763064c0c782028073064c0c7803904073fe450a403980fe01642e982190746110c5fe848f02da00e42f585e1031a0edc1d5819117ba40c431a8b6100122c8c4bb801b179e09cc5f78509049e13841018a8b01a627321d1c4e70326063c03e807700ae00ca1a5c63b1f4d0b2e02f90fa858f055c5a142538c6e2372126c6410d01089613290de8307060c8924209800a174a102c4a51eb905a60c6818f02d1060e4b785d282db00e45be801116a101b602e806c82d315b40318138828f12b47ae411b83260644025834b009103e6118819e81b3112c32b40d786720a7a036c26b0f8900e603683e70072093406c8b148073036401c8193031e051c03683e7049901b607c806d0072064c0c78ff901ae002c5dc40d78072015c06b40f980da00e40c9818f00ae01dc2e9823702d2001c7db80251649)) (q (ReplayFast.packedGroup 6 0x1b7630283bb13851b6636c86dd0a6230ba3d5c7f31dc9056e1fa81c910ce056a2cbc6b90f5504c62ce813087c7165c53883e2868b0a741a2829a8a3f0fb44fd851f07a5107e256841e909f263411e482f905e0a6a04dc649013520c630380908f270c143c946cf845a1b3a17dc63705f51f4e01087d286cf18f41b347ef8c6a1fba1f1c02707c5170e19889748693181c1a441fd803e07f2295c5fb0a550c6e1de831a863f0c7c418459b8bf623fa236c3050b8502ee23680ba8b03166c2c042e98c0e0ba21bcc64906f1043e131810e905f005c00e849f01d22602416c02305c603ca404c63b1d99105e3028416888b111403c4803801e32ba3f6c291031d1f9631d8a1c852b026423782948fbb25842874713895e3f9a28dc46908ed0c0628d83011d821384768430189c613a475c429588c6064211ec74d0dae08f4448829506be0c3c3ee423d847a156418045b98b761ce2207c37d05fd0c06448874d0dae0c3c14a83010e9a18fc33d829511221b5c3ae8809061e1c742ee85e30e72110c24f8575054e0e1c1b9423d91221d3436b830f077a0efc3f2823d081e18fc39c85bb0aea178c3ae871c881f1d3444886d7061e0a54180c33306e508f6358874d0dae1c4c14a8891061e1d3431f867b06e608f41d583010b72103a039c07303251f963a686d711220c3c14a835f0c7e1f7433d837300e700141c0838d00e604da3eec28f0ec71d840c742958e9a18fc33e8891052a0e1c35a874a852b1f74002863f0e9a19f444882b5054e0a7c199874b052a196a207d1370ec6103a3f1c0131e511f7e0098dd08fbb18fc2fc863f0e9a1a26344867c8fb3168c64381c718d9139626482e50c1613923c8c5b70a1e178c2bc476f81ae0ee61dc84348ea3018419b827d0ca608523a5c2b1056a063a398c56f1672226c19d86450fc9134e18684d28a73086425e431b80b200dc29c831a8e47063c11c81e703390d0e30a834319f91bbe3ee8db8813709ac02e821300e2026a05dc0210175164e00a8053016a1da22c7c023074516361df855a8b17162c68984b71ba9162e25884ad1a1916262c4858f0b16163452d458f8b12295c2c98b028b1316242c7859114c91a9e3778731053d168e62c8e5d039238ca2c3c7cf018d15fe7198e3b07da38d2263ce4b1ca212b472244bf898e12fc786453580460b8c28e452b8a5214ac47f451d85361396272829e8a0b0fb406344e582020704886833c89033f34559446b808a31e2217c2e5054d021628e8084836318cc353842f0cb9011e00d860d0362011c0df44238c6e108a230c46b08c1103631b845508450f661de83bb192106d614d829d062e0afc0da43cf93de03843cf88a686df0dbc63d863519390dbe31d863318f90d3631d8fe685b71554539424d940a1dbc2c3409f88860932048c26d070e0702022c045002200346608091013e0b6c622834d186e3f8c0d8860d004e120422583a3082214bc29a849f14161c8c62084ad07b22e5c02c8c38869b0d343918011001a3304048809f142200b462084ad1fce310c172829b053e0e2c15983810f2216ba1a6c011001a0b6c0228cc10122027c1df802d093e128c276857b0a62165c29789b1162e001c61e8023205230ac2748c4305ca283216dc091198207ce5089019030e059e11c818f03aa067a0a4c3ed1789011602284d1002200346608091013e07cc619834d186e40a461e90c104320b6c1218149187e09240b3434d801a004426881f318660244022860b1982027c1dd802709fe14143918c2b000e3e0c02c8055183630e461681570aa20f843d9875d024e0c84622404589a2003400881f3008a30ca0f9c011001a3304048809f045e015c8608c3d2052139461b4045801a00442688cc10122027c0228c3f03e619143238c45187210c44d78871030630b47be8723180a009c00f8c371126306a0f9c00d0022011461f80911886330404f81f3186e0f3c1da8c3c83e7024400680110776009c0f98007187201542188c2d150626bc6224045801a00442688cc10122027c121863d218230f41918c39069a01148148c36869b00440068cc10122090c860803703aa027c60d834d06de10b42228f91186e42a422589b886df01f434080db025d0d3620680c3091219fa191c63d0e95027e317809f0fb230ca04fc62f10210246660800d00220c8c3ef8c330fc6024404f836f09a214041a6436f813e003400883230fc633043f682f518721f7c61980911882128c24f853d094a426c2bf409f801a004419187e319821fb417a8c390fbe30cc0488c41013e128c24f853d094a0dbc2bfcc430a2e1ea45398c3d10ca30fc43d8ab286df1d743f140e780a61d4204fc00d002230ac19187e319821fb40478c2d05ea30e43ef8c33012230c4268809f094214f40738c1b12a20d3661b8517205230f2073c4d1049e055c1a68c4309fe1ee461b409f89a200340088c2b06461f8c66087ed011e30b417a87df186630c404f85270af6133c83c85a301ce306c12781570eba310c1a6c2cd03c1039e1df80531f060dbc03d9127130a08e2047c57f1672301402a856f0a4e15ec2a680e7099e0d3483c85a300ee023c0c047e38022003462287e30fdb00b466047e3802200346608c310fbe30cc3f18219048630fc62086391eea078c7bc842d0862333c61c82cb18351f8e660819f0346) (ReplayFast.packedGroup 6 0xef4153833b13bd17fe2ff89c281ff123c07f409b88d2026c165469b98c6290c6d946758b46391a22bc01b002e36aa1cdc5f1038b211c40f84df08ad03fe07f853f077a3e140c5414389be3e042578d2c81ff14fc07f8cd10a7e050a07fca4d14aa14fc07f8e5b0d3614fc72283bd038a264c26f8a011b51071629f864b077a290c4c98059034a20047e881c5151103fe5268a550a7e03fc74083ed00b20ef44d98fb71b5e26641928e8681ff0f2c29f83bd0d361fe400680ff148614cc1928c6709be16947c088f30c6a1294632823d18c503fe29f869b0ff2093c1de867509c2055c50080ff057e0a7c18b86d107da1e5c1cd881b1042112c7bc8fd118a63f843ae8a528da30c9474646758a7e1a6c3fc8a571b661b4433a4a578a7e0ef405c8c530a7a112c7e283251b69295629f8a550b46395a50fcf75143e21e252ac01114aa29140224a558a7e34c24c9c3251cc5132e252823d099519d64c9867510f1294e6d98b9f1d25293e3a586b511ed29263e687e10a2514fe29f801305ea113250bcf85186914fe50b80591492293c2708013001e20143e282490a7e180c6b94a518026219a50bca17077a004c7c28690942f2924007864b14a21d7450b4a4f801e293a528c05910023f440078a4f00260b3465890331aa9293e009869114863432526c3bd2121292e166872c9493168c7f64a47832e26d250dc21d1435291600d80b29487005c0594a4180263b8251fc05d04d6437a51ecf9f007128ee3028e16945b01747c3420589be081411e453f859a14fc3ff48ef80ae1dba17fc2ff042d228602b87d6909713a4462482b804628b239dc6b10cf91c9e45085f08d57138c66d44839a4e348c4628d2484b7007c12d90388803079485984011096088a05dc02701761aac2418e0e8c4b108c3128cda8e1b0864124882a814b009c052866e8327064c10846e387ce1b8a2efc3170e4d16ce361889288233f443bb870c86a313fc2d98467093e0d44612801b0821140e28185de87730ee406b459b80261cea2c2c1c311dd151e2c285470b35280e501873a947318dc51bc4df19ad20ee218883a946b015c7db4a33939a0cfc1d382bc9407004c68b43b9877200145014a29885a28a2518c4a5047928be0768bed01e5265680c8994945b0b9428e4a2b895a3f9a514c21912c918962258624944f1d2c14e4a25854202a24c8c4df07ea42bc3a7498389be26422efc4a3093e260c3ae85de881f181c39b41b983b200641ef840f03711cd639a864914251dfe3bf8e1892a7254c0224a23830e063a39fc501004a1cfc8274a218af6309237dc8770d8d1b8e2cd86fb0dc5287e7bc8fd10a2528763198fac943718d44da470d8a26331a313c33702d1077e0c781df05dd052e38684050c4d012e0a5804a9433004c3fc4a17802635ca0bac175013126fe4df8c1e84cf099c754417f838e02c2077c17f01dd28561fa8fc920b1283e6ad800f1c95237646e8d668bbf0da461244118bbe1042294c52f0a52127a214c647084e10a422f843e89eb007482b449d8b32167c24e4489891213d204acd7d1b061cf46bf4093812602540254a0d890e101a30dcdfd0dfa186a505c30f2041280616680fe82270c841058113111127d62ff844e87c7183424f83e3094527b630585b309fe0f8c24f45199fa214623eccc49001636a20e2c1c50fb1168e30281cf8c8e27d20e2c5a3038a073c75648c3918632c24f0c0451892002468649d78c9a2eda311c5530c720c8441c44838c46120a4e6c29f06ae0a6a42ac8551ed218e478548558c6218d47884619a0b236c430c44118bba16dc2088f96887f159442a443b887e10ec0c849c180b2109a4dec2cd1f1214fe29f86e888f3350c6868c351ada35cc6b881c908f126e60048c889367004c5c841c5838a168a30cc1c90c311e663cc818e83af093c82c41d583aa075c0c7462185d618844624665886219924a1cde5095a377a0f0c32f031d03fe0ab824f03c1032e26f8892810b021407f80cb1479099e75a854f1d55095e12b826705fe0cf44a149b1864e063a4d1c3ed0b490e4e256839316b11656256859490ff1be41ab89a287c7009c1f1403d859a13a401e8c968c3721fc30d49ad8c6e21e2099c021026501ae0e3806a9103073c44046e78dce063a4d5c06507f1268e18782bc8a872d642a189ee9333031c16690a10e5926563a5895e8b4316841b18f76932718d4438499187de23ca4c6c4df13ad260617284d5000619ba052d08921ce02924bfc4551411200626f86d28793207c1f2880107910aae31982aa92ef0c2c19e4975808226a24b9c30d05fd25c602d80a092df0c144b4c30b05351426294850892830c544b2844b128124ee1d4893a92cb18f483a496188860b2a08dc06502360b2c234861104d6425486f8071013924de225893683bb077462846e58dfa1b924afcf7705360b4c0c74959853e1ce414e83630606063a4abc0111a7903de07b8706929319042fc4941885a09fa49fc3210e8524f67d88ae892770a443b447ef849e1fbc7c58df89273003c6a3417ba14a05ec2e380a4926b18e431d8f3691ff233c10548e98012320246ec00f1cad233e3bb83e0919715440a248c380123082455c00f1ae5225e0058c84912300246b7488786fe025a442c1510891220e0078e5c90f7003c6ba4867801e355242ac55d0321))) (q (q (ReplayFast.packedGroup 6 0x198c00d8c050ee60eec46d8413080210ac01680e30c1a13443028f8d084209743778433198a004465444338866004468a899b1a1510ce6ed899b1b8909762098421086626ec12e8011197a32e465689f51975097667b8cd919e20b3412e44338866120c7108e1d1c4627d616688c49377104c2108157137600445008d511b4627d46b14a0194020b343c34a0180220a1c16d8d4c937726ec7598f511dda27d62aa8a1a9377055c4dd82cd140203843ce89f493770a1c7588e9b1d5e1d6e2aa893e8c1b128c510849e8907004469382cd09050a1e6a980111d69038e00d860d07c6147450881d918e60b740718239033a012415982868803006c60283bb11b6280c50c8683080234ac3ad866c8803006c1dd88db143218ec341877312ae301450186630c1a0f8c28e84d1057e10041a48729118a291c19089bb072233c2523cf47147b004c747475b8ee6255c50084d10c0a1d6a50cca1910cd1eee18b87428d071a0c3dd495789da004c4ab47bb8f7636a2433c8671c8928a6319863b1dd1288e0228c4f0012346a46fc04511be31e245bc045116d062e347818a8fa71f4c73249bf937e002c0048caa9437093c08946d7808a1b5a455c0111aa1227644e8e628d2b3994297c0111a7d14062aa811289db22ac73144178a02127c276852f082d13fe01684ff077617e434a893a93eb3ba43798eee93bb18ec50f49c98c7618dc77749bd8c6e3c5240ac3bb102926ae31d86371ca9266e28c89ac932718dc78e49778c6618dc74a449d893a25da332c73d0cc925de224848708fe3e5a36cc39119f11b5e64780091ae9130e01b849b05660752230c96712da063a1a4c3bb0c1a3e344f680270a3a0f8c2778c2f05a60b741a482b5053a0d7436c43499336063c36b834909861182407c80f1445097667b88c519e907760c7825d03b9257e6b888c51ae5256616982dd101e0d3c0c782b305390c6618c87ee9277127c5b584ec91ef19243a84621804e18340e081bd057e070c31045a18c7631fa18cc8e10ade0cec2d0831891bf00246aa40a58c1a029220bc501082d077e18281de918717ac4ac48b1850a24ea0a5c5fd0295220602288c28a0740644af40bb8c1a02ea200c601080104d609a850290570efc0d548278c9e26aa191c63f11ed0c6e18d83229037182c415472b850a25da176c60b05d901ae0ca806a8d6f18e439545618d6e15823e9c00b191d1f3e15e835f21691d464f38751070609f22d4cc87001235b22b0c5a90ba61a8a0c0c0550bb605442b081808dd701ac37f40df9f0a31e2035c0df001e004c1df806b1f0a1baa06fc0df09751f1e0298f868e1b0eec3e9447d89c626f2201c4e31f121f1c44c40df81be01ac23e840309c21c34153833b057e3ebc3e6879d108e03840aa89dd04411c3606f881b080613840358a030aa2220431d89c88d23004c4a88f22880b0eec45843f1816a1a8206fc00f07e2004c3488403103601ac009800f01be209c31d8f8513261f3c202447d81be382a202c1a509be2f141ea83e708961c1c4ae8107210207d2201c06b0026003c201416d894a12c411e8f3282c7154450140f789c6226476d884108961f9c7b5816c81bf145c035870d001e004c3488d6b08060a9c1048163057e34340e181ad09c21f3446f879d07ce03dc06f4163802a058a201c9511acd058e0d980b5054e226c181833b002a016c4ae86a1080a100c0b78ab508fa058c1064209854e226c18182df04111c363868517097522a65398ef68e1b1c3445449b389be13846ec470d801e004c07f8a0300d635a438686911ade005454189938eba35ca386c63b04b2359c3ae8d7309be42e444c8ed50896210c2168f79062a1c344b248a980d622060098827801e01b46aa47db849e264a035c06b136509fe270889280d703fc0358a030fb601ac13f8a028fb71aec15382bf110109fe2f78a50840f115435885fb049e18ec45487db104e081c514827e93e3137c20f49df8f9e032a440c63b0fa11fbe2b7873111360a9c19d831906060af43a985a08f4f1bf4440451b89d2122a1e7c00f196901ae0078013196201ac3474223903e1d3a064c0c9093d065e0058c8282830efc192406b91de01aa08dc4e9059a0f3a035c06b023603fc009800f1ad235540cb851b0a7a207c3d384a280d723bc4ef80ff02360504007801301fe35b46aa806b1ad105060a089f50446112c00780131aaa34343f78d6e93bf003c08d851701fe35ec6ab806b1aed046e08d89b3801e004c65849998f8e3e220c2c6051719046e477811b01fe004c0d28f2d1dca061431d8993948e3fa208dc0ff1326046a0cbc455049e065a4c9c8ef1325065e3f28039032e209c7b58a889327003c00986bb08aa154441d8d5492b711544ad483b947a146a35dc00f0d7501ae31d806a823723bc40d811b14a218ec005801300d63c8c64386051075046e00780130bf6046c1dc8d548237003c0098d6704b218ec0058013023620ee00d8b8c9037003c00980ff1ad12006319883a8f2f08a40c746d18c7e293a2ffc0bf0cb515c61dd89f08a7f004c771451b8c76292212cc3bb0bfd08ae31f83390456096410840ff85ea03fc29f86fe81ff03fc179c51b05e5046e6108a1b191103fe07f8fcf01fe166a04dc11b003a026a23bc4e121450bce031857108ee1b442e282a706760bcc09f46d18ae2) (ReplayFast.packedGroup 6 0x37420b6c4a5047a24040b642c79cfa39dc73d84df13dd06f631d8ffa80b7098c05d801f09ca016c360805b037a07065208e46837b016c28a88bd003e06f413790c70382280c171800f1b02360c6bb8d0f09c60c8476d82f708960554050c0530141070686382bf003e09bc28a805b117a06f417181c1001e36046bb8d0f09c6336c129884108961f9c27f41c1801e360a0dece711ce6399c86382e307ee335a02dc05b04de431c17182dd0b26062a02dca19003e1394303818b13a609bc85990c7057e007c37682c70a2a016c1a782dd144e004c0078643126a257c6b6405b82de0b6400f81bd00b60702283c5990ae50b1e37f8a190a2a007c27286950c723eb4422895711a2137c66d8d33095e396202dc05b02de1c5c4c7850700820b1a21bc4e11f5a281c422843684b7180412d4401880218aa39fc3ed07de326a33fc2410cfd1c5e09f84dd02711bde4b584a08dcf00c474346df9b5a36d46d38a831b651b6e0088e328d0300640594679908a2872321c68309d2255a212c3a70cf101860308337084a44b43e745df877e177a165c643059519e61d982d50cbd16ce33c8e7a88cb071437941e38e8611940f145078b6e15cc2f185068983146441d88210b651176260845c8cef011433ac01909c9197e3a5829a8c3339848058fe68bfb0ef42efc05f1f0d15962fe83bd1291147e27087a0898f287c71b446984321d1221dc01f138909762e8873d0cbd050e12e829e80c7018c0a18e671c6a03fc73986310c7239b434986748287050c1ee41c9839226420a1cd2b0286018a165c2cb0c29050e07f869508760ef4318863908d2050c34983bd0c6218e40a188f71d06397c7458dfb07da154c0af8667065e0c9c36f83790e96063c16a829a8287392c7268e451c9e0fb42ad81431ca511a621d863108d21a4c7418e5f1d163a441f682c111e6137c74944698c72392c7268e451ca2131c1f68f810e8e134426f8da71ca602a417381690c0621fa21dc0ff08d210ec73280ff0a5d10ee3188639091201940af8827065e0c9c2b291410afe10ec158871709821b6a234c46901fe1a52234c4690a3e18bc0af88270b0222922bfc2690dcd10ee21d84288a3f18e4244cd2d00223912234c6312281117e0088d388823290c634406380c6400a040cf8518b5018e1ee8d2b010217c432382c112ae169403183ed0e2634da031c0ff1cca26346f8806303890b2e22180b9046e1604340424b8bbe05a20fbc5f1108e138450389370931020637b8647010238e42bf8e330be2207c20883d081031f4404086ff0c8e092c22f81f684970b2c323824b143e11a2125c48907da092a244c8270a7a057c18b85f10f6222245218da888d3391422fce0d08230a341e4c44b085a2702165cdf11c1a0a3443c844b085a42fc16584111bdd07de1de8f8519a102063e8864703ee020462f8e5b07ea38343d488790cee112c4318fd107923a1a040c647010226fc1658469085a0a3462c83f50f5221e433b88631fa2398c1e4c6030c310a362f8881f07ca147a040c07f01d2020450f818c810301fc2058065010214cc62c824ba05217c4268824b079102061fa81c914f2122450a8ad90492020422f90df051a258a244c1c907ea01fc2258087010642fc39f848912c51f965218da68237055c08d47d18c8e13bc37f47739236399227bc0a905ce00740b7897909ed1d1621681e28e7f0fd44f246fb801234b20c6c18d1c891b7e6d386931b6519de0ad88708c4b211c31241fd98be002469a40bb83fa02ea0b6c16d1ad118261dd8609138518a678186391ec9167602985990b3a1efa105c24f04151886009852e814b2544052458387ce160a230ca1105ba11822e9c3551c79161631c88088b0721e47e882cd1f12161445d456198e200246a345018ba60c5227fc8d912e112de31d86391ecd12764de8efe886726ac72443e38cee3c0a071c0091a8102962d180e3014a160c67640a588660294071842b06a301140cccc83001235a2052c19907c6038c30280a511ee0d4424e40a58c0a06641f180a5086613fc1dd86051f1a10840718a1f1e090f8e052843301c60eec302873f1f1a06640168815084221e41f18519059a37221f1c4210f521f444328ee31e0e3bfc7818f011ab21bf439e84b70d8d0d263a28d88814b038c05283e31d520d2476543e3814a0f8a24ecf35002236321f1c0e313da3cd44a9843286931dcc00d8932814b10cc07183bb0c0a3e340cc80a51d523b147668ec7005a351c3188ec9096e3eb437e873d0df5029630284330dbe038c01383e30a3a0d2405284d1057e254c24e44f99422203a277c56d00c60fe224ecf2f1dc63ccc49a88c48907275431044799cb2003402a857118b910ce07184330b460f72219c0e30b461aea20bd07903211006356862887f7004c67c43dd8eda3962025c0c100950f6e676801319a90976519829a81c7038c0c5860509fe038c0c5825d101a237a12ec0e31102104c0c5802d082e278412e86630dae18dc45b83bb0c0a3e3412785011446301402a818107b6128c24f849d127614f42a69077089604c43f2897d04320ea41fd43db8c0a134427784f907ba0f6c0c88561116e278402284790012323464589f5190d0976302818b004e0f8c28e8a11180a134415f82dd08c2203c51188df0dae155419087e881c7038c302873e81c7)) (q (ReplayFast.packedGroup 6 0x39da017c201005e011c19a8e56808f0114801801904f500be24781190cd6181c1008a03005e02242cc80dd008a115c0238dab171a36b2023c60704020ba417180470202134432f90091f7d03767328da91cb2395c7228023086a1952023c60705d20b8c4168101008e197c27f40898dce099432484e700ae0cb2017c2010cd6280c08c81031312181c06884e302ae126442088431f961f9c0d480e101ba222409182bf058a0c5c1a382ad09b6009c0bd8bf1158a09246fc8089089600bc372886b0bb6198456141198c0e080429a901902320a9c1698363041a07721b1c0450cc6395a08cd0190c0e14d4322866b0402280c53e86cb0032147416981dd075e0cac7bb899511860d8c1b083d7201216e42ba85e30a16046427186828d9719143038f730d9519ae340818a8b2b13a43dc44ff9ce6399c6988e6f0a9e419a273cdab1b6e25fc6d644db9be6391c26d8e728403080433644b98502064c3354201840219d43474201840213fc14087ef09ce12e400985950cf724d417b45958a421aca27fc4e70402181c29a84b909fe165433d82f70d7d19ee30385350c76208c6e945958c0e14d400986810fb113fe10084e703fe181c25c8281140620f427f84e9096e19ea27fc157002624d42ca8013126a1f4c27f86b28cf7004c7a884ff1e69165600c851d057e1e1a273c4e713022862273c2010c0e14d425c85950fde0a0438584e70e020bdc6e444e78b2a1c2c25c867b09d2139a33dc67b09721c9c2ca870b050214fa33dc5950e16080414087ef105610822cac2010b2a0a04335c6070a6a029433d87910cd6127a33dc0a509461704866466b8b7630922cac83d040113fe22a83210cf512e625c82010c0e14d405287de8973004c25c8201107a029427f8f2b0b2a280c0058521190116562aa832111121ec446080ba8a230b7416981b70b2e063a27fc0a5001e355c30383bf09d512e60098201014a0a0478f420d80aa053c0e5820c84ef009c2724201802612ec33584ff040209dc40d875d0d76144433a87d884ef080427f827709721aec4e485948a23115400784e104a635d226dc3210a2112e61e5810f0dce1c2c28689b31316280c0818ac502ae1c5c26d4277840213fc303853513661aec22a89570197032c7e2881d0aa2228c13b8a0288ef11544ad84770a7a055425c47179bb625fc6e9470b84ca09f6324827c89ff13fc34086ae89ff0b04100870b0c8e255c1de868f00b2228427f839a8e17181c40246e980b20e6a25bc4b70dd11c1641088a704890d3e2f8834f1f591c064568dc88dd3264c78246258c4a18e431a8dea8c4b373c3188dcc8403003c1008d668a23138c2884201897608042d186630f6a27242f8800f0d7618946ba4201804e08022d0c6e90c6e1682374cca30c7231ea373c02305c619ba32ac63711fd10d6124865483271dbc00090190c8a099419c894d032610d2372c02721e11b8e73b825b1d1d1b7e7068e8c8d8736b44ef8db48d83137c31146919c8a18ec4ef8e62837b06f42d98e488cf71554409464392ee39fc3188e788c371c1472a86311c9d16ce0de86331c9d16664d584330c7239fa2cac9df12ad140e22a89da89ff132c05c8c530a7a112c43386391e823f147a844cb899618e431a8f4a89973ba43188eee88db18ec17b42c79e060b1c78243f794523b8c31a8f3087c7104c31d83e2869f207c451824485ef115439386c31f25091626f86e31789029e4b2867b048a029a163c70b1dfd0a061de86070b9d096e22a89d88403015c3248265129a19bc112846d042d077e0058c448177155435b4031817600c202dc0b70cb500c6131805b0062096c3038e0f0eba077c29a81c3050208047798f0f1dca3c246e58f0d07da13a430d420184b600c402d81df0eba431c15f8e0f0502145425d8e751d0e3a041008e8484b700c4507803100b6145425d875d1cea1b9c741403184b60b1c02d801f09ca181c8638e0f0a6a0afc01881df05020bdc77d8dc71dc23bd42ca8ef885ef383c14081df003e13943f190c7057e181c29a851505ee138c34887010c763d642a18f1e85ef37746f28de1040318ec3724031a18e0afc30385350a2a007c272825b00623bec77b8ef11b8e138c31987008063016c12d801f09ca181c29a850d058e1f8c00f826f09ca181c29a85150062431c707807f09c6080422d40319bba379c0188de284b7286416382f7218e0afc28a84df0dd2228c7d6863b0d75077e30385350c8a383c863801f09ca406412d86b103be140c3a9835f0cf90806487820105160a44149890911a624b410e80ae8403140c2eb82971212080448c42f7803e13944ab42c780b60b1c723801f2032139473885151cce18ec0188e6d04de181c8638e0f0a6a0afc1408e5707ee39bc5ac88c5108639ac414825b1282077c1af8502858f016c1378607218e383c3ae8535057e14541638e491ca6369c26f82f705023914728800d0a86315c8598e4c85ef393c31988c71c890b1e303805b0a2a431c15f85350eba383c17b8281058d0d3669989471a5d0b1e28684cb07ae0d3427089250ab2255c4688fe7108218ec3f882c6869b36b41a68db4850319144ca874d0d6a0a0217bc6070a2a14d43ae801f0dbe138417b8d3d1a722a0c69942f78eba0bdc28a81bd003e16cc0088e5f1506398a17bc607132a274c0c542d99286) (ReplayFast.packedGroup 6 0x29c080c0ff1cb203fc3b640a7879601a401780a70202052c0a3841300c6159430d85f110f23eb4423887702f606fc28c8e331c8638f43a4873d032636920dfce451caa393c3a4873d1b4e064e5128a7482f738fc28c8e50828f166443c81471fa21ddc71b85131c91052e71c8e891c9618e450f414790f21ddc7e884550846390c2898e548203029c034810105821bfc0b28147095a190c324875113123eca0a3ce97081a39ea080c0a7079600bc0a3802f00d2029c0bd810102ca192430183cb00c639ec35884ad0bf223dc4c48103124e0d9c006859f18ba052c262417b805e01a4053810102ca11542118e97095a107c47b868b09a236dc3b990ef01a90596732840d1cb104061e588f70202051e209856500c5040673a888f131203be22a8f92814f01a401780ef028e029c080816500b205ea0b2c61b09be059468280590325059630d86188203186c7ba886d0be2207c1e5841300c6183c3238e391cb62f047428e891d0e3a0c725873d10fa26d402c810105860b2410d821f089611448028427085a1972053c02f079603bc20980630c8e029a0a3c02f01de01a403282cb037e05ec0b281470326390c71e81dd0de505ee3238e991d2618c421b889d148636d20a3c06509be05940c9898303ba1f342f881470896094429e849310821f9c0bd87ff010e311a0eec4df103e211c42683970925064e3238193073505967308e651cbe0834379898d103e37c40b2884c837f396c7428e891d0e3a0c31886f3103e04042258251217e14f421681e2820344744fc8c5f148636ba077c02f00d206fc2cc81dd01de04042f88f9f108e08040f241018b32011c2cc8e391cb639d47258455040e383408041bf80d206fc32185f11f3e088c7318e7d10023a4a111c6430be23e7c0f2884701de080626f89df16b239620f2ce5b1cea200474141bf80d207940df802f079601a407784df0402396403188f313060f9c62e85470bba17a4280420189be25fc20f8e64808f0d3c02341e58c9239d444784551f261d444c441dd9d0e06fe73e840d1d3103be0778e7a83273a5c3188e9082cb112c89a8469217d0406740897f1d1d03be742897f1d2d035e1df84d4819f1bf44d280cf0d8d01a60529003005e040403480ff1a5501a608083bf064a06fc080864500d20efc01781dd1c66398c7228e590fde035c19c876f08aa18cc50182bf0002397c2ac822b1cba230c0c985670abe398437e811b13d636a4268849f01de059426741dd80d21fe44778100837f06fc0f241938ec2289a080c101032607741df862f12ee02940178200841b39943188e5e83bb0404034802f03ba391432481e5082602941df8201913e018a0f2c2f71cb107760808603077e173c0dfc2f70ed9064e1df855b020105ee321869b0c6210446db40a78d62110c05380b8828313a42c18586820300bc05283bf020218bc08c812188ea018a08cc6370d29040606e802f00d202941df82f700c617ec27582f71c8a394c72485f1001a191c277879d18ae37bc52587e481bb00bc69540c78c6e0bda034c0dd005e031c0a0806881c3055c3c140c7805e07fc070861b143e031c03482c11c6d031e22a80c701c31634034c0a500d238d40708e6d0c6a287a070c0a500d238d40708e7301fe277473340e1814a38d41df86390ab214644d6806280d307fc1df806901c217ec4e1846d020218d40de80ff1c79040643c851905ea38da034c1ff077e01a407085590c36040408788790a323694719800d14863152087c1ff0c36131a080c455018f031c2e98e3281c3029407040c78c761154260406983fe046430d81011eea21e42f881a91ef2146440f8e43175e38cc7208ded018e0c8400889f902ae2224090887307d60fa422c854500d1040608c8101021e048e32384ee821f07fc30d810e823302941df855901c3018c31d80e0821f38dc3e18e7c820307fc30d82f681c3029417b8062811317c42748222805f19b4100802f0dfe022410080dd814a400a044c089005e080430380dd1cb614d46d480e11c8a043c25c40e18c0e14d46d48e6303fe03846f8883d1cca18e443c879f020103863f782810cf6396206ec201011200bc06e84d70c0e14d407081190972369a08cc6070a6a11b41408dac81c3181c29a87ef0e160a046d6859905ed0376100808901c20372087c7ef0e160a042cc8e5313423922070c0e100220a0469941018e5a0afc14f89cd14250386070860708aa280c0ab80450032147415f90eb12ad0386290804481bb080401784d6811319d40c5402f840200bc0448cd10cea129a044c75d0112037427086771cca0b0420c8e5881bb206c33a8616811319dc13b8e56805f08043398957040219ac01780dd140602242818e588113123c3358607040200bc06e8a0309be0f2c04480d102ae1434070901914fa23ec22d40e19406055c24789890206256c56288c71cfe043c31c84328113181c06e8a0309be022429a81931b5a369c2a882f88113037450184df0796123c4c4808909ce12642cc82e3008a210c814854b10521b8a06ec60701ba0cec29a82a7057e03846d484771cb1038606e82a7057e0cec38580e108ee3924008834c81c3181c29a870b1b5a369c31d86c281bb1c2c2cc80dd118e39944bf8e5881bb1c2c2cc83cb0c0e139c01182e3037e011c0f2818a808f277c2d28e5907da)))) (q (q (q (ReplayFast.packedGroup 6 0x4ea098c3290262063c05f879a825f0b8418a4077807200b40978077006e126c12181e703d60acc0c7809d0bd605861df8f8501d2183406c84fd09e60b7c4ba83ab00f901de01c812f00ee061c0d281b502c2091614f897d05aa04ea0b0c1b5007201dc0c38161044208ae16a82970e4508860c3829b055e04ea0b0c12f005a05820dac5eb00ef0efc01c8f85005a0294306880b09a206d403b8245143e340c6658321045506d601c802d025e036440587cb097a0abc10c823905be0cd2097c039077e030c2ad812e81872614061412f825e26141df80391f0a00b4052880b04420a4c09d82b3053a06d418b822a8527202c05282e1053e0c5c50f822b9a0633fc6658d0119f615541154221805a0884405812f077e00e47c2860d09a2091650f8011197e32e43388cb48443202c4c28039097a08641a38238825f26141df80391f0a01dc061c187224e04ea03bc1ff07ee287c0ff83f719f233b46798cc91eea0c842aa8189135d00e60228039030e01dc095802d034a030c01b849b048618fc5db8293202619f4223872f10b9030e1df81ff07ee04bc3e380c2825f00b403b81a5025e25f40b0c161016d04be3ae803882570d1415787c88227002464140778bd600e601c834505660abc03b87c881b7011406d407780720efc03b889f05c20a7c198834505661cd204ed1430ded01de47883a9068a0abc01681a500ee0c9430680d905be13f4279811501da000419682430756184c09785d480ef00e41a283bf014a07fc01680531f0e03641988221013a0a7c04a88bd057e14a403b8a6f006d036e4748d6680ef02940ff88bd054201dc252849f1416271c0e185fb0c59036605b80a50f22183204ec3bf0072156404e40b7894215ec089409d9016014c47885c30662088414f82bf005a014c1df8f87012a00e429489c70386067c03780d909a217ec24f85310c59025605289fe80ef029404a80090d9900e603b802d068a0acc1578349007208e40c7819f016e039c142864d02a2014c03c80db0892128423f812b013900e61a48345055e01dc02980a5034a0ea447885c3066207ec14f813f033e00dc15f83830a7a01bc405809d089609142f88f9f00723d5449e8c90848b07fc1df85f110f2207c7cf83d100721cfc1224349868a0abc159807700a60efc7c380a5005a0694306805b075207ec0cf80370432202c1a484a1068e1e421a4c80b0af630941a3811280b7014c11c805b031d0cb640580c3943e220203bc02d034a0d1403b80370486275a03bc345055e0acc052802d034a202c19683a9064a2edc306819f04320d2425091430b6e15e42f185e520f20454061807686930694192860d0752202c052854d0af644f44b585cb0a4e030c83c807780ee0004246850f068f0b8419ac7b7053d0cb61a282af056600b4052818f0472067c14880db0942127c2db832d180a1e6c014813101d60a7a196c57922860cb206dc54d066a1e6c44280da866b18344b585cb065b41e403e4325814a301419883250051088647883310ad2088209dc18f0472267a04acd831afe025409d85d0864b0b7c14f431586620a7a17cc12d196d0ba61bb8cba828b153c0a242cb8c7218ec6c742c98b46355a162cd650c6e3562103c2f7040d036643c88711fa23df40d780d907a90b0e1d783590e650ab6323827a85570bdc66f427b877e3fc213bc9c9126a3b8a127c625115a0c6c42c8dc8844f0cbc4d8420f844e067c142820e849b0c6c26542459fa23cbc1008ae91f0a320a115c431049905ee1e3817a8437090c10d849a8447153c266421f93321aaa10dc63d0d6242b206fc0df19bd08366e4803d1e09081e6728ce308620a32102c4550ef60f0c80f42019dc6146467641e58b463cb20f1c239033d06fe1f68633037e40a20eecee10c6a3c920e7c41513f506fe155849114e5064e1208798831b171418a417b8a9e28120b2c24904e2097c0c789e92189058e00a83f082bb18c4332414b9eae0d22092c4130b65044e05290cc821f014c3df410187c618a207dc0a50b7d037600a86e0819b38e4018c031005d032e39e86390e49029e1f984b309b21c0c07d8524804b0094336406989620e72023c54f0c723eb445f86b6804b009403486fe804b00bc6958047200620542d180250dba06f450f8488804b168c0348599004a39fc72480a71406262442b83210fc21ec4423812521fa033469940a78b4611e2012c0690b46029c4c48a030b321814012801b14321a544678856804b1dcc0c6824f10ae044c3bb8617004a0f82053c0550ae2062a023c0690dfe00bc695804700d2029c06e8101019611544ab814b13bd032e22a810f09be032a087c413021e17bc19c884e8297104c31d81bd040a394a087ce6306aa3a4a080c0a70eba037606e840d0a5d03762098164814f04041e5802f014e037403181471cfa166472485190e0a043a0a3c5fb039d03761e5864900c6057473f8e591cfa137c3a88a0313ee21047be87f107a609141e286431f7d029e16083dc808f01a401780a7008e1bac71c404781ba029c07f814702c61d7434880470c7625144f88e52808f011c22a81bd0326277c1aa8e62808f011c0a582071ca5058e0a380a702c619440df416382f619140c9875102c63eea0dfc147014e05ec1ff81939d26397c4f88e9082f7180c1dc414b88aa277c36f8e62828f) (ReplayFast.packedGroup 6 0x29c05dc04500b20ef46b3812d03ee32c43e38d0c815b322c64091451919029e31c812d008a18e402c83bd0012220464087c703ee2782047c12d195101de2f185310eb244c2034c069005200fc34e863900220114014831d05f101a601f8029063621540618029063a04b4677403f807e01a4424802d007e00a425f8077011e0e746b2408f802201a203bc03f00521fcc034c03f1dde00b40148ee5097e0e74771403f805a00fc4a8806900ee0b2c0968cb480ef0044034803f00ee09dc79980291ad2419c4c580550ae20662034c03f00ee01a44a8801105d200444a8863b044604b465f4069807e01dc034863b025a2544658406980d218ec1dd80091916006c0d981851c4101a631d83bb005201a436b801b0366262c833403f80ee00fc0478901014e35dc6c58d8f05963eb4422874921fa34443bf902d1fce13446c6812d05ce273c65a40a78022023e03b803f1e3e35a40898f331ad200a4258827720ce21e47f38fbf13163cd426884e11ba6023c100403f814e004401f8d7f0446360a01fc1a5017636842a78a731b3600dc24d824305660abc10d803f03f6063c20680ad197502ee31d8869116a0e7c1028a2b1f5a17c46948d9f197e368c422881f09361d241578d1502ca0b9c1e640a7814e359c5b18b5f1aea35c405d84a90956153c31d8fad05f6108c45f847308a6218441980cb087102ee1ce8d74814f029c7938f4f001202ec64540ad80a602d400a8271015902ee31d887905f6108c2068777085a112c67a8ad30f823ea2053c4b1014e0e7479540a7896200a431d80691fce3ecc7df8f51131613442708ddb143e0b9c4e78cf880ef029c03b8029111602ec6cb80df1b2210ac41240df9eea21e47bc8fd101be34844a88055196e15c40eb8c3a81bf082c4a88cb68177029c0088077805235ac7968f410776222c7ba8009190a006c0d980771c35029e01480bb0052222c0538d791ad6365c6ca87a91fd6037c6c8821b1b2600340ae85391875037e2f8881f00520fb4706800d0f5e112c61d8cb71f520594067c2af21a5029e01480a700223cf2053c0110052222c7a080a7018607bc3e584bd006e0a8410c8f3b0e7a287412e88770d4a17ec71686c8818700a43ba40a780523c844458775014e00dc24d8243025a07ac1598cef0276059402980b5002a02b604b81730cb5029e01580291e823ce42e8886511163dd441b886d10e22fe45fa8f3b0e7a06c40678f3f0496375405380cb131615242a080510bb2287c3aa878119de02b47c280b511ad02ee79680111b09025615781ed0341023e0b780d480ef0c8441b80ba80a30acc89f403f8476193201ec3bf0ab100e60c78241133d00ce09a85df0cad00a6014803300aa0cdc4b690d113ce269c1078383031d00ce0168029011e00e405283bf00ee3e144fe8131016e14f42b68569012a14a42968051007e00dc24d81c303d60acc019813b06620a7c15f89c7049e22f408084b7007a127201fc0a501be10843fe8207041900a6014803f0183214411789870b5a0abc134403f8052029401c802d077e01dc7c28a4303ce00fc06087fd007200b40da40c19dc23bb47098dc51dd6337c08d8ee6805300b41df80290186214451a822f00ae0acc3b7865b013a183406c80c100f613c427d8416818700a401680c3026a045401b849b048607ac159813b013a03ac0b04115877e00a406180a500723e140d28293044204547788e151dfa0b6c77b411580720452110c135030e03ac110822b048904561df8f8502290a4e0528ee11dc60fdc15540c3805200e401680a5018600dc0e181ef0b1a00cc0da87fc80673b847768dc51dd600cc77340c3877e00a47c28039005a029406180d9016e145c29e80df052622a47784293814a02dc29e80df036b00440da420d9dfe083478141b59ac63584685803d1ab9037e7708eed1dc60fdc6e2859519bd030e01c83bf00523e1405280c301be1ff408ac4210022356417b8cae81bf108406f4029805220d403b40eb85be0ccc14f4029805200b430680d909fa13cc075807710a208bc02b82b31fb6196c04e85ab0bc103ae01b849b04860eac4b782b3022a02742f0807d091a1fb203bc03911bd00a601c8029106a237a014c135130a029401c81a500ee0a7c14e82e10566016c0148fdb00ae237a03bc98500ee0cbc1938379031d01de0758985034a1d9403b40eb80720d14159812b05c20a7c19788de81bf02941df8ee11dc60bdc6aa800901bd00e6016803901660164075856d10ba0d142208151055e17842e1823881d700e40ff81a501d6290c01f81b5229106761be813a807f01644c2803f053e0a7417082b3047217fc0c7403f930a016417a803f070208e41ad833e807f261405982f5007e0e0411c833f056606720f3c3bf0303191c23a40eb83ce06940ff8039055a02cc05282f5005a060401482c305260a7c075849f0af61d9a161c1a5007202cc05281810052016416f882f09fa13cc1ca84288303079c0d281ff00720ab417a85fd030225f4149c33f075a01da0c0c5e7074a06020f3c345056604ac2f381b5868a0acc01c818185ea07fc5094077867e0acc1614039807201dc01683bf13fa3e140c0885d0ad204c42b787670662179a028c0550f9607bc25e82af00a208e403785c2826300b41df89fd1f0a060442e8985025e08e4098829d0566)) (q (ReplayFast.packedGroup 6 0x280c11987c5062e0cbc3d6818f05ae1c3c37c84d110721a5207bc0290911024e2098029004a03dc0c583790c220cbc51f8233031e08dc13588f700a602d42c98fa9131e0d940838463080e024a07bc021015e00a4723802100521d7472680251c8a0e8445a8da701ee37ba057c021015d04c60c08e48815f02bc015802903fa0efc26a80290df502be01486ff004a0efc7c284d518ad008601080af02620084347811380360eec0d987c70711008609885a30052009409883bb022600a409881351cb200a4012860500420eec5c68133140504d609880a500521bfa098c0f5002603d409880291ffd0206012800d010104c607a8013005204c407a83bd023504c607a801301ea00a409a815d0eda00a4098823d094a1d7409080290be2211c008895711a234d2098c131005205842f840f785ce05a427b89cd01ed05864238f9f002234d469f817b21c5057607a8029008a00940ae8003013202d415f829b139a0af4186830b00910576014811a827300947c28532826b00a407a81310eda00a422f8029073e135a098c02902430efc08dc02502273e1402240f5806a00a401280af8fb6011e014866c806b044c023803480bf41146e84047815e011c1de805e803b00744e6829f01ea273c0bb833e815f011c7908f1f00d63cac2a7807f0052069402f86c5005602d409888d502361944057892f0d621ad479181c715ba241415f896903e9046e0ff80291e4a0874485811b05160a3c482817f125d046e12385d72021017e7c286c4808f011c08d85fd00bd046e1de8f85112d017e02f83bd1f0a002c0fb8c48808f014c226804702423cd40358f3703fe04d405a81310d821dfc08d816f022a38ac55a813905aa097c26e411b9e6a046c6e9413582421aca096c52b13390486096813500d607fc02980b50242045608a829e826b1134023802900d6002c3e98a37191904b622680470a1a26cc035812d1f0a04c4495854f1ea2046c6ed41318206167405d8572825b26cc035802919ae1f4a023c047025a02a40ff816906ae01ac17380f7032d04b622680471ba61acc0988317025904c60ae86b2808f113403581ff0052011c05482e702d20d5c18b813101ef014c07b4047808e0a7c15f80990d1d011e09a831700d605840238dda82c30c5c0aecf7b0d1a281a09ac31700d600a4098c0470fa504b614f8121857e026208ac9cd0229046e166809881ef02d408a409990e2271c7be8f6b038606bc4ae824907ce1e3201ac1130052069404c811b0052396c72b8e6309be396401a8e6501ee08243fb8a0281ef00a473280531cb6398c6d4812118b2005407b8df108fa0cec89681c302c504860148784806b00a472c8a09089600d46d4818b016a13d43608a02806b153c014821f0cce070c1f3803512ba316204cc0290226069404c811b877a104c32381208133014c01481ff1cae396404c80a905ce05a41ab80e5016a1d7408ac12d003a0454083811a825b09c41bf898e82370cfc0c7825f1c5502660148e5b1b52138407280990eba399204cc0b5002a014c1298183089610b47d486230132043c56982711be204a43294115891a15ac19f40bd802a064405e829482270efc7c280e48203190427740e58052062a06fc0a704720aec09d40cb8ac6030e322874d04861a2205dc055016a00542378174814f07ac15c40958c661dc2047cc8f1486376a02dc0530da900fe3af8cf4805300fc014805b067225b411881f9053e067c182826880b700a418d805b0052033c01f849b056617ac01c405b91be00fc014849b05660abc02d87610325016e01480370386126c15782b3048600fc0d28bb707521ad41429013085a030c047805b06a218ec51188810d2e1072047c75d0c7e0694153833b00aa0afc17781ad0f9a3e7c1a8863b08362814225853d0d4604fc2fa80e480ef033c01c824106560acc3a9836a805300fc41a802d005200fc04788de805300fc0478029019600fc04a80770b4602ec31a80a701be00444dc40bb8202168c05d410180b2168c01f864b00220024646839b1901037e6ce8c3f1b3607246cc40a783ba003464a4029807e00a43ba808f819e029c159808e81970b0403bc03f106a01da04ac75d012901de0168077007e032c04ac095030e1d8c2fd81e90b2e1ae4356862a81971d7401f4077805a01da056c0451905029e06781a30ec208e203bc345007e0acc1578077011f1d8409d4077811e029c7fa80a7029601dc04780c3007e198c3ae80ad001a032a056c0ad1a49032e2f888471132359c26f8d72815b348c68e81c91a4d01de053814b00ed029e004808f8186023c0538c39187e310461684b51869029e061803f0cc61d74022836f0be2211c056408f86de01de01f82a7057e0abc3b0823914de067a034c0ad186900fe4068069007e0ef43238059063601dc0478d65059235546af8631001a10dc6198fb71a15023e034803f0b46023c0088ee0811f01dc034803f0c8e029c521808e814f004402c824d086e3712047c06911bd01de03480290f5501a601f8069056e22cc89181a3047e047c1898077077a0b040c0871c80d300fc2d1803f077a032c18d80df00d201640538fb71f0a023a06fc6390c6a367a047c08f025a07dc65940cb802200fc034824d077a029c7c280591f6e3eb40968845198a33d43a08cea814f00fc03486d70c72) (ReplayFast.packedGroup 6 0xc6c01240b9929e3a6a058c60f0d6204b449680b111a5026639d90ab12c9023e0c6876680bf003c02f40818e1a009202fc06b03bd017615480cc806b181430185f500ba00a404080b9006a3c8472d8f3f00d63d040b18ee500be3cb431b887115ba056c1668c85146a375202fc0350102017405c86030052396c0358f4102c63b9479f85f500ca017c79d863115ba0b343578fb71ba9017e040803500ba00a472d806b1e82058c3498ee4806b020402e86050c06017c0478099006a01ac77780f5126a132c302811b005217d42f987d300b225847db81c519f2376c3e68b9e806b181402e808100be00a401280c31c8a18ec01a409980ba017c0b18098811f00a47318eed00d6058c7a8405f8c060174014895701020174302805f023623dc047411b8052395c0358f2a811f017c040805d0052023c08d8e64811f137c02f80b9010201742fa85f300d63894093806501361b4c67c800b0f3e292c047412780d638940e3898b1e6e3f1420184551bb628b467c405f8102017430288f7024e030c35d805f010223dc2f9806502661a4c2328e1e8267019402f84df01720174302808111ee049c06181c70e4200a42f98fdd0da6112c7e882510c3a06b47c48577057e17742de829b04061a0a02fc60500ba020447b8127018617d478f8a3b0aa61b143498a351e4a18c402f40c38102017401480c31cb1049e31b8fad108a049c31b80291cae2634501412799b6137c7f640b98102017401486050c0617ec7a28f231cba01ac7a381631dce02e447b8e1c81733ce44c6816f0c6e3d0c3498f2e8103017404080290e11020602e80290c0617d40408013113a3e14012408180ba181405c85f5002600a40404125805218ec31c8e6701fe39ca05cc05d005202e430285fb0c0e137c093813307da3e0425280130292018c4d5823d024905260998149103a211409384df00ba00a430285fb0c0e009404d8a3f04d6058411b864282c300a46698a031132018a099c12700ba00a42fd813302c201b6035806c82c317ec02e8127026600a400980251d1e026c31b8e7682730c9c197857e826700a409980131c9904ce09980290c7228f2099c02900d603fc726863b1ced049e02e80290c0a17ec2fa80130b4a0fbc09c411b805201b603680248187017401486050bf6181c209806280bb046c0ba86030c0e030c75984df0bf63ab402e80b90be6049c1fa8c6d02c23eb47f38845094a1ba475489df19b6336475a80150265058675984df0c7618d431c8ea91d5e3ad411e84a51eba112c6294133847a2a0c75741278236180c30380c31d6605d402e80b9029a169425286350c723abc11e8eb4818705d402e811b018618e447581608187046c02e81750186049c05c86030c0e22ac09985fb0c0e2552099c4df0c0e0524814881d0c6a211424a84a5095e0592093c6030bf6181c76f8ed9134618d476e88cd024d030e0ba805d0236180c2fd86070186161476f89a31db1030e0ba805d0236180c2fd860701863b2c76281330c6a3b1c0b688f48187181c695811b02ea17ec30380c312aa06fc3fa40c3818602e202ec6050c0e017459e41758c0a181c59e41618c06181c455412789be3f040a4405d80ba181c093894f0172026c016813180260092093c05d0c0e3a6c060c0c11a55017608d86030bf6181c0988eb31d5a3a6c75484df11ee380c2a888991082210c7be81a911261d3c66c8c6d04d6184402e8015062e0ce40938eb502aa1e8c50441318172046c0ba81310c0e17cc0168a0300261d4471841318c0e04c4477802d112904c62a886030bf6181c0b083ed11923a943be86671dba370c212813082eb046c30185fb0c0e3b2c7628e9f09be23dc3bf88ef1d9a27dc4208f7d029105be318898c82cb08f46a641619dae28e476c411b8c0e2eea05cc6050c0617ec30385f5017205840148013023505862fd86070c06181405c80290e3e17ec30386030c0a02e401488dd0bf6180c30386050172059401485f502c24024035800f1ada35c46ba81c90a36162c61a801702c6236c6aa4165805213b20b0c02909be05846978d6d1ae201ac3d3848b186a34347c28a43146a32c46aa82770fb5058601487290052220c468883f10ca21043f884df15663e744f740b992f602e47588eb31a863a9c7558ead02ca4514719883f054a1daa05ccba30bea058475d8ec11d7e05bc1808175107e1ea424b853d01723a7451a800d18dd02e631a863b1d7a02e475b417590ca004c5598e3505420d120b0c01102c2352a0b7c6fd0a863e741c9416580523ac47598d431d4e3aac756914509be21043f88dfc82c718e4010416191ea35420aec7bb02bd04d614581628267351c3898ea881af0de406b411585821aea06bca3f0c2208cc0f04093815e024c01082c10a7d02be057809301ae3fb401488f7140615447c980ef089619b4342868e81af024c057811501ae2742098c61519fa0c9c13441158026002c00784bb077e285c17b8cb0815f008404cc0291431014e0358eef1dc210342f8800b19be211c63c8053013202d466d82bf09c204546e240938c06008401481a5004a02bc0498063026223dc51f826b00ba18441ac87c5062e0de4197818f05ae1c3c37c84d10136123c73f8989107104c672483bd0261024e057848f0052009430180210826024c02980f711ee0de451f826b0c22))) (q (q (ReplayFast.packedGroup 6 0x1d0c18b808f053901860838047017203d408b8029015a0182083c01501fe03e40318047017203d408b8029014a00841df8ce119ce33a42fd8107135e280c4fe81411985041e2188cde81ff011c05c80f5022e00a41c883bf008e156467940f9808e02e407a811700520f6c07c80150172011c02c80f5022e008401480ad007e0efc2ac864707f20e4429e8cdf02ba33ca07cc047017203d408b802900c61b6207ac179005d038e11485fe817302e407181168173011c0178a11017218040ed83b5080203d4343848507460acc28840f5a04227cc38d40e3805226fa056c047077e26dc0564099815e0452023c047022e00bc508809905360a7c0dc8880813300540718047022e02e401f82bf05c60b9404c8cf1198a212c67b4099802a011c08b82e5014a21c47be802f05ba0b8c508800d013207640f140e3814a33ac0528c4a817300bc0568461173502b600a80b9015a045a05cc02d005d02b601480250042200a04ac1db0129028e1c5838103aa16ba04ccc1d1852308c2828c26811f0a84031809919f2023c08b4099802a1cf42da8f75094a20dc250853d0e4902561c585ae80c720f408b805f805201ac0124015802a003404a80ff00c6104c13b809900be030c04a4099802a002400587d500c5025604c80150016025402f83431c650266031863b012a02b2031c05f002a02641de80a30b4619ac2ac800b00c5028e04c831b00bd026600a80090146026404a805f1a8e0b2c50882c501f2259c11340a38132025405c8d47059603d416240998172026400a800b1a65026604c80c300bd026604c8095002a002407140998146026407f80950c5e204471b40ffa0fe017a04cc05f01320c7c07a40998132025402f831b1c65025600a800b0052009402f8961017203fc04a8029023103fe03580291a6618ec0368d2c81f309940fc40f3861a0c440d040e39a8e18ec6a040b98012005202fc05f0172038c076c26101e9038e05c80e3002a00ac31788112035038e00a800b0052017c05c80cd8136009205cc015017218d400688908173005405c80cd01c600a4005861a81c73a943188ea0819b017c28a802f002a003412640b98172033402f40d7806a116a05cc05f107a03fc056c0e30029028e005801480bf017c00a800902950266006801480bf017c41a80b900be00a4035806d037902560148817002901b6014806c80bf00540048094802b04cc09280d7014602b43188ecd00520054012805f013102b605180d700be04cc7638029002a009409280988147049402f80d7026618dc3198edd005200540128099801e0252047c0290261017e02f8637015a052407c8015004a049404c887a802f0e9c00b808e813302b40a480f90259023e16a810701e6432c076405f80be04cc06b80ad029203e400a814d0049017e0568615015a18bc0a4811d0426092404c83ad011e00a400a802500be035c19b81270cb6028c35f8029140600943de8fa50f9a1e2447c83ce824f005c08382d5145d047611b80ac813302b40a4862f02720472047c05f02920494056862f01320474047823506ba1cea047c269011d047610a8217046a09a204cc12500be07c408e8715015a18bc1d682370131023e047821680bf049c0148015004a035c359812700520054012863700bd0536092800f10b5052602b80ac824f04cc06b8125024e31c2099c62f015a03d43038265026600044a688310cde1bb40ea822d04220a5c1db4133815a18bc07a822514221b3a06bc0ad0c5e204406b8693015903c627982d501e104b600a813081af035c3188015004a004c00781251ae9035e00a8025001e004c6b7408f870215fc0f8811d0e1e023a00ac0ad013602b41358015024a02b4096863701ad04b609280ad194618c467e8c9c824f18dc63b4095812a362431b8d9e81af18cc67e8ca6802b1844197833704d6005406b80b50b260b540838969009103fe01480fe824b049405681270c5e278a093c33901590496056806d015a044e07a8d2a81ef03dc2a684a081ef1284251857b081102e607a80b9111a18cc49c40f584c600ba05cce3d0c6638da058c3d70a1a25ec1808924815b02b401480b900d602c431d8488816302b401480b901fe01ac0de80f5004a01fc7248c5d04b204942ac85171cea02d43ae8e7d09be02c207ac0f5015a02e401480ff00d6009407b8e670226317207bc0f5015a02e4014806b004a18ec62b81131c8d03d605680b900d606941e5802900c601ac31d80f6817303d405c80ad00521fe400980f5817202b46aa80290de102e631c80ad005202e473280b90c7221ea05cc0290c721882056c0f5015a237c31a8045191102b605c80ad081e00ba056c0ad0a2a02e207ac0ad017219ac18d80ad817202b407a840f0c76286207ac63b08d5030e80c84f9000606aa056c0b9015a10841b78607081e03d2056c0b9018602b208dc7370061030e303873700620efc7c2802e815b02e405685a10c0e030c07ac5630061030e3038ca10c5e0ed406183d908b5030e303844f1932320c64d873f02b205345188c9e815b182c06187370159030e305862f1f4600c205cc0b9018618ec754863b10a5030e05c80c3023618e400880f51aa5046e06180b90c723ad407ac48f019b00d440240c3817218e40618eab05ea3ad2061cba3017218e417a8c77063a18e431a8edd0026) (ReplayFast.packedGroup 6 0xc9c197864f00ca0fe427782d106f2026c21f818f01d214b4078404d90a63aa2025c00513f9010e00a88788083011c817403b825e03fc2b04017800a3e12003c007000b00ac00183bf01ea005c0ca8029000a07ac07990d5014e434c024806f00e20f5c4bd830f11da238c48f89031252164429180c50171001602d804d0396005c01483bf01ea013408b83bb00b600ec180850d00ea1bbc00288fb02ae012c49180870106243c469805f0706244c06988e50086010448e81a1033e134c0378071124a04dc49083c11c05012e02d804d0776000c1de85e90b8a11c4882804a809b01d413880b500ea013403f83bb00b60efc07a8017005200ec180850d0056014c4874075802e08e41b6813a80b717dc00b881100520efc07a80050056034401d805b01be078c11c813b010a01ec0f781a306821a7c1b0871907ae25ec03a890d122e241c494804106e209d407e88e280b70e3401d83bf0776016a03dc017047204ec05e81a280771d7400b83bf000a0ef43b28239027602140d18361007616ec283807a810b005c11c90bd027500ee3ae801700520efc07a8005077a1d9406f82390276068c1b0803a80bf17dc00b8811077e03d434f819c807704f401d405b870e016c40c81091339016e1c683871351014e1df83bb0a1a0c04469891304f202ac1ba82550f1500ee2be803a809f0efc1dd80b080770efc4bd83d7124d005e00a83bf01ea000c1dd8005007603e400b804f00a6016c05a804d0ed20bbc04985f704ae043414e405b802a008450183bb000a17dc012805b00be0dec1c182171481017e1dd83bf00be0ef445c810314fa0bbc47e808502ae0e3a042c01507760ef40578ddc80b7009415f805b020a00142fb8217216e084c1bd879680b7005402f8021077e0ef4009898b19be3b94771895b1b89014e00a804f002e03e4010803b14060a7c18b805300b60214012805f00260efc7778cdf1dca1a646e24085853e273414d8003000a039c45883a901ba164c4b987ea80b7005401d804f00a603e401083bb0381014e14f89cd000a0cbc071404f802e03e401d83bf00060eec1de83a700b60354158830d06160c0c02f8a7d07ae013c08183e700a622e447e88e7122a249c06982d880a7005401283bb077a014c05786ba80a7005401283bd140602a402985a50d7633dc28f8dd880b70eb41d983a701f200ec00180050bee00ac14d829d057e0c1c182830900b6012402f833f010a084c082c249002a054a054c01500be0efc1dd83bd0026262c6778f2d01de3c82042c05f004a0bc41d68a03077e08dc038806f023e1d541eb8589097600541df83d7077a040c029898b1222239c49889271f6a0212029c015077a22d435d40178076014c00b82d501aa0a6a029c0050bee02a414f829d05be014c17f821480a70054054816901f200841dd810500a6391c0858e4480a700541de80f90042004c0298ee2820b041407c40a981f200ec08380a9020b005401083bf0f5502a600a803b020e03e401083bb015204147238e450126042e0568e52820b03e40098053802a0eec01080528153005401d810701f200841de8a031c92005401083bd0776041c778806b01520412083c005065e0c9c0714105802a3c1c4c68f048153005401080050bee0ef429f80a9065e187c071c0e3031d03e61df80f51a55039e073829b00b7016c183830501b9016e1bd84dd031e0d6402d40e7816a000c002835701aa0cf4443818e81ab0c3418580dc817b0d8402d404d800600140264097802a22d2026c383070a025a01dc3bf01ea34ac01d804c81770054102404d802a008402f80250bee1d4402688030026005401085f70ea20efc1dd8ee11dca1034777404d877a14fa01dc03b0006001405a8e2b012e01341d980bb025204d407340bb809a0ecc001803b000a02d404b81731c560efc07a829f05de17dc3a883bb00e634aa03cc4e11d4d01ce00a8092809b000c01d8005016a025c0b9804d053a44b40c7814f06be016a026c0030076001405a809702e63ea42e38e2b0bee1d441df83bb0bea0cec1948129031e043c02d82470756042c0e9870705ae1c4428486f8807717dc3a883bf01ea03e401d83b3075a09cc05d8079048e013408783ab0216037403983050535013607c83bf01ea17dc3a883b304e602ec896800502a2013203cc0f9077e03d42fb8751076609cc05d80b5225a001403c879b0b4e013609480bd02160374395894a807703e42fb8751077e03d401d8273031e0ca40a7865300b500ee12485f70ea20efc07a8003077600141de8285051202fc1418049009a01e43cd866907ce14dc2168487141a169c42f8449100e064433e817104be00942e0881901aa0afc3fd89970d7a0c8c14e83170976005430783bb077a041401081070076137c6738ffd058d041e1dd8a40820b045c08281070696115445741079d3a3a8c4bf8ea4820b00546a38ea91d961c4c75b40ff819e014409d40f987060c5207ac5f5023502e617e8779020a0e640e840ad802a23aa051c2b301460a7a044c0150111026650882e316fe06e414f408f805e181c0474095802a21c2047c7371101018600a85f0808f005443a403f802a011c01f8061022e00a401280a50131018604a802e807f011c03180b901ea045c014802507f603e402380b901ea045c0148061140603fc056803f0aaa)) (q (ReplayFast.packedGroup 6 0x3a201dc0a5000200bc0128029167900be0428001005203b2000c00105ba0b4c017803b12b206dc0f1403b807600be00082dd0c0e14d403180d7009219ac017805504de20f401e80a08093012400082dd05a60edc14e40498c0e000416e82d30566018c29a879303c5000630390c70536273428e802f000200641578049075201ac136809d0376066c3094049a18e00bc30381d50b9a063a019c0331d5d0076415801d00a600b4066401d8b1a007201ec0e108cd007600e805d0092005403b83bf010200fc00b8093013e31b401e8ead01121f1c6dc409f803a020401f83bf01ed024e024801510563aca040c049002a01dc0688092803b0174024801500ee314c00e844b1d66018440f89f9007a36e47568a43014e31b202ec077010202547be800d07da012400a805d10560a1c008809f009a031c07e803e813f01dc8348c52810300f40408281013d0076080831b0039027e0408049002a01dc76b8061001a314c40f8c750896290c4fc8dbe810302040248015012720ac02640818092005403b805d10560a1c00680c7010231d2024c093013e028c01780990091028e00b809e8127028c04980f88147014c049882b1d35027e0498053077e01140d58e9a812700a4078407780ee029402980151aae02940298077002a00a40078e4680ef20ac075401d805e005c00e806300ba014c03b8143016e0b4c16e855d06e6027c02e87570b020a7200ec055005e017402982e30286018c02e8053014a2dfc17180c9003a117421282b5053e1f74478833e80ef017406c406b8662405a031c4e505ca1324051805480bb018c022805d0072061c04e8077019e179a031c63f077e01742fc8029014a1564303827b1d5a3a9c759831b019600dc026805b03860344049811707ea03d202ec0e700d603ec07782f5009a0294753805d01a2018a073c0ef01f6014c07340fd802e30c207dc607089d03ce02285a88093076400c83bf0fae0f7c033804901e6044207cc053129d03de00f8f8281930da427e80c881eb005c63640f180a62862077c013024103b600b88b681cf38cc00a8e4481c302943c880fa81af0da40be40cd94320054695405f80be3082060c0130181014e0238029014a0efc066886f007e035c0688052819b039402340c1808e00a404dc025010b005c0c54053808e00a404280cd010a014c04280650c9e057c0238029013600fc18b83f90a7a010c06080850c9e011c01487510b3503063d988890d05021602380290d760f72040c017007d01a60348c8480fb00a44ab40578052035a003c057000d011e0898047142201f40008113008e1924367822480fb011c08989670c920994337807d03460d4c108407d808e181c13286ed0226259c116818f1062011a02ec0172035011e023807d01ce203402e407d80fa409402d880d004a37b451f8e3301820134070808480fb016c03e84b1204a030402686db045e05ac1ce828680fb016c03e80c1009a34ac6a1800d010230c46a581ef1fa50206256806107ca021c0e780a880fb03b404081ff00f90206406808101db3514007880d1c69039e07380eb814a2cf2073c0e70056203480d40e78182013407380e981a2045a073ca3f045e005c6188017001e3152070c0c1009a10c411782371c7901f6009807c818303b406040dd814a079206bcfed200502fe01486ee800b00140d9408b80520132041c3bf01e901f674d80570ae222da03cc08300b5014620780308097375c6e889b30e9d00d601a8736806700cc023c02d1a5500ce01980471c063aac4bd88b7000a06cc025801b1b72038c753404780b600cc7558d4312f622dc023904b205e01345218a4500f236e2019cd2b0066203474d403381ae00cc6dc8d2b130a016c6a188b7001201f475a8051062e0a7414f82b305c204ea03ec017022e350c4c280a51d4e2f345e8865105ea0c640c39127009a380c095818f013a08e475680bf00fa10b40454051802e045c4c2873d01ba380c028812f0275037606e853d0aaa128425185b1009a149c1ca80590851035e45b80a51d4e016c00b811701a2013452182f5024602dc75a8e030a7a24fa038c3bd13fa22da02ac01f005d013e3d28d70807710ec0174039854e18fc44d830300720e1c07380310eba0bbc025889b054e0c0c1b9805504121b4421e82bc807300ec2f584c3007100ee0c3853d0c7e0a9c01b82430076013c07585ed0e5e19f2027c0370c7e039c470818700520a9c3c99019009e035a01dc037030e00a431f889b054e0c0c179812f085e00ec2f680710cfd00e631f80e711360a9c181833b226e1ce42f588c307ae1d4c15e80390482015401b813f032617b414282910b9219fc22283ab01c205a435386f50c1211ec205853a81c3172444d82a706060bcc177840501c2082423840e786761cc42b780f70e71033e19980cf065604ea071c4e100e9038632280350d4501c62168070804300345218c6a802b005401040df802a03ba06ec01501c1035600a839a81a7005439340d1802a0bda062c015086d02f600a828c817300540fb40b5802a231a058c015090502be00a89de8157005424040a9802a3832053c0150d51024e00a82ea810f00547dc4085802a0b3a041c01520cd01fe00a8fb280f700547c94075802a3efa038c0151f3501be00a8fac80bf001451a405b9a9e0044758405382be) (q (ReplayFast.packedGroup 5 0x30c26182dd1e7a3cfc4c58f410642003c79c80b100f6431c32c400d81360014006800f84864302006c09b000a018c016800d1ae2002464581d9006d00360f980010016126c150800f006e070c12183df0826262c079800700fe12c461a8d751ae62644190800c801f40d470e80ab1c450036058803a801701ac26140058002026c014800500160c6c0168d43001e380c01c82670019003e0008029005a350c18d804d1d561544006c00100f23aaa005c005013600a401940058136003c002800b011600a4143864b001a004400b80291861005e02c8a45148600ec06280be800b026c0078001002e002c0148287003a0cec470805b12f6008401d804500360012010c011010e02ec071853d022e2ad4684401d805200bc0088d19096a353200bc00b00520a1c01c809707f9003e04d800b0136005c045802900c2211c00790fd00b2004468c804500e215c401f8d08801f000404d8029001d005e000802900160e74007c02d034d002e00080291745001e0058021008e00a438680250d1e0084005801b000d002e00080170042011c01d806d0092003c03087891f3e002c7a0865919de096c06f801d0a7a0a8c0aa808d049209f2005c021008e01b4024803b00c2211c0078017008633e42a789cb198a012401d8021008e003c021801700520094005805e80870004030881f08260084023806d0092037c13f840d015e262c6ed86271ea1003e01080470052005c012800f008601246b44043800200840238029002e009425d80210076005c0328649008e00a401280d5008601f200ec021003a011a00bc021008e005c072404981820082021c4130229008646f802114a2005c0124021802e00a4024804300a200ec05680b500a6045c37780bb0042022a029c01700a200ec024804302f20764340803700a60bb47828f13037e3c5a029c0510076010c6e48dcd0f2a330a028c04300a2254c0218051005200b402d8061108e0eec024855718d6006c0d98a451c021e3c026405194a22544012404980021eaa021c00114a239140148e9b006a237a01fc0e3007500f6350806707bd000e2fa8003012228441d882b302cd00ee06d80570002014459e40138002004a017c02d00b500760148a02802705e40184001803a004c01f8123003a000401e80430f3e002c017803b00a6029463c8e1300e6290c7768a4b1b8900fe017803d003a0344007803b00a63562017c02f007d00f605280530076290400e403b802a000600e8195000234aa00ec02f00020094014803b007a01343238147003a01246a580bd079202a2024c011003b00bc012802900020074019403d8076000401780250052) (ReplayFast.packedGroup 4 0x1002a001a000c001204a000a000c005000200c2002c1950007001404d8003081e0112001c09b000a002c003800d00c6003c00980170032000c6448c8d18922a0c2718c8f0a9e1aac0c1884303120c840088c4e8007001c00c8017001e018c00680091ade35cc6868a8309c635d42a786ab0306210c0c4800303660c8468d4019802e003c031800d004e007c01d808f1366034a00bc001001e1dd4009ca1100320764041803d0fad003e003800100c600340118bb3001e3cec79e8f3f15063d043ad80111c35003e2c780990b52018c5d9800d001e3d247a68d730cf2018c0a288cb1ea20734711400f97660264027800700de21141718023001a003c6b78a831aea1d6c68d8011800606ca007c007228a12c401d80ab053202c2006c001001e018c0088f2d1e6a004c5d9800c802700046b48f2d1ba6138c020802d1e650046000800f00c61a04016801100de211400985a300d1004e03180951efa004c2d1804b0076016405c4013804602ca008c001001e1a0403180dd1e723cfc642803b0112375400080990ee9003e009814706a1002e04d800b001e00ac18d8350801f000404d8005006a026c005831b190500360318f351e663cbc6b484b100ea02ac27182a116fe374a005c0050136003400380010016386c209802d00c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32046 : (runProg 6 (evenMask 217) (s32046,get4 s32046 0) p32046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h70 h73 h74 h89 h98 h114 h119 h121 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := (R u70 Z247 70)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s32046 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1044,Z5030,Z1044,Z1044⟩,⟨Z1854,Z6570,Z1854,Z1854⟩,⟨(R u113 Z2605 113),Z7411,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z308,Z3799,Z308,Z308⟩,⟨(R u32 Z1221 32),Z5203,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2061 112),(R Z6839 u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2785 u114 114),Z7546,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z588,Z4248,Z588,Z588⟩,⟨(R u32 Z1432 32),Z5745,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2230,Z7142,Z2230,Z2230⟩,⟨Z3061,Z7662,Z3061,Z3061⟩⟩,⟨⟨Z775,Z4871,Z775,Z775⟩,⟨(R u127 (R u96 Z1602 96) 127),Z6262,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u48 Z2349 48),(R Z7263 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1116 u6 6),Z5068,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1899,(R Z6738 u98 98),Z1899,Z1899⟩,⟨Z2672,(R Z7450 u98 98),Z2672,Z2672⟩⟩,⟨⟨Z352,Z3854,Z352,Z352⟩,⟨Z1307,Z5256,Z1307,Z1307⟩,⟨(R (R Z2134 u73 73) u121 121),Z6861,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u127 (R u119 Z2833 119) 127),Z7573,(R u127 (R u119 Z2833 119) 127),(R u127 (R u119 Z2833 119) 127)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4600,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1486,Z5982,Z1486,Z1486⟩,⟨(R u48 Z2260 48),(R Z7195 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3105,(R Z7734 u98 98),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4927,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1640 32),Z6318,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2386 112),(R Z7291 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3433⟩⟩,⟨⟨⟨Z184,Z3699,Z184,Z184⟩,⟨Z1139,Z5133,Z1139,Z1139⟩,⟨(R u70 Z1959 70),(R Z6761 u74 74),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u113 Z2713 113),Z7499,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u70 Z392 70),Z3871,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1368,Z5292,Z1368,Z1368⟩,⟨Z2165,Z7054,Z2165,Z2165⟩,⟨Z2959,Z7603,Z2959,Z2959⟩⟩,⟨⟨Z671,Z4754,Z671,Z671⟩,⟨Z1519,Z6122,Z1519,Z1519⟩,⟨Z2303,(R Z7215 u74 74),Z2303,Z2303⟩,⟨Z3166,(R Z7753 u98 98),Z3166,Z3166⟩⟩,⟨⟨(R Z988 u81 81),Z4967,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1723,Z6373,Z1723,Z1723⟩,⟨(R u127 (R u112 Z2433 112) 127),Z7330,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3758,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1185,Z5172,Z1185,Z1185⟩,⟨(R u119 Z2009 119),Z6800,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z2757 u50 50),(R Z7528 u98 98),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4092,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1399 89),Z5379,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2204,Z7109,Z2204,Z2204⟩,⟨Z3009,(R Z7643 u98 98),Z3009,Z3009⟩⟩,⟨⟨Z740,Z4782,Z740,Z740⟩,⟨(R u96 Z1557 96),(R (R Z6194 u74 74) u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2328,(R Z7235 u74 74),Z2328,Z2328⟩,⟨(R u127 (R u119 Z3252 119) 127),Z7802,(R u127 (R u119 Z3252 119) 127),(R u127 (R u119 Z3252 119) 127)⟩⟩,⟨⟨Z1023,Z4994,Z1023,Z1023⟩,⟨Z1814,Z6462,Z1814,Z1814⟩,⟨(R u112 Z2476 112),Z7364,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3616,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R (R Z1067 u5 5) u17 17),Z5044,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R Z1866 u98 98),Z6579,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2615 113),Z7416,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3816,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1236 96),Z5225,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2071 112),(R Z6843 u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u127 (R u119 Z2818 119) 127),Z7551,(R u127 (R u119 Z2818 119) 127),(R u127 (R u119 Z2818 119) 127)⟩⟩,⟨⟨Z600,Z4348,Z600,Z600⟩,⟨(R u96 Z1446 96),(R Z5887 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2237,(R Z7175 u74 74),Z2237,Z2237⟩,⟨Z3078,Z7667,Z3078,Z3078⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4904,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1606 96),Z6286,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2359 48),(R Z7267 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3388⟩⟩,⟨⟨⟨Z139,Z3665,Z139,Z139⟩,⟨(R u70 Z1124 70),Z5077,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1922,Z6746,Z1922,Z1922⟩,⟨(R Z2676 u114 114),Z7454,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z372,Z3858,Z372,Z372⟩,⟨(R Z1330 u25 25),Z5262,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2139,(R Z7037 u74 74),Z2139,Z2139⟩,⟨Z2853,(R Z7589 u98 98),Z2853,Z2853⟩⟩,⟨⟨Z647,Z4664,Z647,Z647⟩,⟨(R u89 Z1498 89),Z6002,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2273 112),(R Z7201 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3130 u57 57),(R Z7739 u98 98),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4931,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1645 96),Z6342,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2390 112),(R Z7310 u98 98),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3439⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3706,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1148,Z5141,Z1148,Z1148⟩,⟨(R Z1971 u98 98),(R Z6769 u98 98),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u119 (R u113 Z2720 113) 119),Z7504,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z472,Z3877,Z472,Z472⟩,⟨Z1378,Z5304,Z1378,Z1378⟩,⟨(R Z2185 u74 74),(R Z7072 u98 98),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7609,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z693 u6 6),Z4760,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u32 Z1523 32),Z6142,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2309,(R Z7220 u74 74),Z2309,Z2309⟩,⟨Z3182,(R Z7761 u98 98),Z3182,Z3182⟩⟩,⟨⟨Z999,Z4971,Z999,Z999⟩,⟨(R (R Z1733 u33 33) u50 50),Z6398,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7335,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3501⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3762,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u119 Z1189 119),Z5183,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u119 Z2019 119),Z6805,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2763,Z7532,Z2763,Z2763⟩⟩,⟨⟨Z557,Z4124,Z557,Z557⟩,⟨Z1403,Z5543,Z1403,Z1403⟩,⟨Z2209,Z7117,Z2209,Z2209⟩,⟨(R (R (R Z3025 u51 51) u57 57) u63 63),(R Z7647 u98 98),(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R (R Z3025 u51 51) u57 57) u63 63)⟩⟩,⟨⟨Z747,Z4807,Z747,Z747⟩,⟨(R u96 Z1561 96),(R Z6206 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2334,(R (R Z7249 u74 74) u98 98),Z2334,Z2334⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7826,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1028,Z4999,Z1028,Z1028⟩,⟨Z1819,Z6486,Z1819,Z1819⟩,⟨(R u112 Z2481 112),Z7376,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3620,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R Z1090 u81 81),Z5060,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R Z1870 u98 98),Z6610,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2645,Z7422,Z2645,Z2645⟩⟩,⟨⟨Z333,Z3829,Z333,Z333⟩,⟨(R u96 Z1244 96),Z5233,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2084,Z6848,Z2084,Z2084⟩,⟨(R u127 (R u119 Z2822 119) 127),Z7558,(R u127 (R u119 Z2822 119) 127),(R u127 (R u119 Z2822 119) 127)⟩⟩,⟨⟨(R Z614 u74 74),Z4452,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1456 96),Z5951,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2241,(R Z7180 u74 74),Z2241,Z2241⟩,⟨Z3088,Z7672,Z3088,Z3088⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4913,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1628 32),Z6295,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2363 48),(R Z7272 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3397⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3672,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨Z1128,Z5097,Z1128,Z1128⟩,⟨Z1930,(R Z6751 u74 74),Z1930,Z1930⟩,⟨(R u49 Z2686 49),Z7489,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z378,Z3862,Z378,Z378⟩,⟨(R u89 Z1337 89),Z5266,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2146,(R (R Z7043 u74 74) u98 98),Z2146,Z2146⟩,⟨(R u119 Z2867 119),(R Z7594 u98 98),(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z654,Z4704,Z654,Z654⟩,⟨(R u89 Z1504 89),Z6026,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2280 112),(R Z7206 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u127 Z3135 127),(R Z7743 u98 98),(R u127 Z3135 127),(R u127 Z3135 127)⟩⟩,⟨⟨Z967,Z4935,Z967,Z967⟩,⟨(R u96 Z1650 96),Z6354,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2406 48),Z7314,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3447⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3719,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1165,Z5145,Z1165,Z1165⟩,⟨Z1984,Z6784,Z1984,Z1984⟩,⟨Z2734,Z7509,Z2734,Z2734⟩⟩,⟨⟨Z512,Z3984,Z512,Z512⟩,⟨(R Z1383 u25 25),Z5330,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2189,(R Z7085 u98 98),Z2189,Z2189⟩,⟨Z2985,Z7616,Z2985,Z2985⟩⟩,⟨⟨(R u70 Z706 70),Z4765,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u32 Z1533 32),(R Z6170 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2313,(R Z7225 u74 74),Z2313,Z2313⟩,⟨Z3191,(R Z7768 u98 98),Z3191,Z3191⟩⟩,⟨⟨Z1010,Z4976,Z1010,Z1010⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6411 u98 98),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2461 48),(R Z7353 u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3510⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3767,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u119 Z1194 119),Z5194,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2025,Z6810,Z2025,Z2025⟩,⟨Z2770,Z7537,Z2770,Z2770⟩⟩,⟨⟨(R Z561 u73 73),Z4192,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1413,Z5712,Z1413,Z1413⟩,⟨Z2218,(R Z7131 u98 98),Z2218,Z2218⟩,⟨Z3034,Z7652,Z3034,Z3034⟩⟩,⟨⟨Z763,Z4818,Z763,Z763⟩,⟨(R u32 Z1574 32),(R Z6226 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2341,(R (R Z7254 u74 74) u98 98),Z2341,Z2341⟩,Z3320⟩,⟨⟨Z1035,Z5006,Z1035,Z1035⟩,⟨Z1824,(R Z6535 u98 98),Z1824,Z1824⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7401 u98 98),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3644,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,Z5064,Z1095,Z1095⟩,⟨(R (R Z1893 u5 5) u33 33),Z6686,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7445 u98 98),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z348,Z3842,Z348,Z348⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5243,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6856,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2829 119),Z7566,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z621,Z4532,Z621,Z621⟩,⟨Z1476,Z5969,Z1476,Z1476⟩,⟨(R u48 Z2249 48),(R Z7189 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3100 u128 128),Z7681,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4923,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1633 32),(R Z6310 u98 98),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2376 112),(R Z7278 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3425⟩⟩,⟨⟨⟨Z159,Z3682,Z159,Z159⟩,⟨(R u70 Z1133 70),Z5110,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z1950 u6 6),(R Z6756 u74 74),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u49 Z2699 49),Z7494,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u70 Z383 70),Z3867,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1348,Z5280,Z1348,Z1348⟩,⟨Z2158,(R Z7047 u74 74),Z2158,Z2158⟩,⟨(R u119 Z2873 119),Z7598,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R Z666 u73 73),Z4743,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u89 Z1510 89),Z6113,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2287 112),(R Z7210 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3156 u121 121),(R Z7748 u98 98),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R Z983 u81 81),Z4944,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6366,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u112 Z2429 112),(R Z7322 u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3454⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3735,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u119 Z1178 119),Z5160,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1995,(R Z6796 u98 98),Z1995,Z1995⟩,⟨Z2750,(R Z7523 u98 98),Z2750,Z2750⟩⟩,⟨⟨Z531,Z4056,Z531,Z531⟩,⟨Z1394,Z5374,Z1394,Z1394⟩,⟨Z2198,(R Z7097 u98 98),Z2198,Z2198⟩,⟨(R (R Z2994 u114 114) u121 121),Z7622,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z736,Z4776,Z736,Z736⟩,⟨(R u96 Z1547 96),(R Z6181 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2318,(R Z7230 u74 74),Z2318,Z2318⟩,⟨(R Z3208 u128 128),Z7773,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1018,Z4983,Z1018,Z1018⟩,⟨Z1798,Z6430,Z1798,Z1798⟩,⟨(R u48 Z2471 48),(R Z7360 u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3517⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z3774,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨(R u32 Z1209 32),Z5198,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),(R Z6819 u98 98),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2780,Z7541,Z2780,Z2780⟩⟩,⟨⟨Z567,Z4224,Z567,Z567⟩,⟨(R u32 Z1425 32),Z5733,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2226,(R Z7136 u98 98),Z2226,Z2226⟩,⟨(R Z3049 u121 121),Z7657,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z771,Z4850,Z771,Z771⟩,⟨(R u32 Z1580 32),Z6242,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2345,(R Z7258 u74 74),Z2345,Z2345⟩,Z3331⟩,⟨⟨Z1039,Z5015,Z1039,Z1039⟩,⟨Z1834,(R Z6543 u98 98),Z1834,Z1834⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),Z7405,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5031,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1863,Z6574,Z1863,Z1863⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z7413 u98 98),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z309,Z3800,Z309,Z309⟩,⟨(R u96 Z1229 96),Z5211,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2064 112),(R Z6840 u98 98),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2786 u114 114),Z7547,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z590,Z4288,Z590,Z590⟩,⟨(R u96 Z1440 96),Z5800,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2231,Z7144,Z2231,Z2231⟩,⟨Z3066,Z7664,Z3066,Z3066⟩⟩,⟨⟨Z777,Z4874,Z777,Z777⟩,⟨(R u96 Z1603 96),Z6266,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2350 48),(R Z7264 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1119 u6 6),Z5069,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1905,Z6739,Z1905,Z1905⟩,⟨Z2673,(R Z7451 u98 98),Z2673,Z2673⟩⟩,⟨⟨Z353,Z3855,Z353,Z353⟩,⟨Z1324,Z5258,Z1324,Z1324⟩,⟨(R (R Z2135 u73 73) u121 121),Z6862,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R u119 Z2836 119),Z7576,(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4628,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R Z1488 u25 25),(R Z5990 u98 98),(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u48 Z2261 48),(R Z7196 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3115,(R Z7735 u98 98),Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4928,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1642 32),Z6322,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2387 112),(R Z7292 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3434⟩⟩,⟨⟨⟨Z185,Z3701,Z185,Z185⟩,⟨(R u70 Z1140 70),Z5138,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u70 Z1960 70),(R Z6762 u74 74),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u113 Z2714 113),Z7500,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z404,Z3874,Z404,Z404⟩,⟨Z1369,Z5293,Z1369,Z1369⟩,⟨Z2168,Z7056,Z2168,Z2168⟩,⟨Z2962,Z7605,Z2962,Z2962⟩⟩,⟨⟨Z677,Z4755,Z677,Z677⟩,⟨(R u32 Z1520 32),(R Z6130 u98 98),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2304,(R (R Z7217 u74 74) u98 98),Z2304,Z2304⟩,⟨Z3167,(R Z7754 u98 98),Z3167,Z3167⟩⟩,⟨⟨Z989,Z4968,Z989,Z989⟩,⟨(R u2 Z1725 2),Z6374,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u112 Z2434 112),Z7331,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3759,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1186,Z5173,Z1186,Z1186⟩,⟨(R u119 Z2013 119),Z6801,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2758,(R Z7529 u98 98),Z2758,Z2758⟩⟩,⟨⟨Z548,Z4096,Z548,Z548⟩,⟨(R u89 Z1400 89),Z5391,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2205,Z7112,Z2205,Z2205⟩,⟨(R (R (R Z3020 u51 51) u57 57) u63 63),(R Z7644 u98 98),(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R (R Z3020 u51 51) u57 57) u63 63)⟩⟩,⟨⟨Z741,Z4789,Z741,Z741⟩,⟨(R u96 Z1558 96),(R (R Z6195 u74 74) u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2331,(R Z7236 u74 74),Z2331,Z2331⟩,⟨(R u127 Z3253 127),Z7811,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z1024,Z4995,Z1024,Z1024⟩,⟨Z1815,Z6470,Z1815,Z1815⟩,⟨(R u112 Z2477 112),Z7365,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3617,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R (R Z1068 u5 5) u17 17),Z5057,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R Z1867 u98 98),Z6594,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u113 Z2616 113),Z7417,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3817,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1238 96),Z5229,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2073 112),(R Z6845 u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 Z2819 119),Z7552,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z611,Z4352,Z611,Z611⟩,⟨(R u96 Z1450 96),Z5895,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2238,(R Z7176 u74 74),Z2238,Z2238⟩,⟨Z3080,Z7668,Z3080,Z3080⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4907,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u127 (R u96 Z1607 96) 127),Z6290,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u48 Z2360 48),(R Z7269 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3392⟩⟩,⟨⟨⟨Z141,Z3666,Z141,Z141⟩,⟨Z1125,Z5078,Z1125,Z1125⟩,⟨Z1923,(R Z6748 u74 74),Z1923,Z1923⟩,⟨(R Z2677 u114 114),Z7455,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨(R Z374 u6 6),Z3859,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R Z1332 u25 25),Z5263,(R Z1332 u25 25),(R Z1332 u25 25)⟩,⟨Z2142,(R Z7039 u74 74),Z2142,Z2142⟩,⟨(R Z2864 u55 55),(R Z7590 u98 98),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z648,Z4676,Z648,Z648⟩,⟨(R u89 Z1499 89),Z6006,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2274 112),(R Z7202 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3131 u57 57) u63 63),(R Z7740 u98 98),(R (R Z3131 u57 57) u63 63),(R (R Z3131 u57 57) u63 63)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4932,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1646 96),Z6346,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2402 48),Z7311,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3443⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3708,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1149,Z5142,Z1149,Z1149⟩,⟨Z1977,Z6770,Z1977,Z1977⟩,⟨(R u113 Z2724 113),Z7505,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z475,Z3878,Z475,Z475⟩,⟨Z1379,Z5305,Z1379,Z1379⟩,⟨(R (R Z2186 u74 74) u98 98),Z7073,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7610,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z695 u6 6),Z4761,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1530 32),Z6146,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2310,(R Z7221 u74 74),Z2310,Z2310⟩,⟨Z3184,(R Z7762 u98 98),Z3184,Z3184⟩⟩,⟨⟨Z1002,Z4972,Z1002,Z1002⟩,⟨Z1765,Z6402,Z1765,Z1765⟩,⟨(R u48 Z2456 48),Z7336,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3503⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3763,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R u119 Z1190 119),Z5184,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u119 Z2020 119),Z6806,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2764,Z7533,Z2764,Z2764⟩⟩,⟨⟨Z558,Z4148,Z558,Z558⟩,⟨Z1404,Z5577,Z1404,Z1404⟩,⟨Z2210,(R Z7128 u98 98),Z2210,Z2210⟩,⟨(R u127 Z3030 127),(R Z7649 u98 98),(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨Z748,Z4808,Z748,Z748⟩,⟨Z1570,(R Z6209 u74 74),Z1570,Z1570⟩,⟨Z2338,(R (R Z7250 u74 74) u98 98),Z2338,Z2338⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z1029,Z5000,Z1029,Z1029⟩,⟨Z1820,Z6490,Z1820,Z1820⟩,⟨(R u112 Z2483 112),Z7391,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3632,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R Z1091 u81 81),Z5061,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1871,Z6626,Z1871,Z1871⟩,⟨Z2646,(R Z7424 u98 98),Z2646,Z2646⟩⟩,⟨⟨Z335,Z3830,Z335,Z335⟩,⟨(R u96 Z1245 96),Z5236,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6849,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u119 Z2823 119),Z7559,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z616,Z4492,Z616,Z616⟩,⟨(R u96 Z1457 96),Z5958,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2242,(R Z7181 u74 74),Z2242,Z2242⟩,⟨Z3092,Z7676,Z3092,Z3092⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4916,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1629 32),Z6298,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2364 48),(R Z7273 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3399⟩⟩,⟨⟨⟨(R u2 Z155 2),Z3675,(R u2 Z155 2),(R u2 Z155 2)⟩,⟨(R u70 Z1129 70),Z5103,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1932,(R Z6752 u74 74),Z1932,Z1932⟩,⟨(R u49 Z2687 49),(R Z7491 u98 98),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z379 u6 6),Z3863,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u89 Z1338 89),Z5268,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2152,(R Z7044 u74 74),Z2152,Z2152⟩,⟨(R u119 Z2869 119),(R Z7595 u98 98),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z658,Z4736,Z658,Z658⟩,⟨(R u89 Z1505 89),(R Z6102 u74 74),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2281 112),(R Z7207 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3141,(R Z7745 u98 98),Z3141,Z3141⟩⟩,⟨⟨Z968,Z4938,Z968,Z968⟩,⟨(R u96 Z1652 96),(R Z6361 u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2408 48),Z7315,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3449⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3724,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1172 u55 55),Z5146,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1988,Z6787,Z1988,Z1988⟩,⟨Z2736,Z7510,Z2736,Z2736⟩⟩,⟨⟨Z518,Z4028,Z518,Z518⟩,⟨(R u89 Z1388 89),Z5342,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2192,Z7086,Z2192,Z2192⟩,⟨Z2988,Z7617,Z2988,Z2988⟩⟩,⟨⟨(R Z720 u74 74),Z4766,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1534 32),(R Z6174 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2314,(R Z7226 u74 74),Z2314,Z2314⟩,⟨Z3193,Z7769,Z3193,Z3193⟩⟩,⟨⟨Z1015,Z4977,Z1015,Z1015⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6414,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2462 48),(R Z7354 u98 98),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3512⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3769,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1195,Z5195,Z1195,Z1195⟩,⟨(R u48 Z2032 48),Z6811,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2774,Z7538,Z2774,Z2774⟩⟩,⟨⟨(R Z562 u73 73),Z4200,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u32 Z1414 32),Z5720,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2219,(R Z7132 u98 98),Z2219,Z2219⟩,⟨Z3035,Z7653,Z3035,Z3035⟩⟩,⟨⟨Z764,Z4820,Z764,Z764⟩,⟨(R u32 Z1575 32),(R Z6230 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2342,(R (R Z7255 u74 74) u98 98),Z2342,Z2342⟩,Z3322⟩,⟨⟨Z1036,Z5007,Z1036,Z1036⟩,⟨Z1826,(R Z6538 u98 98),Z1826,Z1826⟩,⟨(R u113 Z2511 113),Z7402,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3645,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1099,Z5065,Z1099,Z1099⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6731 u74 74),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7446 u98 98),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z349,Z3847,Z349,Z349⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5247,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2110,Z6857,Z2110,Z2110⟩,⟨(R u127 (R u119 Z2830 119) 127),(R Z7568 u98 98),(R u127 (R u119 Z2830 119) 127),(R u127 (R u119 Z2830 119) 127)⟩⟩,⟨⟨Z622,Z4536,Z622,Z622⟩,⟨Z1480,Z5970,Z1480,Z1480⟩,⟨(R u48 Z2254 48),(R (R Z7192 u74 74) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3101 u128 128),Z7686,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z920,Z4924,Z920,Z920⟩,⟨(R u32 Z1635 32),Z6313,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2377 112),(R Z7284 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3427⟩⟩,⟨⟨⟨Z160,Z3684,Z160,Z160⟩,⟨Z1134,Z5116,Z1134,Z1134⟩,⟨Z1953,(R Z6757 u74 74),Z1953,Z1953⟩,⟨(R u49 Z2700 49),Z7495,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z385,Z3868,Z385,Z385⟩,⟨Z1351,Z5287,Z1351,Z1351⟩,⟨Z2159,(R Z7050 u74 74),Z2159,Z2159⟩,⟨(R Z2892 u128 128),Z7599,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z667 u73 73),Z4745,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u89 Z1511 89),Z6114,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2292,(R Z7212 u74 74),Z2292,Z2292⟩,⟨Z3158,(R Z7749 u98 98),Z3158,Z3158⟩⟩,⟨⟨(R Z984 u81 81),Z4946,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6367,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z7323,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3741,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1180,Z5163,Z1180,Z1180⟩,⟨(R Z1998 u55 55),Z6797,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2754,(R Z7524 u98 98),Z2754,Z2754⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4068,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1395,Z5375,Z1395,Z1395⟩,⟨Z2201,Z7100,Z2201,Z2201⟩,⟨(R (R Z2996 u114 114) u121 121),Z7624,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z737,Z4778,Z737,Z737⟩,⟨(R u96 Z1548 96),(R Z6182 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2319,(R Z7231 u74 74),Z2319,Z2319⟩,⟨(R Z3210 u128 128),Z7775,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z1019,Z4985,Z1019,Z1019⟩,⟨Z1800,Z6442,Z1800,Z1800⟩,⟨(R u112 Z2472 112),(R Z7361 u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3519⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z3793,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨(R u32 Z1210 32),Z5199,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),Z6821,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2781 u114 114),Z7543,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z569,Z4232,Z569,Z569⟩,⟨(R u32 Z1426 32),Z5738,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2227,Z7137,Z2227,Z2227⟩,⟨Z3052,Z7658,Z3052,Z3052⟩⟩,⟨⟨Z772,Z4852,Z772,Z772⟩,⟨(R u96 Z1599 96),Z6246,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2346,(R Z7259 u74 74),Z2346,Z2346⟩,Z3333⟩,⟨⟨Z1040,Z5018,Z1040,Z1040⟩,⟨Z1843,(R Z6546 u98 98),Z1843,Z1843⟩,⟨(R u119 (R u113 Z2602 113) 119),Z7406,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3614,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1064 u17 17),Z5033,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1864,Z6577,Z1864,Z1864⟩,⟨(R u119 (R u113 Z2613 113) 119),Z7414,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z310,Z3810,Z310,Z310⟩,⟨(R u96 Z1232 96),Z5217,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2065 112),(R Z6841 u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u127 (R u119 Z2815 119) 127),Z7549,(R u127 (R u119 Z2815 119) 127),(R u127 (R u119 Z2815 119) 127)⟩⟩,⟨⟨Z591,Z4296,Z591,Z591⟩,⟨(R u96 Z1444 96),Z5875,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2235,Z7152,Z2235,Z2235⟩,⟨Z3075,Z7665,Z3075,Z3075⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4877,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1604 96),Z6274,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2351 48),(R Z7265 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1121 u6 6),Z5070,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1912,Z6741,Z1912,Z1912⟩,⟨Z2674,(R Z7452 u98 98),Z2674,Z2674⟩⟩,⟨⟨Z359,Z3856,Z359,Z359⟩,⟨Z1327,Z5260,Z1327,Z1327⟩,⟨Z2136,Z6863,Z2136,Z2136⟩,⟨Z2840,Z7577,Z2840,Z2840⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4652,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R Z1489 u25 25),Z5994,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2266,(R Z7199 u74 74),Z2266,Z2266⟩,⟨(R (R Z3126 u57 57) u63 63),(R Z7736 u98 98),(R (R Z3126 u57 57) u63 63),(R (R Z3126 u57 57) u63 63)⟩⟩,⟨⟨Z936,Z4929,Z936,Z936⟩,⟨(R u96 Z1643 96),Z6326,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2388 112),Z7307,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3436⟩⟩,⟨⟨⟨Z186,Z3703,Z186,Z186⟩,⟨(R u70 Z1141 70),Z5139,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u70 Z1966 70),(R Z6763 u74 74),(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7502 u98 98),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨(R u2 Z470 2),Z3875,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨Z1370,Z5298,Z1370,Z1370⟩,⟨(R Z2183 u98 98),(R Z7058 u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2965,Z7606,Z2965,Z2965⟩⟩,⟨⟨Z678,Z4757,Z678,Z678⟩,⟨(R u32 Z1521 32),Z6134,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2305,(R Z7218 u74 74),Z2305,Z2305⟩,⟨Z3175,(R Z7757 u98 98),Z3175,Z3175⟩⟩,⟨⟨Z992,Z4969,Z992,Z992⟩,⟨(R u2 Z1727 2),Z6375,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z7333 u98 98),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3760,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u119 Z1187 119),Z5176,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u119 Z2015 119),Z6803,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z2759 u50 50),(R Z7530 u98 98),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z555,Z4100,Z555,Z555⟩,⟨(R u89 Z1401 89),Z5459,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2207,Z7113,Z2207,Z2207⟩,⟨(R (R (R Z3021 u51 51) u57 57) u63 63),(R Z7645 u98 98),(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R (R Z3021 u51 51) u57 57) u63 63)⟩⟩,⟨⟨Z742,Z4793,Z742,Z742⟩,⟨(R u96 Z1559 96),(R Z6198 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2332,(R Z7237 u74 74),Z2332,Z2332⟩,⟨(R u127 (R u119 Z3255 119) 127),Z7816,(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨Z1025,Z4996,Z1025,Z1025⟩,⟨Z1817,Z6474,Z1817,Z1817⟩,⟨(R u112 Z2478 112),Z7367,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3618,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1070,Z5058,Z1070,Z1070⟩,⟨(R Z1868 u98 98),Z6602,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2617 113),Z7418,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3823,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1241 96),Z5230,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),(R Z6846 u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 Z2820 119),Z7555,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R Z612 u74 74),Z4396,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1451 96),Z5903,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2239,(R (R Z7178 u74 74) u98 98),Z2239,Z2239⟩,⟨Z3086,Z7670,Z3086,Z3086⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4910,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u127 (R u96 Z1608 96) 127),Z6293,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u48 Z2361 48),(R Z7270 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3394⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3668,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z1126,Z5083,Z1126,Z1126⟩,⟨Z1924,(R Z6749 u74 74),Z1924,Z1924⟩,⟨(R Z2678 u114 114),Z7458,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨(R Z375 u6 6),Z3860,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1333,Z5264,Z1333,Z1333⟩,⟨Z2144,(R Z7040 u74 74),Z2144,Z2144⟩,⟨(R Z2865 u55 55),(R Z7591 u98 98),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z652,Z4680,Z652,Z652⟩,⟨Z1502,Z6018,Z1502,Z1502⟩,⟨(R u112 Z2275 112),(R Z7203 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u127 Z3133 127),(R Z7741 u98 98),(R u127 Z3133 127),(R u127 Z3133 127)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4933,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1648 96),Z6350,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),Z7312,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3445⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3710,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1151,Z5143,Z1151,Z1151⟩,⟨Z1978,Z6779,Z1978,Z1978⟩,⟨(R u113 Z2725 113),Z7506,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u2 Z477 2),Z3879,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨Z1380,Z5308,Z1380,Z1380⟩,⟨(R (R Z2187 u74 74) u98 98),Z7076,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7611,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z697 u6 6),Z4763,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u32 Z1531 32),Z6162,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2311,(R Z7222 u74 74),Z2311,Z2311⟩,⟨Z3189,(R Z7766 u98 98),Z3189,Z3189⟩⟩,⟨⟨Z1004,Z4973,Z1004,Z1004⟩,⟨Z1770,(R Z6409 u98 98),Z1770,Z1770⟩,⟨(R u48 Z2458 48),Z7338,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3505⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3764,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u119 Z1192 119),Z5185,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2022 119),(R Z6808 u98 98),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2768,Z7534,Z2768,Z2768⟩⟩,⟨⟨(R Z559 u73 73),Z4164,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1406,Z5603,Z1406,Z1406⟩,⟨Z2212,(R Z7129 u98 98),Z2212,Z2212⟩,⟨(R u127 Z3031 127),(R Z7650 u98 98),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z749,Z4811,Z749,Z749⟩,⟨Z1572,(R Z6210 u74 74),Z1572,Z1572⟩,⟨Z2339,(R (R Z7251 u74 74) u98 98),Z2339,Z2339⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z1030,Z5002,Z1030,Z1030⟩,⟨Z1821,(R Z6533 u98 98),Z1821,Z1821⟩,⟨(R u112 Z2485 112),Z7398,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3639,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1093 u81 81),Z5062,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1873,Z6630,Z1873,Z1873⟩,⟨(R (R Z2649 u50 50) u51 51),Z7425,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z344,Z3831,Z344,Z344⟩,⟨(R u96 Z1247 96),Z5239,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6851,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u127 (R u119 Z2827 119) 127),Z7560,(R u127 (R u119 Z2827 119) 127),(R u127 (R u119 Z2827 119) 127)⟩⟩,⟨⟨(R Z617 u74 74),Z4496,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1458 96),(R Z5962 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2243 48),(R Z7187 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3093,Z7677,Z3093,Z3093⟩⟩,⟨⟨Z883,Z4921,Z883,Z883⟩,⟨(R u32 Z1631 32),Z6302,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2373,(R Z7275 u74 74),Z2373,Z2373⟩,Z3422⟩⟩,⟨⟨⟨(R u2 Z157 2),Z3677,(R u2 Z157 2),(R u2 Z157 2)⟩,⟨Z1130,Z5104,Z1130,Z1130⟩,⟨(R Z1946 u6 6),(R (R Z6754 u74 74) u98 98),(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R u49 Z2688 49),Z7492,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u70 Z380 70),Z3864,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u89 Z1340 89),Z5269,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2155,(R Z7045 u74 74),Z2155,Z2155⟩,⟨(R u119 Z2870 119),(R Z7596 u98 98),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z660,Z4737,Z660,Z660⟩,⟨Z1508,Z6106,Z1508,Z1508⟩,⟨(R u112 Z2285 112),(R Z7208 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u127 Z3146 127),(R Z7746 u98 98),(R u127 Z3146 127),(R u127 Z3146 127)⟩⟩,⟨⟨Z969,Z4940,Z969,Z969⟩,⟨(R u96 Z1653 96),(R Z6362 u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2410 48),Z7318,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3451⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3726,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1173 u55 55),Z5152,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1990,Z6793,Z1990,Z1990⟩,⟨Z2748,Z7511,Z2748,Z2748⟩⟩,⟨⟨Z519,Z4032,Z519,Z519⟩,⟨(R u89 Z1389 89),Z5353,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2193,Z7087,Z2193,Z2193⟩,⟨Z2991,Z7620,Z2991,Z2991⟩⟩,⟨⟨Z724,Z4773,Z724,Z724⟩,⟨(R u32 Z1535 32),(R Z6178 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2315,(R (R Z7228 u74 74) u98 98),Z2315,Z2315⟩,⟨(R Z3206 u128 128),Z7770,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1016,Z4979,Z1016,Z1016⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6418,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2463 48),(R Z7355 u98 98),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3514⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z3771,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨(R u32 Z1203 32),Z5196,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2035 48),Z6812,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2775,Z7539,Z2775,Z2775⟩⟩,⟨⟨(R Z564 u73 73),Z4212,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u32 Z1419 32),Z5727,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2224,(R Z7134 u98 98),Z2224,Z2224⟩,⟨(R u127 Z3044 127),Z7654,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z765,Z4827,Z765,Z765⟩,⟨(R u32 Z1577 32),Z6234,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2343,(R (R Z7256 u74 74) u98 98),Z2343,Z2343⟩,Z3324⟩,⟨⟨Z1037,Z5013,Z1037,Z1037⟩,⟨Z1828,(R Z6541 u98 98),Z1828,Z1828⟩,⟨(R u113 Z2513 113),Z7403,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3647,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1102,Z5066,Z1102,Z1102⟩,⟨(R (R Z1896 u5 5) u33 33),Z6732,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2664,(R Z7447 u98 98),Z2664,Z2664⟩⟩,⟨⟨Z350,Z3848,Z350,Z350⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5252,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2131 u73 73),Z6858,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u127 (R u119 Z2831 119) 127),Z7569,(R u127 (R u119 Z2831 119) 127),(R u127 (R u119 Z2831 119) 127)⟩⟩,⟨⟨Z628,Z4568,Z628,Z628⟩,⟨Z1481,Z5974,Z1481,Z1481⟩,⟨(R u48 Z2255 48),(R Z7193 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3103 u128 128),Z7687,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4925,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1636 32),Z6314,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2378 112),(R Z7285 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3428⟩⟩,⟨⟨⟨Z161,Z3688,Z161,Z161⟩,⟨(R u70 Z1137 70),Z5122,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u70 Z1954 70),(R Z6758 u74 74),(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7496,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z386,Z3869,Z386,Z386⟩,⟨(R Z1359 u74 74),Z5288,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2161,(R Z7051 u74 74),Z2161,Z2161⟩,⟨Z2946,Z7600,Z2946,Z2946⟩⟩,⟨⟨(R Z669 u73 73),Z4751,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1512,Z6115,Z1512,Z1512⟩,⟨Z2295,(R Z7213 u74 74),Z2295,Z2295⟩,⟨Z3163,(R Z7751 u98 98),Z3163,Z3163⟩⟩,⟨⟨(R Z985 u81 81),Z4958,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6370,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2431 112),Z7325,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3742,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u119 Z1181 119),Z5166,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2002 u55 55),Z6798,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2755 u50 50),(R Z7525 u98 98),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4072,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1397 89),Z5376,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2202,Z7101,Z2202,Z2202⟩,⟨(R (R Z2997 u114 114) u121 121),Z7626,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z738,Z4779,Z738,Z738⟩,⟨(R u96 Z1549 96),(R Z6186 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2326,(R Z7232 u74 74),Z2326,Z2326⟩,⟨(R u127 (R u119 Z3248 119) 127),Z7776,(R u127 (R u119 Z3248 119) 127),(R u127 (R u119 Z3248 119) 127)⟩⟩,⟨⟨Z1021,Z4992,Z1021,Z1021⟩,⟨Z1809,(R Z6454 u98 98),Z1809,Z1809⟩,⟨(R u112 Z2473 112),Z7362,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3521⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z3794,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨(R u32 Z1215 32),Z5200,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),Z6824,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2782 u114 114),Z7544,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z574,Z4236,Z574,Z574⟩,⟨(R u32 Z1430 32),Z5743,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2228,Z7138,Z2228,Z2228⟩,⟨Z3054,Z7659,Z3054,Z3054⟩⟩,⟨⟨Z773,Z4854,Z773,Z773⟩,⟨(R u96 Z1600 96),(R Z6254 u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2347,(R Z7260 u74 74),Z2347,Z2347⟩,Z3335⟩,⟨⟨Z1041,Z5019,Z1041,Z1041⟩,⟨Z1844,(R Z6550 u98 98),Z1844,Z1844⟩,⟨(R u113 Z2603 113),Z7409,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),Z3615,(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨(R (R Z1065 u5 5) u17 17),Z5036,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1865 u98 98),Z6578,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7415,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z320,Z3813,Z320,Z320⟩,⟨(R u96 Z1235 96),Z5224,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2067 112),(R Z6842 u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2817 119),Z7550,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z599,Z4344,Z599,Z599⟩,⟨(R u96 Z1445 96),Z5883,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2236,(R Z7174 u74 74),Z2236,Z2236⟩,⟨Z3077,Z7666,Z3077,Z3077⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4878,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u127 (R u96 Z1605 96) 127),Z6282,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u48 Z2352 48),(R Z7266 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3663,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1122,Z5071,Z1122,Z1122⟩,⟨Z1920,Z6742,Z1920,Z1920⟩,⟨(R Z2675 u114 114),Z7453,(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z360,Z3857,Z360,Z360⟩,⟨(R Z1328 u25 25),Z5261,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2138,Z6877,Z2138,Z2138⟩,⟨Z2852,(R Z7588 u98 98),Z2852,Z2852⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4656,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u89 Z1497 89),Z5998,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2269 112),(R Z7200 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3127 u57 57) u63 63),(R Z7738 u98 98),(R (R Z3127 u57 57) u63 63),(R (R Z3127 u57 57) u63 63)⟩⟩,⟨⟨Z941,Z4930,Z941,Z941⟩,⟨(R u96 Z1644 96),Z6330,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2389 112),Z7308,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3437⟩⟩,⟨⟨⟨Z187,Z3704,Z187,Z187⟩,⟨Z1143,Z5140,Z1143,Z1143⟩,⟨(R u70 Z1970 70),Z6765,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7503,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z471,Z3876,Z471,Z471⟩,⟨Z1377,Z5303,Z1377,Z1377⟩,⟨(R (R Z2184 u74 74) u98 98),Z7068,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7607,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z692 u6 6),Z4759,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u32 Z1522 32),Z6138,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2306,(R Z7219 u74 74),Z2306,Z2306⟩,⟨Z3181,(R Z7758 u98 98),Z3181,Z3181⟩⟩,⟨⟨Z993,Z4970,Z993,Z993⟩,⟨(R u2 Z1730 2),Z6394,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 Z2436 112),Z7334,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3500⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3761,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1188,Z5178,Z1188,Z1188⟩,⟨Z2016,Z6804,Z2016,Z2016⟩,⟨(R Z2760 u50 50),Z7531,(R Z2760 u50 50),(R Z2760 u50 50)⟩⟩,⟨⟨Z556,Z4104,Z556,Z556⟩,⟨(R u89 Z1402 89),Z5537,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2208,Z7116,Z2208,Z2208⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7646 u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z746,Z4802,Z746,Z746⟩,⟨(R u96 Z1560 96),(R Z6202 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2333,(R (R Z7248 u74 74) u98 98),Z2333,Z2333⟩,⟨(R (R u127 Z3260 127) u128 128),Z7817,(R (R u127 Z3260 127) u128 128),(R (R u127 Z3260 127) u128 128)⟩⟩,⟨⟨Z1027,Z4997,Z1027,Z1027⟩,⟨Z1818,Z6482,Z1818,Z1818⟩,⟨(R u112 Z2480 112),Z7368,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3619,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R Z1089 u81 81),Z5059,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1869,Z6606,Z1869,Z1869⟩,⟨Z2628,Z7420,Z2628,Z2628⟩⟩,⟨⟨Z331,Z3827,Z331,Z331⟩,⟨(R u96 Z1242 96),Z5231,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2083,(R Z6847 u98 98),Z2083,Z2083⟩,⟨(R u127 (R u119 Z2821 119) 127),Z7556,(R u127 (R u119 Z2821 119) 127),(R u127 (R u119 Z2821 119) 127)⟩⟩,⟨⟨(R Z613 u74 74),Z4400,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1452 96),Z5943,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2240,(R Z7179 u74 74),Z2240,Z2240⟩,⟨Z3087,Z7671,Z3087,Z3087⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4911,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1627 32),Z6294,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2362 48),(R Z7271 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3395⟩⟩,⟨⟨⟨(R u2 Z153 2),Z3670,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R u70 Z1127 70),Z5091,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1927,(R Z6750 u74 74),Z1927,Z1927⟩,⟨Z2681,Z7460,Z2681,Z2681⟩⟩,⟨⟨(R Z377 u6 6),Z3861,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u89 Z1335 89),Z5265,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2145,(R Z7041 u74 74),Z2145,Z2145⟩,⟨Z2866,(R Z7592 u98 98),Z2866,Z2866⟩⟩,⟨⟨Z653,Z4696,Z653,Z653⟩,⟨(R u89 Z1503 89),Z6022,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2279 112),(R (R Z7205 u74 74) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u127 Z3134 127),(R Z7742 u98 98),(R u127 Z3134 127),(R u127 Z3134 127)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4934,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1649 96),Z6351,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2405 48),Z7313,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3446⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3716,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1160,Z5144,Z1160,Z1160⟩,⟨Z1981,(R Z6783 u98 98),Z1981,Z1981⟩,⟨(R u113 Z2726 113),Z7507,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u2 Z479 2),Z3881,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R Z1381 u25 25),Z5310,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R (R Z2188 u74 74) u98 98),Z7079,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z2984,Z7615,Z2984,Z2984⟩⟩,⟨⟨(R u70 Z705 70),Z4764,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u32 Z1532 32),Z6166,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2312,(R Z7224 u74 74),Z2312,Z2312⟩,⟨Z3190,(R Z7767 u98 98),Z3190,Z3190⟩⟩,⟨⟨Z1005,Z4974,Z1005,Z1005⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6410 u98 98),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2459 48),Z7342,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3506⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3765,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u119 Z1193 119),Z5193,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2023 119),Z6809,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2769,Z7536,Z2769,Z2769⟩⟩,⟨⟨(R Z560 u73 73),Z4172,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1411,Z5658,Z1411,Z1411⟩,⟨Z2217,(R Z7130 u98 98),Z2217,Z2217⟩,⟨(R u127 Z3032 127),(R Z7651 u98 98),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z761,Z4816,Z761,Z761⟩,⟨(R u32 Z1573 32),(R Z6214 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2340,(R (R Z7252 u74 74) u98 98),Z2340,Z2340⟩,Z3318⟩,⟨⟨Z1031,Z5004,Z1031,Z1031⟩,⟨Z1822,(R Z6534 u98 98),Z1822,Z1822⟩,⟨(R (R u112 Z2487 112) u128 128),Z7399,(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3642,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1094 u81 81),Z5063,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1885,Z6646,Z1885,Z1885⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7444 u98 98),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z347,Z3832,Z347,Z347⟩,⟨(R u89 Z1281 89),Z5242,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6853,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u127 (R u119 Z2828 119) 127),Z7565,(R u127 (R u119 Z2828 119) 127),(R u127 (R u119 Z2828 119) 127)⟩⟩,⟨⟨Z618,Z4528,Z618,Z618⟩,⟨Z1466,Z5966,Z1466,Z1466⟩,⟨(R u48 Z2247 48),(R Z7188 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3094,Z7680,Z3094,Z3094⟩⟩,⟨⟨(R u2 Z895 2),Z4922,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R u32 Z1632 32),(R Z6309 u98 98),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2375 112),(R Z7277 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3424⟩⟩,⟨⟨⟨Z158,Z3680,Z158,Z158⟩,⟨(R u70 Z1131 70),Z5107,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z1948 u6 6),(R Z6755 u74 74),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u49 Z2698 49),Z7493,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R u70 Z382 70),Z3866,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u89 Z1342 89),Z5272,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2156,(R Z7046 u74 74),Z2156,Z2156⟩,⟨(R u119 Z2872 119),Z7597,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R Z665 u73 73),Z4740,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u89 Z1509 89),Z6110,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2286 112),(R Z7209 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u127 Z3147 127),(R Z7747 u98 98),(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨Z970,Z4942,Z970,Z970⟩,⟨(R u96 Z1655 96),Z6365,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),Z7319,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3452⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3733,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1177,Z5158,Z1177,Z1177⟩,⟨Z1992,Z6794,Z1992,Z1992⟩,⟨Z2749,(R Z7522 u98 98),Z2749,Z2749⟩⟩,⟨⟨Z522,Z4044,Z522,Z522⟩,⟨(R u89 Z1390 89),Z5368,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2197,Z7088,Z2197,Z2197⟩,⟨(R (R Z2993 u114 114) u121 121),Z7621,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z735,Z4774,Z735,Z735⟩,⟨(R u96 Z1546 96),(R Z6179 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2316,(R Z7229 u74 74),Z2316,Z2316⟩,⟨(R Z3207 u128 128),Z7771,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1017,Z4981,Z1017,Z1017⟩,⟨Z1796,Z6422,Z1796,Z1796⟩,⟨(R u48 Z2466 48),(R Z7356 u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3515⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z3773,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨(R u32 Z1206 32),Z5197,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2039 48),Z6817,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2776,Z7540,Z2776,Z2776⟩⟩,⟨⟨Z565,Z4220,Z565,Z565⟩,⟨(R u32 Z1420 32),Z5732,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2225,(R Z7135 u98 98),Z2225,Z2225⟩,⟨Z3045,Z7655,Z3045,Z3045⟩⟩,⟨⟨Z767,Z4843,Z767,Z767⟩,⟨(R u32 Z1578 32),Z6238,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2344,(R Z7257 u74 74),Z2344,Z2344⟩,Z3328⟩,⟨⟨Z1038,Z5014,Z1038,Z1038⟩,⟨Z1830,(R Z6542 u98 98),Z1830,Z1830⟩,⟨(R u113 Z2516 113),Z7404,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3649,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1104,Z5067,Z1104,Z1104⟩,⟨(R (R Z1897 u5 5) u33 33),Z6734,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2671,(R Z7448 u98 98),Z2671,Z2671⟩⟩,⟨⟨Z351,Z3852,Z351,Z351⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5253,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6860,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u119 Z2832 119),Z7570,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z634,Z4596,Z634,Z634⟩,⟨Z1482,Z5978,Z1482,Z1482⟩,⟨(R u48 Z2259 48),(R Z7194 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3104 u128 128),(R Z7733 u98 98),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4926,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1638 32),Z6315,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2385 112),(R Z7286 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3430⟩⟩,⟨⟨⟨Z173,Z3697,Z173,Z173⟩,⟨(R u70 Z1138 70),Z5127,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1958,(R Z6759 u74 74),Z1958,Z1958⟩,⟨(R u113 Z2712 113),Z7498,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u70 Z391 70),Z3870,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1360,Z5290,Z1360,Z1360⟩,⟨Z2162,(R Z7052 u74 74),Z2162,Z2162⟩,⟨Z2958,Z7602,Z2958,Z2958⟩⟩,⟨⟨(R Z670 u73 73),Z4753,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1516,Z6118,Z1516,Z1516⟩,⟨Z2300,(R Z7214 u74 74),Z2300,Z2300⟩,⟨Z3165,(R Z7752 u98 98),Z3165,Z3165⟩⟩,⟨⟨(R Z986 u81 81),Z4966,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6371,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2432 112),Z7326,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3756,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u119 Z1184 119),Z5167,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u119 Z2006 119),Z6799,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z2756 u50 50),(R Z7526 u98 98),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4084,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1398 89),Z5377,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2203,(R Z7108 u98 98),Z2203,Z2203⟩,⟨Z2999,Z7632,Z2999,Z2999⟩⟩,⟨⟨Z739,Z4780,Z739,Z739⟩,⟨(R u96 Z1556 96),(R (R Z6193 u74 74) u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2327,(R Z7233 u74 74),Z2327,Z2327⟩,⟨(R u127 (R u119 Z3251 119) 127),Z7781,(R u127 (R u119 Z3251 119) 127),(R u127 (R u119 Z3251 119) 127)⟩⟩,⟨⟨Z1022,Z4993,Z1022,Z1022⟩,⟨Z1812,Z6458,Z1812,Z1812⟩,⟨(R u112 Z2474 112),Z7363,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3522⟩⟩,⟨⟨⟨Z300,Z3797,Z300,Z300⟩,⟨(R u32 Z1218 32),Z5202,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2058 112),Z6828,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2783 u114 114),Z7545,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z586,Z4240,Z586,Z586⟩,⟨(R u32 Z1431 32),Z5744,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2229,Z7140,Z2229,Z2229⟩,⟨Z3060,Z7661,Z3060,Z3060⟩⟩,⟨⟨Z774,Z4860,Z774,Z774⟩,⟨(R u96 Z1601 96),Z6258,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2348,(R Z7262 u74 74),Z2348,Z2348⟩,Z3337⟩,⟨⟨Z1042,Z5029,Z1042,Z1042⟩,⟨Z1852,(R Z6562 u98 98),Z1852,Z1852⟩,⟨(R u113 Z2604 113),Z7410,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3595⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32046 ok32046)
