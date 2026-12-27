import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s34631 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 1126007667170279492) (lf 57349)) (node (lf 846773498580074636) (lf 7822239234749645635624) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724082885) (lf 882803394304573490) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577380161132188794928) (lf 7748308128972945932302) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 918828892453732493) (lf 7895918115857467949080) (lf 135256305746036) (lf 918828892453732493)) (node (lf 11437260579666835947542) (lf 7822320306140008218676) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 51132995625029) (lf 1126029660020228204) (lf 51132995625029) (lf 51132995625029)) (node (lf 139654890217658) (lf 9002749780780306956310) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 47830836387863) (lf 9298059816646293913624) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107357) (lf 9372063002007264231514) (lf 12685107357) (lf 12685107357)) (node (lf 16711884953) (lf 8707664918298619166728) (lf 16711884953) (lf 16711884953)) (node (lf 3490065) (lf 1062957271447273498) (lf 3490065) (lf 3490065))) (node (node (lf 86441664369572614550798358) (lf 9150566931048665137180) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14295867589) (lf 945844441963970574) (lf 14295867589) (lf 14295867589)) (node (lf 14966972575) (lf 882782497342177292) (lf 14966972575) (lf 14966972575)) (node (lf 3547567) (lf 11006705700) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3506559) (lf 9224317901636362715206) (lf 1122313)) (node (lf 7583703085) (lf 9371846801737359360040) (lf 7583703085) (lf 7583703085)) (node (lf 1695823) (lf 141300398358596) (lf 1695823) (lf 1695823)) (node (lf 16712114357) (lf 8707601871202370748430) (lf 16712114357) (lf 16712114357))) (node (node (lf 783713206245908618) (lf 8043537104443686584344) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825655833) (lf 9372062982216054931510) (lf 3825655833) (lf 3825655833)) (node (lf 16443416773) (lf 76974940848136) (lf 16443416773) (lf 16443416773)) (node (lf 9445872510601273245884) (lf 7748524306153106620438) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 118209782145171) (lf 9372080980121890029592) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341871) (lf 738678858701897736) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356819) (lf 8707754990291166740488) (lf 138003676356819) (lf 138003676356819)) (node (lf 3326235) (lf 1062964968028782618) (lf 3326235) (lf 3326235))) (node (node (lf 1351717) (lf 7379472335485979164702) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 882794047717539862) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 9076536751577721241612) (lf 1826977) (lf 1826977)) (node (lf 3244363) (lf 9076680887656518287410) (lf 3244363) (lf 3244363)))) (node (node (node (lf 92369178460297) (lf 7600833256674315042832) (lf 13556842570) (lf 92369178460297)) (node (lf 168229171789875) (lf 8855274919476792344620) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436465229) (lf 13288874054) (lf 5436465229) (lf 5436465229)) (node (lf 140204444672215) (lf 8707754993589701623822) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 114910844559503) (lf 8043564126041450856472) (lf 114910844559503) (lf 114910844559503)) (node (lf 16711622825) (lf 9372062984415078187066) (lf 16711622825) (lf 16711622825)) (node (lf 122609976631495) (lf 6567716504954852261896) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105585) (lf 1062931982680129558) (lf 2105585) (lf 2105585))) (node (node (lf 14563877001) (lf 7379454319987958022172) (lf 14563877001) (lf 14563877001)) (node (lf 1056829) (lf 1157507577001721868) (lf 1056829) (lf 1056829)) (node (lf 6241820701) (lf 1062924286098735112) (lf 6241820701) (lf 6241820701)) (node (lf 3522857) (lf 7748434241857140441124) (lf 3522857) (lf 3522857))) (node (node (lf 1491112) (lf 7822257243650597011486) (lf 1491112) (lf 1491112)) (node (lf 119310502125705) (lf 111061479538714) (lf 119310502125705) (lf 119310502125705)) (node (lf 1613989) (lf 9076680866765797359628) (lf 1613989) (lf 1613989)) (node (lf 3424597) (lf 8707809056576439468082) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9887797112474236461060) (lf 6715317487938654404632) (lf 129756465823826) (lf 9887797112474236461060)) (node (lf 12416622771) (lf 9372062976718496792620) (lf 12416622771) (lf 12416622771)) (node (lf 16174948553) (lf 1108000967859552338) (lf 16174948553) (lf 16174948553)) (node (lf 136905775554777) (lf 1098956382189453326) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14295441555) (lf 8043600154838469885976) (lf 14295441555) (lf 14295441555)) (node (lf 137451705696443) (lf 9372026965513663807564) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901719) (lf 1062924286098096136) (lf 8120901719) (lf 8120901719)) (node (lf 3514795) (lf 1062939679260966938) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663781805736280076) (lf 9371765730346996776988) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1450145) (lf 1157554856002420748) (lf 1450145) (lf 1450145)) (node (lf 6376087631) (lf 7231763265011608305676) (lf 6376087631) (lf 6376087631)) (node (lf 3227955) (lf 108862657576996) (lf 3227955) (lf 3227955))) (node (node (lf 19998916652) (lf 9371864810638310735902) (lf 19998916652) (lf 19998916652)) (node (lf 120410282221707) (lf 882795697723179044) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727060930637) (lf 115458116829196) (lf 68727060930637) (lf 68727060930637)) (node (lf 3285391) (lf 108864805060676) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 872488965) (lf 3309947) (lf 137452107808836) (lf 872488965)) (node (lf 1433647) (lf 7379535391378320605224) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 97867340251186) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153054011597390000) (lf 801718802353176590) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 43433863553039) (lf 9297870665461944008728) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802102669491) (lf 9298140896832749518900) (lf 135802102669491) (lf 135802102669491)) (node (lf 12544200349672429731908) (lf 16510099574) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2072701) (lf 7305712376390724501526) (lf 2072701) (lf 2072701))) (node (node (lf 47832447049751) (lf 7822347312344609701912) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091061) (lf 9372081028500401651824) (lf 16980091061) (lf 16980091061)) (node (lf 52232909905947) (lf 9224173752363426136072) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277079) (lf 909835981346619418) (lf 3277079) (lf 3277079))) (node (node (lf 999903581619609750) (lf 9372062967922403770396) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 43435608825863) (lf 1062938032275816462) (lf 43435608825863) (lf 43435608825863)) (node (lf 761945) (lf 76972793479180) (lf 761945) (lf 761945)) (node (lf 3293509) (lf 129753378816036) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40133315338245) (lf 5829873768000938803216) (lf 1107994367903989830) (lf 40133315338245)) (node (lf 11879702701) (lf 9298113868637915480104) (lf 11879702701) (lf 11879702701)) (node (lf 12322848423588720590862) (lf 13154656324) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139104664330421) (lf 7305712371992677990414) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1187857) (lf 9371702677753190219800) (lf 1187857) (lf 1187857)) (node (lf 8120639541) (lf 8043699252721969889338) (lf 8120639541) (lf 8120639541)) (node (lf 48934106488855) (lf 5534662808028219293704) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093889002893308837950) (lf 7748542320551616135190) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 963870386017198226) (lf 6862900449926877265948) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819325087) (lf 891801246032773128) (lf 12819325087) (lf 12819325087)) (node (lf 999920078253867210) (lf 7748542312855034740744) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3473693) (lf 134148204068890) (lf 3473693) (lf 3473693))) (node (node (lf 1315075283132653572) (lf 6862972508620426952734) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 40136939708425) (lf 141297311350806) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810593) (lf 7453286323483111211020) (lf 1810593) (lf 1810593)) (node (lf 3391821) (lf 891810589734125618) (lf 3391821) (lf 3391821)))) (node (node (node (lf 900812294652559497) (lf 9371765723749927010320) (lf 129755928952906) (lf 900812294652559497)) (node (lf 100067639189650) (lf 9150485875051465343020) (lf 100067639189650) (lf 100067639189650)) (node (lf 5436448841) (lf 141300801011786) (lf 5436448841) (lf 5436448841)) (node (lf 139654621749462) (lf 7748542316153569624078) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 7674566190327676371080) (lf 6715425574329711493144) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4228341811) (lf 9371864833728054919240) (lf 4228341811) (lf 4228341811)) (node (lf 118211661586583) (lf 7748308125674411048968) (lf 118211661586583) (lf 118211661586583)) (node (lf 3219847) (lf 1125982378402840598) (lf 3219847) (lf 3219847))) (node (node (lf 50031738724379) (lf 7527046286976412385308) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564861) (lf 738678858970333196) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 1125974681821446152) (lf 14832853205) (lf 14832853205)) (node (lf 3260715) (lf 9076599815166644076580) (lf 3260715) (lf 3260715))) (node (node (lf 10920724719606218129416) (lf 9150422816960100646942) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 7969930299079227113608) (lf 17247830042) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 974919) (lf 8707754992490189996044) (lf 974919) (lf 974919)) (node (lf 3359067) (lf 11946229810) (lf 3359067) (lf 3359067)))) (node (node (node (lf 112709673787531) (lf 7600761203478323494936) (lf 15838576744) (lf 112709673787531)) (node (lf 134702859460787) (lf 7527172397661583638574) (lf 134702859460787) (lf 134702859460787)) (node (lf 1522266157846528083) (lf 141303082745960) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2056315) (lf 134149948997646) (lf 2056315) (lf 2056315))) (node (node (lf 12147990681) (lf 7379535382582227583000) (lf 12147990681) (lf 12147990681)) (node (lf 4094124085) (lf 9372026966613175435342) (lf 4094124085) (lf 4094124085)) (node (lf 8120901705) (lf 6567779555349635563528) (lf 8120901705) (lf 8120901705)) (node (lf 3211529) (lf 1125990074983677978) (lf 3211529) (lf 3211529))) (node (node (lf 990895282853224588) (lf 8043618171436002656284) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1613893) (lf 1157559254048997388) (lf 1613893) (lf 1613893)) (node (lf 6376054815) (lf 78074720927756) (lf 6376054815) (lf 6376054815)) (node (lf 3391797) (lf 909817291662245924) (lf 3391797) (lf 3391797))) (node (node (lf 3288702989) (lf 8855419026968287068190) (lf 3288702989) (lf 3288702989)) (node (lf 119860459298954) (lf 909817293339967524) (lf 119860459298954) (lf 119860459298954)) (node (lf 1639371844329504812) (lf 1098955282677825548) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3482023) (lf 909834883848290372) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 4630618117) (lf 3416479) (lf 8707773038774536716358) (lf 4630618117)) (node (lf 12819226767) (lf 9371783751342576058408) (lf 12819226767) (lf 12819226767)) (node (lf 114912724033677) (lf 17248436274) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528305913909) (lf 9529671694) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9961593105864873598982) (lf 6641584554839210524696) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12282388631) (lf 8043618185729653817398) (lf 12282388631) (lf 12282388631)) (node (lf 119311307530437) (lf 5239505895649074839560) (lf 119311307530437) (lf 119311307530437)) (node (lf 114852675792889672658419772) (lf 8707664925995200561174) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10256777044238889312262) (lf 9298086838244058185752) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1564735) (lf 17247830049) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 882780300735184904) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424537) (lf 13288128538) (lf 3424537) (lf 3424537))) (node (node (lf 270367) (lf 6715371534432717832222) (lf 270367) (lf 270367)) (node (lf 47834057990151) (lf 1098966829294845966) (lf 47834057990151) (lf 47834057990151)) (node (lf 1056857) (lf 1107962482066145292) (lf 1056857) (lf 1056857)) (node (lf 3260743) (lf 9076897052742051069988) (lf 3260743) (lf 3260743)))) (node (node (node (lf 40134926082057) (lf 8043483056850111528976) (lf 137452242026566) (lf 40134926082057)) (node (lf 11879686313) (lf 9371927866530652176424) (lf 11879686313) (lf 11879686313)) (node (lf 122609439695047) (lf 1126007669787672644) (lf 122609439695047) (lf 122609439695047)) (node (lf 69827109511255) (lf 8707664921597154050062) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 26939175854089) (lf 6641611576436974796824) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416639157) (lf 8043744288718243676218) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003799) (lf 7305550239107557474312) (lf 65426781003799) (lf 65426781003799)) (node (lf 2105473) (lf 9002920917566147346454) (lf 2105473) (lf 2105473))) (node (node (lf 48932092846103) (lf 7822131141761518780444) (lf 48932092846103) (lf 48932092846103)) (node (lf 17114325175) (lf 141296371826696) (lf 17114325175) (lf 17114325175)) (node (lf 1126021967331868874) (lf 9002920909869565952008) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178789) (lf 1126029657402867738) (lf 3178789) (lf 3178789))) (node (node (lf 11611218085) (lf 7379508364282998194206) (lf 11611218085) (lf 11611218085)) (node (lf 57729259970569) (lf 1157560354231730198) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105553) (lf 97865930522636) (lf 2105553) (lf 2105553)) (node (lf 3457359) (lf 9224263847445717893170) (lf 3457359) (lf 3457359)))) (node (node (node (lf 111060205011083) (lf 9371864802941729341456) (lf 134153975529546) (lf 111060205011083)) (node (lf 31339638579237) (lf 8855392013067104190508) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436416017) (lf 1098989370558283850) (lf 5436416017) (lf 5436416017)) (node (lf 139654554370230) (lf 9076707889463073259534) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 1237139) (lf 8043591147639215128600) (lf 1237139) (lf 1237139)) (node (lf 67623924949019) (lf 9372026963314640552008) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804653068439) (lf 9076473698983914684424) (lf 135804653068439) (lf 135804653068439)) (node (lf 3285391) (lf 134150485868566) (lf 3285391) (lf 3285391))) (node (node (lf 1270064576834273307) (lf 6862972507520915324956) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 2105535) (lf 882794047046451212) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 9224434961141814099976) (lf 14832804045) (lf 14832804045)) (node (lf 3440941) (lf 7748515306650433257508) (lf 3440941) (lf 3440941))) (node (node (lf 12416524453) (lf 7600959365160463040542) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 2105370) (lf 1663051) (lf 1663051)) (node (lf 8121032777) (lf 7748542315054057996300) (lf 8121032777) (lf 8121032777)) (node (lf 3440993) (lf 9076861031641613434930) (lf 3440993) (lf 3440993)))) (node (node (node (lf 95118293082253) (lf 6420178589958019465240) (lf 16509747304) (lf 95118293082253)) (node (lf 12685058213) (lf 8043681231726390607918) (lf 12685058213) (lf 12685058213)) (node (lf 120410953392339) (lf 2105448) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827243499579) (lf 82470351618070) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 98966516727954) (lf 7896044216647034552344) (lf 98966516727954) (lf 98966516727954)) (node (lf 4094074925) (lf 9372026969911710318676) (lf 4094074925) (lf 4094074925)) (node (lf 14564384969) (lf 8707601867903835865096) (lf 14564384969) (lf 14564384969)) (node (lf 3211535) (lf 97863514603546) (lf 3211535) (lf 3211535))) (node (node (lf 52228882915351) (lf 9371783744745506291740) (lf 52228882915351) (lf 52228882915351)) (node (lf 46734412128261) (lf 88520215707662) (lf 46734412128261) (lf 46734412128261)) (node (lf 14967070935) (lf 7305586270103599759372) (lf 14967070935) (lf 14967070935)) (node (lf 3359035) (lf 9076707901557701165092) (lf 3359035) (lf 3359035))) (node (node (lf 7315234829) (lf 9372026940224896368670) (lf 7315234829) (lf 7315234829)) (node (lf 59928551710789) (lf 141298250874916) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091565) (lf 134149814779916) (lf 139104396091565) (lf 139104396091565)) (node (lf 3277173) (lf 9224281871739832057924) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 4764803079) (lf 3539325) (lf 9224281872839343685702) (lf 4764803079)) (node (lf 3288719401) (lf 7896107275837910876200) (lf 3288719401) (lf 3288719401)) (node (lf 8707854109071898132676) (lf 1157562555134066738) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1675407238955171892) (lf 7305649321597894688782) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 113811198713999) (lf 7527028270378879615000) (lf 113811198713999) (lf 113811198713999)) (node (lf 16577388695) (lf 9371864823832450269238) (lf 16577388695) (lf 16577388695)) (node (lf 14295916741) (lf 7305541231908302716936) (lf 14295916741) (lf 14295916741)) (node (lf 139105067245805) (lf 8707745990788493377558) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 118207768879251) (lf 9150548914451132366872) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523341883) (lf 725156514947497992) (lf 8523341883) (lf 8523341883)) (node (lf 121510733439179) (lf 9076680864566774104072) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195163) (lf 1062960569982205978) (lf 3195163) (lf 3195163))) (node (node (lf 1319071) (lf 7822176178857304195102) (lf 1319071) (lf 1319071)) (node (lf 117661570236615) (lf 738678859641421846) (lf 117661570236615) (lf 117661570236615)) (node (lf 1827037) (lf 7748371178268217606156) (lf 1827037) (lf 1827037)) (node (lf 3490121) (lf 7748515314347014651954) (lf 3490121) (lf 3490121)))) (node (node (node (lf 92919001391241) (lf 7379409277394614468624) (lf 115462277578826) (lf 92919001391241)) (node (lf 16174686377) (lf 9297969755648862617644) (lf 16174686377) (lf 16174686377)) (node (lf 999913480378728646) (lf 1062958370958917665) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 8523800663) (lf 7453367389375915655182) (lf 8523800663) (lf 8523800663))) (node (node (lf 82209907429036952849072140) (lf 7527055291976643887128) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622761) (lf 9371927876426256826426) (lf 12416622761) (lf 12416622761)) (node (lf 119311441748167) (lf 78074452492296) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056881) (lf 8707809041183276679190) (lf 1056881) (lf 1056881))) (node (node (lf 10268893321) (lf 9150296715071022415900) (lf 10268893321) (lf 10268893321)) (node (lf 516153) (lf 1157559253780561928) (lf 516153) (lf 516153)) (node (lf 8389369947) (lf 8707809033486695284744) (lf 8389369947) (lf 8389369947)) (node (lf 3309861) (lf 1126035154961088538) (lf 3309861) (lf 3309861))) (node (node (lf 12282355881) (lf 9371765731446508404766) (lf 12282355881) (lf 12282355881)) (node (lf 114912455614661) (lf 141299189956634) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941701) (lf 7748515293456293724172) (lf 1941701) (lf 1941701)) (node (lf 3277139) (lf 111062620389426) (lf 3277139) (lf 3277139)))) (node (node (node (lf 42334217707533) (lf 6198808653873847435288) (lf 9224480033421971603530) (lf 42334217707533)) (node (lf 64325524299813) (lf 9371927868729675431980) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948559) (lf 1157554860700041298) (lf 16174948559) (lf 16174948559)) (node (lf 66528305946681) (lf 9002956941965119864846) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161207443) (lf 7527091320773662916632) (lf 14161207443) (lf 14161207443)) (node (lf 138001528610995) (lf 9298140910026889052236) (lf 138001528610995) (lf 138001528610995)) (node (lf 9076798002144061571222) (lf 891787497707880456) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3350935) (lf 891802890870751258) (lf 3350935) (lf 3350935))) (node (node (lf 51129237069837) (lf 6862999529118679597084) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105533) (lf 1157540562351046668) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 9076897037348888281096) (lf 14832738461) (lf 14832738461)) (node (lf 3440943) (lf 7453376408669798318116) (lf 3440943) (lf 3440943))) (node (node (lf 828759099802157192) (lf 9150485867354883948574) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 181425459003467) (lf 137449758998554) (lf 181425459003467) (lf 181425459003467)) (node (lf 66528037642281) (lf 9076707888363561631756) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539297) (lf 137450899849266) (lf 3539297) (lf 3539297)))) (node (node (node (lf 774704907479523466) (lf 7379409281792660979736) (lf 1126035154961088616) (lf 774704907479523466)) (node (lf 1499191) (lf 9372080992216517935150) (lf 1499191) (lf 1499191)) (node (lf 119860996235410) (lf 15839010924) (lf 119860996235410) (lf 119860996235410)) (node (lf 140204713140443) (lf 7748371183765775745046) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 116560313417880) (lf 9371783742546483036184) (lf 116560313417880) (lf 116560313417880)) (node (lf 8389107757) (lf 9372081014206750490710) (lf 8389107757) (lf 8389107757)) (node (lf 16711885013) (lf 7305712368694143107080) (lf 16711885013) (lf 16711885013)) (node (lf 3375377) (lf 1107983372787269658) (lf 3375377) (lf 3375377))) (node (node (lf 34636696838159) (lf 9371864809538799108124) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459212463857246212) (lf 882794047180668942) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14967038159) (lf 9076473701182937939980) (lf 14967038159) (lf 14967038159)) (node (lf 3440961) (lf 115459727441956) (lf 3440961) (lf 3440961))) (node (node (lf 130304007577741) (lf 7600869298665473605672) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551661581) (lf 17248321572) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906480301) (lf 675618011176157198) (lf 15906480301) (lf 15906480301)) (node (lf 3449251) (lf 9076743947946906239044) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 17314136068) (lf 3219847) (lf 129755526299716) (lf 17314136068)) (node (lf 1062952877965025444) (lf 8043600163634562908200) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130306155323595) (lf 891810593559330866) (lf 130306155323595) (lf 130306155323595)) (node (lf 13577380161131920359472) (lf 675618016410648590) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1171471) (lf 8043492068447412797464) (lf 137455329034356) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 7896107282434980642868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327672045651) (lf 1157562559026380908) (lf 64327672045651) (lf 64327672045651)) (node (lf 1144052860663316666) (lf 9076536757075279380502) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 47832447000599) (lf 9371846792941266337816) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091067) (lf 9372081016405773746266) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 97865662087176) (lf 1794139) (lf 1794139)) (node (lf 3522833) (lf 13153894426) (lf 3522833) (lf 3522833))) (node (node (lf 86441664369572614550765582) (lf 9298140883638609985564) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 116561924391109) (lf 1157540562485264398) (lf 116561924391109) (lf 116561924391109)) (node (lf 778333) (lf 891789696731136012) (lf 778333) (lf 778333)) (node (lf 3178821) (lf 1098968476817358884) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13745036271623) (lf 3539327) (lf 1062958370959196230) (lf 13745036271623)) (node (lf 3288670225) (lf 9371864816135868874792) (lf 3288670225) (lf 3288670225)) (node (lf 44535523139599) (lf 1062957275004371012) (lf 44535523139599) (lf 44535523139599)) (node (lf 136905641074869) (lf 90169483231246) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 927828394321764490) (lf 8855193843688383250456) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8120639543) (lf 9372080996614564446262) (lf 8120639543) (lf 8120639543)) (node (lf 9003002018649834406084) (lf 9002641686692668473352) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14093889002893577470014) (lf 108861718052886) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 118209782210711) (lf 6198817663272125448220) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341855) (lf 801729253485199368) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356811) (lf 108860778528776) (lf 138003676356811) (lf 138003676356811)) (node (lf 3375389) (lf 14093533210) (lf 3375389) (lf 3375389))) (node (node (lf 29140078370853) (lf 7527046288075924013086) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453701) (lf 1157532866440626198) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810649) (lf 9224110704167666089996) (lf 1810649) (lf 1810649)) (node (lf 3260747) (lf 9224254840246463135794) (lf 3260747) (lf 3260747)))) (node (node (node (lf 109961364504713) (lf 8855211853688846254096) (lf 1098989367538286666) (lf 109961364504713)) (node (lf 168229171806259) (lf 9371783753541599313964) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436465225) (lf 17248600134) (lf 5436465225) (lf 5436465225)) (node (lf 140204444672183) (lf 108861181181966) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 97316510998665) (lf 9150368770466037219352) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622809) (lf 9372080998813587701818) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068499) (lf 7231799291609604079624) (lf 135804653068499) (lf 135804653068499)) (node (lf 3162371) (lf 10067181590) (lf 3162371) (lf 3162371))) (node (node (lf 7969822190145161576584) (lf 8043537106642709839900) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 466993) (lf 88520081489932) (lf 466993) (lf 466993)) (node (lf 8389369933) (lf 9127657480) (lf 8389369933) (lf 8389369933)) (node (lf 3162411) (lf 801730900605157412) (lf 3162411) (lf 3162411))) (node (node (lf 1491118) (lf 7896044219945569435678) (lf 1491118) (lf 1491118)) (node (lf 114912455598217) (lf 115459526115354) (lf 114912455598217) (lf 114912455598217)) (node (lf 134156257886372) (lf 7453376395475658784780) (lf 134156257886372) (lf 134156257886372)) (node (lf 3473749) (lf 115460666966066) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9887797121271134789636) (lf 6862891440528599253016) (lf 134154512400466) (lf 9887797121271134789636)) (node (lf 134702591025331) (lf 9372080991117006307372) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027399313) (lf 1157560358258262098) (lf 14027399313) (lf 14027399313)) (node (lf 9445854497302812229816) (lf 1125977980356329486) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12147990675) (lf 9150404799263056248856) (lf 12147990675) (lf 12147990675)) (node (lf 137451571470514) (lf 9298276018015710412876) (lf 137451571470514) (lf 137451571470514)) (node (lf 5973401625) (lf 9127018504) (lf 5973401625) (lf 5973401625)) (node (lf 3547567) (lf 11006148634) (lf 3547567) (lf 3547567))) (node (node (lf 10478164998020239958028) (lf 7379535384781250838556) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105521) (lf 10805673996) (lf 2105521) (lf 2105521)) (node (lf 8523604059) (lf 7305550241306580729868) (lf 8523604059) (lf 8523604059)) (node (lf 3277107) (lf 9002902910864219226148) (lf 3277107) (lf 3277107))) (node (node (lf 19998916654) (lf 8043735266125826129950) (lf 19998916654) (lf 19998916654)) (node (lf 120410416439435) (lf 1157532867380150308) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930605) (lf 9076743917160580661260) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408241) (lf 9076689904751377694788) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 2483101701) (lf 3342715) (lf 9224480030123436720196) (lf 2483101701)) (node (lf 4228243471) (lf 7600896320263237877800) (lf 4228243471) (lf 4228243471)) (node (lf 130306960629963) (lf 141299190399026) (lf 130306960629963) (lf 130306960629963)) (node (lf 2007157) (lf 945833992576516110) (lf 2007157) (lf 2007157))) (node (node (lf 43433863667727) (lf 9371657641756916432920) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639127) (lf 9372026952319524274228) (lf 12416639127) (lf 12416639127)) (node (lf 12544308438262711230546) (lf 17248993398) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727732084845) (lf 7453286328980669349910) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 47832446984199) (lf 7896134288639582126104) (lf 47832446984199) (lf 47832446984199)) (node (lf 12684992669) (lf 9372081032898448162936) (lf 12684992669) (lf 12684992669)) (node (lf 52232909840411) (lf 7305793433487435923464) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 945864778902454298) (lf 3326231) (lf 3326231))) (node (node (lf 999903581619609742) (lf 9372080982320913285148) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 5839069255) (lf 1157554856136638478) (lf 5839069255) (lf 5839069255)) (node (lf 761937) (lf 1062926485121351692) (lf 761937) (lf 761937)) (node (lf 3342661) (lf 134151425392676) (lf 3342661) (lf 3342661)))) (node (node (node (lf 22541666230281) (lf 6420169578360718196752) (lf 129755660517446) (lf 22541666230281)) (node (lf 11879702697) (lf 8043744278822639026216) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300615) (lf 17248583748) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135043461982617780) (lf 7453286324582622838798) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 9346855575561) (lf 6420241640352802766872) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825541145) (lf 9371864826031473524794) (lf 3825541145) (lf 3825541145)) (node (lf 52232641470487) (lf 6051171642093026263048) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445881521099733975230) (lf 909809595080851478) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 963870386419859607) (lf 7379409283991684235292) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 17114325179) (lf 1157533965012746248) (lf 17114325179) (lf 17114325179)) (node (lf 1126021967399051474) (lf 909801898499457032) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3490077) (lf 137447141605402) (lf 3490077) (lf 3490077))) (node (node (lf 1315079681179164676) (lf 7379481342685233922078) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 57729259986953) (lf 1157554856673509398) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777873) (lf 7748434228663000907788) (lf 1777873) (lf 1777873)) (node (lf 3457357) (lf 8707755013380910923826) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9597722763) (lf 8043618164838932889616) (lf 9003074068540780544074) (lf 9597722763)) (node (lf 102266662445202) (lf 8043699245025388494892) (lf 102266662445202) (lf 102266662445202)) (node (lf 7583965261) (lf 1062960573539254346) (lf 7583965261) (lf 7583965261)) (node (lf 139654621749430) (lf 909805197034340366) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 7674638256168252850316) (lf 7379508360984463310872) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228341787) (lf 9150539933640156676168) (lf 4228341787) (lf 4228341787)) (node (lf 135804116164759) (lf 675614717875765256) (lf 135804116164759) (lf 135804116164759)) (node (lf 3227907) (lf 129752439291926) (lf 3227907) (lf 3227907))) (node (node (lf 50031738740763) (lf 8043555121041219354652) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564857) (lf 1157515273583230988) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 129751499767816) (lf 14832853197) (lf 14832853197)) (node (lf 3309867) (lf 9224173767756588924964) (lf 3309867) (lf 3309867))) (node (node (lf 10920940896786848227336) (lf 9297996769550045495326) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 972888033719779464) (lf 129753177489434) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121098345) (lf 108861046964236) (lf 8121098345) (lf 8121098345)) (node (lf 3318163) (lf 1098976173398753330) (lf 3318163) (lf 3318163)))) (node (node (node (lf 95118293049483) (lf 8043483061248158040088) (lf 1099008059235991656) (lf 95118293049483)) (node (lf 12148170917) (lf 7600959373956556062766) (lf 12148170917) (lf 12148170917)) (node (lf 185823237144659) (lf 852001) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827377979483) (lf 135249460641806) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14295474329) (lf 7527109335172172431384) (lf 14295474329) (lf 14295474329)) (node (lf 4094124077) (lf 9372081009808703979598) (lf 4094124077) (lf 4094124077)) (node (lf 5973286937) (lf 7231862342004387381256) (lf 5973286937) (lf 5973286937)) (node (lf 3178765) (lf 882803388063301658) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 8855274910680699322396) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 1157560353560641548) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604047) (lf 9002650696090946486284) (lf 8523604047) (lf 8523604047)) (node (lf 3424565) (lf 8707773020082839044132) (lf 3424565) (lf 3424565))) (node (node (lf 4094009381) (lf 9150566932148176764958) (lf 4094009381) (lf 4094009381)) (node (lf 119860593516682) (lf 945846092506480676) (lf 119860593516682) (lf 119860593516682)) (node (lf 1639378441399271468) (lf 1107962482066784268) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3506545) (lf 8707773037675025088580) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 4630814725) (lf 3441021) (lf 111063962566726) (lf 4630814725)) (node (lf 104465417232526) (lf 7527172394363048755240) (lf 104465417232526) (lf 104465417232526)) (node (lf 121509793800333) (lf 1107983375673507890) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727329169461) (lf 1098956382188814350) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96216999387275) (lf 6715371531134182948888) (lf 96216999387275) (lf 96216999387275)) (node (lf 16577388723) (lf 7822320307239519846454) (lf 16577388723) (lf 16577388723)) (node (lf 121510330785989) (lf 6051162634893771505672) (lf 121510330785989) (lf 121510330785989)) (node (lf 114852675792889672658288700) (lf 97866601611286) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10256777044239291965446) (lf 9371873814539030609944) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228341815) (lf 141303082745889) (lf 4228341815) (lf 4228341815)) (node (lf 67626072694811) (lf 8707745983091911983112) (lf 67626072694811) (lf 67626072694811)) (node (lf 3473689) (lf 1098987168514752538) (lf 3473689) (lf 3473689))) (node (node (lf 270365) (lf 6862945487022662680606) (lf 270365) (lf 270365)) (node (lf 5839052807) (lf 1157559254183215118) (lf 5839052807) (lf 5839052807)) (node (lf 729121) (lf 6567779557548658819084) (lf 729121) (lf 729121)) (node (lf 3342663) (lf 9224480012531250675748) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760533807327459983364) (lf 9371648630159615164432) (lf 9224471024023693590598) (lf 79791760533807327459983364)) (node (lf 11879686289) (lf 9372026945722454507560) (lf 11879686289) (lf 11879686289)) (node (lf 113813078204559) (lf 945864784204152902) (lf 113813078204559) (lf 113813078204559)) (node (lf 69827109511223) (lf 97866064740366) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 44531361898505) (lf 6715398552731947221016) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639145) (lf 8855419042361449857082) (lf 12416639145) (lf 12416639145)) (node (lf 65427317907479) (lf 7453124191697502322696) (lf 65427317907479) (lf 65427317907479)) (node (lf 1056895) (lf 9076707893861119770646) (lf 1056895) (lf 1056895))) (node (node (lf 10330573028833030774806) (lf 7895918118056491204636) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819226783) (lf 1062938031873163272) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 9076707886164538376200) (lf 1810525) (lf 1810525)) (node (lf 3195173) (lf 16375513114) (lf 3195173) (lf 3195173))) (node (node (lf 12148088997) (lf 8043591150937750011934) (lf 12148088997) (lf 12148088997)) (node (lf 99135754527527676485877828) (lf 90170758299674) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1712289) (lf 9076599801972504543244) (lf 1712289) (lf 1712289)) (node (lf 3162451) (lf 7748542335944778924082) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1155085) (lf 9372026932528314974224) (lf 135253487173706) (lf 1155085)) (node (lf 64325255864371) (lf 9150539918246993887276) (lf 64325255864371) (lf 64325255864371)) (node (lf 7583965201) (lf 1157559258209747018) (lf 7583965201) (lf 7583965201)) (node (lf 66528440393833) (lf 945833994053369870) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1466515) (lf 9150395792063801491480) (lf 1466515) (lf 1466515)) (node (lf 8254873627) (lf 9372081006510169096264) (lf 8254873627) (lf 8254873627)) (node (lf 135804116066455) (lf 9224047651573859532808) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293443) (lf 135249997512726) (lf 3293443) (lf 3293443))) (node (node (lf 1270064576834289691) (lf 7527055294175667142684) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1548473) (lf 891801246301208588) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 134149546344456) (lf 16980353237) (lf 16980353237)) (node (lf 3457325) (lf 882795693897973796) (lf 3457325) (lf 3457325))) (node (node (lf 11342749833) (lf 7822320294045380313118) (lf 11342749833) (lf 11342749833)) (node (lf 50033081294923) (lf 134151224066074) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121032745) (lf 909804097522712588) (lf 8121032745) (lf 8121032745)) (node (lf 3473761) (lf 9224434984231558283314) (lf 3473761) (lf 3473761)))) (node (node (node (lf 112710479126669) (lf 6641539518842936737816) (lf 16778215528) (lf 112710479126669)) (node (lf 16443220149) (lf 9150485876150976970798) (lf 16443220149) (lf 16443220149)) (node (lf 119861130461395) (lf 141303619682408) (lf 119861130461395) (lf 119861130461395)) (node (lf 1702429936701104186) (lf 10066542614) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 116558702772370) (lf 8043618169236979400728) (lf 116558702772370) (lf 116558702772370)) (node (lf 4094074909) (lf 9298276022413756923988) (lf 4094074909) (lf 4094074909)) (node (lf 16711885015) (lf 90169080578056) (lf 16711885015) (lf 16711885015)) (node (lf 3244303) (lf 1062947375842476058) (lf 3244303) (lf 3244303))) (node (node (lf 34636696870927) (lf 8043681221830785957916) (lf 34636696870927) (lf 34636696870927)) (node (lf 1459212463857270853) (lf 141296773840910) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070927) (lf 7453160222693544607756) (lf 14967070927) (lf 14967070927)) (node (lf 3350935) (lf 9224281854147646013476) (lf 3350935) (lf 3350935))) (node (node (lf 59926403915789) (lf 9372080983420424912926) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 1062939682818326564) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057627309) (lf 135249326424076) (lf 132507057627309) (lf 132507057627309)) (node (lf 3252619) (lf 945863680867319876) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1543626759) (lf 3359103) (lf 945864780378947654) (lf 1543626759)) (node (lf 3288719377) (lf 8043681228427855724584) (lf 3288719377) (lf 3288719377)) (node (lf 8117504253868195217548) (lf 1157533969039278148) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104933028053) (lf 7453223274187839537166) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 96217938911371) (lf 7600815246673852039192) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651925142) (lf 9371873831031705026614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443416787) (lf 7453115184498247565320) (lf 16443416787) (lf 16443416787)) (node (lf 9445872513900345131196) (lf 107762206408726) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 100615985504407) (lf 9371909843336049639448) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228309023) (lf 1157502079175065608) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139091) (lf 7453376393276635529224) (lf 138003542139091) (lf 138003542139091)) (node (lf 3244315) (lf 13556596762) (lf 3244315) (lf 3244315))) (node (node (lf 1319069) (lf 8043537107742221467678) (lf 1319069) (lf 1319069)) (node (lf 13826064583) (lf 1157515274254319638) (lf 13826064583) (lf 13826064583)) (node (lf 1827033) (lf 738667311682322444) (lf 1827033) (lf 1827033)) (node (lf 3539273) (lf 882803390479368242) (lf 3539273) (lf 3539273)))) (node (node (node (lf 110511187435657) (lf 7526983229984559317008) (lf 9002956974950468698186) (lf 110511187435657)) (node (lf 1466419) (lf 9371765739143089799212) (lf 1466419) (lf 1466419)) (node (lf 8191291231262545068174) (lf 1062958374515998790) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523800631) (lf 107761669537806) (lf 8523800631) (lf 8523800631))) (node (node (lf 82209907429036952849072136) (lf 7600842268271616311320) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622745) (lf 9298239979323086733370) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415315) (lf 9002650693891923230728) (lf 135804250415315) (lf 135804250415315)) (node (lf 2105599) (lf 115458787917846) (lf 2105599) (lf 2105599))) (node (node (lf 12416393367) (lf 9297870667660967264284) (lf 12416393367) (lf 12416393367)) (node (lf 516145) (lf 1157560353292206088) (lf 516145) (lf 516145)) (node (lf 6241869853) (lf 115457848393736) (lf 6241869853) (lf 6241869853)) (node (lf 3326245) (lf 7231925407792333471780) (lf 3326245) (lf 3326245))) (node (node (lf 12215238824) (lf 7379535385880762466334) (lf 12215238824) (lf 12215238824)) (node (lf 119310502125765) (lf 107762944606234) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941669) (lf 882782499758440460) (lf 1941669) (lf 1941669)) (node (lf 3293523) (lf 9002920932959310135346) (lf 3293523) (lf 3293523)))) (node (node (node (lf 24740957888517) (lf 6346382606463792283672) (lf 1062964968028962898) (lf 24740957888517)) (node (lf 11363464596172608782372) (lf 9150666019036560490540) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027448465) (lf 14094180434) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445950812216) (lf 9076743918260092289038) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161436819) (lf 7600878297068635340824) (lf 14161436819) (lf 14161436819)) (node (lf 104466222637234) (lf 9371927886321861476428) (lf 104466222637234) (lf 104466222637234)) (node (lf 9076798002144061472918) (lf 909801896485797896) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3416479) (lf 909817289648668698) (lf 3416479) (lf 3416479))) (node (node (lf 10478020867438799962124) (lf 8043591149838238384156) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1515697) (lf 88520082128908) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 9224479997138087886856) (lf 16980353181) (lf 16980353181)) (node (lf 3457327) (lf 7748524313849688014884) (lf 3457327) (lf 3457327))) (node (node (lf 3959808045) (lf 9298059819944828796958) (lf 3959808045) (lf 3959808045)) (node (lf 181425459019851) (lf 141304022384666) (lf 181425459019851) (lf 181425459019851)) (node (lf 62129453998121) (lf 9224281840953506480140) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178861) (lf 7453376426261984362564) (lf 3178861) (lf 3178861)))) (node (node (node (lf 918820095555379338) (lf 7526983234382605828120) (lf 134156257230956) (lf 918820095555379338)) (node (lf 31339772796951) (lf 7379517383576880857140) (lf 31339772796951) (lf 31339772796951)) (node (lf 119861130453138) (lf 17248911468) (lf 119861130453138) (lf 119861130453138)) (node (lf 139105067032763) (lf 738672809240461334) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1237015) (lf 8043681219631762702360) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 9298239996915272777818) (lf 8389107741) (lf 8389107741)) (node (lf 14564368537) (lf 7453286321284087955464) (lf 14564368537) (lf 14564368537)) (node (lf 3408145) (lf 891820483057057818) (lf 3408145) (lf 3408145))) (node (node (lf 52228882882575) (lf 8043735265026314502172) (lf 52228882882575) (lf 52228882882575)) (node (lf 117111747322053) (lf 1157532865903755278) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587351) (lf 9224047653772882788364) (lf 17114587351) (lf 17114587351)) (node (lf 3473729) (lf 9076743930354720194596) (lf 3473729) (lf 3473729))) (node (node (lf 103915460010125) (lf 7896017203845363302440) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 1098968479837356068) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 6567716508253387145230) (lf 139104127393965) (lf 139104127393965)) (node (lf 3473785) (lf 1062957271447568452) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 1204363) (lf 3244411) (lf 134153572876356) (lf 1204363)) (node (lf 1062952877965025420) (lf 9150404808059149271080) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114912724082829) (lf 909824992068845618) (lf 114912724082829) (lf 114912724082829)) (node (lf 111225898279994892218925104) (lf 82472901722126) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 25840603766799) (lf 8855148807692109463576) (lf 137455463252086) (lf 25840603766799)) (node (lf 11437512784544570728470) (lf 8855355988668131672116) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 64327135158341) (lf 16375881844) (lf 64327135158341) (lf 64327135158341)) (node (lf 138555311210682) (lf 9224110709665224228886) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 30238650327047) (lf 7600977376260437671960) (lf 30238650327047) (lf 30238650327047)) (node (lf 12685058221) (lf 9298276037806919712880) (lf 12685058221) (lf 12685058221)) (node (lf 51133398278171) (lf 9002812823478508863496) (lf 51133398278171) (lf 51133398278171)) (node (lf 3211543) (lf 1107993268392067098) (lf 3211543) (lf 3211543))) (node (node (lf 855771900802154638) (lf 9371927859933582409756) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1630279) (lf 88520216346638) (lf 1630279) (lf 1630279)) (node (lf 778329) (lf 909804095509053452) (lf 778329) (lf 778329)) (node (lf 3227973) (lf 1107975676206317604) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13745036271621) (lf 6346364587667236257808) (lf 13288407110) (lf 13745036271621)) (node (lf 7583703081) (lf 9150512894450206359592) (lf 7583703081) (lf 7583703081)) (node (lf 43435743043599) (lf 1157554859760517188) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980549845) (lf 9002749776382260445198) (lf 16980549845) (lf 16980549845))) (node (node (lf 927837190414786698) (lf 9150341748868272947224) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825639465) (lf 7896107285733515526202) (lf 3825639465) (lf 3825639465)) (node (lf 1761367) (lf 9076428662987640897544) (lf 1761367) (lf 1761367)) (node (lf 115457138711704186634616894) (lf 9002902903167637831702) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 819742003801809042) (lf 6346391615862070296604) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819325111) (lf 882794046778015752) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855819) (lf 9002902895471056437256) (lf 138003407855819) (lf 138003407855819)) (node (lf 3391773) (lf 129749620686874) (lf 3391773) (lf 3391773))) (node (node (lf 29139809902597) (lf 8043555122140730982430) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933166964805) (lf 891795198249058326) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810641) (lf 7231925394598193938444) (lf 1810641) (lf 1810641)) (node (lf 3293515) (lf 7453376416366379712562) (lf 3293515) (lf 3293515)))) (node (node (node (lf 109962438246537) (lf 7379481334988652527632) (lf 1107996566927245386) (lf 109962438246537)) (node (lf 102816619602099) (lf 7527172396562072010796) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965263) (lf 1107994370789785670) (lf 7583965263) (lf 7583965263)) (node (lf 136905775308983) (lf 9002902898769591320590) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 114908697043081) (lf 9297942723055982067736) (lf 114908697043081) (lf 114908697043081)) (node (lf 1531963) (lf 8855355999663247949896) (lf 1531963) (lf 1531963)) (node (lf 122609976631447) (lf 7305586267904576503816) (lf 122609976631447) (lf 122609976631447)) (node (lf 3187075) (lf 1098960780235964438) (lf 3187075) (lf 3187075))) (node (node (lf 32437673631771) (lf 9371702679952213475356) (lf 32437673631771) (lf 32437673631771)) (node (lf 1056825) (lf 76974471200780) (lf 1056825) (lf 1056825)) (node (lf 6241755165) (lf 1098953083654569992) (lf 6241755165) (lf 6241755165)) (node (lf 3195179) (lf 8707664933691781955620) (lf 3195179) (lf 3195179))) (node (node (lf 1384489) (lf 8043618172535514284062) (lf 1384489) (lf 1384489)) (node (lf 119310502109321) (lf 141301337702426) (lf 119310502109321) (lf 119310502109321)) (node (lf 974953) (lf 7748524300655548481548) (lf 974953) (lf 974953)) (node (lf 3539285) (lf 9224317890641246437426) (lf 3539285) (lf 3539285)))) (node (node (node (lf 86321394720907) (lf 7379400274593406222360) (lf 135254024044626) (lf 86321394720907)) (node (lf 103915996995749) (lf 7379508373079091216430) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728595) (lf 1126015366369067090) (lf 1728595) (lf 1728595)) (node (lf 1153058410315055288) (lf 129751902421006) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14295474323) (lf 9297978751853001097240) (lf 14295474323) (lf 14295474323)) (node (lf 137451705688242) (lf 9372062994310682837068) (lf 137451705688242) (lf 137451705688242)) (node (lf 8120901717) (lf 1098953083653931016) (lf 8120901717) (lf 8120901717)) (node (lf 3383707) (lf 1098968476816801818) (lf 3383707) (lf 3383707))) (node (node (lf 12684861581) (lf 7527109337371195686940) (lf 12684861581) (lf 12684861581)) (node (lf 2105505) (lf 17248124940) (lf 2105505) (lf 2105505)) (node (lf 6376087583) (lf 7748272099076415275020) (lf 6376087583) (lf 6376087583)) (node (lf 3309875) (lf 9076689887159191650340) (lf 3309875) (lf 3309875))) (node (node (lf 1417261) (lf 8855392005370522796062) (lf 1417261) (lf 1417261)) (node (lf 119860593524939) (lf 891802896977936420) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129722466349) (lf 1062926485121990668) (lf 62129722466349) (lf 62129722466349)) (node (lf 3441009) (lf 9224263857341322543172) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 4630585349) (lf 3375485) (lf 7748542346939895201862) (lf 4630585349)) (node (lf 1360121175547961358) (lf 8043618178033072422952) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 121509793849485) (lf 1157554858552557618) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727597867093) (lf 78072305106958) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9961593097067841052678) (lf 6346436649659320827928) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 16577405111) (lf 9372080995515052818484) (lf 16577405111) (lf 16577405111)) (node (lf 12544308438262509879364) (lf 16778535034) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727732084797) (lf 7748434234160559046678) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10256632915856673923078) (lf 8043708241229526974488) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16980091053) (lf 88520082333708) (lf 16980091053) (lf 16980091053)) (node (lf 67626341195803) (lf 7453367386077380771848) (lf 67626341195803) (lf 67626341195803)) (node (lf 3375385) (lf 108858631045146) (lf 3375385) (lf 3375385))) (node (node (lf 8191210140627843072142) (lf 6346436652957855711262) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4899528711) (lf 10805690382) (lf 4899528711) (lf 4899528711)) (node (lf 1056861) (lf 9395453964) (lf 1056861) (lf 1056861)) (node (lf 3211591) (lf 135250937036836) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40133852274697) (lf 6862891436130552741904) (lf 134153707094086) (lf 40133852274697)) (node (lf 11879702673) (lf 9150548923247225389096) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300559) (lf 1098986072023400516) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023543) (lf 7748434229762512535566) (lf 2023543) (lf 2023543))) (node (node (lf 26939175854093) (lf 6862963498122637312024) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639529) (lf 8043708259921224646714) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003847) (lf 6567680476157833232392) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153061709118423230) (lf 8707773012386257649686) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 963870386419851410) (lf 7526983236581629083676) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819292335) (lf 909815644542287880) (lf 12819292335) (lf 12819292335)) (node (lf 1126021967399051466) (lf 8707773004689676255240) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3359007) (lf 15838576666) (lf 3359007) (lf 3359007))) (node (node (lf 1315079681447600132) (lf 8043564129339985739806) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 44535120437257) (lf 10805755926) (lf 44535120437257) (lf 44535120437257)) (node (lf 2105561) (lf 801717706465624076) (lf 2105561) (lf 2105561)) (node (lf 3490125) (lf 108863597101106) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13624254603) (lf 7600959357463881646096) (lf 9076861044835752968266) (lf 13624254603)) (node (lf 102266796662930) (lf 9150503889449974857772) (lf 102266796662930) (lf 102266796662930)) (node (lf 5436448785) (lf 13557309514) (lf 5436448785) (lf 5436448785)) (node (lf 136356019486902) (lf 111060204470286) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 7674638256168252850312) (lf 7600869289869380583448) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3959840795) (lf 9150548940839411433544) (lf 3959840795) (lf 3959840795)) (node (lf 135804653068487) (lf 82472499068936) (lf 135804653068487) (lf 135804653068487)) (node (lf 3252619) (lf 9003074039953478221846) (lf 3252619) (lf 3252619))) (node (node (lf 1270046982769180699) (lf 9297933718055750565916) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1564849) (lf 801729253753634828) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 9003074032256896827400) (lf 16980353243) (lf 16980353243)) (node (lf 3326251) (lf 7305793448880598712356) (lf 3326251) (lf 3326251))) (node (node (lf 89464347826477860678565896) (lf 9371783745845017919518) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 972891882211819656) (lf 141303082745882) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7584161865) (lf 9002902897670079692812) (lf 7584161865) (lf 7584161865)) (node (lf 3375457) (lf 129754318340146) (lf 3375457) (lf 3375457)))) (node (node (node (lf 112710479093899) (lf 6198817661073102192664) (lf 1126029657402867816) (lf 112710479093899)) (node (lf 16443154611) (lf 7822320302841473335342) (lf 16443154611) (lf 16443154611)) (node (lf 185823505580115) (lf 1319016) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827377979451) (lf 137448483930126) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14295670937) (lf 7600896311467144855576) (lf 14295670937) (lf 14295670937)) (node (lf 4094124061) (lf 9150666041026793046100) (lf 4094124061) (lf 4094124061)) (node (lf 8120901657) (lf 7305649318299359805448) (lf 8120901657) (lf 8120901657)) (node (lf 3244301) (lf 891810587452260378) (lf 3244301) (lf 3244301))) (node (node (lf 17044242358287) (lf 9150422815860589019164) (lf 17044242358287) (lf 17044242358287)) (node (lf 42336097181701) (lf 1125988426924900364) (lf 42336097181701) (lf 42336097181701)) (node (lf 6375989279) (lf 9076437672385918910476) (lf 6375989279) (lf 6375989279)) (node (lf 3359031) (lf 111061680865316) (lf 3359031) (lf 3359031))) (node (node (lf 3020201997) (lf 9298140884738121613342) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 1157540563961659428) (lf 1679437) (lf 1679437)) (node (lf 16980517101) (lf 129751768203276) (lf 16980517101) (lf 16980517101)) (node (lf 3539313) (lf 111063828348996) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1006706695) (lf 3473789) (lf 9002920943954426413126) (lf 1006706695)) (node (lf 1450033) (lf 7600959370658021179432) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 1157560356110778418) (lf 130305886822541) (lf 130305886822541)) (node (lf 1675407239156768820) (lf 1107963581577773070) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 113809185431691) (lf 6862945483724127797272) (lf 113809185431691) (lf 113809185431691)) (node (lf 12819292311) (lf 9150485880549023481910) (lf 12819292311) (lf 12819292311)) (node (lf 134705007206611) (lf 6567671468958578475016) (lf 134705007206611) (lf 134705007206611)) (node (lf 114852675792889672121417788) (lf 7305793441184017317910) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 87421443301523) (lf 7896161310237346398232) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228341807) (lf 141303619682337) (lf 4228341807) (lf 4228341807)) (node (lf 67626072629275) (lf 107761266884616) (lf 67626072629275) (lf 67626072629275)) (node (lf 3490073) (lf 1126008766681628698) (lf 3490073) (lf 3490073))) (node (node (lf 270361) (lf 7379454321087469649950) (lf 270361) (lf 270361)) (node (lf 12027664488512367419398) (lf 1157560353694859278) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1056849) (lf 7231862344203410636812) (lf 1056849) (lf 1056849)) (node (lf 3424585) (lf 7305793456577180106802) (lf 3424585) (lf 3424585)))) (node (node (node (lf 79791760605864921497911300) (lf 6346391609265000529936) (lf 945866979402203210) (lf 79791760605864921497911300)) (node (lf 16174686381) (lf 9372080988917983051816) (lf 16174686381) (lf 16174686381)) (node (lf 122609439694991) (lf 108862456528966) (lf 122609439694991) (lf 122609439694991)) (node (lf 8121147479) (lf 9076599803072016171022) (lf 8121147479) (lf 8121147479))) (node (node (lf 44531361882121) (lf 6862972505321892069400) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416639129) (lf 9150566947541339553850) (lf 12416639129) (lf 12416639129)) (node (lf 65426780905495) (lf 639585920856735752) (lf 65426780905495) (lf 65426780905495)) (node (lf 1056893) (lf 9224281846451064619030) (lf 1056893) (lf 1056893))) (node (node (lf 84628054252200188107210760) (lf 8043492070646436053020) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325167) (lf 10805641224) (lf 17114325167) (lf 17114325167)) (node (lf 6241869909) (lf 9224281838754483224584) (lf 6241869909) (lf 6241869909)) (node (lf 3227941) (lf 16509747226) (lf 3227941) (lf 3227941))) (node (node (lf 12148121765) (lf 6863008537417445982238) (lf 12148121765) (lf 12148121765)) (node (lf 99135754527527676485877768) (lf 141298250317850) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9445732885817342951584) (lf 9224173754562449391628) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3195219) (lf 909824988243640370) (lf 3195219) (lf 3195219)))) (node (node (node (lf 24740957921293) (lf 9372080975723843518480) (lf 137452510462026) (lf 24740957921293)) (node (lf 33538661834789) (lf 9371900847131911159852) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448525) (lf 115459526295634) (lf 14027448525) (lf 14027448525)) (node (lf 66528440393817) (lf 8707809036785230168078) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1728659) (lf 6863008534118911098904) (lf 1728659) (lf 1728659)) (node (lf 94905178124558541550665754) (lf 9371900864724097204300) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002144061571270) (lf 801715503818293256) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3318163) (lf 137449020801046) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 7600842270470639566876) (lf 1286173) (lf 1286173)) (node (lf 1548465) (lf 909815644810723340) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 135249057988616) (lf 14832803997) (lf 14832803997)) (node (lf 3506477) (lf 107763145932836) (lf 3506477) (lf 3506477))) (node (node (lf 11879653513) (lf 7896107270340352737310) (lf 11879653513) (lf 11879653513)) (node (lf 1486237360290627659) (lf 141303619682330) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 7047028777) (lf 8707773006888699510796) (lf 7047028777) (lf 7047028777)) (node (lf 3490145) (lf 134152364916786) (lf 3490145) (lf 3490145)))) (node (node (node (lf 112711552868493) (lf 6715326495137909162008) (lf 1108019656671527016) (lf 112711552868493)) (node (lf 16443154597) (lf 9371864819434403758126) (lf 16443154597) (lf 16443154597)) (node (lf 981902380739747986) (lf 141303753916520) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1702428837122097210) (lf 7231862349700968775702) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 116560313385106) (lf 9150422813661565763608) (lf 116560313385106) (lf 116560313385106)) (node (lf 8389107765) (lf 9372081013107238862932) (lf 8389107765) (lf 8389107765)) (node (lf 14564384921) (lf 9076536749378697986056) (lf 14564384921) (lf 14564384921)) (node (lf 3293455) (lf 11945787418) (lf 3293455) (lf 3293455))) (node (node (lf 52228882915343) (lf 9371846795140289593372) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459208065542299652) (lf 738678859104550926) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 17114587355) (lf 7748308127873434304524) (lf 17114587355) (lf 17114587355)) (node (lf 3375425) (lf 945846088681275428) (lf 3375425) (lf 3375425))) (node (node (lf 90673421238059478307602444) (lf 6715425583125804515368) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551710733) (lf 1157554857613033508) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980484301) (lf 137448349712396) (lf 16980484301) (lf 16980484301)) (node (lf 3408249) (lf 8707809066472044118084) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 4764852231) (lf 3383707) (lf 115462009143366) (lf 4764852231)) (node (lf 3288703017) (lf 9150485872852442087464) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898132620) (lf 909834887673495620) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104933028021) (lf 7748371179367729233934) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 113810124955787) (lf 7822176175558769311768) (lf 113810124955787) (lf 113810124955787)) (node (lf 1515577) (lf 9371900852629469298742) (lf 1515577) (lf 1515577)) (node (lf 14564368581) (lf 7748263089678137262088) (lf 14564368581) (lf 14564368581)) (node (lf 9445872513900345000124) (lf 9076680872263355498518) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118208171548823) (lf 9372026936926361485336) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341879) (lf 725157614459142152) (lf 8523341879) (lf 8523341879)) (node (lf 138003542139083) (lf 7748524298456525225992) (lf 138003542139083) (lf 138003542139083)) (node (lf 3277083) (lf 1098989367538040858) (lf 3277083) (lf 3277083))) (node (node (lf 1319065) (lf 9150341752166807830558) (lf 1319065) (lf 1319065)) (node (lf 14362935495) (lf 801729254424723478) (lf 14362935495) (lf 14362935495)) (node (lf 1827025) (lf 8707601870102859120652) (lf 1827025) (lf 1827025)) (node (lf 3162443) (lf 8707746006181656166450) (lf 3162443) (lf 3162443)))) (node (node (node (lf 110512261177481) (lf 8043492064049366286352) (lf 9224317903835385970762) (lf 110512261177481)) (node (lf 32439284441139) (lf 7527109346167288709164) (lf 32439284441139) (lf 32439284441139)) (node (lf 999913480378728590) (lf 1062958372368515142) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69826975031351) (lf 7748524301755060109326) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 82209907429036952849055752) (lf 7822203197156533583896) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622837) (lf 9372026955618059157562) (lf 16711622837) (lf 16711622837)) (node (lf 119311441748119) (lf 9076437670186895654920) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105597) (lf 9002956946363166375958) (lf 2105597) (lf 2105597))) (node (node (lf 14563877015) (lf 9371657643955939688476) (lf 14563877015) (lf 14563877015)) (node (lf 499769) (lf 1125988426656464904) (lf 499769) (lf 499769)) (node (lf 6241820749) (lf 9002956938666584981512) (lf 6241820749) (lf 6241820749)) (node (lf 3408169) (lf 7305712384087305895972) (lf 3408169) (lf 3408169))) (node (node (lf 12215238824) (lf 7527109338470707314718) (lf 12215238824) (lf 12215238824)) (node (lf 110514274869385) (lf 141300398063642) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007237) (lf 107761535320076) (lf 2007237) (lf 2007237)) (node (lf 3342675) (lf 9224281861844227407922) (lf 3342675) (lf 3342675)))) (node (node (node (lf 42334217805837) (lf 6420169582758764707864) (lf 14093713490) (lf 42334217805837)) (node (lf 11363716799950966136882) (lf 9372026947921477763116) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027432137) (lf 17248698450) (lf 14027432137) (lf 14027432137)) (node (lf 113643749955258445145505848) (lf 1062927584633618446) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537345171) (lf 7822239225953552613400) (lf 10537345171) (lf 10537345171)) (node (lf 1126004373065261234) (lf 9150666036628746534988) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1777753) (lf 945830694041632776) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 945846087204503578) (lf 3449251) (lf 3449251))) (node (node (lf 10478164982626875817996) (lf 6863008536317934354460) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1515681) (lf 141296640262156) (lf 1515681) (lf 1515681)) (node (lf 1826911) (lf 6051171644292049518604) (lf 1826911) (lf 1826911)) (node (lf 3162419) (lf 891802893152731172) (lf 3162419) (lf 3162419))) (node (node (lf 163831125229612) (lf 7600977379558972555294) (lf 163831125229612) (lf 163831125229612)) (node (lf 120410416455883) (lf 801730904430362660) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500509225) (lf 945832894541742092) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244397) (lf 891820485338775620) (lf 3244397) (lf 3244397)))) (node (node (node (lf 918828891648401546) (lf 7600770210677578252312) (lf 135255768875116) (lf 918828891648401546)) (node (lf 65424633258007) (lf 9371765743541136310324) (lf 65424633258007) (lf 65424633258007)) (node (lf 1744981) (lf 1157559260491448428) (lf 1744981) (lf 1744981)) (node (lf 140204578660539) (lf 8707601875600417259542) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 17044108140551) (lf 8855337958876459368472) (lf 17044108140551) (lf 17044108140551)) (node (lf 12685107381) (lf 9372026973210245202010) (lf 12685107381) (lf 12685107381)) (node (lf 16711885001) (lf 7748434226463977652232) (lf 16711885001) (lf 16711885001)) (node (lf 3440913) (lf 909834881834975258) (lf 3440913) (lf 3440913))) (node (node (lf 52231030431767) (lf 8043744272225569259548) (lf 52231030431767) (lf 52231030431767)) (node (lf 13758963909) (lf 891801246435426318) (lf 13758963909) (lf 13758963909)) (node (lf 14967038111) (lf 738667307118837772) (lf 14967038111) (lf 14967038111)) (node (lf 3506497) (lf 9224317882944665042980) (lf 3506497) (lf 3506497))) (node (node (lf 130303739076749) (lf 7379517376979811090472) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 1107975679092113444) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135039063399170220) (lf 7231799294908138962958) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3506553) (lf 13154189380) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 1196170) (lf 3277179) (lf 135253084520516) (lf 1196170)) (node (lf 8707709976289488437388) (lf 9371765736944066543656) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849541) (lf 945853789087875122) (lf 121509793849541) (lf 121509793849541)) (node (lf 140753663295664) (lf 9076473702282449567758) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 43432789811215) (lf 9150296712871999160344) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639155) (lf 9371864822732938641460) (lf 12416639155) (lf 12416639155)) (node (lf 64327672045637) (lf 17248977012) (lf 64327672045637) (lf 64327672045637)) (node (lf 139654822838458) (lf 7231925400095752077334) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 47830836371463) (lf 9371864807339775852568) (lf 47830836371463) (lf 47830836371463)) (node (lf 12685058205) (lf 9372063014101892137072) (lf 12685058205) (lf 12685058205)) (node (lf 67626206978075) (lf 9076599799773481287688) (lf 67626206978075) (lf 67626206978075)) (node (lf 3227927) (lf 1126007667169984538) (lf 3227927) (lf 3227927))) (node (node (lf 999887088878010510) (lf 9372026939125384740892) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 5302198343) (lf 141296774479886) (lf 5302198343) (lf 5302198343)) (node (lf 778321) (lf 945832893064888332) (lf 778321) (lf 778321)) (node (lf 3260741) (lf 1125990074984235044) (lf 3260741) (lf 3260741)))) (node (node (node (lf 22541129293829) (lf 7526956208386795044880) (lf 1098987168515031110) (lf 22541129293829)) (node (lf 7583703057) (lf 7896161319033439420456) (lf 7583703057) (lf 7583703057)) (node (lf 52232104501263) (lf 13153894433) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980549813) (lf 7231925395697705566222) (lf 16980549813) (lf 16980549813))) (node (node (lf 927837191354318991) (lf 9297915701458217795608) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825639449) (lf 8043681238323460374586) (lf 3825639449) (lf 3825639449)) (node (lf 48934106587159) (lf 9224002615577585745928) (lf 48934106587159) (lf 48934106587159)) (node (lf 14093889002893577273406) (lf 9224263832052555104278) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 963857191877664914) (lf 6641539521041959993372) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819325103) (lf 1157532865501102088) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675210) (lf 9076689871766028861448) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440925) (lf 851994) (lf 3440925) (lf 3440925))) (node (node (lf 1315079681447624741) (lf 9371720695450234617886) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57729259987013) (lf 909815645481811990) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105565) (lf 7305712370893166362636) (lf 2105565) (lf 2105565)) (node (lf 3342667) (lf 7748524321546269409330) (lf 3342667) (lf 3342667)))) (node (node (node (lf 109962438312073) (lf 7527055287578597376016) (lf 1126010965705162826) (lf 109962438312073)) (node (lf 837769598330101906) (lf 8855337969871575646252) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 5436465169) (lf 945866983227408458) (lf 5436465169) (lf 5436465169)) (node (lf 140204310192311) (lf 9076689875064563744782) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 6493974569610265067656) (lf 9371729699350954491928) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 67624059232283) (lf 9298077857433082495048) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804116164807) (lf 7453160220494521352200) (lf 135804116164807) (lf 135804116164807)) (node (lf 3195139) (lf 1107967979624923158) (lf 3195139) (lf 3195139))) (node (node (lf 50029859676187) (lf 6862963500321660567580) (lf 50029859676187) (lf 50029859676187)) (node (lf 96718788214909369626001440) (lf 141296639623180) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 1107960283043528712) (lf 8389369885) (lf 8389369885)) (node (lf 3244331) (lf 97867541135396) (lf 3244331) (lf 3244331))) (node (node (lf 57727112224777) (lf 8855274911780210950174) (lf 57727112224777) (lf 57727112224777)) (node (lf 972891882211819716) (lf 10805379098) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 860231) (lf 891789699013197836) (lf 860231) (lf 860231)) (node (lf 3359063) (lf 1062947375842918450) (lf 3359063) (lf 3359063)))) (node (node (node (lf 95117487743115) (lf 7526974227183351070744) (lf 137453047332946) (lf 95117487743115)) (node (lf 12685058227) (lf 8043618181331607306286) (lf 12685058227) (lf 12685058227)) (node (lf 50033618231379) (lf 129753177489512) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153058410180837560) (lf 9003074035555431710734) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14295670931) (lf 9371765728147973521432) (lf 14295670931) (lf 14295670931)) (node (lf 1548349) (lf 9372081008709192351820) (lf 1548349) (lf 1548349)) (node (lf 5973385241) (lf 1107960283042889736) (lf 5973385241) (lf 5973385241)) (node (lf 3178761) (lf 1107975676205760538) (lf 3178761) (lf 3178761))) (node (node (lf 14832345229) (lf 7822257242551085383708) (lf 14832345229) (lf 14832345229)) (node (lf 9445588753034933305504) (lf 1098966829160628236) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604055) (lf 8707502790911056789516) (lf 8523604055) (lf 8523604055)) (node (lf 3326259) (lf 7748542328248197529636) (lf 3326259) (lf 3326259))) (node (node (lf 3288703013) (lf 8043744273325080887326) (lf 3288703013) (lf 3288703013)) (node (lf 113263389532298) (lf 909817295487451172) (lf 113263389532298) (lf 113263389532298)) (node (lf 68726792233005) (lf 9396092940) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457393) (lf 7748542345840383574084) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 2483134469) (lf 3391869) (lf 909835983359918150) (lf 2483134469)) (node (lf 11879702671) (lf 9297996775047603634216) (lf 11879702671) (lf 11879702671)) (node (lf 130305886871693) (lf 11946696754) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727597867061) (lf 1062927584632979470) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9961593105863934074886) (lf 6420223625954293252120) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12819292339) (lf 7379535399074901999670) (lf 12819292339) (lf 12819292339)) (node (lf 12544308438262711230532) (lf 17249026170) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 114852675792889672658419804) (lf 801723204023762966) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10256777031044749778950) (lf 9150512885654113337368) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16980091037) (lf 10805583898) (lf 16980091037) (lf 16980091037)) (node (lf 67626072694859) (lf 7748515291257270468616) (lf 67626072694859) (lf 67626072694859)) (node (lf 3408153) (lf 1062958370958917658) (lf 3408153) (lf 3408153))) (node (node (lf 1318945) (lf 6641584558137745408030) (lf 1318945) (lf 1318945)) (node (lf 5839118407) (lf 17248141326) (lf 5839118407) (lf 5839118407)) (node (lf 729169) (lf 1098955282677186572) (lf 729169) (lf 729169)) (node (lf 3227975) (lf 137449960325156) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40134926016521) (lf 7600761199080276983824) (lf 135253218738246) (lf 40134926016521)) (node (lf 16174686383) (lf 9298140890235679752232) (lf 16174686383) (lf 16174686383)) (node (lf 114912858267791) (lf 1157559257807093828) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523817079) (lf 801718805977251854) (lf 8523817079) (lf 8523817079))) (node (node (lf 44531361898509) (lf 7527046284777389129752) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639513) (lf 8043735281518988918842) (lf 8120639513) (lf 8120639513)) (node (lf 47834326425623) (lf 7231763262812585050120) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153061708849987774) (lf 111060741341206) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1253401) (lf 7600770212876601507868) (lf 1253401) (lf 1253401)) (node (lf 12819292319) (lf 88519813693448) (lf 12819292319) (lf 12819292319)) (node (lf 1126020867820241098) (lf 111059801817096) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3408159) (lf 1099008059235991578) (lf 3408159) (lf 3408159))) (node (node (lf 99517413531813) (lf 6862999530218191224862) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166948361) (lf 1157559254720086038) (lf 48933166948361) (lf 48933166948361)) (node (lf 1777825) (lf 8707664920497642422284) (lf 1777825) (lf 1777825)) (node (lf 3539277) (lf 9002902918560800620594) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13624270987) (lf 7600977371862391160848) (lf 9224434997425697816650) (lf 13624270987)) (node (lf 1482805) (lf 9371864818334892130348) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 17248632906) (lf 7583965257) (lf 7583965257)) (node (lf 1144050661371592886) (lf 9002920913168100835342) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 7674638256168252833928) (lf 7896017195049270280216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8254873651) (lf 9371909869724328706120) (lf 8254873651) (lf 8254873651)) (node (lf 122609976533143) (lf 9002686722688942260232) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260675) (lf 9224434968838395494422) (lf 3260675) (lf 3260675))) (node (node (lf 1270064574955225115) (lf 9371720694350722990108) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1564833) (lf 1157522970164740108) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 9076861008551869251592) (lf 14832853149) (lf 14832853149)) (node (lf 3391789) (lf 7453367401470543560740) (lf 3391789) (lf 3391789))) (node (node (lf 11879653541) (lf 7527172388865490616350) (lf 11879653541) (lf 11879653541)) (node (lf 972891882211803272) (lf 1318938) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7584161833) (lf 9224263826554996965388) (lf 7584161833) (lf 7584161833)) (node (lf 3408225) (lf 9003074055346641010738) (lf 3408225) (lf 3408225)))) (node (node (node (lf 112711552835723) (lf 6346391613663047041048) (lf 16375513192) (lf 112711552835723)) (node (lf 12416622757) (lf 7896107279136445759534) (lf 12416622757) (lf 12416622757)) (node (lf 185823505596499) (lf 1056872) (lf 185823505596499) (lf 185823505596499)) (node (lf 68727731871803) (lf 9076897040647423164430) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14295670941) (lf 7822257240352062128152) (lf 14295670941) (lf 14295670941)) (node (lf 8389107771) (lf 9298239993616737894484) (lf 8389107771) (lf 8389107771)) (node (lf 14564384981) (lf 7453223270889304653832) (lf 14564384981) (lf 14564384981)) (node (lf 3293453) (lf 909824986230177818) (lf 3293453) (lf 3293453))) (node (node (lf 34636696870935) (lf 9297996768450533867548) (lf 34636696870935) (lf 34636696870935)) (node (lf 46734143692805) (lf 1157507577135939598) (lf 46734143692805) (lf 46734143692805)) (node (lf 8523603999) (lf 6567716507153875517452) (lf 8523603999) (lf 8523603999)) (node (lf 3522871) (lf 9002920925262728740900) (lf 3522871) (lf 3522871))) (node (node (lf 7315234853) (lf 9371927861033094037534) (lf 7315234853) (lf 7315234853)) (node (lf 51132458688581) (lf 90170758856740) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104396091597) (lf 9003074034455920082956) (lf 139104396091597) (lf 139104396091597)) (node (lf 3178869) (lf 9076707919149887209540) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1543577607) (lf 3506557) (lf 9076707920249398837318) (lf 1543577607)) (node (lf 3288719405) (lf 7822320299542938452008) (lf 3288719405) (lf 3288719405)) (node (lf 130306960629901) (lf 1125997774183022642) (lf 130306960629901) (lf 130306960629901)) (node (lf 1675405039931916340) (lf 7231862345302922264590) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 96217938927759) (lf 7379454317788934766616) (lf 96217938927759) (lf 96217938927759)) (node (lf 16577454263) (lf 9371846809433940754486) (lf 16577454263) (lf 16577454263)) (node (lf 14832804051) (lf 7231754255613330292744) (lf 14832804051) (lf 14832804051)) (node (lf 114852675792886373586534460) (lf 882787997316579350) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 100615582834835) (lf 8043744270026546003992) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228341791) (lf 137449759055994) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357961290) (lf 9002893888271801679880) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522841) (lf 111057654333466) (lf 3522841) (lf 3522841))) (node (node (lf 270353) (lf 7527028273677414498334) (lf 270353) (lf 270353)) (node (lf 118211393167559) (lf 1125988427059118094) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194915959185433296928) (lf 7305649320498383061004) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457353) (lf 7453367409167124955186) (lf 3457353) (lf 3457353)))) (node (node (node (lf 79791760605869319544422404) (lf 6862900443329807499280) (lf 8707809069770579001418) (lf 79791760605869319544422404)) (node (lf 11879653521) (lf 7527055302971760164908) (lf 11879653521) (lf 11879653521)) (node (lf 122609439662223) (lf 141300532576326) (lf 122609439662223) (lf 122609439662223)) (node (lf 66528440148023) (lf 7305793436785970806798) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 44533509398537) (lf 7379481339386699038744) (lf 44533509398537) (lf 44533509398537)) (node (lf 16711622839) (lf 9298140900131284402234) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038939215052822) (lf 8707502788712033533960) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1056889) (lf 945838392099880982) (lf 1056889) (lf 1056889))) (node (node (lf 10330573028833030774792) (lf 8855148809891132719132) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 9371806279240076607646) (lf 17248092168) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241869901) (lf 945830695518486536) (lf 6241869901) (lf 6241869901)) (node (lf 3260709) (lf 16778215450) (lf 3260709) (lf 3260709))) (node (node (lf 98967590600869) (lf 8043600158137004769310) (lf 98967590600869) (lf 98967590600869)) (node (lf 99135754527527676485861384) (lf 97867339808794) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2007277) (lf 7305793435686459179020) (lf 2007277) (lf 2007277)) (node (lf 3227987) (lf 8707773027779420438578) (lf 3227987) (lf 3227987)))) (node (node (node (lf 42333143965709) (lf 5829873772398985314328) (lf 9224471026222716846154) (lf 42333143965709)) (node (lf 64324987412517) (lf 9298140892434703007788) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448521) (lf 141301337882706) (lf 14027448521) (lf 14027448521)) (node (lf 66528440393785) (lf 115458251046926) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12013723795) (lf 7379517368183718068248) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393267) (lf 8855419052257054507084) (lf 138001394393267) (lf 138001394393267)) (node (lf 8191327264458147414166) (lf 882780298318921736) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326211) (lf 882795691481792538) (lf 3326211) (lf 3326211))) (node (node (lf 33537051025421) (lf 8043564128240474112028) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548449) (lf 945844441829752844) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 137448081276936) (lf 16980353229) (lf 16980353229)) (node (lf 3408175) (lf 9076680879959936892964) (lf 3408175) (lf 3408175))) (node (node (lf 12416524425) (lf 8043681222930297585694) (lf 12416524425) (lf 12416524425)) (node (lf 181424653697099) (lf 141303753916442) (lf 181424653697099) (lf 181424653697099)) (node (lf 66528037642313) (lf 111060070252556) (lf 66528037642313) (lf 66528037642313)) (node (lf 3514795) (lf 135251876560946) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112711552966797) (lf 6862900447727854010392) (lf 1126034055449444456) (lf 112711552966797)) (node (lf 9002857885867424759972) (lf 9372026949020989390894) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117661972979858) (lf 137449758998632) (lf 117661972979858) (lf 117661972979858)) (node (lf 1702429936633724986) (lf 7453223278585886048278) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 116560313417874) (lf 9297996766251510611992) (lf 116560313417874) (lf 116560313417874)) (node (lf 4094009373) (lf 9372026971011221946454) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 7231925392399170682888) (lf 14564368585) (lf 14564368585)) (node (lf 3326223) (lf 1098976173398310938) (lf 3326223) (lf 3326223))) (node (node (lf 52231030431771) (lf 8043699236229295472668) (lf 52231030431771) (lf 52231030431771)) (node (lf 1459212463588810756) (lf 801729253887852558) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14967070879) (lf 82472767504396) (lf 14967070879) (lf 14967070879)) (node (lf 3408193) (lf 8707809048879858073636) (lf 3408193) (lf 3408193))) (node (node (lf 97318390243469) (lf 7379508369780556333096) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 11007172644) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484269) (lf 9224479999337111142412) (lf 16980484269) (lf 16980484269)) (node (lf 3424633) (lf 115461874925636) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 4764917767) (lf 3408255) (lf 9076743949046417866822) (lf 4764917767)) (node (lf 3288702993) (lf 9298059825442386935848) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898083468) (lf 107762944901188) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712114389) (lf 738668411193950222) (lf 16712114389) (lf 16712114389))) (node (node (lf 113811198697611) (lf 7895963151853741735960) (lf 113811198697611) (lf 113811198697611)) (node (lf 3825655861) (lf 9372026953419035902006) (lf 3825655861) (lf 3825655861)) (node (lf 14832804037) (lf 630578721601978376) (lf 14832804037) (lf 14832804037)) (node (lf 9445872513899808129212) (lf 7453376400973216923670) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118209782161559) (lf 9372062965723380514840) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243487) (lf 88519813054472) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066955) (lf 891787499989942280) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 115455700910106) (lf 3293467) (lf 3293467))) (node (node (lf 1319057) (lf 6862963501421172195358) (lf 1319057) (lf 1319057)) (node (lf 14362984647) (lf 1157522970835828758) (lf 14362984647) (lf 14362984647)) (node (lf 2105567) (lf 90169349013516) (lf 2105567) (lf 2105567)) (node (lf 3195211) (lf 107764085456946) (lf 3195211) (lf 3195211)))) (node (node (node (lf 110512261243017) (lf 6420241635954756255760) (lf 1062960569982451786) (lf 110512261243017)) (node (lf 168228903354419) (lf 8043618180232095678508) (lf 168228903354419) (lf 168228903354419)) (node (lf 999913480378695822) (lf 1157554859894734918) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 7986667575) (lf 891790798524825614) (lf 7986667575) (lf 7986667575))) (node (node (lf 79724190736521) (lf 7895990173451506008088) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416524441) (lf 9298276008120105762874) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415303) (lf 6051207670890045292552) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105593) (lf 9076743922658138800150) (lf 2105593) (lf 2105593))) (node (node (lf 12416393353) (lf 6862945485923151052828) (lf 12416393353) (lf 12416393353)) (node (lf 499761) (lf 725157614727577612) (lf 499761) (lf 499761)) (node (lf 8389369941) (lf 9076743914961557405704) (lf 8389369941) (lf 8389369941)) (node (lf 3457321) (lf 7453286336677250744356) (lf 3457321) (lf 3457321))) (node (node (lf 1425576) (lf 7600896314765679738910) (lf 1425576) (lf 1425576)) (node (lf 114912455614601) (lf 108862456250394) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007205) (lf 9002893890470824935436) (lf 2007205) (lf 2007205)) (node (lf 3391829) (lf 945853785262669874) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9887652997286160605188) (lf 6641530511643681980440) (lf 1098993765584797778) (lf 9887652997286160605188)) (node (lf 11363716799950966136868) (lf 9298276000423524368428) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027432081) (lf 1157559258746617938) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955257345633878072) (lf 9530310670) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12147957907) (lf 7896026202248525037592) (lf 12147957907) (lf 12147957907)) (node (lf 1126004373065261234) (lf 9298239989218691383372) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973401685) (lf 74773770223624) (lf 5973401685) (lf 5973401685)) (node (lf 3482023) (lf 90166933094426) (lf 3482023) (lf 3482023))) (node (node (lf 10478164998020239958042) (lf 8043600157037493141532) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105529) (lf 1062938032141598732) (lf 2105529) (lf 2105529)) (node (lf 6376087639) (lf 6567680478356856487948) (lf 6376087639) (lf 6376087639)) (node (lf 3195187) (lf 8707755005684329529380) (lf 3195187) (lf 3195187))) (node (node (lf 19998818348) (lf 8043699237328807100446) (lf 19998818348) (lf 19998818348)) (node (lf 113813212455051) (lf 1157522971775352868) (lf 113813212455051) (lf 113813212455051)) (node (lf 1941613) (lf 8707809035685718540300) (lf 1941613) (lf 1941613)) (node (lf 3342701) (lf 8707755023276515573828) (lf 3342701) (lf 3342701)))) (node (node (node (lf 918828892453707914) (lf 7822131139562495524888) (lf 9224480052113669275756) (lf 918828892453707914)) (node (lf 65425170161687) (lf 8043618184630142189620) (lf 65425170161687) (lf 65425170161687)) (node (lf 48933972369477) (lf 1157560360003092588) (lf 48933972369477) (lf 48933972369477)) (node (lf 139654890217690) (lf 90170020102166) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 30238650343447) (lf 9150485864056349065240) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107373) (lf 9298276025712291807322) (lf 12685107373) (lf 12685107373)) (node (lf 14564270233) (lf 801715507442368520) (lf 14564270233) (lf 14564270233)) (node (lf 3457297) (lf 107759119400986) (lf 3457297) (lf 3457297))) (node (node (lf 52231030431759) (lf 8855419025868775440412) (lf 52231030431759) (lf 52231030431759)) (node (lf 14295834821) (lf 909815644944941070) (lf 14295834821) (lf 14295834821)) (node (lf 17114587343) (lf 801717702841548812) (lf 17114587343) (lf 17114587343)) (node (lf 3522881) (lf 1062939679261524004) (lf 3522881) (lf 3522881))) (node (node (lf 130304812884109) (lf 7600878305864728363048) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114897932) (lf 1125990077601628196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722695729) (lf 7305586271203111387150) (lf 62129722695729) (lf 62129722695729)) (node (lf 3539321) (lf 1098986069003403332) (lf 3539321) (lf 3539321)))))))
set_option maxRecDepth 524288 in
private def p34631 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24005802103762fa489290ec8b1b0bcc2c650ed81520554002807b00f2065c041911721da44ac4368879069a0554898512ba20e44ac06f84ff05e626c289ac37b094544ce0ce91070b5a0d9a876c15521da0bb4895886d10f208c4898d12d225f06bc0ec512d88ba03e427b9118a257441c06f80e109fe14044d889d313b20aa42a086112253058c12f8727224f1fe43b551178106066488b8184a24b0a741a5835322420b6c88882ed1ea221b415c82b310e6163443a512380de001a88bd1170292448a88ec1af060a09da5f4c1bb02aa05b407d8025004e02c40cb80830012002c5f4834b06a6448416d91111ea221b415c80f09ea30bb414e82bb057e0ad44c789910b1b08f4189858d04b52fa65f481bb02aa05b407d8029004a009c0548083001a002c0109127010201e4026911d0692449407980f104ee128424d8f3b1e9e3d441668511222e21dc86f832701121d12892c34f069a03ec883859b09fe061c0ec8994a23b0554890911d2242055488384fb09fe03dc8928149221a0bf44dd51278106449c1a4834d040644ac89480f0a257441c27d80f7225316dc13b5127a242444c436823103b1444e0ce91070b5a13ec27f80f7132a440e182823106cd43b6890910d05fe444a5f4c1bb02aa05b407d8029004a009c0548083004243b40408079009a2fa42dd910297d305540548079009a2fa4040511f8b76170420c4be982aa05b407d80830952447c0a48be922464474892c0ed220e13d423b859b0b4613fc29489d6a2470d3c04181870666166c2bb8581220e2304044890c97d344845f484a9223a09c40ce91070b5a442a890c1990309447e07d84a904e205b4041910d222e2fa407d81b3095144760798879223713dc22e911986f60f3a88bc34f0106061c19483330b361604883911591da022445a510d85b644340c2911390ee44244dd511193260afc43b510f8e560d1c370877ca21b06640ce8876a1db07dc0fd815502da00a4012802701060084876826f01e2441615f90f9856a0702876c0fb02aa12a40d790f921da0702881c34b06ba09bc0c280f101ee0afc2a889950b82117420c4a1f8aae1a82453c8a72212287a87cd0f9030a0d9c43685ad220d43e60cc819d10d943b61978be8a1d70cd41094be9932a4424436479f864a0b6a254c0f1095203da3a2c9ab221221c20ddc0d303751b463f08748837706ec0aa816d004a000487686d1011243e2368c025015200043688279021a1c1436487450f3e43ac0f281de8da302a412682c502a61c7436887490f4643ac1628be8a1d743ac04050ed801643b4003804d1ed943b60dd816d004a00048818279021a1c14364871902a60b14135824a8377034c0dd44a989f6441a0ddc1bb095205240aa816d0112082401280a90002070c13c810d0e0a1b243a2879f21da02041f683d6a1ff09ac07850f587ae427e84f81e08377055407d800d001600840dd804d1eda440c2e08c1d04d643d2876c1e503c106ee254814902aa05b401280a9001a002c000807900f6079487f90ed0412093417f91051e9e103c0dd5105841210540ddc1bb040543fe0aa80a900f207940a4816d004a000488190ed84f2043438286c90e8a0782378c28f06cd12a6069814902da009400091050952144400381490a0605540b680fb004a02a4041800b049a092488086f101020fb4881800103c643fc3a28421084a1b24382810f094a11ec876510b839e0d9a378c029004a009c010800103ca01bc88583d301221bc4364874503b9442e4cb887b139e0ae4884c19d09fe050a883c19d028512a60a4816d09520094000910584f2043438286c90e8a078a5f4c1e503b912a6003804d0a7605240b680250166065c0058001049209ac5f481e30e8a1b2437887050122043c2108561094a12a41cf8f58837708c40dd510384d60922880c1990652061287fc00101220f5c37888030f3d43d607b80f1050e43d287ec3d921f71e843db50f987b6437c3cf82c50d9209343828279021943de17d90e6a1eb13ec0a150f38fe61bca878c4ab094e165a877c0d5000d43b61cf8f5aa1d70fb41ec46a98d6615ac35450e98d661aa2873c6b50a8e0d1c0b190e58eee438e4088724a1c3126423c50df82a61c7436887a307b5201640887e28f931edc28bc7f3100912a625784a90a2e165c3e4881d0f9943760698006a1b71d0c3edc8010fb543663a186c50fb617aa2c6c7690ed61b6c36e87770e4e0d1c2c681628e131f8438450a7a14e0f6a365c6cb0005435e852871a8db31b643a650d58e961b4e00186d50da5434e1ed90d1a13e078a867c16d02a6024438c90cd90061bc23c6c78d10061ed23d0c7f30f41432e00981aca193004c863c74703521b3439a473b8db21cea862d0b10e85430e3c187b2a127000c84981aca183183c30690bf848242d423650bd8f961eea85dc7e10f7142e60688006a16f11bc12190b58f761f2c3b250ad81aa42b2859c75d2163200439850af84ae0902375c8010dd542b624c80f6a1571f843b150a987b2429e00187a1214b1fcc36550a3802606a2850d09d06e9427e3a587a58f961e9284ec79d0f0720043c1509b8d7e1aec2638648a133012c05f80a4a12f036c12650958006424e39888010d8542460258006a11f200c3c6508d8fe61d1a845c4c908f542262528468a10f16c42d68397078d) (ReplayFast.packedGroup 6 0x1f3c37286db10361ea435283fb0a2a437a8a3cb4b069205b40128021001600340cb80b30162009c01481bb0416061442b819b0aaa03940b4806b000d4516188832d066a21d4445910d8d6612ca5a5c16d004a00840058009001a065c05980b1004e00a40dd820b030a215c5a58307033621b404180e301de21fc89f886f0ea20d9c11c8885221a450c43d91418ab245040b451438a7a17943aa514180da001a886c021004a00a407d802710da215c183800b01de44fc437887f01c6000417582f910ee053444487190ab61b24382810f094a4434136826b0d3a11dc33d888308ce3de23a8c6bd0d7e1b044448887110a14fc17c860d09ca178c24781f50f821fe43a8513f846244ba5a5c16d004a00840058009001a065c05980b1004e00a40dd820b030a21cc43c885716960b9c185830f10de22243d6887b08ba44e489dc37d079d44e626e84f109fa13dc440888710fe0aa4308853f07951eb62a185e70eab07d41ff87550fae1eb25a5c197016200940b681bb0042002c004800d0166009c014820b030a21cc5a58857033621e443680fb01520d9c1188239045621bc442874505e21ae4044887d224a2d3c0b485330aaa15642ad887f10f6222430985e703ea1a5c3a987e910292d3e0cd8167169d449635c82f1000215742bf8579111622041909117021a1c14364871903b6053288bc29f0c7a3df61a390e91ea31dd45f1c81d10352d3e22b88730b6a137427884fd09ee220444380f510fe0aa400280d50c220f2c03e853511060f742944b4b8016000435886bb0d7a1afc4458889110e0bd430782a904be1da436d8777068e0c6418e814d021a276e38c89d990061c124eac6b10d761af435f888b1112221c19089d385ea0aa44e7c60f0b19061607d8083033206141978333038526c6319863d123126867be85111ee512ce174829f047a0d1c259825a925720443b4486991620224466485d90ba0224434420b81f6020c0ce910709ba166c2d185ad09f613fc28084f5030e26544ea89d313b224ac35b80e913621844154820b079614f429f89cf13b60c3c1b38169062201dc4d082f10b1b097c1a384b38ed220443bb43cb8d6e123c3df86db0f9e1fd42cb84b30cb5082e118822b13421d14178825f0ed21b6c3bb820b068d06ee0b680fb004a009c05881970106002400581bb0cd20f2c14e834b06a644845a5886d05720acc43988750b1a0b848884b4b86a60d2c15f8f5105c2264a1e5c1bb02da03ec0148025004e02c4059819701060034004800b0042445c1e5886d17c621e4006800900422d2c5a7834d2279364e1928be9864e070a5a7c66902aa03c407c80d509ee2fa46dc8513079e220c2ce85a50a552d2e00680090016008489c8b4b04ce0bf4138887705a2364a5a5d12510de21e40aa8b4f01a609b413580f3169644fc6ca513990f20554004800b004203c407c80d301aa11f489c8d931b320b44289912b88da054c3db871b8fe61c6a5f1c021004a03ec88b816d0052002c004800d032e02cc01381bb07962f8c01080a9004a009c436802910f20d341a4913b225607625f4c351069a0d2424f84a117d21a7417d8888a25719a413582e3225544ee0aa80f1000a44b6896807aa1db0aa48734be38042009488b815517c643b417e912aa1db19a489d4be3804a00a443c802710da02a4006800b004243b407880f9000a034c03c807b04620dec5f18be11e760d9c16882ff10ed43b633490ed03f644ee170912b85a621da876c08100f2117402685c1223e168c1e743cb82aa03ec883912b09f613fc87680f7132a0d241a681d90cd209ac17182d3137506ee0aa816d01f600a401280270166065c041800d0012002c0dd83cb06960d4c1ad835f224244144368879057221cc17981d11b2a2fa407c51318b7608121e5c1bb02aa05b407d8029004a009c0598197001a00240058021222e44c41a683cb225621b443c913b227b06cc0ec4da389ca123a5f4c49f06f6128443d854502c61ca436f87ab07fe177c35088890bc222142308608879700840058009001a065c05980b1004e009401481bb01f6445c8988351069205540b68be910f244f40788da302aa03c407983cb1b2a36fe2508276879713dc43782750cce221c89f8dbf07960f3c6dd85a508ae194c251839f098e370289fc2f7093e0dec43d854502c61ca436f875303ea177c2f386a11111368e13582d91b4544f6012802101f6445c0b68027001600240068197016600a40dd913117d221b40aa913d035e36546d180f305b2128488e513d8042009407d911702da002c004800d032e02cc0138029037644c45f4913782aa03c216cc2d9051e09325f4c15501f6441c26e84fb09fe140427a80f7132a27544e989d90a821adc89b89a105ee2fa289bc34d069206bc6ca82070bf20e0a898c15502da03ec0419131225621b443c80d3169e0d5489b913b83b244e62e085bf01aa03e427b83cf0b4a128a898c15501f643b4436887901e244c489bcb4f05fa09c489c8876969f44345a7913706ce073c89cc2cd1b2544de1668b4c969f0b345a7513181e203cc135837f1b2944961188305035e444e5a58b4906cd43b60aa80fb220e444c26e84fb09fe140427a89a113aa274c4ec82f70a821adc5f4c1630e4a1c9c36d86dd0f9e1f048788488837705b407d8029004a009c05881970106)) (q (ReplayFast.packedGroup 6 0x2c12986c9169601e46be8b431ea11b265da8a6b168d094e0058009001a06ec05482d5000a2b2c11882c911ea03ec01280b10166065c06980f909ee127c250837b00f62d0c5a38b4506ce199c17f825308ae16d42ae85730afe15e442f86490535094e0dd800901520b5400288f501f2002c0068acb04620b241bd807b01aa361c069847d03ca009405882530412077c3a386cd0f6e11ac25284af073e360a129c0a901f20dec03d8b4716860d9c173819710ba21a40ad90e504a50b265de8ed71b022eec4e8425390ba0bcc0cb80a909420dec03d8b43168e2d146bf8d8f06ce094c17f83470592445216ac8f5030a06ec01480250162065c004800b1dce0c441a483510d9221e404288b7066a0c9c19682d511f11c1600084af07291b26881824f1dce0d441a788f503760094054800d0012002c01080f309ee449422b910f1afa360413a826b093e12643338d7f0b6a361c2bf85790d92193c48f8d908d93000413c823f0ebe1b24382811109620a5c6c8510f88ae03cc27b910f079d449647a91031dce06ec0068009001600846c680f309ee0d441a780a9221e3b5c0d78275010211742a885b50792128c890c4c1073d443e1a6837b225e0202881c8f501e143b608488da9dcf23d40c28029004a020c7738879010a22dc11582129dcf23d40dd800d0012002c0108ee701e123de22b88f70b693b9e05480f31dce2d0c5a38d7d1ea309c488548b390ea02144594ee79ea23b9c5da4f519696446c0404ee7977a06bc1bd8080969706bc5d9910293a307ec1b348f5837603ec00680090016008488384fb11ea0d340ec89d1000a06cc07b49d1869a07640548ee691eb008407d8185037600a400680090016441c27f84fb0152020c5a589d101ee23d44d54ee783622b2a4ccc99914d706bc03c49d1a20e13d427f84fb0b5a16ac2cd819d169603dc881899900f201341ce843a935727440448087135527464e8808514d523d611588f49697001456582310362076247ac8f522652b2e03c8a939afa17046c04999836635f2481c6a511f73d441a348e983663b9a3b8c32f03850b56432890311d2235c35982ed02b61c8c39286e50db61dc43bb8347054609ec47f82d50cd219c433688fb120218742a6869c923f12c413e88de91f3266448141878332061a47bc3bb087523d613881d891a7194433248d18d661adc48f4861859e090a42fc2e710be0c34468875511ce238c43088e5063243b2468c86311ea235447c88f705520c74873485f91a2217c46788d30a76056c270888495031b8c3ec49998d66265e46b88cb0eaa23a24c6c6dd0fed248e0ae88858b2e1c9440887ce8e332b2c5408a930d6e12ca19bc535066d1236887815a868314cc2a78555110621fc19bc55f22a506ee0cb80b30162009c012816d03760cdc04180fb069644841a0886d0582221c000800b057221cc15988750d6e1d540a687190d921c1408784e12222215c1a9829d091a09fc308887f01ca092416d4755862612ca246c197016602c4013802502da06ec19b808301f60d2c890834110da0b0444382b910e6215c1ae8353053a003400082f105ea0ba44378889029a0fec2ad871910f605a4364806b0e0a043c270848d10fe184429e83ca891b0394003434186a60a74006800b00020aec15f82b50586248c4c8898f133a03ac4cc861109ca09fc17882e9131a05341fd8719132e1b2429e87050796043a13fc6b704be1da436d87770fea0d1c13f865a866f0cdc5a58351069a0d240b680250042002c004800d032e02cc0588027005206ec105818510ae066c43c886d01de21fc897886f091a21ec3aa82f9068222242ad81688eab14f48a1888508c218242ef8754868302a42468021001600340128029032e02cc058802702da06ec105818510ae21b45a5834d066e44bc03e804d02ce03bc43f887b0a7a21bc07d800106820bac17c8877029a222419583270e32222c3a286c901121c1443e810f0ace454c44185730cf614b2246c16d004a0084005800d032e02cc0588027005206ec105818510ae2d2c1a4833701c6066c8a043fb8336156403b8168866f00840058009001a065c05980b1004e0094014816d0376082c0c2887901f62d2c43991450e8a022443e845706a20d341a48857033621b4054833710de0bc41fd8885224a2d3c0b485550ab221fc8a1887a87f707642dd8608866f2d2c1a4816d004a00840058009001a065c05980b1004e00a40dd820b030a215c0cd914710fe0cdc0b485330a9e15642ad888310f622248a486b50c26452c33786931026205436e86df0f821eac246851107f50cde0b68025030a0084005800d032e02cc0588027005206ec105914710fe21e407d8b4b228a1d14044887d08ae0d4442b819b0002059c03b887b0a7a45248a582c5229a222c19b86b304f2043438286c90e32053c2b19153110213c42bc85b4a2a7137c2338597091245463e7914f90221efa8a6c45706a20c44198857f10ea16d425984fd0d6e221a8a5c311000221dc0a6832506561c6443a888b0d920a7c3598705068e043c3be84df0ace1f5637087d50b2d4516193914510ed452629e8b4b06220614010800b001200340cb80b30162009c012802902da06ec10580fb00020d041748877029a0c9419583270e3221d444587450d920224382810f09be159c31e85970f9a) (ReplayFast.packedGroup 6 0x18b4444853385de19b429f853291770c1c0cd822b06ce0cd444581b910ea220431e88d30c9e23a243dc56b0d66117443d88b98a7a22d62cb90e911572f8c3e64751832e020c16a87510b36168c27884fd09ee2204443887f0d6e0cdc441886981c6001c1f182528ea3115c2c6888110d2221c35b80ef10fe0cdc441855d0ea244fc437486988ae1afc33386230aba187443f888311121ad419b47458d76193c5eb4621910e1adc22b855d11060cdc077887e8abb066c45c44b38d7e188433343418042002c00680b30162009c0128029030a056c10581bb032e020c1a0817902f6021c259855d09ba16b427884fd09ee1d1438c81b90456066c43488df1232245414f86b70c221d5413f88f105ce22ea434c10911c6237435b82a90c220cdc1e588e10a7a21a446c4719921606e4876455d845622ac2ae84570e3216340dc819b116a237c48c86b70eaa23c4180832706ce1aec327891b0c662f5a45ac10911c622d446386bb11ce193c3188bd6918f066c1b38335064e239c46a86310d9a238445cc54f11e922d615486b705ce0c3c1a388e50eee183c458c6db10b31da412f455d8456066c0dc88db053e22c42ae890f0d6e1d54476830106ce1af442c891091630cd41938913221a23b2455c8cd0b1a1d1646781090372232238cc22b0ab912ce042819b01f6065c04182d51162115c25984dd0b36168c2d684f109fa13dc45f88c3117a1adc1548611066e0f2c460853f0a7a231445c83dd11ee17d420c44b388ae02140bd8179032e020c25988c30d6e0aa42c688bf021222cc3a287190d7a231442cc2f5139d1c660cd87190b691d162a7855511820cdc45e471985521adc2b9857f1182231c31886cd116a2194118871911551b3615486b711f1163622b8579072e10fa259c4570d7e12ca1a0c0210016003405980b1004e0094014818502b6082c0dd819710e60d04104822b228a06e443a858d110e13f42ae458d82b6066c0c280250162065c00580010d6e0aa43aa858d10ee024418086f306ce1b3435e87071112043c17a860f09c209fa2c6c2a90d6e066c3aa887706020d9c35d86bd1116222418e863305ea23ec354455d8d7e199c2df81d8868303ec0cb80a905aa0d043a245338d4a1a4c40d881d10190d0643989d50336163444382a9068213742cd85a309e213dc89c888110fe2224308830f02d20f2c5a783fb8a7a0fec43d4341833621cc4ea858d110e1adc22b82c9110214cc2ae83410b69157615486b70aba15cc2bf8883111618c4190885910ca21dc47cc2e90ce2240a432c19b06020c941b3485986420aa435b823110de1c661788f7c8593115c164453390e6066c4ea858d110e1adc15484571102138438c887f0c220f2c19b853311ea220a38cc88710ea220431b8457033615542da857f0c9e0dfe1bf8f048b1b115c27e84b38cce12362de83ce841703ec0cb9107221203a407580dd09ba166c2d1850109ea082c0428179091a08ac2c681b910b212cc14f82a9152912ce42c886509661adc5668109152916361808327226512ce259871905d22a54308858c90cb2a3c0848aa490b329ec0848a82891b065c4d58a6d14de2994539861105521adc1e583370a7a29c453483dd04a711dc294420b82aa082a0adc185037600a401280270162065c004815b053a094c2468897132a250415d82c302f227dc47c8a1c891b0a7415c82bf0582232c43c886511fa23fa129c15b053a06140dd8025004e02c40cb800904a643e4436885902f2021c44d8923091a0bcc448899985620702491c45706be0d6c35c86071145247e1a9834b05b6034c12448fd82f223e617986b7091921c6044808710e1094e0ad82bf057206ec05480090016008407880f9000a446c03d81d11af9056e0c281bb01f600a401280270166065c004802104a6056c44b89951282441c0bd84dd09f6140450b8a1d0a821adc491415b84a606140dd80fb004a009c05880b3032e02a4041800d0012002c010910910da02140bc817b010e223c0ad889a91770c9c1b3415b81f64424436815b15251966114820482b703ec884815b08ae0cb44498109113e13c4164c3970799056e22b80fb2212216447c88fd112a0bb40ad87250e521b6c36f87770f9e1d4c32c800500f201ec11482c9060a102445d843c8cb303ec884885911f223f444a82ed08ae03cc003804d133208a4164806f123e128444c86b10d7e2f542a28347114a19642cb4999911a02040fa837b0aa2177c20c491f809a115c11482c9060a01bc45d83670932226421d8bc3161e15141cb90f1113d23f617e88fd01a60b6a47ec2fd01e60b6c1358bb3176a3b5c1b3837b0452020247cc0f101f20014565807b04520dec16448f58ae616d216ac2d510b9235e2b885b49177167c2d0836690d315cc22b86c88c131b0430446c987ba10f216ac089010e1d12129c8f5030a06ec01480250162065c054800d0012002c01082d5000a094c43c808502f222dc11586c913320762364c0051596217c46588650d9203e242fc335064e0cb447c46c985e6056c39286db0eee08ac16481b9093e128446b829f21ee0d1c48086b10d720c3435085f111f9094e16a86c904a600140dd8009004236341a680a9225e01e242ec87d010a22ea3a3c777068d1b260dd80091b1a23d416a80a9000a0084896425385aa00140dd80a90012))) (q (q (ReplayFast.packedGroup 6 0x2cc435d86bf15422a7427286bd15461834358865f0fee1b7437e86c1153e206c2f08a990bc628ec26e85b10b4e1eb42b5885d86fa107a2b5c05300ea21240cb856a9037137463447b9855a0abc503803f11cd1eb61128227140e00f4424478989ba1aec3608a9f0d7a2a8c1bd865795321784634456b88a602f226ec6bb0d7e2a8435e8aa30d620d7c1ac83510bbe15ac2dd85b70c962c4463a8c730cae18343078655153a29f407380ef04ee03b44b0824d11ce151c17d84dd026e1c3c36d880f0d2a1d5633482e089bb1aec35e8aa30d7e2a842b585b718e6183454e860f14fa16e42d680ed11ce16ec2d8836306be008426e4751844e114c302471985ea1a5a373c2fb0a8e197c34b86cd8fea1b26408880e8c7b16c41b2836300ea033a319c48b229e1fd2318c01306f21e2c39d81ac8c431ce42cdc7cb0f11163604182128adb1b8c38b456b8d761afc55086c10b962a7a29ec66f17b514ce54d856d137113761e781d9152e00c450343fb8a8e058a1e5cb6103da2fd21bfc5a706ca0d640b4434182d2258219bc0d103110c4616790b685e311bc173c0030f721f843674037800600dc36182d590021b9a164c5c518d10a76264839e84ff1aec2bf85b48417153c0b441bb8652062a0c2c18505de0bac4a64185928e0be44b7415b910a058a014c3510b3e062a013c029004a009c05880b3032e020c006800b004206ec0c2815b0336082c14e835f05aa09fc436889702f205ec043889b1246115c164889d068213742cd85a309e213f444f88a502120cdc44988a10562224430883cb0a7a22641ee88f7083601dc0db8ed68593115c1af819b0aaa13dc2da855d0afe15e445088a9113e042444982b70562229444886310d9a22541a982870f3d09fe041827f06b60d2c109427f85660b5404188711166217413f8085021222dc2c688be84ff0b54438885d056622cc16082b906be0d4c14e819710f221cc44386b705ce21fc272861104fe0bc443782c909e222041fd83ca8593115c164855d11020cdc44142e790e2217422b82b311660b041af819b0aaa13dc2da82c90afe2204445864f0c7a0dfa16ac19705760afc15a82c305aa05ec04382e713ee27f450e86b70eaa247c50442e785860ad415f82bb06be0a7427f80eb05ce115c2ae8311059227ec5168a2714561adc27286110a6a1d12188c109140627d45008a050a6a139430883ca85cf28944fc89ff0d6e1d5448f8a0a85ab0b0c15a82bf0576263c4c8899d0d6e1d5448f91108417056c0c281bb01f600a40128027016202cc0cb80a901060034004800b0042082c16a886d112e02140bc817b010e223c44d82e706221ac435e86bf114e2294077875111390c46183819b062203bc44e83410b36168c278889f02120cdc44988a1065a038c1b382290336094c0b483e307ba01f2173c0fb11220b9c35886bd0d7e229c4e988a485cf224444b845706220b9c44e834109ba166c27884fd113e229419b82a90c2222841e5853d0d9222621a0c89d08ae157416488a1066e227a173c89709ee0b9a188c4570d72228c117860685cf224444b8457033603ec2aa85b50afe15e4454889f0d660424449832d05ce0d9c11481b7111a0bc418888a5055218c47be43119dae128433342e7912e0b9c185830f036e223445387ad11320dec76b42d581f6065c0419107221203a407584dd0b3616ac28084f5132a27dc50b8a1d1432021c30886b705520cdc50a83cb143614f43648a128417056c0c28029004a009c05880b3032e0034005802104160b5443c808502f222dc188822b22790c46115819b1196217c18883670d621af435f890113a623fa188c301061e240435a81b9132d0b56010800b0012003405980b1004e0094014818502b6082c0cd81bb01f6065c1a08307062205e40bd853309ba166c2d185ad09e213f427b82d504560d9c19a8327065a18cc31088df123623c44d888ab0ad6245a310c335065a2344183856b10350b5604280fb032e0b5445f88c3117a1adc19b8869118114ce043817b02f2065c04186210a661ac435e86bf01de1c642c6890f122224243a8c4e50ea11c660dc86bf0d76193c38c88df123626c45eb47198d7e1aec08488e711c618c4474463391ba042448a453384560c1c0cd8367066a0c9c196853311a21c642c6891311da236c487863301de242427288ab121a153c2b885b508ba22e44824719860e066c1158367066a0c9c196853311a21c6422b855d01de206c46f8919123623c448a891709ca26c4455481b8212237419b88e08a67199c31188d30cca182c30e858d0c5a244448988ed12121ad4299462182f6021407d819701060b542c688bf01de22f426f86210d621af435f88c511861d46306853f0e8b165c8a8848e8c43115c2ae88c1066e1ad435b88c5118618743334311860e065c04187510622166c2d184f109fa13dc440888710fe1adc19b88830ad7038c0cd816904a612ce0268006862306e443a831110fa163444084b3110e18dc3a2862111010c460dc887504560c4435886bb0d7a1afc4458889110e15ac18e82a30c6643a440d86e50eea0d1c17c912f10dd0c460dc887504560c1c0cd836706220cd4193888b10ee15ac45d88c7110e18cc077887f09ca21ec45588830a9e235a455c6b30a6a19c42cb88ab0d49231e35986670c461994305861d10fe) (ReplayFast.packedGroup 6 0x1da436d86fb0e1e1ddc05c8133068e020c07d8179031a27823a0c6bf0d762b943608ae10f72176451181b10e821aec3608ae10ad61af45738849949e178c2df8c7c8e831aec35f8ae50d822b843dc85d71592176451187e510a215ac35e8ae70c1e18345438ad5035e293c1ff87408fcb16c41b28363007a033a3dcc3590ad60d8c35d86c115c21af45738c690bc6081452747ad94461764639456b8ad61ea62dd86bd0d82137626e85fc8f130dd4373c621035115ae36086bb0d7e2b9457080530ad6008432b86e7150e0aa42db8c73162a175c2ec8ac9144600f401f8851120e089c22984ed10bd1b9e2db86e68e8303bc4bc46e780a61af436085fd03fa15ac01086570d761afc5728ae715c20d941af835918e62c5413b85d70bb2034c5648a23007a00fc0038851120e012c0358227055e00a45ea8b9312f243dc0b989e08caf1afc35d8ae50d7a2b9c307860d150e2b5407780ed12f2241c0c9854705f6058c27682af026e18f639288110e1d15ae35f86bb15ca1af4573863d0c1e15ac543463d8d7a1b042fe81fd0d7e1aec5728ae106c60d7c0ec8a230bb216dc639458d8dbe1f9a2b5c6bd0d8217f402986bb0d7e2b94573860d15aa039c07780ed12f2241c0c9854705f6058c27682af0e4a1b6c38781370ad6288c015885100ce001a2b5c6bd06be1b042fe81fd06c60762299c6690d761af457385a70b3e0d641a882e10a5a2aac3378ada89bb0d8c1ac8200891b0d8c1ac820287ff05540f285e300aa02045b0434183b207020becb2b164e0e9c59840978d761b0454f8097152e113c35f8aa10bae1af455185331476178c35882210c0a1f9c36f87d30ef61f9436e871107fe137463e860f14fa123447382af032a0d0427480ef026605f44b045338d761b0454f86bf1542025c54b85d709ba1af455186570d761afc550848d11ce0abc0ca8097152e13a43608a9f089e14cc2c6807700ea258442482270ad61bf437f86dd0dbe1c443bd87d302fa04d22c6c5330d761afc55086bd154616343078a7d091a239c15786c1153e025c54b85d709d2113c26e85b10b4e0d8c1ac841f040e0da40d081af076e281c3cd8225039a1b8c3a0458d8d761afc550848d11ce0abc1ff86c1153e025c54b85d709d2113c26e86bd15461ac42d885a718fa197c2f087fb15321b7c3cb8533076e1b9c1b4841e8a671aec24688e7012e2a5c010802d0c7a2122246c3410d761b0454f86bf1542025c54b85d709d2137435e8aa30d620d8c1ac848d0a6603b40758a7d12c20bd4154865f0b1a1fd410386db03422162299c3410d761afc55086bd1546183c299448d8d761b0454f86bf1542025c54b85d709ba1af42468aa28dcf014c35d86c1153e1afc5508097152e175c274844f0d620abc32f87f70dba16340ca86fd12c201c442482270179163602986bb0d822a7c35f8aa1012e2a5c2eb84e90d7a2a8c35886e70f5a1784424807515310ffe30583410d761b0454f86bf1542025c54b85d709d2137435e8aa30b62169c63485e30bc228ec54c83ff083e014c03a8077109225843d682af0552239c299c0ed14f90ffe25083418d761b0454f86bf1542025c54b85d70d7a2a8c54e860d07fe0d02246ca3b0bc631a21ffc5bd18e50d0635d8a9d0b4e16c426e86bb0d7a2a8c3608a9f012e2a5c1a08a99083e014c20c804d0d7e2a842eb8c690bc628ec03a8077109225843dc82af0552239c53e80df000d0d062f0836b1849025e26e86bb0d7e2a843608a9f0d7a2a8c2d885ad0f1200844368a990bc2025c54e860d091a31f204bc5b10f1200842d683cd10e20da426e86bb0d822a7c35e8aa310da2a642f08b130896150c3c480210d620d8c1a881c30682014c43983ff10ba1ea436d86fb0f9e165c04b8849044e163405c40978d7616c41b28363019a026404b853286831aec4368a990f1200842d8836506c6033c1a0884890e71aec3608a9f0d7a2a8c4368a990bc21e2401084dd0b620d941b18005009600a45e680cd171626e4424816d010e2eac54d8397025921c63c480210b5a16c41e7486f801a0dd2436c789004216c42d6913a90d3039c003485d8d761afc55084ed11ce038400347ad8d7a1aec55182fb0a8e1b0454f8453044e065c35f8aa10d620d943d647b98d7a1aec55182fb0a8e1b0454f8453044e065c35f8aa10d620d9430684e50f5b197c3fa87f70db61b7439286fd0fa2058405c859702ea020c01489b88f131aec35f8aa10d822a7c2d885ad06c60d7c3c485d9140e1eb41e785c103b11eb635d86c1153e1afc55087890bb2281c35e8aa30d621eb401f803d11ce21240ca84530f722a642f0834100a602f438086e10fd618021a0c6bb0d822a7c35e8aa30bc213742d3836506b22d8402b83408f731aec3608a9f0d7e2a843c485d9140e00f4424803f11ce1ee43d684dd0b62169c42e86bb0d822a7c22986bf154213b40ca805310bf02f440dc6fd0dba1c4409b417d81f61af435d8aa30d62167c1b283510a8e0bec2cb834702fa06244dc478989ba1aec3608a9f0d7a2a8c2d885a71036178c2f08a3b153221a442f8789083e014c03a8077109225840cb82270a8e0bec2b586fb0db61c940b148698d761b0454f86bd1546178454c85e31476137435f8aa10b5a0d8c1af8359055a0abc15487b9140e239c53e81af220e081c068912290bf)) (q (ReplayFast.packedGroup 6 0x19a411d8693050220343b6c81d0ed9229635e86bb0d822c2417d854706ca00a44f880fb0d7e2c1c35885a70b3e0d641a88bd51726051c0a2817315fa2af429682db0cd208ec349880d05221b9404b876d05460a020d1c36306be0d641a881a3226521c635e86bb0d822c2435f8871160d068e02981a3000e0d9435e86bb0d822c2435f8b070d62169c2cf835101aa038406f80dd03122bc4545862b130e27c429f860d05ea2c5443a8bd50e56051c3708afd102e14ac334869283470d9435e86bb0d822c2435f8b070b3e0d44025818d13e2068c4c3887181d621c4036806b15e201c42fe8a5d0c1a228e2f38c7c8347064401080530d7a1aec3608b090d7e2c1c35883590a8e0bec43a87250db61cf43bb88a314ba229451982ad043a0d1c18d8317012e2af43cf82450392068c54548a58d761afc3608b07007e00e45688853043e05fa451c6bd0d761b0458485470322014c43a87250db61bec025802106c60d44033806f10a601c422680bd0436084c53b417f8d821aec35e8b090a8e114435884e903261f3c2cb856915ee1ddc37d82fb0b5a0d7c05e80b9004200b40bf891d068e441c151811f012d221635e86bb0d822c2435885b10b4e167c1b2836306be227c029806f00da012c034804d14ba261c014885308320be410f81930a8e27c422885df110a2bf429686690d2a203c2dd86db1143076437d8021017922160c981470aca22140b0489f8d821aec2d885a706ca0d8c1ac841b07c2013c1ef8afd019605a40148ae910a6261c4f88087028e2dca44ec6b10b62169c392880f10ea1a5c029889b8bbe107a44cc2af0cb604dc3fe88978fae1c5244ac04f000d224e08f910690eb0bec0b1480581aa11da38cc60f0e3105f6402817d18360eac61048738d821aec43985d710e921ce36086bb10e62b42447c36306be44ba2b5c5d90ad5221e2cb80b90dfe1f4a440c16901e521e62cb88518e221fe43e846ff8dbe1bfa36ac5ad0b3e035406884d6859316dc4288c690592171c61f42c990a216dc16486bd0d7e18ac13686d501aa11dc84d84c9091921462db82c90d7a1afc42847bb826e18f40b146d58b6e0b2435e86bf0c5609b412786bb18b2303463488930c92192c2528279047e1d9436a87bb08de140c33f8881190521463158275110e01c2164c5b7059221440388879111d224623590b5047d223e24d847d18d2316444788911127171463f48918d7e1aec445488f981a1afc35e86bb091a192432584a504f211ac3dd86d50eca090c1628681059e320a246cbab181a0d7c1a8829b18fe09f404b42c980e216fc13680d3049216dc24682930f5a0b2463f488d887a0e7a445c4d30c9121462de85b10b5a0f1c42848898272034409448518b7e01c42de85b709361afc35d85ad0b3e22243d68c25187e31a41d388510c92192c14c84d6911316dc2464887891a1eb2402c17d07622012428c59f0b5a135435d8851159e30fc62c84ad18fd214636086bd0d762b4c2f08ad08f5b1b0435e86bb0f5a214458448818a262f3243fc50f062121f6289831090f7033c42948798d7a1aec2df88790bc217942468a6290f31b0435e86bb161212343d648758bba28ca439c5d9144121c635f86bd01d603a4315486d8d7a1aec35f8b0b0d822c242d885ad079e2b4c2eb802d166121a631b8af690bb1afc35e86bb161618dc57c48518bca298a3d6c6c10d761eb2402c3a9186d00c636086bf0d762c1c48e8a3315a217740188b308f5b17842f38a5c8e831afc35e80e501c618aa381c35f06b236fa32bc3790c4318840d546058dc61c0a2b5c02b16610ffe0b68b8680e301c42b5848d07fd14ce157881a87ff01c42b586bb0d7e2b9435e8ae70d822b842d3836506c60d7c1ac8a4f0bc631a42eb85d91592288c0ec8021007a21441ff897902d21b0435d8ae110a2114c2b586bd15ce293c2f18b1305f20884358805300fa195c05e804d0df614cc36d880f0d2101c603882750c0901c630287410d7e1aec57286bd15ce1eb43068ad500e229d41b183510426012c434407180e21ee610481be8f5b1afc35d8ae50d822b8403887ac8c0b1afc35d8ae50d822b840388a230bb21af45738a870c1e16fc63940718e82014c0d086bb0d7e2b9435e8ae70d822b843588071159213a422785d70c0a293c0d78a870c1e0bd4154865f11621fd2302c2210bc60be40fa8605100a1d3a038c74100a6068435d86bd15ce1b045708071004200f44288197044e114c05e86fb0db61d3c3dc8a87035e293c2f182f903e91ee635d8071007e241c01e88510d7e2b9435e8ae70c1e1ee2038c7410d761afc57286bd15ce01c4307860d150e2b540d780ef07f5216606d800687f716c41b28363010201fc02580cc80e31d0402981a10d7e1aec57286bd15ce16c41b2836307f62144066804b00e225e403f854705f606bc54382a91093064c89440718e8215ac35d86bd15ce1b04570807110910fee2b586bb0d7a2b9c3608ae107f606bc52785e304ea31f21fdc6c10d762b842298227032e1d0402981a10d7e2b9435e8ae70d622a1c17a82a90f72241c12f87690ed61b6c36e86fb0eee1c9c05c834710b20fec4bc485981061afc35e86bb06ca03ac014862b13c205cc5ea47b98d7e1aec57284ed05521af457382f50d822b842298227032e1d0402981a10d62167c1b2835104be) (q (ReplayFast.packedGroup 6 0x1c3c072891d05521ddc39786bd16120bec0c980990d622d0408e811f13e2025c18d83470306088c0588a33007e2c6a0e4c039007621ca08bc6bb0d7e1b0458382a90d7a2c2430786b10fea197c38780e5123a1f3c08b86bd0d761b0458486bf160e183c127809903922ebc31582c90942038410bc89f000d072635d86bf0d822c1c15486bd1612183c12782fb0a8e064c0aa80990d6216c42d3859f06ca0d8c1af813901a2033c429805700e20724568887308a207642cb81a101ee001c12f889f0ed6126436e87271026057c349850d0edd07262d885ad079e0dec07b41178d761afc3608b0705521af4584860f05f6151c04c836306be2d04424813903422c6c0ec81c714650396154819309da04ca04cc6bd0d761b0458486bf160e014c08b891d032a13b415780e5114e039435e86bb0d822c2435f8b0701322a2c3078217000e03443a08bae81cb1af435d86c116121afc58380991516183c19b89f1022e247415784ed00a61ac41af835101f603fc04b81c9053618b432d87f50db61c9410e80e5130d08760ca854710e9039635d86bf0d822c1c08b891d055e13b435886bd16120264545860f01f60cdc4f880ff012e0d7c1a881c9053618b432d87f50db6203c3b482f506b2097410b80070e8203945ea8af10a7e1a4c33482d110bd085e35e86bb0d822c2435f8b0701322a2c307806b00da29742fe80710592228a0e4c6c10d76045c48e833713e2040457b80fb0d7a2c2435f8b0701322a2c30785ad0b3e03bc26c80db000e013489b898700d601b452e85fd0346228c0384181828e14f2077c6bf0d760a4c325409981321aec35f86c1160e045c48e82af09da065402986bd1612034c13580ef000e012c0c081370e1e1c4436d86dd0e4a1bf443a898700d601940368a5d10a601c410f844d0179060636086bb0b620d941b1835f004207640668a330056214a04cc35f06b202640c085c104ed06062de809882ff1c4c090c7e90e7d026604c817f0d761b0451985b10b5a0f3c01081c10302182c09041b5832a1eea090c6bb0d7e1b045838117123a13b40ca86b106be0d4409088990c5a0a6a0c0c6bb0d82026451986bf160e045c48e82af09da06541af835904ee068409b8713036a1b7c52e873f043a07220bfc117008e00c2077c6bd0d761b0458485470a7e261c0778af082431aec360833713e21afc5838117123a0abc27681950d7a2c24358835906a203ec0688133000e1c4436e82db0ef22af41778317068e088c10e885300ce297204cc6bb0d820cdc4f886bf160e045c48e82af09da065435e8b090d620d7c362911d14ba0be404c80fb01a204cc092871103721b7453b8779063e085c1a340998d761b041af86c5223a29741ac827703a6068419b89f1022e247435e8b0901320484578853f03021d3c39641218d7a1aec3608b0914ba0be419b89f1022e24740ca80530d7e2c1c07380ef000e261c1fd80690a8e058c1bd88530e4a2b4410f881102fd026635d86c114ba1af458486bf160e16c42d685a706be0d441e7812115a218340be8af1073a0e6c2518099098e0a6a362c1c5049e1aec360833713e21afc5838117123a13b40ca86b106c60d7c1a8860b04ea0b241f688690b7a1b1407f8097053618b444c802103b11b1635d86bf0d822c1c15784ed032a1af458486b102662e7c5cd8ba30e1e1c5400986570db61b840d5853f0f7e1ff4398848b0cb61b14232862d0eba1fdc11f48698592182c35d86bf0d822c1c08b891d055e13b40ca86bd161203ec0688133000e1c3c03686db130e03cc2a382fb094222723fbc6bb0d7e1b0458385ad0b3e2ec426c88688e9f1aec360835906a206e453b81db05b62af2090c6bd0d761b045848a5d05f20cdc4f886bf160e045c48e82af09da065402986b10b6216b41af8351079e2b440be839b073a02640dc8a77063e085c1a387770ef21b6c36e874f0fee07d432d87ad0c5a01c414d88850242001a04cc6bd0d761b0458482f9066e27c435f8b07022e247415784ed032a1ac404b81c301fe0c6c04c8853043e00b41a381350ef222a63fc8710813316c41b283630132033219bc871066e001a453c9870a8e21d431e8132914b1de41a3487186ca012c01443378b3e0d941a8833690bf0b7c55e476f8cd214ac57e472d81fe025a391c35f06b2034c13b46e5832a217a371c7110ff21bf2142c1950fee1ff436e86e10dfa1de438a80b9068e05e409941a38b62169c16485b70b7a10620c0c6bb0d7e1b045838117123a0abc276819500a61af45848baf02661834307870f15e22a2c36d80ef0e4a21d44c3411780a6068c08b80fb0d821aec35e8b090d7e2c1c35885b10b4e0d94003804b009a21c4014898713e2064c2a382fb10ea1c9c39586dd0dc21f0440b81190302229434b80970592177c08f841915ee0da425084e1091e2bc208cc6bd0d761b0458486bf160e18343078af101da2a2a08bc0fb0d821aec35e8b090d7e2c1c358811501ba046408b80d701b227c44c38af7012e193c270863705460c6c5eb8c63182a051c0a290c10cb61ffc14286e30edd060635e86bb0d822c2417d854703261ac42d3859f0636229c0b087230e561b94370872d102e060434985650cd214b457e48a786361aec35f86c1160e0a8c35e8b0905f6151c35885a70b3e0d641a88147028a2bf455e852d05b6) (ReplayFast.packedGroup 6 0x1b843b5881701ca1a5c0d085df040e045a0c1c0b3006203ec04c86c10d7616c42d3859f06ca0d440c489f1028a051c55e8afd0a52060c48e8119034612645b48c2f18a6106c1f98070823b02cc01880fb0d7a1aec3608b0905f6151c35f8b070d62169c2cf836506a2183427281c9031227c40a38afd0a5a14a433484650d26204c36e811c83931aec35f86c1160e139435e8b090c1a02cc17d85470326026435885b10b4e057c393872b0dba1b843e08817091e1a5c1b4841b00e20b241fc8b688237064c15781370c7a057a05ac087171502ce01880fb01321b0435d859f06ca0d440c489f101662bf40a38565168e046c48e86bb0d7e1b0458382af09da1af458482fb0a8e064c04c86b10b620d941b1815f0e4a1b6c38787cf026e165c01080b510f5046e35d86c106a2167c01880fb06ca06244f881470d7a2c2417d85470326026435885b10b4e0722059c6bd0d761b0458482fb0a8e064c04c86b10b62169c059811b123a072608c815f17aa1cac16486e1102e1a5c2de889a823702cc35d86c106a2167c01880fb06ca06244f886bd16121afc58385a7020203fc57b80970392046c57884710d0214aa08dc2af09da0bec2a381930d7e1af4358835f06a211f43068bd502be18ac136872502360a6a0e4c0310d761b041a8859f01f60d940c489f101fe040435f8b0709da02cc28186bd16120bec2a38193058a060c578860d17aa057c315826d0e4e2ee436e90b7023b1f0424540b38d761b041a8859f006203ec1b2818913e20d640b88145157a047457887550165047635d86c106a2167c01880fb06ca06244f88145157a060c48e816d0232047402783e105922e4a08ec11d000d060e35d86c106a2167c01880fb06ca06244f886bd16121afc58386b10b5a169c27682af020203fc57b809708e21364295862d0cd2060c305860f09462a2c2e082450e05060e17d85470d261b3432d411d8d761b041a8859f006203ec1b2818913e2051455e81710d7a2c2417d85470d7e2c1c35885ad06b2034c16f86690a4a02cc57880e701c22a2c48e860f055213b4080869315ee203c26c811b8db618b43fa865a81671af435d86c116120bec2a3819301321afc58386b10b620d941b1860d09ca1a4c4078813102e1b6c36e86e10e1e1f3c3e0872b0b2e123c43a83f700e20f7457484470886214c56880cf0fca00ec0108a33123a0ab409b40ad8b6e107a018c6bd0d761b045848547015a1b6c01886b10d7e2c1c40780b30bbe1c6454582fb0d2e182c3068af10e46046c04c80070702227a059c0ad0db61c94059811d0d761b0404c835906c600c410381f114b9047635d86c101320d641b18031040e0f2c52e411b8062026436086bb06c60d64038811b040e29743d6805d16c1046e01886bd0d82026426e40318b7600c405686db0f7e1af435d86c11612151c04c86bf160e16c42d3811b083e0da41bd8af10c1a368a08dc6bb0d821af458480ad0db601c43928547032602641b1835910ea01741028a5c806302b436d880f0f7e1af435d86c116120bec2a380990d7e2c1c35885b10b4e2b44274803115e2183434b85df0b82107c038836b091d045e20e87ad00e100c601881a1015a1b6c3b486bd0d761b0458482fb0d7e2c1c0728a8b03a603b402340e58c1e0aa412f4031815a1b6c39286bd0d761b0458485470326026435f8b070b620d941b180cf10a6039457881170c1e2a2c43a805514ba06bc08d80ed0061046e04c86bb0d8216c41b18365019e214c35e8b090a8e064c05686db0e4a21d402b807101ca2bc42d69118822f1b0435d80ad0db60394578880f0e4a1af458482fb0a8e1ac434986970bbe19a435d86c10b620d8c1b28099019e214c35e8b0905f6151c0c985a70b3e21d40af805700e2107c25084990a56317c2898afc81cb1aec36085b106c60d9404c80cf10a6203c3df87250d7a2c2417d854703261afc58386b10b4e183427286970bbe21d4247805706d2107c03840b38d761b0435e8b0901630bec2a380af8326058a056c6bb0d82064c35f8b070e1e02b448e84ed055e04ca056c6bb0d8202b454587f50d7e2c1c1b1835f06b20d44057913301be04640768baf15e209d416484e501620ab4519803f15a2001c2de888481630d7c08c8baf059202645a0836306a20d6489986bb0d7e1b0458386b10cbe0724429805514ba17e410340af81321aec36085b106ca0d8c05788530272033a057c6bb0d7e1b0458380b115ee13843e7872f0d7a2c242a3819301321ac407283390546025c08d813913e215a42cb8183016602bc58d40e58fea1aec36080ad15161afc58380b115ee138407287770d7a2c2417d81930d620d641a883470232196c31b8097023627c418b8abd048a0b6a072c6c10d76088c10f8a3314ba04e444740b18d761b040568a8b0eee1af458482fb0326026435f8b070d6216c41b28363023a047c4f8809705460c6c1a38139019e214c111821f1466223c52e40ad8eee1cbc38786bd0d761b0458482fb0326026435f8b070d6216c41b283630c1e0aa4072891d022e161427084e509d22bdc5788ad101c2085c08e811f13e2025c18d83470306020c0658853015a02c210bc099175e0b242508216815b1b0435d85ad06be0cec11180ad1466060c01f89f1023a441a058c6bb0d821afc583811709d22b442708af70b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x215435f8b0b00622b4c2eb8b87166202ac5ae406b8d7a1aec1b2859f06a201ac0c589f280d701ac2d8836306ca039c06686bd0d7616b41ff83b7079205f456943ff8d7a1aec2d8836306ca039c06688550b3e10ec5758087171d0ede20480b5809a01ea035c6bd0d7602d41db89f300d6001a1dbc365005102d61db80310d7a1aec35f8b0b15a6175c06883fe80d71aec35e85b106c60d9407380cd10aa00c4360859f009a01ac036843b14c617f45738aeb0bca02d21dbc5b101ce16b41e640e78d7a1aec35f8b0b0062008407385d70bb22b4c51a8225007e00f44908855055e13b422986e50d761af401886bf1616039c2ec8a3503a60eda1bfc0530062114c35e86bb0d7e2c2c49084ed055e065435881370e2a1f5c3f5860106fe262c221805714c62b9c0d7837b084d0ede02980310d761af435f8b0b01ce175c56985d9146a00f442a803f0b6216b41e3807706ca169c1ac83b7084e1c8c440442786fe03e21dbc0530d7a1aec1b285a706b20dec5738057043b05a44c540758a8206d2039c0210d7a1aec35f8b0b00620d942d883630b1e162c229844b10aa2b9c065803d007601d40398053146a2484531898b055a0bdc0da40e781ce089401886bd0d761ac41b285b10b5a167c1b183c7043a180c2298445089621545758ae70196102421d421d80421af435d87e70fd20874490813907fd087638987fb162230dc35e86bb0d7e2c2c35885ad0b3e0abc276865d026a18b425a80fb0439089601886bd0d7608941138a35007a2152073c6bd0d760ffc07386bd0d761afc58586b1055e2b4c274802107fe03ec0ca81350062113c38b87810f360ed43ec85b10b3e2e1c1db8597084e10fc57543b780621af435d8ad3089e008435f8b0b09d203ec0ca82af026a1c5c3c0879b076e04bc1b285b106c603440218007019601a40268ae707de31221ffc6bd0d76167c1a88365031a27cc5c38ba907c305b45e442f98d7a1aec5758a7901122e3a164c7eb050b1f5c3804221844e114c05c421d89b62be20fac8550ad628d20c1c6bd0d7621c402589f307fe2f220c0cc490a522f240aec511160502b601f892080ef1af435d86bf161600c42d885ad0b4e0b2403b81810b7a16dc0568419078e013456980070bae035406886d5186e040e62b8ba9095e2be2073c1391241025e551864f020501de0c182c90c161af435d86bf161600c41b2859f06a2014c037807500ee21544c5822708a60574204800701a206244f9809715ea18ac27280df12420abc43680210dc9025e06880d301aa025c316803108a6089c35e86bb0d7e2c2c35880e701c22a3449082a905e613b4142865a82bb1aec35e82c900ea215403b898b00de014c0ae86bf0d7a16c42d381fd04ea1064250862a82bb00c42298227032e1af435d86bf16160d942d3859f06c60d7c1a8800701aa03442948189160627cc29d814702ba2f2439285d91022228451a418185920f8402986bd0d760604026806d00d207d453185bf044208740f78bf0844308742db8c68843b1af435d86bf16160b2401885b10b4e0d8c1af85d90bae28d456981d9077a16dc20c41f58c1600c435f86bb0d620d8c1af848d1312253c419822105f2178c0cb8453043a203c40a86db0dbe1bec3f18753017a1d440fa80210bb206840ec8944891b0b2430580310d7e1aec35885b10b4e064c2a382fb02c6122c39385df0bc61b7420c8a610f820da42508da314a9060630583e100a61af435d86b10b4e167c1b2835906a2001c3a080d501a6034403c81890b6e1234531894f05f6064c2a381630e561b8440b86930cd20b7c2958180891b0d442cf836503120f8402980310d7a1aec24685e3131627cc26e80978d7a1aec35f8b0b0b5a167c1af835109b20a6c57c80970c6e04245d844dd8b7e1af435d83510b3e0d940c480310bc627cc35f864b0c9209e425284e109ba07bc5f644e183de2f7a26ec4e117a112361a8859f06ca062435f86bd0d7612345e68c0d18b2192c3248279094a13744c589f309c3051c0a290b689bb0be430586b1162616fc24586bf0d762624018836306be31a42ec85d7128a25d401e81d88917151c43a83fb0d2d0466264812680e31b0435e811900e1110e01886bd0d76178c02a898a82071af435d885d02062be21fdc81707ef1f5c395410382062ec21f0c2c9015b16c42d380ac8347068c4c28971029624f20d1c1a3139a051c55c40ad8b7a02b21e5c6bd0d761a021c0c37b083d0cde06c908a84bf097c16982cd18310a8e35e86bb0b4e167c340852c84bf2f6c1678bb883031af435d8a63134e29640c08a42843b1af435d898b0d62169c2cf86970d2214e4334852d1309085e1de8044839300c435f86bb1582176450841a3829205144f7418386c60d6408ec5b70409046e0df80e583a60f3a04cc2d303c100c636086bb0b4e0d941ac8099006205a44c340b3877a010a018c0990d7a1aec3608b090d7e2c1c2d8836506c60d7c1ac8351006203ec07280cf2266214c48e80b300e2015c58d802b14660b245b4860f1516223c08cc5fd0f5a2d82059c5b1013202cc2d3841b022f16e420e40e58d761b04010811d15e2039448e86bd1612151c17d81830d7e2c1c276811a81cb060c05986bd0d761b0458482fb0a8e064c04c86bf160e1ac42d885a706c60d6408c80ed1516057c393872b0dba) (ReplayFast.packedGroup 6 0x1dcc405402f8ce219bc017402986c6020c1a8821307a2169c2cf835905c214b417c802906fe2ab2014c3d10b4e167c2968365010600a41bf89c50116299a1dacb6507ea31ea1d9ca3f0cda295a1bfcbd10a2a323a17ccbd105a6323a156c847109e022c41d425995b22b5c2f18a4a844b26ac426421d82da006c0488003214a1bca0fac193055604da0c1c02d043e015437241818aea1aba0bfc13f01e905f622e854b0b6905ee35c860282f3118c06541638d7a0af430e866282bb036c23d414385f61a5208bc5990b3a1072081c4f10af2115c2da40e7832e015c2a2816281c3064c17b805502c502b600190d7029901c606a849b08f101a615784ed0b2e2144099402f80d200bc02580ac80d3169c2d8806900e2106c017804f015b1af435d835906a2001c06982db15861a0412f40718d7a1aec1b285a706c60d6457387a9040a298c038805d043901ae10285bb040101a601780830d7a1aec35f8b0b006216c42d6806b015a2bd427280690bae17645698a35079a00f401f8021044a2154490819708a614cc05d406980d201ac35e86bb186e038400340ad80d602b40738069000d039e61b86bd0d76038606880d50daa040a056c06b005e020c35e86bb0d7e2c2c01885b10b5a175c2ec8ad3146a0f341bd803d0042089401f8ae710aa24842258073832e01ca034c06b005e020c35e86bb0d7e2c2c01883650b6216b42d38359009605a44c5819300d2175c2ec8ad3146a0f3401e8021044a00fc42a892108a601ce15784ed103602ea034c6bd0d76169c017804b06b20d940b4800506c601cc5ae80ad093203dc135806917e102b6017804f18922f2435e86bb0b4e167c62b852902b901de08b838280d70da401786bd0d761afc58580310d620d942d3859f06b20e140358ad3089e175c27483b316221e543cb87f90fd21f443e180772122001c5ae804f179205a4624898b02b2165c2858b030a52119424c848915e901de069806b00621af435d86bf16162b4c2eb807280d70ef42e0806a80e7302c35e86bb06b20d4416d8bc9059a2b0a035c02f0d7a1aec35f8b0b00620d8c1af835903b228d42ec8bf101ce034c8488b5d00d308040f68a62805f1af435d86bf161600c41b1835f00d601a40178073170e175c2ec8ad3146a0ef40ec4073805e01ac03b86bd0d761afc585807321360f2204bc6e706ed01ce0178b7b00ee2e4c35e86bb0b5a169c1bf8b82805f00bc034806b0d7a1aec35f8b0b00620d942cf836306be0d4403985d9146a076401e803f10aa2484056818d13e602140438a7915d606e41cb8096815b01a41b1835f03b201ac35d86bd007a215401f83650b3e0d4406882f880e700bc35e86bb06ca16b41af807312420384056814280e71af435d86bf161613b403940ad80d2039c03b8c730d7a1aec35f8b0b06c60d7c077829118ea070432a81d900e602b2073c07718e62fc435e86bb06be0d6413b8c0b04ae2a32070c6bd0d760d942cf835102f901ce073802100e60382073c0690d7a1aec35f8b0b00620d942d8836306be03340ec81f481c31af435d86bf16160abc58880310d622cc409b82250e2a1f5c3f58602805f01ac1c286bd0d761afc585803115a6113c2eb84e9005e0ed43cb87e90e262c440708921055e04da070c6bb0d7a038454680310d7e2c2c56985d7005e2c44598844f09d201ac1c283b50f2a1fe43e886b106ca167c1a8813901da03a40c68ba915ea262c4f9817b0a82165a070c02f00621af435d86bf16162b4c2eb8b3100d22c4403b8c7317e2113c274806b070a0ed43cb87e90e261e643eb877d0d620d942d8859f06c60d44154861104b204dc57a892101c204e4003818d1752060c4f9817901960d1c1138854805f1af435d8ad300d20d942d8836306be00840668855005e076451a40698d7a1aec35f8b0b00620d942d885a70b3e0d8c03480cd10aa05fc15680d1000e0f8456985d7170e02ac5ae80e7009a060462b43e18b6201a42d685c1079d0f265c98b870ca62e5217cc3c9072e0be40dc818b02490f2606883650b3e0d440c58126855b05fc35d86bd0b620d8c1b28069019a21540cb806b070a16b42cf835f06a2050c0c6892113e600b40158ad3146a0ab41cb8aeb05f2021c5b780ff03722a8a156c6bd0d761afc58584ed055e01dc57c81010ad22ebc099870d103a1f1c25b8653175105fe034806b0d7a1aec35f8b0b06ca16b41af82ad0286248427682af02fd0dfe251848515e90ab603b8b390d7a1aec35f8b0b1662194c4458b3a82ff00c435d86bd0b620d8c1b28069019a215422982270d7e2c2c09786e502fe175c2ec886d15a60dfc51a417f966201a60d086bd0d761afc5858031004201a411283c9007a00ec51a89210bb20ab40e6819509da05fc09b43c98d7a1aec35f8b0b00620f242ec81d31469073615681cc87932e1c35e86bb06ca167c1a881d3008205f609c818d17520f844f9406980ee1af435d86bf161600c456985d718e601a40e9804480d31af435d8ad306ca16c41b180cb01ce170403440e780d6039c1ce406980621af435d86bf1616175c03b85ad0b4e3084251806915e9039e03580310d7a1aec35f8b0b15a6175c06a84c9000e060c5d4406980621af435d86bf1616175c1b5848515ce315c03490ee80d716c407385ad079a01ac35d86bd0b620d8c1b280e7019a)) (q (ReplayFast.packedGroup 6 0x6fc0e181d304f20eb46a148cb858a16fc79382cd1f92036c84b886d05b2221446588710b321a6a467c5c10e551bc60e780db04ca1bc2455cfaf059a3c4a3d8c1d1050e0702243c58103150ebe33f88ab08f10eb600683f104861d942cd87a50da61ec41bc83d707b200541d683af090e158421448cd860a08a41b348cb8d0e1a042a6887091932d645ab8366918f2f145e18366917b140c1ec46538ca6185226ac4d5024d200e45e87850f420f5c2108803073d099613287c2846b08d430448c58752337a461c45907351a8e47d86a291831e841ec48bf8a0611b245ec37307420e74401c4a5100522ee23588b9874212941ce42d78b8a0b5c82e48b788aa10f225bc4b7038522ce166850c8e571cac458c5c51f0122ae2a9869c914f0de423e84789147003400b86ca914317147ae489f87e20de244ec6cb0ff61e84409489b84862266855848c911f11e423b84b910211cae395888b8b9222062e290248e5b0b34781472b83de1cb42e288811ffa0fc4009872a9103171406a8c6d18e2126444048858d0a1a041988180910311dc23c84b9102221ee1dc839b08aa0e0a43ac6870cfe0c0c34e4873859a090a438c3090d3921be13e824290db036c125472d8e5a21a62e2905c90bf09e43a7485d8b8a406a42ac735211a0782429c1e109c20902428c3bd0739213e03d82290616080a426c14b01212126281847908fa211e3ee83789067035424b8478903b035424c880508f20e0c25c83b91021206e3a5859b0f4a20561ba88138eaa0f5a408c51b0a4216d2407c6850d3a0d2434d48078f060dd2401c46b0f6e1ecc3d0878307ae1d541b94801a1fa11ba3fdc7dd06e91fe6127823e8fef0f6c87d846c8fe700546fe47318a221cc2213c4270e951fc6173846a8fdf0ee41cd47e980161dd23f3c9d902251bb60ed82428d9f140c1ed442988521bb436747e58a0611ba3f1c139008d1f8612b823e8fbb1e0c00147d983a61f5e05f804485af171416b47d384f207140e047d1876233623e3c1d3036d0b5e16b85c920490b5e39687c71f920b5c79385110e1e1edc3d083d907e21f3e2e08ffc85af31b463884a509623b0c06b82910e7e04a416c81c104920b5c15d910a8f8f1f1c3b48f268f9b005436947cb8da61d9411f47c7894a18fc1cf84210e2e3c9a3e1c2d70495117e22f80cc8f830b140f047bf839e06fa3ddc6fd047d1ec61f8886e8f5b07bc3d447ab997e003473a47a9838e002c0d4479b84f2070a3bcc1c5034d1cb62e485c5204a3e040f78f270f021cb4009800b1ffa0ef46a1472d8a221de439687998e1e1e5e1ed8795894a10841cf47818a220e6c1ce8421094a1cc61ed90fb0e1d1cae398842107360e841ba87850f16423439d872a8eff0fc43bec51121fa1c3a3bdc6cb00064234858871183c206b416287108ef31edc3d9908d21621caa3bbc7390eeb005c369477387420dd2186c30d0d391dbe13c87518386070410481c50ea11dae846820903bd1da6288870f059a1edc85b908d0ecf09e43b1c1e30eb708240e1475587421d4e210839a8ea3431c0ef474f84ae1d3611f90b303591d0614881c28e7f035c148824c8e6307bc1f880130e5a0f5a397c2cd0bc91cb63ce87a721621b64395c1a90e4b077c391c1c50f711c8609c80f28e3f1f5441046e1841a1b84361471d83e20fd42f5471988d6430c1bc47178a220b341ed82430dfa1e9a38ac5db0bd11c46127824a8e1f1444237470d8f4a0f6a385c58d0d9d065618e911682b7064c0ad418388a2060a034c19500d1122e0c9848a8e070bcc42447018326439a03ac4e700e907d627381f482871ad40a146a78d6e1c6232fc6b70cbd197635b865c82c3064c0b0415f8326057a352c6b30d491a8e35986a68d231acc351465b8d6e196a0cbc6b50d2102f60cb80bc8173065c05c4137832a04da099c195026504d60ca81348d271ad434946978d6a1a5a347c6b50d1d1a5635a86948c031ae430046b18ee61ac237ec7730ecd1bde3b987208deb1dcc38546f38f961c7a377c7cb0ddd1bb63f487b08dd31fa43d546e18fd21d6a36fc7e10fe11b763f0871c8db71fcc3ee46d78fe61bb236ac8030dd11b4640087ee8b2f1f642cb46cf8fa6165a366c7d10b2d1b1e3e785968d8b1f342cb43478efa0d1a361c77b068d000e36180028d631b5c00146af8d8e000a05dc1970175060635d818082f3067c0bc46ad85fe1962110c19704411aae35c87508417066c10541bb833206ea350c6bd143d1a7e15c911c819f067c06740c9833e0322063c19f018d03360cf80cc8197067c0654169833605a20c6c199031906260cc81888c0f1b04303469d8d7a1a82333c6bf0ccd1a6e35d86ae8ccb1afc33246638d7e198a0c5c1990315195635d86ac8c9f1aec355463d8d7a1a7a31bc6bd0d39180e35e869a8bcb090c27081e08b1f1a24342456b868e165c540877e8a7b1dd41a34533868e1e043bf450d848613a60f184e18da21d8a26ec04b017e01f225bc279048512d662185c718e112862e28c70891b1b3c001448998e2113e2e28c8a889702ac047444584ae069a221c7730ded109e3e586f4883b1f8440340318d7e1aec0188b010bb228c21dac6c10d7a00c457d866d156509662d3859f0a5a1b0435e8c7b189e0dfc1da825887ff14541ed43e1852204b21e4c6770f9211ba1b2c74d0cee) (q (ReplayFast.packedGroup 6 0xaec8834795803643344ec80910f2a044a014c02911992076014881c90cb00a44474811805220420bec02902f9040e01481028abb00a42ae45b5805221921b3c0290b690b96014836685c70b8c1a482e486b307bc1ac47898a0610841f5477384b227b2373c14712dd1b3637e82408c43004c31083768d83074c0e046bf83e2077a35ec59b0ee51aee4bb89df028a2aa22d8c85905b516b651e8949028a268a017c02f1291169e49289a50292267a2cfc4710a51149e05f8042896f1bfc39444b5841212da244c2090a190d8e1ed84210f120e7a1afc2d303c50d66005875084b32adc0a2898283930b3c286411b83de1dea077c0d521c1039628a82d321a500be0a389a2805316c42d6802f01de00a42e080e4805312d408d86bd0d76169c2cf80290cfe23f429440298b3e046c1ac802f01de07241af836303b2080c36685b104b2137421e8029189d09661ac83630392080c12c435185220492077c11b189e072463d80ef0b7a30ac07785bf0b62046c2d381c90b7a10641f886bf0d7a0d44315824f005e071436086bf18e22fe400981ab0e72166c30885cd0ba22b721a8c02f01de16fc0e2847d17f2004c0f786e7113d03be638802f01de06cc2d8811b0b4e447c0d885c10392321c63d8c2b07e2122429385d706a1149e35f86bd15c6178c52644898d821afc35e8adf15ba183c54240ef86be046c0e486bd0b4e167c1ac84890c5a03bc13b8bf918f631c464388f7182223b4647825721362404345850f0a4e2a2247fc51108d91b3608d81c90b62169c1be84188c6b1e841ed461180260dd22f3c98d0d9912861d0837688d312141bb437fa15608fa12fd09f07b100be2508c8b11ee323c35f86bb0c9609e432484a518e2046c62784b504be240484d802f0a1e0b141bf435191fe291208dc11b191e23dc244411b8236072463d411b8b4e046c1ac83630392080c2e085ad121a16fc25181b112261b0435f86bd1856321c63884850d162bbc57985d91451046e244811b06a2072463d86c10d7e1af42348a5f14b617845268c710bce0df42e68a488bcf11a44898c7102360d4435f86c114b61aec3258279121a16b42d38c2b0bce294c23584a30f6616fc8588bf90b9e428a2f3c9130d7e1af423e8485190e16fc3158bf9049e09b4009863488d331c448984b502360d4436084690b8216f45fc8c870bce11ac3d990b10f52172c2e88b37077a291a2f3c6bd06be0d643068611122228e2234c9130d7e1aec325827902360d4448686bd1856179c2df8bf9002611a423e862b049e09b431ac74d182111a6615890d1226046c1a885e70b7e2fe400986350ba230ac48986bb0d7e192408d8351039231ec3608a4706ee421c3c287870db642ec2f4846907da140c1f246358026175c2ec80968bcf30ac36085ad0b4e128c64384850b9629421a8c1c918f6244c48686c10d7a16b42d381ef17f217042df8c2b0946321c638848506a211ac3d987830b96174457785e706e50d4636086bf0d7a2bcc2f18aec8237072425a8c7b0b6216b41b18351094a0e7c1ce8433042618d40f78bf90b82046a31ac4a50d761afc3248c8b0c6a129435d86bf0c92322c31c8a609227243462e491181de09da487c6db0bd123de07788f6921b23f425a490b84060202484c01b219d109e2138090920f19ac4e64905809a10241f34903840601e2480cc8b2136317247fc6c10d7a2b142f18ac691fb426c24448fb8c5a1a9247cc1d3008d1e26252846e889f06bc10143cb80260de21dad0d107ad07260e48c70875b0dd43c187428547004c3c4425f896a426c2d3859f0a51072622781c90546082412f83ad0d7e1aec325425f839208ec1da83cb04bd0ed611d835906a20b6a0e4c44f01de3042018c013214100be1da81c9005e00c21dac6c10d7e1af41da802f0cd62aec55f85d9141d0ed635e83b511f21764517866d141923e635f86bd15fe19b455a48f786b20d4416d83ca91cf43540f148c982da02421bfc48901de317485b8c1086cb0d940f142a3854616dc64342a38b7212d435f86bb06fe12846158c8b11ce426c3248c5d094a121423587b321621e0c851837f096a0a8c2dc84a11856004c36086bd06c60d7c1ac835103ca07b42fe83ed081e0de45b5848521362322309d0bd0b3612141bb82f9917211a2151c2a30b721af435d8c4f191e30ac340867f058a140c17c837f8b762fe217cc8e705f2079486481e085f3004c36086bf0d7a17f42db83ed190e0f64638879d21621e0c0d5837906ea184430985cd16090a8e62786690d821afc1ac835105f20dfc17082a315662ad42e58c70805300a45c748f58d921b1a400c50f100123b62e38c4291d3074c0df48e7838a06fa472c04d081e0f9a471c2cf0bc9238606580c9046e011a46fc169060e03d246ec5490a59236e109822b03812366199818a91af08243cd459d879e167426c48d5865a0a6a469c69311a31b243a348cf87e20de41ec847d0a0611e2465c2790381222e86a81e08de307041d7c209075b09e428642658b8a099216bc26b10d9099631685df0e560b5c4678ffd07e2222c4658c6d18e216fc83783ad1f92036c13282d90de208240f1874b0f4a0f5c1ec84210a060e7c1d784c10d351bc60df81c303a21bc21d6c88b0b920fc41d6874b0e921e9485583d710de108414e8ec2875b31bc63581e30412) (ReplayFast.packedGroup 6 0x13944d985e313d62444305861d0e3e18a634989ec8bc70a0c0a2819909ca26cc2f3819f107a063c34f82ed114a22a41a38981148a27a41fb85330f8a20641ab85a90bc61a74305862913c6150430744e5831e0a0c0a2869f05da229445485e709ca04da307c13701ce123c01180250ff5178e14182ed028a08d40cc819b06ae0d8438f89ed02861a4c30785e31366113c2d34981805a04da34fc1990d721a4652289e889cb066414181450b660d8427286b90c9f18244f444e5850606640a285e7033e20f401689d70042093c17685af031e066c2d9834707ee039c35d84e52232278a272c19b033a11f407c428383360d5c2d4819d0506260c34e84e50bc3187430d80f88baf00ac1118a11026d13962d4835703360a0c4c1869d033224d418b85e70b660d844c0860912fe1394174862712b513960cd819f1062089c27682af0d6e182c0c785330ffe172c32f42a98c5e1a92141c199033624d418b85e705de0a0c4c08689055e13b415486830d6a066c0cf88310b42063c2d98361069e18244bf82270a661ffc272865d0c5a1a6a272c19b06c216cc30485cb12fd0aa635a819b033e20c40cc8935046a16840c785b306c20d3c154864f034615bc304897f044e1a8a154c62d046a320435a819b033e20c42d78199031e16cc2d483610c1231dc4bf82270bae17642f085e30a6625cc4a186bb1296208c3ff86910cb6139415481a30c1625ec4ad869f06f6128c06d824d0c8e0572141c2ef0d6a06640cd8935062e067c41885e7046a16bc1ae818f0b660d8414181a30c121994333897f0c5a182c1138691103e208c36485330d260a9c29f895b0a7b188c4bd42838b420d3c34d82ef0d6a06640cd8935062e067c41885e7031e16cc1b0862d0c86257c07f82a10c1225fc11382cd0a7a1db414142358b420d3c33486550469291e0cf8199106e089c4e3496d8332066c4e4814712d91b9e0cc819b0dcd218e0cc819b033a218c0a38876910726040a289ea8e3f05142a389ec8bcf06640cd819d1106051443543b38d6e0abc27685e70cb908d62d483570cd218f40cf8199033616cc0d18a3b0cd6212c38f821f044e0ecc11a8ab28e3f066c4b485a906ae19a431e8ab70a8e0bec0cc89c50ade0c8c359818f0b660d8438f8533104643a43168a47149318245594a47831e0674479819f109616bc1ae84530ad613b43328ab48e3f06644e2856f06460674479819f10961acc2d7835d031e0a8415782a715222ad453f8a451566114c3328a2f0c5a191455790e91562137c38f4a458b660d843044a3b8332066c338866d0ee519ae0cc819b0cd61b9e37389ca947327d41b3490386c20d5c0cd819f120528d62e38f8094670e6c1cf83a1094a275231ac6350f6d28c6770816d1c4111861e7846108ba17f24d3c1ed0351183651589a689cb1394306865a945f0af43118666945b07bc0f04a2b873a115c1cf4a29a18a06b2213c42703c5289e38d81528d331a643424a2583e20fd412f4977801a25da511c7610f6e0904236824f144311f407b491f88aa227c23d891f08f1287e263839e8f9311b43e48674827f04fc0204a1d8b6616a420c8a1b833e066c03d4a19833e06740214a17833e066421980a2942b07140204a13833e06640cd807b07ba028a08cc199033a036408c4a1191522292507c2fb0d25282e1ae836103b1282623e824f01f1281e1d883a716512816207804d0bfa19ec1f44a0383ae43e40244999857226622cfc5490ae2167a500c51308dd253e00e8425129e1b2a158c35b06a60ac489881b693ff011c02084f108c60d9a0bdc22708a605ea371c2af09da04d437180ba93fb16cc2d783c693f70abc32d49f986de11aa194c0db13f609348808329031613144fc49fb81b60cbc091818b13f315dc23d49f78a2611b24fac4f709de0e724f9c52f0a5a15cc89049f18b32169421e49e183ee07ec17249d588d6430c1bb49d3814e0e7a3b8c04b04221dc405049d1809e10cc1f348c39312230c30349cf87360e7c27883ce939b08bc4918989073526e614a81c2936312bc23548f9a1f201040bc88f88c07180c34e85990a9a1a6c34349a7879e0e724d2ce331f7210947d6499d8a9a18f24cbc7c705621b024cac0d501e526461cd839f02fb15c40be457d8afa23624c7c8f50d25262e37b87a69313118430349879f520ea47cd498584e223f24bcc4d3025115fe2bf865492ef0ea41ba49758a4a11ea0c0c647030105f6278817c92e30f6c87d846e92c30adc2db8666929f1e841eb494d880e0eec1b34123865e048c2be818c9293067c0ce894886a306640ce83509293074c02049458336067406990fe9283066c0ce80d301e524f60cf819d0081248e22c822f0c0d24862be8186923f13bc2bc83668cfb19f4126491d8a4a0fa248dc3f107ad025e00980969233013c1f44917856e199a279c4f30cc92456277847109b1234e24d84d8860b0c1417f835306920a6c43684d88b2716242c885930cda0c64469491381b2132c23b49118582199a0b0c5470d92438c34a82d302c10aa6154860f0cb5029e053857d02460cbc0c4490d89e213fc094490192561b2412e82d10d2523f60b280f091ef134c1cf41bb8afa06ea280c5010ccd23b60a083c50085233629283e9000a11e244fc54b0aa211e2119c07f00f608cc066488f8b46059c24b80f701e6)))) (q (q (ReplayFast.packedGroup 6 0x44bc506460f8d2e113447a46098bde19aa2f0c4530e161aaa2ebcbcf0c12048434c860b0bbe06640cd819d03ea068c2f08199033624a419185650b5e0d74373866b0a72175c347460982421a643058bcf0bbe16bc1ae8199033605240a581f5034619c42b183190ada24ec17781970baf20345f185938d4a18b4332456d833a066c2f0425d8332066c5e781210d3207d40d18935062e179c305818f058e28ec168861d12b60a9c3a3892b04b915ae0cc819b12fe05144f444eb8b660d8430344b7979e12dc55a44e3979e06640cd8772896f06640cd8882889f2f3c0cc819b152226d40a3895c876701341f443818d361a0a19dc1210bea1a1218ac4c708f50c4e14980d304990aae113860084b3013420783e8846b05ec0ef40bd896e02f2111d0d503bd0886027819f033205ea0fac5a1069e19520e6c1cd0cde19b44f741cd920e2712090c121179d05ee10480a0824308d41ab85a902421a740e685a906ae1a742d0834f02571a1432a412182f6066c090812b0296067c0cc81491052291449b8453044e1ae40ce8857046a063c30581f5127614e41778693102e1f5427384e309da24c449989390c46088c49381a3054e164a0fac6270336067431280f882f704840cd8199033a16841ab85a9069e158c0d186550d0a1a74312862701f104ae0cf81990b660d84095883704b216cc1b086090242218c0fa896d09da063c0cc819b025624a429d82210556068c2b187d50fd6067c41b89c702f60664095812103ea25b42e589c68557048443181f512da06640cd812b125214ec2d0818f0b660d841a782ab0c121a6c4e3862d0b960eca17ac56d026d0aae09081f512da06640cd812b125214ec431850909da06642d083570b520d3c34d86550c5a1a1434e860b0c4a27ec31989c0850716842d98439098e311a0fac221033204ac090819b05060aac0fa855f0ac6270c11181a28443066409585b306c21ae411042ab833204ac0cd89290242218c2d7835d09ce138c27589c1138626ec11181a3148a291c15586650cce28bc322861b135e26d437382f5054e0c7438042ab8332067c41b819b125216cc2d4805300ae0e044de42838332067c41b85b306c20966229822083eb04840cc819b025624a429d818f0faa1b1c2cb881721c6453c2b681f4844318244e341f5824206640cd812b125214ec43182350b5e0d740fa860b0ccd07d60cc819f106e066c49483570b52283c4e5869d0c3618744e089af054e0bcc4c0860e825704ac2d4835703ea1a1c31e41f5825608d40e6c683191904ae0cd8121028e16cc1b0812b0c1225aa095c121028e16841a7869b0c5a04ac4b681f50242218c27682af033e066c0a3882d08a6089c35c81cd0aca063c1ab85a906c20ecc2b587d50bb21ff449f865b0c161a74373818505ea113c4ac412b8336051c4318199033a1394111895d025603fc5d641f583360d5c2d485390a6a25bc4b386250d3907360cf819b0242051c416886303320cec191817302de0c7c18d81a312a2257452284e512d625b422986e3005606e449f4121824216cc1b08a49033a048447981cd156a13b415781f5033625a40cf884b033227140c7835706c2089c229822102b20bcc17b815714fe28fc372802b089e2832110c19d11e6067c4258199138a05cc0b7831f06361b8c5338a9102ef00ac0dc8a0c82b305dc22982270ad60d1c0ac8285112e08840b6813282ef089c0bb4069844e13b415782fb00d205de0bb8171068e225c099406985f6151c229822709da0abc2b5816f00d107360fa8121033a23cc0cd819f109606644e282350b5e0c540e682ab05420a9c5068a9114fe29142728ab30346114c2b78911033a23cc0cd8969033227140c7860b0c46187455782590a82139c4c741f5824216cc1b086b9149107360908585062a07340ce88f3033625a40cf884b0332271411a85af06ba063c1a38747112e1b241898a0d005607d455782830ccd0c4e0908585062a07340cf884b046a29141898453156516160cc89c503360c8c18d81a309ca2a4218ac19b024225a40cc89c506ae16a417982fb14fe190c12c4313833a23cc0cd8969033227142d7818f068e1d1c44b86c912220a0c557854109ce15ac0b881328507182c30d82590a8e1a4a0e6c19f1096089c5228ab2824308d40cf8199031e066c2f38283028a0bb441e81210b0a16442c484e709c613b44f189e713d6073411181a306260c5429982270d210c562d7819905560a9c4cd89b30c462442189c5af06ba066441188190d4a18b4331860b0c3618a2111c5a1069e190434d41cd8332066c1898319136e13940d1412183320a0c0a2819f107a0bb42f3818f03360c544cd802b04460aac32781a3148a27a435c84530bae0c4c4db84e513d6176437282ab044600ac0cc819b06ae0d8402980550b4e04dc1038713034204840e645d78556175a327c5e70556067c0cc8145107a0bb40c786b30632175a18ac199050605140cf883d0bce08d40c7819b06ae16a434f831506720a8415782a7136e27ac4d98a4513d2114c27281a30bc618b432289e70ace1a9441087d50e3e190e30e869c8bc716bc1ae866489cb16841a786430d350c5614181450332139418a8313135a06e44db44e5850605140cf8199107a16cc1b084e5044e193a272c283028a1a7c0cc82ed046a16bc0c785331032) (ReplayFast.packedGroup 6 0x39e0348bcf0b5e0d740cc80e7028e05244e4866700d22f3c0738147029216cc1b0815902b7181c52341598c16039c5e780690292051c0cc89c90ada1b9c17d853b0242177c34b880d17c6066c34c81f5034619ac2b185af06ba056419c859282b3182c0738bcf00d205240a38199139215b437382fb0a7604842ef86971032066c34c81f503461acc0ac818f0a66056c18e844e82b71acc0cc818f0a660c840dc89a882b301a45e780e7028e06640a489c9033a21dc0cf88370242066c4c9802b02b21a640fa856d034619ac49e8b3c82b32f3c03480e7029206640a3815b1391039e0348bcf0b5e0d7407385d70ccd04d6269839c81cf06640cd896d029624e2034c06901ce2f3c0cd8969033e20c411384eb0ad504ce0b6817510f204d2073c199033601a40bb80e682030d841a7821281cf039c0cd806912d22f3c0cc8935062e0674435818f06ae16a40808669058e18dc30581f503461acc12e84b709da0abc452898d026504060ce819b00d221ac0cf8831020200ac4a1802102420d741b081458b760762099c9fb0b8a197a080c0e70266066c0348969033224d418b819f106204842d7835d031e02ec142810102b212dc331814502c61a644ad8b1705d20d1a0acc19b033e01a4418813301760a140738969033224d418b819d10d604840c786b7055e0582080c19b033e01a4418813301761be45f1828512d2066449a8317033a21ac5e7862d02b212dc37180ff020205c44af897d0d4a191c0d1415981ce066c0348969033224d418b8121031e05140ac8161868e0bac2fb894a82b3066c0348969179e048435c85ed0ad505160ce819b00d221ac15082a712be256c272815881cf04cc0cd806912d22f3c0cc8935062e067c41884e3028a160c2a1853f0d7625ec073816103461a0c0c182f301761be40cb8be311f50bce0ce819b10d6067c418802d004a008c4b987fb039b0dec618419781ce066c034896909c60bbc35a8199126a0c5c0ce886b0242177c2d7835d031e1bec14286c9068e065c157860b0cc612da0c1c199033601a40bbc935033e20c41b0834f01060214109895682c3066c0cc8bcf09c605142a186bb0b420d3c19d8654828b138c0a280e78cd216841a7819903362f3c271806901ce25a20a2c19b00d225a417786b50266066449a8317033a21ac5e781210bbe16bc1ae818f0d2a203440b881917c614cc15082af054e257c25b895b09ca068c2b786a50faa18b4273853d0cc504ce0cd806912d2066449a8317033a21ac0cf8831179e04842ef85af031e16542c5844d08a61aec2b585f30bde138c0c281330d2a206429982a1055e257c4b084b682672f3c2d0819903360d3c33480e78cda19540d14069979e01a40738145059604ca0a2c19f03322f3c0348145107a04840cd86b90d6a15ac4f685ef0be2277c04080571619039e0cf8199179e01a40a2883d024216840cd834f043e089c2d3856b0be204ac0cf8199179e01a40a2883d044e15ac090819b043e169c2f989df0be21c7c27182ed0bbe07340a1881707ee039a099c199179e01a40a285e70242177c0cd813305420abc15389b7096e26cc27281a302b2138c38f8a3b028620345f181610ace279c32285e282c31a9431685e282b30d5c2d4861d02af1a1c31b413380d20bb40c786c30e8e16340998bcf00d204842ef85b306c21804303856a8267067c0cc8bcf00d2051441e82ed0242177c0cd844d08a61aec2b585ef0be6138c2d3805502c101a60ce88f300d212dc27686b70266055c0cf884b033227145e7818f09d62acc113845302b205cc0b7831f06361b8c5338177089d01a62d7835d0cce2f3c2c2813300d2055c0cf884b033a23cc0cc89c50242177c0c7819b0d3207d40d186b309d62acc11381590a6616242738819155e1a5c30d8ab6826701a40ab819f109606744798199138a2f3c09085df031e066c1a282a1055e0a9c22784b714fe13940d1856f0266187431184e3155e151c27386970916205c02a80570faa28fc35d84530be62aca099c19d11e60abc25b82a1089e16bc48b4069833a23cc2d7860b00d20a84157844f122e12da034c19f109601a451f821f02ae06744798bcf031e04cc2c8858909da038425b83f70b0a0d1a099c19f109601a451f8055043e06744798bcf0b5e06640cd85b303062a9c099858b0a8a150437286bb155e008488c4133833e212c0ce88f300d228fc02a821f0c16055c0cc89c5179e16bc0c780e1036a1c9c1fb802b11522834099891102de12dc35b834682b716bc1ae866680d3182c0ab819f109606744798199138a2f3c09085af06ba0cf427186b50a8e01a41a182271566199c2f984b7155213b42268057015e056c3938171115204ca034c33d09c6151c0cf884b0332271409085df0b4216cc0348ab30be62aa422680570c4a1bfc37480b907fa020c04382f28c4b067c4258121067a138c0348ab30be62aa40ab872901cd01a635a819f109606744798199138a2f3c2d7835d031e01a433384b6867b055c0cf884b024217c42fd8ab31552015c2a2833d0e5202ba19ec19f1096114c11381210bbe163430042f387a210f45564157979e048419e833f05ee055c17982fb147e29fc55b85f1156618940cf884b08a6067447985af0dca139c2768aaf145e12da312ca3f14fe067c425819d11e60d741b080210056)) (q (ReplayFast.packedGroup 6 0x2ec70c40b9852202e218cc7bd0f1611ac1c58376862f38942428e1c85ef39a42428e5685eb0da42e142f381b60922177c2c510d90bae2a4855107d10ba635887bd0e1d0b9e28883da859713d407a42c988421f941f542c78a4a247448f83ea858715241b342b1a1620abe3ae90ae85571e8445e815c8553144485442a79c560fc47184285859a2264857428383de28a45164281859a42ba12ec40d06cd089e295802283eb441c88484f50731073647285c2832f140c0cb41bb87ce06d64c883ea8347007c25787f0832f0fb41f4419585ce11b20c2c2ef1201060e3598194830313d4469417783a623e20bac3b9129905c617d848a816f089c05b4163801e269a0b0c2b30561056e0028a12804b13b401241598a8e283a0abc5711229052606b8350828f0cc40c04145866a1a6a0a1c04f142d04ce16185008257036c23b4121801a0ec41bb40e788b6032a05dc5c71c3d02e606b8248816f114c05c82c9055501ce29885990a5d01a60028139111206ec092402d8532070a015c4f90ccd0096157865c804716840cc819b069e2f3c01581a3025606640cd8bcf0056068c034802302960524090802d004a142c2c3858301ce067442b82af033e20a435b85df031e17d449685f70b4e01641fe87af059601ca016c66903e900965e78023059606640cd8bcf01ce01a40118149033a052c42b84ed0d6e048401680b70b4e0bac01285390a6e24ec2fa892c804b20642ef8199031e066c2cb8695004a24ea05bc19b033e0664414818f016e165c2268453125a17cc49b40b78332066c05b402d81ce2f3c0348023029206640ce819b0296215c157819f10521adc090818f00e6169c01680b78a7214dc49d85fb125900b65e7819b033201a4011814b031e039c35b8149033e20a40ce8857055e01cc2d38121005a17dc49d407385d6087c299402d81ce2f3c0348023029206640ce819b0296215c15784ed033e20a435b81210bbe063c17786950a66205c113821f0faa24dc2d3844d0be624b2015c0e7179e01a40118149033206740cd814b10ae0abc276819f10521adc09085df031e19c42b18319005624ec29c82ef0d2a205c40c87d50a661134229821f125a24dc2f985a68057008c18c80690ac619c40738bcf029206640ce819b0296215c157819f10521adc090818f005614dc49685ef0bf624dc2d3822705d61a8a015c121179e01a401181490296009418c85630ce2039c0cc819d0336215c27686b7031e1b145f182a8804b066c0cf819910521134229892d0bde24da011c0e70d6e01a45e78121033e06640c7819b10c613b415780730d3200ac0a3853b106e07d40d1856302c201a40cc819b179e048403986990056051c0fa81a30ac6067c41b853b0c16039c43184ed0d6e063c011844d0faa1ff405b402380d22f3c01581470332066c09080730d3207d40d18563033e20dc29d860b01ce218c15784ed0d6e26f401181450332067c41b818f138e114c0ac4023833226f44dd819f106e13b42d785b30042009401187fb02660f3c3fa837b229e123c4e0402b824201cc34c8bcf00d2218c0cf819b105a02ec01680250046258c01585370a6a141c4b287fb039a259a015c069179e06640cd8929033e20b4431812100e61a640fa81a30646159430580e7055e13b435b818f005604cc3fe87ff0faa14cc226845312ca25ac2f985ef030904ce27680b78c5e27ea015c19b033e20b45e7806910c602ec015893f033224a409080730d3207d40d183230aca039c27686b70bbe063c113821f043602dc4b5894712a21b143ea85f10eda205c37386a7026502ee0cc819b179e0484039869903ea068c03489290aca067c416860b01ce218c15784ed0d6e177c0c7814302b625ac05d833f043e251c2f985f112ca183c37340bb8336063c431819f105a0664494856502b625ac19180bb089a055c304896482b7089c22980ba82872f3c09080730d3201a4283850500e23192039c19b00d22f3c0a1814710c6056c29b853512ce058c5e780690286051c0cd819f105a13ac4b580e710c601cc0418085020225420b1c19b02c62592039c19f033620b4229822700e5058e0cf819b105a16bc2d98021005a44644b1415b833e066c0348bcf0286051c41684eb12d61594073886309da1adc09085df031e172c2f04133833601a45e78147033e20b40738863055e009401181b90da6113c3b280ff04820a0205dc1330b2e181405d4157833e066c41685df031e162c22689650be617bc0c286e70a66206434a41458be6169c17b80550369050e0cc81431326039c0348bcf0242218c0cc819f106e00ac15784ed0bbe0bd43f6814509d6271a0a2c5d90d55050e2d9836102b601a40cc819b125214ec0cf883701ce2f3c43182af0d6e04842ef818f028a068c0b18143089a114c22389bd138e26fc2f985ef1246169c37389a905ee1a5419088d082872f3c03481990336068c0b18563125214ec073886309da1adc09085df031e0d5c2d487d5102e050c0ab86e682c70d5c2d486690c6e19aa0b0c02d08a2056617a8596828b01a40cc819b125214ec0738bcf10c60abc27686b7024205640cc819f106e16cc1b081450c0e271a0a2c35d031e0d84229859705ea00840a2415983322f3c03481210b420d3c28585090ac2157c4df89c30d36195414186470d0a17d448c81010385) (q (ReplayFast.packedGroup 6 0x10d621a80bb8026103c1f685c720d231b412e81ef0176350c151c0190abd02ee05f862f0546071405d80408c5f0e840a085268c5b0344748462981a23b42313c0d11d9918960df862383860acc0ec415b82b610b62e380d520b9056e0ad85bd085a15862e38ffc885b056c1a3842d0ac118760688ec28a8b034473f442d8b6e001405f84dd00f603740b280410462080a0adc347020615842e38d4302b600642e380d10a8a3b0a0adc5c7000a0f9c21683b302b60e847fe800507ce0ecc2b9838305d612741b3461b9ea616e47bf45618b8e03446a183a90ac23b0a2f3c0d11d01176e2f485db214515b62b682a30c22173c2f345d5820a42da2b6c5d50b9a428c2b685e88a8b12bc2a2461387060e842a246038532070222bc005018a115c27ec0dd00f5040e069800501aa0d1c05f83fd07660f9c26e807b0206056c2b9842d03ca03740b383670a4e010447683a1038a40747b0902d0c263f82081c0bf01a2035400283b307ce137403d815b085a079406e81670aba149c02088ed074213f408181c50afa0ecc2818a350c36180c85190048c071ce485e846f095e180a30dc6130c36095c22287390e6e42f485585c908de08fc25782790c9a3a7230dc5c71f35184e242809688af031422b80428c1f1bf440546098b8e3bfa302c5c71a21180e2e38ec48c03007c25782e886730ea4242833906ed17ee2e38d368beb171c74b41958a2206522f9c5c719bd17c62e38d2a8bdf02fc002884f09b917b62cc85a50871179e48787848bc7006400f8cc88afb171c82e44ff802e13ae84a87ac88a308b417242cb800a0b2a1fec409081e170a0e6c90503990bd609080170fb90b2e05f909901460abe199818883ff28d47b041b98c062212076c8c10f0902ee27f804480d302ec1a3806901aa06e4297824f06d20e741cf847708f628ac30683a108fa125c076857306ce067c5ba8041038a18820dcc4eb00d1038e857875d0ec242c484681ab0e46078a034c2f701c6001417a85e31c462664127806906aa099c0dc8e591ca6382c7168351059a0aba0dcc1ff0372070c0e081d9027222242be8124837309e414c848b037208fa0ffc01303fe1d743d9800308d60ff411f824102160b2a034c0e305ea178c7118999049e09dc0348e5703fe1ecc23584a5073a0e8431081c503820a4c228444f8b8a396a0ffc01321621e0c0d5844f06ee175473040e3800e388c17a82f70bc6004c127858301a6038c0ff807f07da0f2c32b878b0f0e071437e90bb038209e411f83fd1c59178e0268007081e0134071858303fe01fa2f0c7390bbb166c3d288130c2117662cd90bd0baf22ec1bb45d389920e722e5ce53090a39822d3c04d04ba0d9c21583e68b2f0fc444e45958862097222fc07908be01fa2c9c277060e03ca032c4f509e203cc0328042857b0af43334591857613d4883458d8336067c03c458b82aa05422c4c2930b0f07bc3a84509803e1b4a1a8c01306a101a60688291049a07040e180690a1116160e281aa8b07034c4cc82768adf1a2c33a456d8db61cd205dc0bb08fa0d1c17b84eb100915ae0b3807e8acb0b3437e86b10216090a2b1c89904811586257801f0a89157e1d487fa8a930b3412f4545809a0ecc1f385030842150e237878d072914fe3d3838707ad14f672284851c7914ee16681ef0a731d4413c85e48a6f191c343867f06061e7a29ac3350c950976202825c8a6710c48904531877e010a1a0c34906aa0d4c14d834087830f041ce452f897227d423b413b827204ec08f81c10a17070c284c22b03b1141e3cf8be905b514060eb81c0888f18dc2fe42cb9bf60b346fc40bb859602ec22384eb898e139e73584e58b8a397a271c0d5092e059c07b448f833a066c078444781aa20141cf8a2b08f6125c4fa85730aba0d9c0ce80f08373004c3b2875d0b361b441e5837707da0e840dc839b088e3982245ce2f0b8a38d20dcc5c50ba2185c73740bb85960bd473480bb09160c6c7198257002606e40e081c3038a08240d586210e6a1cdc84686df0c2e1744706844d859a078a0dcce690176122c18d8e3304ae09e4247848b00260f2c1bb83ed07421134146829701aa28640dc81bf03aa0b940b281ff11fa00e404041b9837201141168212896f09e40de437f83560dfc39b448f8f761e2a245c3991c8e171471f41f983fe07e4172444d889a32c40908e3e889b171c1d48cb487331724735431b81b60c6a165c3471cae39a41cc8e2300260da42e182cb089a1e2c3c3873b0dfa42ec36f83fd04ae42bc23686190356185c162866f0a061a242e986851cc50ff61fe846c889b004c1e5837707da0e841ce839b094a122c12b844c891738ac3c08e088597034c18e80b905960e841bb878721761146235846d08a212c42e28e0288a339442888e14889f004c1e5837707da0e841ce839b094a113622387b308d5111e85886d1035606b430c81c503ca1a240df89230bf90ff671585111c110fde0b384a285970e741cd857909b213bc16543999cd20134711801306d2001c06985c304b2140c30987390eca38cc1bdc257063d0d4685887830da206ac1bb85dd0c2d0d1e1918e42868b144416690be868714441ec433f8e720cf63b2831f863e06aa19dc64d0c9613d42bd84d686731e1c85d89b08647171c72f431f838a232c11f431d81a60c6e14982488177) (ReplayFast.packedGroup 6 0x1da2319c6fb0b7616dc7c143878b8e0e1a216c0d51d790e2e39485bf0dcd0e1e1c38633071601d43b683f10d9a10b21c5c633059a02ec03a87890d4e0fc4288877d144a0f641c5838f0f3a1e8c38b87830dba42ac1b981510482120414fc29f0e0518ce1c385c70c650e1e2e383868a7f0b3c0f14387870e007c03a86bb059a1ba41f8853f001a02ec38980d50c5e34da35dc6bb070f02ec1c384af0b8e02ec03a82cd0efe1e2424289b10f6e1ef484684b58dfa12d23c4cf690b7e410a1c3c5c700ea3c5c1f88789090a26c43db87b30f421e0c48d838706e51e2676f87878b7e3ca23b9cec10b6e3b123a3d0370b6e40ea35cc10902a51a5e6c58ce109ba383a150c5c70db502ee05d82a10d2d1ade06a80d11d510a862e3801f0176004c15085df0d6e0a1435d46b781aa1bd2150c0bb0e0a007c35b80bb00ea1ba205dc6b90bbe01d415085c701751ca60688eb0817702ec24282570eda0d1431946b983420da415087290d721d1a3b6c0d11d551d1e2e380ba87230e4438740bb81a202ea394c5c703de004c0688e71059a14e2150c013003e12bc39485c7054201d436d82e90d1d1ca600f801300ea07bc2e386b71e2e1c96166888a8e3f03540688e788e2703547ba470b81aa40da382c0d520b5189e38285bf0c4d1c160688e7c8e03171c79246ff8dfe16ec2db8ee48dff3b842df8f2e8df73dfc2df906a8df340fc2dd8f688deb416c2db905e8dd3035481a46e781a239da371cf190b6e3c7236dd03f0b6e410a353c0d50d4d1b3628890fd0d891b1e06a8f788d8b121447f46c38b8e410235dc0d51e3d14fe3fd86b10a7d1ae630585c2871b12141c646b780261ac43c587a707e20f5c1c386108d0f1adc2dd86868d6f3b5c2dc8ee08d5707c40f046a7a0be16fc7ba469781aa171c34b46a59f8e16dc7e546a3801e07b4849469f8b6e37a234cc0d101a63a3234bc0d11d6d06262c0818880eb035403a857c8d1f3ca42db8f248d0f170478046718b8e3f2232dc485136101d603a865a8cdf0fe4423465b8b8e034c7e4440d859a18ba1c9c509059a10321c6c393071a2752073c23701cd186e0208179008d150e1fc87fa80eb196c03a85c71bce150c00886868a87196c33785c7000a19c430d80d10d1e12bc00f8543032e0bc230dc61b0b7617047fd4693800a211c358869187da1ef445f83e88d1f3b042dd8e7a8ce301d42e386711bcd150e2e384af0a8519c633786710d0f15842e08a348ce3171c1fc906f090a1c641c988468cdf16fc51a465b8cb6003c03a866d8b8e379a335d0b3048102ee76085b70175196e2e3865b01a2198c2848ec28cc70b3432fc74b0eca12d232dc5c700ea034432d85091ce1196e2e3874b0e72362432bc1ed0e4a058a323c257067d18f60a986f30ec9158e16685628c5f23a40e986f0880b0014202845707cd187600c801f199d18664cb87c704e20b9203ac5c701aa01d2309c6610c9101d603a905c89ff002c27f44b5896a078a2c7c1ef0e721d2c2bac725214510363a581e080ff001420683b30a9e01fa221c5030b1e18621fec2cd0d990e8e00e86d280eb034403a42b39ffe16dc7fd41cd9e0e0b347d140758b8e01d20adc1c3056606fa03ac0750f9e07341c2815b081201d42b041cd839a170403a8ffc86df1f9c3af41cd86de182c0e683fd084218741d98503003a12bc23787b5074a3c9a1b7c07506de16fc2e08ffe86df0e8c23e801d06de3b1425789b10f6a07347948421074b05b42ba43a386de3b1400e8075095e3ffc1fe861286df01d4164c5bd0ac1045600e86b080eb171c03a40dd84de06da03ac0750c3902ee0688ec4811f01ec06e804080eb01d425780bb000a171c047848508d61ed43d9908f0f060b24006836f07d60f9c1f683730742350c08a8e5e86df171c21087050742350c3ec8e5e859302ec2e3808f054312140d1408f8b7e41ba03ac01f095e02ec02980050b8e18f41b787b5211e01d41f6836d07ce10841ca40758b8e0dbc3d987830f6a423c16486f70dea110c006801f095e0014047816d0226043c15083a308420e1c1f583730a0601d21d1c00d003e1c14048808d074a0e8c323408f801a171c2df808f070e0dcc2428f28811f007c38283a119be074c4748045041202a4047436f895e16fc002846f08d6140c242836f07d61084317816d1e510b2600f84af0f261ef44fc82c88c7b02ec31e83ed0766140c32b463d8b8e12bc2df85438e32121483740bb8cb602ec2a2443581a239ea05dc65b000a10d41f384210766140c1c280bb095e007431e85428cb7196c2e3861c8cbb0b340f0465b870a02ec21a83b30a06004c32bc4af003a0bc232ac5c71e4d0ebe0e083af037d193e3c482f08c8f086c3724643851a070a320c24f035518f61c58387074e00740688edf1cf605b42ba87b513f21aba2bad0cd13b215d209bc10f02260a8409b4075829e054c17680748593001416483948c670344738462f803a0e543c7879121e61c242bac09111ae044a21ac3ed070a02ec00e85c7146a004c21a838707161874793816d043a12341048709038609e4089443580261fea05dc15b068e034c51a84350175045600281148abf0344760431181a23a3a08ac0bf2132149c05183330aee04540c440bb800a0fac28185c90b8e02ec8388fc90ae215d4291861d0ca241cc25782790621)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x121406981cb0bb616dc7d78f63059a1a4400b8d250206373434cc1ed0a711a46166865f8da6197a2edc039054b00948154197854a034c0cb42a5807200940098011054a3d647af8d971db216dc12c816d059a3d8c28184852255065e00d8039004a065c8088f591f4a16dc80a900f0006121412b8350832f065c01c8025090a072c2ed85b7074a3eba2edc039004a0e947d545d18ba2185a241d02b03d716dc81641cb9e1e16dc789418583de15d209fc38f027d00e60c2803901a616fc24181cb0bb61a440f582b31f711a467dd82f91ded120e0e585a701a600e4719818501a616fc01c801b1faa12142418011001a034c6d880df1a05176e0c280d30b7e00e42428fd485f30fc428883430f3a1e8c3c190bb05f20dca2d3c0050c29148e2528503073a0fa41d083ed06e507ae0f583f11005120e00284890d22211a0c2c0d3030a120a274c3f100fd120e01c8f46854b034c79e4185854a13a40c244578f0618443ed90b10bb50f7621e845508ad0aa60698eec854b00e40698f470396034c15280391f71051e34081470d090a9601c80050c2a0f74719421981a63bd20e5c0d3007200947d641b5827e148c28e85a6830b00e40da83f101a63d0c0098ef10a221b341a182a90f3a1e9c00b81ef21621e0c3ed86d904be06a40d683cb0bd6077c10c82a50902061439e81ca836b00e424180d3007200147da8f4318120f740da8e2e8a93006c3fd4483804a034c7d4403980720fc42418699090600e41f885490b7e200c242869d002200346c780df19c91a762df83f11036227400b8ce511d2037c10486bf1b1d120e01c83f10a9216fc01284830d9a0d0c3d082cd114618bc692454980720fc434e86991dc6152427480388d3b152401c83f10d3a14441a187a30dba42ac85d870f059a1a4a274c3f109d11a7601284e91db1152601c83f10a923c9c34cc51106861e8c36e90bb0e1e12941cf84210d2b0b3435c87168a9300e41f880250d2a14447ae81ef0a911a560128f0c8d27054c08482428aff1b740a9407f86861e043ce83a1100d00e601c807f0afe00440068d2f03a623a406f81c104123614330c279116518663ca875e8b2b1034695457f807201fc2bf84850b2a0f0478d86b1059a005c3178d2e8b2b0094809445f8c5e32ca09fc3eb0b2a0fa203fc619001a0044002813f0c2a177c01c857f090a182c11d8661059a0ebc31781cf036232e4650807f08be05b40b2912b0a0e1a7428185130d0a355a330cd8d01be338a30cc005027e185401c857f090a065c30c8e11059a0bd43178cb88c33065c70682cd0d2618bc00b8cb4827f00e4330800d090610340128d2281bf25240e988e903820cb406f82130c3202fc09f89e081bf074c0fb822d0f8e037c0204661804a00e42bf84850cc23c4416682f50c5e348a330c0390afe121434980170cc119e62068c988cc30094786840d1a3d193e03c833e8aff00e42df857f20a1175e012902c8aff15fc2df80050c2a175c0068d530c5e190e1668f328c2b050c0da45d79cd20e94799457f804a16fc81644058d620f063de878b0bad09ce2e28f8c832f006c3494079800a166c85e83cb032e11b201cc3c10072157c7b64039878215fc2af8613000a00e45fb81b51c4500e61b485df0b8605b400d80050b8a2fdc7c682cd074a00440068d9f19e606ec2028005084210c421382eb041206fc0e1864303aa09e414b85e505ca0794139816500f200e407c43a582da006c16686930d5e1b2c1d28467144d184e0128f608beb006c369874b0ad90e9600d80050c9e0e922bfc55f1f0115b60f7865c8abf004c29d43dd83de0f721e0cf2707823c6a1eec0130036000c36590b1211a15d21e0cee30bbe0da42e18483002600142e2855f0a062f3c79a81b507ba384400d81ef0ada0fe46c683c1094a0bc2175c00505d5157e00283e907da13a60f7856c8913006c3584483804a3c42198c64d066215fa1eec3dd1321111625f839c85d70bac51c43c1873a00141f3843108560fa4009846506d21b4c349833f049e11f41e0860d0aba01ec01d80f88783168c33086130a5619e4315438f897e0f020dac9d1086606d2164c0d301aa3f02159c3f10d99009606980250ce10a8606a8698841b034474541eb81a63bba0f3c2790d8102ee1f684dc804b02ec2e08025146902ee05d8560804b034401282c903ce16e42e38ec083cf02ec01285f482df1c3c1c783da804b009416480bb0b8e05bc06a8ff282df16e43824025895e009416480bb0b8e1da477f85b91e4901d615985bd0b7241aa012c2c9017601d4012870b0b72157a012c07501760b2435384af05420b348578765217a28043af89d9003e13a4089816d02de171c24490af0ebe276400f84af02221d9485e89b109061d7436890b10592095c0df81c5088a07ac0f3850d0b9208343ac8757131a1b2401286950c2913a613c81c304120b3427490ae854301d416482a08d7741242db90508d4f3bf42dc8f188593171c1648f270c4f07bc2f3c2cd0cba138485742c98b8e0b2227ec0bf09fa149a2afc0d51fcd052e089814b04850b2605d82c920dd02ee2e380ba870f0e1c2dd85bf209510d631385bb0b6e179a1c3cf6b0b6e3dba05dc38701761a9c21a85bb0abd1a9e1c380bb00ea1be435d85bb0e021a9c38246bb81763b7c3898387017601d437c86a7895e) (ReplayFast.packedGroup 6 0x11aa276c55f0072151225ac03908ad10b62df90b908590e2e01c838b0026003437382cd0c5e0344663438b80721adc166853b071612141e084ab8db212d222bc0d5000a42e475d44178b8a3b4a1f7c0111b3108ce30c824283771d944394167801a0ec400b87fa811f0554119403981aa059c0dd8039011e16ec83083ef011e00e420b842781a63f0a20bcd3b0c5e0b3479143ef801a005c2cb4387a1b617a20e5c515138906ee0b380d3007240e401c81cb0072023c81c80391f8616ec01c90610036020c01c800520ba3c8c0b682cd0c5e0ebc62d8d3b039e06ec00683b1085602b42a48543019a05541f6807b1bc10bde0b682cd084d023e04780391ef106260c4858e85db07bc0ef41318742038e1f68548811f034c04740bb83ca02ea047c0d500723f0c098808f0026095c07142a98e761bf41bd40e3859a038a153c3f30bb9023e06a808e84b739742db8e6083130fc42ee413fa046037e2db9026811f023c01c8fc2811f04c401c813f011e037c0c441eb886e10bc1b34197899a10dc1cf4189a0c216dc83140df87e20622047c1670072037c3a3808f0036004c369874b091a1b740b68039059a19740a981ed0a06378412c906081bf177c0d0803901f6065c0f58e490ada07bc27f87431a52115c1f683f901be37420f5c0390397169c72b4197802617d20c4c56d03de115c3a14167804a00e480e413f8262004c01c853b0de9023e04790370b4e395209bc01b0da504c601c80d51e45023e2db903b0b4e396203cc4850026095c1a8875d0f6604dc00140398072023c03c813101a616ec09f85110d8a1edc3d0861307b610841cf84a50ed23d1a09fc5bb1dc504c604785b70b7600e47c540af87b2262c0a9403981a6004c01c813102ce28cc21080790502004c01c813102ce0f0439d86fd06f628cc03c80af002e006c0478cd5176e3bc4704842f086e200c2e283f31df235fc1c7813f06cd059e03c8131007202bc00b801b002600940b386c50f661ef485887830dfa0de41bb837b07da0fcc1d080d3000a38a467c84fd1b4d059e03c8131007202bc0128f0d055200e4098801304ae0cfc1a890bd0eba04de235810b047d02be00980250d621b4c0ca83c10e721d941bd82a8807304dc0988013011e16dc03c8039004a072c813851105ea34940b38e45015e0fb41f98dcd01a613747d788ab03ca14e20b3c01b032904fe00280bf02ce105c03d41318262121409bc013011e16dc03c80d31faa0e1c0cb4131890a07aa076c63d0485037e00280bf0bde1dc40508189213102be0768378811f034c07d82f70956176c09f800d0022004c000807907a200e440183ed07de02bc047851108da1edc3d083db08420e7c25287691b5e3f1c68082a7059617142668fd0811f00146c58ce11c1e1a5c05f81b1011d02be2df80df0a2205b4236912b0f6a1edc3d989d90e361e84368814f07b60bb405784210e4e0e7c4549127094a04dc087813109da0b347e7825b0c2d037e6c580df19c10bde25585db027e0034008801300f200e40028d9d1dc20bdc6788511059a44ac401816b14620fb405f85ef014112ae2ed813f002601e401c848506e21bfc28880d307b21df43d184a50dba0e7c21084ab1e8a16fc7e744ab8a221a521c3c38708510a0628886350d8904fe140807901a600e409f8429070e3f32214c511085111fe28886b108531ef43d38798827f034c03c8039004a3eac7878511027e11b43de83878aca1da209fc079004a00e4787851101a63eac61c8c3d027e11fc2408769095615943d383db07b21104214413f827e01e400d86b10f7a1e9c14085110f310a0601c8f2c827f00e4012807900361b2c38d80d31f563c3c288810382da0b340a9407980f200e408185bb2091040e2dd80390502169c732803901a616ec7e6803902060a04008800d070e12142eb85bb20d217146f6816d001a00e4166912b0a0600146a58c79027e41f22ebc5bb1e590e1e2df85bb1bde037c6a642818206003400885bb007200946e480df1a41040e08185a70b7600e473281030bae16fc2dd8039090a41ea081c0250b7600e48154079820601e400982811ed90bde0698f448503169c008801300720a047108d5d0b6e01a2140c0d30022004c1b482810c1612142e18ee302da3d1c6cf82cd04b2140c895428180723e242db8f8a80f3040c1c380791eda040c1c3807901a60a041e0873b0dfa0bdc1bd8fb885ef00e435d42818072121435d40798b4e388c06985a70d4e16dc17b80790eca39a470882811c650bde2d3846505ed1a9e01c85a71cc90e960aa80f8870f040c01c801b074a1a9c1c386b9890a1012353c5d7003600e424286e302da1abc4ec86cb0e3600e424286e30da6034c23e86b90b6e1a9c7dd46b98d5e2764365871b0da6034c23e8fb70d4f0b3419f80ad02a6193e127815508ce03e4097810e874b040c1d285d7803610121d2c0d3090a00e42eb864f0b6e0e947ea469d833a0d5c0cd835d04ee03e2327c0390bae0e947e645d7890a0a9679681978b6e3cca081c039004a065c1528013002200347ac8f5f1b2e33b42db8102854b065c01282a51eb2175c0698fa48baf009401c90110b6e4054242900f04ae0d443ae90af059a3c22152c0d30bad07ae01c802503d60a922ebc0251f5a1a7401c82a50b6e175c0128f6104ae193a34ec039004a)) (q (ReplayFast.packedGroup 6 0x10d64ed814e856b0ad4449425d809a16341b3825d0ad50f8610787be85130a24130c26104910e1e1c381de876711f407a416981e203d42aa8168874b0e947748edd0a1e3b6a1d2c9a10a2a144c7b34317947210fa174c0db08f10946149865081af035c1f0423d8ab605a20dec291037908ce1f983d8843b144c2af41a3a1e6112a0c1c56703050196277806482ef171c7b0417186b605da0a5c0d5111d042e35a817080f301e42e3814b015e01e4257810b001a1da42ca410b8296068405780790c02042c0d1414b80f2171c0a580131f01052e05780790c023da4300801f050a14ec36d40af80f2171c01c814b015e00440068007009a0b3411e414b807202bc00880130966366a057c2cd00f214243a584af003e0bc435789d90eca1d9c0a54079807201e4008800d015e0b3417c821d04a2375c848845f02da34bc0e988e90382082413c823284a3087405782f900f2004c7b6421d80f200e4003800d0022013410e840d194108f63178c9e843b01e401c8007009a004c086c0111b3d02be03c800d021a087411e8251007242442dd80af02da390415985bf1c8909462068d1a847b01e40088dca815f0b3428880ae843b01e40098f60815f02bc1b8912a821b01e40068013002200e438c80df009a19e2056c4b104fa0dba03cc079015a0be408641e78b8a414a086c10d0a76079c7268f6d091216fc1e0848520a1043682481e70b76043424282a9086a0f02086c5b70b76079c7278f6f091204341e041e78072079c824853b1eda16fc82884850aca0fe410dd0911bad079e2dd85b720a20aa47b6410b890a1e22056c10b059a02b2085c079202502b628880ad05d21b2c31a848c815b144405681530e361d843db824302161c3a056c1070ba901e603c821d0072225405681e70b7e388a0f3c21b015a119401c889501be0134166823d090a0c5c6b585bb09da0fe40f881670bca079c65d423d859a0f0417a86fd048609e40e08e2303a632e210dc0ad08ca00e444a8e1f059a086c1e085bf0b95086e37e86b10486005c13c86c1196902b605682510436043600d80032162043413c81c1038a06ac11e864e821b006c24690ab0d5e2764365871b08fa05b4291810d047e119c097824f074a053a128c2a90072225473485b70a763992056c2a900722254056821d89120f04166864e815b398429d85b71cb901e603c848304a2119416680ad0c9e1c2470c40ad891a42ac166824304f21b2c84686b10f7a211c236846b07da140c08483b307ca02b421081c3041208740ee805d1ac5094601c846500363864003804d0b7616fc6b18e410a7a0fe42b240df8072001a03cc48300f2037a10dc01b0d5e276400190b10d9643cc244878b0f7a05b417a884707da11b423583770a06129c22483e5084208740468209043606fc0e181c504f2428c0d5810d00b2094437240df9c7e14ec00d9023050a037a241c039112901e603c853b09051c262df853c8c9f006c24690ab0e1211f40b6864e8eeb0b341208761211a19723b8c12f01e9193e2af80ad0c9e0902330c2090cc11db688385a302d11c662598d968acb0de438c85650f151d6e08286388c2b013c30a47598b923cd23abc5c90b8e37aa3a3c5c51b8d1cf6440902e8b0b093c2c2436f86de21ba394c5c71e551c9e369858e8e3f13bc3264717852e08440e1471391423d9231fc6b30d6a19ca12fc3f104bd18e600886b08c1f18fc31c860f04851c2e104835e8e0b14ec8154703822a1ef2380c513203117d624285f4819b08dc06646ff83da36c237dc75b06bd1be623183ce8dd303445ce462d81a618b2307c60f0ced1b9e3e686628dc717147c346cd85523cca364c2cf0d8b006c44c886e8d7727dc35bd0bd0cc50aa6009848505520f02353c16d0f291a6e167886e8d2f105c7614695802a11fa295c5a90a551a4e00687748cdf05b40a9463d8dfa041231ac71b21561a4a2fac5f5146518a624283c08c33143c35882f10f4e1e5a30bc3f303da097a309c2cf11350b7e36c8428844f0d3c2d4835705be089a2fac50f08421fda0c2c6d90e7606121fec78b0f4e0ff22f7c86920c917a67eb85c51f910c4606983108a47006c0b685230919176e0f7872e8aff1714793455f803605b42bf848c86630cc4324454980221b4a291c709022513f64588f8c89d30be468244b5801a0bd2255c0d11ce50836069820c8903004433744358912386a216c51507b10ff61f8881487173db43958f8c820b054c082824280532664014432b86561a6a1a2c2cd02da26f201cc0d1007101fe7ae85bf204d00e601280391d46034c00290b900fe00e4749429f8b8a3f5a03fc005217200e4739838b00fe0a7c12b84b5090a0d1214fc00500720e2c03f84b5056642e476585bb0a8901fe1c5807f002612d4274829e85f30b342888769094a0e7c210871711ae434a14fc005217200e42a48eca80ff0e2c01c843507e20ff417c807f0686120400887a30dba42ac85d870f094a0e7c2108511059a1c5c0a8829f04810ff6002842d0e3d0e2e25a8523090a0e2c27e82cd09550e2e25a8523090a0e2c01c855f0b761b9c009825707fa0f022afc00521723ab2291c0390a4615262db86288a4700e41c5800521723b2a145c28b0a0113b671085bf1ccd0e2e01c838b096a13b42df82cd0c52121425584fd800a1ef43c5846d0a46) (ReplayFast.packedGroup 6 0x67c0cd80ff03ca020408281e304120dc43b287038f3621821b8c503046a067c0cc86f30cde2cfc02780a0820b08d401185030e961bcc3378895167d03fe11a80230a06067404c85e50e961d2437990ab02a6041407f81090da623ac478837108e223ba1c9c6e518022d3413ac04d00dd047637280d506ae0d3c16e80230a0608d408e8c01182e2edc00882d30abe2ddc0a18c03003e1b4c3a5809904ea07b45ee411d8e020e4c5dd805306ae0d8408e87190b6e2f2a1c9c70107261b9202dc80910161bcc36c86fd02a20784082805b0da518f633a880910161bcc31e85488727014c011850306ae0d842db85bf040a1c0c38c8bf303da004411a855f1712050c1c98c3a8e330fe40f88a3c8e0708d40cc819d184607c42f2899f01fe22b2380c2cd059e2f62374c1ed03bd18d60808361069e084c025858c8c0f07141d086208b3f03542cf443b8b5e066c2d4819d087603e2250c19f03360edc17a443b8946035424742ad8b5e16a489a4235810e2eb20a4c701006904665a9800f17c9021e04381490c0d0226122848e810f052408c4085833e06640cd8087055a021451b805512a50216042808913b9089600981aa823308d40cf819b02320bd4112804d076e3004037c19f03361634037807a844b08d408c8225180218d411a8c030072128421d4635846a18d438c8c12844b08d45a68119180e0bd428180fb033e06640cd819d044a300c0a180b316ee2c8c00a80090d621ef437480f3024e11f48444225846a2d343b38bdd0e0600241124703846a301c17a819b033a0344079889508fa2ddc381846c8ecf0d5c1ae819b033a06840688601891e36fc079422592922c8a0a2c19f0336020403d804d0289046611a8119180603640cc819d024e132c11244d586ae0d3c2928600846b135411a811901b206640ce812505321d9a26ac23501b206640ce812709961352386c1010101193e13b848e8b3f066c0ce849901e513562e48c88894306640ce8299004a049211ac235070a034421d80d10332067414c8124887716bc2d08199033a135211ac2350336067406880f3091e11f41278199033a04940938279094a224211acc330c6a10ea113c5a1044d021e0cf8199046a021c250805d106a022c41f44a1833e06640cd882b011620a2043c199033601640438057124908d611a80570b3d08d60cf819b1082017441741018942252408085a10b6610e411a8361069e084c5c68c41166a1c3463642358942067c0cc835706c21df4051410186ae0d3c32782db004616842d981010efe131c1cf843d0842140c62683db0f4e1b6425081e5033e06643bc800504691dfe32782f48c6b06640ce80d109a6049a080c6350202128406a87788c6b0bd42d085a90a5216842d7814909b2040425081e5033e066c1ab836100460b1431a839f0ef216ec2108005040a01ec1f690f5189918d608084a106ae0d8431a877d809644c23bcc35706c24244898464f928a1282080c4a1128a0402112c5c9182504061ae834f0202089414d81c2844b089417a443b98c2171462a4225894204042d085b3023210ec3b38949023217042d785b3079a193c11285c717091d9e62285c518691c662e28c088e1b16bc2d085b3070a0eac21d83cd04491b3e3d286ce8e031b54357464f8cca307c1d58b248b3f06640cd8955010a24ba17ac5a10b520bd2250c35706c2080c100864f094216e40a244a1833e066c002807a85eb14a430341458c9e0d841ab8201033e066c03d81e506c20d5c100859f040616dc025870d05ea1b942fb85af033e066c2d4819d01e611f4251870109421ce4021859b06ee199408c81448d03005484a87a8894316bc0cf85b3033a0e841e78a15012d05162d0819f06c20674021839b073a189421084c704120514340867f058a140c0ee90d30e962e9c3498b2c85eb16842d48bfb17de2dd42508beb0a521214303814905e912860cd819d01e60d740cc8357033a11f4247827705ea0494093824508e2008a17ac19f033a2e6417a848916421e2c25080428e1b0d841ab82010096080c2db859f0b5e16840cf819b0b6616a40ce800d00262c845f7804301e60f1c251888d0e13131c2e28bfc8b3f193c1b083570402080c0f2819f033a2f8450d800500962de42cf8023058a07843a190b10e02002c2478b25049e1de402047018cf206b22cfcbbb17c216dc61685e71802167c3bd801b02922e822cfc503183a2f842d7819f033616cc0ce800b164a010c020848f01e60f1c0e2824f0b3e069c1cf873908421c32372c5a10b5214b40fe4679849e123a2fcc35706c201bc2fc820484eb09d4247448380221fea112c19f033208920fec02306ae0d3c17041b18b5e066c2d4819d091e03cc13a84a280df01bc1b4864f03fa287424181010c9e06c40df4665940e2cbc1d48c34844b26ac1128845011620e2112c19f03320892327c35706c217e410146358b42067c0cc85b30872028a303c357069e180616d802286c742f43d283628bab127424f83668b9715e426c45958aca070c19982e48ad70a4c2b244f38cca13cc27c84768acb070411581c28ab7075410781be89f713d427d8476819f08dc067453d89de154c1b344ed809a14b2253c32f0252061a22fc45f1e121c04806445f88be408428a8f0a88bf14442878f1488a3181c2fe444b865a1142224c04d2171))) (q (q (ReplayFast.packedGroup 6 0x199202dc5a90b6600bc614805b083201ac009800d0b762c82035c05b0b5216cc017841b185201bc025805d033a066c00280f308fa0fb4423405d844e08d202dc02f185216a42d9841b08320d740cd8357033a01bc002805b05ea123c079849b0b7609da02dc5b30b5e067c2d4802f08360674614806f008600141e38041038a0e841f6819b128a123c079824f04da11f4156862117ce2fbc1b9870905561e12017c02f1851015e02e8150805f00bc0098011001a015c02c8b4912922c6202cc19f03361c3202bc02f0022067c0cd8057016a088202bc05b09aa00bc008801301fe2d2401c81b0805f00bc1b0835700b2014c11a8bcf02da01ac02b402f80b600bc11a835d06ae0d841a780a116e2013c0a18919123a2efc28188c7010b12bc04240a180b2014c02d802f046a066c0ce80a1000a013c07e8b81015e2ddc07985af06ae16a40ce84a304da05a207ec0870b420d740cf819b0b660d841a7819d09aa14944ba802307ca084c21f81c3072e091402184a88143016c017891d18b600bc05081431719028601c802f046a02bc02d83e9123a021c2d785a109ae028425884af188a300c12882930cf9028601783e90a06016411a819f033202145be846f05e21edc00b908d01422ca44a482090dd22f92042c01f05e101665b180ff005f067c0cd802f00b21c345a14059805e08d41ab834f0202015c02c808501fa1ac436587a7211a2f041ec850300460b1416d81e1128a07b45d94059805e0fcc5e0405780b2015a042c19b033a219c0cf819d115e01544134059833e06640cd8059125a015441d4059833e06640cd805d00b220a2017c085023a04040a285b70b7e18e43d38199033606141f982330a061444017807103da2faa0c2c19b033a312c5f3848114121a8a0a2c085023a18e43d3819b033a061407c824f040e1a8c5f381e90289081e0cd819d128a265417a41e997f61a742428beb05d22f9c2818232830b021408e86390f1616bc2d4847d0946120406a818507960fcc62881ed050a1dec6024185908e0fcc5f385bb189505161f98846823b067c0cd810101022d8a042c2350b420d740cf819b06ae16a41b0834f033a005c0808081010a047416280230a52051458c82cd12922d34889886d049e2504020804308fa181a0a2c2c50332066c1f985ad0046140c11a8017059a08cc0f681f10f3a1b440a28207164105164a48bdd17e621b42db81e90626093c5fd868917fa194c5f74085833e066c0808081046a005c0ce8b55165a25245f381ed00ae03f4042411d833e066c0a28101010206641ab834f023a02840518209084206141f990d30a06144401185b116ad061610483b4823b067c0cd8101010208d400b818512922c641f9811d03e2081e2dd8b32830b067c0cd8101010208d400b818516322c841f981ed023906160cf819d0082010c0e283a1033e066c080808116c60fcc1ba878b0e762fdc0028357033a06ac1278168828b08d400d8017033e067458e8b7f12922dd41038041008607141d08185171216dc0a28b3f07e618443c5843b0e7619020a2c0050289061611a801b002e2c744a48b75003e2df45bf818507f9081e11a801b002e2c744a48b7506ae0d840ce8a1b167e0fcc13d85b7040e2e240f988af01fa015a13dc94906ae10ec2c18006844f005c00d8b1c8443004c11341a38a2a157a042c0851049015e0cf81990336268c49280571069016e614805b0dc9047611a8199033a078445789a3023a1d2a0bdc1ed10aa058a042c19b033a216c02b88ae80b7068c0088085046a016c110817b1719088600d88e680b7016c10481c3052607f664485c518d905ee0d18085033e0664027817b0286310400883208347021402d823504f6068c0fe8b3f05ba2d4c00f86e50442239a190c235003e239a16ec1430dc907f62d081fd0b5213b4037427b8b42067c0cd85a90026089c0fe84ed00f5089e4a28b48834708d400d8085033e066c5b1808103ca222a042c05b058a008c16e85a10b5213b4296827b009e0f8c16281a310da093c11a808505a62db45cb801b128a1a8c1134085849e2d0c5b88085128a2eca042c01106ae0d840d081ed040206b4042876b0e690b7602d82c510b2068a13dcbbb05a630c2113cbff05a62eca0f4c5b306c211420d1c0230b4214aa08ec0fd0da504160d186ca80b70e4c38c811d06ae0d3c16e86e500b603fc5b38b6d16860b3c0118503020a078c10483710eca2024857856f169216ec5af40ff833e066c05a405b846a0e4c38c8357023a0d3c16e80230a0603fc6168bbb18621c0402d856f1846063c2dd8be0831f07b42f340ff8dca08d41ab834f05ba008c281801101fe2f4c166855f112a2e4207fc6e5044e0d5c1a782dd002208d401185030e02063c2af80ff112a2e5a0c7c35d06ae063c58f89490c9d063e11a86930eca19e412040ff802208d40118503033a18f407f805b0abe1ad434681e90cee063c379854902a2054c07e805d11d5063e11a818f0e961d940f18861064209ec370439386ae0d3c16e80230a0608d40cf81991802305c3728bb707260b4c008855f16ee013c0a18c03003e15243a5817b03c51c6606a8226823b0474113427591ae218208ec0d506ae0d3c16e86e5023a0e4c3808719168609d45dd4719833e066c38c80b516a11c660cf819b0e3202d45b647198046) (ReplayFast.packedGroup 6 0xc04006836900da171c67c844b04431714683406d81be0014006836900da171c66c844b0b8a339a036c23b092211bc24781d1082a037c002800d06d20b342e285c70b76129c036844b1a4501b6025800506d2353c65e8d2707e20884264892119a212a40b6816500da141c4de44a788de0b340e781d1001a093c138824100b61d848468763052e3552248c0df082a0134002800d06d217142e38d330896346a247c0df08de00140068301091e337c2508cfe891f00342e2848f0922339c250c1c10cc206fa248c5c5091e037c002800d06d2112c0e081bf04f208242e388b319b1123e06f846f000a00341b4848f063a112c2e38cf8891f0c046834415801a004406f8c9f000a0da420a844b090510560068011082911ce23785bf08e6037c002800d06d235142e38d25089617146ac447381be11bc006801108e6328c69e8d45009a34c467285c50b8e3564692831d09d1120e2e28ca488e716fc23743fb801a34ea180c7b104d610ec125824909520c9418085b50b760fec0db81bf03ee1962237c01308a300346794221800a0882225c4c704430e74110860c82df14443d290bd02dd10fe38b856500b50cee099833a863b09ac18e443b84d602e220fc5c51a4d106e2e38d4488330b3c42944159932171c64f440f8b92171c6a343fb839e016a1e5c5bd02650ede2bb88d8876b05ac1cac4a502590a261ca846707b50976144831d052615ac126825d03850eae26380588203013408043a7809a03fa1c9c4f90e3d0dce1fc897686e3095c00781ed0e990d9e122888486cb0a3414b80e2818f08dc0634361873a06d4093813d079d0d7614c802d11b204b21abc90d0c190d3e0e28224867326e414ac29506660492190c321074e2312190c7d11e1904ee09d80f501e626641904307808e010423183c6857304e423c847701ea03cc26283070a9e09dc15c80b4866f164c07a4321860e09da18bc503114d0c4e1aa835b04ed0c2e2698299025204cc326402b899600ac48942f585ea3acc264901685eb131c2658e9e85d7237c07942e58b2203ca02cc05908f50b76292847881c3002424640bd861e03da02ac0e100aa02f2163c34906aa084a161c65904520d2410942c1877a0e6a156c49308e60e0c1cb8479000a0fa42f642ab847226220f4c1e91afa07c4770407b80961374185807a84ff09ec7af81f11b2d09ee0f781ed1b91097617e832700b5008e196802284a3124402e4235801a00446494227844633dc67c83a719fd088e4c383ab07623e52110c4f708ed081e0f6800f044507f6253818a82bf0fec0af41f98e961bcc0a841f383d63f4c1698ef283d70b3c1668f3083d307b40f78d8a80cf019c02041b581a204e409341b185a60d920cfc1d503ae016a0ceccdb1a5a33bc698862719f5066e86381e083330d4c15c8168830b09341248d9305fa016a014c33709920162011c023005105f6011844a82eb008c2ea4145804614f20a1c023062d04c60118594823b008c0f5411980460baa080c023036903fe01182c681fb008c0fc40e38046278205ac02313fd02be011817c8143008c0ba408980462072043c02310c901be011881080d7008c13f405d80460d9a02dc02305c90166011839f0ae628ac23b852f058500ae14c81c10c9a0b0430f802a805f003419c402383fa00bc2cf8023005e021c2d785a106ba067c1b0819d0526070402c84d7016625140ec4059852600bc2d7835d0c9a16f4333402386ba00bc2e083570b7a09dc247802f0b7217040cf819d000a01640e0804104f2016c0118c0e80b700bc2de8c8480472fdc01182570e9e0dfc0f2858d00b6071c5ad81f318cd016e58c81f316650166012802f0b820d740cf8361033a07640598c408047017402d802f0336067c1db8059082a008c00289028047008c02e802f06ba066c1ab819d0c01008e035802300ba016c017819b033e0edc02c841512060014044805b005e066c0cf83b70c6a070a035c05b005e066c0cf83b70b4216a42cf852880bb00bc2cf802f00b62514250405b80b61704017405b805e067c0ce805d001e002c5ad805b16310176017835d033e0d5c1b0834f033a444c5f780091642016e05985c7023100be02d802f00de103c0358143185201745ad8b850022028405783a1143102be11a8c2901c600ba050cc29046a028402d806b028601745c2801b005e01bc2078b5b00221b2c879816d0b5e16cc1e78b2f015602ba02ec05b00d6050c05a83a11432017411a8c29005e0fb40b3805b00de103c0cd819d16320044423847d007203ca05ac0b5046a30a401783ed02ce016c037840f00d6050c58c805d090502d60ce836100b600bc037840f00d6050c30d81c518520fb411a80b50002006c1ba8b3f0f16252439d816316e902d602d802f00de103c61483ed0ff6004c0088949169102860cf819d01422c7c0218c2900b600bc037840f1686004411a806b028604c45b840af8ea60232050cc29046a00bc1f68167178d01be614805b0b5216cc017841f0b5e17e42d0825c80d7016c0178c290bf216cc2d4806b083e01342c6406b814200bc035823518520fb44a4806e8143067c0ce89fd0142010c50540a193fa01ac614802f046a0fb40cf819d009201be5948167186901ae02d802f081e30a4035801116c501ae11a801f005e30a41f687fb185216cc2d783c71432)) (q (ReplayFast.packedGroup 6 0x5a416d835502c6071430d43118c6601d400986b085e735142db8d4085b71a7c6f242c98522046215bc01500320a8612d8615027d09ce06d847705e618ac15b864509e5098636586b10f421e2c467424d88220e0a124c24d0491083619382c705b5081e0cf81be830b081c391816282b73d742dd9022823315940128261030901563e18249004f0a1c02d402581a6009c2e08055004a3d1a03dc3bb09720e72012c02500f6009c2e080551ec1023e17c8e1a80f7015401385c11f0209cc01385c100aa1b1c047823b00aa009c2e0807b01970be47b6408f804e1704771805581a6023c01280551f59023e06981190196023c02a80270b72056c3168e31059234042d3800b002e11fc7db415b81aa0344065808f00aa056c2d3820d1f7e3ed41888cff075e10a2106c055011e032c068815b0b4e340c27f87ad054208341b1873882b738bc6fd84ff1959032e04780551c66015401383bd01aa0e6c2108851094a169c06540778b4613d42938076811f01540ad8055079603441c7851100aa009c21487810e760df41dc83bd011e0c443d68cc0811f1bdc041800502da12240a7808f05950f2e06a8426871f01547dc8fc90b8a01ec7eb433180362322165c00b001e325210cc3bb0889061e49081870b020e7a0adc0270b723f3208cc21900ab009c2de80551e66015401385bd004a40b402a80d501a208ec01385bd02320b2c03d85db1da209f484040af8386056c312834d053501ee0578431004e123c0ba85a70b7a170403d844b062626641c18277077a0bee16386248597418c17c90508233009c2de85b920f5015602a8f2700aa009c2dc862720d102fe00a833c80f7009c002848f015e10c4225811907d20e0c1dd83970922157419883cb01f1015602a80270b723cb406880d50832015412b80270b72418476582f905f641246a585a7091e02bc21883bd1cca05d400d83830d4610246f640558832189c12b80ad01a2009c2e284ab1e6e3cd41ee81970e2e015427f800f19c636341de838f017e0b2c3eb811d033e104c03d43dd8956009c708801b0d4613fc6c68ce3077a21441c7839b099a04041ee4419804e16e4012902b004a189c78843e7877a1e021b1c51106c50ebe00580170d610bde221846c82270d2c0ec405583de0152056c1ef0831015642f8586804f035424385a10b2616c41f38591007216b407d801b1fee3c0c0b682cd05f23fb421584310232061c01380ad200d009e01c8f03059a0f9c2c8816d003608ec17b83af0412070c13c85e501da090c28185130a0a1d7c3b29009219a276437986d30a6e0234089814d073a009c02a84670556114c4f242f780360bda2d8c4210b2516be2e28fe28b2700e401285931fc202bc7f6802500723f8478182f9090d16b601c800521723a6a19ec0030da642c419e45958b8a401a1f3c3e7090f034c24343e78b2a0f9a2d4cf4d0b763f7a2cac0390b2a16842d38fec8b4300e40128fe08b2b00e401285951fc1167e0058cc28b2b0be406a859380723fda2c8c0391c7516360078d6085f70bec3f4873886cb0bec294873885bf0d940e0409985be0262243c0391f3d00f6051803d0df10fae35386ae87cf00e478140af873600141cf83eb015e0f9a134c26901ed120e28c805c849b120c126409d813a121a08bc54b022e14b22c1c299025915ee1f9816685f7071c00581aa85470034151415985f60562032c00500c914f606a853c8aef034c12e4235802608d2276c01306ed11ce069847286070c0c276457181b200a22b7c64d0af6192a2b5c9cd037d159e17c8ff683f30b340fc81e28a5714ac0f681ef1acd12fe16688e6816b02d402144398af2017425f843888c713c4231805c8aaf004c4a745479da23ccc802807920c5032e77a8fb90e623f0a064c4bf00b902d602e84f50196032411b80b482bf171c838415982b2151c0af432b8af60caa28ec54b0ae20172122c24505fa1e7a248c5730a3a10ac02e431b81b61e9c36c879d216207bc388429386360a4c24845558ae2136c2d1852c85131ac43c987a705120c62172c297051a016a134c2e508ed098e131826900b514f6136849b01e914ae6ae81f11c410abe6c18dcd1b4e37243138d96814b04e402140a381460abc052452980161f32283c6eb0f06018c1bc8155144102f62de83830b72155c43880bd0d4113e62b386b3116913b633d899c89d3036414884d589220922200c40100b9129e17984918906425a247c42b0fdd120e17e8d930aca107a239c2670f8503fe02780fe88df11ec23c821f8982124c02e403187e200c41ec4055843e0152225c407080210c4050844500b9107e4cc805a87ab0dd43aa83d4882b09e4291440f873a172c1cd43fba1561fe2123c2e1048d0a062a8805c8443155425140df84da0922036c00d00223284237806d08e6003414080df0442337466c848510060fc42dd8ce0844300342378221063a340c06f828100da11cc237800d07f60be415985bb1a41037e00680df009a34ba140c0df009a00342f8840f01be012c239800d0b8e32d466f84250501103e036800d0bf50886006840f00da11cc06f846f001a004420a841f00da037c0068221089601342e28d3f1a660be4673444b801a0044241422188de037c002800d0602088220acd37193e01346958cdf056616ec6a0406d801a350c06f800508de) (q (ReplayFast.packedGroup 6 0x7d42648253053904ae06d849901de04ac2aa84bd098a14b42d2889f0a9e0e0c39083cc86fb036c0fa849901de227c09584c10a590c6e0f783f100260c6a177c24f05dd0d7602590dc86370c6c1be83d908fa140c1744339878a0e720c5c1c301a223dc2698397000e027c2c0835c824b42e409c888901a2012c19c812509a2062a275c2e500b614d40e143b382720eca266c7dd02410ae606c849905710f16248839a8787036c014432f898e11fa04ec889036a0cbc04e839e85030f141e140c388aa0a02020c0c303aa010223ac4c901b211d2255c02501ed124e72f9041084a4092248c4b90239121e0f688e283fb07bc0f68dae824f07f4093446f877e01721dcc649122e194211ec30f04790e5e269812c85830b044288431072d07d624c848707060ef40fa439788560e5c0ba838283eb100c24c80d5098213241c183b9072e11bc02e854f03e9121e24c8804855b100c156447f81b60162201c0250a5d0ab6247847f080610c41564483804a0c52129c401093203542a5857304a511de23b82cd05a63ec223bceed059e3c52200c49901aa11d21e3c45d078d087e23b84c1097210042158397043e0e0a23bc7ef098212e4200847688ff123c23bc40307c9118e2318ddf03da3dda231c1f103de3662225c0250965028e02780a308c60e6a03bc4f109de01da222c49308f1110e0f7819a884f21d4195880e8193133406444198b1603da1e1c3c300b9100620384008827131c19542ad855a01720fac0f703ea03ca1d6c01107f20eb21f7c01307dd102e0f8865c8807147c24143eb8816100c02e41cd839a0b4c1678eea87d3071c0cd43dd8b8a3bfa1eacd110b8a34621e5cde30b8a37721d6c3ad0d7d0aee15d800f001233aa15dcd950016325a0fac2bb03e900de00a80368793002c27543af839e074402d4185a12a06121c7c1ed0e761b642ba438d82aa02021c4c50f059e183c167850f10fe18ec1e4437f9d4a1214750437d86f218c43c2824f211a1f044364351a19618c439c847d0f4a22f41744319871a1ac418c43118a8e3f520d3c1ef034d092e01288e904d61f1c356824a81f3094407c85771b610c0e00d822081cf1f8c1cd8025000e029404a80e685430efc1cd845b0089096e2e28df284a304fc6f9422d804a0162115c51f0a3209440954221890a12c43f8413f8b8a379a07cc0f9027e37b42dd80131b3d03e607c813f9bda16e46de40f981f237b42db8df081f3088409f823b04ae08b407c81c5038e08ac3f0875d06a211f42428de10b8a07046e58025037e053c2b8832d194a0a6c4cc817e84571f4c07cc0f908fa0a8207ccded027e088411680f904ae06ac39b90ab215e1b7c39c825b0ba2009423c847707420dac11584c70736171428187a50b36009400383e307aa376212dcded027e088411680f907620e8412b81ab0e720dfc13c85bb0b6e08ec12d82a19bda04fc110822d01f2095c0d587370dbe174212dc025090a371464e839d04b604ec6ba40f98b6e095c1bf81ab0e72166c23486210b7608ec6f080f91b9508ae1668d8281f311f4012847908ee09e40e081c3098e15c411585c51af203e42808007066e00fc369839b0036027c6b640f988fa07641a08999220a082c07c425b838607040128501000e0cdc01f86d30736006c04f8d64845b171c09f42219bda16ec6cf41db827223a40e98092832703d407889f5044105e601284790b6e092c18182728127011c0208093045a05e20a7c025075504fe0c98021027e095c0a78240832704fc6f285b91b76008412b875d216208940e284a11b11064612b80ac829f0b346c4413f9bca16ec6cd40758322064c0a7402180421b6c150825b071204fc00e84250c6601d400983110d62076c37a828985120dac18c41db80421b6c150825b071204fc212801d0c6601d400990a70a060e8c3b28739004a11ec252868f071e08240e181bf04f2071429190a30ee6076c164837c871f1abc866884d11cd0e26150825b00421b6c1c4801b0ee60b242b8868f0d4a0be437a43898c6601d40098389071e1a9425f868e871f0e24150825b0c6601d40098119059209e43b983eb0d1d0e26347838f0d4a0b243b98209038609e401086db0542096c319807500260094291816d091a1dec25286dd03b601641c48152871f08240df81c5038609e4319807500261b4c39c87650dda428a1c4c5110de90df612186a48623008436d82a104b618cc2ab807485e7009484842db81520202150c0210db618cc03a8013004a424416d83f300be04fc179859b0f4a0a841ba838907ad0bce39c874b0cad017e1f9805f0bba07143a581bf04121ba2150c63300ea004c369405f87e617840b14021804a008425982da8043008417983110c6601d4009802503da017c34782a10ee60b2435282cd064e096c00e813f0ae21bd41e0847d027203d412782b78cd6432a150c01b003e0a8202fc63303da01d4009802500061b2c35190b1211a093c0b181c5037e08240ee82c504961a94166868e804318cc03a8013004a008415b832704b60d8c02682db0d1e02ac0f6837d0d4a0b2408c828700061a8c375824f00be0554254437d83da0b3400186cb216242340b1872303b90d8e012800686230c4412d8327804a2252188c6fd0e7618cc03a8013004a020c188801500360bcc3b982c90d4a0c7c12781390892) (ReplayFast.packedGroup 6 0x3e3c1e8819101da09f47c6430984fa0c22086c10d1ea90d86009900900260f440c880ed04fa401a18dc5c51a910c260c880ed82da0b4407642fb8b8a3e6a076c51501d909862ca8ffc82573a0c3958e7c8093098402482a102560afc1304055850e0a3c02a805b06120d9a150c0db04920a3c23f84c1097211cc0bc819f05420172095c26101b60eac1e1812b082e098406d83ab07a20bec0c8412b82560982024c26101b609241478049061f0afc13582d70f8e0bfc170404987a2098406d83c3075601240c8841704c2036c1d582fb8602139a14fc35505f509860a78261053e139c2e0830f0b760c6a187c5bb20d20994838429f861e139c14f85bd0b6e0c6e2b8831b0036105a18dc5c5200e060483e429f853e139c2b88417026e0c6a187c36109ce16f42db85711ffa0c3c83443619f920984273857106c216e4834872b1f0a3b1c09b81a886c315c41b08fff1ea60cfc74b43618ae20c3c0108ec3045a12941e881370c8e3e1413e852303210c3e0c48181003639ea130c14f09ce0d8400d8261053e15c4747426186c2006c18783b907a21054129c29d099228ac21e858104a6098220ac01b0b8a3a741cb852c877301242b885c11d2d0c3e1b0801b07720c3a1e7c8e903a60b3c37843b98ae2105a187c0490b7e006c18785711d910c3e00a801b061e16ec1dc430f87e2206c1e78d4719960c3c35e85d2861f1d94404830e879f23a4104853e861f351416788610d160c3a1dcc5711d810d861b083b9053e01242e08f9a87730d841dc8483079e17142e0900a879f1b4c18d85bd0b290ee61b0804909061704800436186c20ee42cb85bb0b8a41f21dcc5bb0b2e41a21b0c049053e17142419084863717147c686472101027600384c9013900d62e685cf00690c3e31d8672860311fc25384a5082906a60f781a884c328ac13041258532049215fc0d30601066615f81988577166423042b581aa0ee2125c5bb049501de2d5807680ab0b6402a42ab8b7e3b8a11ac235057502f601280bc81bf034c06f42698022141a130c0d106c1080606a826883471b8c7c9418180720982095c0db09aa09e423f84e907a212940c88ec30a46397a024c1a301b60f44274847f09aa129413c8191009239ec2918e1e80930f4406d84d5051e11fc26084b9075613a4100839b087a27c445b845b08b227cc174812b0c160ad40c08049038a0754131886d058a110c010412b81b61354147828708fe130425c83ab09d204ac1cb85c301fa001c2fe80510c6e0c3c040412b81b6135414783ab055604ac2e142ab85560b1c1098229088d0aae0df862306aa08c422342018402182c2de802106363ff2100c20101b61354147828708fe130425c83ab09d20aac1de83bf0b860174182c0fd113e11842fe42ab81b61354147847f09720eac1e8812b079e170a100c2ab0ad503f618280fd040208a410344618a9a051417443cf879e169429b81bf0c4608c41aa84608a6f0f3c2d282c7042608a4230c63708c114d60cd81ef0a5f07b407c42b5856a14f20d1c571034503961ff80e50f460824855870283473f241e881911d86068c06a83ab09cd068e16681a320e514b666880151c0d149e13e84868a3f1fcc66141ad83da06b228ec51d195a006c660451d802a005c6fd442f885e1fba28dc2cd0321141600782ec8a0342446f044f383da1dd2278cfcd0b6e3f52277d0911ba9134602590b8865719fc1958684899f1ac43d383f3109208ca0d6c2570359131e009800f1b710bde24282f689871cac7d0437987ae42741bc4089893202242088086877312641dc44bb8b5e3f72189c355062605a20dac4c9036912768468a2288cf41a4395907085cf1e941734445849e104a213c0791d9503fe01280fe874f00941d344199c2e00446ae44099eae00446d0410188120402209c47d08ce1062204c409077612741c143df87be0b02158c257059a06b615881ac87d716dc81543cd92ea0f3426084b907d50f3616e89750a4a0c5426084270aa61a14209867e878f0f1c04043b990f6021a176c1ed0ef501ae2de807b098e287c51583b913e201aa140c39b081e15e42d5843c83230a04771826d088a13442de85b903210a0677184cf04da1114277828107b23c6c11d85b904320bb467183bd10a200942de839b094a001c21089710a0614dc0e081c30aca1404488809f058e13aa176c00b1e5a07bc73987e903531ce43a581a90e460bb2140c44504da0f341ec424d8932201407784c30976146c037828104990f361e68f2289df09b4268c5771de9133e136818b07b1131625682f08923002c248413b877a0e6c42880d10272010c09d84cf08b605d2222c4451e0512f61c787a7046511167718f1b088a0f640c48f2c888b1114771826d007209741ec85b70d9a3bd205fc257001602fa110c01704411246258801705e111162228f2283170a640c5444584da03542224483859e184c46b88e6888b0eac1ecc6551e210d46062853084db15fc79a40a788e6016c05381798a3620ca060c26d093605e2053c4c109720174248820f0182029a19fc257026e0cfa1a7c257069d06467968f3703223cca177c01307e607b440d81e105de0d421e6c4c700f628ac0378482878b095c24290be8633121418c412b86fa04aa1d9c24f07650e5e0fa849901aa214443d852f09821474222805c84a7))))) (q (q (q (ReplayFast.packedGroup 6 0xa42b8869680bb17147614029829e000407d8361007614cc07d8025045a100c07e803b096600a4419805d08560e6c22e83e48053146401440fda20a441a062c8e70eca09d201dc0fd0076053c829406b891e087c115815c8003000405080c5007600040359052818b000407e80a1843e0ab41ce839f08620282000c111018a00041978e6a82230314272410f89661042062c001018a043c08884e91dc60c0473f411181b60eac25988b10811043e0628001052613a4087801302223cd41808ed28223043c00984e905261a5c180857e821f036c2748293021e3c1474e8301001e12cc6e0410f89d23a6c06d810f06020f72087c00f096636f2062c0010786031207ec03b00dd031601d8f6d0322000401d8385052611fc0628e5105ea3fbc0098300818b00ec726800108fe036c1248279094a00ec06280130a4603f206cd0590b8a411a062c5c51fd1030e2e29072810f414c037c5c52081000600080d5075617a2000c08700de000473f84c901b228ac14e800708620f8c23a849702850006043806f0002119422b83ab0966030c062801301220942062c5711d35030e2b88ed4810f021c711808700de000473680d5075612cc73585271ad102460f6875104f2238a043c06f0002021c0488f5501aa0eac2598f8d1b3e00443644091800201bc04380910026035400d83ab0006123485890ab063e095c061869b1e69030e168855f10de140c0389080812303541d584b3200e07346de827d03da1792043c0d507563e3c80490851e6e004c16686c480df03540c88001007601bc02c838509920442037c3ab00763db403784a500b101be726801b00de148c36982790e96070c104808706be3ef2043c27d20a501be0098fec80030094000852505ba25d418a84c10656051421583e509360f32000c0d50002001a014c47105d5000602880d500020e9c01d80291c9a064402c85710756129401d80af1d5e148c13c80498aca070408988da80530e9c0c88571000200ec7578e4d00b2130425c84a502da006c29186af04f227642b281c3021e0834875812f06a2021c03781450d0500061d5802900760e9c02c80c30002055c24d84c109720e9c0bc805d077e03141a8839b008a03ac45b81d5010201242fb832a8093080c186834905fe0e02000c03b074e02440c880c300b21304252808708f2140c1df80c506a201241cd8a03025e16dc210831b0002070c1048eaf059a2422000c4a500760e1413c829b069209dc07b81550002044617a80fd8b8a3aaa061c06d1fd9012604883bf018a0d441cd8a03008a04bc45b81d5063601240e18209058e080c1c681f8809309e414d80490692055448540919c72004c70d40499d5e0006000816d086a0442021c24b057d00ee04880db0076001c1e8805080770f44048803b01120df201dc03b0122036c02483ab057e01b41ea800b01d900ee1cb809101b6063401d82d7061e0c94124403b8122036c1248287051e11fc26084b9031a030419481b5075600ec174883300ba0efc062839b0b86010c06180fd01d6020201dc09101b60924147847f09820f444f988dd113e153c27189f101e6099c1cd803b040e008c040418d85420242091c443079d02460a7809081db11447aa409d81aa05e424c80ef100a080417584b904160d4c883408981aa0222048c0ed056a0bec048809d06c10246024831b01aa0bec076817900920f4402c85710972130402e83bf0736116c22a8043140604bc091819109ce035402c84a501223a6c000816d021e27643af82528123004c73f839b084200040b6810f0e0e43cc048820903860a6c6c982cd068a0db44dd4123831a048c1a4813085f710642b8804907720dbc17d844686df0ee422c80d501da012402c85bb094a0dbc20a82651d310dbe803800104fa0f740b682cd06dd116602483d103220034036857108020b34057820903c6138412944018b3e1eaa129c2cd10de401a076c14f01d9027606c809c81db03b41e88252801b1004009800d19d1100679d800b19ed03b620085c108020d840768419809201b471d440188020e5c0768e2301da01240098e3a88231064009858c880303b4024817107a20c2403d814b83ea052c20889f300ba1304200430980da385c0058cae82e305c4005800f192105c665580091ab903b618480ed00ce0c240b880ec882b3a740068cd081db03b418485c1009201b474d40ed861203b403380ed02e20c22076c0ed0612012420a8d09001a17047d144479f4200346834443801a004464a441581da0c2420a85c100920f440368eeb030e05b428a814b05c607344f989c4882b012403685c1079f33dc0048da48397072c68c80111949072e004800d1b8103b618485c1061203b40e5836182e2019e0e988e906c60704196829b132e441403341cb809201b480440ed86120f3c076417183a605c447488d5038103b602480ed039601b468c41cb80920f44004800d1b82052c0c38f0513e60b8c0e6816d039503b613e80ed06c2335c1dcc06d00910d9e2e28d1086c3012400683dc861301241848e7f0026002c74d839719990c261848f4700920c2418d800b072e340a18dcf4700263e7a184c36700920d84005830906360e5c6ad431b872e0124005831a86130f4418483b9077a06440b682d10a2a1d4c86f43b98092002c6aa430987a20c221b0c36106cf) (ReplayFast.packedGroup 6 0xef41cd83df06c5053e2b582391185053602e8f6682630be47b84129853204a2082c015020904a62c18129220a04c209fc4cb005a180c2c18333027d052e84882348277132c016813b076e160a0a2c209096d04fe163819e8277132c23d413584f20ed2082c009020904ce355800921a9047e23e88cc81a3034414c8978822f03f488282990a16180a089ccb900363332088c0d1026a134c14c835681d707b442940e7802a061204ec1ed013903966a180bd8b8a355205dc05d07a202d617c8190816700046dc81891bbd017602e80011ef101761e881910166017433187e908ad02ce1e8819100ba002c37384a1038a0b340cd866303da1fa400080b5212202ca05ac001014f3804729818b089d01761e8823b00ba029a046c3ed0d961c6c879816d0abe05341e9815505b60232059cd7503160f2a057c5db04f20d62053c0011a75018e0f6800f071e163c1fc87df0dde018c2f54029812600a477a40a5827202941cd845b11c1028e1de80a181ce00f2049c02900ba3c6a031c15900c5017602e85c1012500f61de800110a200f41cd409d801e1dbc1b840938052064201ec579081e16ac01e406b83da0782033c50f07e6022445c880080bb01740338029012601ac04e83f1004a00fc01480010556200c2428310813b175c0c8406b80523c0a033c06700d5024e0d0819080cf00a40c8802521220d8c47481d300ce024c04f809d038101ae014819106c20a2c0c888e903a60704196827906c616ec2df805101c61f1c1278245047e1d84846832d04120b1c2bf81b90a7e3ce202ec02900023c8a01fc1350c060a6401f8978807b13d42d180b4805300f47dc806b007a00a42e08f6c805301ac1de80a100ba00f40d08077032e21441cd842f004a16f42528439000e424404f8095042e06640ba80bd0706152c2ac80f704ee0bf40e1868504f221f40144077877a00041ce839b004a15e403b800709b2027c04a81c3023e02ca050c05d00d60ef4428839b094a028423e86b708d502862bc887b087901ae035803d1f71027608f839e80d700f402e806b1fd201e4755818b00de4112035c03d00ba3fb403c806b03163aba035c03d03cd017601e8001207100f602e83e7007901760008fc3007a170401e805d077a0e741cd802500ee1084003811d013e070c13c849f07060fb42ac83d701ee0fec3d1405d800200f41de839d073600942de8579087a22dc00385ab10f6116c2988051027603ac10b8a030266103c04081d509d6079416381c304f21cba01ec05d00d600f404e85bf0b76028a01ec05d007a01ac04e8039212214447a384bd1b61027602e804280d73e7c02ec2f900d616ec01e805d00720b3425081c500023de40bd850080d7103401e800100ba00e484883ef08c619743a586d907fa3ddc1538dde807b00f42dd809d00d600f405085bf01473f341598fd4814301ac7cf409d808601ae206803c808700047e1403d813a00f4021818b00d63d1c03c8e7e813b00f4021806b0026062c17c8e331d26006c244819507fa1214278406b80d600f203dc6f70cdd01ae17c8f9e807b00047bc804300023f0c0c5800100ba004c01e83fd1cae122475d403d8002004c0c5803d0b6e395c75d833f20c501760008ff680b33e0c2e28f908087010c17c85e8808700042f7403d884e4182000c571000100a67b99057031e376a000c14f0052036c0008043212201ac1cb81f501de16e401e81168087010c02c8029013a0164051805d0052036c0009091039602840c8807b1a663dc47598dd9002e0bb203dced300f63e146d0857b19e901ee03d82d30a2a185c6f940a380ba3d5c02c8d191d3a005c005802901b6000484882ed1b81010e000802901b6010a02ec0010052036c02e8043a122010a02ec8b100b200a404e80a700ba00a402c801301b602bc051801705da04fa051c0a3194102be1ae8000814f3a6c01480db000201641b3801700160bb42e290911b75028e177806e8143036c000847f05b2092414380a6813b0004299843308fe273c2d280a280b3027401480db000211fc253855b1186016425c84c1050e0a3c2d28304813b00a406d800108fe129c2ad8059051e169415d85c304c61254139408980220442025c011099d00f6044809c805300f405082b5005100f600086150bd21a5c00080bb015e414c79a9007210a128416680e50a2a1084089839f073637cc25c84c1009600f2057c001015e052c0a2806783a6019c47481c102c2084414d414b84fa06441668156815f16fc05741458afe0b3443787650b8a3ff43498d42815f09f405d8191059a21bc3b280010bca14340f285c500de08247c090731ffa02bc00985dd01220fb426e8de6817702ec2dd814520a63cd4803907120fa0b341f8862f02ce355205dc14b00020644166815d20a6401c8408f8d031e004c32387e90bba179c6f980bb1aa9057613e815790de1d74858850d041217140df8f8120de0d3c7fe414b8b7e16dc0a29053200e41f40c48f8c828b1714037826520d1050e74286e91af501ee82c90791bee15ec6ad405980b2130425c800108de0ce201dc03b19e900a6000807b01aa0e5c2e0814b01fa00a2089c2330f461e9c36e90ab0eb504461f990a10465024e47481d30126001a01dc1891a9d00a60578341041e084420f8168800300ec01480db000212cc0214029829e)) (q (ReplayFast.packedGroup 6 0x11cc013407780de3d5c05b80310c2a3db401d807701ae0b2409581671f0901de05b8615016901be05b861500de01dc067805d026215dc0148fc119fa002c1ac81a905321fa4746413180de17ba067c06f016e185481c407780de00c405b8615029a3d9c7bb857702b101be01280b7025a1854848813100de15dc10c8029022e034405b8615005201dc16581fd019e3f1c7488d010eee1ea2067c0b70c2a00a40678dad192a13fc6b740cf816e1854067819080ef3edc67d8fb509fe3a2a037c031016e1854096909100ee04c42f482c900de0b24233841704b6039400b850480df01bc822904d1a6613fc7594131a12202dc09686150476024c09882190176045c06881431a5e412427f8eae828734ac6e98eab00160652098c0b70c2a02ec043412d81e604742bb8f46823b02dc018861507163e2206bc0d71e7d042e458813081e702dc30a80cb8196064206cc01301b1034e75f8eb90e563aa205bc0d3016e03cc084c25d0e7903ce07980d381a602da083c0b90b0a06f2079c18d016f009405b40d98016343a05bc0b7203a02dc2be40d79e8a09947a440cf801e0fd407981a8816f02dc7d68671016f22540c880cf016e036406b85b90a220b343b486630b6e129437990bd02a611b40b58583020e01e47f0410786fe3a52079c7a50685036644a80b72025035e05b873c819f02dc44a81912026424413f8511059a198c3ba86f3217a093c387841308d902de44a809b8322075436140958026002c6864085a00a06b46de406783ce3c0a018c0250062019c8488895012a021204cc1f5207102560fc809503ea3ecc1008dd0812b40f402e8fc4810b00c47bc406780620214033909120ce378400780911f850216018820a80cf09741164031810a0254848889503220264009809b016e144c06785f500ce1e0421483a10dee1cec36c80310a260b4c1af81510412042c0df87c90cea071440481ab217a093c2098a00819f097404340b784ba036402f8df48137021404c8095112a424404d8013016e02ec0338db0816f3ee4048821a813706441038079048e062c05d80d88133025444a83a503224244042825304ba068c04c84290dee0b4c04d82090e82054c05b8da11d0608ac0838638816f39fc1228d9e81370d7c36c84291ed9025604a825d112a085c05b81912122026a05bc095206209740e6409f82de1d9204ac895010a07fc04a845f032211dc04f90911b96004c04886171f49027e80c8fb10c2e01e46e784d11d4d025604281ff112a02540c890910026027c6eb81d51b61027e09680911f71025644a81911fb2075482a4085810a02548488895032201cc04f80b720123fb421486d905a601ac6de40b78322424412e842f00ee066c1438291051e035c06784290db21c2c289842f212202da067c1910a2602dc104835f0e9601bc07287e91d6502de0a78083037e1894067835504620b841698a3f10962acc0f681ef016d035e03b81912122036428887810852442436c80d70412050c3748df70922329a06bc4290e761e041dd814f085e42440df8625038a033c1aa823113a605a42108437023a093c3988175034e03cc11e85590bfa05ec258907e813f021404a8895074a02647aa825d032210a436c86f70f0201dc0cd82870522068c884870b00ee10bc0c89091037e033c4e9843702ea03cc0aa82d302a1026644a8f6c812b021444a80950322097484880990137097404d902f0e8e0b4c289800f00d61d2c37990bd0da6054c500816b020e129406b8ea281370974043812d0ead02660e69030812b087c042c263010a22540398267032200a484882e3012a0b4c014809b0dfe026204dc2cb1b5233ec7da81ed07d102560c881e70cc642f44fb84df05a2144c37981510a8205540a9856900ea12941cf8083000e104c511809f012a053c312824f0a2e212c559821501d618fc2298886810b098c44a909104ce064428982d302120764042809b1f2a369c51285b91f55026e0968db0810b0b4c2898fa51b52003c0358007010a1d2c74590bd005a0a64500809b072907667dc8fad025a17246d9412d85a6003c03581d90e95042616985130cc61bcc3d290bd02a6054403a8a0113ee05ac2a084a504e6160c08481d507fe10b4220812d1b6e16e42de82ae8213144c169815304ea12bc08484871b8509d66b9844501d509ce33190bd140227dc16985130de605442a0815502a605ac03a87a504e607541ff842d0882372c096c4df094a15a40b58487031e09e40848745025a2e92139c2731b8612740354273894a12bc2568eb31bb204b413c848684cf098c44a909103223f641668df5001e1a62131c1ff112a094e0c88f6d05f23d1a123ceb500be35ea122c4b1045508b60cb825d02f108ae1f98800843f097410bca350e2505360a68f40841728d47ad42079e9636d402f8fbc8403003c04841d78026003c6de417f9aee024476a4047a20a26640eb804702fe13dc18341f984ba17ba0fac05d1f85079e500887d0f6e09e484686fa83c31e9433141d98f4a42f4369839107fd07560b78662839b172484241cb84f614e20dac0911bc1067e0af873c833707040e1856503b208441a98999048d0666349858e832f217480f4195802e06120c6c25d02bf17240af417b9d9e3b243d68cd282f31724832415d86420dd20acc2651ef504ae0958e7682af) (q (ReplayFast.packedGroup 6 0x3600680071f5900360038e33007616dc003804300d20f44014800d015e044428e86d30d621ce40d4878b00623f1c680812100720d941d881c7010902be7e68189098501a62db8fcd0bd201a40148cfb1f2e003400a872680d30094034803f096602bc02fce930036017a034c00d0222147402fc7271f3d010e2de803b800e00ec02180cb1c4e017c0348d5e81970f440148cad001638bc24585b9043238c408b87ad01a242c428e80028087001c021803b000e0f44065812d0321032e1e880638052340a030c2cb19fe039c6d6403b800e010c0038e330076001c2dc85e9004a0c2c7cf805d80263f54749801b0d7100ee0038fb90076170c01280610896086414f811700920c4c172403b8bd2001e003803b1ec1001e01d8e43004a00ec0318007019601740c8873d0cc63f840098137203a04fc75140cb8b7a06442dc902b0c4e40b202ec0cb00ba04ac0c88d23002a1c940f783ea819716f402ec19100ba348a003c0630076404c00380cb03220b342db85111fc20f1481640cb9fc2004c06540078b7200ec03180072026032c0058d2303220b3428886630e7a1bcc092866f1d45032e3828190800f018c0288006817f14940384063804a00ec0318f6080df0054266406380de12cc2de803b017e182c33485b71df6360c0318f0e817f0b342db81cb00263f8205ac0ab029101be01d806e814b004c0078db6812f07b439c874b0eca058c0ee8243038a0512042c24f01d901be259902d1e22063c6e5405d802a002c142902c8077009401d805d0176393202ec03b0002395c01d8e23007619a402e810f096601bc30585b71cca14ec04b406f9c760aa4734405d80c2112c2de8171009209e402e85b90a5501763a785e5059a384a01dc001019601bc049803b00ba033c0a68d29012a005404285b70e4e40da042c00100ba024c69480bf029900ee065806f0126021405285b7016a00ec00a8f4f00da1b4c0ac403b99d633bc678806d0e560fc401d889d0222006c65f40a580de024c0528015016a3d3c03686b11e9e18a47b740a5812602d46774085819601bc04980a5026216dc0428190814b024c05281318a52056207bc3b101db11f43b88036814b02ec07b408585f2025429d8d2c80df00040378f7900de000425984c71fee41746f081ed010a418c2db90610b1e0fe4791838f0b36184403b87df0e2902161588f2280df01bc04280a505563d547c080791cfe171401f8f8c814b12cc7aa8f8b1b3e121400883c1091239fc01f84fc810b02140768cf3002a1b4c33182aa810b3d540768f8b19e6121400a840480df19a425980850c1616dc04b81d700dd025e7818d8d00c63cb2037c4b300de1f4c03b4085826212cc04b82a91b7a003c3968084812f12cc00090051be207b418881390516029418983370742186c23e81c5012d04c609885290eca012413c8243059a050c2db84b30a521ce40f487a91e4d050e2598142826312cc024827900de338a065c001019601740989038817f02fc81d41318002018422585bd1ef2000409880bf20c504c666e8c9d031e34f2065c0610262032c0aa814a82b3198c0c841558a521d9402482790a36090a0a5c0bb1a5d04c6030844b0b7a012413c814b026233cc0048d9e8263002c098414b809209e42de844b028633cc00a86d303763b8a0a1c131017e14a43b28643048504c66a983711941012602481c2825b002c34a412b8026002c68540bd838e02f207bc0011a1a34a41548d3080c3055c014403388fa03dc07a8155025e01841b58032823b006c00b8cb0816f02dc33840f387e609a205bc02701aa28d405b889521220644331850901af171c0078de6816f009c02c802b0167171c76140af8026003c6d2409980021cf203bc2cd0a6901be16685db0a5e179202cc0270002067a018cf9d19ee1eb47cd4027804e00c402ac5770bdd00c605b86150132009e0188027016e16dc2ef806f0aee04642dc802500aa083c2ad81bf029608dc4e9842100ee098405780f300b212141bc40af804e01bc2bb85b9004a01dc13085df07e602ba03bc0b700de15dc03b406f804e02dc03780b30c2a177c2db80d701e700e402f80ae81af3ee41549050816702dc01380b30b7202ec7cf40b3816e185401385b91fd902be84880f880df03cc7a34027804e15dc05780b70c2a01bc81b805d1f8101be05b861500de02bc0678027016600a40c581891a52066475440cf9fce01747cc40b38aee0532057c0b7004e01bc30a80af016615dc01c8feb016a3e72059c0b300de02dc30a802704ba00a40a580af025a062c067805f212202ec6d740cf805234b47568017030a13ba059c06f016e1854013825d015e3fac05d8f9c815f009409680b7004e00c405981890c2a0974014818b212202bc67d81991d1502be0c586150cd20aa40578cc7193601e403140af8cd202bc0318dd6816702cc03780b70c2a009c12e8029029604b40c581a9019e33dc3f48e86819f02ec05b40b380de02dc30a8fec804f01bc05b8615004e047406790371fea02ec02f8fc106ba02ca067c11d004e01bc01880b70c2a40e40c482651ff1009e03780d7004e00e48014027a12202dc067802700de035c801805f1bd9035e05b802700de033c0c48260819f02dc03bc615010d009e7c48031016e18540378f6d0e563d5c01c83f100ee00a42ad82d90492) (ReplayFast.packedGroup 6 0xc0c258824904f2148c1524007800e00142bb815e800f001c0188004800f00142bb8261000e00142bb800b009a00f42bb80e4800f001c002857709cd00f601e83bd10a2112c14040078086001c0028fe10b72162481540438e7a001e00285770086001c2f7804d0092013402e40499da6006c024908480bb1a5c00d80c3009318640434043808600142bb85ef000a15dc02680490d2d01361648004809300142bb844b01f6006c01e8049009a06146f9404d84f212c4291857e800f001c026804380860012026c04d000a01741648ea280bb16e400d902b004a046a026c0050b720b242bb804d01a6006c36981a920c1013602e804d1d85017620b804d832212242148086800f0014026800700ba16e47fe405d8b8600140188005020200942bb811902ae0b6414f81b9058a14d40e281bf0412078c3a5852901c9001e00280070b72010a003c005000e01362de80438aee0982003c5c3000a001c018c0250211001e0028101004a15dc08c815705b20a7c0dc82c5017a14d2002c005146a001c021800500ba01a4002804d006201bc033805d001e018c0c880650b7a16e42e3807305a2017a039d0770c4e41b2032c38500c90136033804c80cb43bc2de849901de093415c88050a42019426d406f80ce001404d857c80d3004c2b040678896018e00280d700b90186212801d0d620a244a7405d8086001c00283850746014633183d8809b1b0c00240438ce2001201fc7dd08d100c600286710062002c021803f061216e465b86270b7a32ea021c031001617cc002403f8062002c0098005007e0b34021804d0b7a025403884250a06434c86f85c9041205b468c802d080101362de80d903aa0252021c00b0026181402185b9001606742128d4b0ada1d2c36780ee80870b340058013008616e406c80951a2e027c8574043808606740ea8d388087177c313856d033a34f43a5842505cd00fe01f800b002616f4302403f801600fc166800b0026010c11a8d171a26013412c90af0a061d94379810321721002021c5b91a9500fe313841a8063001c002803f0062064201fc0050086014401f801d070a1ac43c5805d00c6018439440638642057427683ed023d017600e80bf00ba0186167888b03de018a02ec5bd1e0d00fe028803f0009010e0288f23000a010c028805d003a1ac43c586d30c120ea401c84690b1e0184031c5b71e59018600e84b3030a363a02ec01d19ae000c858848d21560dec3938ce50b6e3382028c0310009010e00280310b7a00fe00e833d04ae3cca018c3a30cc5003600c8ca8800f0c8c002c0051ec200147a38001000a00c40a68191011e00140188191000e0b8c00682d1000201cc1d2814d007e062c085403f8322061c4e2816d05f239da018c44b000a00c4014800d1c4600047bc8043021a3b8c167821d03ce39fc2a284a502720e7c2188126806300147118005001a33cc00080151ef2367c771800901c20b3410e86dd215642ec73f85450061003600280071f1d0016002800d1f5900d62b784d70c9900360028e43007e001c002800d00ba00d4877847703220144029805f8a2a198c37987a502a2054c1ff8173011614fc0e481b10e9218ec354841d103e19d487180b080bb4064167819101aa198c04386f302763a7c00d866f0da6140c009847909323f6a01fc03f000a407201fc035000a0034809838903220b3c28786bb0cc61da437987a509be054c0a8807507b6022c0b98541084613e40d84035800e0014818400d8896001c00290310402372a002c00d1c6600340008035089600a401f8fbf1f6633f402e8f990762005400581c700de1a041b2889d029200dc23e81e5049e0fb4054812f01ea001403e405d8052000467e8015079216e47e0403f801a00fc01a844b00ba005400586191f71017601f800d006a112c0148cfb19fe143c2e28d070322062c21482d300f6330201ac00d00023f0c006803f006a36c4009836903da1d442f4829900ba017c2db8fcc806b000403080290596018c7df8dab19fa02ac00a803480c7019c031403583da1ea439987350daa423401a81df041206fc31280c7047208c44214067802a00a416586191f6a36a40f6868080c33e7c2dc81fd00ce340c165868100c1019e03485e880870ef403480a0807f001c7ec800d801a00fc05d8e4d0086004c01c8091096635a2021c2cf0086012413c85e5090e112c29585b91ac1010e27380691c7500fe00680071cd90036003800d007e0b3c021800b002a14a40624043817600340498d2e807f024c05d90471a6a0d9400581c7049e1a040f7904f0b723fc401c80f700dd003600380010086004c01c8067001a12cc0da80390966004c0488de704b600fc6c6807902fd003601c8013009209e4167809104861d94294800c80cf000401c801320ce41cc2598df503da1a046ab8f37059a01e404b82b71daa0ecc2ec40438002021405180430bde01a47fb4043829e010c0348ffd00ce16dc802809d089636f2033cc27059e400c0f780ad0bca095413c81c30aca236c1638d93066a080c5208a430bfe060c03340a3809209e416782430bca1d940f785291a9616e468a4085a012112c6fa809d0b7a420a021c04304c101a624788510192101c16040438896028a018c2d10a26280401882428077005405a4031826a054a006c4b31941001e00680071e8d)))) (q (q (ReplayFast.packedGroup 6 0xce0e081c5038608240828755007500c6000800700a60d2c04b8031052e07041a480210366018a018c0010086168c4fa80ae805700040108353040a02ea013c0090da6005c28f4023800216fc010401f8002005400b80a680270b340f8806500bd002e00b803e800f00040374005849e00ca000c085000200140038fac800b0004002802b033d001e33880050056057a002c0270476001401880070002002c2e0804900da074c04088e9038226640118271052e016c0be8041008a028c007c0e9078d002e002800b0476004a005c039000e112c00285c7001e001c1798093003e002c72e81811c95002e00285c7001e001c1798001022a1e9c249906912364102003c00700160044024c23b000a00c42e0856080731584002402782be0012003c027000a001c2b0402784760014009c5c10061001e0078007000a024c00f85c70a121d2c005804b207e102c78d40078016001c0028093003e171c284874b0002003c0098d4100c2102c1904013800a024c00f80030f060dcc1d485c70d961c6c11d8377054611f41f6809d119a140c0f98f2500ae222a007c23b000a16ec0184007800a024c00f85c7047600c40e98007059a0b3c79580ad08fa12042dd8f24801719b4002c001002600146e540078f72239a002c44b000a00040138007002600046e54007800e0014000840d1e21001e1798001001e01cc691809305e6000401c806d1e22409416687250016059a002c013000e000400282f31b2d006e107821100b5004e00380010026006c0bb80130002009e2e08fe080373d742e08fdc802700048128007000205dc0098093000216ec00d8d23205623a40f883f904120e1c2e683ac8037000425a81670af611f41fc80ad2021004e00090310002001c7b085c10002001c0098fdd02b6012403f40138026009c00080071ec216fc2dd8327059e024c000804d003601d4720804987f20122026c01100021524445866303e23c3a013c0011fc1004e0078027002600047f0805d00a1004e00380010b7a17047b185b900263d7a013c0012061003e0009012800f000400782cd059e3c5400381a10181003e0078257049e001c01380830002013c07f806900ee0bcc6e68db700e216dc281804d04f6097a034c00701fe00047f0800100be01a480885b72029013e007824f000e009c0528001017e0d8c02780911fca01a480c40bf8002372c179800680ef00041798dc2801f009c000800f00ee03ac05f82410eba1d84858908d000e14fc10481bf038a08941798db6817f001c00082f31b9d01de11d800f000211da007c00f000e009c05285b700ee03ac05f40a580020bcc05240bf8506020c000804c80ef001c07f81a10a35003e0008077001e07b4279875104f21d3c78940778002001c03b82f31b9901de013800700ee09e40e081c3038a082417980be818303fc0c840bf800202940d58735211a11346c14077804e001c00082f3014a1d3c0f780f8804f01dc05f81a1004e07140e0828d000e06fc10782f30b7a00041278257034a37340488499215a40cc402823d0b6a051a03bc00705e616f400080bf04ae373400780771e2502fe00382f30b7a068411d8001064e16e40c884f3055d02f614781188177074406e40b98002009205bc097004b00940c94069804a01a202ec02500b9018e012806280bf009402f404d804a013202ac02500a900ce0128032808f009402340b5804a04a2059c025082502c60128294815f009417540ad804a0b72054c0251309028e01284fa81430094254409f804a03d204ec02508f1026e01280f0809700940254097812e441a041c083000d02662df80c10041025e88484f50739008e0d781c1004606fa04accdf19fe0be46954093800202cc751400d81260032024c68b03e2436402440938106007401c80151989023e00e80151a1502362e48179063241d2045c5e306321872042c0db000209740cf408183a60b7c3e3407d83a61ec40e087c704960a3c07140438c1a1674021407b8b76001203ac0010b8e3912006c039001a37fa039c001068d01be2e0802080d700042dd802080d307b403580f30e85004e345801280cf0334040405f8d5607c41fc805e80cb093c3ba401380260122031c1690eda12a2030c0110a85017e134874280bb166c3d2801107e60c5c119405988523ee202ac4b30051013672090911b91012616786aa80870004207403b801200ea01ec5611fc100e600f811c806302dc002402780b20012003c1a1000d008601380048027436c38e4005800a15dc27e8007800a001c149815f000a001c1498098801707940464007800a001c0188869000f001c01c800504ba139c00380130016018400380210072097400240218042021a005c0070072001412e800a8043008402a8004806315dc83240218062001c01c8005004209741cc4021800e00e4002825d004200c400380050086004c3ac801d022a00f43de84c508da3b4c242829101be4202021c013095e00741788759007b144c0e64021800e00e4002825d0062001c1cc80050042007401c82d900260e8c08d87390b923b4c83e873f0172041c1278213045e08a43518a051be5008600e80390026122408d87bd0b8e196c0104031800e00e4002825d09ce002e003800500160b2434b400b8072004c00d811b00161cf400d86b920fa16dc840400b8072) (ReplayFast.packedGroup 5 0x158c012c00307b1002e0008e89044e33e47d3800b1f5d007e000800500da000c00385c7004a007c1138fbf007e3f2a012c0010115007e00f85631ce1007e00085631e3e337c0178f288037000c003803c802f06fc0008021000e003c2df801104d60af4137824f0152001400182090036003400b8279089600f41ec834700da1b2c3e5867121e63a244d28330802f00040018035033d0046000809f07ee026a007c0fd000b00040018021000e074c47486c1008e0cb400280e30f8e09c402d817d008201140a0800e800b00146f380010042000c00385bf007a0044002800120ba409418c906e800b00040038003004216ec47482090b8e372c7f0902b03e20eb41fc85cd070d000e00080210006001447486c1041209e400b80551b6214341668d8c802f0004010826b00f90016000801f00da00140018251194237840c58d77002e1ae40118df0803f001400180071b7900160038025089600140008f9f1e06159c7f6400588960bcc00285c5004e007c014802b0316044c00a80171c0900ae01582f91ca20054699402b9c2a00546734029803e009c03686d30d72198c0118f32803f0004013806d05e600a400f86d30cc63c8a014c0011a75009e00080050b8a0bcc0038025005200ac0138fc28057009477a40298a3a062c71a80151a0d009e036844b000e00943588058800b0004036844b05e6001c01280051f6a3bc47df8e2f0d2a33fa002c00100da0bcc0028f1f1ca61b9c69b400580020084036844b05e6001c0128095000a383400a86b90f0d001617c86630f9a392a001c00100a600840038003000a074c12588e90d8201ac014832704120b1c0b0817d008a0e847e683ad1f3d00160038025000600142f44025800200843d88099087609ac05b40058002014c00180050042001c18e818b024638cc28e8d03004a1b4c019874b052e16ec01581cf0b7e06fc10486bf1f3a1ae47e7402580023f0a002c0010042001c1f080050bd2062c38b802a800b0004010843b017a00aa001c00100a60d8c0038025031617bc130802701ca000c2738327010e0be413640038022005405580330d96000c35882790dae0b541e080050f95009e00081db00410096000823b00a600840d08025005216fc47486c100d60c9c1068209058609e43e3850d049e0b3411f87650eba1d8485e86d1211a1afc0f586871e5e0bdc7904025800200840298007006216ec015835b039e15941f080970b7e06fc13c8025041214340e4824f058a0b3411f87650eba1d84368908d0d7e00e40138d128073000485e80391a72354417b8d4c80731a4c739402b800200842dd802b012e016c13885bf0171)) (q (ReplayFast.packedGroup 4 0x358c03d80131c8100360008003203a0074012800b000a000c0038511001a005c0088da719f2088c044400d8002007400180250016008400382cd003e36dc03c8d71001a198c35b876904e21bcc05988fe803f000401282cd003a144400180210342001c51285a9004a14440f08232803b0004012800b000600840038fdb1b8600447d280130b764042004c0090cbd005e00080030042001c7ca831d097500560018fac802300040018021063a10ec75181970002008418e8099000640b4242800500da00442e284b51a4d004668f82212051003e04c831d0119002e00080050042001c0058449001a02a4138816503f616fc09e82f3095606dc25185a50aa2019a006c001004210ec0028003000e00f40cf83d900da02d43018299005a12940e281d1075e10fc10480b1068e04bc00684bf044e00dc681400d8002000c0028015003a347468187691a35002e000800500060084007800b05e60032007c35304e20594050400b8002003c01180030042002c1d7819f003e06dc0fb80108017000401180210016005a00fc0010042002e135824f0015005e007834d0046000c0cf801180020b9419d8393013d003e00080210b7e0004010800f0152005c1d780050006001c008824f04d6002c0068717033d002e0038003000a006c036801f0016) (q (ReplayFast.packedGroup 2 0xa003c0030b8e00940058005000e00346dd8d1100320b34004400d8006171c0028d4300060064002806d0d220092001c003002e004400a400380020094010800d064e002c00280030342001c16680131a1636dc71b808f026616a2009c0050006348c0098025000a01b43734013801a0c9c012800b0006) (ReplayFast.packedGroup 0 0x1000a006c03680030b8e008400780070ce2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34631 : (runProg 6 (evenMask 217) (s34631,get4 s34631 0) p34631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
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
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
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
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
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
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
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
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6659 := (m.poolC false [51, 54] [63] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h50 h51 h55 h57 h66 h67 h74 h77 h83 h85 h114 h116 h119
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have good : Claims4 f s34631 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R Z7758 u116 116),(R u1 Z3 1)⟩,⟨(R Z1142 u85 85),Z5356,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1951,Z6494,Z1951,Z1951⟩,⟨(R Z2864 u55 55),Z7061,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R Z299 u66 66),Z4931,(R (R Z7849 u55 55) u119 119),(R Z299 u66 66)⟩,⟨(R Z1381 u19 19),Z5610,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2141,Z6686,Z2141,Z2141⟩,⟨(R (R Z3153 u117 117) u121 121),Z7317,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z519,Z5019,Z519,Z519⟩,⟨(R u96 Z1548 96),Z5867,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2287 112),Z6834,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3397,(R Z7448 u77 77),Z3397,Z3397⟩⟩,⟨⟨Z747,Z5184,Z747,Z747⟩,⟨(R u114 Z1755 114),Z6142,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u112 Z2436 112),(R Z6936 u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3620,(R (R (R Z7553 u55 55) u116 116) u119 119),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z3885,Z7781,Z141⟩,⟨(R u32 Z1216 32),Z5381,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1977,(R Z6548 u116 116),Z1977,Z1977⟩,⟨(R u114 Z2987 114),Z7090,(R u114 Z2987 114),(R u114 Z2987 114)⟩⟩,⟨⟨(R Z347 u67 67),Z4947,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1419 32),Z5706,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2182 74),(R (R Z6727 u55 55) u119 119),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3210,Z7363,Z3210,Z3210⟩⟩,⟨⟨Z554,Z5056,Z554,Z554⟩,⟨(R u32 Z1581 32),Z5974,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2333,Z6851,Z2333,Z2333⟩,⟨Z3449,(R Z7469 u77 77),Z3449,Z3449⟩⟩,⟨⟨Z883,Z5212,Z883,Z883⟩,⟨Z1818,Z6254,Z1818,Z1818⟩,⟨(R u112 Z2476 112),Z6957,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3665,Z7695,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4805,(R (R (R Z7804 u55 55) u116 116) u119 119),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5460,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2032 48),(R (R Z6586 u55 55) u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3031,Z7140,Z3031,Z3031⟩⟩,⟨⟨Z389,Z4974,Z389,Z389⟩,⟨(R u96 Z1457 96),Z5751,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2226,Z6768,Z2226,Z2226⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7383 u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u74 Z606 74),Z5078,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1635 32),Z6040,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2361 48),(R Z6869 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3515,Z7515,Z3515,Z3515⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5261,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1853,(R Z6318 u77 77),Z1853,Z1853⟩,⟨(R u114 (R u113 Z2558 113) 114),Z6999,(R u114 (R u113 Z2558 113) 114),(R u114 (R u113 Z2558 113) 114)⟩,⟨Z3710,Z7713,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4909,(R (R Z7823 u55 55) u119 119),(R Z269 u5 5)⟩,⟨(R u74 Z1336 74),Z5507,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2073 112),Z6646,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3081,(R Z7160 u116 116),Z3081,Z3081⟩⟩,⟨⟨(R u74 Z489 74),Z4997,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5813,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2248 48),(R Z6788 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3337,(R Z7406 u77 77),Z3337,Z3337⟩⟩,⟨⟨Z695,Z5137,Z695,Z695⟩,⟨(R u96 Z1655 96),Z6084,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2403 48),Z6891,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3557,(R (R Z7535 u55 55) u119 119),Z3557,Z3557⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5284,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1906,Z6362,Z1906,Z1906⟩,⟨Z2748,(R (R Z7018 u55 55) u119 119),Z2748,Z2748⟩,⟨Z3823,(R (R Z7737 u55 55) u119 119),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3871,(R (R Z7765 u55 55) u119 119),(R u1 Z36 1)⟩,⟨Z1148,Z5363,Z1148,Z1148⟩,⟨Z1957,(R Z6510 u116 116),Z1957,Z1957⟩,⟨(R Z2892 u116 116),(R Z7071 u77 77),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z310,Z4935,Z310,Z310⟩,⟨Z1390,Z5645,Z1390,Z1390⟩,⟨(R Z2158 u10 10),(R (R Z6694 u55 55) u119 119),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3158,Z7344,Z3158,Z3158⟩⟩,⟨⟨Z531,Z5029,Z531,Z531⟩,⟨(R u96 Z1558 96),Z5871,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2308,Z6838,Z2308,Z2308⟩,⟨Z3427,(R Z7453 u77 77),Z3427,Z3427⟩⟩,⟨⟨(R Z773 u77 77),Z5191,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1772,Z6150,Z1772,Z1772⟩,⟨(R u48 Z2461 48),(R (R Z6940 u77 77) u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3639,(R (R Z7557 u55 55) u119 119),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z154,Z4751,(R Z7785 u116 116),Z154⟩,⟨(R u96 Z1229 96),Z5401,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2002 u55 55),(R (R Z6554 u55 55) u119 119),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2991,Z7119,Z2991,Z2991⟩⟩,⟨⟨Z353,Z4951,Z353,Z353⟩,⟨(R u32 Z1426 32),Z5720,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2198,Z6732,Z2198,Z2198⟩,⟨(R Z3236 u55 55),Z7370,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z562 u67 67),Z5062,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1601 96),Z5994,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2343 u77 77),Z6856,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3455,(R (R Z7476 u77 77) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5224,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1822,(R Z6272 u116 116),Z1822,Z1822⟩,⟨(R u112 Z2480 112),Z6984,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3672,(R Z7699 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4848,(R (R Z7808 u55 55) u119 119),(R Z192 u67 67)⟩,⟨(R (R Z1304 u81 81) u121 121),Z5470,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u48 Z2041 48),(R Z6608 u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3046 u115 115) u121 121),Z7145,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z401,Z4979,Z401,Z401⟩,⟨(R u21 Z1477 21),Z5760,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2230,Z6772,Z2230,Z2230⟩,⟨Z3320,(R Z7387 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z628,Z5093,Z628,Z628⟩,⟨(R u96 Z1643 96),Z6046,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),(R Z6873 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3522,Z7520,Z3522,Z3522⟩⟩,⟨⟨(R Z1010 u19 19),Z5265,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨Z1866,(R (R Z6328 u77 77) u116 116),Z1866,Z1866⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7004,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3733,(R (R (R Z7719 u55 55) u116 116) u119 119),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z277,Z4913,(R (R (R Z7833 u55 55) u116 116) u119 119),Z277⟩,⟨Z1340,Z5542,Z1340,Z1340⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6656 u116 116),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3105,(R (R Z7167 u55 55) u119 119),Z3105,Z3105⟩⟩,⟨⟨(R u74 Z497 74),Z5002,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1520 32),Z5834,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2259 48),Z6795,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3352,(R Z7410 u77 77),Z3352,Z3352⟩⟩,⟨⟨(R Z721 u77 77),Z5143,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1712,Z6092,Z1712,Z1712⟩,⟨(R u48 Z2408 48),(R (R Z6897 u55 55) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3564,(R Z7540 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u21 Z1098 21),Z5303,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z1922 u97 97) u117 117),Z6371,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7024 u116 116),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3830,(R Z7742 u116 116),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3875,Z7771,(R u1 Z42 1)⟩,⟨(R u83 Z1191 83),Z5372,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z1963,(R (R Z6520 u55 55) u119 119),Z1963,Z1963⟩,⟨Z2962,(R (R (R Z7078 u55 55) u77 77) u119 119),Z2962,Z2962⟩⟩,⟨⟨(R Z326 u5 5),Z4939,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u83 Z1400 83),Z5658,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2164,Z6713,Z2164,Z2164⟩,⟨Z3180,Z7348,Z3180,Z3180⟩⟩,⟨⟨(R Z536 u9 9),Z5034,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1572,(R Z5930 u116 116),Z1572,Z1572⟩,⟨Z2313,(R Z6842 u116 116),Z2313,Z2313⟩,⟨Z3434,(R (R (R Z7457 u55 55) u77 77) u119 119),Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5196,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1783,Z6158,Z1783,Z1783⟩,⟨(R u48 Z2466 48),(R Z6944 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3647,Z7564,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z161,Z4763,(R (R Z7793 u55 55) u119 119),Z161⟩,⟨(R u96 Z1238 96),Z5411,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2014,Z6566,Z2014,Z2014⟩,⟨Z3005,Z7123,Z3005,Z3005⟩⟩,⟨⟨Z359,Z4966,Z359,Z359⟩,⟨(R u96 Z1440 96),Z5738,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2205,Z6739,Z2205,Z2205⟩,⟨Z3264,Z7374,Z3264,Z3264⟩⟩,⟨⟨Z575,Z5066,Z575,Z575⟩,⟨(R u96 Z1605 96),(R Z6008 u116 116),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2347 u77 77),Z6860,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3488,(R Z7482 u77 77),Z3488,Z3488⟩⟩,⟨⟨(R u114 Z922 114),Z5237,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1834,Z6288,Z1834,Z1834⟩,⟨(R u112 Z2484 112),(R (R Z6988 u55 55) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3684,Z7704,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4875,(R (R Z7812 u55 55) u119 119),(R (R Z244 u77 77) u85 85)⟩,⟨Z1309,Z5490,Z1309,Z1309⟩,⟨(R u48 Z2048 48),Z6618,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3051 u115 115) u121 121),Z7150,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4986,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1485,Z5785,Z1485,Z1485⟩,⟨Z2234,Z6777,Z2234,Z2234⟩,⟨Z3324,(R (R Z7392 u55 55) u119 119),Z3324,Z3324⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5104,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1647 96),Z6062,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),Z6877,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3530,Z7524,Z3530,Z3530⟩⟩,⟨⟨(R u83 Z1017 83),Z5269,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1871,(R (R (R Z6336 u55 55) u77 77) u119 119),Z1871,Z1871⟩,⟨(R u51 Z2636 51),Z7009,(R u51 Z2636 51),(R u51 Z2636 51)⟩,⟨Z3760,Z7725,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z287,Z4923,(R (R (R Z7838 u55 55) u116 116) u119 119),Z287⟩,⟨(R u74 Z1350 74),Z5546,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2110,(R (R (R Z6660 u55 55) u116 116) u119 119),Z2110,Z2110⟩,⟨Z3121,(R (R Z7301 u77 77) u116 116),Z3121,Z3121⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5006,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1530 32),Z5849,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2273 112),Z6801,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3384,(R (R Z7438 u77 77) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z737,Z5147,Z737,Z737⟩,⟨Z1730,(R Z6110 u77 77),Z1730,Z1730⟩,⟨(R u112 Z2428 112),Z6923,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3589,Z7544,Z3589,Z3589⟩⟩,⟨⟨(R u21 Z1105 21),Z5309,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1930,(R Z6380 u116 116),Z1930,Z1930⟩,⟨Z2775,(R (R Z7031 u55 55) u119 119),Z2775,Z2775⟩,⟨Z3847,Z7747,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3879,Z7775,(R u1 Z92 1)⟩,⟨(R u32 Z1206 32),Z5376,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1971,Z6532,Z1971,Z1971⟩,⟨(R (R Z2971 u50 50) u57 57),Z7086,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z336,Z4943,Z336,Z336⟩,⟨(R u83 Z1406 83),Z5679,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u74 Z2171 74),Z6722,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3189,Z7357,Z3189,Z3189⟩⟩,⟨⟨Z542,Z5044,Z542,Z542⟩,⟨(R u32 Z1576 32),Z5954,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2326,Z6846,Z2326,Z2326⟩,⟨Z3443,(R Z7463 u77 77),Z3443,Z3443⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5201,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6238,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2472 112),Z6952,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3658,Z7690,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z184,Z4774,(R (R Z7799 u55 55) u119 119),Z184⟩,⟨(R u96 Z1245 96),Z5441,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2024 u119 119),Z6581,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u51 Z3016 51),Z7129,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z377,Z4970,Z377,Z377⟩,⟨(R u96 Z1450 96),Z5746,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2217,(R (R Z6744 u55 55) u119 119),Z2217,Z2217⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7378,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u74 Z593 74),Z5070,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1628 32),Z6020,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2351 48),Z6864,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3495,(R Z7488 u77 77),Z3495,Z3495⟩⟩,⟨⟨(R u83 Z967 83),Z5257,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1845,(R Z6308 u77 77),Z1845,Z1845⟩,⟨(R u114 (R u113 Z2554 113) 114),Z6994,(R u114 (R u113 Z2554 113) 114),(R u114 (R u113 Z2554 113) 114)⟩,⟨Z3703,(R (R Z7708 u55 55) u119 119),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z263,Z4905,Z7817,Z263⟩,⟨Z1325,Z5502,Z1325,Z1325⟩,⟨(R u112 Z2064 112),Z6636,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3068,Z7155,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z447 65),Z4993,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1505,Z5809,Z1505,Z1505⟩,⟨Z2238,(R Z6784 u77 77),Z2238,Z2238⟩,⟨Z3328,(R Z7402 u77 77),Z3328,Z3328⟩⟩,⟨⟨Z680,Z5116,Z680,Z680⟩,⟨(R u96 Z1651 96),Z6076,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),Z6881,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3539,Z7531,Z3539,Z3539⟩⟩,⟨⟨(R Z1041 u116 116),Z5274,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6346 u77 77),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2646,Z7014,Z2646,Z2646⟩,⟨Z3764,(R (R Z7729 u55 55) u119 119),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4927,(R Z7842 u116 116),(R Z294 u66 66)⟩,⟨Z1360,Z5586,Z1360,Z1360⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z6674 u55 55) u119 119),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3134,Z7313,Z3134,Z3134⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5011,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1534 32),Z5862,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2280 112),Z6830,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3392,(R Z7442 u77 77),Z3392,Z3392⟩⟩,⟨⟨Z741,Z5164,Z741,Z741⟩,⟨(R (R Z1737 u33 33) u50 50),Z6130,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2432 112),Z6930,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3616,(R (R Z7548 u55 55) u119 119),Z3616,Z3616⟩⟩,⟨⟨Z1137,Z5344,Z1137,Z1137⟩,⟨Z1943,(R (R Z6388 u55 55) u119 119),Z1943,Z1943⟩,⟨(R u114 Z2779 114),(R Z7053 u77 77),(R u114 Z2779 114),(R u114 Z2779 114)⟩,⟨Z3861,Z7752,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3868,(R (R Z7759 u55 55) u119 119),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z1143 u85 85),Z5358,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1953,Z6498,Z1953,Z1953⟩,⟨(R Z2865 u55 55),(R Z7062 u116 116),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z300,Z4932,(R (R Z7850 u55 55) u119 119),Z300⟩,⟨Z1383,Z5611,Z1383,Z1383⟩,⟨Z2142,Z6688,Z2142,Z2142⟩,⟨(R Z3155 u117 117),Z7318,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z522,Z5020,Z522,Z522⟩,⟨(R u96 Z1549 96),Z5868,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2295,(R (R Z6835 u55 55) u119 119),Z2295,Z2295⟩,⟨Z3399,(R (R (R Z7449 u55 55) u77 77) u119 119),Z3399,Z3399⟩⟩,⟨⟨Z749,Z5185,Z749,Z749⟩,⟨(R (R Z1760 u66 66) u97 97),Z6144,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2456 48),(R Z6937 u77 77),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3632,(R Z7554 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z146,Z3886,(R Z7782 u116 116),Z146⟩,⟨(R u32 Z1218 32),Z5389,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1981,Z6550,Z1981,Z1981⟩,⟨Z2988,(R (R Z7091 u55 55) u119 119),Z2988,Z2988⟩⟩,⟨⟨(R Z348 u67 67),Z4948,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1420 32),Z5707,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2183,Z6728,Z2183,Z2183⟩,⟨(R Z3233 u55 55),(R (R Z7366 u55 55) u119 119),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z557,Z5057,Z557,Z557⟩,⟨(R u32 Z1582 32),Z5986,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2335,(R (R Z6852 u55 55) u119 119),Z2335,Z2335⟩,⟨Z3451,(R (R (R Z7470 u55 55) u77 77) u119 119),Z3451,Z3451⟩⟩,⟨⟨Z894,Z5213,Z894,Z894⟩,⟨Z1819,Z6256,Z1819,Z1819⟩,⟨(R u112 Z2477 112),Z6958,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3666,Z7696,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4809,(R Z7805 u116 116),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5463,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2035 48),(R (R Z6588 u55 55) u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3032,(R (R Z7141 u55 55) u119 119),Z3032,Z3032⟩⟩,⟨⟨Z391,Z4976,Z391,Z391⟩,⟨(R u96 Z1458 96),Z5752,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2227,Z6769,Z2227,Z2227⟩,⟨Z3317,(R (R (R Z7384 u55 55) u116 116) u119 119),Z3317,Z3317⟩⟩,⟨⟨Z616,Z5083,Z616,Z616⟩,⟨(R u32 Z1636 32),(R Z6042 u77 77),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2362 48),(R (R (R Z6870 u55 55) u116 116) u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3517,(R Z7516 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5262,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1857,(R Z6322 u77 77),Z1857,Z1857⟩,⟨(R (R u114 Z2574 114) u116 116),Z7001,(R (R u114 Z2574 114) u116 116),(R (R u114 Z2574 114) u116 116)⟩,⟨Z3712,(R (R Z7714 u55 55) u119 119),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4910,(R (R Z7827 u55 55) u119 119),(R Z272 u5 5)⟩,⟨Z1337,Z5508,Z1337,Z1337⟩,⟨(R u112 Z2074 112),Z6648,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3101,(R Z7162 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u74 Z491 74),Z4999,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R (R Z1517 u77 77) u85 85),Z5814,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨(R u48 Z2249 48),(R (R (R Z6789 u55 55) u77 77) u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3339,(R (R (R Z7407 u55 55) u77 77) u119 119),Z3339,Z3339⟩⟩,⟨⟨(R Z697 u10 10),Z5138,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1656 96),(R (R Z6086 u55 55) u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2404 48),Z6892,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3559,Z7536,Z3559,Z3559⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5293,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1912,Z6364,Z1912,Z1912⟩,⟨Z2749,Z7020,Z2749,Z2749⟩,⟨Z3827,Z7739,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3872,Z7768,(R u1 Z38 1)⟩,⟨(R u21 Z1162 21),Z5365,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1958,(R Z6512 u116 116),Z1958,Z1958⟩,⟨Z2946,(R Z7075 u77 77),Z2946,Z2946⟩⟩,⟨⟨Z320,Z4936,Z320,Z320⟩,⟨(R u83 Z1394 83),Z5649,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R Z2159 u10 10),(R (R Z6696 u55 55) u119 119),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3163,Z7345,Z3163,Z3163⟩⟩,⟨⟨Z532,Z5030,Z532,Z532⟩,⟨(R u96 Z1559 96),Z5872,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2310,Z6839,Z2310,Z2310⟩,⟨Z3430,(R Z7454 u77 77),Z3430,Z3430⟩⟩,⟨⟨(R Z774 u77 77),Z5192,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u51 Z1773 51),Z6152,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2462 48),(R Z6941 u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3641,(R (R Z7561 u55 55) u119 119),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z158,Z4754,(R (R Z7787 u55 55) u119 119),Z158⟩,⟨(R u96 Z1232 96),Z5403,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2004,(R (R Z6556 u55 55) u119 119),Z2004,Z2004⟩,⟨(R Z2995 u121 121),Z7120,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z354,Z4952,Z354,Z354⟩,⟨(R u32 Z1430 32),Z5724,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2202,Z6734,Z2202,Z2202⟩,⟨Z3260,(R Z7371 u116 116),Z3260,Z3260⟩⟩,⟨⟨(R Z563 u67 67),Z5063,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1602 96),Z5996,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2344 u77 77),(R Z6857 u116 116),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3456,(R (R Z7478 u77 77) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5225,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1828,Z6276,Z1828,Z1828⟩,⟨(R u112 Z2481 112),Z6985,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3675,Z7700,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4854,Z7809,(R u65 Z221 65)⟩,⟨(R (R Z1305 u81 81) u121 121),Z5476,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u48 Z2044 48),Z6610,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7146 u116 116),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z403,Z4981,Z403,Z403⟩,⟨(R u21 Z1480 21),Z5771,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2231,(R Z6773 u116 116),Z2231,Z2231⟩,⟨Z3321,(R (R Z7388 u55 55) u119 119),Z3321,Z3321⟩⟩,⟨⟨Z634,Z5097,Z634,Z634⟩,⟨(R u96 Z1644 96),Z6048,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),(R (R Z6874 u55 55) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3524,Z7521,Z3524,Z3524⟩⟩,⟨⟨(R Z1014 u19 19),Z5266,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨(R Z1868 u116 116),(R Z6330 u77 77),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u51 Z2633 51),(R (R Z7005 u55 55) u119 119),(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3756,(R Z7720 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z281,Z4916,(R Z7834 u116 116),Z281⟩,⟨(R u74 Z1341 74),Z5543,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z6657 u55 55) u116 116) u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3108,(R (R Z7168 u55 55) u119 119),Z3108,Z3108⟩⟩,⟨⟨(R u74 Z498 74),Z5003,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1521 32),Z5837,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2260 48),Z6796,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3372,(R Z7434 u77 77),Z3372,Z3372⟩⟩,⟨⟨Z724,Z5144,Z724,Z724⟩,⟨Z1723,Z6096,Z1723,Z1723⟩,⟨(R u48 Z2409 48),Z6898,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3566,Z7541,Z3566,Z3566⟩⟩,⟨⟨(R u21 Z1100 21),Z5304,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R Z1923 u97 97) u117 117),Z6374,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7025 u116 116),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3831,Z7743,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3876,(R (R Z7772 u55 55) u119 119),(R u1 Z45 1)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5373,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1968,Z6526,Z1968,Z1968⟩,⟨Z2965,(R Z7079 u77 77),Z2965,Z2965⟩⟩,⟨⟨Z329,Z4940,Z329,Z329⟩,⟨(R u83 Z1401 83),Z5665,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2167,Z6717,Z2167,Z2167⟩,⟨Z3181,(R (R Z7349 u55 55) u119 119),Z3181,Z3181⟩⟩,⟨⟨(R Z538 u9 9),Z5035,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1573 32),Z5934,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2314,Z6843,Z2314,Z2314⟩,⟨Z3436,(R Z7458 u77 77),Z3436,Z3436⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5197,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u51 Z1785 51),Z6160,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2467 48),Z6948,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3651,Z7566,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z163,Z4767,Z7795,Z163⟩,⟨(R u96 Z1241 96),Z5414,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2016,Z6574,Z2016,Z2016⟩,⟨Z3006,(R (R Z7124 u55 55) u119 119),Z3006,Z3006⟩⟩,⟨⟨Z360,Z4967,Z360,Z360⟩,⟨(R u96 Z1444 96),Z5743,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2208,Z6740,Z2208,Z2208⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7375,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z588 u10 10),Z5067,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1606 96),Z6010,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2348,Z6861,Z2348,Z2348⟩,⟨Z3489,(R (R (R Z7483 u55 55) u77 77) u119 119),Z3489,Z3489⟩⟩,⟨⟨(R u114 Z924 114),Z5242,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨Z1839,(R Z6294 u77 77),Z1839,Z1839⟩,⟨(R u112 Z2485 112),Z6990,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3697,Z7705,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z247,Z4900,(R (R Z7813 u55 55) u119 119),Z247⟩,⟨Z1311,Z5491,Z1311,Z1311⟩,⟨(R u48 Z2050 48),Z6620,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3054,(R Z7152 u116 116),Z3054,Z3054⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4988,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u21 Z1486 21),Z5788,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2235,Z6778,Z2235,Z2235⟩,⟨Z3325,(R (R Z7393 u55 55) u119 119),Z3325,Z3325⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5106,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1648 96),Z6066,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),(R (R Z6878 u55 55) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3531,(R Z7525 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u83 Z1018 83),Z5270,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1873,(R Z6338 u77 77),Z1873,Z1873⟩,⟨(R u51 Z2637 51),(R Z7010 u116 116),(R u51 Z2637 51),(R u51 Z2637 51)⟩,⟨Z3761,Z7726,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z288,Z4924,(R (R (R Z7839 u55 55) u116 116) u119 119),Z288⟩,⟨(R u74 Z1352 74),Z5548,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6664 u116 116),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R (R Z7303 u55 55) u77 77) u119 119),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5007,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u32 Z1531 32),Z5850,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2274 112),(R (R Z6802 u55 55) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3385,(R Z7439 u77 77),Z3385,Z3385⟩⟩,⟨⟨Z738,Z5152,Z738,Z738⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6112 u77 77),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2429 112),Z6924,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3613,Z7545,Z3613,Z3613⟩⟩,⟨⟨Z1114,Z5312,Z1114,Z1114⟩,⟨Z1931,Z6382,Z1931,Z1931⟩,⟨Z2776,(R (R Z7032 u55 55) u119 119),Z2776,Z2776⟩,⟨Z3854,(R Z7748 u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3880,(R Z7776 u116 116),(R u1 Z99 1)⟩,⟨(R u32 Z1209 32),Z5377,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1972,Z6536,Z1972,Z1972⟩,⟨Z2984,Z7087,Z2984,Z2984⟩⟩,⟨⟨Z340,Z4944,Z340,Z340⟩,⟨Z1409,Z5686,Z1409,Z1409⟩,⟨(R u74 Z2172 74),Z6723,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3206,(R (R Z7358 u55 55) u119 119),Z3206,Z3206⟩⟩,⟨⟨Z544,Z5046,Z544,Z544⟩,⟨(R u32 Z1578 32),Z5956,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2327,Z6848,Z2327,Z2327⟩,⟨Z3445,(R (R (R Z7464 u55 55) u77 77) u119 119),Z3445,Z3445⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5203,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6240,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2473 112),(R Z6953 u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3660,(R Z7691 u116 116),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z185,Z4775,Z7800,Z185⟩,⟨Z1254,Z5453,Z1254,Z1254⟩,⟨Z2025,Z6582,Z2025,Z2025⟩,⟨(R u51 Z3017 51),(R (R Z7133 u55 55) u119 119),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z378,Z4971,Z378,Z378⟩,⟨(R u96 Z1451 96),Z5748,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2218,Z6745,Z2218,Z2218⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7379 u55 55) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u74 Z594 74),Z5071,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1629 32),Z6024,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2352 48),(R (R Z6865 u55 55) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3496,Z7512,Z3496,Z3496⟩⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),Z5258,(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨Z1846,(R Z6310 u77 77),Z1846,Z1846⟩,⟨(R u114 (R u113 Z2555 113) 114),(R Z6995 u116 116),(R u114 (R u113 Z2555 113) 114),(R u114 (R u113 Z2555 113) 114)⟩,⟨Z3704,Z7709,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z264,Z4906,(R Z7818 u116 116),Z264⟩,⟨(R Z1328 u10 10),Z5503,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2065 112),(R (R Z6638 u55 55) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3075,Z7156,Z3075,Z3075⟩⟩,⟨⟨(R u65 Z452 65),Z4994,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1513 u77 77) u85 85),Z5810,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨Z2240,(R Z6785 u77 77),Z2240,Z2240⟩,⟨Z3331,(R Z7403 u77 77),Z3331,Z3331⟩⟩,⟨⟨(R Z692 u10 10),Z5122,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1652 96),(R Z6078 u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),Z6883,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3540,Z7532,Z3540,Z3540⟩⟩,⟨⟨(R u21 Z1044 21),Z5275,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6348 u77 77),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2647,Z7015,Z2647,Z2647⟩,⟨Z3810,Z7733,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4928,(R (R Z7843 u55 55) u119 119),(R Z295 u66 66)⟩,⟨Z1363,Z5588,Z1363,Z1363⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z6676 u55 55) u119 119),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3141,(R Z7314 u116 116),Z3141,Z3141⟩⟩,⟨⟨Z512,Z5016,Z512,Z512⟩,⟨(R u32 Z1535 32),Z5864,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2281 112),Z6831,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3393,(R Z7444 u77 77),Z3393,Z3393⟩⟩,⟨⟨Z742,Z5173,Z742,Z742⟩,⟨Z1749,Z6132,Z1749,Z1749⟩,⟨(R u112 Z2433 112),Z6931,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3617,Z7550,Z3617,Z3617⟩⟩,⟨⟨Z1138,Z5346,Z1138,Z1138⟩,⟨Z1946,Z6390,Z1946,Z1946⟩,⟨Z2780,Z7057,Z2780,Z2780⟩,⟨Z3862,(R Z7754 u116 116),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3869,(R (R Z7763 u55 55) u119 119),(R u65 Z28 65)⟩,⟨(R Z1145 u85 85),Z5360,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1954,Z6502,Z1954,Z1954⟩,⟨Z2866,(R (R Z7064 u55 55) u119 119),Z2866,Z2866⟩⟩,⟨⟨Z308,Z4933,(R (R Z7851 u55 55) u119 119),Z308⟩,⟨(R Z1385 u19 19),Z5621,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2144,(R (R Z6690 u55 55) u119 119),Z2144,Z2144⟩,⟨(R (R Z3156 u117 117) u121 121),Z7319,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z529,Z5021,Z529,Z529⟩,⟨(R u96 Z1556 96),Z5869,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2302,Z6836,Z2302,Z2302⟩,⟨Z3424,(R Z7451 u77 77),Z3424,Z3424⟩⟩,⟨⟨(R Z771 u77 77),Z5186,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1765,(R Z6146 u116 116),Z1765,Z1765⟩,⟨(R u48 Z2457 48),(R Z6938 u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3635,(R Z7555 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z152,Z4736,(R (R (R Z7783 u55 55) u116 116) u119 119),Z152⟩,⟨(R u32 Z1219 32),Z5394,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1990,Z6552,Z1990,Z1990⟩,⟨(R u114 Z2989 114),Z7092,(R u114 Z2989 114),(R u114 Z2989 114)⟩⟩,⟨⟨(R Z349 u67 67),Z4949,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1424 32),Z5711,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2189,Z6729,Z2189,Z2189⟩,⟨Z3234,Z7367,Z3234,Z3234⟩⟩,⟨⟨(R Z559 u67 67),Z5058,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1599 96),Z5990,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2338,Z6853,Z2338,Z2338⟩,⟨Z3452,(R (R Z7474 u77 77) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z897,Z5217,Z897,Z897⟩,⟨Z1820,Z6259,Z1820,Z1820⟩,⟨(R u112 Z2478 112),Z6982,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3668,Z7697,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4816,(R Z7806 u116 116),(R (R Z190 u66 66) u67 67)⟩,⟨Z1281,Z5464,Z1281,Z1281⟩,⟨(R u48 Z2038 48),Z6594,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3035,Z7142,Z3035,Z3035⟩⟩,⟨⟨Z392,Z4977,Z392,Z392⟩,⟨Z1466,Z5757,Z1466,Z1466⟩,⟨Z2228,Z6770,Z2228,Z2228⟩,⟨Z3318,(R Z7385 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z621,Z5087,Z621,Z621⟩,⟨(R u32 Z1638 32),(R Z6043 u77 77),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2363 48),(R Z6871 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3519,Z7517,Z3519,Z3519⟩⟩,⟨⟨Z989,Z5263,Z989,Z989⟩,⟨Z1859,(R Z6324 u77 77),Z1859,Z1859⟩,⟨(R u51 (R u49 Z2577 49) 51),Z7002,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3715,Z7717,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z275,Z4911,(R (R Z7828 u55 55) u119 119),Z275⟩,⟨Z1338,Z5511,Z1338,Z1338⟩,⟨Z2083,Z6650,Z2083,Z2083⟩,⟨(R Z3103 u116 116),(R (R Z7163 u55 55) u119 119),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u74 Z492 74),Z5000,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R (R Z1518 u77 77) u85 85),Z5815,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨(R u48 Z2254 48),(R Z6790 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3341,(R Z7408 u77 77),Z3341,Z3341⟩⟩,⟨⟨(R u74 Z714 74),Z5139,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1657 96),(R (R Z6088 u55 55) u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2405 48),Z6894,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3560,Z7537,Z3560,Z3560⟩⟩,⟨⟨Z1095,Z5294,Z1095,Z1095⟩,⟨(R (R Z1918 u97 97) u117 117),Z6366,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2750,(R Z7022 u116 116),Z2750,Z2750⟩,⟨Z3828,Z7740,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3873,Z7769,(R u1 Z39 1)⟩,⟨(R (R Z1173 u19 19) u55 55),Z5368,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨Z1959,Z6516,Z1959,Z1959⟩,⟨Z2958,(R (R Z7076 u77 77) u116 116),Z2958,Z2958⟩⟩,⟨⟨(R Z322 u5 5),Z4937,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u83 Z1395 83),Z5652,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R Z2161 u10 10),(R (R Z6698 u55 55) u119 119),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3165,Z7346,Z3165,Z3165⟩⟩,⟨⟨(R Z533 u9 9),Z5031,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1560 96),Z5879,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2311,Z6840,Z2311,Z2311⟩,⟨Z3432,(R (R Z7455 u77 77) u116 116),Z3432,Z3432⟩⟩,⟨⟨Z775,Z5193,Z775,Z775⟩,⟨(R u51 Z1775 51),(R (R Z6154 u55 55) u119 119),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2463 48),(R (R (R Z6942 u55 55) u77 77) u119 119),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3644,(R (R Z7562 u55 55) u119 119),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z159,Z4757,(R (R Z7791 u55 55) u119 119),Z159⟩,⟨(R u96 Z1235 96),Z5405,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2007,Z6558,Z2007,Z2007⟩,⟨Z2999,Z7121,Z2999,Z2999⟩⟩,⟨⟨Z356,Z4955,Z356,Z356⟩,⟨(R u32 Z1431 32),Z5727,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2203,Z6737,Z2203,Z2203⟩,⟨(R Z3261 u119 119),Z7372,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z564 u67 67),Z5064,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1603 96),Z5998,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2345 u77 77),Z6858,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3460,(R (R (R Z7479 u55 55) u77 77) u119 119),Z3460,Z3460⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5230,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1831,(R (R Z6278 u55 55) u119 119),Z1831,Z1831⟩,⟨(R u112 Z2482 112),(R Z6986 u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3677,(R (R Z7701 u55 55) u119 119),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4860,Z7810,(R u65 Z227 65)⟩,⟨(R (R Z1306 u81 81) u121 121),Z5478,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u48 Z2045 48),(R (R Z6614 u55 55) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7148 u55 55) u119 119),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z404,Z4983,Z404,Z404⟩,⟨(R u21 Z1483 21),Z5776,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2232,(R (R Z6775 u55 55) u119 119),Z2232,Z2232⟩,⟨Z3322,Z7389,Z3322,Z3322⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5100,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1645 96),Z6058,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),Z6875,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3525,Z7522,Z3525,Z3525⟩⟩,⟨⟨Z1015,Z5267,Z1015,Z1015⟩,⟨(R Z1869 u116 116),(R Z6332 u77 77),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u51 Z2634 51),Z7006,(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3758,(R (R Z7723 u55 55) u119 119),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z282,Z4921,(R Z7836 u116 116),Z282⟩,⟨(R u74 Z1343 74),Z5544,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z6658 u55 55) u116 116) u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3109,(R (R Z7169 u55 55) u119 119),Z3109,Z3109⟩⟩,⟨⟨(R u74 Z501 74),Z5004,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1522 32),Z5847,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2261 48),Z6797,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3375,(R Z7435 u77 77),Z3375,Z3375⟩⟩,⟨⟨Z735,Z5145,Z735,Z735⟩,⟨Z1725,Z6098,Z1725,Z1725⟩,⟨(R u48 Z2410 48),Z6899,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3572,(R (R Z7542 u55 55) u119 119),Z3572,Z3572⟩⟩,⟨⟨(R u21 Z1101 21),Z5305,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1924,Z6376,Z1924,Z1924⟩,⟨(R u114 Z2771 114),(R (R Z7027 u55 55) u119 119),(R u114 Z2771 114),(R u114 Z2771 114)⟩,⟨Z3832,(R (R Z7744 u55 55) u119 119),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3877,Z7773,(R u1 Z89 1)⟩,⟨Z1201,Z5374,Z1201,Z1201⟩,⟨Z1969,Z6528,Z1969,Z1969⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7080 u77 77),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z330,Z4941,Z330,Z330⟩,⟨(R u83 Z1403 83),Z5669,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2168,Z6720,Z2168,Z2168⟩,⟨Z3182,Z7353,Z3182,Z3182⟩⟩,⟨⟨Z539,Z5036,Z539,Z539⟩,⟨(R u32 Z1574 32),Z5942,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2315,(R (R Z6844 u55 55) u119 119),Z2315,Z2315⟩,⟨Z3437,(R Z7460 u77 77),Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5198,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1787 u33 33),Z6164,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2468 48),Z6949,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3654,Z7688,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z164,Z4769,(R Z7797 u116 116),Z164⟩,⟨(R u96 Z1242 96),Z5417,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2018,(R Z6578 u116 116),Z2018,Z2018⟩,⟨(R u51 Z3007 51),Z7126,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z366,Z4968,Z366,Z366⟩,⟨(R u96 Z1445 96),Z5744,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2209,(R Z6742 u116 116),Z2209,Z2209⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7376,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z590,Z5068,Z590,Z590⟩,⟨(R u96 Z1607 96),(R (R Z6014 u55 55) u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2349 48),Z6862,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3491,(R (R (R Z7484 u55 55) u77 77) u119 119),Z3491,Z3491⟩⟩,⟨⟨(R u114 Z927 114),Z5247,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨Z1843,(R Z6296 u77 77),Z1843,Z1843⟩,⟨(R u112 Z2487 112),Z6991,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3699,(R Z7706 u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z261,Z4903,(R (R Z7814 u55 55) u119 119),Z261⟩,⟨Z1312,Z5493,Z1312,Z1312⟩,⟨(R u112 Z2058 112),(R Z6630 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3055,Z7153,Z3055,Z3055⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4991,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1489,Z5801,Z1489,Z1489⟩,⟨Z2236,(R Z6782 u77 77),Z2236,Z2236⟩,⟨Z3326,(R (R Z7394 u55 55) u119 119),Z3326,Z3326⟩⟩,⟨⟨Z671,Z5107,Z671,Z671⟩,⟨(R u96 Z1649 96),Z6070,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),(R (R Z6879 u55 55) u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3533,(R (R Z7527 u55 55) u119 119),Z3533,Z3533⟩⟩,⟨⟨(R u83 Z1021 83),Z5271,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6340 u77 77),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u51 Z2638 51),Z7011,(R u51 Z2638 51),(R u51 Z2638 51)⟩,⟨Z3762,(R (R Z7727 u55 55) u119 119),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z289,Z4925,(R Z7840 u116 116),Z289⟩,⟨(R u74 Z1353 74),Z5558,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2131 u97 97),(R Z6668 u116 116),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7310,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5009,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1532 32),Z5852,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2275 112),Z6804,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3388,(R (R (R Z7440 u55 55) u77 77) u119 119),Z3388,Z3388⟩⟩,⟨⟨Z739,Z5156,Z739,Z739⟩,⟨(R (R Z1735 u33 33) u50 50),Z6114,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z6925,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3614,(R Z7546 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z1121,Z5340,Z1121,Z1121⟩,⟨Z1934,Z6384,Z1934,Z1934⟩,⟨(R u114 Z2777 114),(R (R Z7033 u55 55) u119 119),(R u114 Z2777 114),(R u114 Z2777 114)⟩,⟨Z3859,Z7749,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3881,(R (R Z7778 u55 55) u119 119),(R u1 Z101 1)⟩,⟨(R u32 Z1212 32),Z5379,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1974,Z6538,Z1974,Z1974⟩,⟨Z2985,Z7088,Z2985,Z2985⟩⟩,⟨⟨Z341,Z4945,Z341,Z341⟩,⟨Z1413,Z5692,Z1413,Z1413⟩,⟨(R u74 Z2177 74),Z6724,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3207,Z7360,Z3207,Z3207⟩⟩,⟨⟨Z545,Z5053,Z545,Z545⟩,⟨(R u32 Z1579 32),Z5958,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2329,Z6849,Z2329,Z2329⟩,⟨Z3446,(R Z7465 u77 77),Z3446,Z3446⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5205,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6250,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2474 112),Z6954,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3661,Z7692,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z186,Z4779,Z7802,Z186⟩,⟨Z1255,Z5455,Z1255,Z1255⟩,⟨(R Z2027 u119 119),Z6583,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3018,Z7138,Z3018,Z3018⟩⟩,⟨⟨Z379,Z4972,Z379,Z379⟩,⟨(R u96 Z1452 96),Z5749,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2219,Z6746,Z2219,Z2219⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7380,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u74 Z595 74),Z5072,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1632 32),Z6026,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2359 48),Z6866,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3509,Z7513,Z3509,Z3509⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5259,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1848,(R Z6312 u77 77),Z1848,Z1848⟩,⟨(R u114 (R u113 Z2556 113) 114),(R (R Z6997 u55 55) u119 119),(R u114 (R u113 Z2556 113) 114),(R u114 (R u113 Z2556 113) 114)⟩,⟨Z3706,Z7711,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z267,Z4907,(R (R (R Z7819 u55 55) u116 116) u119 119),Z267⟩,⟨(R Z1330 u10 10),Z5505,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2067 112),(R (R Z6640 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3077,(R Z7158 u116 116),Z3077,Z3077⟩⟩,⟨⟨(R u74 Z486 74),Z4995,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1514 u85 85),Z5811,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2242,(R Z6786 u77 77),Z2242,Z2242⟩,⟨Z3333,(R Z7404 u77 77),Z3333,Z3333⟩⟩,⟨⟨(R Z693 u10 10),Z5127,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1653 96),(R Z6080 u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2401,Z6887,Z2401,Z2401⟩,⟨Z3553,(R Z7533 u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5277,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1899,Z6358,Z1899,Z1899⟩,⟨Z2648,(R Z7016 u116 116),Z2648,Z2648⟩,⟨Z3813,(R Z7735 u116 116),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4929,(R (R Z7844 u55 55) u119 119),(R Z296 u66 66)⟩,⟨Z1376,Z5597,Z1376,Z1376⟩,⟨Z2136,Z6680,Z2136,Z2136⟩,⟨Z3147,Z7315,Z3147,Z3147⟩⟩,⟨⟨Z517,Z5017,Z517,Z517⟩,⟨(R u96 Z1546 96),Z5865,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2285 112),Z6832,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3394,(R Z7445 u77 77),Z3394,Z3394⟩⟩,⟨⟨Z743,Z5178,Z743,Z743⟩,⟨(R u114 Z1750 114),Z6134,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u112 Z2434 112),(R Z6932 u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3618,Z7551,Z3618,Z3618⟩⟩,⟨⟨Z1140,Z5353,Z1140,Z1140⟩,⟨Z1948,Z6394,Z1948,Z1948⟩,⟨(R Z2784 u117 117),Z7058,(R Z2784 u117 117),(R Z2784 u117 117)⟩,⟨Z3863,(R (R (R Z7755 u55 55) u116 116) u119 119),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3870,(R (R Z7764 u55 55) u119 119),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1147,Z5362,Z1147,Z1147⟩,⟨Z1955,Z6506,Z1955,Z1955⟩,⟨(R (R Z2891 u116 116) u119 119),Z7066,(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z309,Z4934,Z309,Z309⟩,⟨(R u83 Z1388 83),Z5624,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨Z2153,(R (R Z6692 u55 55) u119 119),Z2153,Z2153⟩,⟨(R (R Z3157 u117 117) u121 121),Z7343,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z530,Z5028,Z530,Z530⟩,⟨(R u96 Z1557 96),Z5870,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2305,Z6837,Z2305,Z2305⟩,⟨Z3425,(R Z7452 u77 77),Z3425,Z3425⟩⟩,⟨⟨(R Z772 u77 77),Z5189,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u51 Z1771 51),(R Z6148 u116 116),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2458 48),(R Z6939 u77 77),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3637,(R Z7556 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z153,Z4742,(R Z7784 u116 116),Z153⟩,⟨(R u32 Z1221 32),Z5397,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1995,(R (R Z6553 u55 55) u119 119),Z1995,Z1995⟩,⟨(R u114 Z2990 114),Z7118,(R u114 Z2990 114),(R u114 Z2990 114)⟩⟩,⟨⟨(R Z351 u67 67),Z4950,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1425 32),Z5712,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2193,Z6730,Z2193,Z2193⟩,⟨(R Z3235 u55 55),Z7369,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z560 u67 67),Z5060,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1600 96),Z5992,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2342,Z6854,Z2342,Z2342⟩,⟨Z3454,(R (R (R (R Z7475 u55 55) u77 77) u116 116) u119 119),Z3454,Z3454⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5221,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1821,Z6262,Z1821,Z1821⟩,⟨(R u112 Z2479 112),Z6983,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3670,Z7698,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4817,(R Z7807 u116 116),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1301 u81 81),Z5469,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u48 Z2039 48),Z6602,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3044,Z7143,Z3044,Z3044⟩⟩,⟨⟨Z400,Z4978,Z400,Z400⟩,⟨Z1476,Z5759,Z1476,Z1476⟩,⟨Z2229,Z6771,Z2229,Z2229⟩,⟨Z3319,(R Z7386 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z622,Z5091,Z622,Z622⟩,⟨(R u32 Z1642 32),(R Z6044 u77 77),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),(R Z6872 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3521,(R (R Z7518 u55 55) u119 119),Z3521,Z3521⟩⟩,⟨⟨Z1005,Z5264,Z1005,Z1005⟩,⟨(R Z1865 u116 116),(R (R Z6326 u77 77) u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z7003 u116 116),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3716,(R Z7718 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z276,Z4912,(R (R Z7829 u55 55) u119 119),Z276⟩,⟨(R u74 Z1339 74),Z5537,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2084,(R Z6654 u116 116),Z2084,Z2084⟩,⟨(R Z3104 u116 116),Z7164,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u74 Z495 74),Z5001,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1519,Z5816,Z1519,Z1519⟩,⟨(R u48 Z2255 48),(R Z6791 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3351,(R Z7409 u77 77),Z3351,Z3351⟩⟩,⟨⟨(R u74 Z715 74),Z5141,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1658 96),Z6090,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2407 48),Z6896,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3561,Z7539,Z3561,Z3561⟩⟩,⟨⟨(R u21 Z1096 21),Z5298,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z1920 u97 97) u117 117),Z6370,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2754,(R (R (R Z7023 u55 55) u116 116) u119 119),Z2754,Z2754⟩,⟨Z3829,Z7741,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3874,(R Z7770 u116 116),(R u1 Z41 1)⟩,⟨(R u83 Z1180 83),Z5371,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z1960,(R (R Z6518 u55 55) u119 119),Z1960,Z1960⟩,⟨Z2959,(R Z7077 u77 77),Z2959,Z2959⟩⟩,⟨⟨(R Z323 u5 5),Z4938,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u83 Z1397 83),Z5653,(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨(R Z2162 u10 10),(R (R Z6700 u55 55) u119 119),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3179,(R Z7347 u116 116),Z3179,Z3179⟩⟩,⟨⟨(R Z534 u9 9),Z5033,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1561 96),(R Z5895 u77 77),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2312,Z6841,Z2312,Z2312⟩,⟨Z3433,(R Z7456 u77 77),Z3433,Z3433⟩⟩,⟨⟨Z777,Z5195,Z777,Z777⟩,⟨(R u51 Z1782 51),(R (R Z6156 u55 55) u119 119),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2465 48),(R Z6943 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3645,(R (R Z7563 u55 55) u119 119),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z160,Z4760,(R (R Z7792 u55 55) u119 119),Z160⟩,⟨(R u96 Z1236 96),Z5410,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2010,Z6560,Z2010,Z2010⟩,⟨(R u51 Z3004 51),(R Z7122 u116 116),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z357,Z4957,Z357,Z357⟩,⟨(R u32 Z1432 32),Z5733,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2204,Z6738,Z2204,Z2204⟩,⟨(R Z3262 u119 119),(R (R Z7373 u55 55) u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z565,Z5065,Z565,Z565⟩,⟨(R u96 Z1604 96),(R Z6006 u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2346 u77 77),(R (R Z6859 u55 55) u119 119),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3462,(R Z7480 u77 77),Z3462,Z3462⟩⟩,⟨⟨Z920,Z5236,Z920,Z920⟩,⟨Z1833,Z6284,Z1833,Z1833⟩,⟨(R u112 Z2483 112),Z6987,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3679,Z7702,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4868,Z7811,(R u65 Z233 65)⟩,⟨Z1307,Z5480,Z1307,Z1307⟩,⟨(R u48 Z2047 48),(R (R Z6616 u55 55) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3050 u115 115),Z7149,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z405,Z4985,Z405,Z405⟩,⟨(R u21 Z1484 21),Z5778,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2233,Z6776,Z2233,Z2233⟩,⟨Z3323,Z7391,Z3323,Z3323⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5101,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1646 96),Z6060,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),Z6876,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3528,Z7523,Z3528,Z3528⟩⟩,⟨⟨(R u83 Z1016 83),Z5268,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R Z1870 u116 116),(R (R (R Z6334 u55 55) u77 77) u119 119),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u51 Z2635 51),Z7008,(R u51 Z2635 51),(R u51 Z2635 51)⟩,⟨Z3759,Z7724,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z283,Z4922,(R (R (R Z7837 u55 55) u116 116) u119 119),Z283⟩,⟨(R u74 Z1347 74),Z5545,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z6659 u55 55) u116 116) u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3115,Z7170,Z3115,Z3115⟩⟩,⟨⟨(R u74 Z504 74),Z5005,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1523 32),Z5848,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2269 112),Z6798,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3378,(R Z7436 u77 77),Z3378,Z3378⟩⟩,⟨⟨Z736,Z5146,Z736,Z736⟩,⟨Z1727,Z6108,Z1727,Z1727⟩,⟨(R u48 Z2411 48),Z6921,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3579,Z7543,Z3579,Z3579⟩⟩,⟨⟨(R u21 Z1102 21),Z5306,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1929,(R Z6378 u116 116),Z1929,Z1929⟩,⟨Z2774,Z7028,Z2774,Z2774⟩,⟨Z3842,Z7746,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3878,Z7774,(R u1 Z90 1)⟩,⟨(R u32 Z1203 32),Z5375,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1970,Z6530,Z1970,Z1970⟩,⟨(R (R Z2970 u50 50) u57 57),Z7085,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z334,Z4942,Z334,Z334⟩,⟨(R u83 Z1404 83),Z5671,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u74 Z2169 74),Z6721,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3184,(R Z7356 u116 116),Z3184,Z3184⟩⟩,⟨⟨Z541,Z5042,Z541,Z541⟩,⟨(R u32 Z1575 32),Z5951,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2316,Z6845,Z2316,Z2316⟩,⟨Z3439,(R (R Z7462 u77 77) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5199,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1796,Z6166,Z1796,Z1796⟩,⟨(R u48 Z2471 48),Z6950,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3656,Z7689,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z165,Z4773,Z7798,Z165⟩,⟨(R u96 Z1244 96),Z5422,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2021,(R Z6580 u116 116),Z2021,Z2021⟩,⟨Z3009,Z7128,Z3009,Z3009⟩⟩,⟨⟨Z372,Z4969,Z372,Z372⟩,⟨(R u96 Z1446 96),Z5745,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2214,Z6743,Z2214,Z2214⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7377 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z591 u10 10),Z5069,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1624,(R (R Z6016 u55 55) u119 119),Z1624,Z1624⟩,⟨(R u48 Z2350 48),(R Z6863 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3493,(R (R (R Z7485 u55 55) u77 77) u119 119),Z3493,Z3493⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5253,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1844,(R Z6306 u77 77),Z1844,Z1844⟩,⟨(R u114 (R u113 Z2553 113) 114),Z6992,(R u114 (R u113 Z2553 113) 114),(R u114 (R u113 Z2553 113) 114)⟩,⟨Z3701,Z7707,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z262,Z4904,Z7816,Z262⟩,⟨Z1316,Z5501,Z1316,Z1316⟩,⟨(R u112 Z2061 112),(R Z6632 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3056,(R (R Z7154 u55 55) u119 119),Z3056,Z3056⟩⟩,⟨⟨(R u65 Z446 65),Z4992,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1499,Z5807,Z1499,Z1499⟩,⟨Z2237,(R Z6783 u77 77),Z2237,Z2237⟩,⟨Z3327,(R Z7401 u77 77),Z3327,Z3327⟩⟩,⟨⟨Z679,Z5110,Z679,Z679⟩,⟨(R u96 Z1650 96),Z6074,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),(R (R Z6880 u55 55) u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3538,Z7529,Z3538,Z3538⟩⟩,⟨⟨(R u83 Z1023 83),Z5272,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6344 u77 77),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2645,(R (R Z7012 u55 55) u119 119),Z2645,Z2645⟩,⟨Z3763,(R (R Z7728 u55 55) u119 119),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z293,Z4926,(R Z7841 u116 116),Z293⟩,⟨Z1355,Z5583,Z1355,Z1355⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6670 u116 116),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7312,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5010,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1533 32),Z5859,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2279 112),Z6829,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3390,(R Z7441 u77 77),Z3390,Z3390⟩⟩,⟨⟨Z740,Z5160,Z740,Z740⟩,⟨(R (R Z1736 u33 33) u50 50),Z6126,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R (R Z6928 u55 55) u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3615,Z7547,Z3615,Z3615⟩⟩,⟨⟨Z1133,Z5342,Z1133,Z1133⟩,⟨Z1937,(R (R Z6386 u55 55) u119 119),Z1937,Z1937⟩,⟨(R u114 Z2778 114),Z7036,(R u114 Z2778 114),(R u114 Z2778 114)⟩,⟨Z3860,(R (R Z7750 u55 55) u119 119),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3882,Z7780,(R u1 Z103 1)⟩,⟨(R u32 Z1215 32),Z5380,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1976,(R Z6546 u116 116),Z1976,Z1976⟩,⟨(R u114 Z2986 114),(R Z7089 u116 116),(R u114 Z2986 114),(R u114 Z2986 114)⟩⟩,⟨⟨Z342,Z4946,Z342,Z342⟩,⟨(R u32 Z1414 32),Z5704,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2180 74),(R Z6725 u116 116),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3208,Z7362,Z3208,Z3208⟩⟩,⟨⟨Z548,Z5055,Z548,Z548⟩,⟨(R u32 Z1580 32),(R Z5970 u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2332,(R Z6850 u116 116),Z2332,Z2332⟩,⟨Z3447,(R (R Z7468 u77 77) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5211,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6252,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2475 112),(R (R Z6955 u55 55) u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3663,(R (R Z7693 u55 55) u119 119),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z187,Z4799,(R Z7803 u116 116),Z187⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5459,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2028 u119 119),Z6584,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u51 Z3019 51),(R Z7139 u116 116),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z380,Z4973,Z380,Z380⟩,⟨(R u96 Z1456 96),Z5750,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2223,Z6765,Z2223,Z2223⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7381,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u74 Z605 74),Z5077,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1633 32),Z6030,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2360 48),Z6867,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3512,Z7514,Z3512,Z3512⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5260,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1851,(R Z6314 u77 77),Z1851,Z1851⟩,⟨(R u114 (R u113 Z2557 113) 114),Z6998,(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩,⟨Z3708,(R Z7712 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4908,(R Z7820 u116 116),(R Z268 u5 5)⟩,⟨(R Z1333 u10 10),Z5506,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2071 112),Z6644,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3078,(R (R (R Z7159 u55 55) u116 116) u119 119),Z3078,Z3078⟩⟩,⟨⟨(R u74 Z488 74),Z4996,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1515 u77 77),Z5812,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u48 Z2243 48),(R (R Z6787 u77 77) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3335,(R (R Z7405 u77 77) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R Z694 u10 10),Z5133,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1654 96),Z6082,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2402 48),Z6890,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3555,Z7534,Z3555,Z3555⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5280,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1901,Z6360,Z1901,Z1901⟩,⟨Z2734,Z7017,Z2734,Z2734⟩,⟨Z3817,Z7736,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4930,Z7848,(R Z298 u66 66)⟩,⟨Z1379,Z5603,Z1379,Z1379⟩,⟨Z2138,Z6684,Z2138,Z2138⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7316 u55 55) u119 119),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z518,Z5018,Z518,Z518⟩,⟨(R u96 Z1547 96),Z5866,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2286 112),(R Z6833 u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3395,(R (R Z7447 u77 77) u116 116),Z3395,Z3395⟩⟩,⟨⟨Z744,Z5183,Z744,Z744⟩,⟨(R u114 Z1752 114),Z6138,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u112 Z2435 112),(R Z6935 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3619,(R Z7552 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z1141,Z5355,Z1141,Z1141⟩,⟨Z1950,Z6398,Z1950,Z1950⟩,⟨Z2853,Z7059,Z2853,Z2853⟩,⟨Z3864,(R Z7756 u116 116),Z3864,Z3864⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34631 ok34631)
