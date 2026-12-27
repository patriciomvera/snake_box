import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s29445 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3162467) (lf 1138821) (lf 1138821)) (node (lf 12684992677) (lf 6862963500321660567580) (lf 12684992677) (lf 12684992677)) (node (lf 1695823) (lf 84671790792716) (lf 1695823) (lf 1695823)) (node (lf 16175161549) (lf 137452107808836) (lf 16175161549) (lf 16175161549))) (node (node (lf 43433863553039) (lf 954852741401444376) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702859460787) (lf 6863008542915004121128) (lf 134702859460787) (lf 134702859460787)) (node (lf 119311307530389) (lf 115458251046926) (lf 119311307530389) (lf 119311307530389)) (lf 136905641205941)) (node (node (lf 1261056277933719577) (lf 963869287243235380) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 855787295844221082) (lf 9150539922645040398388) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 67626072629275) (lf 9224254823753788719124) (lf 67626072629275) (lf 67626072629275)) (lf 137455329837244)) (node (node (lf 1318945) (lf 8043708236831480463376) (lf 1318945) (lf 1318945)) (node (lf 178126521434181) (lf 945844442366623764) (lf 178126521434181) (lf 178126521434181)) (node (lf 761937) (lf 135250937036836) (lf 761937) (lf 761937)) (lf 3424553))) (node (node (node (lf 13490069637) (lf 3539313) (lf 13490069637) (lf 13490069637)) (node (lf 1071961176731410574) (lf 7527109337371195686940) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131406606491851) (lf 9076545758776975998988) (lf 131406606491851) (lf 131406606491851)) (node (lf 69826572574767) (lf 134156391448686) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 927837191354310794) (lf 783715955963707422) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 31339772796967) (lf 8043744278822639026216) (lf 31339772796967) (lf 31339772796967)) (node (lf 9002984002601856041108) (lf 8781532962685419290638) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 136905775538359)) (node (node (lf 1270064576834289691) (lf 981894680869027912) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685058221) (lf 9371864823832450269238) (lf 12685058221) (lf 12685058221)) (node (lf 138003407790235) (lf 7231871359099246788634) (lf 138003407790235) (lf 138003407790235)) (lf 1148553160883421374)) (node (node (lf 160532187676709) (lf 8043492068447412797464) (lf 160532187676709) (lf 160532187676709)) (node (lf 12101532535098593321028) (lf 11140382753) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 2900074) (lf 9224281854147646013476) (lf 2900074) (lf 2900074)) (lf 3506491))) (node (node (node (lf 10403045515) (lf 3277179) (lf 10403045515) (lf 10403045515)) (node (lf 11879686313) (lf 6862963501421172195358) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 9224254819355742208012) (lf 14027448525) (lf 14027448525)) (node (lf 1974385) (lf 9076707919149887209540) (lf 1974385) (lf 1974385))) (node (node (lf 46732801155093) (lf 900812295390167080) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 7527109346167288709164) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577716439) (lf 9224470993237368012814) (lf 16577716439) (lf 16577716439)) (lf 136905775554777)) (node (node (lf 15944730714125) (lf 1080981569252753494) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341855) (lf 9150566947541339553850) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 7231925402294775332890) (lf 14832853149) (lf 14832853149)) (lf 3440913)) (node (node (lf 100067236438178) (lf 6863008534118911098904) (lf 100067236438178) (lf 100067236438178)) (node (lf 50033081294923) (lf 16375881844) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443547813) (lf 7453367402570055188518) (lf 16443547813) (lf 16443547813)) (lf 3490121))) (node (node (node (lf 86321394720901) (lf 810737552788455440) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089973376486105250) (lf 9150422816960100646942) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 185823505596499) (lf 6125057700878335901710) (lf 185823505596499) (lf 185823505596499)) (lf 16846348531)) (node (node (lf 954848893111279748) (lf 837765199141748782) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12416524441) (lf 9371909854331165917228) (lf 12416524441) (lf 12416524441)) (node (lf 14564384921) (lf 7453232284685629177876) (lf 14564384921) (lf 14564384921)) (lf 17114816755)) (node (node (lf 8117414157133615939732) (lf 6862891436130552741904) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96718788214909369626001440) (lf 1098966829160628236) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6375989279) (lf 9076897047244492931098) (lf 6375989279) (lf 6375989279)) (lf 3293467)) (node (node (lf 128105521160359) (lf 9150566928849641881624) (lf 128105521160359) (lf 128105521160359)) (node (lf 1679437) (lf 6124958620587021942796) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 9224443984833743274022) (lf 136904835670185) (lf 136904835670185)) (lf 3342675)))) (node (node (node (node (lf 1155205) (lf 3309923) (lf 1155205) (lf 1155205)) (node (lf 1433647) (lf 7895981168451274506268) (lf 1433647) (lf 1433647)) (node (lf 12322848423588720623630) (lf 9224065668171392303116) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16175112397) (lf 134153975529546) (lf 16175112397) (lf 16175112397))) (node (node (lf 96216999387275) (lf 734173611149213724) (lf 96216999387275) (lf 96216999387275)) (node (lf 101716973625493) (lf 7822320299542938452008) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 135249460641806) (lf 117112149942421) (lf 117112149942421)) (lf 9150688575524852891828)) (node (node (lf 1515673) (lf 837769597188259894) (lf 1515673) (lf 1515673)) (node (lf 1126003273486450842) (lf 9371909858729212428340) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 138003542139091) (lf 9224281845351552991252) (lf 138003542139091) (lf 138003542139091)) (lf 115457138711704186634747966)) (node (node (lf 270353) (lf 7822122132363240767512) (lf 270353) (lf 270353)) (node (lf 1026937276964864197) (lf 1107974028952256532) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 106390194915959185433296928) (lf 7748434241857140441124) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506477))) (node (node (node (lf 11342651537) (lf 3342709) (lf 11342651537) (lf 11342651537)) (node (lf 3288719377) (lf 9150422815860589019164) (lf 3288719377) (lf 3288719377)) (node (lf 14966972559) (lf 115458116829196) (lf 14966972559) (lf 14966972559)) (node (lf 13503584177088541573166) (lf 137455329034356) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 10035389090458612408334) (lf 918823944785068062) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 101717107957927) (lf 6862999537914772619308) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856315822162) (lf 7748542316153569624078) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 140204310421719)) (node (node (lf 102814874558603) (lf 954875282128011340) (lf 102814874558603) (lf 102814874558603)) (node (lf 1548461) (lf 9371927874227233570870) (lf 1548461) (lf 1548461)) (node (lf 9224371956933029609626) (lf 9002758790178584969242) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3187075)) (node (node (lf 6641602578041397330052) (lf 9371702677753190219800) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646789) (lf 945847192018108454) (lf 1646789) (lf 1646789)) (node (lf 1990891) (lf 9224443983734231646244) (lf 1990891) (lf 1990891)) (lf 3440961))) (node (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 16174686377) (lf 6862999530218191224862) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 81373390077966) (lf 14027432137) (lf 14027432137)) (node (lf 16175194345) (lf 9003083072441500418116) (lf 16175194345) (lf 16175194345))) (node (node (lf 10182981059645553180693) (lf 1080956280485314600) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 8120639543) (lf 7822320301741961707564) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 7231817312605183361044) (lf 1777753) (lf 1777753)) (lf 1121531563521933528)) (node (node (lf 51129237069837) (lf 1117024659922944112) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325179) (lf 8043735291414593568844) (lf 17114325179) (lf 17114325179)) (node (lf 1810637) (lf 9224173762259030786074) (lf 1810637) (lf 1810637)) (lf 3178773)) (node (node (lf 57727112241189) (lf 9371765728147973521432) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175328519692063703115) (lf 945863679390810145) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 66528037642281) (lf 9002893904764476096550) (lf 66528037642281) (lf 66528037642281)) (lf 3293515))) (node (node (node (lf 112710479093893) (lf 918823943845543952) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325524299827) (lf 8043699237328807100446) (lf 64325524299827) (lf 64325524299827)) (node (lf 133055269994707) (lf 8560027918612425900046) (lf 133055269994707) (lf 133055269994707)) (lf 16846315699)) (node (node (lf 12282224793) (lf 954858789453594670) (lf 12282224793) (lf 12282224793)) (node (lf 1531963) (lf 6863008549512073887796) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 107762072190996) (lf 16711885001) (lf 16711885001)) (lf 16846315707)) (node (node (lf 34636696870927) (lf 6862900443329807499280) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564833) (lf 9529729038) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 6567788577942053109796) (lf 17114587355) (lf 17114587355)) (lf 3490077)) (node (node (lf 12416524453) (lf 6862900449926877265948) (lf 12416524453) (lf 12416524453)) (node (lf 12249052440094493409292) (lf 7453124193896525578252) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1117020815994978472) (lf 115460666966066) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3424599)))) (node (node (node (node (lf 10000375941) (lf 3309929) (lf 10000375941) (lf 10000375941)) (node (lf 97318524477583) (lf 7600842270470639566876) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967755) (lf 9002749775282748817420) (lf 131405666967755) (lf 131405666967755)) (node (lf 1876173) (lf 130855977467986) (lf 1876173) (lf 1876173))) (node (node (lf 113811198713999) (lf 810737553593761820) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702322458773) (lf 7600977385056530694184) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771093) (lf 7748434229762512535566) (lf 134704738771093) (lf 134704738771093)) (lf 66528440148023)) (node (node (lf 1269787) (lf 918836589504331834) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 7527109351664846848054) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139035) (lf 7453223280784909303834) (lf 138003542139035) (lf 138003542139035)) (lf 140204578889967)) (node (node (lf 1319057) (lf 9371648634557661675544) (lf 1319057) (lf 1319057)) (node (lf 1026937276964839556) (lf 10805788698) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1826977) (lf 8560172045895129923620) (lf 1826977) (lf 1826977)) (lf 3227955))) (node (node (node (lf 92369178460292) (lf 3309943) (lf 92369178460292) (lf 92369178460292)) (node (lf 7583703085) (lf 7822347314543632957468) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 135249326424076) (lf 1712209) (lf 1712209)) (node (lf 132507191861423) (lf 9224254840246463135794) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 11879456911) (lf 981874339568369694) (lf 11879456911) (lf 11879456911)) (node (lf 105015642841255) (lf 7896017206044386557996) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577667287) (lf 9002956941965119864846) (lf 16577667287) (lf 16577667287)) (lf 1117028513516011702)) (node (node (lf 120409073901723) (lf 981897979403911246) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341807) (lf 8043699252721969889338) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 107762474844186) (lf 6241869901) (lf 6241869901)) (lf 3449251)) (node (node (lf 8412526040113556504708) (lf 7895981166252251250712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1777865) (lf 13153894433) (lf 1777865) (lf 1777865)) (node (lf 1908965) (lf 115459861659686) (lf 1908965) (lf 1908965)) (lf 3547567))) (node (node (node (lf 42334217805837) (lf 3506559) (lf 42334217805837) (lf 42334217805837)) (node (lf 1378133375436881971) (lf 8043600158137004769310) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027399313) (lf 9002677718788222386190) (lf 14027399313) (lf 14027399313)) (node (lf 132507191877809) (lf 9224317903835385970762) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108525703317) (lf 810742501865848876) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639513) (lf 7822338316140471222316) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 6125057704176870785044) (lf 5973401625) (lf 5973401625)) (lf 1121530463204868280)) (node (node (lf 103914386186389) (lf 5829855753602429288464) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819226783) (lf 725157614727577612) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 9224254827052323602458) (lf 6376087639) (lf 6376087639)) (lf 3326229)) (node (node (lf 10920940896786848227366) (lf 7822320290746845429784) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 120410416455883) (lf 1098986072023400516) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361844068098088) (lf 8781559997477323096102) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3490125))) (node (node (node (lf 7527046280383705464964) (lf 1080953530431176720) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538661720085) (lf 8855419026968287068190) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972369429) (lf 91268994875406) (lf 48933972369429) (lf 48933972369429)) (lf 204517216788532)) (node (node (lf 12215107736) (lf 1116988376039227438) (lf 12215107736) (lf 12215107736)) (node (lf 11585104751533025091610) (lf 7822257255745224917044) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 51133398278219) (lf 130851816718356) (lf 51133398278219) (lf 51133398278219)) (lf 9372076526007534436538)) (node (node (lf 86441664369572614550798350) (lf 8043492064049366286352) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515697) (lf 1098956383061966862) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 8781397866791225835556) (lf 14967038111) (lf 14967038111)) (lf 3490079)) (node (node (lf 8560118009301034123428) (lf 7822131141761518780444) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980293) (lf 6051198665889813790732) (lf 13758980293) (lf 13758980293)) (node (lf 8255266891) (lf 135251876560946) (lf 8255266891) (lf 8255266891)) (lf 3318163)))) (node (node (node (node (lf 13221666949) (lf 3441009) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 8043591149838238384156) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967695) (lf 7748380185467472363532) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 130857453863016) (lf 1957999) (lf 1957999))) (node (node (lf 783713206245908618) (lf 954852741669879836) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9002839869819446395028) (lf 9371864816135868874792) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 9224173755661961019406) (lf 134704470204565) (lf 134704470204565)) (lf 1684412239320891446)) (node (node (lf 50031738740763) (lf 981886984287633466) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107381) (lf 7822320307239519846454) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356811) (lf 9076536759274302636058) (lf 138003676356811) (lf 138003676356811)) (lf 140204310388959)) (node (node (lf 1351717) (lf 6641539518842936737816) (lf 1351717) (lf 1351717)) (node (lf 1753288) (lf 801730902282879012) (lf 1753288) (lf 1753288)) (node (lf 1777873) (lf 9224254832549881741348) (lf 1777873) (lf 1777873)) (lf 3391797))) (node (node (node (lf 109962438312080) (lf 3539321) (lf 109962438312080) (lf 109962438312080)) (node (lf 11879702701) (lf 9150566931048665137180) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 9002812825677532119052) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262788374702) (lf 9076743938051301589042) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7674638256168252850316) (lf 774711505823563816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16577388723) (lf 7822239236948668891180) (lf 16577388723) (lf 16577388723)) (node (lf 14967038163) (lf 9076842997451894620174) (lf 14967038163) (lf 14967038163)) (lf 113643749955258445950812216)) (node (node (lf 981886983952629915) (lf 981901277938794580) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228309023) (lf 9371900854828492554298) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 130852219371546) (lf 6241755165) (lf 6241755165)) (lf 3244301)) (node (node (lf 1324087980348211239) (lf 7527082313574408159256) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14564270277) (lf 14093533217) (lf 14564270277) (lf 14564270277)) (node (lf 2007269) (lf 135251071254566) (lf 2007269) (lf 2007269)) (lf 3260741))) (node (node (node (lf 112709673787531) (lf 734173610343907344) (lf 112709673787531) (lf 112709673787531)) (node (lf 102816619602099) (lf 7822257243650597011486) (lf 102816619602099) (lf 102816619602099)) (node (lf 50033618231379) (lf 7748326143371455447054) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896691) (lf 9076897073632771997770) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339626117) (lf 954857689941966892) (lf 99516339626117) (lf 99516339626117)) (node (lf 16711622839) (lf 7896161321232462676012) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 7748371182666264117268) (lf 8120901657) (lf 8120901657)) (lf 1702429936633856090)) (node (node (lf 121506572181645) (lf 8043465042451602014224) (lf 121506572181645) (lf 121506572181645)) (node (lf 1056831) (lf 9395511308) (lf 1056831) (lf 1056831)) (node (lf 6376054863) (lf 9076743924857162055706) (lf 6376054863) (lf 6376054863)) (lf 3522841)) (node (node (lf 128104447402149) (lf 9371864807339775852568) (lf 128104447402149) (lf 128104447402149)) (node (lf 981897982156300426) (lf 1098993768604794962) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 128108474212521) (lf 9224317884044176670758) (lf 128108474212521) (lf 128108474212521)) (lf 3195219))) (node (node (node (lf 1171471) (lf 734173610880778264) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 7379508369780556333096) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 9002758783581515202574) (lf 64327135043605) (lf 64327135043605)) (lf 16443662549)) (node (node (lf 14362787998) (lf 900818892459933748) (lf 14362787998) (lf 14362787998)) (node (lf 105015911276699) (lf 7896107282434980642868) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 7453286327881157722132) (lf 52232909840411) (lf 52232909840411)) (lf 2056413)) (node (node (lf 14966579355) (lf 8043564121643404345360) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 10805739540) (lf 1613893) (lf 1613893)) (node (lf 778333) (lf 115459727441956) (lf 778333) (lf 778333)) (lf 3260709)) (node (node (lf 97318390243469) (lf 9150296715071022415900) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738501) (lf 7453151215494289850380) (lf 14832738501) (lf 14832738501)) (node (lf 16846282987) (lf 127556503011396) (lf 16846282987) (lf 16846282987)) (lf 3473761))))) (node (node (node (node (node (lf 1335429) (lf 3195235) (lf 1335429) (lf 1335429)) (node (lf 11611185293) (lf 7379472334386467536924) (lf 11611185293) (lf 11611185293)) (node (lf 52232104534031) (lf 7748326142271943819276) (lf 52232104534031) (lf 52232104534031)) (node (lf 1925293) (lf 115462277578826) (lf 1925293) (lf 1925293))) (node (node (lf 5301854223) (lf 1080953530968047640) (lf 5301854223) (lf 5301854223)) (node (lf 99517816152213) (lf 7379517376979811090472) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330785989) (lf 127552879132686) (lf 121510330785989) (lf 121510330785989)) (lf 136905641074869)) (node (node (lf 10330573028833030774804) (lf 981883685752750132) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1126004373065261234) (lf 9371900851529957670964) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 104576584825608357357961242) (lf 8560199058696801173524) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2089087)) (node (node (lf 270367) (lf 5829873772398985314328) (lf 270367) (lf 270367)) (node (lf 178126521466949) (lf 1044923634168954900) (lf 178126521466949) (lf 178126521466949)) (node (lf 761889) (lf 137449960325156) (lf 761889) (lf 761889)) (lf 3522857))) (node (node (node (lf 11342651525) (lf 3178869) (lf 11342651525) (lf 11342651525)) (node (lf 1071961176664227982) (lf 7822257242551085383708) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609439694991) (lf 97865930522636) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129856700463) (lf 135255903092846) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10035244966473436872716) (lf 810737553727979550) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 34638307680295) (lf 9371909852132142661672) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002017000365523092) (lf 9002893891570336563214) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204444672215)) (node (node (lf 87421711769739) (lf 1080973872671359048) (lf 87421711769739) (lf 87421711769739)) (node (lf 12685058205) (lf 9371900852629469298742) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675210) (lf 7453232287984164061210) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056895)) (node (node (lf 99517413531813) (lf 9150296712871999160344) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399365) (lf 11141390374) (lf 14027399365) (lf 14027399365)) (node (lf 1925349) (lf 9002956954059747770404) (lf 1925349) (lf 1925349)) (lf 3350935))) (node (node (node (lf 13624270987) (lf 3309947) (lf 13624270987) (lf 13624270987)) (node (lf 11879686289) (lf 8043555122140730982430) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 9002956940865608237068) (lf 14027448521) (lf 14027448521)) (node (lf 13577380161132323012656) (lf 9002956971651933814852) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 46732801187861) (lf 918826693899681832) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 7896044227642150830124) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 9224480000436622770190) (lf 1827031) (lf 1827031)) (lf 136905775456441)) (node (node (lf 33537051025429) (lf 1144031964036055126) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819325111) (lf 9371927876426256826426) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 7748434236359582302234) (lf 14832804045) (lf 14832804045)) (lf 3457297)) (node (node (lf 1384489) (lf 7822239225953552613400) (lf 1384489) (lf 1384489)) (node (lf 58829174317131) (lf 16509747233) (lf 58829174317131) (lf 58829174317131)) (node (lf 15369543845) (lf 7748515307749944885286) (lf 15369543845) (lf 15369543845)) (lf 3162443))) (node (node (node (lf 95118293082253) (lf 819744752043212816) (lf 95118293082253) (lf 95118293082253)) (node (lf 1089973376620322978) (lf 9371783745845017919518) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 120410953392339) (lf 90169483231246) (lf 120410953392339) (lf 120410953392339)) (lf 16577880275)) (node (node (lf 954862087519273109) (lf 900815593925050414) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16711622825) (lf 9371927868729675431980) (lf 16711622825) (lf 16711622825)) (node (lf 14564368585) (lf 7748380189865518874644) (lf 14564368585) (lf 14564368585)) (lf 17114816731)) (node (node (lf 8117414157133615939724) (lf 7600761199080276983824) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564861) (lf 1125988426924900364) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 9224470999834437779482) (lf 8523603999) (lf 8523603999)) (lf 3326235)) (node (node (lf 15637749927) (lf 6198817663272125448220) (lf 15637749927) (lf 15637749927)) (node (lf 44535388921869) (lf 78074720927756) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117024664621449416) (lf 9224480013630762303526) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3391829)))) (node (node (node (node (lf 1220741) (lf 3342691) (lf 1220741) (lf 1220741)) (node (lf 61026049777679) (lf 8043555121041219354652) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465358) (lf 6125057699778824273932) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974477) (lf 135253487173706) (lf 1974477) (lf 1974477))) (node (node (lf 113809185431691) (lf 756694358065217564) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702591025317) (lf 7896107275837910876200) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319253) (lf 137448483930126) (lf 134704470319253) (lf 134704470319253)) (lf 2023543)) (node (node (lf 1777817) (lf 927841589735833654) (lf 1777817) (lf 1777817)) (node (lf 1126004372998078618) (lf 9371927873127721943092) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 121510733439131) (lf 6125057707475405668378) (lf 121510733439131) (lf 121510733439131)) (lf 115457138711704186634616894)) (node (node (lf 1319071) (lf 7895909108658213191704) (lf 1319071) (lf 1319071)) (node (lf 954875284611965060) (lf 1125988427461771284) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1827037) (lf 9002812838871671652388) (lf 1827037) (lf 1827037)) (lf 3457327))) (node (node (node (lf 13490135185) (lf 3211639) (lf 13490135185) (lf 13490135185)) (node (lf 7583703087) (lf 9371783744745506291740) (lf 7583703087) (lf 7583703087)) (node (lf 16040714383) (lf 127552744914956) (lf 16040714383) (lf 16040714383)) (node (lf 13503584176538449985582) (lf 137455463252086) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10035389090458612408332) (lf 927831144039825438) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12416639155) (lf 7379508371979579588652) (lf 12416639155) (lf 12416639155)) (node (lf 1540295950055702615) (lf 8781559984283183562766) (lf 1540295950055702615) (lf 1540295950055702615)) (lf 140204310192311)) (node (node (lf 120407060603019) (lf 981896879892283468) (lf 120407060603019) (lf 120407060603019)) (node (lf 1548445) (lf 7896107285733515526202) (lf 1548445) (lf 1548445)) (node (lf 9224362949183415074970) (lf 9076545766473557393434) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3252619)) (node (node (lf 8412526040113757855906) (lf 6641602569237720039448) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15638077641) (lf 1125991177113255974) (lf 15638077641) (lf 15638077641)) (node (lf 1925283) (lf 97867675353126) (lf 1925283) (lf 1925283)) (lf 3473729))) (node (node (node (lf 24740957921293) (lf 3408255) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686353) (lf 7822230222052832739358) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 7231790287708884205582) (lf 16174948557) (lf 16174948557)) (node (lf 16175194321) (lf 9076870048736472842308) (lf 16175194321) (lf 16175194321))) (node (node (lf 1243039680132481045) (lf 1116985077504344104) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 3825639465) (lf 7896107278036934131756) (lf 3825639465) (lf 3825639465)) (node (lf 5973401685) (lf 9002704743684521541652) (lf 5973401685) (lf 5973401685)) (lf 1121531563521933496)) (node (node (lf 85837127663781805736280084) (lf 1144046257687216240) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819292335) (lf 88520082333708) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 8560172040397571784730) (lf 14832738461) (lf 14832738461)) (lf 3227925)) (node (node (lf 57727649128485) (lf 7896044216647034552344) (lf 57727649128485) (lf 57727649128485)) (node (lf 1486246156383649867) (lf 945863684692525124) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 62129453998121) (lf 9076680881059448520742) (lf 62129453998121) (lf 62129453998121)) (lf 3342667))) (node (node (node (lf 112711552835717) (lf 927831143100301328) (lf 112711552835717) (lf 112711552835717)) (node (lf 29140480991253) (lf 8043708244528061857822) (lf 29140480991253) (lf 29140480991253)) (node (lf 133055538430163) (lf 9002749776382260445198) (lf 133055538430163) (lf 133055538430163)) (lf 16309182643)) (node (node (lf 14429708441) (lf 963865988708352046) (lf 14429708441) (lf 14429708441)) (node (lf 67624059232283) (lf 7379517383576880857140) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564270233) (lf 111060607123476) (lf 14564270233) (lf 14564270233)) (lf 16846119099)) (node (node (lf 52228882915343) (lf 7526983229984559317008) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548473) (lf 10805690382) (lf 1548473) (lf 1548473)) (node (lf 14967070879) (lf 7231871364596804927524) (lf 14967070879) (lf 14967070879)) (lf 3359007)) (node (node (lf 15637749925) (lf 7379409283991684235292) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082885) (lf 7748272099076415275020) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925227) (lf 127555295051826) (lf 1925227) (lf 1925227)) (lf 3490135)))) (node (node (node (node (lf 11074117765) (lf 3342697) (lf 11074117765) (lf 11074117765)) (node (lf 131403519221927) (lf 7822203199355556839452) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300559) (lf 91268860657676) (lf 114912858300559) (lf 114912858300559)) (node (lf 1876141) (lf 134154512400466) (lf 1876141) (lf 1876141))) (node (node (lf 113810124955787) (lf 837759151358033948) (lf 113810124955787) (lf 113810124955787)) (node (lf 6936804533563976614036) (lf 7822338313941447966760) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206597) (lf 8560090969007209201678) (lf 134705007206597) (lf 134705007206597)) (lf 69826975031351)) (node (node (lf 32437673631771) (lf 927843788759089210) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074925) (lf 7822257256844736544822) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066955) (lf 7748371185964799000602) (lf 122610245066955) (lf 122610245066955)) (lf 140204578889951)) (node (node (lf 1351843) (lf 6198817661073102192664) (lf 1351843) (lf 1351843)) (node (lf 14430101705) (lf 747687708901818404) (lf 14430101705) (lf 14430101705)) (node (lf 1810649) (lf 8781532974780047196196) (lf 1810649) (lf 1810649)) (lf 3277107))) (node (node (node (lf 109961364504708) (lf 3424633) (lf 109961364504708) (lf 109961364504708)) (node (lf 3288670225) (lf 8043735265026314502172) (lf 3288670225) (lf 3288670225)) (node (lf 5436465229) (lf 137448349712396) (lf 5436465229) (lf 5436465229)) (node (lf 140203773485263) (lf 8560199075189475590194) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14026940559) (lf 1080953531370700830) (lf 14026940559) (lf 14026940559)) (node (lf 12819292339) (lf 9371756731943835041836) (lf 12819292339) (lf 12819292339)) (node (lf 1777879) (lf 9076743918260092289038) (lf 1777879) (lf 1777879)) (lf 1144050111280234678)) (node (node (lf 120409073868939) (lf 1080977171206242382) (lf 120409073868939) (lf 120409073868939)) (node (lf 4228341791) (lf 9371864826031473524794) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 111061009776666) (lf 6241869853) (lf 6241869853)) (lf 3482023)) (node (node (lf 1368103) (lf 6715425574329711493144) (lf 1368103) (lf 1368103)) (node (lf 1908937) (lf 13154656324) (lf 1908937) (lf 1908937)) (node (lf 16443580645) (lf 127554489745446) (lf 16443580645) (lf 16443580645)) (lf 3178821))) (node (node (node (lf 1206988891270283277) (lf 3539327) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 168228903354419) (lf 7379535385880762466334) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948497) (lf 6051225688587089690638) (lf 16174948497) (lf 16174948497)) (node (lf 16175145169) (lf 8781695125257353756746) (lf 16175145169) (lf 16175145169))) (node (node (lf 99516071190661) (lf 837764099630121004) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639157) (lf 7896125292435443646508) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 90169885884436) (lf 5973385289) (lf 5973385289)) (lf 2056315)) (node (node (lf 121506572230805) (lf 6641512492847125954576) (lf 121506572230805) (lf 121506572230805)) (node (lf 17114325167) (lf 747674506507853836) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 9224281848650087874586) (lf 6376087631) (lf 6376087631)) (lf 3408153)) (node (node (lf 10920940896786848227364) (lf 7896107267041817853976) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 113813212455051) (lf 1107993268392067105) (lf 113813212455051) (lf 113813212455051)) (node (lf 1621357445551554600) (lf 9002920926362240368678) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3408207))) (node (node (node (lf 7527046286980976582794) (lf 1116982327450206224) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 64324987297813) (lf 9150566932148176764958) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158341) (lf 7231871352502177021966) (lf 64327135158341) (lf 64327135158341)) (lf 1675405039931916340)) (node (node (lf 14362591384) (lf 1144009973803499566) (lf 14362591384) (lf 14362591384)) (node (lf 103916399648923) (lf 7896044232040197341236) (lf 103916399648923) (lf 103916399648923)) (node (lf 67626206978131) (lf 134150351650836) (lf 67626206978131) (lf 67626206978131)) (lf 2056437)) (node (node (lf 10551960982613844549646) (lf 6420241635954756255760) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1515681) (lf 725164212334313492) (lf 1515681) (lf 1515681)) (node (lf 17114587343) (lf 97867541135396) (lf 17114587343) (lf 17114587343)) (lf 3522847)) (node (node (lf 1417261) (lf 7895918118056491204636) (lf 1417261) (lf 1417261)) (node (lf 14832738507) (lf 6124985642184786214924) (lf 14832738507) (lf 14832738507)) (node (lf 1958123) (lf 137450899849266) (lf 1958123) (lf 1958123)) (lf 3375457)))) (node (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 855780697969049742) (lf 6863008536317934354460) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14966972619) (lf 8560036924712169029644) (lf 14966972619) (lf 14966972619)) (node (lf 69826572574827) (lf 134155988795496) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 927828394321764490) (lf 981874339434151964) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9002857884217955877012) (lf 7896161319033439420456) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 7453367389375915655182) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1684415537855774774)) (node (node (lf 1270046982769180699) (lf 1080966176089964602) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12685107373) (lf 7896107283534492270646) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855819) (lf 9224110711864247484442) (lf 138003407855819) (lf 138003407855819)) (lf 1148555360443678942)) (node (node (lf 29140078370853) (lf 6862900447727854010392) (lf 29140078370853) (lf 29140078370853)) (node (lf 1753294) (lf 945846087204503585) (lf 1753294) (lf 1753294)) (node (lf 1777825) (lf 7748542328248197529636) (lf 1777825) (lf 1777825)) (lf 3359031))) (node (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 11879702697) (lf 9371927859933582409756) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 9076599801972504543244) (lf 5436448785) (lf 5436448785)) (node (lf 1080995317913600174) (lf 9224317890641246437426) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1220629) (lf 783718705078321192) (lf 1220629) (lf 1220629)) (node (lf 12819292327) (lf 8043600165833586163756) (lf 12819292327) (lf 12819292327)) (node (lf 16577650899) (lf 9224416950041839468558) (lf 16577650899) (lf 16577650899)) (lf 113643749955258445145505848)) (node (node (lf 981886983818403978) (lf 1080980469741125716) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8523341879) (lf 8043744288718243676218) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 134150754304026) (lf 14832853205) (lf 14832853205)) (lf 3293453)) (node (node (lf 100617059377319) (lf 7822230218754297856024) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638012101) (lf 15570108449) (lf 15638012101) (lf 15638012101)) (node (lf 1876165) (lf 137450094542886) (lf 1876165) (lf 1876165)) (lf 3293509))) (node (node (node (lf 95118293049483) (lf 756694357259911184) (lf 95118293049483) (lf 95118293049483)) (node (lf 133603213631667) (lf 7896044219945569435678) (lf 133603213631667) (lf 133603213631667)) (node (lf 1522266157846528083) (lf 8781343811501069385742) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16846332147) (lf 9224471026222716846154) (lf 16846332147) (lf 16846332147))) (node (node (lf 117110136348821) (lf 1144008874291871788) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622761) (lf 8043735273822407524396) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 9002749779680795328532) (lf 14564384981) (lf 14564384981)) (lf 1702429936633856058)) (node (node (lf 121508719730837) (lf 9150269686876188377104) (lf 121508719730837) (lf 121508719730837)) (node (lf 499769) (lf 10805673996) (lf 499769) (lf 499769)) (node (lf 8523604055) (lf 9076843004048964386842) (lf 8523604055) (lf 8523604055)) (lf 3162395)) (node (node (lf 11879653543) (lf 9150539907251877609496) (lf 11879653543) (lf 11879653543)) (node (lf 1053955576194228362) (lf 1126015366369067090) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 136905372803273) (lf 8781695105466144456742) (lf 136905372803273) (lf 136905372803273)) (lf 3227987))) (node (node (node (lf 2080514063) (lf 783715955561054232) (lf 2080514063) (lf 2080514063)) (node (lf 134702591025331) (lf 7527082322370501181480) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762089264516544363790356) (lf 97866064740366) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 134706483601589)) (node (node (lf 1253401) (lf 918833290969448500) (lf 1253401) (lf 1253401)) (node (lf 138001528610995) (lf 9371846808334429126708) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626072694859) (lf 7453367392674450538516) (lf 67626072694859) (lf 67626072694859)) (lf 2056381)) (node (node (lf 12819095695) (lf 7822230214356251344912) (lf 12819095695) (lf 12819095695)) (node (lf 46734412161093) (lf 882786895388745748) (lf 46734412161093) (lf 46734412161093)) (node (lf 778329) (lf 127554355527716) (lf 778329) (lf 778329)) (lf 3309861)) (node (node (lf 11879686309) (lf 9371657643955939688476) (lf 11879686309) (lf 11879686309)) (node (lf 121509793800333) (lf 7748299120674179547148) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 130855037943876) (lf 16040943819) (lf 16040943819)) (lf 3490145))))) (node (node (node (node (node (lf 1335435) (lf 3228003) (lf 1335435) (lf 1335435)) (node (lf 12684992653) (lf 7527046286976412385308) (lf 12684992653) (lf 12684992653)) (node (lf 61028197556239) (lf 9002704739286475030540) (lf 61028197556239) (lf 61028197556239)) (node (lf 15772262573) (lf 127556905664586) (lf 15772262573) (lf 15772262573))) (node (node (lf 43433863667727) (lf 1116982327987077144) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322573477) (lf 7896026211044618059816) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510330785941) (lf 130851414065166) (lf 121510330785941) (lf 121510330785941)) (lf 16443547861)) (node (node (lf 1253525) (lf 1080962877555081268) (lf 1253525) (lf 1253525)) (node (lf 9224227824150620029082) (lf 8043744285419708792884) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357895706) (lf 8781559987581718446100) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 69827243729007)) (node (node (lf 270365) (lf 6641530511643681980440) (lf 270365) (lf 270365)) (node (lf 117111747322053) (lf 1098959680723755028) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056857) (lf 7231925407792333471780) (lf 1056857) (lf 1056857)) (lf 3391789))) (node (node (node (lf 13490135173) (lf 3277173) (lf 13490135173) (lf 13490135173)) (node (lf 1450033) (lf 8043618171436002656284) (lf 1450033) (lf 1450033)) (node (lf 131405532717199) (lf 107761535320076) (lf 131405532717199) (lf 131405532717199)) (node (lf 61030076637231) (lf 137454926381166) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10035389081661512728588) (lf 819744752982736926) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 65424633258023) (lf 9371927866530652176424) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002018649834291348) (lf 9076680867865308987406) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140204444672183)) (node (node (lf 102815008792731) (lf 1117002669690388552) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548469) (lf 8043744286519220420662) (lf 1548469) (lf 1548469)) (node (lf 8191345281055680184474) (lf 7748380193164053757978) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1056889)) (node (node (lf 99517145063557) (lf 6715371531134182948888) (lf 99517145063557) (lf 99517145063557)) (node (lf 14564270277) (lf 11141128230) (lf 14564270277) (lf 14564270277)) (node (lf 1990885) (lf 9076743930354720194596) (lf 1990885) (lf 1990885)) (lf 3375425))) (node (node (node (lf 13624369291) (lf 3416479) (lf 13624369291) (lf 13624369291)) (node (lf 16174686381) (lf 6862972508620426952734) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 9076743917160580661260) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279995991730552880) (lf 8781695121958818873412) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1243022086335823893) (lf 927833893154439208) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 3825655861) (lf 8043618180232095678508) (lf 3825655861) (lf 3825655861)) (node (lf 16577716439) (lf 6051225691885624573972) (lf 16577716439) (lf 16577716439)) (lf 136905641238745)) (node (node (lf 51129237069845) (lf 1080983768276009050) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325103) (lf 9372062984415078187066) (lf 12819325103) (lf 12819325103)) (node (lf 1810645) (lf 9002812833374113513498) (lf 1810645) (lf 1810645)) (lf 3490065)) (node (node (lf 26940786663461) (lf 7896026202248525037592) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979623499) (lf 16778215457) (lf 58829979623499) (lf 58829979623499)) (node (lf 1908841) (lf 8560172046994641551398) (lf 1908841) (lf 1908841)) (lf 3244363))) (node (node (node (lf 112710479126669) (lf 837759150552727568) (lf 112710479126669) (lf 112710479126669)) (node (lf 1482805) (lf 8043681222930297585694) (lf 1482805) (lf 1482805)) (node (lf 133605361377491) (lf 6567779558648170446862) (lf 133605361377491) (lf 133605361377491)) (lf 16577880243)) (node (node (lf 954862087250813060) (lf 918829992434565166) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16711622809) (lf 8043618181331607306286) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 9002758786880050085908) (lf 16711885013) (lf 16711885013)) (lf 17114816699)) (node (node (lf 8117414157133615890572) (lf 8043483056850111528976) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564857) (lf 738678859104550926) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 9224480007033692536858) (lf 14967070935) (lf 14967070935)) (lf 3391773)) (node (node (lf 11879653541) (lf 6346391615862070296604) (lf 11879653541) (lf 11879653541)) (node (lf 42336231399437) (lf 6567680478356856487948) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621449384) (lf 107764085456946) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3539285)))) (node (node (node (node (lf 1351813) (lf 3178857) (lf 1351813) (lf 1351813)) (node (lf 11142328850567662002190) (lf 9371720694350722990108) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 12322920488879407095822) (lf 90169349013516) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 1974445) (lf 137452510462026) (lf 1974445) (lf 1974445))) (node (node (lf 96217938927759) (lf 774708756574732316) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025301) (lf 8043681228427855724584) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771141) (lf 7231925395697705566222) (lf 134704738771141) (lf 134704738771141)) (lf 69827109511255)) (node (node (lf 12416393365) (lf 1144014371850010678) (lf 12416393365) (lf 12416393365)) (node (lf 4094124085) (lf 9372062981116543303732) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139083) (lf 90170288537626) (lf 138003542139083) (lf 138003542139083)) (lf 115457138711704186097745982)) (node (node (lf 1319069) (lf 8043483061248158040088) (lf 1319069) (lf 1319069)) (node (lf 1026932878649892996) (lf 747686059164614682) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1827033) (lf 7453367401470543560740) (lf 1827033) (lf 1827033)) (lf 3162419))) (node (node (node (lf 13490266257) (lf 3252619) (lf 13490266257) (lf 13490266257)) (node (lf 3288703017) (lf 7822338307344378200092) (lf 3288703017) (lf 3288703017)) (node (lf 131406606491791) (lf 130851279847436) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203907735759) (lf 7453367409167124955186) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9731956877) (lf 954852741804097566) (lf 9731956877) (lf 9731956877)) (node (lf 12416639143) (lf 7527082324569524437036) (lf 12416639143) (lf 12416639143)) (node (lf 14564384979) (lf 9224281842053018107918) (lf 14564384979) (lf 14564384979)) (lf 1144050661371822294)) (node (node (lf 120409073885339) (lf 1080976071694614604) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 9371846811632964010042) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 9224119719063502241818) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3350935)) (node (node (lf 8412490009117514285188) (lf 6715389545532692463640) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1712329) (lf 11945787425) (lf 1712329) (lf 1712329)) (node (lf 1990819) (lf 107763280150566) (lf 1990819) (lf 1990819)) (lf 3506497))) (node (node (node (lf 42333143965709) (lf 3441023) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 8043591150937750011934) (lf 1466419) (lf 1466419)) (node (lf 14027432081) (lf 7453151216593801478158) (lf 14027432081) (lf 14027432081)) (node (lf 16175194289) (lf 9224480030123436720196) (lf 16175194289) (lf 16175194289))) (node (node (lf 1243039680132513813) (lf 1144006675268616232) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 3825639449) (lf 8043681230626878980140) (lf 3825639449) (lf 3825639449)) (node (lf 5973401673) (lf 9076491719979493965844) (lf 5973401673) (lf 5973401673)) (lf 1121531563521802424)) (node (node (lf 85837127663781805736230924) (lf 1144050655733727352) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819292319) (lf 134151224172660) (lf 12819292319) (lf 12819292319)) (node (lf 1810589) (lf 8781532969282489057306) (lf 1810589) (lf 1810589)) (lf 3277077)) (node (node (lf 57728185999397) (lf 8043618169236979400728) (lf 57728185999397) (lf 57728185999397)) (node (lf 1486246157188956235) (lf 945863682545041476) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 66527500509225) (lf 9224254833649393369126) (lf 66527500509225) (lf 66527500509225)) (lf 3391821))) (node (node (node (lf 112711552966797) (lf 954852740864573456) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987412517) (lf 8043735266125826129950) (lf 64324987412517) (lf 64324987412517)) (node (lf 133055538446547) (lf 9076536752677232869390) (lf 133055538446547) (lf 133055538446547)) (lf 2007157)) (node (node (lf 14429905049) (lf 981880387217866798) (lf 14429905049) (lf 14429905049)) (node (lf 67623924949019) (lf 9371765743541136310324) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711884953) (lf 115458653700116) (lf 16711884953) (lf 16711884953)) (lf 140204578857179)) (node (node (lf 52231030431771) (lf 7822131135164449013776) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548465) (lf 801718807654973454) (lf 1548465) (lf 1548465)) (node (lf 14967038159) (lf 7453232293481722200100) (lf 14967038159) (lf 14967038159)) (lf 3440927)) (node (node (lf 15637815465) (lf 7526983236581629083676) (lf 15637815465) (lf 15637815465)) (node (lf 14027432139) (lf 8781289767206029213708) (lf 14027432139) (lf 14027432139)) (node (lf 8255299691) (lf 130853829984306) (lf 8255299691) (lf 8255299691)) (lf 3391835)))) (node (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (node (lf 105015105872015) (lf 6862999529118679597084) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040730831) (lf 6567788564747913576460) (lf 16040730831) (lf 16040730831)) (node (lf 1679533) (lf 135254024044626) (lf 1679533) (lf 1679533))) (node (node (lf 113811198697611) (lf 918823944650850332) (lf 113811198697611) (lf 113811198697611)) (node (lf 9002857885867424759972) (lf 7896125290236420390952) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 9002812826777043746830) (lf 121510330671253) (lf 121510330671253)) (lf 1684415537923154006)) (node (node (lf 50029859676187) (lf 954865386523361338) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074909) (lf 7896044233139708969014) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356819) (lf 8781388854094412939290) (lf 138003676356819) (lf 138003676356819)) (lf 140204578824415)) (node (node (lf 1368227) (lf 6346391613663047041048) (lf 1368227) (lf 1368227)) (node (lf 14362984648) (lf 11006148641) (lf 14362984648) (lf 14362984648)) (node (lf 1810641) (lf 9002893903664964468772) (lf 1810641) (lf 1810641)) (lf 3309875))) (node (node (node (lf 109962438246532) (lf 3449251) (lf 109962438246532) (lf 109962438246532)) (node (lf 7583703081) (lf 9371900838335818137628) (lf 7583703081) (lf 7583703081)) (node (lf 5436465225) (lf 7231925394598193938444) (lf 5436465225) (lf 5436465225)) (node (lf 140203773255855) (lf 9002920932959310135346) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 11879456909) (lf 1116982328389730334) (lf 11879456909) (lf 11879456909)) (node (lf 12282388647) (lf 7379517379178834346028) (lf 12282388647) (lf 12282388647)) (node (lf 16577667287) (lf 9224317870850037137422) (lf 16577667287) (lf 16577667287)) (lf 2039929)) (node (node (lf 837756402579759242) (lf 1117005968225271886) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8523341883) (lf 8043708259921224646714) (lf 8523341883) (lf 8523341883)) (node (lf 6241820749) (lf 115459056353306) (lf 6241820749) (lf 6241820749)) (lf 3514795)) (node (node (lf 30239724216359) (lf 6862999526919656341528) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035269) (lf 13556596769) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 130853024677926) (lf 15638241477) (lf 15638241477)) (lf 3195205))) (node (node (node (lf 1207006483456327693) (lf 734170311808974864) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 168229171789875) (lf 7527109338470707314718) (lf 168229171789875) (lf 168229171789875)) (node (lf 8855378520966094717072) (lf 84671925010446) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16174948529) (lf 9224416983027188301898) (lf 16174948529) (lf 16174948529))) (node (node (lf 117108257235077) (lf 918828892922937388) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639145) (lf 8043699245025388494892) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 7231862348601457147924) (lf 5973385241) (lf 5973385241)) (lf 69827243499579)) (node (node (lf 121506572230797) (lf 7526956208386795044880) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325151) (lf 747686058225090572) (lf 17114325151) (lf 17114325151)) (node (lf 8523604059) (lf 8560235090792355086362) (lf 8523604059) (lf 8523604059)) (lf 3424537)) (node (node (lf 101716168335525) (lf 8043681219631762702360) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410416439435) (lf 945866983227408458) (lf 120410416439435) (lf 120410416439435)) (node (lf 1621361843598065704) (lf 9224281855247157641254) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3457359))) (node (node (node (lf 7527046286980775231620) (lf 1144003925214478352) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93089501971846011145191444) (lf 9371927861033094037534) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 46734814781461) (lf 7748380186566983991310) (lf 46734814781461) (lf 46734814781461)) (lf 204517015191604)) (node (node (lf 14362787992) (lf 819754099167117364) (lf 14362787992) (lf 14362787992)) (node (lf 138001394393267) (lf 8043618184630142189620) (lf 138001394393267) (lf 138001394393267)) (node (lf 52232909905995) (lf 135249863294996) (lf 52232909905995) (lf 52232909905995)) (lf 16846332125)) (node (node (lf 10671579279) (lf 7600833256674315042832) (lf 10671579279) (lf 10671579279)) (node (lf 1450145) (lf 738678859507204116) (lf 1450145) (lf 1450145)) (node (lf 14966972575) (lf 107763145932836) (lf 14966972575) (lf 14966972575)) (lf 3178789)) (node (node (lf 1351112876781576204) (lf 8043492070646436053020) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 13758980237) (lf 81373255860236) (lf 13758980237) (lf 13758980237)) (node (lf 2056427) (lf 111063828348996) (lf 2056427) (lf 2056427)) (lf 3408225)))) (node (node (node (node (lf 319503) (lf 3482023) (lf 319503) (lf 319503)) (node (lf 1071961176731410598) (lf 8043600157037493141532) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040714443) (lf 8781397853597086302220) (lf 16040714443) (lf 16040714443)) (node (lf 62129856929839) (lf 135255500439656) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 927837190414786698) (lf 756694358199435294) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 9002857885867424645268) (lf 8043735271623384268840) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8117540287063797563540) (lf 7748515294555805351950) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140204444672243)) (node (node (lf 1270064574955225115) (lf 1116994973108994106) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12685107357) (lf 8043681236124437119030) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 91269800181786) (lf 120410684874907) (lf 120410684874907)) (lf 1148555360443547838)) (node (node (lf 160531650773029) (lf 7379409281792660979736) (lf 160531650773029) (lf 160531650773029)) (node (lf 1646665) (lf 1098968479837356068) (lf 1646665) (lf 1646665)) (node (lf 1712289) (lf 8781559996377811468324) (lf 1712289) (lf 1712289)) (lf 3359035))) (node (node (node (lf 10403029131) (lf 3219847) (lf 10403029131) (lf 10403029131)) (node (lf 11879702673) (lf 6862945487022662680606) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 7748515293456293724172) (lf 5436416017) (lf 5436416017)) (node (lf 1144046262788145326) (lf 9224443991430813040690) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 29139004497941) (lf 810740302842593320) (lf 29139004497941) (lf 29139004497941)) (node (lf 16577454263) (lf 9371765739143089799212) (lf 16577454263) (lf 16577454263)) (node (lf 1761491) (lf 9003083042754686468110) (lf 1761491) (lf 1761491)) (lf 113643749955257345633878072)) (node (node (lf 981886983952621706) (lf 1144030864524427348) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228243487) (lf 9371909862027747311674) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 135250265948186) (lf 14832853197) (lf 14832853197)) (lf 3375377)) (node (node (lf 95668787273890) (lf 7896017195049270280216) (lf 95668787273890) (lf 95668787273890)) (node (lf 15638077641) (lf 15972810785) (lf 15638077641) (lf 15638077641)) (node (lf 1876133) (lf 7231925408891845099558) (lf 1876133) (lf 1876133)) (lf 3342661))) (node (node (node (lf 112710479093899) (lf 774708755769425936) (lf 112710479093899) (lf 112710479093899)) (node (lf 837769598330101922) (lf 8043618172535514284062) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 185823237144659) (lf 9076491716680959082510) (lf 185823237144659) (lf 185823237144659)) (node (lf 16443662547) (lf 9224480033421971603530) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283269) (lf 810743601377476654) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416622745) (lf 9371900847131911159852) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 91269397528596) (lf 14564384969) (lf 14564384969)) (lf 1702428286225432634)) (node (node (lf 6936696433977169445004) (lf 5829873768000938803216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 499761) (lf 801729253753634828) (lf 499761) (lf 499761)) (node (lf 6376054815) (lf 9224416956638909235226) (lf 6376054815) (lf 6376054815)) (lf 3244315)) (node (node (lf 128104984289447) (lf 9371900836136794882072) (lf 128104984289447) (lf 128104984289447)) (node (lf 1053962173263995018) (lf 1108019656671526945) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 136905372803241) (lf 9224416963235979001894) (lf 136905372803241) (lf 136905372803241)) (lf 3277139))) (node (node (node (lf 25840603766799) (lf 810737553325326360) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915996995749) (lf 8043591156435308150824) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974726248130400632852) (lf 107761669537806) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16712114389)) (node (node (lf 1261038684137005076) (lf 927840490224205876) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 138001528610971) (lf 7896125296833490157620) (lf 138001528610971) (lf 138001528610971)) (node (lf 50033349713947) (lf 7748515297854340235284) (lf 50033349713947) (lf 50033349713947)) (lf 2007261)) (node (node (lf 14966579343) (lf 8043618164838932889616) (lf 14966579343) (lf 14966579343)) (node (lf 1459212463857270853) (lf 882794047583322132) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778321) (lf 130852890460196) (lf 778321) (lf 778321)) (lf 3326245)) (node (node (lf 11879686285) (lf 6862945485923151052828) (lf 11879686285) (lf 11879686285)) (node (lf 13758931085) (lf 9076464693983683182604) (lf 13758931085) (lf 13758931085)) (node (lf 16846250187) (lf 134153572876356) (lf 16846250187) (lf 16846250187)) (lf 3514795))))) (node (node (node (node (node (lf 10872766596) (lf 3260771) (lf 10872766596) (lf 10872766596)) (node (lf 846773498580074636) (lf 7822194192156302082076) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61029271330831) (lf 9076491715581447454732) (lf 61029271330831) (lf 61029271330831)) (node (lf 1974501) (lf 130855440597066) (lf 1974501) (lf 1974501))) (node (node (lf 87420906365067) (lf 1144003925751349272) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322573461) (lf 7379535391378320605224) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470319301) (lf 134149948997646) (lf 134704470319301) (lf 134704470319301)) (lf 16443416757)) (node (node (lf 14563877013) (lf 1144013272338382900) (lf 14563877013) (lf 14563877013)) (node (lf 1126004373065261210) (lf 9150548929844295155764) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 121510733439179) (lf 9002920916466635718676) (lf 121510733439179) (lf 121510733439179)) (lf 115457138711704186634747998)) (node (node (lf 270361) (lf 6862891440528599253016) (lf 270361) (lf 270361)) (node (lf 125908377215173) (lf 1098966829697499156) (lf 125908377215173) (lf 125908377215173)) (node (lf 663585) (lf 7453286336677250744356) (lf 663585) (lf 663585)) (lf 3457325))) (node (node (node (lf 13490266245) (lf 3309941) (lf 13490266245) (lf 13490266245)) (node (lf 3288719405) (lf 8855274910680699322396) (lf 3288719405) (lf 3288719405)) (node (lf 16040845519) (lf 111060070252556) (lf 16040845519) (lf 16040845519)) (node (lf 69826438094895) (lf 135256305746036) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 82209907429036952849072140) (lf 837759151492251678) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11437512784544570728486) (lf 7527055302971760164908) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1761367) (lf 9224254820455253835790) (lf 1761367) (lf 1761367)) (lf 136905775308983)) (node (node (lf 120407194837147) (lf 927853684363739212) (lf 120407194837147) (lf 120407194837147)) (node (lf 12684992669) (lf 9371909859828724056118) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675162) (lf 8781397861293667696666) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056881)) (node (node (lf 99517413499013) (lf 7895963151853741735960) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638012101) (lf 909818394999078950) (lf 15638012101) (lf 15638012101)) (node (lf 1876131) (lf 9224317882944665042980) (lf 1876131) (lf 1876131)) (lf 3408193))) (node (node (node (lf 909811796654784651) (lf 3359103) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 11879653521) (lf 8043564129339985739806) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 6051198666989325418510) (lf 14027448465) (lf 14027448465)) (node (lf 13577380161131920359472) (lf 9224416979728653418564) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1243039678521868309) (lf 981877088682983464) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 3825655833) (lf 9371783753541599313964) (lf 3825655833) (lf 3825655833)) (node (lf 2023639) (lf 84672327663636) (lf 2023639) (lf 2023639)) (lf 136905641107641)) (node (node (lf 33537051025421) (lf 1144034163059310682) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325087) (lf 7896161336625625464904) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 9076599809669085937690) (lf 14832803997) (lf 14832803997)) (lf 3522833)) (node (node (lf 31338833174565) (lf 8043600154838469885976) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829979639883) (lf 1107983372787269665) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642313) (lf 8781532975879558823974) (lf 66528037642313) (lf 66528037642313)) (lf 3260747))) (node (node (node (lf 112711552868493) (lf 900809545336029200) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538661834789) (lf 7600977379558972555294) (lf 33538661834789) (lf 33538661834789)) (node (lf 119861130461395) (lf 7231862345302922264590) (lf 119861130461395) (lf 119861130461395)) (lf 16846315731)) (node (node (lf 954862087519248516) (lf 927837191689322542) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9150418326558640242840) (lf 8043708253324154880046) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564368537) (lf 97866467393556) (lf 14564368537) (lf 14564368537)) (lf 16846315739)) (node (node (lf 1302559) (lf 6346391609265000529936) (lf 1302559) (lf 1302559)) (node (lf 1564849) (lf 738668412871671822) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 91270471270436) (lf 14967070927) (lf 14967070927)) (lf 3473693)) (node (node (lf 128104984289445) (lf 6641539521041959993372) (lf 128104984289445) (lf 128104984289445)) (node (lf 12249052440094493458444) (lf 7231763265011608305676) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1080992018976014504) (lf 111062620389426) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3359063)))) (node (node (node (node (lf 1613957) (lf 3211625) (lf 1613957) (lf 1613957)) (node (lf 91277957943850287122137102) (lf 7527055294175667142684) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448523) (lf 6567779557548658819084) (lf 14027448523) (lf 14027448523)) (node (lf 16174915757) (lf 127557442535506) (lf 16174915757) (lf 16174915757))) (node (node (lf 113810124972175) (lf 783715955829489692) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702859460757) (lf 9371846801737359360040) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311307415701) (lf 7453286324582622838798) (lf 119311307415701) (lf 119311307415701)) (lf 69827109511223)) (node (node (lf 14563877013) (lf 900822190994817082) (lf 14563877013) (lf 14563877013)) (node (lf 4094124077) (lf 7379535399074901999670) (lf 4094124077) (lf 4094124077)) (node (lf 121510733373595) (lf 7231862351899992031258) (lf 121510733373595) (lf 121510733373595)) (lf 115457138711701987074490430)) (node (node (lf 1319065) (lf 9150287705672744402968) (lf 1319065) (lf 1319065)) (node (lf 1026937276696404100) (lf 10335035418) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1827025) (lf 7748515306650433257508) (lf 1827025) (lf 1827025)) (lf 3195187))) (node (node (node (lf 13490266265) (lf 3277175) (lf 13490266265) (lf 13490266265)) (node (lf 3288702993) (lf 8043699236229295472668) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297806) (lf 134149814779916) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735727) (lf 7748515314347014651954) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 97316511015053) (lf 963859941058854942) (lf 97316511015053) (lf 97316511015053)) (node (lf 16577405111) (lf 7822230229749414133804) (lf 16577405111) (lf 16577405111)) (node (lf 14564384979) (lf 8781596013080202592270) (lf 14564384979) (lf 14564384979)) (lf 1144050661371822262)) (node (node (lf 102815008776331) (lf 1144026466477916236) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228341815) (lf 7896125300132025040954) (lf 4228341815) (lf 4228341815)) (node (lf 6241869909) (lf 97866870046746) (lf 6241869909) (lf 6241869909)) (lf 3416479)) (node (node (lf 8412526037914533249156) (lf 7822194189957278826520) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638143177) (lf 11946696754) (lf 15638143177) (lf 15638143177)) (node (lf 133056612303010) (lf 111061815083046) (lf 133056612303010) (lf 133056612303010)) (lf 3522881))) (node (node (node (lf 42334217707533) (lf 3473791) (lf 42334217707533) (lf 42334217707533)) (node (lf 32439284441139) (lf 6863008537417445982238) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948553) (lf 7748299121773691174926) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074449) (lf 8781596046065551425610) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 99516339658901) (lf 783720904101576748) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825541145) (lf 9371846803936382615596) (lf 3825541145) (lf 3825541145)) (node (lf 8120901719) (lf 9224065672569438814228) (lf 8120901719) (lf 8120901719)) (lf 1121531562716496056)) (node (node (lf 86322065875085) (lf 5756068777307456864272) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325175) (lf 137449759055994) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 9002893898167406329882) (lf 1826911) (lf 1826911)) (lf 3293461)) (node (node (lf 10920724719606218145828) (lf 9371783742546483036184) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1486246157188972619) (lf 1098986069003108385) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1621361844068098120) (lf 7748542329347709157414) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3457357))) (node (node (node (lf 7526974222789667537028) (lf 981874338628845584) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64324987412501) (lf 8043744273325080887326) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 9224110705267177717774) (lf 1744981) (lf 1744981)) (lf 204517216788564)) (node (node (lf 14429905055) (lf 1080959579020197934) (lf 14429905055) (lf 14429905055)) (node (lf 94905178124558541550665754) (lf 7379535397975390371892) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 127553281785876) (lf 1794139) (lf 1794139)) (lf 140204578791611)) (node (node (lf 10551960982613844549658) (lf 7895918111459421437968) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1548449) (lf 1071945231530573838) (lf 1548449) (lf 1548449)) (node (lf 17114587351) (lf 7748380198661611896868) (lf 17114587351) (lf 17114587351)) (lf 3473695)) (node (node (lf 15637881001) (lf 7600770212876601507868) (lf 15637881001) (lf 15637881001)) (node (lf 121509793849541) (lf 9076437672385918910476) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449960523) (lf 134152364916786) (lf 7449960523) (lf 7449960523)) (lf 3440987)))) (node (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 131404458746023) (lf 7822230220953321111580) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448463) (lf 7231871351402665394188) (lf 14027448463) (lf 14027448463)) (node (lf 1080992568731861164) (lf 137453047332946) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 113811198828687) (lf 927831143905607708) (lf 113811198828687) (lf 113811198828687)) (node (lf 9002857885867424759956) (lf 8043699242826365239336) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206549) (lf 9076599803072016171022) (lf 134705007206549) (lf 134705007206549)) (lf 1684415537923153974)) (node (node (lf 50031738724379) (lf 963872585778118714) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094009373) (lf 8043618185729653817398) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066907) (lf 9002749782979330211866) (lf 122610245066907) (lf 122610245066907)) (lf 140204578824383)) (node (node (lf 1466531) (lf 6420178589958019465240) (lf 1466531) (lf 1466531)) (node (lf 1687752) (lf 801730896981164065) (lf 1687752) (lf 1687752)) (node (lf 1810593) (lf 9076680879959936892964) (lf 1810593) (lf 1810593)) (lf 3326259))) (node (node (node (lf 109962438312068) (lf 3506553) (lf 109962438312068) (lf 109962438312068)) (node (lf 7583703057) (lf 8855419025868775440412) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 7748434228663000907788) (lf 5436465169) (lf 5436465169)) (node (lf 1144046262788374734) (lf 9076707909254282559538) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 14026940557) (lf 1144003926154002462) (lf 14026940557) (lf 14026940557)) (node (lf 135801968418983) (lf 7527091331768779194412) (lf 135801968418983) (lf 135801968418983)) (node (lf 14967038163) (lf 9003056021156922195982) (lf 14967038163) (lf 14967038163)) (lf 66528440393833)) (node (node (lf 981871590655615114) (lf 1144027565989544014) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4228309039) (lf 8043735281518988918842) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 127553684439066) (lf 6241820701) (lf 6241820701)) (lf 3547567)) (node (node (lf 3691323431) (lf 7379508360984463310872) (lf 3691323431) (lf 3691323431)) (node (lf 14027399365) (lf 13557047370) (lf 14027399365) (lf 14027399365)) (node (lf 15638241445) (lf 134151559610406) (lf 15638241445) (lf 15638241445)) (lf 3227973))) (node (node (node (lf 86321394720907) (lf 734172510832263184) (lf 86321394720907) (lf 86321394720907)) (node (lf 168229171806259) (lf 7600896314765679738910) (lf 168229171806259) (lf 168229171806259)) (node (lf 1728595) (lf 7231817309306648477710) (lf 1728595) (lf 1728595)) (node (lf 1085498367650955440) (lf 9076870052035007725642) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 117110136316053) (lf 927836092177694764) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639129) (lf 9371864818334892130348) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 7453223277486374420500) (lf 5973286937) (lf 5973286937)) (lf 67627146502203)) (node (node (lf 103914386137229) (lf 7822104113566684741648) (lf 103914386137229) (lf 103914386137229)) (node (lf 9371806279240076607646) (lf 747674512614801420) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087583) (lf 9002956948562189631514) (lf 6376087583) (lf 6376087583)) (lf 3490073)) (node (node (lf 11342766245) (lf 9371846792941266337816) (lf 11342766245) (lf 11342766245)) (node (lf 1053962173398221003) (lf 1098993765584617505) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 136904835899593) (lf 9002956955159259398182) (lf 136904835899593) (lf 136904835899593)) (lf 3162451))) (node (node (node (lf 7527046286980976582788) (lf 734172511369134104) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 93091568025198314593337364) (lf 7527055300772736909352) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158293) (lf 8781397854696597929998) (lf 64327135158293) (lf 64327135158293)) (lf 16712114419)) (node (node (lf 117659959279768) (lf 837768497676632116) (lf 117659959279768) (lf 117659959279768)) (node (lf 138001394393243) (lf 9371783757939645825076) (lf 138001394393243) (lf 138001394393243)) (node (lf 52232909905947) (lf 137448886583316) (lf 52232909905947) (lf 52232909905947)) (lf 16846332093)) (node (node (lf 12819095707) (lf 7527055287578597376016) (lf 12819095707) (lf 12819095707)) (node (lf 855787295642878112) (lf 9932382228) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 17114587295) (lf 111061680865316) (lf 17114587295) (lf 17114587295)) (lf 3195173)) (node (node (lf 11068316686594672459788) (lf 8855148809891132719132) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027432133) (lf 6567707499954620760076) (lf 14027432133) (lf 14027432133)) (node (lf 1925323) (lf 115461874925636) (lf 1925323) (lf 1925323)) (lf 3440993)))) (node (node (node (node (lf 10268844165) (lf 3506545) (lf 10268844165) (lf 10268844165)) (node (lf 1071953480082833550) (lf 7379535384781250838556) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 13893197967) (lf 9002758782482003574796) (lf 13893197967) (lf 13893197967)) (node (lf 69826572574799) (lf 137454523727976) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 927837191354318991) (lf 774708756708950046) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1499191) (lf 9371900844932887904296) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 8560172033800502018062) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 136905775538391)) (node (node (lf 1270064576834273307) (lf 1144016570873266234) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1548475) (lf 9371846809433940754486) (lf 1548475) (lf 1548475)) (node (lf 138003407855771) (lf 6567788572444494970906) (lf 138003407855771) (lf 138003407855771)) (lf 1148555359906676926)) (node (node (lf 160532187643941) (lf 7822131139562495524888) (lf 160532187643941) (lf 160532187643941)) (node (lf 1477237858288402505) (lf 1107975676205760545) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 999920078052524192) (lf 9076707901557701165092) (lf 999920078052524192) (lf 999920078052524192)) (lf 3391803))) (node (node (node (lf 13624254603) (lf 3244411) (lf 13624254603) (lf 13624254603)) (node (lf 16174686383) (lf 8043537107742221467678) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 9076680866765797359628) (lf 7583965201) (lf 7583965201)) (node (lf 1144045712696787118) (lf 8560199085085080240196) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 46731190542357) (lf 837761900606865448) (lf 46731190542357) (lf 46731190542357)) (node (lf 16577388711) (lf 7379535393577343860780) (lf 16577388711) (lf 16577388711)) (node (lf 16577650899) (lf 9224443971639603740686) (lf 16577650899) (lf 16577650899)) (lf 136905775554793)) (node (node (lf 1286173) (lf 981902377450422358) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 8855419042361449857082) (lf 8523341871) (lf 8523341871)) (node (lf 1810651) (lf 137449289236506) (lf 1810651) (lf 1810651)) (lf 3408145)) (node (node (lf 100066833784994) (lf 9371756720948718764056) (lf 100066833784994) (lf 100066833784994)) (node (lf 1663051) (lf 16375513121) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 7453286337776762372134) (lf 16443547845) (lf 16443547845)) (lf 3424585))) (node (node (node (lf 112711552835723) (lf 783715955024183312) (lf 112711552835723) (lf 112711552835723)) (node (lf 1089971177462849698) (lf 8855274911780210950174) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 185823505580115) (lf 9224065669270903930894) (lf 185823505580115) (lf 185823505580115)) (node (lf 16443662515) (lf 9224444009022999085138) (lf 16443662515) (lf 16443662515))) (node (node (lf 810733705035423876) (lf 819750800632234030) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16711622837) (lf 8043744281021662281772) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 7231871355800711905300) (lf 16711885015) (lf 16711885015)) (lf 13946306040904549089338)) (node (node (lf 8117288054694580748428) (lf 6420169578360718196752) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1056825) (lf 945844441829752844) (lf 1056825) (lf 1056825)) (node (lf 8523604047) (lf 9224443978236673507354) (lf 8523604047) (lf 8523604047)) (lf 3277083)) (node (node (lf 12416524455) (lf 9150548914451132366872) (lf 12416524455) (lf 12416524455)) (node (lf 1053962173398212746) (lf 5460875833932270125068) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132506789159081) (lf 9003083055948826001446) (lf 132506789159081) (lf 132506789159081)) (lf 3293523))) (node (node (node (lf 43432789811215) (lf 837759151089598488) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915996995733) (lf 9371756729744811786280) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311307530437) (lf 111060204470286) (lf 119311307530437) (lf 119311307530437)) (lf 16712114357)) (node (node (lf 10330573028833030774804) (lf 954862087988478004) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 138001260109979) (lf 9371864822732938641460) (lf 138001260109979) (lf 138001260109979)) (node (lf 67626072694811) (lf 8781532965983954173972) (lf 67626072694811) (lf 67626072694811)) (lf 2007229)) (node (node (lf 8191210140627843104910) (lf 7600977371862391160848) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 178125984563269) (lf 945837291111456788) (lf 178125984563269) (lf 178125984563269)) (node (lf 761945) (lf 134151425392676) (lf 761945) (lf 761945)) (lf 3326247)) (node (node (lf 103915460010125) (lf 6715389547731715719196) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117504253868195217548) (lf 6051225687487578062860) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974507) (lf 135253084520516) (lf 1974507) (lf 1974507)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p29445 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x64405c415f831a057a0aec18d02b9058e0c68162837b06540de4263832e098a0dfc195037d07060ca81c0835b064c0d641af832606ba0d4c193035106ae0c981aa8363064c0d8425f832e097a12ec19704b909860cb826082ff062c0bf47e3864e1f8a3c0c8350f011ebe1b085890ff61eba3d2c7a506c11ec61b087b10f5d25de0ba809a907f00ec0568070900b10ac1cd47df8b423a0c40488050fe220b43ef883f12ee11824bfc04112fd3e8627d8e63879e20567678460844716847318814843f087c1b382228c5717b43154ecd894e3e4a40dc43f0b121fe440e881b1e491f2636f8ecd0f913e7e0ba8f189f3b00247804023804603c2790c6b70d3120be40b882e9083205c42040d5800e035407947758b423c843ba4f9b905a2052395c5ed0e0a1caa7ccc7050dbd3e5e2f88501079d1cae36f872b107d3e560ba80f89f27201c2304f91805a026a315c7050c5525fe0ba80a09017202c2d049778d261b7a4b5c97712fe02144b549799f2225c404289789f2301fc0408a469f1f1404342c5f11ced040e0c280bf059e040a33cc6790d0a16ba7c6c243017118a631485c90d2d3e2e0cb82b304c60d1c0784f89889214f42cf46458e4e19127c3c45101713e163438f838a8a1c027c0c2df0cfe1b320b2c18d02c93ce600785b51e713dfe2dd838c9efb16ec1c84f7b89ba15b4221859e9ef317cc31f4f7786f610e41f447f38b121fcc0b94f758312013429c814c9ee7061418b804b02991d0e32e848b08d503fe16884d90b121d0c07f4f718b760e3a3b2c76507013dbe0088f009edb12f41cc4f6b817e14dc7a14f69903e1d163fe87449ecf08dc21f80a69ecb00447954f638b6616ba75ec5c11d793d8625e80f29d6f003c7b04a7583263ada3b4c7fd0ed1298e32c85ae94770ea401b4a2b8b7e16ba4fdca63147628ac08c89fa94c729d4531811516853d861d4838c9ebf16e42d747738cba399a39bc7370ee53b0e76186469ebb0ea401a4a75822e044c53a4f5b87520e3a7acc3a90065052e0c2814a9eaf170c1c74f43830e3d0a3d4c36102021ea43aac8350ea93d563d483609e133c241b04f53870a12927a8c187020602ac424c755106a1d023cdc8490f351d5e3fe87569e9f010c0034f4d8be618da3f9c76b0fe53d2e2c487438eaa20d43fb47338e661d0a7a4c00b01cd1dae424876a9e8f16ec7a2c01907213d0e0818753029920ae41e882a9e83075c79d4f3f88ba3a741294f3d820a03d279dc1930b8206ba79cc3bb07193cde1c187bb8f76067a3a3c7370e8d3cd63d98382900320042d04e878b423a1c1e547658f7606723a9c765108a1d4a799c73310353cc600980069e5f00340034f2d86f202ec25247838e6e1e0a795c03f000d3ca602280069e4f061c0814f25846e10fc32347298b421ca440047bb8ef61d663f887ba8e5f1cdc3ac4027804e001a0a5c14b0eca1cbc3a981029e470dfc3d9c5a10f663c8641d88009e3f002c0034f1d820a03c278dc1970cd20bfc1314f19808204f278bc2ff02693c560ba81369cfb0f9473e4f13897a0e6a788c041000d3c3e2b9859e9e1b15040958162825f0d1c097817e9e1717743684f098e621ea2094c129000d3c1e01e80709e0b162476388470fe53bfe0c685411dfd3c0e0c6831d06860dda778cef10a4939861b883651cc13c0601e80069dff159c2cf4efd89c6127a77ac5671dee3bd277dc4e307213be62c883769def14ec29e83908f4f1e9c1b04ef588863bce1d2859e9de3119c23486670a513bb677683609067198435647fb8e6e1ffa398c731106511ee297847a8f0b21143c2447b8aa211ea13ac32f04e91f8e0c6854b00da058a23dc4cb08b2162423d87f5108a1f8a39ac7350ff616223e8c7fd0fa13bbe162869306c23b1c776c7a5108f21244234eeb9b4e13f46d04275861a0b1412783611dd609d23ccc8450f313bae3cc88450f4d3ba627486ce9dcf0bb44cd4ee58fb61d76416875c9dc70bb46f242fb8b6a0e3a158c2fb056219a413145e18bc21b42770c5f50c2d3b7e12083210346081a76ec6610b5d3b6e0d1832105293b662d885ae9daf17d42d74ed586860c02769c193051207540d74b7996f20dda768c6690b5d3b3e3e287da9d9b1fc4421470f8e46156c3874ecb8e221aca3cec8490f393b262fc85ae9d8f1c8c3874ec5908a1d92761c361103620743d54ec1905a20fa75fc5c10b5d1f9e42487e69d7b0a440d84803900616823bfc4011cfd1cb6396877e9d7712f407c4eb9801e001a75bc017000d1f1641687c49d6b0ea41cc4eb388e63a8a3bec72d0ef91ca6394877503413ac62398eaf88be3ab61c18eab9ce21f5a3a4c83b0e913aa60a0811e81bb03740034ea784aa3a7422f4ea58fe21f7a403c8070b413a8e2d0845f100f201c3eec8170fb93a8600c80069d3f118412b8e9d8fbe1fc43ca4e9b8392067a74cc2a51d07168474182569d2f00540034e9582820332749c2a504ad3a4640385a09d1f20ec3ba4e8d9d123a2e74185a09d1309b412a4e879cc61f12742c5a104aa3a0e4038793902e1e4a740c3e11ced39fe73a83ce9cfb0f3473dc7c306fd39e63f887c89cef0f3473ac72b0f8939ce1e683830f871f0c738c83b0f6539be0048e6d8076001a395c72b1cd720142d04e698b52399e25e846c9ccb129c1cd4e63905a2012730c1950435) (q (ReplayFast.packedGroup 6 0x43ae79c84a1094a12fc331853b08d91d4e3a98f26825f15c409750e989da1b4280bc3fd202d439e32490e506a618da872c6490c75438e29e854308d50c2e3248616861317d476c429b86120d8c185429985360dac14c50e1832e16ba5a2c6911689437e1c190dd8eb2209a427cea5104d191642786448f771eec1c050db88ee3a8a86cc3410e19435e2398a3aa1ab09bc74550d3853e129c7db50d1908e1c32521ca2f14d2044c5984a4193ca290c08b8a40a19f118c29250cd815a00ca865c1c30ba9408673587c520411dfe253877f073525de0208976a193131c16050c7856a03c241fc009107d4316747819ea1871dd40cf50c189fa117a845c4730701408681083ce8d2b422c34a50bf8f26094a73ace75079142f6008814f01cd42ee02180a0a17306542d750b780320e3285ac00d03ae00da7edc00d1fb542ce0b787370b1142b611490ac8d2b1c1434a50b18ffe2002857c39d1ed942b60b880a90e661dba855c273033d42a614f826504bd18ae2f985ae8447088c31550a78d6e1a52852c51d1ccd428e2f685a0a1430e7484340218042026a84fc4731ddd4276239845aa13717bc84cc3e51d0d425e479861f11dd42560c985bd0b5d3cc60c98f30a1273c947b48f408f671ecc1c05091a0621752847c4fb08c13e4e27d8f92a11b1a5c845c82f1d213a2e7458252a113131c1cd5087898e0e62842c02d072d420e2f78e86a103200c40485d4a0ff03bc04f484f9e66213a83ec133000d41ee2fb803f07ea0f6a83cc7d5109d41de2fb83daa0eb18d4390507385b21b3a838c0010172091c01b506f82be058c19180e4a0db151c18e8162a0d714ec29450698cd20a0c130506780360e320f0c1e1037d419610f8221047606fa831c35102fd4186333851f08d5174635b85d0a0bf0d2c82ec2d70581416e35a8698a0b30e741cc5057853e06fa82ac3470601414e28f9014a0a3147c03b504f8aea05fa826c32104720dda825c6b70ba906e615281b8a09311cc33a5047854a094a822c6b70ce13f762398ce484fb19a413e8fdca0870bfc7cf5041820a039281fc445072d40f60ec81bc9ddb3bb4386503b850a097a81cc4fd1cd616843e28ea51f8540de7e0882485170a2c79d50358b6e07ac1d985e6a0671174818c39d094e0e62800c3bb200140be25e8f130732110c1cc9015075e142203bc4bd202901ce03b800100e540b6333846b08d212b4284502b882a4012814c009006d409e16c86cca04b0ba474c502387523db2810c4011e25407e242846a9f471adc7d14fc5873a3f1280ec5e70bc60b8c366501b83de1b32284c5090a2a167a80cc03b1f19405e00a838ca02b199c236437d88ba1f6c3eb87c51ce20f2c7da837ca02717e4804501183c20ab40df500f9d9e117a806c1e30379077610981dd0379055609b818d02aa167a805c47708b9402632d8f6285f70eec17d500788de3d6e0078f5aa00b0e8c1cb5003874e0e5a800c00f05f53ffe1d983969ffb1dc41b047a18ee21e827fdc3b307313fe63ea87f69fef0e9c1cc4ff587c211bc1c84ff38bce178c1718ff189be1b327f7c1051fdb002c01b4feb84da094a7f4c2d701e53e9e7d3870c9fcf041401b4fe587520e5a7f1c29f038606fa7f0c2651fbf1adc3394eef9dde16827eec2f504c13f6e0eb81ac9fb313f473b4fd585ee3f527ebc26f04a53f5617e83769fa713b40724fd18dc216ba7e7c5a503613f362a6832b02c91c5638a863687f70fec1c84fcb83ae06a27e4c1d703793f1e1438f5c9f8b3dac1cb4fc3904a0f3c7e0c4a71eed3efe27e83970732100425383cf1d9e20927decea50ef53eee10c81bc9f7310ac1cb4fb788ee09bc79f4fb5873a10041cb4fb388ea28ea7d8c2b5038139ee73d83ca9d2f00f474b4a2b8cb628aa7d7c6b7100620ac34c4fad8bf221127d5c47308b93ea608280e09f4f1cd44284fa58b860e427d1c6950b9e1c0c32086369eef10041cd483b832620ea7b5c40107953d7633482ff04c13bbe752845c9d7f006c0d84a3b9d5a1172422c1930cb63afa41ec03d029e04ea3e1c3cb0f860df241dc0131e0120d63348260905b13f41e7482589fa1182411c4990b7e3d1240ec33b1ddd03fe0c380fe902f13547b5480f832e3c7a081c4d502051ff60078a3a8fe3003c7ae47eb8a6a3dda35ec7250d791aee39286ba829b06140a6470b8e461c2a386c7230e191c1e39187068e131c8c38440a38312028a052c18901491ae639286b88157062405540a78312029a323c7270c8d03f60c380fc8203061c08046438e4e190a3e0c7fd0fd51e8e3fe87c08ee31ff43b847978f461e5a3b1c7a30ec51d463d187508ec31fc43b0474f8fe21d3a39dc7f10e751f5640e87d48f9f20743e7478b903a1e2a3c3c81d0f0d1fa641a87e88f7f20d43df47ed908a1fb23e6c8450f991e7e422879e901b205c412475f902e1d7a3a6c8170e991ce64168738901320f440747ff9076208a3fcc83b1019168640485a08b131ffc2c447f78ff216223fac7f70b111eb63fa858886c31eb41b047ab8f560d827c6c197000d05be0c1816e82e3060c0b840a9831202a20b9c18302e53e1e0c88f8c9ecf06447c34f5780363d5a75ec0171d793d060c48f669e4b1c9c7924f0d801a3d0276dc18d1e1904be0c5812e856306541584ed385b63b6a3fdc0171da505860c681608173) (ReplayFast.packedGroup 6 0x29c621d804d0f5a1f341f3447d8316063457386f30f321f9408a8533130e19b40c7867d0cfe038c52c8a4909aa02fc166847c8fcb2b9c3cc89870de619b40c6818f0cfa19fc0718a23142a14bc26a82cd018211f65c584ff08fa1f943978f268f331bcc573818b031a045c08c8889168227ec36a818b031e06344c1867d0cfe038c4f889e701822e2a13bc18b031a2b9c4fa83330f3619b40c082eb05da19f433f8a3314320b3406087a70f3209da51bc18b031a28dc0898a70a41348242cd83730d9e06440c785dd23c548262ce83750cb21afc3158656968316441b4871f0e3a2bc62f98f5e93432b9c4d08b40949f166c1b9836f0b2e02ec05f80bd052e127c57849a1831606344d04a1b95ce062c0c68b17149e045450d52078b760ff475b4fd18bea18447e84b918bea3b64370920695cf062c0c681391721088e2f68222930306440c58a6b130201f457352078be6192431c52058cc612ec23652038be63b62870c66521c1480611b8642a3ff17fc2d7469b8e0a1a6a8fec5f7007e0fd41ee4815902a0f328fdc2a51d1547e627d8e76a3d31cbc3a391e897ab12ec5ea4837906e1af28fbc5890e8e02a286cc56321b128e60b4884882db05b421f82370f5e0d840a287571e4d05b611b816d02d60d843a28757147147d648c818b14ba06341a0833913f647b458b51eb8eae1d1426b91ea8d07166c0c582cf059a28fc52686830bc147ce2cd837310a61c2c34591f18cfa1b328e3c59b0b220dcc1b486a30d9e471c36651ef831622c40c6832f066a29448f3d1ed13f5464e167823306c2464c3a291e6a3db166c2c8837306d21a9436791c7204d47ae21e91e99e4e479e0a080aaa3cb1d5479351938466464a8f1c5db007147863fa91df8fd212a28eec191031625a411b8a5ea3b7062c0c68a61022a28a2539c191031625a421f843714be18b452b4987831606340c78987022a266a51ccf4102823c9a4d0ca39022629ca3cdc18b031a063c4d0811313190a9e3d2879b054d47661638ffd9ffa05ca8ebc4c7057e03da3e4c5ef05da14047cb87050f9147562a191d3a2e2167a8e8c39707360e74253916a99b7474466d84751b294746239847719a9473e1798260a39b06140c4818312ba00ac4f551cb8eba04725e3c545065603440b24b9f978e09b45cf51c98a82058a8e3c71d20261c82814d029017101b60369146a38b0b7c34186d089271234249859ea3870fc41ee4f878732110c1cd463d9f0e111c229863c9ebf19647af51c1865208e410351bf8cc217d437851bd87ba11041ef51bb90121dda8dcc4450cad3e9610185bd230e0ff47d28616a36f170c2448f449e2b000478a51b58aee1c728d9c4731fbd0fee00a83faa24b0d0c0d891251e7546c61d2838ea217110433390e30cce4054885846aa35f11d422f51ad8bf60f7a8d5c74d0ef146a683b856707b91e8619982f10f4205c28d3c6590d6543261b9818b06d2063c07890c901e546963888636a34700e4019800d03e146861748254a33f0024019509d88e63aac84e519d894e03ca8cdc4751d5d46660e185e8a32f06440c5841f013546560c5818f1ec117662ec81f0a3273c9c3aa8f54a323158c1a08170a31f197c12f518d817e02f43dd518b853e03c2377c6ef0e3d454e2239152a3130b6c16981bea30f004c10181b0a19f14ec2b290cea30b13fc2305183808205d47cf8135230315040b2517f806200dc2288f86a2fb0b4c2de81aea2f700dc01884dd08a2167a424c2d109b2040442480a8a2f301f419e8172a2ef19ac8bc8263068e05fc25c9176a2f319ac1a680ef02fe45de2b5846ca2eb13fc22f5173838206fc12f8263068a08ec16d828106ed45c627184db073145be29585290ace12dc1cd41ff8b16165421741fb840207ec1bb41f983f207fc1bb516d88e645ae22e8eab9d560e028b4c34f0ade1aac3904f85864a3e128b3c75910214596021841f07b5458e89f903f0cad458611f910f227e0e5a8afc4df0d91457615d81c0a2b71d443de504d835e3f6c0df834b05a641328acc5c3035d42d60188f672169455e1aa857702fd06960d281bca2ab17045315153847a024405c5151869e1c728a7c397073644a62b29128a29b0f941bf514b8ae2418a8a4c4fb08bd451e2a58164a28b151c0b2514388be213c7ef5141801a07a40d7513f889e195a89bc00d03ae44da89ec4e90da144ee10c81c0a273150c2cf5137835a0c840d75135898e03d27e5c00d1f9544ce35786b309be1b42898c5730e3d41d62b99074a25f0b84078512d8ace15b4236512b8a364052894c4dd1f11449e20283ce9de70fbc779512585aa447a891c575085e110c0778398a24315d42bb863ea23f090418d8376a23b11e41c0511b88be44663a887e0a22f06440c7800d222d431e0c5818f218d445e0eb8030a22b126c75e849ca22719ac2344fa580360c943058f851f49444630b83250a921c02887c4450c6208fc32b510d801616ec2448f45071e11a423583b90aca3e22885c4db221315b42cf51078e221ab2882c51b07b9440e334825ea203010c2fe83dca1ff0b6481386d10d420c2287ec6a7204d43ee26f86cea1f312fc33184688bc30b8c2f050f7865e0b143d350f58f0a07d2879c56f069e1aac38e507787e241da878c4dd09d603d22ecc5d90b5d43be005800902c943b60ab801101bd))) (q (q (ReplayFast.packedGroup 6 0x1f940dd86d1028e07444c3896101fa05a421f843d144e176c50f4169832206344b089fd04660bac05440fd832206344b089fd04660b3c0c589e906e6166c36885c503020dbc0b48331144e1c9c7928ec3103e20843ab878301fa074c05d819904e20a7450a43318bb6421a175c191031a25844fe823306e6166c36885c5031e1d1440f864723c6289a0e8c3730b36050c3f286d10b8a2b9c0c8818b031a063c08c89e303a2478c4fb41d18316063c0c68ae7028604644c1819112ba08cc167843f1e4a207c41087450f0602a400e81d0828f2b9c0a1827706e6166c3f286d10b8a051c2f082eb0322062c0c6896113d2289c11b843f1e4a207c3a2807b01510bae1b9859b02861f9436885c515ce06440c5818d031e04644ae898313ee27ac21f8f2509ae207c3d1839e84ef062c0c691db023227e20ddc1430b360dcc3f286cc828f050c2cd8373031a051c51487e51e15051e0a18ae70b360dcc0c5818d023227e43cc8f0a8287050c906814682d705ac7a5810082db136416887a882930dd41b486350441051e0c68191028625940c589f500f606340a18a2515ce062c4fa8333031e263444d818106de165c0a386d305d61c042dc8b8b13f61c8c2b182770375051e0b6818d028628940c589f5066606444b2859b06e606040548745028e0cc44d086cd02923e043798a19169e0c341b04331831a06440a1896502da063c424898c828f06340c8814312ca05b40548745031e26340a388491341051e0c68143144a062c4fa8333113606040a4833106c20c3c1868a0b1432180c30981470d3a16ba198c18d0286289444d8ae703161c9c3918b4f146e27ec2fa86e103ef181c2d74149831e06340a1898d11360b1c1668a1d029228620ddc9a105a23ff20b6c18d028628940c5819112ca2b9c21d843f1486182c51b41458eaa04020a1cae702861e6c089816d03ee05148f789a109b2062c0c6833513f60cc4523832f14a206444b883110b2206042ce835b146e10fc1ae8a410c2a29a402685390376207c3a287d10e6a029c1f3840300f20efc5358635085d06ee0c8818b12e210fc1ba83690c8e48042e48619147e06ec10e435d887e012c0fa87890e8a02aa1adc18b032225c40c6860b0c1a29a4039804d16b507de0c8818b15ce050c0898971031a1c9c51b860b0c1a29a4039804d169505b60c8818b15ce050c0898971031a08bc11b920b148105160c58ae70286044c45883110f3606040c6836f0b2e05142bd84d109aa136426b8a6f14da268453291c70d0627ec3d891f30da619f4380414583162b9c0a1811311621e6c0a282c705a20b3452889a1149a05268f681478b360dbc2cb8f810cfe46fc38041458322062c5738143022625c4188879b03021eac3d383610f0e1f3c7998ec50eae47ac0a39193029205b43d781451e4d05b657381430226062c532857902da190c51b819103162b9c0a1811312e20c443cd818d0c1a182c5208a69009607dc7b9918d07d105b62bc807903162b9c0a18113116206444b88591031a16741b48619080e29ac21783bf072629bc2ad89fb0e3e3f44534804d07cd05260c0814306221e9c0a387ab0e6606440c58ae7022625c40c680a70096013452086151485051e0c8818b15ce050c08989710622063421d843f148628dc3078a41009643d20a1cae706e606440c58181031a16741ba8369031e246452e89cd12fa050c1ad835d0afe268439284d9028e16e43798b8b13f60d042b1816d167e16142e286570c3217cc0a48b35221e2b947af85af045201f432f87ab23b21e2c50d820f03660b020a4c18115ce062c52e819112fa063c4e6857f13421c9426c835d028606340a385b912321bcc5c589fb068205b459f8563086e01fc0a4822f0c1a2b120a4c7ab0f5e1ccc0a480a6828f063c4e6857f13421364392835d028606444be818b14ba2b9c0c08147167e08dc21f8a3902d91af638f87210c631984184414786b606444be818d028e2b140258b610c1601ca2c2c7250d7a20e430687b1045e2b122bfc35d06b6050c0c8897d031e2b9c2cd8373030247d42bf8b4d0da217147618b3f1e16478a2bfcae723ea0d740a1819112fa063c4e6818b14ba24640c0818d0b721bcc5c589fb0e4615fc59f816d09aa19f459b457f8b722464904435d831e273416882cd13422bd433f818f139a0b444d082c7143624642cd836f0b2e43fc380435b831e273448c859b06de165c336870106b60b1c1688a1b21fe26821adc36f0b2e19b438085f5031e273448c859b06b602ec05f8b37094a127c2dd86670b5d0d6e0c8897d06b62b141178143031e2734573818106ba16142bf84d91ee626843b491f506c10d760c8897d06b62b14025822f031e27341ae85811ea10d760c8897d031e27341ad8ac50ea63dca1adc66d028d0536318842e828f050c0c8897d031e27341b785970c1a180c30a87010c262cfc598804d0a72051c3b3814d01760d6c05e8af486b724641b9836f1da20a5a0a3c19112fa10fc11b85910b3a1ccc3e78f331e820f9c3218079080a0efc30c842f1669050e573835b06ba0c5c0a3831502862b1457a860d167e06444be843f031e27342cd80ab1ea21d1426a84d9103e2cdc4d086470b8a4712761c237087e3b0a906c18d032225945128ae7045e08dc505920b8c1a28da5c5c59106d21c7c38e86590c55) (ReplayFast.packedGroup 6 0xe624b2c3af12c312cc1cc489b8ef6067a41cc53b0a860f72410c41d07352076136904690371074789445b9d5a116a40cc01101c9205e27080e48fcb12bc234451ba29e0f7a27bc51b09ee442c1ef47758be21dd23dfc53b0b3d1eae00890408f53129c77747a3880242223cdd0590701128e1d990868943128c2c984a08f3312ec2344789a01e0f323c3c5f119151e0e40687788ed313ec2f88ea28ecf129c14f86b50d611d5e1368c868ea70bb427f8e9e8e8f149c07e472f85da13fc75346e9883a0e5c1cd83db22520f7a35ec4e107291aae11f821a8d533a8c79a869d89de0f841ee469583e601d2341c18723b119ee0eb90b48c8717b434a462f8e462072309c4e721d5055601e81548c1f17048924605861a43da301c3a31de518060c9911484e3110413841d3846e074a2f0c2d522f9176e1f891a88b1317e476e458580124332163c5bb058d15fe2fb91c28afb16fc00c8499071d15ee335846c8a5b17e48d2452b8be6439227cc5f321cd13de2fe910489ab1984765447d8cc2441a0a1c5bd028501b6193806c880f010c8cb44038b7a461a1f4c35523690f9e17290e88743137c87e439f8b76405a1aec66b04c50d6e2e19066866319ac13042eb83263af2167c44701710b1e1f88eb684ef462412f42718b2a1664221838d071616fc24f41d3887e029c7b4920083a314b42c5852a8377084c0e0412f820a3cf409780f082db0afc0e0416b8cca0ae412f41698a7e1c020a4c2390435051e18f86e90e01050e00982030359040e22183da81ff0c2438040fd8316063457380fd13f6050c07f8119022e22240c8895d020617d43708fd10b5e27b43098a4100e6013c5ad410386de165c5a0870081fb03fc19a81430aaa1b5407e8ae7022e062c0c7818d0232260c168819112ba1c940c081030a6227b4305861513ee290411b830f1d861ec42e3885313d61c34385861f0d1a27bc1c989f282072b9c0a180ff022e0464081855501fa062c0c7818d13060b4426c872503021624397818b031e06340808982820706340c8818b12ba10ec21f89ed0c1627da07fc1430316063457380ff0b721bcc0818115114e2e2c4fd8555032225a429980fd130e13643928181028e0f840268a710a0213f45b18bdb00e6197430185ae828f050c5738103022a062c0c680ff0b721bcc4538b8b13f615540c889690a6603f44c382d109b21c9452a81470c1e1804520831700963d0c05e8a49102e16bc33d8a58828f062c0c889690302297c8ee81688207062c0c68ae7028627a42ab819112c203f44c382d109b21c940c0810302d6289c0a3822f0c1a28020a3c18d0302261c0c88961031627a42ab816b144e051c0a4416b846e10fc0a44103831606344f48ae701fe16e43798893171627ec1a08143032225844c380fd0e4a0604298852f02d628845118a270c2a1a1c11b8a01142a0c4c0b640ff95ce050c0dd80ff022a06342988a210a5e288c0c889610206289c07e898700f606440c68961087e08dc16884d90b36165c05487410e8a1d5440f8f271e4a02ec2e384a5070a287a0ddc191031a050c57380ff022a25840818a27087e08dc2ab80fd130e0b4426c872503020522081c18d02862b9c07f81150aae03f44c384d90e4a06040b581bb0b121d1c3068a01020606440c68961045e013c05541bb82862b9c07f8115028d05ae0c68531020505260b591f6828f06440c689610876040e3058a2081ff06440c5896903a2062c07f8a3d032225a407e814315ce05244c3818b032225a4119818d13d214cc45382d109b21c940c0836f0b2e47a441085890aa6295c38086e10206297c18481468207172479240ff8316229c0c8896915ce06342ce8375020647741178229148229143078a55087603fc0dd862f0cad040e0c5819112d2040c0e8c0ff029310ec21f8a550c16297a07fcae70286062c0c689fb0aaa27a429980fd130e1c941b785970e0217d437886690cce293c07f41038286062c0c689e90a66229c0c8896901fa2b9c4c382d109b21c940c08103029217140dd881b14bd06ee2c883690c921af20a4c18b031a27a40c88969030216741ba81bb14be195c5398148837706040b4c43f029347a42c441038316229c5738143130e03f42c8837306ea0da42be84f909ee154c2a88a5714b6040c0a38a5f02d21c8438f8bd50d521aac2fa90951fa207c48808149038105a60c5818d13d206444b482d109b2186490091e91041051e2ce83750c5a195a081c18b0aa2296c2be88a70b220da42e281030c8e297c32487210e3e1aa418441038b8a062c2a98a57114e261c16884d90b220dbc2cb836910321cc435d868b0e0241d45c8872081fb050c573859b06e606440c58181031a063c07e81150a66045c4b488a71336298408181690bc21b447858a530b8a051c52f91dd09ae1c9c792881f23d61cd4163855523ce286a0b4c14315ce03f408a818b022e11f4530410382862b9c07e81150316045c5308a3d08fa2b9c0a180fd022e063c0c58115032225a41198a61114e166c1b9818d0d9a1b440a381030156012c0268a4114aa181476c86a10d3e03da081c18b032225a41b9859b0da2051c2e2818f133608cc16785970e821d143aa87bf103e040c3238a5914be176c52984d707423cb47934147887e10f452f85db14a503f60a18ae70b360dcc0c8818d04ee)) (q (ReplayFast.packedGroup 6 0x6547ce45db8bee176a7acc00f1eb141fe022907e9d7b011475e525f808a347235ec4eb0d79497616e8294a4b7053c06f51558326455292cc65b0bea16e485c4f2f83263cba92bc3b30bd105b62db816ca4ab06542fe9008a4a735dc1488ceaa4a300340d7524f9336430a3b3c47304da19cc22e876704a51a763f087bd0d39293e0088a4ea49b06547a744078086101a925c6490bc549260eb8142a48f09bc915507f8bfa41fa75ec5fd1d794916087859e8f3b38dc83d8c3a85e31e741785243830a061c063524188ea1da291fc0fb006d32fe65f85ef195948f61f28e76a47707ac0a1523989fa38326cec5f11d21357e6d085ed1b39354e6a985f11abd38f62f785f11c7947b62b7871a9f8717dc8f647cb89fa1f843e58fc2a46f007463d5235900e46ba919c5ef1bd948c632485e6a45f17c4405522d803a3202915c4791fbd48a68d48fd6a44f17bc7085225803a318a911c2d505811dfe2f8877ea44313f490fc5ef1d45487601b921b8066091c0f84f998bda3e6290cc4b314811a6e2f6869aa42f09bc8d952158cb60c22884c4732212430a772c01d19053aa67728ea89d5b11d475683daa42711d420f91651d5b0f7c1f084ef1d59484600e8c549d5b3ab48d751ef8f2e47ba74ec2ed22ea3a74749520f8a4a03f2906cdbb0bda36d235fc6590d7d482e13582530f2e44ea88cd11908b93cce7998252a4133ccc06552019c2e17b470847c38b361f0a8fbce030be2385a3e1c59709361f0a8face0d0bda381a8f9c3dd01fa0fcc2cf4d538bde17b46a951ef88e6430a8f6c40f0836167c1f9850f07b947ae1328bdb0d1129ae2398a6aa3d309b48ec51e784d644ec3be87971d3e3e4e0db82528eff13ec3bf8f929d5717c427d8eb28e8f11cc7558fc4860b0da42cb836f060a1d1a8f1c4fd1ba94776137872e9e133c2435c51db8ade1c7a35fc6bf0a8a12724fdc9fb1d3d47664cd880aa3a3107c1cd51c79c4a196c71050b5a16a1ab234dce91105e1a6a11cd1170471471676381730e6f1cdc42951c388ea47428cbc5fd1db91afe35f8688a26f19a4764504d8a020f3237ac6890dea127252cc5fd1da108e689b8fc903ae3f6c0df81af04720d2c52c503d88563ffa0b6d03d03b2413207bc0f702da465c844857520c51ba62fd86e8a37f0bb474c51b585da360a8d4c78d0ffe3f7a8d2c47506f9465e84480f7012e05b28c9c4c71009463685591878efa44ea8bec5a5098e1ac231ac3530c6a44c28adc2ad1439453e253918481ef0afc2639087037e00bc07b513b88ea430a892c01d18a5445600e8c48a21702d41bb4af584e611e41f28af482af055c1bb51098efa1e5c4fa51078bde202a882c47919d943fe21484170b3d43f62608429073543de53885a09f7b09ac7de503789fa40da87ac3e5070534568428d14a06f17bc81b4bd5a17e2f52875c5ef080a39fa7dac37f1f6a3a1a81bd0851d4a40dc73f50e989fa0f3c76791aea1cf1304872c427073542162f785a0a0ff14841ee4a1b8e22286c21384150df2167a7ddc5b91ba51f0e0c7836f031a0dcc14a80e284332014215821922763eec842907e86fb0df4253839907360e7420087c2a1bb0ecc7df50cd9d4a20c2258c4b11481146e1328e8a880f101c28d50c38fc21ef453550bf88ea29b23d4c4750f52403a34ec3830d3a117a3d4c39d0f5142d6358834f226141d625883988a37459420f851aa0cf1494378505788ee117a819c2d90da1405e3e787f69f7b202c745877d1f793b0e761880a9fc716e46e442519fc60942807c4750f653ff60c2818701893f462de85b91afd3f1623990c095eb2bd474a4fbd9fc63a7a7c0c5bd0b76343a6cac5b90b7636527b9c47913d5310e2dc8c42987b16ec61e4e438b7216ec7214f518b72384a7a1c5b11c1d3cce3a4878c9e5b091c1674f2580623d9c01b4ecb88ea3b2a5a7c5bd169d33962dc8ce49e1716e46fe4ef384da09ac6794ecb88e633ca761c77d1d3d3af629083de9d3f09ac0cf4bdb8d6a17525eac26b13412e460f4828903512e2e132819e96c712d423e4b61838600c25a7c5bb0b6236425a6c2bf037d2d2e23a826b1e6d2cfe1398477167d2d067de90aa967f032c8d590aa966f202c59ac77d21552cc6139847901962bd68ad838295cf11e479a4ae5847a0dda562c4db093929ce2b3906a94e31d6473c8fc506fd29be3bd8a6d8eb23a94535d033070129a620783da94cb12f47fd4a61a1ba19ca52fc3df07b6159429e852694bb0a5419180e094b70b7c36847878f0e31fa52cd18906ed047e09f811e94af0c6414a4a5589fa1e22529c1c3033d294616e80e0949f05640704a4d8392430a524c2b91e35291e1d68032948b0d0c5114a438b4a28f2520c3b1073128fe18e8160947b12b451cd17108d128de63f8a298bde3212513c3df237a4422512c2ad225e06fa511c345038128862c5858d0949287e2ca8599094928760ef81be9437168c3038636940311a4500846c9433078c0df4a15831e063406f4a0b88820e5a500c53b094927f60cf89fba17e1de24fcc3530e3d081610281fd06ed27de406867293371df43cb899a93eb09b44cd49f3894e3fea4f6c7d713d73a3c73887ff033e0e042e6867293c713f41e649cd85d23a224d0c77b0f2a266e0cf81c320ae094a4c3c2b504bd25f62eb86b092d30eb41cb47a98f52) (ReplayFast.packedGroup 6 0x64c6b385ad0006169c00285ab0f06278c6d886d704ca09ac66e857d1b5a28ec237868901ce137c5988a2714160ffc82286f3107a23e4767504587fe1bcc0a7829a9d9f16b40ca80050b5624643788dbb09fe13ec68e8daf027a46f42b891f29663137c2b78a0b0b3d1b5e0ca81971b560f843c189e31b62129c19080030b4e001436b8dad0afa0e3c66e846f08ba1f5c3f087490f2e033412a813f05d204ec68e81170d0f1a1c48146d7832a065c6d583e10f06278c6d884a70642064c6b38ecf0fc2202c2308b31033e1de43c982550dae40fe3798dba9e6f10741ef4b31832a0f843c189e31b62129c7d98b3119b93b3e3c1819507c2278c6d884a70326359c7d98cdd0efa067c598c1c300063f9a4f1c321032a065c6d581931ace16b4001846b0e8611bc2438cdd1b5a09ac1c18f370f7a070c3a8923f01951e0e25383e1032a2e8c22484dd0b3e1e0c23783851b5a0e0c3dc87dd08ba12e46d84783832a16b42358db1032a00142d58ba31ef60f7c6d7844909ba167c2b884a707c21c646dd84fb0be2118429687db1a3a3b0409e82e90db91c6637983208a5b209476789e2877700140a78136864306545d181971b56064c6b380030b4e00142d58db7064214b41dd84dd0e3236b43c1839116623a243cb903f1b5e15242cf8f7b0ade182c31b91071b6940fe89483ef1ef60f7a598c19517460eec29680030e3236b42d38783072244a426e8321032e36ac0c98d671b6e09b42d685ab05d22cc44818549064a167c380901d8ade1bc2598c2e9032a2e8c1dd852d00061c646d685a70f060e448948b311b62137419085ad000a16ac2a4859f1ef615bc1ef86f11b5e13ec6dd4783832a2cc46d883bb094e11bc22e87830fad2cc60ca87191b5a0eec29681971b56064c6b38db704da2e8c2d680030b4e00142d589f7070a118c241848907ba3dec14c8daf11fa240c1e088fa93ef0e44894846a8e3314b41dd84dd094e0e7419081951b6e2e8c2d6916d1b621c64237846b0aca1d9e29f859e8e3306540c98d67032e36ac6db852d073a09b41c087b90903203433a43bb8a5a0e740ca81931ace36dc0cb8dab04da0eec6d684811b6211cc8b583810f7a1ee43cb87dd101a1d9c33944818326065c38c8299032a0c845d185ad08d211b4242848101ae167c4e6c56b01e51c660ca81931ace0eec6d6852d073a0c846db81971b5609b45d185ad12021c6423784e307021ef43dc87970fba203433986b50ece36c4236853b0b3e15a448386ad0d1a36e23b3c1950326359c0cb8dab04da16b43b382530d2236e238cc195032e36ac0c98d6704da16b423488ff08e636c21ddc195032e36ac0c98d671b6e09b42d683bb08d236c438c829919ba11dc47f47198776000c820819703261c6439448f99a3a0bb46dd471985a60b7407a46958006169c1fc8390877706540cb8dab0326359c6db826d0006169c00285ab07763bdc24a8547090620e414c8db11b5e240c27e87831a3a1e344e6813a877714b4271846f064206540c98d671b6e065c6d5826d174616b42cf83bb1b6623e414f86950f1a1e4c3ff8e910ce63f7c35a8db90d5a1c64389920c91f306542968ba30642138c2cf85ad01f23cf42b5846d1df91e0e23781950326359c6db81971b5609b43ff86748d2b06540cb8dab03263fac6b3452d832a0c845d180030b4e14b46d683990d8615b41cb452d873206540cb8dab0326359c6db826d0f0623e447f837909b614b42a2849a8a5b06540cb8dab0326359c6db826d0f0623e447f852d1b660c8400185a7000a16ac23189030d2a00cc01b81c3033e3cdc3bc83e1101a0f743398daf0d6a0f941e085e3182623f405686490ada10ba34ac195032e36ac0c98d671b6e09b447f84db06f216b400180050b5603ec0828cdd094a032c2a390e310722cc43a68daf0ef20f940d08695182523e60ca81971b56064c6b38db704da1e0c47c8321174616b4001846f08e611e41bd8db119ba23ec234846b01ca438c2b292448f07064c0cb8299020a064c0cb81950a5a36cc001803703de1ca619282948a5b14b41cb46c3871e0e3426d91388a5b0c840ca8db71746065c6d581931ace000c2d38399094e15b425e8db10a5a36b41c791d5071914b6136847313da1172190c321032a36dc1cb81950a5a36bc0c98d67032e36ac13685a70b561104222861703e61ca42f784151b6914b600285ab07da29a2190c1950b561124002844307b636bc22783211b6616546db85a70c2e07cc1948701032a064c6b381971b5609b439481a10bde1de46da880d0a5a41146dc4321877a0c842cc86530ce3169c80e43218b4e40fc19083e1032a064c6b38db7032e36ac13685a70b561ad4361844f0c2e07cc0d087830ce11b0e19083e10006169c0ca80050b560e346d686c307b636bc1f28c130ca602dc22a46c3832a064c6b3800306420f842d3838d1b5a1ad46db81971b5609b422384450bce070c935819f11f21de41bd89f6864349a436183ab072e11042228320a4d7064c0cb8003053204140194321832a065c6d581931ace36dc13685a70b5623ec14a83210c2d49a62d3903f875640fc2f15267832a001a882c473220949961058dec81b3107c75e406980d203648a3526380163122341c3390d0518be2ad862e9f8701147e14d53877e354a27bc5fd09ed2e4600b8b90a4c3)))) (q (q (q (ReplayFast.packedGroup 6 0x16ac3ba85070b3e210c8948102908706540c98d670b4e2e8c41e81d1032e36ac1e487750a3a347400284f71b760bb412a878d1d1e067c0e18793020e1594283859f051a179c748864f24191dd60ca8ba3020e0f2441e856510863474285859f0326359c2d381d10b561dd40d0819f03e6070c50591291663113c30b4a0b851a169c4fbc6530bcd1dd60ca8daf0792210c68e851f0eea36ea48ac1a1033e07cc0e186172252179a421c83d0792159408887190a7e14a2146c195107a0a3425e8db08d13111c1cb42a793ee0e3a146c1950326359c1e4883d0aca129c0e884ef06422e8c0cb85ad0006169c23087d71d1e0a34344853f064a067c0e1917b05ba0414149428d83a206540cb8dab079213bc41e84a708c21f843cb825304aa0cbc3eb8e8f0326359c6d98107064219fc14682e50d9e1a2c0d0819f061e06545d08ba50326359c0e581cd054d20f608383c9032a2e8c41e8f870ecd20f634383c88fcb113401947838006110c287c447006512361928292851b07441e481950006169c07288ff10fa14fc66e8475017e36b4448839106560ff40b24107864216b42d381970326143c0838689064a0a4c16982dd01ea06542d685a70642143c34481070326065c192829305b60b742c685931746000c8bd41078b5a1f942c6859303a20f2427781951746064c6b380031b62041c25384e108c21f5c747819f038645ea083c3210b4e000c2d6848d051a143c2c6859307921e0c35686e30a4e041c070812701e51e0e0ca8197020e3b3a287c321032a065c26f86c10d8d12367e9868883a30c840ca81971b56064c6b3800304ca09ac66e81d121c612447e941d18f0607440ca81931ace065c6d5826b19ba09941e48ba3000600142d5848d1f120f6c221859f1dfe20e4073448d832a07441e4848d17461e0c287859f000a16ac1f68fc307b512363c181d1032a12346d687191b76064c6b381971b5609ac66e83c906422e8c68e829b05da243c41e89150a7e0dec2cf83ed122120f629d848b0a4d1e0e1e486d78aca1a1e2b3839a83a3074438c81950326359c0cb8dab04d633741e483210d0e14ec24585228d0f065438c8dbb1b5e17c40c98d67091a36b40cb8dab04d6337413283c909de14fc36b852883a3065438c8dbb1b5e17c40c98d67091a36b40cb8dab04d6337413283c909de16b42b2868708d2074436bce6b217a1f1460986c587ca0f32343c1950792064c6b381971b5609ac66e84ef064211bc2458ea31b6112360ca81971b561c640c98d6704d6337413283c909de0c845d185ad0006169c2d5857d09321a241c884e907c23e2430583f10ace15a431b8daf241a39da1e4c195000a16ac1e483dd1b5e1a1c19086c5091a337424586d71b6112360ca848d032a064c6b381971b5609ac362846f107a1d343c980cd0f06095241ec195000a16ac1e483dd1b3a36ba3c1c13f0f051a1e19086c5032a064c6b381971b5620f466e826b0d0d20f60ca8321207e065419086c5091636c423780050b560f241ee87691b5d1b163628195000a16ac1e483dd1b5e0c842d680030b4e065c1c8846b0d1236b46d8832514160f9460986f31b7613ec49c847519ba210c41e83bb068e0c0a421c195000a16ac1e483dd1b5e16b42358db106421bcc6dd84fb032e210c6d54a0b832a0f242d6832108d636c400285ab07ba36bc36b892a8d8b0c8433f81950b5a282c2358db100060f242d383911b5a00142d583dd1b5e0c840cb8dab0326359c36283e518261bcc6dd84fb120609ac66e90bd1087347414d88428d8b06542d68a0b08d636c41e480050b560f746d786c51255282e33e83208daf13ec81f46c589f6123638c8dba879306545d183e10dae15241e4848d0d8a1b6459846c5832a1b146d786d70b5a11b46d883c9032e36ac00285ab01f203cc16b82c1069e0d0c09e86f11a3a36ec27e884385da246236cc575073512361908195032e1b1c24646c58dae0f241f083210db2210c362848c908700142d583df237a06542a48ba310851b6600285ab07be46f436b8195079215240cb83e106422e8c36c8843091b123408580f4891b438c1908195032e36ac2d685a703260a7c12987950eb2123434482d3064a0a4c1608107069a03ca246c321032a11bc2468a0a8db31b64363c6c709da3b3e07a80f3127f0d3416046d98b3e41cc2ba80f8879315240ca85ad0dae0c845d180050b560f2435686c10db236bc8de83df1087106c2cf46d986421bcc19085ad0dae0f24356819508da36c40cb8dab0326359c0018dbb09f619f433f890304d6410466e43c98a9206542d686d708da36c41f08ba3000a16ac381893f1d9e36bc38c8dbb0db213ec2f888431cf23ddc1e446d989f617c436c493f832a16b436b846d1b620c8400285ab0b1a1b04358834f0e3236ec38f9045127e13ec79b50458b1a1b5c2d683210d821ac41a78195032e36ac14f90e304a61c6438f8dbb0e064112871c321032a065c6d581931ace16b42d3826504d61a242488cdca08b065400285ab0f2a1e443ac8ec1208a1b642f88f379e6e36ba822c1950b5a1b5c2368db107c2001422c84fb1b5e0e0c2bf8dac9d9f46f478783de96633e1c2cf4a0b870636b24f1c303068603e247cc29b06060d1c09b4783832a065c6d5800505d20bb409d8d1c8daf152425383e1064206545d181971b56) (ReplayFast.packedGroup 6 0x15c7b380b907ee3dfa5c8c29f177e2eb406b816d16ee041406e826501be09b45ca85e101ca151c08d8ba103020d345c880330062138c0f2849b06ee0e1c19381b097232e4453a41a98486091c0d44dd7a1da442a06ec29f177e2eb406b8bb902da2ddc082811b1742094c3ca878d1d4a1ffc22e845f094e03745e184859fbe3fec5dd40dd81e6061c0c28189090a037c070894f10ee03745c8c08713d11216277829f175a094c3c687ff090a2e447cf89e8972313bc5df8b8f09fa13fc5da8bc50bfa1984378854d0656455c824816322020ff45d84485824a0c7476a416d830e06140b6411b977e035c5dc8187030a0a7c15a82ad057e0aec5d6811b16ee11dc0b6cfd704de04c63ca874f0191046e5e18bad032a2efc0c3818503020414098811b094e03cc78f8ffb07320e6c7c38bbb1dd20ec42ba80930d6e167c0bf8153131d046e08d845c82632efc0c0846f08e603940708bb106460a541bb85c303ae3f6c08ec2430061046e0c087d90fc220ac3cb8f2104a62eec136816d1729035e08d80d702622eb408e8b7704de09ac5df8b9503263c340068ba1090a29a678889e9803a2da2242c11b02622eb408e8b7704d62e540068193000e035c1378bbf0b8245040d88f3b030e06140c48183090a27a44ae8029130527a6193805b02b912160c0834d03f5047608d80d702622eb4005810501ca037c242848b177e09b45ca819314ea04743c8834d13d2058c737805700b605fc0188b9103ca3be24f4c00b064e254e2de81b08f23037c0c381890306254402b832b1fb904760918f6082370a7c0988bad023a2ddc06b82530f2a1d843c88bc50016061c0c28183020a21f406f89991e3e048c5c782ed02351e4614f8131175a04745bb800b01ae061c0c48183020a21f406f899912a63c7c043805701de048c895804681af04c45d6829f04ca035c5bb811d9e663ff206bc187030a060c06b8105023a036c4c180ef20a63e1208ec13101ae041400582d301c20c8c00580e120c2061c0c190f9023a065449f8878823b053c0a980071db61d0c38040d784ca04c45d6818503060a7c5c78a6901ae033c4f484ef023a1d743c8825293d32e3c5d68185030611ac233866701de0a6c5e282ed13d129a60988bad171e09940c3818503060a7c534898301de094c3ca87610236047417684ef202a2f12534c131175a02ec06d83231daa29a42a091c91bae03bc2b584691de216b47b24dd7830e06240c1887922b129a65c78187030611ac233866701de3b9c5e24131826229a483e827904fe4514082917f01b647246eb517f830e06140c081890306260c4a7834d22ee02c41bb5145832e061c0c281831cde45dc8a28105130545160cb80bb030e06240c180cf22b141f6098800b208204c4534907d06620d0c005831f228a45ce0828fdca28b02ec0cb81870312060c8a280d122b3254402b9122a28b002c0c281810312060c06f895d021a442a89cc00b203d41f6198800b0cd6065c077917708d239bc836901f820a037a534c1310cd6065c5348331239e3d7483e8743203e1c02534c13104fe0a1c3ad851f02d11d6e12c857b1bae036c077813882670c8c0b24131826219ac0cb8187030a060c099875b08d2375c076850b14d247723adc13102661d6c28f8f8494d30c8c8b9475b826604c412c81970af63e74077813906464512099cb77026209947fe874b0eba061c0c28183171e0474277857b1bae03bc0768983064629a2098c18503060cc41748131171e046c3ad8749026628fc2a0915882672ddc335913901de04ca89ccb770cd6061c0c28183130603b4099c46908de490a098c331032e45fc8f18133026244e400351e3830e06140c1857b01da47760778982a3ab02cc2cf517f866219ac8e78197025a375c2a3917382ca43bc78051598a8e375a89cc187030a06240c18983003e257283ec00b20f9448e78f8b76a2370cf40b850e38082037c1938fdca17b197c8b9507388ee09bc9048fd6a0c711dc88d8e94a08b11dc33a503f88ee477210bc21722b93f9e005810522fd3f7606f80e50a8e058a775c65f04c134467758d1b1a2613ec6884eeb9dd6140427f8d9a9f9f448c2ba90630381373e00d91589a4f378469385011ba1348e6918dd91a4a14046e74d239f9e13fc27d8d229f9f478c6964dd78cd611aa1e8c53d07a214a2671cce31b86372423b8cde99c7375c7ee8ce29baf11e423a8dd69eef0b740784a0b861a282a79bc66b04bd3bfe22986569d9f19941314d9d9f9e09825d2c54d02c529a62a3816094170b2c3d249f7819e058248ac24b0171183e307826090870d2c11f8376907b13a43644715884e1c523bac017076607ac7f347198b62492a1e4c5b10c920c8630b83291f05074600285ab07da0f6a081c1d11f0e06541908dad03a2163c1e481030a7611bc00285ab094e118c6d88a3b0e320f84534852286430744081832100061264243868784e240120e5c1cb033d0a3607d80f483a306545d183c90206041c34383c9020614ec0ca8ba323a5041e29d84db0aca167a081c3c9032a2e8c083883d0aca1d9c1e484ef107a129c0ca81031b6211843eb8e8f051a07440c98d670b4e1dd40cf81c313ed1dd61e484ef107a129c0ca81031b6211843eb8e8f051a07445d181931ace169c2d5844f1229040e1e4883d0aca041c0ca8ba3000a)) (q (ReplayFast.packedGroup 6 0x554183448f891e12542cf47ad8a9a05923c8c0ed006d1d2e32f903a83ab07540df473b89ca3f4a39cc50503820d441bb41e59fbe36e20b6c5c3003607940b680388d3b0f94739463da2a600e2282c1bf04760702273c4e109ce11a2248c4df14b5121615a825c85f7136c17ac5450b3d0ace1a5834506ca0d8c14e82930cbe098a156c34d01e9090e17a883483031eb40aec7ed0a09055e0bf858b02c504c6091817e825705740058fdc823b21fc003411b8482081a06ec34b15c9036e121820681af229c00340c9825241b2036c4531229015602a8bc916fe11e45eb405580aa2dec23b8bce80ab11cc23a8b8480a706240c180d71772032406d846f00a6041407680e916ee11d45d8800f0b7e0e3c1c8839d0056473442c896f0a96001c22c805d12e204ac0af40538192036c2378187030a06240c1829f00da002c0728265050e2eb412987950e76037443c8951000e12145ac805500a60f840f985b91efa2ec41bd83e5133a2ed422885f70086245430b40dd853e035c5dc80c900da036c237800b01ca0a1c5d6826504a61e543ac8291172a0a3c16980e103020d3408e837701ba2ec44fe81c3006e00c41ce80b504960dfc5ac83e107ca2ed42dc85f70c2d037600580e10b7e15f41c883b707720372036c0d71772032406d846f030e06140c08b7708ea2ec400785bf071e0e441db83b900da0d3407780dd131611644c6856b1f1103760c381810312152c2cf817920de019442a869d006101b60c381850312060c4c189510a960194036802d026606b44ca89931332066c5ca40db82ae2d6406b8bb901ba06140c480db032e0ad45d0811b020a2ddc921874b0e9a1d2439c87d708be001c02a801d1d222da41e280431769046e06d82b51742065c06b8bb901ba046c0778007003a2da40ba8043100a2e3c5da92211779046e0c38185030206240c180f3133e260c4a884db0a8e00745b484c323a9036e0988b9502ae035c5dc80dd0192060414f8bad02362ddc082863d01ca037c2a3849109322ec406d82ad05760acc7ee837703b600dc018839d08a245ac2cf84a702f203ca159c0dd053e2eb40988b9502362ddc082863d0656037a06dc29f01ae2ee406d8bad02622e5408d8b7701920374082863d01ca12645d8815717420bec159879105820dac16a8fdd006e0e747b3916b02ea46723c8c18703060d8c1a68fdd10f229a231ec29f175a035c5dc826504a61e543ac8ea508ba129c1cc8eb5073a0e045d8413181ba03240c3818503020a7c3078bad0c7a0994148825302622dda31ec1810192037430781570bc217040c98b5901b606140c48f0d03620b040f9834b069a0d3c003863d16ee490c02987390e9518f65d0815701b603740c38183020a438c17d899716d218f41058bbc8c1f197c142860e82af055c5d682b51742065c06e87908d3b061c0c48183006625440138f9d1cde00fc5c7817f176a15ac27e895882af03740648187030a06040c4829f0d3a0ab415d8885172a046c5bb8105016a00c44a781db02ad22160eb85c103f206b234ec0dd053e2e8434e810516ee046c5ca81930f2339b44f4469d81b62e8412680dd05f602b44f44485830e06140c188791306015c78f42fb830e06240c18951006206a61a6922281b70374064829f05720afc15782bd175a2e840d48b7701b60bec4f440b5816a375c147837685f704140c38189015a00ec42a8f1e81b706045d081a916ee04140c3818503120bec1478377003a2da4058895701b6253a17dc181020a2e8406f82b306560dda159c10501be061c0c4818306da3f74159824710aa00cc4a88123004d0ace01880b113d104761938377048204720d4c11b172a170492181810e9e1e54129826503f606c208dc26b1e66490a06ec0d717720004001800f0012448c5d88b5924861d343a887b907060f945da85f70d39032606b8bb9030e0a7c5df80dd0002000c0069123172a41cc23b8273175a032415c8bc281bb2efc06b8bb903020374237847708e62ddc5d8810501ca0384169832305f62eec08d8bc305720af414a83770b860794018816d848606b208dc105030e06240c1868b0d961adc4d1895b110a03bc78f89df00ae3b6c22c89e081bb046c5d08bbf01ae2ee40c381850302060c06e82b905560acc5e181a902da099424280c916ee0a0c13f8b9506ee091c01b839d0f2203bc4cf80db13051e461328ffb0ffa2eec5d881c90f7503260c3818501921d3c3a488270fae3f7c22e89f3177512160c38185020a03b45bb80c90e9e209c24241a981ae06140c481830f220414074810b12ba06a44b6479181ae061c0c281890066253c4ab84e30a8e3d6424d416d81ba0ae45e182b30556035c5dc818102da2e543c8898501ca037c6eb85471322058c7ae8700932306140c1836d1e06054441a8b8f178a45d427f8989a3961f6a4c2cbbf1772061c0c28b7704e62cfc4dd89850386151c77e80368f232efc06b818503060414074810b16ee09cc4f38a4b0353151c24f416d85660aac15c81850302060c0d4837704fa05b43c8810501d200a44f88dcf09411e460c381850306037c4c1898901de0fa4250898b1322373c34681eb0d96263a0b6cf03064e367206ecbbf01ae061c0c48183053e2eb40b68b77020a0374132826d01ca037c5ca8547172203cc4a884db14ea06a424d87910082) (ReplayFast.packedGroup 6 0xf48174611807a40b2284c03d0a11176601e8fd48ba300f47c4459f807a3dea2cec03d1de9165e01e8f0e8b2300f42cf4377807a0dda1ffc4730f110f3601e839b0ace3e1c2348a430f7d0e8e41888110d6e0e8c30d85d10b9e070c1ce81bf07320a7c2538f2087471adc4188811214e1a5c253829f073206fc1ce90ca85eb00f420d82f486eb00f41f885bb1efa0e2400083a50746176c3b3857e86e7107c83b436f8be213ec40a436985723b3a182c5ef1fb1027e1a5809e84b716ec1f8907700020e3212cc4fb0799069e1438fdc832317c47d0418f8016499a0c6c19714b1062e2dc862a82ab065c78840fd84da27f203dce8f2155017e20285ef105900f61828951007a017c0aa8b5c80bf431c5d1807b00be00ec4bc407ba18e00f45aa895d00be431c000861112a203f40c5818f01e246541ba837304b2096c0cb8191034e245401885f50bb1017e01e8f8d00122d6a01ec95101fa06440c5836f06ea0da401e805f0602431c03d80990fda087203dc36f12a203f41b4803d00be0c04863818f04b20dcc0c883750002256448a405f8316063402f403d906a2dac0c7818b0c2203cc4a880fd12ea03c412d837506d2431c10d81970b2e167402483ff007a164403d842f0726480c4af4259a22e184401e895101fa062c0c780f1001a432412c89528c23254407e836906de1844022830712d6062c0c780f10002096c863837303220dd44b8803100d607c24b8c5fd032e3b62308c95101fa0da41b7818b031a25ac09b83070bfa0f740cb818f01e2096c30885ae92d7254407e818b031a0dbc1b4830112e204da4a8c19103160dd41b48975218e26044b580430132254404d496b92ea431c4bd407b8322062c0c6807b12d6260c553804b141d260e03e808114cd26064ba90c70b22062c0c68597232a14942918f17008225ee5d18979803a2daa4bacbaf060b4654182497384d63a524b8c36f06d20114180496f84d627ea4b6c0010065259e1f88f7e92c7065475c495f86e606441ba818f23451f0e00180328b3717d47af43058b36093418290c88ecb002c070459b92be09340c6818f0b361f0c00c80e1142a11bc132818b031e03c4079829f094e3cfa2cdc95f049a166c2cb849f12ce1d945b9896d170e09341b78373052e06440c78b7504da258c2398f5916f91d965c3824d06de0dcc14b818b031e432407880f30eca0a7c25383a1171225bc5ba826d2212094c5be878f10563c845c189fd074e16d48cc496f9712062c0c6896f08ba118423984ef16fa04dc00d85c3008a00f40d8496f831606343ec87e110561e5c790825717060ba40ec85b7026a00040d74967849a259c135826f173a25b688b90c892cf257c0c8818b031e259c07880f3053e129c12987951d4a117423a8f5917a1259e0c5818f01e2434c07949638316063450b8a4b022a044c753495f8316063c8c5895f049a20d44b18305a4b20c124b1cbcb049a166c1b98191031a0dbc2cb818f17b2126c3e18b81052e3f5c13784790f2a285c4bd875907060e04026839d233e2d7a3e1c59b0b2e126c0c6818f01c2005c3e14835831e06447ac4305860a062c0c6836f06d220d4181804502690c162c8830492bf0934864495d803a2d4203dc191031601ec4b1895d00a2259c042897292bb06440c5818d12be02144ae496383160634027807f009a279203dc963009a01ea4b1c191031a25d4028896292b7198403547658316063c8eb41a78b22062c0c68597034e148c02fc041026d00f601e911700bd01ee0c5818d142201f44f7405f80be069c01e876500f6255e333806a8ecb00f402f81a3034f16441b7859706d21d9202fc05f007a062c0c790c912b6069c442866b12ae03c24adc01d1745255e2de81930b22165c89b88850a46096c07e48858be6425241ac59106de165c1b483030a4603f23f6c191031610ac04d41a78322062c1ba8369043a2dbc020809880f716441b7859706d2255a02fd0c9007a16441b7859706d201ec02f8041034e19ac84a85f50ecb0c1c29480fc834f00f403d805f00820da41b785910b2e149407e8307034719a4035405f80be2daa03dc05f06ea0da430c821d0322062c04c8b6a80d717d484a405f8b22167430c8079085e0dd41b4821d232a432402f806b00f622140d182ff003a2e9c5d484fb1755068e00e8ba7175213f45c6407b8b22165c29282ff0a4501ae2c8859701fa20d4291405f807a06440c781a7034600c201ec191031a0dbc1ba820700be01ac2dd8015007901ae02f837506de081c0c8818d00f61d9401ec06f000a00f403585f50fda16ba442c191031625e44c047ed80d616442cb88850cce14940aa476586ea0dbc004820680f7017c1ba836f040e06440c687ed06ea0dbc2dc8bb3040e07cc1b98191031606341b4818f000200f401d895b17822dac3b280e116f20a7403d47658322063c237876480f709cc23c8a4b00f625ea3b2c0330322063c1ce8b610ec9256e2c8859716ca46542928155003a431c5c947ed801201ba035c5910b2e14a43f6405f86ea0dbc103805f00d6499c1b9819106ea063c019895980620ecc0f849578602483a4a8c425043924560c8818f00651fb607e859b0b22062c1b7859d06d21fb20aac59b0b22062c1b7859d06d203f40aa8300910b166c2c8818b06de16742cb83690cd219ac29180fd0fdb))) (q (q (ReplayFast.packedGroup 6 0x81a2c0c7110bf218e22bccf9d02c110d603e833d0af21604856440d886a10325aec723061a1b547764b5b8ac6021431391c484430d8c1b6822096ab159c217435386a61c725a8d1c10c2d2d261c485a508d50f661eb83d90b4600041c84aaf87523ad4007899189861b0a38ac9910dd1182620e83df07ae26441f983ed0c120e6c1cb8715146713742c8474186861a5a01ec03d0e950d7e3a087330eaa1fdc1af8100945f0b8c1bb4a2d8cba122c23449ab8abe10d439a45df8492177c89f45398cfa1b4229bc5551f4d030e06189ab017e2aba061c0c3017a26ba299c5330a6e28b42978a2e8a6f14c429a8a328a6714dc29c853316912b9622c855123c12aa678a8f10954f150c54dc4490b21156627682e50d9910362ac840c94e7061c26c873494d31a8c7f849e1859a27820b4c4b7139a1dca07fc0ff0dce05a2533c20b1915254615a8950944706c40d7825d14461a5a52dc6650c5529663248f4c88ff11fc2c84839a37a12f420d8467107220d2528c5b12461292e27484430b21291e47389330c4224da521c4c1073528f642887712321289e001803108a200da44cc50900060b8c16c82e51132163c3df80f491330b9416c80f5144e0b9416c8898944f0b9416c84df01e9286e2618590942b22ec0cd88ce9133142450a8590862b030405e889886230c4418b83151551285e07a8a158ae203c24c5ca9b0a6a2a521e2c195032e0b541e24931849214240ca819309c20b842c8864f03e11cde0ca8197244515760b787370e1508d639382350f490a4e2ae85631285033e0cb8193019e0a4a494c0f901e60d0c82e46ab800a065c14d834513150eee261839a87631aac31b4077942a01dc75a8dfe80ef0ec450a89311c2a24a41ce8077100239c41c0837f08ea0f9467a8c31073640e42b38575077634f21d8ca15125214247c383b0942b24a42848a1189ba130c4cfc3ad0b2124c628485ad10ee24c451e8590926312f47c3492b891e0e3a494c3970206007464483c78a120e642598814878b0d3c16043c38476086a03bc0770bde388c1cc84b311b101de03b85ef1c4617c471585090786159c22183b1876216421e1c5090b560e6c2b284dd0b22192c371863680ef0f1403b8e150bde388c2f88e2b0a120f1c46c892912560f0c4988443084e1642494c8d90a1216ac22485910c161c5246cc50907320e5c2b688cb882a16421e3c0030b4e45c449c91b11bfe11cc3798e26878b17bc71185f11c56040c28483c5078e232c46c85910966201447cc01d1911236620a892708920e5a465c5ab084e1c54305892680ef17c403b8e2a919306540cb80f320be03e2460c5ad08d2159423548778b5a12dc1cd856708d91bf622c8bcd08f51be60c981950a12000c002802905c2042c0f8859104821104038448d8186030443b42dd832e064c16e848c822b000c0028919022a035a2e3c5a70892112c2f145499192232c2e388c0855b0ab40bf45098a8a1422285c91f0c4e2382284c50b133e16b400185a7000a16ac0c985490a7e15341c883dd08d6039c37e89f11272142446c83290df200140c988f88a1315240c9850b0b4e000c1c8899f0a9a039c2d6853f08d61bf44f88929113200140f9805100ea3044284850b032e064c5f8826f181d23e668888f9027527c666d8d8f1b4611e466c4695803a32322cac27317ed142e2a28509032e142c37e8ef31bde09cc673450b933e000c2854509933e000c2a285090a17153407345098a121bf44f84509933e151447f85950b2616b400185a7032e1a5423582a70a12142c14d88f7142211e46638cf705da339a508c197141f379470082ed1a611a564cf854511fe1a544fdd1051bee11dc67449f18b5a27c470989fb0a8a11aa4fdc1971bde267c2ca85930a12142c14d8e291a760bb447b49f18a8a267c47f869513df3b2c6fe49e9999609ac6a249e79a0e09ac71a431b83260c6c10349e580060014014806e93c3030479348f9800a065c47c440b88660f0420549dfa472385a4d1cd3309f634d24cfc5450006065c0c983250a9a1bf414c8a510529267600180309333012c02688d4932f000c01a49958da60c0a344c0030d11264e16881008297045c0a5475b8a3e3c6c3ad8f5c82570e6c7c385670b21016e000810501be016c193812a93230014764498d82ea03ca4c5c137063a0c0a4c2cf131cce12f430d89650ace25d47c3850b0b21260e08280f283bf076c0ef8376930315341958160870f0e1c17d839892f711041da838c92f315b41c684410d8525d62348a7308d9121e32e8487054d25c61d9803492d70dac16d8fdc92bb15d4047844702fe0d8c1b28367069a02e479e800b020a257402b82fb01c1257e27d8e7e92bb111c05c8a75020a002c4ae880f02b2037c070849705292576082800b09661644344c3ad0d12291a4acc5fd080d0a9e153846892a7098c12f8a4506320dda307c5a51cce12f41e6403d807a183a4a8c03d21790a9e01e82a681bb00f406e46c3807a1b0a247c03d091d0bee01e82fa908700f44214915807a289a083c03d020d20d601e91d28e7300f439c40b5807a02d2416c03d1f85205601e90fe8fdb00f450d44f7807a13da374c03d0dd1081601e8204892700f424941f9807a07e20fdc03d03f51efe01e917a8f1300f48944767807a443234bc03d223d180e01e86028c37) (ReplayFast.packedGroup 6 0x61c2c18587136626e44dd837b0f590516116855b02961c3442987230f620c3c0a289b482970cd419d8ae8828b156c38681451099038e391814b045a038c5828afd137a2bcc2aa85310872061c19a830f0f5d052e3918a85152a262c4d38aa1067610e40c3853681c70c4c116819b01c62c5459289c5066a15540c38b5c81c71c8c19d80e316762cbc4e585550a6210e40c387ae81c7093c6c28d8b1b1211cc22e884f0cdd030e39180c316362be45a389d316562a2c0c380c1045a066c13a40c38e46156c0618aeb15de29e44db833b061e08b40c38eec8187030c5438a83151227fc54640c3862608b40cd814b01862c6407189d082972c744ea80e3830e18ba061c55b08b236945cd8693161e0cd45ae405593c2015429980e313b6030c18881850fea26c456f814b15851fd6391855b140610e44d687f523ca26ba4f0cabd15662b8c5708ad7158e2b3c56e824f08b20dec717405580aa276e55a8ac915562b2c55f89ff15990156391805513622b645698adf1562061c29a84390aaa3d2c4f040558e46156c501843900aa02ec4ed89ad88721c8c1bd85350f5a26b455d818708f51eb62ad872306761a4c5e98f0480ab1eb4024805494072b4456a8ab715822ab44ffc4590d26093c71c40558ab61c8c21c805513b72ae44d78adb06761a4c0c385311e09015621c80550fd614d480b40e393fe281450180e3141a14cc5048a07067610e402a898f8e46156c3498f048cff0b7c33f829480d30c8c03447fb8cd60ad43fd498989ba137c38c495f84e63f7c0e48b35105125761f5859092ab41a414181af2205253e2b3856b01410d761ae8f369197103c80247fb84be0d761ae83198632291428287fa848709fc1214483896e120c2c847fda1623f7a3fdd18906ed1e6e15b8f1a819b033409f91a102751dd625a8749898a1642358c5a50d621a0412f468988260f6a2c2c399005e06fa2bcc46f08cd125e1c7835b8b4a11a2167caa91f3e0c740b242718be2257a0adc7fb056a0a0c5114159894e3cf2099c3230af204ca0abc427119502d675a8b81072d00b605a802d00a603d2016c0b5005a2ec425384c300a6003c1d4897b01e21ff47ac824702b2001c0ad8087171e452c0bf815703820d945da81f1007e0d6c226907082b705647ac87fd048e05d474b82cf1fc905662d38689155d02d60828159098600b45d88fe5005a2ec41d4800f094e2ddc22b8187030a09c436185bf177e11dc05a4159805a3ad45d84157830a060c27e8989104902d688c80c6805b014c0168f3d16ee11d45d7874d0f721e6a016c7490eea129c0168b7708ea44645d7402d898e2f0c2618b9500a6061c082800b01e202d45dd802d037e1efc5d08497039203944d28287054a2eb2016c053020a03c400584c30966055c0ba802d00661614123808712d6499c0f8402d8016061c0c28189075a00b42c8894f10aa05642a58f4f16b225541f28bb482af014c08280f10016130c2598187030a06244ae83ad005a16444a7815b02b2054c0ab896b06ce2de40f8495d801604140198247072e130c259844712ba0b3c2c885091e0102d6005810507663ffc0198037011e25740f681ef059e05dc05a47498eea2e540298bbf08e6276c25384b3098e11748b587d7073a1d247478baf16ee041400580f1006600dc4c781c303da3ffc0cf808f12ba099492d82ce93b7014c0c38f3d1ff62ddc5dd8b3f038607240df8ba08eeb1dd45bb8baf0e9a1d243dc87d713b629ac5df49db8eea2ddc23a800d0326170411c8ba1003a2da47378f4f16b243d45da47758326003400380530eea3cf408284b3098e03c44c7829105d6037c091805a931f2f0c5dd837908ae061c0c28bbf0d9211cc35b89db131e2ef62a3849a97670a1c8c74baf88ea490a10ac21522b9261e141898697571594294407380e63c1c4c04ba9889a185a5d3c6671d910aa627f85011c05075615481d4974717bc893483582ce129c07c479f80020e2c1e983968ddf12ec319c46d0a7711a41cd8f870ace14ec41a46058b520e6c3598573069218cc37742ef861a093c302879f05dd2e76116831306c12e4e2b384410b212e4627486cc92f716d40078ffb20023adc7ff84db0a8615b44bd85908d2f11cc8b6826d0702430c3dc8797101a094c3488672835f0d0c0d881af05aa1a5a5c6c5fd14552e26261841b07292e1e13791a9208d032e139845d0fae1d2474780cb215603ec0e187fc970b0ff479c4b8386c60db410d43a79fee400c1d38b818ada05b2094c19700323bac073831f02522e921fad1fd20f6159c1fa801512ce16ec1388f7d09c63bdc2c84b7f8d6e42025bec2d305820d8c14a4a75872e0e6c1d28a1a8fc70f9473d416d80320e341c78441091d01661c281051eb205b422680590172123c2618b7e80bb1f8c2a58a751d7e01745be4b7f803204144c1803302fa02cc2474b7d8646058a376c50d0dda1644227863696f3457415d835101e1038608280e501c246245bc4b7b820a002c235846901ca038425c83230a820a5416d87be94bb29740724b7986460a52530ca6107052dd62f88e2896e70db41b8829496df002c08280e101ca0544091829505a603c25b5c3e51f692d9626382bf01ea0f9c3584b61a16219ca5afd06f01c10f362d283cd08d917e61cd8f870b2d153618f854d02c643bc094406b80d6)) (q (ReplayFast.packedGroup 6 0x160a051c0a301f10b3622986368147028c2d685ab01e60b5c14986f1059a03ca16cc943127a11644a342cd873213ac095c50902550a4e0ca8197087505be0ca81971251028e2d68003000a1b4c34586b310660e6c0b788af116e156c3918293115a132c16686eb01ae0cd438588510956159c2848b930b2222a421884470a6a028c42c42cd899622dc2ad85ad0b56065c36986f111620c7c1a183010a5e1164088850323be1fba149c16f116e22bc2ad839b106616b4359868b0a1200142d581970cfa139414986f105b20c7c1a18301093e04dc06880f28527139433e8723032e064c05f88a30a12000c2d380050da61bac2b38b9301ae292c2c888a9071a0cd41868445088e287c38588b310b202ec4258853046e062476287b11eea0b3444480d110f105be1cd8833113216b4359868b0a121b4c0b780f309da0ccc149843f0ace2e4c2c884e90a7224f477881110ab914e607984ed113219f42c38538887f1a2c2d686b3106622641cd816f069603cc27683330526142400285ab032e1b4c37882d9063e0c0408881370aba184a199c34b0a1216b42d581970da610c42c885670de20c7c18080dd108604442ae894b087e21d2149c5ad0d6620cc44c816f0696060c34585ab032e1b4c14986f1063e0c0442181110aba250c4a3894b099614bc3938ae4852716b42378469106605bc07984ed0526060c1cd868b0a121b4c37585671726164422284e90a4a04442ae86071286247c4a5853509960ccc39390b289d306542088413043d05be1cd88330b5a14242d5816f063e1bc42b38a4b073112ae27680f282df0a4c1cd88330b5a1acc3458509000a16ac0cb86d3073213a452588770ace1bc41a18301022204dc079855d128623cc19e816f0eda1fa425584cb0c2724f433e80d1093d181e454892f0abb0a4c1a0855c8c0b291c2ffd0970c4e188c4a545938eae31ea2c3c9830c25160e0cb819314ad14de20c8590822f08b40a34115822a045c08988b08a671c9c3928948890f16e432d8ed688f706d43118c7688770d0c160438986aa02821b0c53d0aca1642188c5670a1a103c2c842ef8032122433582a685cb065c15c866506d218142d740d384ba034c7c6428180163c4213dc27b05020dda171c3f10b763bec4b342bd8b760fc483b85db05790b7e3ac8ea514d50b66331846c859713fc7549174857b3d1485b8443091d09d601f8f3082b7005c0ad416d8836103c00c848f02da180c1c841f7820a25b20e7c0010b7e121a061c693018506ae0e081f08147062439a405580aa064c0cb80a3017f0c9433f40a380aa028c44c80030e7614e482040a380aa064c0ca88990296000c05180bf030b13b40c240bf9132142436785910d461a942bb80f8814701540c981951132052c00180a301f602fc0c2c4e9006d02fe0c280fb0326065444c814b0006073c284859121ce195a05ec0bd017e23fa051c055030a14240d584ed07ce164426280a2839f092c01841ab80aa06140d588990a1216b450b91330d8216420d5c60b030a22642d680030b4e1a9c05186d109ca11a444083910181052e12481f0814716b40c286b30d16226428486c10cfa16442a782bd04ea092c11f80a310c2240447f890710fa237426580e9067e228c8bc8b5b0eda23f43f485670952116448140a384ea08fc124824b044a14242c8854f0c1a00140c980a311b623344798875110e0c4c0cd82cb031203a404c88b7067a45e403e876b16ce1e92051c72304ea092412582250a1216442a7860d0146233c47588bb11d2217c43d831309960b2c0c480e911420d041b087c10955028e391827504960db411285090b22153c306800503260cfc0d580e900a6026405182cb03ee0b64189819b02961ec43c08853039e3b1c1058c6285b3227c8bc885c83ef0b2c39181970ed61dc45058851173a1c2c4ca88d281470924125836d044a22e40fb885b113a1dbc03e87330152028c21d80490096230c8a3888a84eb1bfc1bb41f78496092442d9179113906ae28485910db203ca0c2c899032a065c87d86cf0d8e1b2a0a5c723067e3d520a3c7231dd9051629a84d30fee1f3c3f540e39af235fc2398d74818327ec4f78e1280ab015406086590d3e1a841f380f481870cec38740c18bfe07da02ac60700aa1b2c33b91fe80ab181c35a837106d60b0c17282df05c60b6432b85ff0c16183430c85af035619dc41e86c90b26132426f84e50e02051c1c486d30dc2199c33486e700aa030c07180c115ee29fc57d8aff16162bb45818b09061e0cbc11684390a620dec2a88459179a1eba060c14b028a2c7c5908b29164627240608b2682972a645528a9f151e2a8c4d480c188720dec06086fc828b08b40cd814502962ce45968b43167a2ccc22c837b1b1d052e127832f173236146c582ef04ea11e408880bb017a260451a414593ae27644e789dd049e0dec6c240e3830e27244df89a9139e066c1278b968187030c0718145029606143498b9f17b906160c389a51386271c0cd84591735052e189855b0e46052c116862f030a2c5c5888b13138210e41bd80c108f50616391833521a2282a0a5c72302961c3442888530f62089c0c283110a6214d454e4311952e14bc54941858e461cd44d584391522443c53b414b866a0cec54041458ab61c8c0a5870d10a206140a28a7d14f614c421c8734830b) (ReplayFast.packedGroup 6 0xd2435183010b8e265c1b6836b0355019e0338396840b16440b0c4e101e101ae46e88fd010a228a033c31f0146137402680630a12065c180836506ce160c035816100ce0e1455388770935019e026806300ce03440784161800a018c284800301ce03940b18161005601c20b0c39d000a013405080a3094e16b4032878907fa01fc235853280d7137400280a1094e14242d5816100ce0f8422487891ea6164448a88c100d60b9c03f406b98b628dc655852d195d019e00280a1000601d47b3807f009e2fb2031c04d014614242d680050b56065c035820500c6019c26e84510b2215942b786f1026e0ca476a82e7805603c20a4c8a51216021446f4067809a019c001803706ae0bf4281406780d608140318067016e0d5c1de80ad014614242d584e113ca16442b6856f0292183431d860505ce38621dec0a30a12226426f874921f50d5e0358205016e169c02680a30a1216b42d5860d0bce178c01481ef09be16442b2856f0de21d040784149832a052410f42058146000c10284e109ba00ca17ec2d501e10b9e2e58548829306542d581490e2e183431b4205809a028c2848195000a18341738205062a0bf40a484f90b3e236217ec0a30a1216ac31d85810b3e1bcc3384205814618342d382e70a120ef42cf85e30de60e8444c8a69000600cc03580050ada1644220806f040a20540268509032a087c1ab82fd020a28fa1dec04d032a001404d821f00fe18341de860519090ef630680a30a1215bc2c883bd0c2a11521dec509014615bc2c883bd05cf01340ca819305ce09040f882d5225d0b9e051850905ce286a18ac09b085a14da06dd0d90e1222d434788a480d718543068193009a028c25385ad0006169c00285ab032e1bcc5a8832901b601ac04c836704820c542b685650ade18ec3788605132e0c041ce8137133a2f1c46083910a6601fe03f88ab10d601f44734533997a32848b68cae862b036c0518509062a164427084dd0f850c562d6832900d6090406d82e780060eb401a404d809a0c5406d85ab009a000c28480a30ae20b9c18a8533089a01b42d38616862b013405185710a12154c360831501451b1e281860b0bc51b0628480a30ae20134223869e8a67164427085328d3f12cc2c84553816e1642299c0b9048e1efa1dac19319a6030477988fe81b7064c19480da85cf013404780a305ce0c5626e839685cf013405185710a1202cc2c8404d814603ac02640a5814a424c39f8923127624b43e687ea83a706540cb8be117ca0a945f7412789b6049a026c04d0f85049e23190cf09360fac1c64125832e339a028c4631df9013605185710a1213742c88449089e169c2d586170a12028c2b8804d01d616b4001832900d609043df404d862a028c07585ab000a14242cf857109ba164422483db0b5a000c0378071064e01340928051024e206486786f0809b000c00280a30ae2142426e8591089201c40fe844f00de0c9c024804d0a660c54075869f0862167c36083550dc60ddc17383b502fe01e404e80810c321b1c36581d31292220c499855312591b2e34f887310aa21ac434855389b2154c30346c790de074c4a243b586aa16ac2b8819502ea052431d84c70e410d1e115823710bd01362d580050a12028c2cf857109ba164422483db000601340388899014615c428485ad0b561bcc1028ff114d20d1c0bb84bf20cd013644c8315014603ac2d580050a12167c2b884dd0b2211241ed844f086216b400185a7032a064c36986f30c2e2d4437d8ff114d21b44035863b013a181434585c5076a0d9c112817f024a037c0264315814603ac2b8850909ba1644224844f0006169c2d581970de6185c76987be817b0c5405e88908d471a8c39046c181de028a35ac417072d1a9e48588df0c4e2432051cf870a12028c352ca410b211a8627583988d3f06240c388548aef082c08140bd862a02f443e448d832a065c49f40a38146065c2468347063e05e4180448d8b5a16ac2b585770de10c562468315110117360cb819324b901460928980809f013c02888d4824f065c82a404d809a32ac00e8dd0809b000c002806f0326049c34f85cd07ca01346c98cff1c9209cc43045cd925e24b42af85cc809b064c1f2804d1b2633fc724827311211a7e44b886b009a249a093c19517da007460e41258b5a16ac09381250de11a360ca868c8b9324d42e489328d1b025c10f467f832a065c1a6905c8c8b0d3439b4081832a0d4404045cd8c8a1c1a2e5c5cd1292172c49245cd8b921734491464f8482185a028c04f00a22232027c04f0096193a027c857009e225233bc863049e2192327c86900a32664028885c8c5f000c17080328b330b5416b8a268b0f1664366858685bb06542d5844705ba18ea311c23b0c76184e22086168c0f102c2988ff88bbb106400285ab013a114c31d45878c9e169c1de85e2810308ec10e407f80fe2284040885880ff021403f885e829722640ca81930bba052a2aec00308a6113c01a40a39f0e028a29cc07d0fe50b7611e821a8147028c07c410f821e0b7229ac195000a087410f823d0135140e001819503264872051cfe901460d3c2848195032e0b04079871306690cce1998590893f065c24f8102899700140598098893f499463d443f826e0c0221dc91f0d1a2472178c2f10f490cd608585908667042c079430d85b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x251a08bc8ab116214c420583c102ba1f4a089c18306b20d0419c8937129a251c48684330c0e0b5c26c888680e722a446a892f1186060c1898341022d0196051804f09ba142403185a70b5616442248b30809f012c032864d00e6013c025804d014614242d58205017315b42b7863680e701941b380b90095019602580a30a120194270807306c601442c880b9800600d42ae80b305b901ce051806509c2012c28485ab01720ddc38b81130b2215b4039411380961c5c05640bd8c72111431f40b982120192056c04b00c6169c2d5864b0c2618da053c04d014600140cb8565015901ce0b1806b868a18fa032c04f00d5014618f8162809f028c001879080970144027837106ca012c16b82d506d6028c1d080630a12169c2d5807300ca185c32b85e90b3e3ffa032c195043a01340518509000600140cb80a7014202e481487bf00ca1e24056c43f02c5029e28480030b3e00da039c04f00960b5c16a899c80a3013c2cc804a809f028c025916900c614240ca8197009e0d9c16084c501da12d42c880030b4e16ac32a80670c2e1124019404f8096018c05185090b5a000c2d385ab032e064c08983770686058c378804f00a201cc1cb8441014d01ce3c48b3080a3164417d84e114b9013e08985090b5616b4025837706861bc40b180db01460e84031804d0006169c027898102ca1484028861700e6114c77f80ad085e3ffa028c5a7032a064c3c4860b00ca178c0f88996809f03b41d085090006169c002813500a2013c3c486c680a301440938106809f169c00180ed0a1202f41c8804f0b2212bc1da812480eb158c0b9404f8b4e16ac001800500ea019c02741138096028c02685090b5a065400285ab032e0d8c16084c501da12d425f8591063e0cac37881350a4a044c22684490f85044e1ed859f088e1f0a06dc19703260b4c394406b809a03c2027c04f17e9012e28480a3009601ac2b68063009a08142d385ab014f111430b407f820a0592035c04d0146012c2b6850908820812025c063009a028c28485a7032a00142d5804b043e14d404d834502c60814033c4531751012e031804d000a065c0c980a100ce0444035807f01b6233c45088e711be217c0c183390ac210dc11781710ede1dac39980a70096223c078814f11ba0c4c16287a516e22db41368b6681b701ac0338ebd009a018c36980db05d2001405081490225036e00280a10226051c088813501b6053c07840db91ee23f445180db11a1053e19185cc80ff028c284807f02c60ef206dc561061e1e8203fc04d00ce01ac08882f700fe0d5c06d4149990e0014050849f146e3a3203fc005009a0284035819318c601fc44c806b00ce001402680a100c6051c46788a111ce237c0e988f1142a0c4c2b0872505c21a0c43d41478eae127a06dc04d00c6237447e88a311ea234419c8561044e446c3b7878b041a1b94313890680ff01ac0338111000a01340508063032a160c2ec8247049601fc06d8c87022609b448288fd11ea11ec45e41138326318a06dc8cf1142239c46f88dd117623bc0c183390ac20b1418982350ed605c203fc1970326319424f8a1511b901ae0338005009a028403180a30a1201fc0a480db093e22844738397067206ac2b7816314860c7c0e98147029e160c2ec806b04960b142ff8112829f001402680a1093e028c284807f035615bc479816311420ce4473819706e20b0c44c8f67022623c402484050d1e1e7206dc04d0292019c00280a10006065c0c980db05d2093c09a806b05322dcc19185cd052a053c16d8f2481b701340a4807f00ce018c06d88a111ce238419c82f70336074c0a3811305860b142c1806a828f233c1898147061a01aa0e9c063119e089411682310bb222ec47781ef1dfd066e470804d00fe1b94302824b1ffe3bfa0a3c8cf000a0284001819703260c5c189888f00d60a645b985cd029e3c92089c04d114215840c186d3028e1b9447940db809a052403380630aee0cdc089819b113e089c06d889d036a040a06dc063009a227c03f86d3048e1764161889905c20b6c45a887900d61c940c383130f4a211c06d86e5116d066e2bb804d029201fc0338063010a235c173819b0bb222640e985a7032a23142f281b50b92376a0cdc57700fe06540cb8193048e2dcc462806b036a066c6b842e7809a169c229824b0cae176444c81ef05ce17a2089c385114d019e02680a30a12019c0b1811300fe0ef60d58396870b02144894113800a0134050819718f6019c002804d014214246428385077a228446f824f11ba3154089888f01e20c8c4fb43bd809a028c25380050b56065c0c98c8718c6315413683bd0c4a28dc45588fd09ee0f6c08c8299057a32041f08c7d08e6116a1dec1030326318c7458801036a43121c2c19311c2244c3128c871d1a318a1abc5cd01e1074e01480f083571374228859082c7028c2d685ab0aca4072033c04d00c6028c2d385ab0356019c30b80050142000c0b1807500da01fc0278be282c714240018005032e0c7451f830102c60d94038858308a6164426d881680cf06ac033804d00c6028c0cb858d0ade0c7c180836503a6131436641d38c0a1a9c28485ad0d5e074c51f8105142d074e00280a1000601d4036807f009e074a0d5c067014606ac2b7860b0c0906ae033804d01461424102819703261134224844b0c0a) (ReplayFast.packedGroup 6 0xebe1098a2506ed0e161cb839b09862a6a1b1c01d19390cbe1d7859086270a1c7754241848228ba130c5d7227904c609880e181c20e142dc8261062630e42dc85c5073d0c4e13085b9070a1714070839f0b7616e42e285a5186a0cbc1898b65210e30541ce81c90f760d8c2ca432f8b4a11bc2398799186d09862dd85b9070a03841308c3b065e183c61b432f986a30e416f8c39186a11cc4138fdf04ca09cc5fb845703e909862dc8385065e07241de8385065e0724130860f0b760f44205847305be0f14413800b0b7616e40e58fde87a30f141e8840b85fa305a1e8c47305be1adc413867304e60bf45f943c585fa3082197c2610c1e16ec2dc8385065e0f1461f83d1231a2ff21e8cc3f08e60d8e005810506c609943dd839d07910f161e283d087930f247f743d18b7630921e6c01d17cd0f1616f83c38b4a1dec4088831033e42a40d543bd85fa307a130c60f070a30f46218c45077a09841e282fd18320f0c1e4c3970b4e3c7c0fb808b1e590f1662282fd1fde30641e1cbfb076b11e44af4261988a1adc2d385a5073a175440888130eb21df41c0819f08de09941da854d04c10ef60e482fd18310ed62ea881110261d643be911d033e2fec1328f48874f04143b243a58a26141c23f9112873f0ae41ac43858b6230aa1abcfab219a3c82070c5bb184a0384197c5b9185d0c5e13281f58016063a0e6c00b062d072e132818f86a245c424d8547203d038609885b1185609b407081c30392072c7f5878f0f1a20ac4f58f7308de11cc0e6860f031d07362d28c1908d20c4c2538f211841072e2d88c2b026203840e1826d0b720a7c0df81cb13d611cc0e641cb853e1f5c2d88c2b026203840e481c3037e183c60c81cb14d50386070846f03e9038630785b1026209b44fe85a50b4642542dc824d03ea11cc07081cc83eb04c4136819f09021de2070c47908e62fec00580e0839b0a7c3078c19054a0d64622418f97f606f41ab818e839704c413685b118561ef43ac877d0f2e067c0d081cb1d123fac0e481cd061e0cbc0fa878513422d5c5a987a6826316942d19095181900de08281f7006e091c04381f106ca0b6c09880de86e70034933436381ca037c8b88bbc86bf08244bf4359a26a0f9c8be4357820a02221a8c00b2081022600080370062022411e8f66827717c46134113850e044a034c00105fe3d7483f852100d204ea19cc04509ed0cde16f85a0819300042d385a50506039413080c901bd0c660258588862f169c788431389760f32186c46f20810c2e8c38e9e8603002479542fd856a09da17dc47509fa3aba0adc5a70b4a05ac15c815a82e305c412f42f7899a263a173c5f30b620c2a16ec1df03790b3635b908c84ef14142d2827712a5057605a815c82b71c4426a858902b61aba13cc24306ee09e41559102858b46f41ee83f30b210a562118590852710842c840cb9d6a129c23b80ca84c70e9483a424f854a25ba125c56d0d0e10ba11dc4c71d6908e600e8dac81fb0a9407e40dd81ba00c211ac99b105108c627e90ea845f40dc6fd422d8b7a35d2113cb4120ad089615281c901f9086e1f08a54841b007464f42058a0e16420f7c6f30181074e025865b031506ae35b90911e41066e2639089130604140c3c575055905c618c826282c7007463e41618126413a0aec00f1d6a0ea4343899082b71a04248405d8b8601720a7c18706bd03fe29f80fe829316cc35f41478bfa1822094c477170d049e2f891f8824b17cc1e44117801a19ea05ac3a90169044e24c812880c7170c0314075868201d206dc5b5074d02f627291f0815b010c1b940a38ace0f42039c00d047101c633186ee805b00b45dc406b8cb61bd2031c39f07fa080c0a184030bbe3b840314065a2c206f2031c01b1f0a3df202ac2b501e901460ad85a5130d013e7a78007006600fc838404d86a20d2c078404b8de6012c051804d009e137c5b1404f809e018c056404f809a1314051404d80a2018c195804f0096186402680a3032a16ac0cb81930da601cc032811700d6153c2b68565017218fc12483450436192430581f100aa0c02032c0db0145018e027804b009a1c441e2912f0146012c388804f078a15bc0288063009a05842848003000a16ac2c8858700ca19441b6823b048e18ec2cf84410a0601c403f407391323fc2028c04f0096013403980510e220f140784051809a013c03982fd0096028c026804f022601cc028806b09be03c45b1829280d7142400285ab0b22029c05e819500d5029e20c82cd062901ce089804f009601340518509032a00142d584e100e600a418a8051126218e4035c3450785014605185ab0ada014403580a680e7013c0258063009a028c284856f0e2e1c4403985908227028c089811701b71374270804d009e012c06d80f1032a064c16a898903e1045e0b180ad8a1202b42c84113809a058c027804b00c6028c28487170e221cdc039820481b7091c3e140738b4e16ac03986510c4501ce39b912f00cb06540c9858703e1013e0cb8193009e1ca402780db009a3dda02ac0790222044c454892f147a4362027c04b0c32018c02680a30a1206542d581970da6013c2cf80650b1e153c2b2856f02c6014405c863f068a08fc52c860b06ee0c0410d80550586044403c811300e623ea089c117022605c43b787710faa214438689370816)) (q (ReplayFast.packedGroup 6 0x1dac03a41158b4e16ac0c98114813b013428480050412027407780a10b3e0f1a04ec209009a012c0cb829b013a21fc27080eb02f7142400280a1099615b42c8409d8096065c14d890904120134051850901f603c450b817b23b612cc2c8809d030e14a4152891900ee12fc1b0407780ee382a0c3c04b032e0a6c48f8209009a14240ca809d0a522464693850b0c42244c222891a813b00142d5847b0826113404e40858146012c69a82ed1c2d0136042804d0a120744105818701e5082e2b6869e83a302143c1804c810b02149088102822b01245a840858146013402581970536040c04281150ac20aa448c82ed023300746454115810a028c0268509022a04640e882ed066a012c645804d032a15d4210821f07ba15dc24f88a083a3013404281150232040c0258197053614240ca891903a21644210821f11c2082c27f8a671c49082e0ca820b1c21074627086a08233159c0e841158096142400285ab0b1e149c8de4085809a012c28485ad09ce0eec2c88085081e14a2042c04d0a1216b427383bb0b22012c0cb829b000a16ac8de846b010a045423184151f0a23dc45181191205118e051804b032e0a6c0c991b51b0635dc2808918882b16b423580a30096065c14d826b04da10541768919112614040688cea882b012c67b848b1c510eee2d6912c809b0eec0268509072e1af44cf41d1809614242d6852709ce164205ec04b032e0a6c48c80a30b5a0654763868b054a1a3c691891d017a11aa042c5ad01d611b2026c04b032e0a6c00180050b5607440428463009a18fc20a891301ae142c1d889191c4a381c2808d388763012c284856b0a5101360ca85ab043e01341d8441588c607442d584150c7e0f72231c04b22ae03cc87980f0882b028c0258103095e0bb47068c8b14ce118a042c1d10146012c2d5816701e603c41ef90f3082a18fc04283dd093e0bb4257cd3318aa15dc231449f8206012c69f8a67023223b2231c40511cd10560ca85ab043e2e0c73088430c6d021602581970536244c2d588e10c7e142c0428c8487bf012c2848baa87bb028c0258d3905da38921b0c04b0552268c69f42a98552012c4ef41d18096142400285ab07be07442938a5f139907462d5800507be0f6c28480030a2607442c885d10fc907462d5800507be144c2a140a38096142400285ab082a15240e8820906c2127c05183db0c7618fc22585690b22150c29340a383a20d8424f8549082a012c28480050ace028c293854307b90d8620a85ab080d0a9e002894e83a30a9c00284150b5607441ed83610a920a9c284804b0aca12bc29341d18096065c14d81d10a920a9c28485650a4e23842ae8414854f012c0cb829b03a223842a484150a1216b41cd856709d2149c51c859083a307441cd81d1009615242b385ad0a1214ec29341d18a92105429b804b0a1216b400185a7032e15942938463054e0f140e880a30b3e15342aec4e90ab907460258549082a14242b2852703a2157625785908a9b2394474837b11c5152620a85370096065c14d85490a99154e27680f08a9b16ac00283df009614242d68195080e208420d8399093e087c52588ed11c242d436a871b11e5152620a80050b5646f429b804b032e0a6c2848195080e1ba43ba8548882b14dc0258197053616b42ae8561082a25d42d6846b09b6012c2848195240a20540ab8549a3da127c10f88f311da1b5447044158aba15842a98537032e14240ca85490b02167c2a686b5082a15f22a6c1970a6e154c2a4855d0ac214242c0859f1242012c14d89190afe10042a680030b4e1b0c2c883c509b624e41bd8e748b0315fc2848f870d4915fe2ae85610aa614dc0cb85ad032a15b423685490852109c2bec49f043e23b22b0c04b0a12159c294455d8a120e5c508839a8aa7065c6f3454d832e17c46f3454989f614046a145438b5a139c257853d855a03ca29bc04b032e37ca22ac19508a90d161a2821c8a6711cc5b0452d8d5a40cc359441186562e92149c5fb07ae1044149425b888a113c12d452585da0952290c5bb09f317dc190429588260a521adc4bd003212241ad839089ef46e412d420b9b62082c640445388a60272272c66b0c650f762fd83db07ba104410244d580962e9a24bc0190912125a262c53d0a86119a25bc48908cd120e23684670cba28821ecc3d9096e12b4248840f0726120c1028b4887b3401425b84ad0922120c10283d8823f005479540e7823e039a25dc3b70b2112d6025900889230fbc4ae43f38392093a1f6c04506c217dc022882d07b50d862fb83f307da0d8448a44818b62194c7f941078bee0dd41f888cb020e15fc1eb80010726259a23fc5650ada0f5a23dc0430d11116e1fb83b7001e3dfa22ac65d031500867888041004111461ce8b7e825f012c2dd8ed681a705d407880411f3e04d412e80d306464602019c25d032e002c0828f1f1e3a04bc0438032865f3e1c1978398883b0ea42be4147883a051c1cb882109ba17ec1eb844989860f4221fc01d1b61106665a801d1bb1097e14e825e828f051c3748045103620842b2853f0a4d102e0df802f01e10816289820487a30fcc1f68590878b3b8c69843bd905620247d14147877a169420e8397104213740a385190a1a267a1dec41d072e208426e85fb0e2a0ef41eb83f307090ef620e8397104213742fd85190dd9) (ReplayFast.packedGroup 6 0xc2238035088211142d380050b56064c03786170652046a046c029000a05e42b38136810b1104222804d0096169c2d5867d06410206014804b032e05e44f18076809b486404280290a1201340bc8591088e1f0c4cb82e10b4e02142848029009a05e42c884450bc6111c2208997032a064c0f885a70b56193a026c0850a12023402680770b22111c0408996811b021401485090006169c002808d00ee04d42c88445088e178c01a80850a1206540c981f10a060db437c807e811b021402585090b4e06540cb8193011a15b42c88445088e178c4cb81f106ce0db4181408f86360d9c181408d8096065c07c8343063e0c0a042c0290a1216b42cf84432432165c2c886ad02f205bc03b4081888e18ba03bc029000a159c2ba813c80eb12b440a404d8096065c1b2836b060500a603a804d0052025c28480770b3e03cc275881480ef01341e38029872e0204081802903923ffc03b4029810a0134002802902fa3e42014c0850052163428483848053230c00285ab07b62314042858d0052028c025808d05da023a046c08d1a65023e706808d8782231c1ef812a810b14241cb9219133d020601480a30096064c8da8d0c80ef00a4051804b1a6e0bb470f40758052013400285ab00ee0204050863b00ea0f7404d860481030134214804b0102023c284852711da00a4040808f010a0134284881522e223a422c84b311d50206026842b0052023c0428081009614242d683dd0c421874046809d0a4e0e642218a4b0b2242d427180e905b10276047804d054e15cc2118361128d02362538029010a01342d585a11d4a1184203836081030204046808f809a012c28485ad0b56101c40a84ad12e902360408077009a16ac203856106c22512040c0770052013400285ab014218ec499807507ba026c2ff407780ee02741cd4077811e0134215804d011a020403b809d0a1216440858509009616b485a80f5091a0dc419791b8813b0134284808d01021a7a047c04d011a020400280a1011e14242c884dd078d023e28483328103013400280750852028203bc04d010205f40a5804d011a14240018076811b001422284528103013428480050142205426f84aa80ef06142c84029805201dc8c9804c805301dc02680a30096065c14d85090b5a16ac0c9802907d2247c04088e12242177431f833f0b22109404784c90ac2219448c81890452023448480ef091a245c4ba82c311320b4c688891d087602a447b408d8096065c14d802907d2247c03b85ab010218fc02684250ac224642aa88e1011e219411481890a1244842ee859109920cfc31c87230c32028c0ca819302060a9415081b51d8e22fc42688530296092439887b1123a1aec35c85c504d207c416d88f68103012c0cb829b0052013404b8913011a219421b807900060014040867f091a191408e8899117e247411988488103012c0cb829b0052013404b891307d2247c03b861900f214244848081013a1644878890f0966245c0619079081902760258197053600a41f4891f0676013404b8913011a219421b81890abe01dc2d586370e46186403c8005089e112c48783db12220ec448c85310c0e0bdc26b891701d621fa040c02900eb05f402640298096065c14d8075123e00a41a9856f119100a60258197053601d448f80050006035c03b804d0a122384050809909961094216862d0b2e15848a8891b0992246411585570096065c14d890911c20cf403b8619009a01e40518003000a05cc3b6876f0eaa1e2c10782a1036a22fc0148101023901d6002804d00ea028403b842b009901d6002804b032e0a6c00180d7009a01e40ca8081013a242403a876d0eaa0d2c46482c101da226408e891d09b2264a04ec0050096065c14d800301ae0d042b1870300ee186402680790a1216ac349868f00ea245c48e877109be2264428817b062a029c04885910aca46b405e4081800a012c0cb829b0006035c1a0856300ee18640268079238901de04080770735026e02580050e3e27e41c440778102013402585090b5a026c03b90b50d6618d42b9913106aa132c2a9859080ef012c0cb829b0102245c04d890901d2247c34980b3013a0134284810f052a01da087c08109da03d2074c5730e3502ce025832d067644c448f409d8096065c14d809b123a027443f8081122e242434882c9099e0134051850901f2025c04788e110ca06240598077045202a414a810f11ed02ce0c98d8081531c9413682671e110276040828c81370134001809b011e0d34074809d0e6e00c204ec04b032e0a6c04089170006001404d80e9023a1344026809711c20d34898891f067e156c0478865045215d403c85090b5a1a2c85a8a4b121e10f4054873d029e211c3f3870b0952115c27985271231026e04080f30216013428488148103012c0cb829b010215bc48f804d00f20014001857101ae01d43b787d50ada244c04d861f1236159448c854f0c16244421983c10811026e02581970536027447080810ada15c429a834b12120d942b7891f000a000c06b83410aca16342d58509122a153c0268079017a21443b880748103013428484b30b2202cc02581970536045404e88e1009a142400180050136020407587be822b142425985910096065c14d809d11c227e448f804d00f2000c0028447088a110434688651236035c08a8f410e7a))) (q (q (ReplayFast.packedGroup 6 0x30e1ce80c2814b02943b440c381ae030a0cbc5f1032d08de2df81ae8467000c2dd862a816702cc111c5bb035f003c75a83a912f20e5a0ceca5120361c62059c0b31a6105ce1328350816702cc69981af033a000c6b284fb0be234ac74885a10fba39e48d786c5199a301c0088e6d02e5067605981af1a6606743bf8d2c83e709c42008e65211d02e652c852b073602e41a9419d844602cc0d78d33046634fc2f884fb0b4239e43628e910fba46bc40087f91ce23a3c114839d06fe0f8469b81c91d3606742e9826503e6190411b85b9028a16a430b422984520e6211bc0bf0f663014665846f0f5503ae00180ea8317000c32f818a846734cc69f822b8be2089674887dd044908a6253908e844b27cc8474223816606bc22b8d331a1634440018d1b0be23a442d087dd1cf246bc3628cc517fe00447369124841f17c475941af816606bc68c8d591a6635942f88d2b14ca356c10781c910161df474d8e9f04da333425e8a2d1ac1083e0478d4684170f9479a41fd87ca2b9a0d7c0b31a6607f468e81af1a1a34d414f81891a6e07244018809105606140d5865d1a7506be6868d371a6a34fc917877d1d36099479b8183035d07f605981fc8413299469a41fd9a3a34cc0c485a114ca007462c8a7107ca300c0cac0031cdd06262f88d3e830b023469a41838cba0232059cd311a7a061405981891a1a34cc0c98d1d030634dc3348003039234ec0ca80bf04e60e7466380d71e3d06162fa81fd1a6a000c0c241fd8cce34d203ac075073105ee001817a835f06bc69d419784da47ea0c4c0b30312065c69e41eb839204f20cbc1971a390746239826d236629b441341979a6234cc6868197035e06d60c98d3a832f19a48818265032b000c69b8e9b0ef21df44069107236634e40c58d3a831306246ac818f8cce02320c4c0b3000617d40c781891a49063e0c9818f0bea06540cb81af9a5e089469b4197811e34d20cac0030312355a0c9c003090d063e00185f51a26062633381858c1e16ba059c0b31a7905ce00e8c5c816705cc0a58d33016606146a78d0f1a42353400185b1226e3504152881d0f1e20ac7fd83b3094e416c38c4185829605cc68681851a39061e4f98a3a830b000c1848669030734ec8f781828167000c2f780b31a9e343c6908e910f2620746a0817b8cd20c22059c003061219a42f7817b1d221e4c0c28d1f1a5209b40598fea830b17bc74887930cd2060e69d881d1a5d05ee19b8d1682e7186c69a416f88ee09bc914416588ae16ec0ae4161800609dc76840a588de02920a7c0f1229603d2031c0630be63e920a5c0032429052633282b702e1051640588010f661df43fc846f23d6067a09ec47304da29b444d413788de0d4208ec1e3023904b677582e90db504ae0de81bf04120a7c1118fc10d3504761d98a508237070c0de81bf04120a7c314411584ca3f72087c00f07520e6434384c10d85040e263839f05c9016600185c31d6e3d6c02c8f1e819f0ea4067407d800601f478f4101801a07ac7ff923b206a25c4045806c81af07dc06b8fee81df0034141818e81d73c7c067c1f71fde033c06bc24705aa07c2067c0031e3e002c061cf3d1e3a130c01b40bfa116459c82540bd801a00f2059d09f0d2214ca055c0031ec502a6142874b06620d0c37580878dfe0c1a042c0170506021202bc0030016260c0828f1f1e7a0d340188b7d0582021c06f837100ae3c92053c56b130502961329040814712245bd40a1a09646ec0cf409d88de3f8204dc65d0a761dca03ac075072d023e335808d897a18ca042cf37035e0cc2040cfed0ab217a203fc46f09de001203ec4c72112066c049898280ef3cf44c1834d02c20e6a037c2892281014e0e18b7e809b16440ab89688097000c1804035877212ea014c0030b35001625e84668007000c1d680348007000c1cd8509000a138450d4005800600a400280ef073500a600280290a1205e434f80f4800b00a40258005032e014c09b813d063a0132029c50901e600d42b28a32809b0c0c1a180f0806b0e5c001c053006a0134284800300de15b426f850f0b2101be1cc8053809a14242cf8077149500d602684ed0052012c28480030b4e00142d5819700a615b40758591088a1104223803500de04d430b831f011d00d6284804d09da014c2b68591088211142d385ab006a0c9c30b4035809a2264067850900fe16ac2d38509009a13b4029856d0b2211142208617010a03ac0408447086203b40018979113206540cb8193009207f401a81f10b8a01f4433886d10d2218433b837b1bc901f6025818900fa18d404682370c8e3da4055408d9276252c49188b3125a1c8c2b1814480fb029404e88b300fa23ba040c509009a13b4029856d0b22111c2208445086203ac2d3800312f22264014804b032e0c7409683030d560cb41a49087097a43ec2e28105158a0594024809d1276252c4918945116623bc43884d30a5e1c8c2aa81830a71014e02684ed0a12014c2c8807780ee020418e808c80a7026c0018447006a169c220838d088a163c2188105009a13b40148111009614242d685ab032e064c30b808506563f3405f84690e02090402486f902920cb40bb85c5119203e41a78053013a25044a58923116623bc43884cd0e46156c03e84350fe502761a38647103e1d143e880ab10ce21b43f588688137) (ReplayFast.packedGroup 6 0x20244158c8903a606ac6434391831a02040148f5d04ca28dc5268c82871b05ec91b4081831e02021c4cc7b190631241f98c88870b33ac4b98c2686f7129c4c1436783e23c921b1c36d16e63f72119c6671cce12f4082821b0a2a0ab210dc4bd1305056e2f790dc82070a7c41a4081810248b205bc0091ffe3fec4b8856d016e10ba070ce0f039219a40d981d30466384c0ad8e1501d607d41ce833e81873adc0708f5a8103020400e821b062a481c0618c7d190631ec3798c871f8a11cc13689ec818731f427e81b31906072417286f3190e040c11380c318910c560c6830f803a31fa10dc5b10bea05ec25a831512f60c3c63e91ef190d02061118080821f19a409740e188de086a05ac0b5021d0206070836301c20f34070818d0222007464d84fd0102327c0e486f31946089c1b38c4a810317d40bd85b1096a323418a8ca304da329483180fd1896070c04040e181c204440c68367808e0b52070c18d003a03846278beb19522bd40c98cb081c300740c680e106f62f945f48bdf04d613f48d787d70fc23a3c3cb836686f700741bd801d191e313413584751d2a1d343a787790f2a0d9e7c9819e81c306341b38be917be13f423a80e10606487c5f6436786ce0dee27e83e5233613f475886f318a10dc6139906286cf063463f436588ea11cc68343619a0e279c74a41a78486069a1aec1471a7101a6022806886ab41fc1aa8ebc86b301140f5435588361244301896080d301a40034353828e35f21a7c6f313e106364ac818c869b11d474a415b82b60c621a4c6f301c506360c6922481cf11bc22c80e6868f1bcc617434183ee0b5219fc26501410cf6005833c861f322463d881d190d042e259810b0a7906364ac830f03660cfc2e281c9003a063463e83330752321c07580cb189106362e289590326321c16f813d18f606341e1810319110cfe4ac85fd003a320c25a897b0766421c6438c7d19120b7c3ca881d02f631ea061c00b1912321c06180be867b090c1439172853b1bcc14e430f831e256491642f180860b52123c46f048d0ae68038768850b130c1ca422988ea082a107c39d01d5082618782f083d7003c0034171856a05c20c4c2fd035d00a611182091a1a34c40f582b9005234cc1148189067a34fc19f820f042e09c4200839b09861c740bf8f790dfe0eba114c1eb057200a46998341031234fc142818b031213ec2d087591d4a08a48d7839d211633cc08282b5029e3ec21a0c189043234fc69e8d3909f604ac395880103860ba4747819f04ca121219fcd390312168453883e51cf234bc8ec8a6d04ca09ac237833f09f62e8c62a433f98121eac667433d831216847528a7107ca29b423a81f318120044667433584fe0972142c8011d1e0ad47d881bf20ca070c5228284857307ac014925902c234bc8848d3a841f168416f85a114e20f946a28c0514da476423782650f5627a2040c3b3010107ae0f5820981ee00a20f5c1eb1a6905862fa82b502c107ae0c78209005234cc6b285f11a320ae46a391d904da09ac6b08ccd03d61d0a104c18f041200a46998d0d041e35446a585f1066a350404684bd1e2619742008d4f1cfe1adc13684ef0af22d8219ac4e506ba129c14f869b1f5e353422a8d4e841f00a40c78d331a1a0ae40c4880b0efa16843ac808d097a3db432e839d1a76083c88e8d39198e086410b90e502fe260a172c009000d0ae63fd802884a31dec3ca8251033d0a160cf826784ca097211dc1e324ad083e69f8d3b1a5e04ac1368a5283d714fc8b7419b856a2862014c0291a39044e24c8113030b0ff47a340b3863a4842014c029047602ca0acc26702050516330812e805302cc6998029030a0ae419a81450336343c6a88d4b1a82353c2f881c91d8609b40ac419b9a66083c1728d491aba07ac6b1414580520cd415c80b31a6619640a28d0f1aa2352c6a085f10392200476187f91992066c8438285073a2f6a0a2c0b3030a00a415c8d331a1a0b946998d5d03921964843839d0b720b646a98144867720047478b8b02d50cd605982b9066a040a107c4571a66346c688820f1a2d0cd613380b282b316847458cc91d4a0a7c0ac908e85cb1e8c13842b9894602ca157c26d08e63a9a142d089098e42d213bc6650572131c843897d05c906160598d350cc60612014c0291a61066e8c9819a84cf131c15c86b105c900a613380b304ee00a414242618bde34e208fc4c7210e0d6423e82af04c100a601481031a7634dc0f58d2e8023004418e40038006047a010c00300410cce0018b8c8663000c795404f8006013a197c0031d4104ce00181328503000c14042cf80060b3a196c0031ec90cae0018a5a81ff000c07f432780062aa218fc0031e510c760018e6c8637000c7a7431580063b72184c00314c50c0e00191368603000c8cb42f780062bc216cc0030c550b560018f1e8593000c7af42c38006404a15bc0031f390aa60018308804f000c01342a780063c4206ac00301a90a860018a2a852b000c33c428d80063dba003c003000d0a2600185ae836b11cc0da42859a1e34cc142801d18a629b426388051a290a1623986f31a2d09de059826704ee344c0018d55039219842fa80290b5e355c0818d4304da27f414f835884ef02cc330808c84cf099c0594269898e421c2eb847c84cf000c31842479d020e42120c4b908cd)) (q (ReplayFast.packedGroup 6 0x6cc0c98e13041e2dfa067c0b10bde00b401880811c1e199c25e8e6708d213bc237824320461a746fc40b1805a0634701808f1bcd02ae27e803b848e3a8a016c081005a07ac01d8195015600c41d48fb9019e03f40588c2d0bde071207ec18d010200b40f58041005200c40d980fd0295033e0d980ce81fb13f40d340ab807600b405581c9006206340f581b30752033c8438ceb049e382a055c081006200b40c68e0503d6010401481b30156033c67740ab89fa069c12140758bde201470c402d80ea00b46128195010101d603a81c9005a00ec040830b0156004405840ab80760724040830b17ea00c40d982d501d601041ce807d186202fc1a34075810200c4121802d807600b403a81c9010202ac1508dfb232637fc07e8208854300ec01685ef034209b4104c6f31bf902ae040802d031a0f940558fb9100a10ac1ce84a706fe1ee43ee8825038f008401440ab807600b403a81c907ca2d2c040818d015633c400582a7005213f408ac6f3028902ae1f28457010206342f783051e6a00a402082d503dd01d604080311bf20f9403a8e1923263ee470e839d0d2e064c70d4075806202040c685ef060a0714014828119dd00b603a81c9009200ec1268457031a1b4c6fa80ab005a33ac0f78e9f23560e12055c18d039200c404081b301d60b541ce804100fa382c05f811480eb00c40c68e04807702ac01d8031010206346f38deb0392071c03a88011d1e42ac16740758bd648cc40282a1094e01d46f741c7831a379c04080310366052a0d3c37107523ee400783a91efe0f84182815b8de638820a5c1eb0752003c02080cf1f7200a46788305021f0f847bf40ab821e00ee055803b1bca02ec22b8031010206346fa8df9034e07240a581ef03a6071c75140ab81020634055815b0411094e1538025131908266f390872112464c1ce840124661f8c10440ab807600c4040818d015611d46f38df11bd6257c6f781d32466082c10441a789de13f48218028815711d40188081034e02ac121819508ea30c44af83468487065461540ab88ea02ec040818d00920f9475784fd0155069e018818d1c1638144af81158326382201dc03b022a056c6f24115807637946748031010206cc6fc8dff039237e400882430016041407582a7034e3f741ce833f1bf900ee01d825319ce045404042538076056e0188158807700ec040815b04a608241298081031a0b94140802885cb0f9427e8eb1059f1bcc6f7425381020a041294279a07200a2129c253006202040d98011186230ac075833d03920e7405f8c2e84a7020414083e5031a00a427e8eaf08de01240c0c00b08223ea20adc03b19ce056c058808082b702040c6804902b602ae055802882b70f9422b84fd03de3aba01dc18d007637d208ac28100f900ee040818d007600a4020811505aa060208ac04100920b540ad403b81020634675811505aa00ec613411582220124018818d1bce094c3ac811484a70124018818d03660cf4075839d2116382208ac77b05aa379c702800104863a6c0828114838f17bc6fd407584e6071c805403180ea0204140808100ea00c4830851f032a0c9c2a382ce806300c403a8081036f01040f5402182ea00820adc0ab19f100c60188081050201d2018c1b7010200c40f68df7009240f47ff840102b500c60db8031010201d412980b104f20822151c195184909e60e285ef056e40f4616425384a6379481e8fff07663fec6fd8401094e17bc7318175210e13bc78c90251bfd094e1f2825308ea0e0c3db87bd0f8a1e5c13c826b1f262d2a13cd03d1ffe48cc7b54253a07a3ffc6788401213506de0188075031a1b4c088802c83030b945fc402d805a37d46f38e03176e06046754031810200c40db41ed832a30a20dbc08100ea0adc05540b1832a2fd2055c2ff1eba01040ba918306463c5a03ac97b015602040588fff076637dc20b80750a8a1842058c0b10c363ffc2008081032a40f4055815ba44e426461440b18156063430d8e02815725ec058818d0052020481e80ab045e13f40ad81459c42065475883e5185902ae32d90dd0bd602aa058c18d1bea02040c68195184e05140c68029010207b47ff83b3036e02c416a41b7849a0d9453690c30f2a1d441b0813d036e3faa0f6c1ed0cb602ac2f581c519d507b616a8fff076602c604581f68063002c33481051f1609e40f680b10061052e67482271bf905160c68029010205140bd814a83570f94758414b835613f40a58def1d620f94104c1951845071e3eb87ff208906ae4bd8de4828b05ec6f34081803a02040d58145191106ae0d581c7003a0204345824d1906072407e8389083a321a0e3c97b0101068640581a11d1507161358ec3036e3a2a040c01d062a071463e818d010200a40e390511901071e0c6808100520adc0d5824d03662f8c64183e503922d2c62480eb073a0dfc3de87590efa421474d8c8503a6164a0e2c01d18fa071430d8c80838b06ac0c6808100520adc8f38391189106863be81b7033d0606135847503021dec3ca8e9f0342071c0e2820883031d647528383070211740c0845e8413094c12a82a3041106062a88531099a10e40c0439185aa3ffc1d9838d83ee3cb47f741ab835648da1b4c47521e906ae0c6808100520bfc1b4838d003a063404080291e360a7c7ae826507223b940e4819f0eee) (ReplayFast.packedGroup 6 0x16a425e8399073a43940c18f130c1e01c402981471c163824702826d0142070c9309219009a06f4262814d16a10356068814700a600a406a82ed01fe12f41cc8183073a01c417a801d1ba63a243ca8759223a015c67040ff81a2051c01480d505da051c0298df5097a3c4c1cc818302fe0e74704826d04a21d6410d911d19d503560688053028e063c70640d181a203fc00084bd01a903fe00084bd011a3e1c7b68f130b52106c123851d0642081206ac08d1f0e3c4c07f842f000a15d406a848281ff11941cd8f8716a9034607f80d118f50e2600e8d6881a303fc0688371803a36aa07fc0d101fe0956631801d1acd03fe06880ff190a00746da40ff81a203fc0c78255191617b418f807118e231548df8c8884ab034407f837100e2001c2f6880b003a1e5c92f82ed04aa09ac02b8cdc86e303440c78365803a36ea1b0cb910bc9034607f818f000e12f43078f6d1e26060c7fd83d307aa034427c800482671d64099432384d6338217ac01d1b8106a600e8dae81ff063c02984bd07320e6c7c3839d16aa119c2378df507021d6470390a31c1902ee3078073097a086c1b08f3c80af12f410d8f3d145a06a402b405380e202ec0298365204602f41b840bb8466060c811832301fe049404d81b3077e0e246508ca7194a32346518705054a0b3464f80bb1e260bd462b4389864603fc092807e85eb10043e440ff80e2408c19180530b7a135416c865d0be60efc3c384bd1e260e6407f8401073a014c2de8323100201fc73f8e870ff232946518c9f09de0f8435b82f4870b139c25242338cce12f473390530a2a14f427382330de6408c5004233897a414c11943718cd612f48898a0109c63db21b2c60f01090d862f0893e80a7063c029433f8be2380219ec5f11c3d014e0478052865317bc2f88e2485cf17c46c141978be238aa029c18300a504961df833c81eb17bc2f88da880a701c4092809b00a60c8c64b8c931932319464a81c90be242bc5bf4053824a026c0d984bd2046007407a8c6d18d231ac63782a50be243540298c4681eb026c7b6839d032e072407a826d033e1ddc74788091002412c2f88cc281eb328c07a8cc0832f026c65c8cbb032e32da092c09b03660efc25e8f131fee100407f80bb0052049471e8e7f00fe1404718412581363c4c1df84bd1f0e10bc2ba8ebb053e007419e8e8300fe0bb465340ff9e26259425e8157098a0b9c092832901fe001219ec5f1197d0c8e00e809a84270ddc10982dc8137023c04d417f9f9e15d410b817e864313ac29e431587ca43da182c26d0ff9026e0c7809a85cb39ac7cd86b70e0a190c08d84a720b2412a04dc09b04d201fc8118de484d317c46f9409b813609a416282e520463802172c5f10306408c6ba91e91bf909a604d82c504d10b3e2de807284d3060c07a82690eb201fc2f78e291c4a3db47899219084e0e74026837f223a0e041f28cf708de30cc0828a4e858b183c03942698f2a1dec6c189f51c51026e038818f01362994167818304d20b9416286b701d63c4c2008f6d073a02342d4860f100639fc743880909de0f8417ac5cf000a190419042e59b960b6e2e181ae85af439429e42cf9bba17c400680070306408c6e284bd1eda3c4c1ce84011cf60f9460d883b0806050c03b829785b60c9414b42a183a6371a04dc18f00e2026c6f180f52046372a07ac5f100fd026e134809b0be2408c6e6409b8136202c3cb826914ca060c16b82cf05420b1414c86b701e90b5e8118d6a859f408c6de40f5897a09b47f5829f1d7603d41f483e7161a1a4c58342c5a0463722150c60f097a0a8400c8497096e16741cd42a180a63722134c07f01d717c46dd405381d6015c1ce805280ff168473c8759097a0e64789839d08020e0403f83ce834f0f940d34101801a0404003410b8b1a042a08fc269023d0a261d58480850b0fc4290425384e63dca127c2e112d5091e41c8f12816302c4364420fa27e13da0f0c5f705890536222814c838f1c9453941a78be241320a5c199005904e622182f48137408c04d413384da268204dca65011e12f41cd8399013610041ce8db31c3e37e470d85f10fc630ac6f58d7b077e09b4930802905da3e5c73c825081fb17c42f78de081a3177c03240bb930a198c25e8f871e263fdc5aa842f000a05e42418ebb01e60b5c06882c1068604e2058c6cd204e0782040c02d1af101d6200839d0fc500c620b9004805b00c40c680b11c0a02c401680310102383c33382432046399c25e8df909de01d491e40b1831e0724058802d01760a944fe826d029502ee0168081031a38540708029022202ec016807d19d903862638253210d02ee0c780bb005a063470140bb831e02c41f9802d0102063405d8029008238548c99089210e07b40f5922708020e743f18df68177072474f877b0e9e0fcc13580bb1c2a07b48438e95075207ba067c5eb051102c60c7802d1bd2020406780b1005a06347088fb90856071c0408fb9005a00c4070802d010207b41d481a71bed033e0c680cf005241440c680cf005202c40168de90102010401680311eba0bfc70781751f3e03f409a85110265033e0c780cf016200b46f48081005a00c40ac8e1501fa33b40f681a71bee0ea42dd845b001e0e3c237895f1c26124c2148284834f33b457a814b8de6384a07ec02d0062056470a81c90bde)))) (q (q (q (ReplayFast.packedGroup 6 0x27e04184fd004a027c81c85ef022a0ca2016c08309fa00940168fb9100a08641ce84a7104a1f5c73880d5032a40e484e837f07ca0d1c09d40d5a0720cfc11d8dac805b020c012809f01aa40e42f783291afa00b46da40d589fa40e42f7832924b2051204fc22f01070094002809f0202020c2158fb9100a17cc1ce84a700ae03548fb81ed1c1e256c0e983e51c2a384c09c837e81ab3ee41ce800502fe07b204fc025000a020c7dc8219073a37dc06a8005013e35e206ad1f7010236c204fc005011e052c04f8e7d0a02385a041c0250106015a04fc00503d902267fd83b31ffe022450c4083800a489c002831503d900ae076839a804b0094006811101fa001c01590390bd64554023807d028500ae0888025001a0474003809f01fa00ac81c80d5010604440068007013e099427e8101003a321c64481291905020e0808111001a001c04f811f1f5a020a08fc5ef04ca13f408f8e231c4204a470c411f8de6007409240d584ca13f408080d5023e36dc6dc8db3025311cc8a1411f8be23eb46dd411d805608e463e41098be217bc72f40fd800a32040158005087d027e201804680570b3c012c0250056027c1349038813f00146f44083803a1e1a015c0250056020c81c8787010640e400e80ea8107020c04f85f10a020bb48448401079e1f1c42086dc8107001404f85f105da020c63a8e991965020e17685010be2020a04fc005083100ae012802b013e03f427e8d830be20bb47df87cb0ec61e5c090825702ce0a7c20540fda072456c884832901a202de10b86ff0425027e04f80051901027e04f80710be20bb4041ce911cfe1d7c0418120813f140403840999ff60ecc7ff811d1432078c80680ed016e18f2038c0051c2d00ae0128057067e40e2012c02500e200942588661055200aa038c31905ee047a015c661098e42240ff85f9032614b2012c0250766259401582c3033900ae0128fff1ff6130c217819305110096038809f00560264012819301fa0e2463240fd822236046b38d7f1af60a94094835719a6129c08282d68057027c03880fd0296009427e81d31b5636e46d9802b1b6d03f604c809e81eb3bcc927409f80e2009404f90390bde35f204fc09f246640e204fc14b09fa027c37980f508e63f141368eb30fae17bc4f58dda81eb31e48758dde81ab17bc6da40bb87ca3aba04fd109207217bc0ad40259bca00946ba409b86c6027c1b34025804a052c04d8dac813f093c792409ba2b6486436784fd000a074c6fe826d1bfe37e435b9143004f025c237807e804b0014013814b004a371c1188c72804b052c27e915b004a40e42f78e491c963914136914308de11dc67f807f820a002c52e4025804a40e2038c0051bd200146bc8071029601fc0a580051b6202668ad82170df6084a04bc4a101820a64580407f80fe023e0028db080ff01fc002922723d101fe0028e1280e30014038808124b235ba038c14b000a49646d84057800a37da015c47304da450a013cd931b1e08c463340258bde49641504005811e009c0028071097a009400f80971a660014038818f0056009401384bd100a025c02b800d017636bc6f391f50136382a02bc00500e2063c0158025004e12f44028ffb012e408c02b807f0132027c71b8d871c6a38cc1da8cf8813f027c6cf8e571cb2397413685ed0341027e04d80f5013e17b472983f31a09027e68483f31ca9026e15280d51d3100ae04b8005097a01c4012801f005502666ea8dbf01fa0bb40c18e84812f12f48e8800480ff39046e08e3f1c5a36341f98cfa804f023c002818f097a2014013807e8057063c32e877308d225d4835839502fa05a475d81090056027c160407f800a408c25e8071013606cc00f8805031e01fc6a08e3d1c621404810407f800a12f4038809b036601fc00fc17500820a9c4c68f950212007c160834b013101fe00284bd100a01c404d818f204601fa049cd011c9a391c1f98d9880ff0ca45078e991bfd009e194807e804b12f41cc839b000a024c0038027004a06f404b80f2812712f41cc839b000a024c04a80f3005e06f2123c0731b5908ee0a58d74846703ac10c832884374964617413b827630ca0d4cdf5028e37ea044c1e3201a03b404440f581ea357a0bfc3e51e4503f607e817e83070c8c6b6417f9ba217b46ea40d585da035209cc3bd0f6903fe19e8e0481d30b9c6bb40d196ea3822054c8851acd02862d8823a812317dc203408d9c1a0c546194089812200e2042c00d1f92075c044800680a735d46748fbd1bc900160468053000a19ac06880a1097a183c0bf8e6701e6444c04280a90a0e0e12002c05301d205fc62a8053028e03a464280e918f6014c07484bd2256322c2f682ed1d063a4414f875f1d76059c09084ef1e2600148b881391ed903a607480ff00a605fc00e8d1c82ff14740228e69048d03a603880e901fe0dc2074c0ff01d200746dc40e98466044414d80ff02fe007402981471b6a36ec382920d097a0e6c0c1841b01d214f459e8559168a3a0a0bfc2ed06c90536006831e80a705340298c7e8287100c14b8142829b00740298daf01ff0b1404640d59cb6435468440d191960f641d2857a811b408c04640a18cd642948bb408d811e014c06881471bce03440a3805318fe03440468053028e35da046c0d100a602340a381a8811b03540688a65011a) (ReplayFast.packedGroup 6 0xadc00582a7072236ca058c2b7011e02c405b8c1301eb02346dd40b7811e0adc6dc8c1319ba0f9423a83831e6a1ee42f7880d1b6a074c9238db681630adc6dc8c1307ca049c6dd800b000a064c6db82df104e072c8d940a9804e02760128d1c80e70404014404d9b5a009e015804d004e00bc0394075801647642d08265061a29b2039c08900e601d46bd8075004a01cc01482b7013a0b9c054409d80ea00940398029000a0adc04e80a90bd642e432d89f114da209c6c08cd3248e35fa054c315181902760128029000a002c16a8d8124b235fc07182df0d6e209c33982652432041408a8b6e811b17c4052407597aa01d404685eb0be242e404b865b19ed025e76580f4811b01d4012807300520adc04b808d014a3ef45fa4097856e442404b4075a21200940398029056e002c03a809d01a2014c194409d813a0232052c4fb07ca39f4818836e813b002c05291d880eb001416a800b22120adc03986d3012e17ac2f790b9238e196c90c915b020a2dbc10b849b0a8e01d41094097862a086a013c02f009a00ac0134053a2b6041410b821302a20a3c06f40278112009403980291aea01cc02985eb217200146ff833f1bf2196c6fe826d0d6e266c414921922b63f7c058802680a701cc02991d900160b54132810501ca037c237812306f63bba026c02f005601cc094805700e60094014804d004a00a400282b7012e0f9404491f71c2a383c92c8e1304da027467682352455027600282d51c2609b44cd87bd070611bc5b74097800a30a203ac32501bd013615b8005062a30a2015c02500ea00ac017804c812b469466e404d823e36b402685ef096236d43f680ea809b0adc09883e50962168c04a837d08de11cc5389085012e439c0268153074d025e1648dde805701d404b802b013a17bc054409d80ea025c0158025013a02dc0ca811f039a025205bcd211ad60104797409d80ea025c0158195004a066401481cd0272025609883e506fa11cc23a8ce48057009410c802b0052073404a85ef1afa050c6fd4095832a02dc04e402b832a0dcc7e481d7010a025401581be816f0c54098409d804a02dc7c0804106e6027205bc1950239025e03a80b70bde025c054cdad026616940548db4826716942f780eb1b6a36e415481d31b6607446db4097804a022408f8097026602247e882df104e05147e885bd1b0235ec90b8cd2828b3f4433680050b7a36046bd8317236504ce012811f0112025c0a1813305a9050e2f88005028644ec86181ef19ed050e4cd85b91de504ce0448025023e025c0cc813308de16e45b74133a186266c13280050b7207d204bc22d033217bc002833f1e1637fc6fd8df903a609b435b899b243220a40588fdf012e11bc09940b7804a02dc08f82b702620c5409cc0051b963f8c2de85b90b6235ac6e2830508de338c099cb6f05a902de2de80b70266027615b8131062a00145a78d971b2a3a442dc880d02720b540fa809d16dd04e64f88cd5026f09bc3fe4133856e0476098831523d23c2a05bc02522b600a47e481d7037e0d2c14f8373023a011a03ac025016e01d4258800523ee1fb491340758b7a00a400282b7005e370c60c908700ea4222017d087169a0afc0179134816f02dc2de8129800a35e208fc5bd005102de0128005033200a415b8131016e0e746fb8db11ea204cc8a640b7804a066401480b7023e16c41cc8025033200a415b800523ee3d4470a8f4303a609b435b915f0792025a08fc2b70252100408f839682530adc0028131101642643be87971b8627d472140b7800a489c012819900520adc05b811f873a00142d08759026245346e191e91c8502de012819900520adc1cb840107920014743813107ca370c7de8cfc804b088c01280b71bcd04565de80de822311d407ec2ed05950356132834c819f002c07340b7822a009407e80b71bea047c06a8025022204e46bb81291c1204dc03e80cf19d640fc70640cf8cc2033a09bc00d000e03540128e0b02860512094cd77001a17ac0948e0d06120bb47058e93054a3a743ca875308ea1d84675925301cd04a62f58844823f0354012811501fa02dc6fa814b23ea0b640a581111c1a0bb427f82af1c12196470582a524161d4c67584a7130604148728805055902de07e8115004a37d409e80d5004a17ac6d790b922b64424704865b016e47d207ec0fd023e035401281370251051606a80250222382c03b82a502de33aa094ce090de604a207ec0fd022a009409e40898112026209ecdaf00e635da07ec02501aa03f40a5811f0253044470682ed09fe3a64705807d246a33aa08ac129004a03546fa813d0229050e15284a706ad04f60a585b10b723824239813d04da07243978e54827335dc0808e04826f0cdc06a4129804a035409481370b7a35b209bcdc11f7611cc13682df104e19d2094c129022b009408a412981aa009408f8125a21216e4704411f804a37d208ec1f90a363f2a08ac5bd1aed03f606a80251b5e37d48ec85a11f7a0994536813719d50356012809f800a380a012c2230049020e2029082805b0ea41cc839703d6025404581c101da3d62012c025010600b4080809f08563ee4402839d094e20943ec87d71ce203540ca90390bd6453409d813104863eb418c8c2f077a30c206ac8250fb204040cc90390bd60cfc6fc822d1f5a0c646fe83bd1bfd)) (q (ReplayFast.packedGroup 6 0x86408a811f004600a4044807919d5022608a811f004600a410c807923ea383427f90db12a23822011c023022901e6194903880c30d842f3402b800a00ac30c8061015e02046b7402b8056030c03c8d770bde334c0448c0d032a4892044c2291ae901e630c8061018600ac04580790bde02bc6b5810319a2318420290e9041600a415b8c0a80f3022c03c85ef011235ac081820b0189022e30c809502c235b2015c619018600ac30c8095015e018433481eb12f60ea475a81af072e16fc04587f11eb20b840f880ed06da097a044c6190111030e30c8061031a359c057c61900c202260b0809480c335e409082550112018405783bf005234446698d83018649046ba40c399a6436c6bf85bf018502be030808919a6360c6bb8d0d09fe02b491a8d74810709dc0ac406180c2360c27d8cd3077e03846c081b71aea46bc3ed8ec11f320ba40414061812a04846bb841f00c202ba090c12502420efc0448279012a008e0aa82b502ea008c0df41218242049604a8123856a3ec48328a4505660972090c0951aee047e20385a902e10476192829c812b001402b8095031a04746b38d7900ae028408f8d7b1aea07bc92c8a6d1afe0e8c0178d80823f35d43d48cd2814302847fd92550742286208ec2c700ad03f646583a902ba0e641cb856d12c60e1c3cf406580ca09248b14095800a35cc04a8d8300ae0b1c6bc8d750096334c23a80fd1819025604a8d0c822b024402b4095812a00961df80248207334423a8d6a812b040c02b8255011202546698d790f5235d2081c1b70122366c66b8d8d08ea368453690a281eb107c8e140d389f61a147fa8ea2818b31840ca8c0a816f040c09040b384f6463a058c5f7059102be0ba90bb12ee08f410e82f90696034a030c2a702ea011485d897700c202bc1a28134814707ac0e7800f0912041405183a716be16942a58f44813f00fc15e83f4813b0fc479c4095808a258a044cd830bda35f2041cf9f008205d436b85230a8204d200fc3bf049a007a02bc0571bce009604482db00ae020c04480250052003c04e80068113015c0418089001a001c04a809d808248da04ac057004a34ba044c057010600940148095011237941f281271ae6052c6f94095856e308a044c0051c5e0adc0028d89029638ec2f88315186d020e111808300ae0b3c6d54083804a00a415b8057010637946d58c2304320f9491990f681070094014808d00ae35cc6f28dab18f600bc15b805718460f940448df11bd6020c0938ded1be6064c6f784730d6e29848ad821704ca09cc1098ce702a244e2046c00500eb37a402bc01f004a34cc0268075001a015a03ac04d004a007c03a8d32810b11dc09b4077871a0e5a03ac199000a0adc7018daf027a075c04285c1037e03ec704829f20e6014e0828cea809b088c00f8d77003e0094699804d013e014c039807500ee382c2518e0480ef07241858cea80eb01cc0a582a500ea01dc7fd920b094e342434d8d05207a00746264077854a482c681407587e633aa039c00b00af0a9c1874053803e37d2026c057009a007c6fa8daf1aee007c0128d3317aa33ac00591091c1201d42f590b90cb6014c8fa4057803e01346fa8daf024a35da026c01f013d00ae00783a9000a3ad41258396803f088c00f4027856e00a200fc04d004e007c02b82b700e600ac0068077000d00ae039804d00ae007c01382b7011a17c409d83e5012a03fc7fd84a71f6600ac67b409585ce17c415b81c9061633dc16a8077803a01da046c2b70b4239e400e807705aa02340e284750ed2360a046ccf717ea13ec36240778082322c0468be280e700140268057056e007c61491f70629015e00f804d004e009402b80291a7e025409383e51801015e00280251a69007e013802500ae01cc00f800d0202001c0208ee480e701cc69b4057809a009c00f800d000e015c15b804100ee027400e8a290b7a3eb418c8c87191211cc16f80a98d6e209c337409d8b421d6400e8b6b17c501de002800d000e01049164057809a007c0068007004e009402b809500ee011c600826107ca20140da811480ef0094013804d003e015c04a85a10eb201dc6008369198d01de0128027009a007c02b8e910f260034003810500fa01dc253909f1dde11bc07282650522411c6b04095801a02ca02bc0051a69007e013804d004a00a40028081056e052c0d98057069e024c070801f094e28ec1f28c0c812700740a58c6280af052c00582a7244901360268027013a0134013809300ae128c070820c80af02a419f804d012602a401380b100ae02546cc82251b21025604a80571bf23fec7ff84a7080206447318e4d1882340427784f109ea0a941358fb7003a411c79f8ca70f1e1e54238832710561d3c73c813f0d320f2c06282d107c6071c41b40b1856e013204ac28d005637e2049c0a9009a009c0498057003a02c2049c027009a02a419f8e910fba015c2e2809505aa024c847801d094e35d40d981c5003e312a058d08901c210041388ca68153009c026823b013b003400380958082058a026c0251a6100ae00582a70721009e0268027005602a404e82b7011e304c1f280b118e2010416a80950bde08cc18c8db481630f940418db5063203d2054c04d004e02a415b80b1011e02dc08e40bb89f602ea08ecc1319ba36cc1f28475030d04562538a3a816f) (ReplayFast.packedGroup 6 0x38201dc5bb020500c602a85bb0032044c06d803107e20b8c4b38f4709f2096c2c880c50bee029a018c0db022603dc02a801900ea022c01d8e171c1e384c70881c9003a32040188e150d6e1c145bf8643059a0e74253829f1efe3dc407c83f701f900ee08980750116036c74887dd01ee16ec00c81170392034c08d811f054e00a408384ff08de00ec7b88e0908a2382a08fc08b1c1a0a9c13c411b8392022c19d40d3811616ec00c830f01a6046208bc08b0b76006470f80d31c09031689f836d0e01029e23f80a7052500c687e82630062164203ac5bb00aa006403a409b818a006418d8359020a026a083d0c122ea3832081c01900ea12541fd40fd82fa123a03ad02b00ea45c48d840f78166006418d80f71af21dfc6bb40f781d216ec6d38da10166006401d82a71a2103b68a7880481cf00641f783eb006a24aa071c1471c2100ae08b802a816b001405a40af815e00aa011c023005500de0008036817300140fa40b398c600740158d6680ab16ec02a40a58c9217cc05c405587f212547a240538b7617c427d81028073051c1ba8107050a3fdc107836d1f0500ae076802b0072014c6bc402b8236039c01c802b01c602940748217056a456c02a85050426129c05982f304ba09fc66d8eee814b00e422b811b01c603a46888ecd0056015615a858500a900e601c80538ff600aa01cc02b12a2046c02980e31c0600e4029811b23ee03dc18a82b7185100e601582b51f62053c029811b23ee03dc70980391c1e0414400825319d9014e052805301ee00ac073816102460ad410b81bb01663aac08f40a580a6046c01581491c15014e01580f70236039c071805301fa00a44a880a51d560b7c0908827056a085c8ad821323660bcc13340a596ea38a405282b7185d03f6092895101f904962398eab05be02a409040fd96ea40e2029c02b01ee046c07380e31c1a0ad410b81bb1f6206fc05981c31c1211cc02980fd19d629bc85540fd856a085c0dd80b31c1206fc0e180fd051a381405f839d00ee0b52029c029029e13fc11380528247052471541218336387a08fc1491c4d046e0a380e6822b1ffc8d940fd856a085c80880fc821337ec2f68e0081fb077407e83768133065c70540398072026207bc0f701da37da07ec2f3066903de07b877f01ce051c0768df481ef038c70080ed831200aa073c02b1f620ad450e822101ce048a071c1610055038664285ed191502566f484731bdd013604a8dec805b09b4292402b809a35cc026802d0056015c07080a1000a35e41a98d0d236a038a073c7391e39038e68684ff01ee1cac6c040e1809a00b46c1402b809a00ac1a98056812f1d7c3c98096818b0fc441140b7905a0fb41cd40b18096015a026c057007200b402680b100ae00146f4804b028e02dc6f68deb012a202c2d08e6b100617dc7cd882b0efa0b7c6f782c91be21c14536811b08de11d40cf817319cd02de6f281af075216fc1e48def0196339a058c04d005a37ca050c04505a9025e3ee806585da13fc8c280b704ad0136026806500733fec2d881e314320ecc07680390bce012c0364065828e0014016806524023ef4676800b0bee47648f482651c26041414a80e480cb02840a3802d00ca37ec7128bd5221233c40258e2100160c7c1ae82ed09fe01f471187df0bd60382032c0c501c617b42d091d914da0994237835100962f540a38065012e17dc2dc80b1243233d409586ff03b6077c1038b790576185c224858481c7012c8848bd519ee38a4005831f0bee038614a8180818b38042f68fbd19d2002c2d08ea51cd61d747de8ce923b2099418f8d31078a45d407391848143013404e802d028e01942fb85bb07e20dd414a84f880eb055c53a402f828e015a016c02d00ea015c01792591bdd00be6f280e10142051c6f68deb018a00bc6f840e1800a0b7c6f440c587461682016c02d00ea01341a9802b01420b540258d7b008a03dc03b8d81073a49646ba80051af235fc07182df07461eca03ac00500e900b6026802d01c203140028ced19d2496404b40c5814200bc13580e1000a266c414925903de03146fc8dff1fbe37f2062c005012e031470940e1800a03f2016c005005a01d607e8056805b0014016807500ae012c6129109043501d603a832d1851037618881e0805b001406e820904da266c414866d00ae02846fc802f22b600b46ff40dd800a03840058049021204148ad8b79022a0db428281db01ba0b7208ac6f706ed042602b82d5008a002c90c810500ee456c1ce8a5d08de126c8b5858b094e14f2070c0c524b2384a062c26d133620a433680570142383c017915b1c2a00b60168fde8187010c6f340af800a008e0118161004601fe4ac805680f313f40d5402d88de01fc0f74023804602bc016801104320384062802900ea052470b8e111c0630a470a850100f2384c18982e9018501e67c78e9110060f9441788091bee0b9406d8e0e805b02bc011802d043203840148109011601e481c84ff056a2ecc7598e0880f301e4706402d815e042410c811f0052022c01690391be9038607080228213008c17880568207006401d40e180164932062c1091ca217b472740c39c221cac70a40af8502008a04ac5ed1be5022e19491f48047008c6768219022a008c9008d791f620ad410a8211037e02cc0e18b371c2502260488e028047))) (q (q (ReplayFast.packedGroup 6 0x1c049404783ae494201ac6f319c500862dd816d008d00060008035000e063402a8001006a001c0c6814b1aee000401a8007029602cc0c685ef1afa35cc334800503a63ee4040812f1afe0e746ba8747004100d60028034809b041400583411fde013c0338edf009900d601a91f71c2e17b40714035806a00042f58147080e01d201ac0350002001c04580e900ae062c068801d0f0e020c81e8fb9013203fc1ce81c9017d00d601a822300b100d6163803480030004036c2cf015d00c619c83551b85000600081470002088c6d68daf01d600146d880410062304c1f283830f721f7440690c11a3a36bc075806d1b6605ec02b406d9b5e03ac1118dad0082074c02b8db71eba292413281e4806336bc0758001044636b40028db10082074c02b8195056e36dc334817b1a3a3f144428db30fae02cc12989eb19ba099405c40019b6a17bc6d78001058e36b2000c08f06f236d42f78daf241a115c000800b063600c4020c47300ed00066da85ef1b5e4834000831b043e17bc6d7831b19ba115c1bc81ef00960c7c6098d1d0282042c020858b083601b2020ccdd0bde36bc0258c13063e34740a0845706f207bc2f583d100820f5c286806d893a057c518862514250106861840f0096304c18f8d1d02820c6c3a880c701f614f41c9804e800333749068db50bde36bc2f580011d5a01b420d804102160372020c06920fe36ac1f0804100ef1bcc6db406d9b6a17bc6d785eb00da3372018c04b05aa028408580310fae39c41c0839d00ed00c6082800b08ba129c29e858b0de600c204ac0231acd00be0868fdc8013001c6c180a91f7200141d48e171c0200240a380a9005e40f470f81c91f720e740538095017e028a054c0b50152002205ac01d0446329a054c01d028e015c0028cb5014e32b2004c01d191600bc0048c32814f0074053818b1c51029e1f290d7094e201464540a38316396a040c007010101be2df806e8137232c01c85db09260dd204ac0831cb90026004901880430084014407d89f601f2037c8cb1eb60ea4037407f8be20962031c1e905150106137847907063ac43de84ef0ea21e5c0664007808201fc003806280ff001c020800d0135018e13a806280f30adc62f404180ae001e0d18006802716dc0f381ad048a0182003c0bd000e004c002804100fe00e4060800d00f2003418d8ea3003a053464584ff18a901fe00280412402384c0038ced002600e42fb8df715ce0f848b2922c8083051c009c0bd00fe004c70480051c06001c67584750b7a0404702833701160cac16f80a91c15004e05e804100260254003800505b603043b4831d0231010616d8005000e0254060807f014638a461981ab09fa007469f8c8b008200347c640a38be213ec8a487db0f8a1b147598c2e812b001403f91f71c260254614800719da384c1018ae707c2007441f8c80812b001c00281fd19d901fe16d8e01017a00146fb800701821da46fa407d89fe34ca031c5bd00ae040403180b5075202b47ad8005000e48b400e88cb1912320c5c482a50926321c0b78c4880df2e24249406380ae0034037831b00c501be0378057000e01fc88a8005001a0c0403e8101003a322464182a502de1bcc643407d863648b203cc31b00e901be0038057001a01bc18d911480df015c2fb8005029a00742038c7d191632040888c5480db010c90940219f7210ac010405b92ca02da003c005000d016619f8df4800f001c0378283002e01347c6832d020a03240d8400780de005c18d922d000e0a44175806f009b0b54022805a8063126c5af400780de001c00b8019006237946f9809500b21f747488147009901668ba831f1a5d00c6037827500de001c00c8031006a001c00c8e011d220b5402280971a6100d60a38108806301642f5806f0032001c2de801706360b5401880351dbe444403681f7028e177a02cc06f0032005c02c8e91101a412400e831b190d01be00b806f007a015a037c057003203ba02ec2a318f9001e4ab807d000e017400b8057003a0c6c648400780fa01bc02e86f31bde028c00b9237000e0c7406180791845028e697809f8142015a04dc31b246d01be03e802500dd01f62de807c80df017400b801900de16f403e831b1c5901be02e801700de0a0c01e8019017101f600b895480df006434a405d849a005c02e831b00ad017602e922c80c700745f1405d802e04040318055063e0c6c003801900fa042c02e8265052223e4823801d0f1a320c08a8c8680c7015400b80190636058a02ec105002e016c07280df0a8e180202cc265006316f403781050b7a005c0d8840301be039410081fb1fba151c24d84db02ee03ca00cc0310032199c3b340198b76016416d80310296017404080190bde35cc1818d7c803300c40a5818d01660064153802901560176018814b031a35da02cc2db0062063402ac24d00ad011e46585fd06ea0fc4247851907ad00d67f381ac8063011c0318031008e00d424491b7050201741d340358062011c2448f57006a00c402385c3236e039c25c8058808f00c402385bb05dd011e0238031032a0a040514047803200c42448f7106b60fc40c2803580aa00d402385170481011e023832e80b300642448059092e12dc1dc820480b30edc1f5838a806f00dc06b8f1c806301640d9803112f6029c04f809a814f00c402b4075803a) (ReplayFast.packedGroup 6 0x6e002819900460004024801d00b9004e0028199004600041bc801b0146004c039807c803700141bc8199004600040a5801708ea03a49208c33003a02040ca8078802733ac00b8ce88007010c16a801b198d00060478003000236ec3bf8daf0bee011404d8dad018e028466e4003800a36c40018dab1a3a004c04b80c0802736ec0098dad00820262009c0131b5e0ccc0108db6802706641df8058800700c40098051011e304c66e85f7000600fc03640318026023c02880311b6e00e42fb80a71ce20cb40988c1721160e740264031817e3b040098051032636ec3698bb306260d0c14381470bee16e487080e30dfe0c1c05e82b70e0a3082009c01300a200ec60940139b5e023c6d68013006e00c2028c05f1b6e031402f8db700a236ec0478cdd01821f740378daf00a6004a037c0391b5a11cc8ba80a11a39017e028805f19ba0c4c0898bb3068636b402380a1010d017e04780c10fba01446dd805f0bee07cc6d7405f811e197c2dc82d91b6a0304420874d00a236ec8708db90e0a038c132805f0ed23a546d7925f00de01b60638dac80bf11bc23a8f5b1b59014603b808f011619a402840218042031466e4051825e0b7c6d640379b5e066427e84fb006e00a201cc021022600e201dc0051b62022c73c803b1b6a014415b8d1c80a3005418e8c7100be01b201dc05100763372028c005014a36c2023c005013a36c201bc0011b7500ce0568dfe803711d42fb8074802f004c003801b0012005c669814b19ee02fc27d87c501be0adc5fa4017802e004c0048fc70066007400582a7191500ce0098009056e006c27d80bf0f8a037c00e800b054e2f8a00bc013000e006c004801719d2334c679814b1d5633da00bc007056e005c0198d75029608ac7004033800e00dc00380f3181a052c7558c32802f005c15b8007006600de6bf8c2f02960f94028403381161d6400381b321160e7416a810501ae030c01b4017800e35d46fe8df90392016c132801702d637fa00bc00b0366001c6ba8df9039203741ce810500660aac90d8fee802700140098ce9019236b2009c0050036002400b8cdd00462544765801319ee02ec9248bf4802700144a88cf300460754158879b1eba09f41bb8cf504ca004c0708cee802f001415b8017004602746094017856e0a0c7ae8283002e0f940238c12802f005c01e8051824e03ac714401b800a37dc7018009000a0adc0738c2880130014004801b00e2014403e8df71c0633b46d88e11000e35e405f814b0f8a385c7cb81a7080a30a40088c8080fb014400d8071010a36bc03d8d7719d637d40a580bf011638343ae8ea500fa118422f80cd1c120a1c18982e9019d021600d80d100e10146042801b800a008c00d805119d9006e04f80cb01a2331a004c005001202a4011801b0b86027c0658ced0156331a065c00501930144011409f800a027c01140a98012021603880851b5e0064675408581a2001467680191b6101c601a8d1c801300140048071012a02146d7809f80a233aa042c005001201c404a8085000a33b40288db0810b001404a80d11a3a01446634071800a06640118029010a36c2004c0070052027c00380091aea35dc0738c0c8013052c0458ea5017e1f1403880d301da0022038c0051bee380c61481a700e1027e0028007005203240a580bf01521f1406580d31c0601c47cb8401000a0e6c2538397073a020c70a85f30316027c70983bd1c1d034e00e80d118fd032e002801119d6034467640c981660044669408188ea0202063c47500e900be1b5802e817b0adc60e40a5819608dc6db401383b2004a04fd089014901ee0038dae80c70034031402b80560d9a036c0031b5d01a603d80a680b74314053405981a200a201ac007005100c623a80c6800301a400080d900ad000602c806d00d236ac000806900ae3af4258882c800301a402b800500da02f404f803520fe0f84064806d013e064c6db80bd0062337c6e5800100b6371204fc069013d030e0bc80f0817b0d5402b80698cd204bc03482ff017a0adc834875b0186052c60683491aee03a46ba40c3817a1d6c17f9069004636b406180bd0eb60bfc83480231f8e36dc0348daf056e3d7413283e51832412440680c0818702f43ad82ff20d2008c7e38db71b5a008c7ae82651b6211cc86f9048817b3d7478d82d30346047204ecdaf07ca03bc0648127018611d46dd84fd19ba34747e3805680ff02746d7807f19ba25ec6d6847501d1027605e809d1b5902f60248091011642fc1c88cdc80ff01fc06d8dac80ff36bc03f801f1b5501fe6d783e5000a36c40bd8dbb09f601fc06987c71b6e210418982e9017903ce23980e8818b00146d88477000a36c406284a701323ad46d640ef9b6e03ae23980c8810b03446d7400180020212055c001015503a6000820a81cf000418a40e580021eca071c0010259038600087fc81bf000436240dd80022dfa069c00107fd03460009038819b000475940c980023cd2063c0011d4503160008eee8187000473b40c180023a4205fc0011cd502f600086dc8173000436f40b780023a0a05ac0011d3102be000900e80c3000440540138b6e004c030823f0349011e17e804681530004401408181024302053c0011001028e23a809994da022a049c2df011700042d040818002201a03ac0010d51019e00081c480b3)) (q (ReplayFast.packedGroup 5 0x4600180930011003e000800700160024001803d1b6e11cc0078c13008e0394062839d19ba16f42fb804c801f000c0008007001600f46db808b1d4a002415b804b1a3a3f146d7400d801a003c005831b000201ec04f8056801f00240518002801b0024005831d054e00340688c00801b039c0014001800a002c004800306f2000404a80b306360a9c18e8d77006a30341f2802505f6005a005c00900060004005800d0146334a004c005000235e400382cf1b61000e0028001000635e416d8df68007059400180011aea001c123400382ca08b4000c0050026000c00781990046000400e800901460042004c005002a000c06087dd00c21df40cc80230002003c00e80130032320c74d82650bee002423a80c722ea011462a4009800a004c0cc80230002002488a9263014204140178fdd06da00aa00cc09100250056002819900460004001800f003a004c0a58c8b063603d40058cf68027000c007801300ad000e001800504460664011800102963804007877f1be9000e00282230332008c0008163000a0efc11180031bca0664011800102963804021880f19d2107c0d48fff1bf202fc0e48ec100b601a404182651bfa00cc38280e28007001400781990046088c000814b00aa018406080670ec61cb43cb87dd003a004400a8043083e0b546748cf719de019484481c9000633d41af81b8802b00140cc80230002003c00e80c10fba01843cb876300ce052c9318c8b063e019462a4011800a066401180011ffe0ecc20f840f24c64454082804e801f00140cc80230002004400f8c810296385c00781b7015a0ea469a8e03021e3e3a008c005003e32040048c291bee001407380888013001400d8005001200540cc80230002006418e9115000a00440048015063a066401180010296007c6418c8b039201a464385bf06620ae463f401f800a0664011801d000100465c28009800a00240cc80230002007c00880671bc900460108009002242840574009800a00840088199004600040a580271c02030415b87dd1a6213fc8c284a70052012c0044029800a34c40cc80230002052c05f8ec100c21e5c7008de5078a00b405b80b91bfa0a7c38191a6804f009c01480050332008c000801d032a3122014c0050332008c000814b004203043ee80610f2e1d8c15b832d005200740ca8c8b00ca31ea013c0210096004a00dc1990046006c00040218096023400fc083002300140cc80230002004400dc195245900460028199004600040a58011003a065464540118036012c00281990046000400980111c16379c05a82ed004d004600980050332008c0009241003a007c673801118f5) (ReplayFast.packedGroup 2 0x20b3c0008007001e000c0588c12800700140048001000e003c6d5800d0016000c1bc8049008e01fc05f808b00c21d743a78ea50f2e0c7c0858d1d00ca36ec2fe80111b6e170403191550d9e1bdc0098cdd01aa01aa009c29122e5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29445 : (runProg 6 (evenMask 217) (s29445,get4 s29445 0) p29445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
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
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h57 h68 h73 h75 h85 h99 h115 h118 h126
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u126 (R u112 (R u96 Z3306 96) 112) 126)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s29445 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u118 Z1139 118),Z5091,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1977,(R (R Z6934 u21 21) u85 85),Z1977,Z1977⟩,⟨(R u118 Z2763 118),(R (R Z7651 u21 21) u85 85),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z310,Z4094,Z310,Z310⟩,⟨Z1340,Z5352,Z1340,Z1340⟩,⟨Z2166,(R (R Z7111 u21 21) u85 85),Z2166,Z2166⟩,Z2987⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z4446,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R Z1513 u85 85),Z5635,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2315,Z7256,Z2315,Z2315⟩,(R (R u126 Z3207 126) u128 128)⟩,⟨⟨Z777,Z4878,Z777,Z777⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6206,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2462 48),(R (R Z7510 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3510⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3832,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R Z1198 u85 85),Z5139,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2017,Z6969,Z2017,Z2017⟩,⟨Z2796,(R (R Z7682 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨(R Z352 u67 67),Z4198,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1362,Z5403,Z1362,Z1362⟩,⟨Z2186,Z7133,Z2186,Z2186⟩,Z3029⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4570,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1556 96),Z5679,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2341,Z7413,Z2341,Z2341⟩,(R Z3262 u128 128)⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4932,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1844 u4 4),(R (R Z6401 u21 21) u85 85),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7545,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3870,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1238 96),Z5211,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),Z7000,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2840,Z7746,Z2840,Z2840⟩⟩,⟨⟨Z475,Z4274,Z475,Z475⟩,⟨Z1408,Z5455,Z1408,Z1408⟩,⟨(R u99 Z2232 99),Z7171,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3081⟩,⟨⟨Z676,Z4678,Z676,Z676⟩,⟨(R u32 Z1582 32),Z5744,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),Z7434,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3394⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4991,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1873,(R (R Z6482 u21 21) u85 85),Z1873,Z1873⟩,⟨(R u113 Z2557 113),Z7589,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3658⟩⟩,⟨⟨⟨Z284,Z3998,Z284,Z284⟩,⟨(R Z1305 u73 73),Z5265,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7082,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u113 Z2930 113)⟩,⟨⟨(R Z507 u73 73),Z4378,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1456 96),Z5498,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2275 112),Z7219,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u126 Z3132 126)⟩,⟨⟨Z720,Z4757,Z720,Z720⟩,⟨(R u32 Z1642 32),Z6090,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2410 48),Z7486,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3447⟩,⟨⟨Z1024,Z5048,Z1024,Z1024⟩,⟨Z1924,Z6888,Z1924,Z1924⟩,⟨Z2674,Z7629,Z2674,Z2674⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3773,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1148,Z5096,Z1148,Z1148⟩,⟨(R Z1999 u35 35),Z6945,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u118 Z2772 118),(R (R Z7664 u21 21) u85 85),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z329,Z4122,Z329,Z329⟩,⟨Z1347,Z5375,Z1347,Z1347⟩,⟨Z2171,(R (R Z7116 u21 21) u85 85),Z2171,Z2171⟩,Z2996⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z4470,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R Z1517 u85 85),Z5642,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2327,Z7271,Z2327,Z2327⟩,Z3233⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4914,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1759 u97 97),Z6226,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2471 48),Z7515,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3533⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3849,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u32 Z1209 32),Z5145,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u99 Z2021 99),(R (R Z6975 u21 21) u85 85),(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R Z2809 u51 51),(R (R Z7686 u21 21) u85 85),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R Z378 u4 4),Z4218,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1388,Z5432,Z1388,Z1388⟩,⟨(R Z2212 u11 11),Z7145,(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3037⟩,⟨⟨Z652,Z4594,Z652,Z652⟩,⟨(R u126 (R u96 Z1560 96) 126),Z5701,(R u126 (R u96 Z1560 96) 126),(R u126 (R u96 Z1560 96) 126)⟩,⟨Z2345,Z7420,Z2345,Z2345⟩,Z3318⟩,⟨⟨Z930,Z4951,Z930,Z930⟩,⟨(R u99 (R u68 Z1848 68) 99),Z6422,(R u99 (R u68 Z1848 68) 99),(R u99 (R u68 Z1848 68) 99)⟩,⟨(R u113 Z2515 113),Z7563,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3616⟩⟩,⟨⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R u96 Z1245 96),Z5236,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),(R (R Z7041 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u118 Z2867 118),Z7763,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R Z482 u9 9),Z4298,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u32 Z1420 32),Z5466,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2242,Z7192,Z2242,Z2242⟩,(R Z3099 u128 128)⟩,⟨⟨Z680,Z4710,Z680,Z680⟩,⟨(R u96 Z1602 96),Z5797,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z7443,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3412⟩,⟨⟨Z993,Z5001,Z993,Z993⟩,⟨(R Z1892 u33 33),Z6541,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2646,Z7594,Z2646,Z2646⟩,Z3668⟩⟩,⟨⟨⟨Z291,Z4014,Z291,Z291⟩,⟨Z1314,Z5280,Z1314,Z1314⟩,⟨(R (R Z2133 u73 73) u97 97),Z7089,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u75 Z544 75),Z4394,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1466,Z5587,Z1466,Z1466⟩,⟨(R u112 Z2285 112),(R (R Z7228 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u126 Z3138 126)⟩,⟨⟨Z738,Z4773,Z738,Z738⟩,⟨(R u96 Z1646 96),(R (R Z6121 u21 21) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),Z7490,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3456⟩,⟨⟨(R u68 Z1029 68),Z5062,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R Z1950 u54 54),Z6893,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R Z2678 u115 115),(R (R Z7636 u21 21) u85 85),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3799,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1180,Z5107,Z1180,Z1180⟩,⟨Z2006,Z6956,Z2006,Z2006⟩,⟨(R u126 (R u118 Z2777 118) 126),(R (R Z7669 u21 21) u85 85),(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨Z336,Z4138,Z336,Z336⟩,⟨Z1353,Z5382,Z1353,Z1353⟩,⟨Z2178,Z7121,Z2178,Z2178⟩,Z3009⟩,⟨⟨Z618,Z4518,Z618,Z618⟩,⟨(R u32 Z1522 32),Z5654,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2331,Z7403,Z2331,Z2331⟩,Z3248⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4920,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1763 u97 97),(R (R Z6302 u21 21) u85 85),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2476 112),Z7525,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3557⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z3856,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨(R u32 Z1216 32),Z5165,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2030,(R (R Z6980 u21 21) u85 85),Z2030,Z2030⟩,⟨Z2823,Z7696,Z2823,Z2823⟩⟩,⟨⟨(R u68 Z385 68),Z4234,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1397,Z5437,Z1397,Z1397⟩,⟨(R u99 Z2223 99),Z7155,(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R Z3049 u115 115)⟩,⟨⟨Z660,Z4630,Z660,Z660⟩,⟨(R u32 Z1574 32),Z5720,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2350 48),(R (R Z7424 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3333⟩,⟨⟨Z934,Z4960,Z934,Z934⟩,⟨(R u99 (R u68 Z1853 68) 99),(R (R Z6453 u21 21) u85 85),(R u99 (R u68 Z1853 68) 99),(R u99 (R u68 Z1853 68) 99)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z7571 u21 21) u85 85),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3620⟩⟩,⟨⟨⟨Z267,Z3885,Z267,Z267⟩,⟨(R (R Z1275 u9 9) u17 17),Z5253,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2074 112),Z7050,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2876,Z7802,Z2876,Z2876⟩⟩,⟨⟨Z498,Z4318,Z498,Z498⟩,⟨(R u32 Z1432 32),Z5474,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),Z7202,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3104 u128 128)⟩,⟨⟨Z703,Z4734,Z703,Z703⟩,⟨(R u96 Z1606 96),Z6030,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),Z7452,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3420⟩,⟨⟨(R Z1014 u4 4),Z5014,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1899,Z6558,Z1899,Z1899⟩,⟨(R (R Z2650 u50 50) u51 51),Z7608,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3677⟩⟩,⟨⟨⟨Z296,Z4034,Z296,Z296⟩,⟨Z1324,Z5303,Z1324,Z1324⟩,⟨Z2140,(R (R Z7095 u21 21) u85 85),Z2140,Z2140⟩,(R (R (R Z2968 u50 50) u57 57) u62 62)⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4410,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R Z1490 u21 21),Z5601,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2300,(R (R Z7234 u21 21) u85 85),Z2300,Z2300⟩,Z3157⟩,⟨⟨Z748,Z4779,Z748,Z748⟩,⟨(R u96 Z1652 96),Z6159,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),Z7497,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3465⟩,⟨⟨Z1037,Z5066,Z1037,Z1037⟩,⟨(R u118 Z1956 118),Z6903,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u49 Z2698 49),(R (R Z7641 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3828,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,Z5122,Z1193,Z1193⟩,⟨Z2013,Z6964,Z2013,Z2013⟩,⟨Z2787,(R (R Z7674 u21 21) u85 85),Z2787,Z2787⟩⟩,⟨⟨(R Z347 u67 67),Z4162,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1357,Z5389,Z1357,Z1357⟩,⟨Z2182,Z7127,Z2182,Z2182⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z634,Z4534,Z634,Z634⟩,⟨(R u96 Z1546 96),Z5665,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2335,Z7409,Z2335,Z2335⟩,Z3254⟩,⟨⟨Z883,Z4924,Z883,Z883⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z6359,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2481 112),Z7530,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3564⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3864,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u96 Z1229 96),Z5184,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),Z6989,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2835 u115 115),Z7716,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z403,Z4254,Z403,Z403⟩,⟨(R u75 Z1402 75),Z5447,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u75 Z2228 75),Z7161,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3075⟩,⟨⟨(R Z667 u73 73),Z4654,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1578 32),Z5737,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2363 48),(R (R Z7430 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3375⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4982,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u68 Z1859 68),(R (R Z6465 u21 21) u85 85),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z7576 u21 21) u85 85),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3637⟩⟩,⟨⟨⟨Z277,Z3982,Z277,Z277⟩,⟨Z1281,Z5261,Z1281,Z1281⟩,⟨Z2084,Z7075,Z2084,Z2084⟩,⟨(R u113 Z2921 113),Z7815,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z502,Z4342,Z502,Z502⟩,⟨(R u96 Z1446 96),Z5488,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2261 48),Z7208,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R (R Z3126 u57 57) u62 62)⟩,⟨⟨Z715,Z4746,Z715,Z715⟩,⟨(R u32 Z1631 32),(R (R Z6053 u21 21) u85 85),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2406 48),Z7472,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3439⟩,⟨⟨Z1019,Z5028,Z1019,Z1019⟩,⟨(R Z1919 u97 97),Z6642,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2670,Z7617,Z2670,Z2670⟩,Z3699⟩⟩,⟨⟨⟨Z300,Z4054,Z300,Z300⟩,⟨Z1336,Z5342,Z1336,Z1336⟩,⟨Z2156,Z7104,Z2156,Z2156⟩,(R u126 Z2978 126)⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4430,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1504,Z5611,Z1504,Z1504⟩,⟨Z2310,Z7240,Z2310,Z2310⟩,(R u126 (R u118 Z3192 118) 126)⟩,⟨⟨(R u75 Z763 75),Z4821,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1712,(R (R Z6186 u21 21) u85 85),Z1712,Z1712⟩,⟨(R u48 Z2456 48),(R (R Z7505 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3493⟩,⟨⟨Z1133,Z5070,Z1133,Z1133⟩,⟨(R u118 Z1967 118),Z6909,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2718 113),(R (R Z7646 u21 21) u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u118 Z1140 118),Z5092,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1992,Z6939,Z1992,Z1992⟩,⟨(R u126 (R u118 Z2769 118) 126),(R (R Z7660 u21 21) u85 85),(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨(R u3 Z318 3),Z4106,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1341,Z5353,Z1341,Z1341⟩,⟨Z2167,(R (R Z7112 u21 21) u85 85),Z2167,Z2167⟩,Z2988⟩,⟨⟨(R Z591 u4 4),Z4450,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R Z1514 u85 85),Z5637,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2318,Z7266,Z2318,Z2318⟩,Z3211⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4904,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6210,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2464 48),(R (R Z7511 u21 21) u85 85),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3515⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3842,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R Z1200 u85 85),Z5141,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2018,(R (R Z6971 u21 21) u85 85),Z2018,Z2018⟩,⟨Z2797,(R (R Z7683 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R Z374 u4 4),Z4202,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨Z1371,Z5407,Z1371,Z1371⟩,⟨Z2187,Z7134,Z2187,Z2187⟩,Z3031⟩,⟨⟨Z646,Z4574,Z646,Z646⟩,⟨(R u96 Z1557 96),Z5692,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2342,Z7415,Z2342,Z2342⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z920,Z4934,Z920,Z920⟩,⟨(R u99 Z1845 99),(R (R Z6402 u21 21) u85 85),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2507 113),Z7549,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3871,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1241 96),Z5217,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),Z7019,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2864 u54 54),Z7751,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z478,Z4278,Z478,Z478⟩,⟨Z1413,Z5458,Z1413,Z1413⟩,⟨(R u99 (R u75 Z2233 75) 99),Z7172,(R u99 (R u75 Z2233 75) 99),(R u99 (R u75 Z2233 75) 99)⟩,Z3087⟩,⟨⟨Z677,Z4690,Z677,Z677⟩,⟨(R u96 Z1599 96),Z5746,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),Z7437,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3395⟩,⟨⟨Z989,Z4995,Z989,Z989⟩,⟨Z1874,(R (R Z6485 u21 21) u85 85),Z1874,Z1874⟩,⟨(R u113 Z2558 113),Z7590,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3661⟩⟩,⟨⟨⟨Z287,Z4002,Z287,Z287⟩,⟨(R Z1306 u73 73),Z5267,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨Z2110,(R (R Z7083 u21 21) u85 85),Z2110,Z2110⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z508 u73 73),Z4382,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1457 96),Z5502,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2279 112),Z7220,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u126 Z3134 126)⟩,⟨⟨Z721,Z4760,Z721,Z721⟩,⟨(R u96 Z1643 96),Z6098,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),Z7487,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3449⟩,⟨⟨(R u68 Z1025 68),Z5057,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1928,(R (R Z6889 u21 21) u85 85),Z1928,Z1928⟩,⟨(R Z2675 u115 115),Z7632,(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3774,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1167,Z5097,Z1167,Z1167⟩,⟨Z2001,Z6946,Z2001,Z2001⟩,⟨(R u126 (R u118 Z2774 118) 126),(R (R Z7665 u21 21) u85 85),(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩⟩,⟨⟨Z330,Z4126,Z330,Z330⟩,⟨Z1348,Z5376,Z1348,Z1348⟩,⟨Z2172,(R (R Z7117 u21 21) u85 85),Z2172,Z2172⟩,Z2999⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z4482,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R Z1518 u85 85),Z5646,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2328,Z7398,Z2328,Z2328⟩,Z3234⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4915,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1760 u97 97),Z6230,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2472 112),Z7519,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3852,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u32 Z1210 32),Z5147,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u99 Z2022 99),(R (R Z6976 u21 21) u85 85),(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨(R Z2813 u51 51),(R (R Z7687 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R Z379 u4 4),Z4222,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u75 Z1389 75),Z5433,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R (R Z2214 u11 11) u35 35),Z7148,(R (R Z2214 u11 11) u35 35),(R (R Z2214 u11 11) u35 35)⟩,Z3044⟩,⟨⟨Z653,Z4602,Z653,Z653⟩,⟨(R u126 (R u96 Z1561 96) 126),Z5711,(R u126 (R u96 Z1561 96) 126),(R u126 (R u96 Z1561 96) 126)⟩,⟨Z2346,Z7421,Z2346,Z2346⟩,Z3322⟩,⟨⟨Z931,Z4953,Z931,Z931⟩,⟨(R u99 Z1850 99),Z6446,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 Z2517 113),(R (R Z7567 u21 21) u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3617⟩⟩,⟨⟨⟨Z261,Z3882,Z261,Z261⟩,⟨(R u96 Z1247 96),Z5240,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),Z7043,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u118 Z2869 118),Z7764,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4302,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1424 32),Z5467,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2243 48),Z7199,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3100 u128 128)⟩,⟨⟨Z694,Z4718,Z694,Z694⟩,⟨(R u96 Z1603 96),Z5879,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),Z7447,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3415⟩,⟨⟨Z1002,Z5006,Z1002,Z1002⟩,⟨(R (R Z1894 u5 5) u33 33),Z6542,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2647,Z7595,Z2647,Z2647⟩,Z3670⟩⟩,⟨⟨⟨Z292,Z4018,Z292,Z292⟩,⟨Z1315,Z5287,Z1315,Z1315⟩,⟨(R (R Z2134 u73 73) u97 97),Z7092,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u75 Z545 75),Z4398,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1476,Z5588,Z1476,Z1476⟩,⟨(R u112 Z2286 112),(R (R Z7230 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u126 Z3141 126)⟩,⟨⟨Z739,Z4775,Z739,Z739⟩,⟨(R u96 Z1648 96),(R (R Z6122 u21 21) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2431 112),Z7491,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3460⟩,⟨⟨(R u68 Z1031 68),Z5063,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1951,Z6894,Z1951,Z1951⟩,⟨Z2681,(R (R Z7637 u21 21) u85 85),Z2681,Z2681⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3800,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1181,Z5108,Z1181,Z1181⟩,⟨Z2007,(R (R Z6959 u21 21) u85 85),Z2007,Z2007⟩,⟨(R u126 (R u118 Z2778 118) 126),(R (R Z7670 u21 21) u85 85),(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨Z341,Z4146,Z341,Z341⟩,⟨Z1354,Z5383,Z1354,Z1354⟩,⟨Z2179,Z7122,Z2179,Z2179⟩,Z3018⟩,⟨⟨Z621,Z4522,Z621,Z621⟩,⟨(R u32 Z1530 32),Z5656,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2332,Z7404,Z2332,Z2332⟩,Z3249⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4921,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u99 Z1796 99),Z6350,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u112 Z2477 112),Z7527,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3559⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3860,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨(R u32 Z1218 32),Z5173,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2032 48),(R (R Z6981 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2827,Z7706,Z2827,Z2827⟩⟩,⟨⟨(R u68 Z386 68),Z4238,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u75 Z1398 75),Z5442,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u99 (R u75 Z2224 75) 99),Z7156,(R u99 (R u75 Z2224 75) 99),(R u99 (R u75 Z2224 75) 99)⟩,(R Z3051 u115 115)⟩,⟨⟨Z664,Z4634,Z664,Z664⟩,⟨(R u32 Z1575 32),Z5724,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),(R (R Z7426 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3335⟩,⟨⟨Z936,Z4979,Z936,Z936⟩,⟨(R u99 (R u68 Z1854 68) 99),(R (R Z6454 u21 21) u85 85),(R u99 (R u68 Z1854 68) 99),(R u99 (R u68 Z1854 68) 99)⟩,⟨(R u113 Z2550 113),(R (R Z7572 u21 21) u85 85),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3886,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5258,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z7068,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u118 Z2878 118),Z7804,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z499,Z4326,Z499,Z499⟩,⟨(R u96 Z1440 96),Z5475,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2253 48),(R (R Z7203 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3105⟩,⟨⟨Z704,Z4738,Z704,Z704⟩,⟨(R u96 Z1607 96),Z6049,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),Z7467,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3433⟩,⟨⟨(R Z1015 u4 4),Z5015,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1901,Z6561,Z1901,Z1901⟩,⟨(R (R Z2651 u50 50) u51 51),Z7609,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3682⟩⟩,⟨⟨⟨Z297,Z4038,Z297,Z297⟩,⟨Z1327,Z5304,Z1327,Z1327⟩,⟨Z2144,Z7097,Z2144,Z2144⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4418,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1498,Z5602,Z1498,Z1498⟩,⟨Z2301,(R (R Z7235 u21 21) u85 85),Z2301,Z2301⟩,(R u126 (R u118 Z3189 118) 126)⟩,⟨⟨(R Z749 u11 11),Z4799,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1653 96),Z6174,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),(R (R Z7501 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3467⟩,⟨⟨Z1095,Z5067,Z1095,Z1095⟩,⟨(R u118 Z1958 118),Z6904,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z7642 u21 21) u85 85),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1195 u85 85),Z5127,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u99 Z2014 99),Z6965,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2789,(R (R Z7675 u21 21) u85 85),Z2789,Z2789⟩⟩,⟨⟨(R Z348 u67 67),Z4170,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1358,Z5397,Z1358,Z1358⟩,⟨Z2183,Z7129,Z2183,Z2183⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4538,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1547 96),Z5666,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2338,Z7410,Z2338,Z2338⟩,(R Z3258 u128 128)⟩,⟨⟨Z894,Z4926,Z894,Z894⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z6373,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2483 112),Z7539,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3866,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1232 96),Z5186,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),Z6990,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2836 u115 115),Z7717,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z459,Z4258,Z459,Z459⟩,⟨(R u75 Z1403 75),Z5449,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u99 Z2229 99),Z7162,(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3077⟩,⟨⟨(R Z669 u73 73),Z4658,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1579 32),Z5738,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),(R (R Z7431 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3378⟩,⟨⟨Z967,Z4984,Z967,Z967⟩,⟨(R u68 Z1860 68),(R (R Z6469 u21 21) u85 85),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z7577 u21 21) u85 85),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3639⟩⟩,⟨⟨⟨Z281,Z3986,Z281,Z281⟩,⟨Z1293,Z5262,Z1293,Z1293⟩,⟨(R (R Z2105 u9 9) u33 33),Z7078,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 Z2924 113),Z7816,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z504,Z4366,Z504,Z504⟩,⟨(R u96 Z1450 96),Z5489,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),Z7212,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R (R Z3127 u57 57) u62 62)⟩,⟨⟨Z716,Z4748,Z716,Z716⟩,⟨(R u32 Z1632 32),(R (R Z6054 u21 21) u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2407 48),Z7477,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3441⟩,⟨⟨(R u68 Z1021 68),Z5039,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z1920 u97 97),Z6650,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2671,Z7619,Z2671,Z2671⟩,Z3701⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4066,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1337,Z5343,Z1337,Z1337⟩,⟨Z2158,(R (R Z7107 u21 21) u85 85),Z2158,Z2158⟩,Z2982⟩,⟨⟨Z565,Z4434,Z565,Z565⟩,⟨Z1505,Z5616,Z1505,Z1505⟩,⟨Z2312,Z7249,Z2312,Z2312⟩,(R u126 (R u118 Z3193 118) 126)⟩,⟨⟨(R u75 Z767 75),Z4831,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1723,Z6193,Z1723,Z1723⟩,⟨(R u48 Z2457 48),(R (R Z7506 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3495⟩,⟨⟨(R u118 Z1134 118),Z5072,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1968,Z6910,Z1968,Z1968⟩,⟨(R u113 Z2719 113),(R (R Z7648 u21 21) u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3769,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u118 Z1141 118),Z5093,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1993,Z6943,Z1993,Z1993⟩,⟨(R u118 Z2770 118),(R (R Z7661 u21 21) u85 85),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z320,Z4110,Z320,Z320⟩,⟨Z1342,Z5357,Z1342,Z1342⟩,⟨Z2169,(R (R Z7114 u21 21) u85 85),Z2169,Z2169⟩,(R u126 Z2989 126)⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z4454,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨Z1515,Z5638,Z1515,Z1515⟩,⟨Z2319,Z7268,Z2319,Z2319⟩,Z3222⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4908,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1749,Z6221,Z1749,Z1749⟩,⟨(R u48 Z2466 48),Z7512,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3528⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3847,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1201,Z5143,Z1201,Z1201⟩,⟨Z2019,(R (R Z6972 u21 21) u85 85),Z2019,Z2019⟩,⟨Z2803,(R (R Z7684 u21 21) u85 85),Z2803,Z2803⟩⟩,⟨⟨(R Z375 u4 4),Z4206,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1375,Z5411,Z1375,Z1375⟩,⟨Z2188,Z7135,Z2188,Z2188⟩,Z3032⟩,⟨⟨Z647,Z4578,Z647,Z647⟩,⟨(R u126 (R u96 Z1558 96) 126),Z5693,(R u126 (R u96 Z1558 96) 126),(R u126 (R u96 Z1558 96) 126)⟩,⟨Z2343,Z7416,Z2343,Z2343⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z923,Z4940,Z923,Z923⟩,⟨(R u99 Z1846 99),(R (R Z6403 u21 21) u85 85),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2508 113),Z7550,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3875,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1242 96),Z5224,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),Z7020,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2865,Z7755,Z2865,Z2865⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4282,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1414 32),Z5459,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2234 75),Z7188,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3092⟩,⟨⟨Z678,Z4694,Z678,Z678⟩,⟨(R u96 Z1600 96),Z5751,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7441,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3397⟩,⟨⟨Z990,Z4996,Z990,Z990⟩,⟨Z1879,(R (R Z6489 u21 21) u85 85),Z1879,Z1879⟩,⟨Z2628,Z7591,Z2628,Z2628⟩,Z3665⟩⟩,⟨⟨⟨Z288,Z4006,Z288,Z288⟩,⟨Z1307,Z5272,Z1307,Z1307⟩,⟨Z2121,Z7084,Z2121,Z2121⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z509 u73 73),Z4386,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1458 96),Z5537,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2280 112),Z7224,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u126 Z3135 126)⟩,⟨⟨Z723,Z4763,Z723,Z723⟩,⟨(R u96 Z1644 96),Z6114,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),Z7488,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3452⟩,⟨⟨(R u68 Z1027 68),Z5058,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1931,Z6890,Z1931,Z1931⟩,⟨(R Z2676 u115 115),(R (R Z7633 u21 21) u85 85),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3793,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1172 u21 21),Z5101,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R Z2002 u35 35),(R (R Z6947 u21 21) u85 85),(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u126 (R u118 Z2775 118) 126),(R (R Z7666 u21 21) u85 85),(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩⟩,⟨⟨Z334,Z4130,Z334,Z334⟩,⟨Z1349,Z5377,Z1349,Z1349⟩,⟨Z2176,Z7118,Z2176,Z2176⟩,Z3005⟩,⟨⟨(R u68 Z605 68),Z4510,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u32 Z1520 32),Z5651,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2329,(R (R Z7399 u21 21) u85 85),Z2329,Z2329⟩,Z3235⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4916,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1761 u97 97),Z6298,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2473 112),Z7523,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3553⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3854,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u32 Z1212 32),Z5158,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2023,(R (R Z6978 u21 21) u85 85),Z2023,Z2023⟩,⟨Z2821,Z7689,Z2821,Z2821⟩⟩,⟨⟨(R u68 Z380 68),Z4226,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u75 Z1394 75),Z5434,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u99 Z2217 99),Z7151,(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R Z3046 u115 115)⟩,⟨⟨Z654,Z4606,Z654,Z654⟩,⟨Z1572,Z5716,Z1572,Z1572⟩,⟨Z2347,Z7422,Z2347,Z2347⟩,Z3328⟩,⟨⟨Z932,Z4954,Z932,Z932⟩,⟨(R u99 (R u68 Z1851 68) 99),(R (R Z6449 u21 21) u85 85),(R u99 (R u68 Z1851 68) 99),(R u99 (R u68 Z1851 68) 99)⟩,⟨(R u113 Z2519 113),(R (R Z7568 u21 21) u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3618⟩⟩,⟨⟨⟨Z262,Z3883,Z262,Z262⟩,⟨Z1254,Z5242,Z1254,Z1254⟩,⟨(R u112 Z2071 112),Z7045,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u118 Z2870 118),Z7768,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4310,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1425 32),Z5468,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2247 48),Z7200,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3101 u128 128)⟩,⟨⟨Z697,Z4726,Z697,Z697⟩,⟨(R u96 Z1604 96),Z5943,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7449,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3417⟩,⟨⟨Z1004,Z5007,Z1004,Z1004⟩,⟨(R (R Z1896 u5 5) u33 33),Z6543,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2648,Z7596,Z2648,Z2648⟩,Z3672⟩⟩,⟨⟨⟨Z293,Z4022,Z293,Z293⟩,⟨Z1316,Z5293,Z1316,Z1316⟩,⟨(R (R Z2135 u73 73) u97 97),Z7093,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z2946⟩,⟨⟨(R u75 Z548 75),Z4402,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1485,Z5597,Z1485,Z1485⟩,⟨(R u112 Z2287 112),(R (R Z7231 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3143⟩,⟨⟨Z740,Z4777,Z740,Z740⟩,⟨(R u96 Z1649 96),Z6127,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2432 112),Z7493,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3463⟩,⟨⟨(R u68 Z1034 68),Z5064,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u118 Z1953 118),Z6897,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u49 Z2692 49),(R (R Z7639 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1191,Z5116,Z1191,Z1191⟩,⟨(R u99 Z2009 99),Z6960,(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨(R u126 (R u118 Z2780 118) 126),(R (R Z7671 u21 21) u85 85),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨Z342,Z4154,Z342,Z342⟩,⟨Z1355,Z5384,Z1355,Z1355⟩,⟨Z2180,Z7125,Z2180,Z2180⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z622,Z4526,Z622,Z622⟩,⟨(R u32 Z1531 32),Z5657,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2333,Z7407,Z2333,Z2333⟩,Z3251⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4922,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R Z6353 u21 21) u85 85),(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u112 Z2478 112),Z7528,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3560⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z3861,(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,⟨(R u32 Z1219 32),Z5177,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2035 48),Z6982,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2833,Z7709,Z2833,Z2833⟩⟩,⟨⟨(R u68 Z391 68),Z4242,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u75 Z1400 75),Z5444,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u75 Z2225 75),Z7157,(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3052⟩,⟨⟨(R Z665 u73 73),Z4638,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1576 32),Z5727,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2359 48),(R (R Z7427 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3337⟩,⟨⟨Z941,Z4980,Z941,Z941⟩,⟨Z1856,(R (R Z6461 u21 21) u85 85),Z1856,Z1856⟩,⟨(R u113 Z2551 113),(R (R Z7574 u21 21) u85 85),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3974,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5259,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2079,(R (R Z7070 u21 21) u85 85),Z2079,Z2079⟩,⟨(R u118 Z2882 118),Z7807,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z500,Z4334,Z500,Z500⟩,⟨(R u96 Z1444 96),Z5476,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),Z7205,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3121⟩,⟨⟨Z706,Z4742,Z706,Z706⟩,⟨(R u96 Z1608 96),Z6050,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2404 48),Z7468,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3434⟩,⟨⟨Z1017,Z5016,Z1017,Z1017⟩,⟨Z1912,Z6602,Z1912,Z1912⟩,⟨(R (R Z2652 u50 50) u51 51),Z7611,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3684⟩⟩,⟨⟨⟨Z298,Z4046,Z298,Z298⟩,⟨Z1328,Z5306,Z1328,Z1328⟩,⟨Z2145,Z7100,Z2145,Z2145⟩,(R (R (R Z2971 u50 50) u57 57) u62 62)⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4422,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1499,Z5603,Z1499,Z1499⟩,⟨Z2306,(R (R Z7236 u21 21) u85 85),Z2306,Z2306⟩,(R u126 Z3190 126)⟩,⟨⟨(R u75 Z761 75),Z4805,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1655 96),Z6178,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2436 112),(R (R Z7502 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3488⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5068,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u118 Z1960 118),(R (R Z6905 u21 21) u85 85),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z7644 u21 21) u85 85),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3830,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R Z1196 u85 85),Z5133,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u99 Z2015 99),Z6967,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨Z2791,(R (R Z7676 u21 21) u85 85),Z2791,Z2791⟩⟩,⟨⟨(R Z349 u67 67),Z4190,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1359,Z5398,Z1359,Z1359⟩,⟨Z2184,Z7130,Z2184,Z2184⟩,Z3026⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4542,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1548 96),Z5667,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2339,(R (R Z7411 u21 21) u85 85),Z2339,Z2339⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4927,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1818,Z6390,Z1818,Z1818⟩,⟨(R u112 Z2485 112),Z7542,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3868,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1235 96),Z5197,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),Z6994,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2838 u115 115),Z7729,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z471,Z4262,Z471,Z471⟩,⟨(R u75 Z1405 75),Z5453,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u99 (R u75 Z2230 75) 99),Z7167,(R u99 (R u75 Z2230 75) 99),(R u99 (R u75 Z2230 75) 99)⟩,Z3078⟩,⟨⟨(R Z670 u73 73),Z4670,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1580 32),Z5742,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),(R (R Z7432 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3392⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4985,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u68 Z1863 68),(R (R Z6477 u21 21) u85 85),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7578,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3641⟩⟩,⟨⟨⟨Z282,Z3990,Z282,Z282⟩,⟨(R Z1301 u73 73),Z5263,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7080,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2927 113),Z7817,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z505,Z4370,Z505,Z505⟩,⟨(R u96 Z1451 96),Z5493,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2273 112),(R (R Z7215 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R (R Z3130 u57 57) u62 62)⟩,⟨⟨Z718,Z4751,Z718,Z718⟩,⟨(R u32 Z1633 32),Z6058,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2408 48),Z7478,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3445⟩,⟨⟨Z1022,Z5041,Z1022,Z1022⟩,⟨(R Z1922 u97 97),Z6701,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2672,Z7622,Z2672,Z2672⟩,Z3703⟩⟩,⟨⟨⟨Z308,Z4070,Z308,Z308⟩,⟨Z1338,Z5347,Z1338,Z1338⟩,⟨Z2159,(R (R Z7108 u21 21) u85 85),Z2159,Z2159⟩,(R u126 Z2984 126)⟩,⟨⟨(R (R Z586 u4 4) u11 11),Z4438,(R (R Z586 u4 4) u11 11),(R (R Z586 u4 4) u11 11)⟩,⟨Z1508,Z5619,Z1508,Z1508⟩,⟨Z2313,Z7250,Z2313,Z2313⟩,(R u126 (R u118 Z3201 118) 126)⟩,⟨⟨(R u75 Z768 75),Z4854,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6194,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R (R Z7508 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3496⟩,⟨⟨(R u118 Z1137 118),Z5077,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1969 118),Z6915,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u113 Z2724 113),(R (R Z7649 u21 21) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),Z3771,(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97)⟩,⟨(R Z1142 u85 85),Z5095,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1997,Z6944,Z1997,Z1997⟩,⟨(R u126 (R u118 Z2771 118) 126),(R (R Z7663 u21 21) u85 85),(R u126 (R u118 Z2771 118) 126),(R u126 (R u118 Z2771 118) 126)⟩⟩,⟨⟨Z328,Z4118,Z328,Z328⟩,⟨Z1343,Z5363,Z1343,Z1343⟩,⟨Z2170,(R (R Z7115 u21 21) u85 85),Z2170,Z2170⟩,(R u126 Z2991 126)⟩,⟨⟨(R u75 Z595 75),Z4466,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R Z1516 u85 85),Z5640,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2326,Z7269,Z2326,Z2326⟩,Z3232⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4910,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1752,Z6222,Z1752,Z1752⟩,⟨(R u48 Z2469 48),Z7514,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3848,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u32 Z1203 32),Z5144,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u99 Z2020 99),(R (R Z6974 u21 21) u85 85),(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨Z2807,(R (R Z7685 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨Z377,Z4210,Z377,Z377⟩,⟨(R Z1385 u11 11),Z5422,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2189,Z7136,Z2189,Z2189⟩,Z3035⟩,⟨⟨Z648,Z4590,Z648,Z648⟩,⟨(R u96 Z1559 96),Z5697,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2344,Z7419,Z2344,Z2344⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z926,Z4946,Z926,Z926⟩,⟨(R u99 Z1847 99),Z6418,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2510 113),Z7551,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3615⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3880,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1244 96),Z5230,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),Z7039,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2866 u54 54),Z7758,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4294,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1419 32),Z5463,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u99 (R u75 Z2235 75) 99),(R (R Z7190 u21 21) u85 85),(R u99 (R u75 Z2235 75) 99),(R u99 (R u75 Z2235 75) 99)⟩,Z3094⟩,⟨⟨Z679,Z4706,Z679,Z679⟩,⟨(R u96 Z1601 96),Z5768,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),Z7442,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3399⟩,⟨⟨Z991,Z4997,Z991,Z991⟩,⟨Z1885,Z6525,Z1885,Z1885⟩,⟨Z2645,Z7593,Z2645,Z2645⟩,Z3666⟩⟩,⟨⟨⟨Z289,Z4010,Z289,Z289⟩,⟨Z1312,Z5277,Z1312,Z1312⟩,⟨(R (R Z2131 u73 73) u97 97),Z7085,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u113 Z2936 113)⟩,⟨⟨(R Z510 u73 73),Z4390,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1463,Z5561,Z1463,Z1463⟩,⟨(R u112 Z2281 112),(R (R Z7227 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u126 Z3137 126)⟩,⟨⟨Z724,Z4769,Z724,Z724⟩,⟨(R u96 Z1645 96),Z6115,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),(R (R Z7489 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3455⟩,⟨⟨Z1028,Z5060,Z1028,Z1028⟩,⟨(R Z1948 u54 54),Z6891,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2677 u115 115),(R (R Z7635 u21 21) u85 85),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3794,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1173,Z5106,Z1173,Z1173⟩,⟨(R u99 Z2004 99),Z6948,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u118 Z2776 118),(R (R Z7667 u21 21) u85 85),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z335,Z4134,Z335,Z335⟩,⟨Z1352,Z5381,Z1352,Z1352⟩,⟨Z2177,Z7120,Z2177,Z2177⟩,Z3006⟩,⟨⟨(R u68 Z606 68),Z4514,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u32 Z1521 32),Z5653,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2330,Z7401,Z2330,Z2330⟩,Z3236⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4918,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1762 u97 97),(R (R Z6301 u21 21) u85 85),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2474 112),Z7524,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3555⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3855,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u32 Z1215 32),Z5160,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2027,(R (R Z6979 u21 21) u85 85),Z2027,Z2027⟩,⟨Z2822,Z7690,Z2822,Z2822⟩⟩,⟨⟨Z382,Z4230,Z382,Z382⟩,⟨(R u75 Z1396 75),Z5436,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u75 Z2219 75),Z7154,(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R Z3047 u115 115)⟩,⟨⟨Z658,Z4618,Z658,Z658⟩,⟨(R u32 Z1573 32),Z5719,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2349 48),(R (R Z7423 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3331⟩,⟨⟨Z933,Z4959,Z933,Z933⟩,⟨(R u99 Z1852 99),(R (R Z6450 u21 21) u85 85),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u115 115),(R (R Z7570 u21 21) u85 85),(R (R u113 (R Z2521 u97 97) 113) u115 115),(R (R u113 (R Z2521 u97 97) 113) u115 115)⟩,Z3619⟩⟩,⟨⟨⟨Z263,Z3884,Z263,Z263⟩,⟨Z1255,Z5247,Z1255,Z1255⟩,⟨(R u112 Z2073 112),Z7046,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2872,Z7799,Z2872,Z2872⟩⟩,⟨⟨Z497,Z4314,Z497,Z497⟩,⟨(R u32 Z1430 32),Z5472,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2248 48),Z7201,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3103 u128 128)⟩,⟨⟨Z702,Z4733,Z702,Z702⟩,⟨(R u96 Z1605 96),Z5951,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2401,Z7450,Z2401,Z2401⟩,Z3418⟩,⟨⟨(R Z1010 u4 4),Z5011,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6557,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7605,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3675⟩⟩,⟨⟨⟨Z295,Z4030,Z295,Z295⟩,⟨Z1317,Z5298,Z1317,Z1317⟩,⟨Z2136,Z7094,Z2136,Z2136⟩,(R (R (R Z2967 u50 50) u57 57) u62 62)⟩,⟨⟨(R u75 Z557 75),Z4406,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1489,Z5598,Z1489,Z1489⟩,⟨Z2295,(R (R Z7232 u21 21) u85 85),Z2295,Z2295⟩,Z3146⟩,⟨⟨(R Z747 u11 11),Z4778,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1650 96),Z6154,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2433 112),Z7494,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3464⟩,⟨⟨(R u68 Z1035 68),Z5065,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1955,Z6899,Z1955,Z1955⟩,⟨(R u49 Z2693 49),(R (R Z7640 u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1192,Z5120,Z1192,Z1192⟩,⟨(R u99 Z2010 99),Z6961,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R u118 Z2783 118),(R (R Z7672 u21 21) u85 85),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z346,Z4158,Z346,Z346⟩,⟨Z1356,Z5385,Z1356,Z1356⟩,⟨Z2181,Z7126,Z2181,Z2181⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨Z628,Z4530,Z628,Z628⟩,⟨(R u32 Z1533 32),Z5658,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2334,Z7408,Z2334,Z2334⟩,Z3252⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4923,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z6357,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2480 112),Z7529,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3561⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z3863,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,⟨(R u32 Z1221 32),Z5183,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),Z6985,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2834 u115 115),Z7710,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R u68 Z392 68),Z4250,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1401,Z5445,Z1401,Z1401⟩,⟨(R u99 Z2226 99),Z7160,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3054⟩,⟨⟨(R Z666 u73 73),Z4646,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1577 32),Z5733,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2361 48),(R (R Z7428 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3339⟩,⟨⟨(R u3 Z944 3),Z4981,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u68 Z1857 68),(R (R Z6463 u21 21) u85 85),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2552 113),(R (R Z7575 u21 21) u85 85),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3635⟩⟩,⟨⟨⟨Z275,Z3978,Z275,Z275⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5260,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2083,Z7072,Z2083,Z2083⟩,⟨(R Z2891 u128 128),Z7813,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z501,Z4338,Z501,Z501⟩,⟨(R u96 Z1445 96),Z5480,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2260 48),Z7207,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3125⟩,⟨⟨Z714,Z4744,Z714,Z714⟩,⟨Z1624,Z6051,Z1624,Z1624⟩,⟨(R u48 Z2405 48),Z7471,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3437⟩,⟨⟨(R u68 Z1018 68),Z5020,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R Z1918 u97 97),Z6641,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2668,Z7615,Z2668,Z2668⟩,Z3697⟩⟩,⟨⟨⟨Z299,Z4050,Z299,Z299⟩,⟨Z1330,Z5331,Z1330,Z1330⟩,⟨Z2146,Z7103,Z2146,Z2146⟩,(R u126 Z2973 126)⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4426,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨Z1502,Z5607,Z1502,Z1502⟩,⟨Z2308,(R (R Z7237 u21 21) u85 85),Z2308,Z2308⟩,(R u126 Z3191 126)⟩,⟨⟨(R u75 Z762 75),Z4817,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z6185 u21 21) u85 85),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u112 Z2437 112),(R (R Z7504 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3489⟩,⟨⟨(R Z1121 u54 54),Z5069,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 Z1962 118),Z6906,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z7645 u21 21) u85 85),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u68 Z178 68),Z3831,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R Z1197 u85 85),Z5138,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u99 Z2016 99),Z6968,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z2795,(R (R Z7677 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨(R Z351 u67 67),Z4194,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1360,Z5402,Z1360,Z1360⟩,⟨Z2185,Z7131,Z2185,Z2185⟩,Z3028⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4550,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u126 (R u96 Z1549 96) 126),Z5671,(R u126 (R u96 Z1549 96) 126),(R u126 (R u96 Z1549 96) 126)⟩,⟨Z2340,Z7412,Z2340,Z2340⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4930,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1843 u4 4) u35 35),Z6393,(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,⟨(R (R u112 Z2487 112) u128 128),Z7544,(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3869,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1236 96),Z5203,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),Z6999,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2839 u115 115),Z7742,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z472,Z4270,Z472,Z472⟩,⟨(R u75 Z1406 75),Z5454,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u75 Z2231 75),Z7169,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3080⟩,⟨⟨Z671,Z4674,Z671,Z671⟩,⟨(R u32 Z1581 32),Z5743,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R (R Z7433 u21 21) u85 85),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3393⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4990,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1871,(R (R Z6481 u21 21) u85 85),Z1871,Z1871⟩,⟨(R u113 Z2556 113),Z7580,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3654⟩⟩,⟨⟨⟨Z283,Z3994,Z283,Z283⟩,⟨(R Z1304 u73 73),Z5264,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7081,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2928 113),Z7829,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z506 u73 73),Z4374,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1452 96),Z5494,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2274 112),Z7217,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3131 u57 57)⟩,⟨⟨Z719,Z4754,Z719,Z719⟩,⟨(R u32 Z1638 32),Z6074,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2409 48),Z7485,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3446⟩,⟨⟨(R u68 Z1023 68),Z5044,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R Z1923 u97 97),Z6884,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2673,Z7627,Z2673,Z2673⟩,Z3704⟩⟩,⟨⟨⟨Z309,Z4078,Z309,Z309⟩,⟨Z1339,Z5351,Z1339,Z1339⟩,⟨Z2164,(R (R Z7110 u21 21) u85 85),Z2164,Z2164⟩,(R u126 Z2985 126)⟩,⟨⟨(R Z588 u11 11),Z4442,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1511,Z5624,Z1511,Z1511⟩,⟨Z2314,Z7253,Z2314,Z2314⟩,(R u126 (R u118 Z3202 118) 126)⟩,⟨⟨Z774,Z4868,Z774,Z774⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6205,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2461 48),(R (R Z7509 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3506⟩,⟨⟨Z1138,Z5090,Z1138,Z1138⟩,⟨Z1972,Z6932,Z1972,Z1972⟩,⟨(R u126 (R u118 Z2762 118) 126),(R (R Z7650 u21 21) u85 85),(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29445 ok29445)
