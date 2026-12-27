import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s15226 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 137452242026508) (lf 90119) (lf 90119)) (lf 13826064583) (lf 1153058410180837560) (lf 8043699237328807100446)) (node (node (lf 100066162573463) (lf 9224281846451064619030) (lf 100066162573463) (lf 100066162573463)) (lf 1744981) (lf 3408153) (lf 9372026969911710318676)) (node (node (lf 1433647) (lf 137455463252004) (lf 1433647) (lf 1433647)) (lf 14832853205) (lf 3408225) (lf 141304022384676)) (node (node (lf 67623924949019) (lf 1108019662308671562) (lf 67623924949019) (lf 67623924949019)) (lf 139104396091597) (lf 6420178592157042720796) (lf 134148203511816))) (node (node (node (lf 614411) (lf 108861180821518) (lf 614411) (lf 614411)) (lf 128657491869899) (lf 9372076526007534436538) (lf 9371864818334892130348)) (node (node (lf 10404224882845128286218) (lf 135251876003866) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 118211661586583) (lf 3227941) (lf 137449758998536)) (node (node (lf 102816619602099) (lf 9224281861844227407922) (lf 102816619602099) (lf 102816619602099)) (lf 14967038111) (lf 3424633) (lf 115462009790546)) (node (lf 4094009373) (lf 1040431) (lf 9297933718055750565916) (lf 137452242026504))) (node (node (node (lf 113261375897743) (lf 134149948997646) (lf 113261375897743) (lf 113261375897743)) (lf 6375989263) (lf 2105473) (lf 9372080995515052818484)) (node (node (lf 999887088878010510) (lf 15838576666) (lf 999887088878010510) (lf 999887088878010510)) (lf 14564368585) (lf 3350935) (lf 801729253887852558)) (node (node (lf 1396149973103861810) (lf 1062960569982206020) (lf 1396149973103861810) (lf 1396149973103861810)) (lf 2105567) (lf 3383707) (lf 1157554860700041298)) (node (lf 12819325111) (lf 68727597867093) (lf 8043681221830785957916) (lf 909809593067159564))) (node (node (node (lf 1745077) (lf 1107983374934753302) (lf 1745077) (lf 1745077)) (lf 16174948559) (lf 3326211) (lf 9150566947541339553850)) (node (node (lf 12215238824) (lf 115462009143332) (lf 12215238824) (lf 12215238824)) (lf 9224371956933029675210) (lf 3260747) (lf 111061479538714)) (node (node (lf 8120639529) (lf 15839314028) (lf 8120639529) (lf 8120639529)) (lf 16376496357) (lf 9371783738148436525072) (lf 4563501064)) (node (lf 1564833) (lf 140204444672215) (lf 6862972508620426952734) (lf 945853783786012684)))) (node (node (node (node (lf 1543626759) (lf 135253486813196) (lf 1543626759) (lf 1543626759)) (lf 1477229061658452036) (lf 68727731871803) (lf 9150566932148176764958)) (node (node (lf 117659959279767) (lf 1108019658819010582) (lf 117659959279767) (lf 117659959279767)) (lf 14564368595) (lf 3244315) (lf 9372063014101892137072)) (node (node (lf 104465417232526) (lf 1062947375842623538) (lf 104465417232526) (lf 104465417232526)) (lf 14832804045) (lf 3539297) (lf 17248436274)) (node (node (lf 104466222637234) (lf 137454792163436) (lf 104466222637234) (lf 104466222637234)) (lf 139104127590573) (lf 7600770212876601507868) (lf 108863596937224))) (node (node (node (lf 42334217805837) (lf 9529753614) (lf 42334217805837) (lf 42334217805837)) (lf 42336231399437) (lf 114852675792889672658419772) (lf 8043618181331607306286)) (node (node (lf 33537051025421) (lf 137447141310490) (lf 33537051025421) (lf 33537051025421)) (lf 8191327264458147414166) (lf 3244331) (lf 10804822028)) (node (node (lf 133053390684339) (lf 134152364916786) (lf 133053390684339) (lf 133053390684339)) (lf 778329) (lf 3219847) (lf 129755660689516)) (node (lf 12685107357) (lf 1153054011597390000) (lf 9371729701549977747484) (lf 1098989367538040840))) (node (node (node (lf 44531361898505) (lf 10066542614) (lf 44531361898505) (lf 44531361898505)) (lf 113813078204559) (lf 1056881) (lf 9371900852629469298742)) (node (node (lf 270367) (lf 137455463251994) (lf 270367) (lf 270367)) (lf 1794139) (lf 3473729) (lf 17248141326)) (node (node (lf 12819292339) (lf 16375513156) (lf 12819292339) (lf 12819292339)) (lf 2105565) (lf 5829873768000938803216) (lf 17248911468)) (node (lf 12819226783) (lf 139104933028053) (lf 8043744272225569259548) (lf 97859890528268))) (node (node (node (lf 30238650343447) (lf 945838390623371286) (lf 30238650343447) (lf 30238650343447)) (lf 14027399313) (lf 3482023) (lf 9298239979323086733370)) (node (node (lf 1384489) (lf 945866977925742628) (lf 1384489) (lf 1384489)) (lf 1126020867820241098) (lf 3457357) (lf 141303082745882)) (node (node (lf 12416639129) (lf 135256306401396) (lf 12416639129) (lf 12416639129)) (lf 137454793089226) (lf 6862891440528599253016) (lf 801718802353078280)) (node (lf 2105533) (lf 135805995245751) (lf 6863008537417445982238) (lf 1125997771565187084)))) (node (node (node (node (lf 1812045835) (lf 16375513100) (lf 1812045835) (lf 1812045835)) (lf 1486237360156401674) (lf 140204713140467) (lf 8043618178033072422952)) (node (node (lf 10330573028833030774792) (lf 111055640756250) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1098999269854716114) (lf 3391773) (lf 10804625416)) (node (node (lf 11879702701) (lf 945864785345003570) (lf 11879702701) (lf 11879702701)) (lf 6376087583) (lf 3408241) (lf 1125997774183022642)) (node (lf 137451571470514) (lf 9298226494919463764140) (lf 8855148809891132719132) (lf 13288112136))) (node (node (node (lf 43432789811215) (lf 108861181165582) (lf 43432789811215) (lf 43432789811215)) (lf 100344827939109294114947084) (lf 139105067245805) (lf 8855392014166615818286)) (node (node (lf 120958896832669) (lf 129755660517402) (lf 120958896832669) (lf 120958896832669)) (lf 5973401625) (lf 3162419) (lf 1318924)) (node (node (lf 64324987412517) (lf 1126035158719217714) (lf 64324987412517) (lf 64324987412517)) (lf 729169) (lf 3342715) (lf 945866983227408458)) (node (lf 4228341807) (lf 16443662515) (lf 9371765730346996776988) (lf 15838576648))) (node (node (node (lf 82209907429036952849055752) (lf 1098960780235407382) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 999913480378695822) (lf 2105585) (lf 8043681238323460374586)) (node (node (lf 1319071) (lf 11945787428) (lf 1319071) (lf 1319071)) (lf 67626072694859) (lf 3178821) (lf 10805755926)) (node (node (lf 16577388695) (lf 945866985710436426) (lf 16577388695) (lf 16577388695)) (lf 2105553) (lf 6346391609265000529936) (lf 17249026170)) (node (lf 499769) (lf 139104664461493) (lf 9371927859933582409756) (lf 137447140966412))) (node (node (node (lf 47832447049751) (lf 13288783894) (lf 47832447049751) (lf 47832447049751)) (lf 185823505580115) (lf 3211535) (lf 8855419052257054507084)) (node (node (lf 163831125229578) (lf 1126010965704917028) (lf 163831125229578) (lf 163831125229578)) (lf 8389369947) (lf 3227987) (lf 137449758998554)) (node (node (lf 16711622825) (lf 8707809069770579001418) (lf 16711622825) (lf 16711622825)) (lf 62129722466349) (lf 8043492068447412797464) (lf 213000)) (node (lf 2105521) (lf 1117028513516011702) (lf 7822257243650597011486) (lf 557068)))) (node (node (node (node (lf 122891) (lf 135256305729548) (lf 122891) (lf 122891)) (lf 129207314784459) (lf 9372081034555501134010) (lf 7527109346167288709164)) (node (node (lf 50029725442059) (lf 97861098684442) (lf 50029725442059) (lf 50029725442059)) (lf 119311441748167) (lf 3359007) (lf 10804822024)) (node (node (lf 1466419) (lf 7748542335944778924082) (lf 1466419) (lf 1466419)) (lf 14967070935) (lf 3539313) (lf 2105412)) (node (lf 4094124061) (lf 925743) (lf 8043537106642709839900) (lf 111063962566664))) (node (node (node (lf 95668115996815) (lf 111060204470286) (lf 95668115996815) (lf 95668115996815)) (lf 129757137731789) (lf 9445872510601273245884) (lf 9372080992216517935150)) (node (node (lf 52228882915351) (lf 13556596762) (lf 52228882915351) (lf 52228882915351)) (lf 5973286937) (lf 3326259) (lf 137449758998540)) (node (node (lf 16443154611) (lf 16510402628) (lf 16443154611) (lf 16443154611)) (lf 106390194915959185433296928) (lf 3441021) (lf 1098989370558283850)) (node (lf 8523341879) (lf 16846315731) (lf 8855274910680699322396) (lf 108861180723212))) (node (node (node (lf 12147990681) (lf 7453286328980669349910) (lf 12147990681) (lf 12147990681)) (lf 5436416017) (lf 3252619) (lf 9298086856935755857978)) (node (node (lf 160531650773029) (lf 111055641018404) (lf 160531650773029) (lf 160531650773029)) (lf 121510733439179) (lf 3342661) (lf 97867339808794)) (node (node (lf 8120639543) (lf 1126010970805583946) (lf 8120639543) (lf 8120639543)) (lf 1990885) (lf 6862963493724590800912) (lf 1126034058066739316)) (node (lf 96718788214909369626001440) (lf 9298276040563618382004) (lf 8043537107742221467678) (lf 16509075468))) (node (node (node (lf 100615985504407) (lf 7748542320551616135190) (lf 100615985504407) (lf 100615985504407)) (lf 119861130461395) (lf 3457297) (lf 9298140911126400680014)) (node (node (lf 12617908397) (lf 15838576676) (lf 12617908397) (lf 12617908397)) (lf 6241820701) (lf 3391829) (lf 2105380)) (node (node (lf 67624059232283) (lf 134153975529546) (lf 67624059232283) (lf 67624059232283)) (lf 132507057873101) (lf 7527109335172172431384) (lf 111055640756232)) (node (lf 178125984563269) (lf 1693423836756377656) (lf 9150422816960100646942) (lf 1622028))))) (node (node (node (node (node (lf 17314168838) (lf 945866977925742604) (lf 17314168838) (lf 17314168838)) (lf 14362935495) (lf 2056315) (lf 8043735266125826129950)) (node (node (lf 117658348617879) (lf 1108000967121059862) (lf 117658348617879) (lf 117658348617879)) (lf 64327135158341) (lf 3424537) (lf 9372026971011221946454)) (node (node (lf 385039) (lf 108863597084722) (lf 385039) (lf 385039)) (lf 14832853197) (lf 3440993) (lf 108863597846578)) (node (node (lf 8254873627) (lf 1126035160329830474) (lf 8254873627) (lf 8254873627)) (lf 139104396091565) (lf 6641539521041959993372) (lf 16509075464))) (node (node (node (lf 24740957921293) (lf 945833992576516110) (lf 24740957921293) (lf 24740957921293)) (lf 1679437) (lf 2072701) (lf 9371927868729675431980)) (node (node (lf 10404369013426366930954) (lf 1125997771565187098) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 135804116164759) (lf 3309861) (lf 88520215609356)) (node (node (lf 133602945179827) (lf 8707809056576439468082) (lf 133602945179827) (lf 133602945179827)) (lf 17114587343) (lf 3449251) (lf 1622177)) (node (lf 8389107757) (lf 647215) (lf 9371720694350722990108) (lf 945866977925742600))) (node (node (node (lf 9346855575561) (lf 16509943822) (lf 9346855575561) (lf 9346855575561)) (lf 12322848423588720623630) (lf 1056895) (lf 8043618185729653817398)) (node (node (lf 999903581619609750) (lf 16375513114) (lf 999903581619609750) (lf 999903581619609750)) (lf 16711885001) (lf 3375425) (lf 88520216051726)) (node (node (lf 11437260579666835947542) (lf 135253486813252) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1826977) (lf 3506559) (lf 1157559258746617938)) (node (lf 12819325103) (lf 68727597867061) (lf 8043699236229295472668) (lf 945838390622994444))) (node (node (node (lf 116560313417880) (lf 9224173760060007530518) (lf 116560313417880) (lf 116560313417880)) (lf 14027448465) (lf 3350935) (lf 9298140900131284402234)) (node (node (lf 1425576) (lf 1622052) (lf 1425576) (lf 1425576)) (lf 999920078253867210) (lf 3293515) (lf 1318938)) (node (node (lf 8120639513) (lf 16376184948) (lf 8120639513) (lf 8120639513)) (lf 16846266603) (lf 9372026932528314974224) (lf 13287653384)) (node (lf 2105535) (lf 140204444672183) (lf 8043564129339985739806) (lf 11945787404)))) (node (node (node (node (lf 13745036271623) (lf 14093533196) (lf 13745036271623) (lf 13745036271623)) (lf 14497218761) (lf 69827243499579) (lf 9298140884738121613342)) (node (node (lf 1253401) (lf 1126035156840169494) (lf 1253401) (lf 1253401)) (lf 134705007206611) (lf 3277083) (lf 9372081028500401651824)) (node (node (lf 3288702993) (lf 135251876151346) (lf 3288702993) (lf 3288702993)) (lf 6376087639) (lf 3244397) (lf 1157554858552557618)) (node (node (lf 1126004373065261234) (lf 137455329034356) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 139104127393965) (lf 7822131141761518780444) (lf 909824986230177800))) (node (node (node (lf 9887797121271134789642) (lf 1125977980355772430) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 59928551710733) (lf 114852675792889672658288700) (lf 8855274920576303972398)) (node (node (lf 51129237069837) (lf 111063962566682) (lf 51129237069837) (lf 51129237069837)) (lf 9076798002144061571222) (lf 3260715) (lf 97867339808780)) (node (node (lf 133053390700723) (lf 16510238770) (lf 133053390700723) (lf 133053390700723)) (lf 778321) (lf 3244411) (lf 141303620354164)) (node (lf 12685058221) (lf 16577896691) (lf 8043591149838238384156) (lf 135253486813192))) (node (node (node (lf 44531361882121) (lf 801723200399769622) (lf 44531361882121) (lf 44531361882121)) (lf 122609439662223) (lf 2105599) (lf 9372026953419035902006)) (node (node (lf 270365) (lf 97861098684452) (lf 270365) (lf 270365)) (lf 51133398212635) (lf 3506497) (lf 1062938032275816462)) (node (node (lf 12282388631) (lf 2015300) (lf 12282388631) (lf 12282388631)) (lf 1810593) (lf 6862891436130552741904) (lf 17248977012)) (node (lf 17114325167) (lf 139104933028021) (lf 8855419025868775440412) (lf 13287768076))) (node (node (node (lf 47830836387863) (lf 135249997103126) (lf 47830836387863) (lf 47830836387863)) (lf 1728595) (lf 3514795) (lf 9372026955618059157562)) (node (node (lf 12349472937) (lf 13556596772) (lf 12349472937) (lf 12349472937)) (lf 1126021967331868874) (lf 3539277) (lf 134151224066074)) (node (node (lf 16711622839) (lf 1126034060549767284) (lf 16711622839) (lf 16711622839)) (lf 1941613) (lf 7526974227183351070744) (lf 82465788182536)) (node (lf 1515681) (lf 140204310192311) (lf 8043600158137004769310) (lf 13288112140)))) (node (node (node (node (lf 106507) (lf 2015244) (lf 106507) (lf 106507)) (lf 1486237360290619402) (lf 140204713140459) (lf 9298239969427482083368)) (node (node (lf 972878685320454294) (lf 115454224138266) (lf 972878685320454294) (lf 972878685320454294)) (lf 1761367) (lf 3440925) (lf 17247076360)) (node (node (lf 11879702697) (lf 13289013298) (lf 11879702697) (lf 11879702697)) (lf 8523604055) (lf 3441009) (lf 1157562555134066738)) (node (lf 137451705688242) (lf 9298240007367613317292) (lf 9150296715071022415900) (lf 111055641018376))) (node (node (node (lf 81604190059559036492267526) (lf 9530015758) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1062970472298815690) (lf 9445872513900345131196) (lf 9371900848231422787630)) (node (node (lf 1302559) (lf 134153707094042) (lf 1302559) (lf 1302559)) (lf 8120901717) (lf 3227955) (lf 2105356)) (node (node (lf 11363716799950966136882) (lf 1622084) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 1056857) (lf 3375485) (lf 13557309514)) (node (lf 4228341791) (lf 16846348531) (lf 7379535384781250838556) (lf 16375513096))) (node (node (node (lf 114910844559503) (lf 135249996840982) (lf 114910844559503) (lf 114910844559503)) (lf 5436465169) (lf 3162371) (lf 8043699252721969889338)) (node (node (lf 1319069) (lf 135251876003876) (lf 1319069) (lf 1319069)) (lf 50033349713947) (lf 3227973) (lf 17248206870)) (node (node (lf 9076653869361651925142) (lf 13557612618) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1712289) (lf 6862900443329807499280) (lf 1157559260491448428)) (node (lf 499761) (lf 139104664330421) (lf 9372026939125384740892) (lf 13287849996))) (node (node (node (lf 47832446984199) (lf 1062958373777801238) (lf 47832446984199) (lf 47832446984199)) (lf 185823505596499) (lf 3244303) (lf 9298239989218691383372)) (node (node (lf 3020201997) (lf 14093533220) (lf 3020201997) (lf 3020201997)) (lf 6241869853) (lf 3277139) (lf 141304022384666)) (node (node (lf 16711622809) (lf 9002956974950468698186) (lf 16711622809) (lf 16711622809)) (lf 68726792233005) (lf 6862963498122637312024) (lf 134148203429896)) (node (lf 2105505) (lf 1144050661371592886) (lf 7896044219945569435678) (lf 16509337612)))) (node (node (node (node (lf 5033287691) (lf 137455463251980) (lf 5033287691) (lf 5033287691)) (lf 119860593524939) (lf 9372081034555501002938) (lf 8043618180232095678508)) (node (node (lf 50031738724379) (lf 108863596937242) (lf 50031738724379) (lf 50031738724379)) (lf 135804250415303) (lf 3408159) (lf 13288873992)) (node (node (lf 168228903354419) (lf 111062620389426) (lf 168228903354419) (lf 168228903354419)) (lf 14967070927) (lf 3342709) (lf 129753177489476)) (node (lf 8389107771) (lf 8523751503) (lf 6862963500321660567580) (lf 1622024))) (node (node (node (lf 113260302041231) (lf 115458251046926) (lf 113260302041231) (lf 113260302041231)) (lf 1695823) (lf 14093889002893577273406) (lf 9371765743541136310324)) (node (node (lf 34636696870927) (lf 14093533210) (lf 34636696870927) (lf 34636696870927)) (lf 8120901657) (lf 3391797) (lf 141304022384652)) (node (node (lf 1098981675520925874) (lf 137452242026564) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 1827037) (lf 3506557) (lf 135253486813217)) (node (lf 4228243487) (lf 16846315699) (lf 9150422815860589019164) (lf 9529573388))) (node (node (node (lf 14295474329) (lf 7748434234160559046678) (lf 14295474329) (lf 14295474329)) (lf 7583965201) (lf 3260675) (lf 9371873833230728282170)) (node (node (lf 160532187643941) (lf 557092) (lf 160532187643941) (lf 160532187643941)) (lf 138003542139091) (lf 3457353) (lf 141299189956634)) (node (node (lf 3825639449) (lf 14094483538) (lf 3825639449) (lf 3825639449)) (lf 1990891) (lf 9371720687753653223440) (lf 1157562559563251828)) (node (lf 1564861) (lf 9298276040562678857908) (lf 6862963501421172195358) (lf 97861098684428))) (node (node (node (lf 118208171548823) (lf 111060741341206) (lf 118208171548823) (lf 118208171548823)) (lf 133055269994707) (lf 3490065) (lf 9371927887421373104206)) (node (node (lf 129754989985965) (lf 16375513124) (lf 129754989985965) (lf 129754989985965)) (lf 8389369933) (lf 3424597) (lf 141303082745892)) (node (node (lf 4228341787) (lf 16510435402) (lf 4228341787) (lf 4228341787)) (lf 132507057873069) (lf 8043618169236979400728) (lf 115454224138248)) (node (lf 178126521434181) (lf 13872528070710125068344) (lf 9297996769550045495326) (lf 129755660517388))))) (node (node (node (node (node (lf 1006706695) (lf 13556596748) (lf 1006706695) (lf 1006706695)) (lf 14362984647) (lf 69827377979483) (lf 8043744273325080887326)) (node (node (lf 117659959230615) (lf 16510009366) (lf 117659959230615) (lf 117659959230615)) (lf 12544308438262711230546) (lf 3490073) (lf 9372026973210245202010)) (node (node (lf 11879702671) (lf 945853783786160178) (lf 11879702671) (lf 11879702671)) (lf 16980353243) (lf 3490145) (lf 909824992068845618)) (node (node (lf 138001394393267) (lf 16510500946) (lf 138001394393267) (lf 138001394393267)) (lf 132507057627309) (lf 6862900449926877265948) (lf 137447141048328))) (node (node (node (lf 42333143965709) (lf 9529671694) (lf 42333143965709) (lf 42333143965709)) (lf 44535388921925) (lf 68727732084845) (lf 9372026947921477763116)) (node (node (lf 10404369013426501148682) (lf 13288112154) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 135804653068487) (lf 3326245) (lf 10804740108)) (node (node (lf 1089973376620331187) (lf 1108000969000108082) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 14966972575) (lf 3473785) (lf 2105542)) (node (lf 8389107741) (lf 13577380161132188794928) (lf 6862972507520915324956) (lf 13556596744))) (node (node (node (lf 44531361898509) (lf 137448483930126) (lf 44531361898509) (lf 44531361898509)) (lf 114912858267791) (lf 1056893) (lf 9371783759039157452854)) (node (node (lf 999903581619609742) (lf 2015258) (lf 999903581619609742) (lf 999903581619609742)) (lf 14564270233) (lf 3408193) (lf 945844441963970574)) (node (node (lf 12416639155) (lf 135254023749700) (lf 12416639155) (lf 12416639155)) (lf 1810649) (lf 3539327) (lf 135254024396882)) (node (lf 12819292319) (lf 1675407239156768852) (lf 8043708243428550230044) (lf 10066509836))) (node (node (node (lf 1237015) (lf 108861718036502) (lf 1237015) (lf 1237015)) (lf 14027432137) (lf 3416479) (lf 9371927876426256826426)) (node (node (lf 1491112) (lf 129755660517412) (lf 1491112) (lf 1491112)) (lf 1126021967399051474) (lf 3342667) (lf 2105370)) (node (node (lf 12416639157) (lf 2015430) (lf 12416639157) (lf 12416639157)) (lf 15906726091) (lf 9372080975723843518480) (lf 115454223941640)) (node (lf 1548465) (lf 136905775308983) (lf 6862999530218191224862) (lf 1062947375842476044)))) (node (node (node (node (lf 22541666230281) (lf 135254023749644) (lf 22541666230281) (lf 22541666230281)) (lf 1663051) (lf 1702428837122097210) (lf 9371927861033094037534)) (node (node (lf 10330573028833030774806) (lf 97859890610202) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 14832804051) (lf 3293467) (lf 10805583884)) (node (node (lf 3288670225) (lf 1125997771565334578) (lf 3288670225) (lf 3288670225)) (lf 6376087631) (lf 3342701) (lf 1157559256599134258)) (node (node (lf 1126004373065261234) (lf 16779231354) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 9298240007368016167084) (lf 7895918118056491204636) (lf 945853783786012680))) (node (node (node (lf 1171471) (lf 7748434229762512535566) (lf 1171471) (lf 1171471)) (lf 44535388872717) (lf 114852675792889672121417788) (lf 9297996778346138517550)) (node (node (lf 10478164998020239958042) (lf 115462009143322) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 5973401685) (lf 3309867) (lf 10805084172)) (node (node (lf 1482805) (lf 137450899849266) (lf 1482805) (lf 1482805)) (lf 761945) (lf 3277179) (lf 16510402721)) (node (lf 16980091061) (lf 16846332147) (lf 6863008536317934354460) (lf 14093533192))) (node (node (node (lf 82209907429036952849072140) (lf 909809593067274262) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 999913480378728646) (lf 2105597) (lf 9372062982216054931510)) (node (node (lf 270361) (lf 909824986230177828) (lf 270361) (lf 270361)) (lf 52232909905947) (lf 3522881) (lf 135250735906830)) (node (node (lf 16577388723) (lf 135255768793156) (lf 16577388723) (lf 16577388723)) (lf 2105561) (lf 8043483056850111528976) (lf 2105590)) (node (lf 516157) (lf 136905641074869) (lf 9150566931048665137180) (lf 111055640674316))) (node (node (node (lf 30238650327047) (lf 909835986446925846) (lf 30238650327047) (lf 30238650327047)) (lf 50033618231379) (lf 3547567) (lf 9372080998813587701818)) (node (node (lf 163830319906826) (lf 1098989367538040868) (lf 163830319906826) (lf 163830319906826)) (lf 6241869909) (lf 3457359) (lf 141303619682330)) (node (node (lf 12416622761) (lf 137455463874682) (lf 12416622761) (lf 12416622761)) (lf 68727060930637) (lf 8043483061248158040088) (lf 801723200399654920)) (node (lf 2105529) (lf 1144050661371822294) (lf 7527109338470707314718) (lf 111055641018380)))) (node (node (node (node (lf 5033271307) (lf 16778215436) (lf 5033271307) (lf 5033271307)) (lf 120410416455883) (lf 140204578660539) (lf 9372026945722454507560)) (node (node (lf 32437673631771) (lf 294938) (lf 32437673631771) (lf 32437673631771)) (lf 48934106587159) (lf 3473693) (lf 88520215609352)) (node (node (lf 11879686313) (lf 135253219229746) (lf 11879686313) (lf 11879686313)) (lf 6376054815) (lf 3457393) (lf 13288874052)) (node (lf 4094124085) (lf 1040497) (lf 9297870667660967264284) (lf 115454224400392))) (node (node (node (lf 81605370651179753903570950) (lf 1062958373240930318) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 120960239378634) (lf 9445872513900345000124) (lf 9371927869829187059758)) (node (node (lf 17044242358287) (lf 16510402586) (lf 17044242358287) (lf 17044242358287)) (lf 5973385241) (lf 3277107) (lf 141303082745868)) (node (node (lf 12416622771) (lf 129755660517444) (lf 12416622771) (lf 12416622771)) (lf 729121) (lf 3391869) (lf 17248632906)) (node (lf 8523341883) (lf 16577880275) (lf 7822257242551085383708) (lf 16778215432))) (node (node (node (lf 936845490254913678) (lf 801723201607843862) (lf 936845490254913678) (lf 936845490254913678)) (lf 5436448841) (lf 3195139) (lf 8043708259921224646714)) (node (node (lf 1319065) (lf 1125997771565187108) (lf 1319065) (lf 1319065)) (lf 67626072694811) (lf 3260741) (lf 10804822042)) (node (node (lf 3825655861) (lf 1062960576022282314) (lf 3825655861) (lf 3825655861)) (lf 9445732885817342951584) (lf 7526983229984559317008) (lf 141303754883180)) (node (lf 466993) (lf 9298276040563618513108) (lf 9372080982320913285148) (lf 111055640756236))) (node (node (node (lf 10256777031044749778950) (lf 1098987170796830742) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 120410953392339) (lf 3375377) (lf 9372026965513663807564)) (node (node (lf 7315234853) (lf 135254023749668) (lf 7315234853) (lf 7315234853)) (lf 6241820749) (lf 3293523) (lf 111061479538724)) (node (node (lf 1531963) (lf 9224317903835385970762) (lf 1531963) (lf 1531963)) (lf 1639378441600868396) (lf 7527046284777389129752) (lf 97859890610184)) (node (lf 9445588753034933305504) (lf 1144050111280234678) (lf 8043618172535514284062) (lf 111063962566668)))) (node (node (node (node (lf 221195) (lf 6567716508253387145230) (lf 221195) (lf 221195)) (lf 128656686547147) (lf 9372081034554964132026) (lf 9371783753541599313964)) (node (node (lf 32437673615371) (lf 11945787418) (lf 32437673615371) (lf 32437673615371)) (lf 122609976631495) (lf 3490079) (lf 111061479538696)) (node (node (lf 168229171789875) (lf 8707773027779420438578) (lf 168229171789875) (lf 168229171789875)) (lf 17114587355) (lf 3252619) (lf 137449758998596)) (node (lf 4094074909) (lf 8523751471) (lf 7527046286976412385308) (lf 129755660517384))) (node (node (node (lf 113261375783055) (lf 1108000966584188942) (lf 113261375783055) (lf 113261375783055)) (lf 5436465167) (lf 1153061709118423230) (lf 8043618184630142189620)) (node (node (lf 52231030431771) (lf 1098993765584617498) (lf 52231030431771) (lf 52231030431771)) (lf 14564384981) (lf 3359031) (lf 88520215707662)) (node (node (lf 1499191) (lf 945866977925742660) (lf 1499191) (lf 1499191)) (lf 1827033) (lf 3539325) (lf 135253487263818)) (node (lf 8523341871) (lf 16309182643) (lf 9297996768450533867548) (lf 82465788182540))) (node (node (node (lf 1745049) (lf 97866601611286) (lf 1745049) (lf 1745049)) (lf 14027448525) (lf 3293443) (lf 8043735281518988918842)) (node (node (lf 160532187676709) (lf 16509337636) (lf 160532187676709) (lf 160532187676709)) (lf 122610245066955) (lf 3162443) (lf 10805084186)) (node (node (lf 8120639541) (lf 135254024699986) (lf 8120639541) (lf 8120639541)) (lf 16242262244) (lf 9371765723749927010320) (lf 1744928776)) (node (lf 1564857) (lf 140204444672243) (lf 7527046288075924013086) (lf 108863596937228))) (node (node (node (lf 118209782161559) (lf 8707773012386257649686) (lf 118209782161559) (lf 118209782161559)) (lf 133055538430163) (lf 3211543) (lf 9298239990318203011150)) (node (node (lf 129754989985965) (lf 2015268) (lf 129754989985965) (lf 129754989985965)) (lf 6241755165) (lf 3318163) (lf 134151224066084)) (node (node (lf 3959840795) (lf 137452510462026) (lf 3959840795) (lf 3959840795)) (lf 139104127639725) (lf 9372026936926361485336) (lf 294920)) (node (lf 178126521466949) (lf 9445854497302812229816) (lf 9371783745845017919518) (lf 134153707094028))))) (node (node (node (node (node (lf 1543577607) (lf 1062960569982205964) (lf 1543577607) (lf 1543577607)) (lf 1646665) (lf 69827377979451) (lf 8855419026968287068190)) (node (node (lf 963870386419859607) (lf 137449020801046) (lf 963870386419859607) (lf 963870386419859607)) (lf 12544308438262711230532) (lf 3522841) (lf 9298276037806919712880)) (node (node (lf 12819226767) (lf 11945934898) (lf 12819226767) (lf 12819226767)) (lf 14832853149) (lf 3514795) (lf 1157540564901183538)) (node (node (lf 138001528610995) (lf 1126035160866701394) (lf 138001528610995) (lf 138001528610995)) (lf 139104127590605) (lf 7526983236581629083676) (lf 97861098684424))) (node (node (node (lf 42334217707533) (lf 108861180903438) (lf 42334217707533) (lf 42334217707533)) (lf 59928551710789) (lf 114852675792889672658419804) (lf 9372080991117006307372)) (node (node (lf 1286173) (lf 557082) (lf 1286173) (lf 1286173)) (lf 135804116066455) (lf 3162411) (lf 17247191052)) (node (node (lf 133053122248883) (lf 9224317890641246437426) (lf 133053122248883) (lf 133053122248883)) (lf 778333) (lf 3187075) (lf 129755660951660)) (node (lf 12685107381) (lf 140753663295664) (lf 8043564128240474112028) (lf 1062960569982205960))) (node (node (node (lf 26939175854089) (lf 801723200399687702) (lf 26939175854089) (lf 26939175854089)) (lf 122609439695047) (lf 1056889) (lf 9371864823832450269238)) (node (node (lf 1318945) (lf 16778215450) (lf 1318945) (lf 1318945)) (lf 16711884953) (lf 3440961) (lf 10805690382)) (node (node (lf 135802102669491) (lf 15838576708) (lf 135802102669491) (lf 135802102669491)) (lf 1810641) (lf 7526956208386795044880) (lf 141303754670162)) (node (lf 17114325175) (lf 139104664576213) (lf 8043735265026314502172) (lf 1125982378402168844))) (node (node (node (lf 17044108140551) (lf 909809593067536406) (lf 17044108140551) (lf 17044108140551)) (lf 16174948553) (lf 3449251) (lf 9150666026733141884986)) (node (node (lf 1491118) (lf 16510402596) (lf 1491118) (lf 1491118)) (lf 1126021967399051466) (lf 3391821) (lf 129753177489434)) (node (node (lf 12416639145) (lf 16778838138) (lf 12416639145) (lf 12416639145)) (lf 16846250187) (lf 5829873772398985314328) (lf 16508878856)) (node (lf 1548449) (lf 140204310421719) (lf 8043591150937750011934) (lf 135251876003852)))) (node (node (node (node (lf 40133852274697) (lf 15838576652) (lf 40133852274697) (lf 40133852274697)) (lf 1486230763086635018) (lf 1702429936633724986) (lf 9372026940224896368670)) (node (node (lf 84628054252200188107210760) (lf 4563697690) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16443416787) (lf 3326235) (lf 137449759055994)) (node (node (lf 7583703057) (lf 909835988325974066) (lf 7583703057) (lf 7583703057)) (lf 8523604059) (lf 3285391) (lf 135251876913202)) (node (node (lf 137451705696443) (lf 1126035163148402804) (lf 137451705696443) (lf 137451705696443)) (lf 9298240007368015970476) (lf 8043492070646436053020) (lf 1062947375842476040))) (node (node (node (lf 25840603766799) (lf 97866064740366) (lf 25840603766799) (lf 25840603766799)) (lf 59928551661581) (lf 114852675792886373586534460) (lf 9371783754641110941742)) (node (node (lf 10478164998020239958028) (lf 1622042) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 8120901719) (lf 3326251) (lf 13288873996)) (node (node (lf 33538661834789) (lf 9224434984231558283314) (lf 33538661834789) (lf 33538661834789)) (lf 761937) (lf 3309947) (lf 137452242346106)) (node (lf 4228341815) (lf 16443662547) (lf 8043600157037493141532) (lf 1098993765584617480))) (node (node (node (lf 82209907429036952849072136) (lf 945838390623109142) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 999913480378728590) (lf 2105593) (lf 9372080996614564446262)) (node (node (lf 270353) (lf 945853783786012708) (lf 270353) (lf 270353)) (lf 52232909840411) (lf 3547567) (lf 1125988427059118094)) (node (node (lf 16577454263) (lf 137455463252036) (lf 16577454263) (lf 16577454263)) (lf 1777825) (lf 9371648630159615164432) (lf 16778535034)) (node (lf 516153) (lf 139104664461525) (lf 9298140883638609985564) (lf 213004))) (node (node (node (lf 47830836371463) (lf 945864783465955350) (lf 47830836371463) (lf 47830836371463)) (lf 185823237144659) (lf 3293453) (lf 9298239987019668127816)) (node (node (lf 163831125213194) (lf 135253486813220) (lf 163831125213194) (lf 163831125213194)) (lf 6241869901) (lf 3162451) (lf 16510099482)) (node (node (lf 16711622837) (lf 115462277578826) (lf 16711622837) (lf 16711622837)) (lf 68727060930605) (lf 6862900447727854010392) (lf 97859890528264)) (node (lf 1450145) (lf 1144050661371822262) (lf 7600896314765679738910) (lf 115454224400396)))) (node (node (node (node (lf 1812062219) (lf 135255768793100) (lf 1812062219) (lf 1812062219)) (lf 129206509478091) (lf 9372081034555501134042) (lf 7527055302971760164908)) (node (node (lf 50029859676187) (lf 137447141048346) (lf 50029859676187) (lf 50029859676187)) (lf 52232641470487) (lf 3490077) (lf 10804740104)) (node (node (lf 11879653521) (lf 1126008770440151090) (lf 11879653521) (lf 11879653521)) (lf 8523603999) (lf 3482023) (lf 1318980)) (node (lf 4094124077) (lf 925775) (lf 9371657643955939688476) (lf 16509337608))) (node (node (node (lf 81605370723245044522893318) (lf 1098987170259959822) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 1062970472298815690) (lf 9445872513899808129212) (lf 9298239972726016966702)) (node (node (lf 34636696870935) (lf 137452242026522) (lf 34636696870935) (lf 34636696870935)) (lf 8120901705) (lf 3309875) (lf 134151224066060)) (node (node (lf 12685058227) (lf 134153707094084) (lf 12685058227) (lf 12685058227)) (lf 1056849) (lf 3416479) (lf 1062960573539254346)) (node (lf 4228309023) (lf 16577880243) (lf 8043618171436002656284) (lf 135255768793096))) (node (node (node (lf 114361021759633) (lf 891810592820969494) (lf 114361021759633) (lf 114361021759633)) (lf 5436448785) (lf 3227907) (lf 8855364999165921312826)) (node (node (lf 1319057) (lf 13288112164) (lf 1319057) (lf 1319057)) (lf 67626072629275) (lf 3293509) (lf 17247272986)) (node (node (lf 3825655833) (lf 135253487829066) (lf 3825655833) (lf 3825655833)) (lf 1925349) (lf 8043492064049366286352) (lf 141303754948724)) (node (lf 1056825) (lf 9298276040563618513076) (lf 6862945487022662680606) (lf 294924))) (node (node (node (lf 10256777044239291965446) (lf 135253219000342) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 133605361377491) (lf 3440913) (lf 9372081008709192351820)) (node (node (lf 7315234829) (lf 1126015363751493668) (lf 7315234829) (lf 7315234829)) (lf 8389369941) (lf 3342675) (lf 115459526115364)) (node (node (lf 4094124059) (lf 129755928952906) (lf 4094124059) (lf 4094124059)) (lf 1639378441399271468) (lf 9371765728147973521432) (lf 4563697672)) (node (lf 1459212463857270853) (lf 13872528070710125068344) (lf 8855274911780210950174) (lf 115462009143308)))) (node (node (node (node (lf 5033385995) (lf 82472901722126) (lf 5033385995) (lf 5033385995)) (lf 128657491853515) (lf 9298289549712696230074) (lf 8855355984270085161004)) (node (node (lf 50031738740763) (lf 1062947375842476058) (lf 50031738740763) (lf 50031738740763)) (lf 135804116164807) (lf 3178789) (lf 1318920)) (node (node (lf 168229171806259) (lf 1107996570953531442) (lf 168229171806259) (lf 168229171806259)) (lf 14967038159) (lf 3408249) (lf 111063962566689)) (node (lf 8389107765) (lf 1040463) (lf 8043555121041219354652) (lf 16510402568))) (node (node (node (lf 927837191354318991) (lf 129751902421006) (lf 927837191354318991) (lf 927837191354318991)) (lf 5302214671) (lf 1153061708849987774) (lf 9372026952319524274228)) (node (node (lf 86441664369572614550765582) (lf 135254023749658) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 14564384969) (lf 3506487) (lf 141296773840910)) (node (node (lf 34638307680279) (lf 13556596804) (lf 34638307680279) (lf 34638307680279)) (lf 1827025) (lf 3359103) (lf 17248698450)) (node (lf 8523341855) (lf 2007157) (lf 9371783744745506291740) (lf 801723200399654924))) (node (node (node (lf 14295670937) (lf 8707664925995200561174) (lf 14295670937) (lf 14295670937)) (lf 14027448521) (lf 3318163) (lf 8855419042361449857082)) (node (node (lf 12282355881) (lf 137447141310500) (lf 12282355881) (lf 12282355881)) (lf 138003407855819) (lf 3244363) (lf 13288874010)) (node (node (lf 3825541145) (lf 1126015368852095058) (lf 3825541145) (lf 3825541145)) (lf 16443613413) (lf 8043618164838932889616) (lf 2416017416)) (node (lf 1564849) (lf 136905775538359) (lf 8043555122140730982430) (lf 909824986230177804))) (node (node (node (lf 118209782210711) (lf 1107996569074483222) (lf 118209782210711) (lf 118209782210711)) (lf 133055538446547) (lf 3277079) (lf 9372026966613175435342)) (node (node (lf 129754989985965) (lf 16778215460) (lf 129754989985965) (lf 129754989985965)) (lf 8389369885) (lf 3375457) (lf 137449758998564)) (node (node (lf 8254873651) (lf 1108015264262094922) (lf 8254873651) (lf 8254873651)) (lf 139104396091621) (lf 6346391615862070296604) (lf 129749620129800)) (node (lf 118211393167559) (lf 1153058410315055288) (lf 8043681222930297585694) (lf 16510402572))))))
set_option maxRecDepth 524288 in
private def p15226 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb94155836707d2106203ec1630576069417f80cb08820f0405689dd092101ee022844b08a2078c1a0806503e6030c307806900d6113c34482bb00b60b24226868b034a0bfc065817500fa1a041e086ed015a0f6409c84930db6119c4d984fb0509016e225845103c60d04022806503e6030c30781e90172025433581590d02016c03d41598896114403e805d0af901f6225845103c60d04022806503e6030c307844d0d16113c3448441069a0d2415d816300d61a0c13a82e5080601f41df829080fb069417f842b13ba14d203dc44d0896114434581a505fe032c227868908820d440f981f107820acc21585350a7214ec232846708d6140427d849706720a1c24c822d07f6085433f82530ab901e60f481f101f2114422683fb071e0dc437d406183d2078c1b3818e808b113422584510d160bfc02284650882113c344853500f20dac0ae863f034a10bc1e080610d0101e60228465092201e403d844b08a207a40f880ff01ee189203dc44b08a207a40f880ff0df6189203cc44b08a2113434581a505fe012606580ae808b112c22880cb089e1a2424080450afa0aec0b1808c808b07c40f681e903c62754225845106a207cc0f8855d0896113c228868900f61a0c15785010936113434582ff0196110403e81cf02b2016403c860f062a0ce405f8049008a1a4a03ec51f08961144227868900f61a0c157844100be0fda03dc44b08a21314226868b034a032c227868908820d440f981f100f601f4307805902b206dc0ec80570ac60434290c5650c290cc6227844b029a0cc2263c1d9098e119c29083f68907148c2414477898e0762028c0cd00a10f0e241852308ed017e226844b08a21a2c227868907820f0c340805f0c7d12f62a084bc8c430dac11c44858a0e121227fc07d139512660d280ae82bb0f0c0ae437386e613fa23cc4830a46140a234c46908f10dce2a0849886e31144226844b06e60dc434543d7889e11341d8813907ad16c616889f88aef0b544fc455d80ae158a288c3fb0a221d242bb836d0ab915de228844d08961a2c26d83728acb07c40f680ea86e30dc4313455d889a112c228868b06a207cc0f881e900ae03fc2b28627004e0dc435a437388a2112c1b683730c490fee28884db0a22112c226867708a219d41fd86208a2704040714511889a11441c7839383e207a407c438f87260d5c1c744db83e207a407d43db8a2e136a1ecc3db06b20f62198c3b707dd016622584510c960164226864f06a20d243a4836d06610fee1b78748866308e4323405180a206ae23b84670906024202cc44b089e01641ac83ef0e99016e201818e80b30dac225844f0c9a1144325844d0c9e11041a6834903560164196833105660aec324857705220efc02d85b1034a10bc29a8465140214442ae810f074901660d5844d0896113c326864f069a0d2402c83bf07820a44324405986d6112c227864d08a2192c226864f08820d440f981f100b216c417f81a5140a10bc0ea853508ca14444fe405988a20dac225844f0c9a192c220805907f6148423385131402157431dc10f04b60e920aec19f085d01660b1815d0aee016431d4a05834a0bfc1fd842f0a3e280e29b853494030d440f981f100ad27f61d2825b00ae1572322c28509f2147a26bc1f709b2129406e448789fa135a0d5c451089a27f41c6844b089e193432781ed03d2078c243835d077a0ee40d5863b07861d6c3224487875e0d72236c46d090d27fe384817f0ea119160c5864493fb0d941ab8451089a0d441a481f103d203e411a839293f7026c20486f28eb71d6c0bf870c8df71ad407986fa93f305fc4d944f384e6000c279850f08b5168615082048347068c0cd81970b41068e2cd81a30b79277e4ef80ae93ef078c1a080c493e30ce44f8850293eb0ce421d852909fd27ce0ec84c713e3119c29083f882cb059407249ef8776049a4f6c3ad06b927ae1848234875311441d449e9898a07624f3c27904f60ee4173453f887614fc0ec40c181a203024f2c17f023d278e236850893c3119c29049df8672124429b850089f314dc27c450588d6141419c453f898614a62a0853e88fb14a423e48f791ee0b4c47844bb8a6e12ea4eec4650a3e0fda0e0c1c10386039a4edc0a509e2122628e848893b30d8c1c84187830e05244ebc3bb02551c0637f870103e9275606a89cb069a07d24e9c3b306b906ae0d5813a93a30d8c1ae49cf8a1e12aa4d2c9a501dd27361dd835c8127035416280929397035404949c9895213c24e3c4fd0a5d271628e84729387111417f81d9015e13144e0c537092114560ec85150a2e1322295c4f10a3a14aa4dfc3b706b911fe287847e88af115c00149bd8042084c4ddc9a501e112be4d5848888c7118c257445f895a1176001845f08b9137e10989a5132911c629484708953147426f44598952036422c84a0894b118c25244a7893e129a4dcc4d109dd265e001899701b926de1e183c1136304744d8827089eb13f427a49b58a1e13ca4d9c273023e26c627a84fd096d149e258849f8a4e127a4d7c13102390f56227844d051e0f524d6c50f096926ae28e84569353008410849a7933e07e24d2c4ad134713f427149a1844e08424cfc4dd09a3149c268499d889e112c14f83ec9337036c4ccc003132f127c2938452932b007407849938a3a12a24c8c2a104fd) (q (ReplayFast.packedGroup 6 0x117c07641f783ee134c254820f0476134410241f783ee081c10184d1852613422e9c26f0ba3081c14982028b7f0974127441d883a139226dc4db01cd16a60be84de8a43115c2cb84a90a41106608f831d935a116a0e3c41f0832071c18e45638ac607f2146c28d04f9168e256859b890e268c0fc85218a42083a277c3b904fd134613784f109de12a4268820f0a4207da2cbc56303f115f610989c904e1107623180ec883710741ad841a893b12740ec456389a2000a2b0c00508b9157622e84b70235156e208835c8ab304f4073454f8426150614985398476081229bc2d30402080c11d82930426272414243c788ae000c4c9849f01de03740ba83c68a6b001c22e452d827a116607380e5020203a422c452780420b4c142817d09e226cc4c9813d01e2148e08080e68a43081c28fc23b0401116622c80ec8a3b04c428bc11b0a2b149c06e45138296039a287c3bb029604aa260c0210981142e0be84e289bb1374272849f0a13118c283c0d901da140e074851289fb0a0c13744c185a605f4109811f097213921e3c12d02510a1616982728197032c4ef425984b20f1a066c0cd050901f6065807c8877032c4e143d7856a0f5a1b8c44506e10fe622383f8815b032c0564429888610ea1fbc44707ed033e2228428809b033c0264091819a0242046c0cd0119023e066808e88571114215442f888a10ba213c445084d10b6222842c893b141c24e44618982118225cc4c10971123e260848e891b13f4246446f89fa11ba276c51709d913a628b84e889cf14dc273448b8a1e122a280c51d0a150ce628483388997140c19c44c98a020ce20ecc4cb03b1114e26481d88007114c001446188c2000a22ac4550005013e067804e817f032405f431d88960c720f9c0cf03e51446224863a89f709944f5405781ae015a058c0d30161030e06880c2874f11441d343d5875e0f5221cc44d087110062278400887f112c21f43ff889e0ffa1fec44f07f9031606880c4887b112c21e4437889a10da21ac44d086910ce226843289c7047c25a80ee899b076419c89e30999130e26181d8899f076426784cc89bf047c07884b5939e12d21f4c01707d1136e09e811e88cf103c4e384e288b7116c0014275889a112c13a446588ca11ac23344af808a114422684ae898b10943a54467889a112c23344af8cae101c33e449b8a1e14b224cc05d0105125e16a8664892311442268045080a19f2240c36d07f511ee00f82d7042511e601084de88e718ac203863688d7102c204804a88cf119433d84070cf11196226844b0caa196c2028658888318642cd80250ab10fa605a8009006e000c4d5847287af032c0af8090878f003c085802300a10f061e383cf06b90c7618e843e874b0994181835486e711340b783cb07f90dc60d2842c86df0ce41b980be815f033c01282fd015d0ace06581a1004602ba050c003095e0282157c3af051e09f2142c16305760ce423c808c84eb0ecc20c41ab819e058c15d81ab009d094e07c8235071d012e02581ed86621d32025c04b0e961be4226844b03da07a409d87090262190210cc3b513390856283847a83e7043c12d804c8097012c39240ff81ea1be203ec2ff0932017c21740798542020a02fc53b00ab141c24b404b83d2078c025818f06a20d24288805500be0d9c1b1823680bf0d441a4815d047101561d684db06c601541ae405b80b617442df809f0b2d016e03e85fd012e199202ac1f103d20d7c07f404b86920d04025805f00b60b9c4ff805480b70d240f481f301621134225835103e20eb420c836706c608dc07e805700b5017e1d88139025101560f481f101f20114226844b0cda18741b780790df608640ae404b83d20114226844b03e2015402580f900be0854336861d06de1bec1af83d6842b07a40f880f9069207cc058844b06a208542e8862300fa01e44fb8253046908560f481f101f2113422581ed03c6026c2ea85a308121aec079870080bf07a40f880f9089a112c35386f30dae03cc31386230812187202ac44d08960eb420d404b869207a40f980b108960d440f881e3042a27fc332804b00aa27dc2b085fd012e1afc017810900bd012e025825386a20d24124821b04420d9411c422d875e264210ac44d089617542e885bf081208540be8712842b1bcc0bf86da82bb1144226835f0719016e228844d07f60e3c1b8805a82b314541d2407d81360254306405f8896017c2d4407b830603ba02fc44d089618e431a89fb0c5d016e22581f103d21ad407e805b0a9e00a42ad405b804a009c2d1404b86a20d2411a8510808b1144225834903e607a402280b10ba50116225845106a207cc0f881ed03d2078c022806500ae27542b1857d00960fec0128693001a1482025c351009601661a4823480970114032845108960d040f981e30186183c02c8685012e0c44353805b0afa112c22784510d12058c15d844d0d16069417f80cb08820d440f981f1015a124423284810a02024419c804b0ab9016e225845103c60d04022806503e6030c3078097089a1a2c0d282ff019611041a8834900bd0166226844b08a21a2c0d282ff019611041a8834900b601642be805f80be02b424b851108d614ec310842e80b3016c225845103c60d04022806503e6030c307844d0d16113c344834d069201ac034868300b201ec03e868104ea) (ReplayFast.packedGroup 6 0x10721efc3b306c610821bac39305aa276a12ec21f04ba0882115c363075a10c420f4217802603dc115837482bb09741dc815d077213bc10b827c87b709c4295840c87ab035c06883c3849200ea1d2c01d00261a921cdc51502390e661cf840e80f3034406a8078872f0694215416d850204b4031416582da05921c9c2d504e5023e0b182bb011e0f0c027435582c60fda160c2d504e10af616082bd04050d3614e820486930cec1a3824e868309bc19ac9b903f50cc601f82048647092410e43218402081415f820a863f082c1014305860a10da181c41b08420eb421c40458402081418c8044858f18ec2154275864610fa022c2bf008906a64e4827282d705ac0d4840107be10720ffc0d101aa07fa129c01908c1086619080c0842f0af418f806083eb105409541f185be087a0f6c3bb025107a60b5840083c70cb41998335080e06d430e419385460ed413d417182e2100201fc03f00ff0c8403f81c501850646163840082bb0c0c184827c806f0024238847d006e150403b4045808a0e92030c04506a9016602281f4809706440ed8192808b0164022836703da09d43a64045808a012c1d5874c809707c4025875102ba01140f481e300c2062c1db8217084a1d5210bc1e303d201840228219031501860228061042e1d6c10cc3b70ead085e3a881f1009601840ae8045084a05fc38583b70ea901860f8875102ba0184262875280c307c4025821704d61d44212806083e31d440ae804508a211340f481e30e9a0edc0c581f10e1605fc10c815d03e21d44022874d076e1c2c0bf821707561d4c0f481e3031611442278405136e0e5433341f1808a1d341db81e903c6062c1d5875100b207c41ca8331084a0e641cf872b04a618bc2574331808a1d341db89ff03d2078c022874d076e062c02c8451089a07c4334839d073618b43198658842f011410b83b50e99085e3a8815d008a07a40f187410e8e0eac1db874303161c1c0bf833082c30b8430540ff812e16f2030c15d0dd21d44225834906821d041728496808b057402280610e160e640ae80450dd20574022875102fe113c225801d09be04f41f7875480c301140ae8646808b05841ae875101fe0b2402c81e903c60184202804507b6085c0f6818b072e1192030c75101fe11ac02c8451089a0d340308668869b0e5402540ff83da1d4407f81e903c6062c198817f0e110cc6212804b08a2113410cc3950cd103fe227844b0c6a1d341498751089e112c1f7813d01fe1c344fc874304321caa129c473008903fe227844b07de04f4149875102a203fc10c83310c6103fe0b0834d06820f54154405980b20e4c24080ff0c920f6c39a845104a51206324873504561aca129c61f07360e7412944178b86180404a865287f718642ce80950bb90826104859c87f315fc2ef809b0bb50fb608084da87b719341fd4351830603c2198c1830dc90b8633180950b9d0ade07a83c684670b5c0c184788413025c2ee41ff829602020b0c56505c2012c1ca82e109021c94324833106b20574228844f089a112c1a883490d0e19f430981610e9a0fb40ff866f056e1cd41fc852507b60824119867284130954113820885c30d44198834902ba08cc32482e106da0e541fd42e186620d641ab844d0896105c24887250c921d34022835106620d240ae823308a20d0410c82e10e321d4411384050ce1135e00f8212882f105c26b874c89030d44198834902ba08cc32484810a01132e4f084ca8a030e7c02544818a020e6c2404501873e011226ac28303f51246198873487b300841bac9a513510cc619880ff81fe1922198c64b0c9219041ac844f089a112c3a683ef027a0dd4326873f098a0cc438c86f90e1213541ec851686eb190439f874d0c9619243208451089a07c40f183750a0210141cc8395073e124431b86338c5e1c92280c3590896113c1f6829304e613c4280863306ed0dd632583590896113c3a683ed0526192432083570446087c164827309e21404319839506e918ce227844b06b20fbc09e83ed0526101c319464d808a0db402543d9825a0a041ec44c5898a012a325c74d0ea20d5c19882748c9305743a4464786621d52320c6410e4917f620285fc8a6f007c29b464184321d3231fc9bb0c7118d61f6874c89af1c9410c834906820b8a129c02104a510761af835c84a71074107415d82ba094a13ac1e903c6062413a415d82ba1c921c6c45f01e1057638c838d03e2078c0ae82070c5e08020aec15d08a211341c9838f0446135a319c74d066218c639f89b30e11135e35984d701e61be226bc3bf0e9a1be419882190e1218d409884d682bb05743a5462f849204220aec365072605721c6c38d0c5e0d7c3a5462f8e4a1c641df845108960d341a4874d0c5e086414886350c660e54318462f84a61c94081862f0d910e361298365071a0d72239c451089a11ca31dca03099118e6010820e87330e841cc80448c6b1cfc141874a8c5f0924500803c80b30d4402c438d86b21134228835b07260e3226ac1fd09b2135425c89b5023e11ac138425388a211341a8834903e207a4129462b802603b2313c01302fe138a0d4c16b07fd02c60d480b08c4b042408980e48c4704042ac46218da61b440fa461d8856280c4f44615844e07f41088281059209f2307c13d01c9175622f80ee89a7040409e84de89a3))) (q (ReplayFast.packedGroup 6 0xe742c08109005a07cc11b80fd0b0e009c1fc410d81a60d2c0f3843701aa104c1e08062813303ec043809f01a6034404d80d50686079c1a581e106160c3c16782cd061a163402d8589087e10f41f3810d06ce0d7420f8439079e0f44031408781ae03441a981ef010e154c0a1835303de0ea406880d3010e026402d83950bed026607d849d0132129c06880d3010e161417980c702be11ca048c46d0121057e07d8099094e034406980870b0a0bcc24e830b059e0b3418685f30bde0aec068834303ce0d2c0f0843f087a0f9c0868367083e0d7421c83bf079e0d5432285f0821b0d0c1a9824d053e1cc204cc10d01a2021c07d80d302be05c404c830b061e17cc0d8805a821b0344043835303de1124086417181a2021c069858501f612741a781eb056a0ac42f885f30362016c23284af02e20ffc200816f07ca0f242f285e901fe067c0ad81b9087505c606880d70aa6034c2c283530696009411c85ec82bf034406b855306a607bc0a1c25b0219026607d80d101a6021c2c282f3018e141426483390a76270427c846d013104361d485f6813303ec06880d3010e161404c82f3093a11441a781eb021a0efc200410d81a2035c2a980d30b0a079c1a583970bf610e41e483cb0be217940ad819d0a2a0a1a043c0fb01a6079c1a580d5021a10e404384c7094d021e06980fb012e11942dc831101a2021c02d844301ae152c12d834b03ce043421c83bf086e0c0c1b3849d02c60aec063873307ee0b2c265410d810e114425e408781a603ec04b835303de021c1d485b8810f03ec04b834301a6078421e8087094e050c17885bd082604320a1c0fb093a035c06980970a96096c18880c708e5021e0f080d3012e12740f580d103ce07bc06a83e3036216b404380690c41043606981e706960bc417685bd0b6a0f0421c40fb821a0d4c0f7846b01aa04342bd81430cc20aec0b181af01a616dc06b855f01a217d406381e703de043c12d815f0156068407d861a82bf03542bd80d70abe03442fa80bb016e06ec0db808f0c52190c05ec00d01be1842055c0bd04b6043c26681d90156085424281f3016a023205ec10f0179033608782bb02c6069406680bd817a02e40ec8485011903360d282ff04b6043c15d8163099a02dc0664143835e043406a857b01a6035c2af80d10bea11441a783e10286057c0ab815b0c22190c31e846507c6197c02d825b062e05c406a857b01a616dc06885f5018e0efc1e683cb0cba0b8417c82b5058d06be086835303de11242354143821a130c1f0814301aa15ec06985b701ae157c06885f508a20d3c0f580c703b227a42428a030652184400683d70cba06bc2004329821a130c1f0814301ae157c22884650652096c32f44c381a217d406981bf036e016c1f1864287c3034c08685b701a217d40f3834b033a069431e84db05c10ca606a857b01a616dc06885f5069e031c0ec89e9090a280c0b881af0cba0be415a84cd0172023215cc485057214520d7c3bf07920b8417f842a8287035c2af810f08ca197a086c45101ae034406380d30902050c04a81990aae04341948333056a0ac415d86030c0a18240d781b100b6130c1f084cf021e13ba1f0c34f01a2057c0ad85d90bce0f340b841b1868607841f0843e835f034406981af036a17ac1f1805a821b03440a1809501ae155c24081b10bb20034086815f08ca181c12d805101a2034c0f381ef004614920d8c0d10286025406b85570902114406380d303ce0d2c28081b1039e055c0b1815b0bd618242f384650c0e096c1f1805b098a0f9430283130852150c282849109b70f2c21c44c5869e07ac1ff43e3868607841f1843e8363050c04a80d1098a06c40d785e301be17aa262c143012a035c068855706a607bc262810f09b513160638143012a14040cc8477090612042628090850f024405782870016165a292c0fb07f1145600780908a03034422484ef88ca181a26dc3a90c0d13160a180d1012a120406b8557001e17fc1a783530415050e06981e7069603540a185cf08721314263c3cb0792018a262c34b03ce034c0a185cf086e10e41d680d10b1e06cc240835303de17341d485cb098a104c26381950b560f441ae44c781a6035c2a6810f0576058c22383bf018e131a262c0d301ae15340f78353090217340b183a90b96043c22380d10b1e06cc22880c700b60c5c0bb853e89871514214414381a2034c2c781b30902066c0a185cd02c60aec22280d301ae1534063835303de0ea42e5810f13e5050e2118451028612f620d874e82870d0c0f0843f0336111406880d30b1e06cc06b854d0902031c1a981ef07c616bc03481570752172c087817d098612f40a1445186860784201843d08a112be06b80d10aa6043c2fb44a781a2034c2fc80970b7503fe06880d301fd127606880d301aa15a404b856e892f173404a86088923025417f860a8903034406980d50ae202542b64473888e058c15d89f088d70ea432f446586a607bc1d4445181a2034c02d834b03ce100c21b844f080a0d4c0f783a9072a197a05fc06902ae127405f444f81a2034c205840702c1101606880d3080a03fe07f85fa889b0af403043418402081410382930681099e105826704ca0e3a225c0f301b10c7e20a831e82df05bc1e68400884b005c23044158406097c10243ef81de129c06e43ab8756) (q (ReplayFast.packedGroup 6 0xdf41c4812306b9014606980d70092153402a804f08ea14a410a85b701a2163c0d980d50ada1b8c02881a9011e01a403580b90b5e172421483eb00b5014600580d3009216dc068858f0366021c063803100a207640cb81950b3e16ac1be8389011a0f741ae405181a601242db86e3010e034422484430d1e06c402d836308220dfc1ae403181aa034c024856d02ae056c2d785ab07c60232005c05501a601242db86e301a2163c04e81b301ae15340b08095064e0bec028803100b6106c057800b009e08dc23a400b81aa034c2b680d70a9a003c00585970e3902be06880d3009202ae2c780d70a9a07bc0f0802d005e04242d3403181a603443718161012a0bec20b80490686078401885c504ea10f41d981768063034c0248161012a0bdc2e380d10dc60bec20b83270b6e066c22280550b1e06cc06a856d01ae15340638031017e16bc1f181a902c6114c23484ed009e003c2e084fb041a090a04ac161012a0146201834303c2034406986e302c2012402885b6812b034c02485b703361114068858f036603542b686e3010e0dac063842d0a6614f429484cf02ae058c2d781a907c6016c18b842880ab034c02485b701a2163c0d980d50ada035c2a686e3010e0dac1a780c7066e0cbc12b825b082e06c41c28379070205840d18055085a14f4267815702c616bc0b581a880ab1b8c1a180d101a607842018051880e10f402d40498dc6012402a809502f6014204ac0d701a21b8c02480950aae021c22484450362182c1c08601004a1a3202ac0d701a21b8c02480950aae021c1a180d303c2042c08783f903620dec1c18055087a10fc054c3b3083d015606b80d10dc6012404a8557021e06c404380d302160fe41c28601070612440b0819906d603ec1b8853b00aa02ba028c0d10dc6012404a8481010e0dac069805102ae058c0ad85eb0352179c1f1805b011a0584248844f06e214cc2948429062618141f284c4811b021c1a781e706960dcc1e583df0869014606b80d10dc6012404a8557033212041a780c706a6076415c820b0bfd012606a857b009206a415d8447011a014406b855f01a217d437180c7035e197c087825b015602ec05b81bb036e023c31480bd033d01261a781eb08021b8c261808d0092014406b855f01aa15ec06885f5010e0dac06380d30456050c02d8443035e197c08780ab099e0cb415a853d0cba10bc1e48662811b012402880d70abe03542bd80d10bea1b8c043836b018e034c0eb815702c6056c0cf81a90c7a0f8c02d8317011a0f2c1e681610cba0bfc15a842f00fa14ec01180250a0a186c20b825b070a197a046c0d50af6058c0d48157033e0d3c0f4404981aa15ec1a783bf0092055c0b1819f03d206a2024c0d70abe012430d810b00a203542bd86e3018e0234199832d05760acc0d4805509860762046c0d70abe012430d80d50af60d3c1a9825904161942026c34f03d61002024c3bf00a2035c2af80d50af603442fa86e3010e0d3c0f5816f02c2111417f804d03aa043c32f8401070a06a432982bb04ae009402480cb092602e4241808c809b05bc0b082ff01ae157c06885f5010e0dac1a18353019a197c1c2865304ae00940ce846909d20134118802d006202a20cec0d70abe021c0b78161019a197c1c2865300a2125405740cd888a035c2af80d50af603442fa86e3069e07ac06380cd080206a20b7c05101ae157c04383830716197c329802505fa05bc24a804882df035c2af825b010e0dac1a1835308d213a40f98231005a08fc054c20d049e1952028c6e3010e07440e981a1015206740d2861b0c7a198c1c1865f0472035c2af825b01aa15ec1a78051056a0aec32e816f035108e606b855f01aa15ec0f581ef001a03ac3084159821e096c0ac41bf89ce08c2067c6e3019e021c11583bf06d6034406980d50286016c26380d101a616140df831101fe10141788239084d033e043822b077e1b8c1b580d101a6026c04f814300b6102c18781b503c616540cd80cf047314cc11bc5290851078e06a80d3098d04ce06880d30dc6021c115814300b6163c0d98481077e031c0bc844f03020f2c2d5815b13d212ec09941b181a2034c2e580950c0d06be1a981ef074d06a637181a90cc1058637180d101a605820d4c0d101a6125a0cfc6e301a2034c32185e9012e16b20bbc08706c6107c210817186c60e1c2ad415f88be18aa0a1c34303c210f2086c1a9042103ee07d8409080e183207dc5fd0be9021e04386e28133040401c408788a2079c1a5810d087212f406980fb010e027c068809b0696079c21c859503360bc404c80d70a9211942c8825b089211441a180c706a6078421f843d02860ecc20f84c906ce280c216836d046e161a0a1c0d301a203542b382b1057616340d88592821b026406980fb010e027c06b80d101361524232859104b6043c22480d50ace114406383bf021a1654178819b085614ec28282b505620aec2c5858d0b260f340d8858300b6056c0f1410d8132034c07d8087013e035c068809b0a9211942c8825b021e112406a8567018e079c1a58437075a04341e583d307a2164c2c5835d02c60aec17684130a0a016c0da817703b104361a581e7086e034c07d8087013e035c068809b0a9211942c8810f089203542b380c706a607bc0f08583032a056c086805b060606d41b381d9042a) (ReplayFast.packedGroup 6 0xd42110c12d13350876124820480ef005c00480b500ee116a10ac0f5003a142a107c2d5030206be00b8009016a06bc22d407788fe01da0f9c3a1132907c61a3833f04ca0b9410d41e9814a01b408f41e3847e07520ecc17d05a6149c149820504761304311847882d705f40b541d781ea03b205bc4a5097202da0eac10307d1074e41f835f1081074608180f0839f092c122806083970a94125820481ff0b4c27b84e5050a0a4c07f408b825a029c1368063011601d209dc0d503ce034c0f5813b00c507264b0835f12c505be0b780e6837b03d428341bb80261f320dcc009036f040c26841b58232100c0bf800d0096047c03885f48367089c07a80210b46137407683a3041d06c60528071023d06be24580a480a301440fe404587aa01120d5c4f709b2043a028c05104e106a600484248347002412940458646092402241a1803e0b4c4d040af803e02ba0cfc17d02b212d44d7419d91f20d7c47d419b82fe03c20acc01d02b106664bb835f12f1065e00980f3132d06561af881083230c94061417b91860d7c4604179845e00442b14177802211820b9c17d095a12dc1f6899482e3004422e416f820226520b5c3ed01e1059e07a84a3095a141a0b1c4ad01dd05864a4835f128d0576454817d1219056e0c0837482b305f4077415781ce059c075415380da26ca0a1c1c9018504ce2cd84a2821f174c0fd410b8542080a070c14d01c103fe29c84d681f700740be80f501bf116409e84e2819f091c1a640cd86b20a6415e827a818f10d41c740bf89b207f205ec17d132902ee0e5843c8153129425c80a881730b4c29b8271040e0cd205bc131015102be1698210815712dc054c0db01d2183c08d409f829a049a04ec3010612087a04dc09b09ee0a1204dc01f08c1025e16984d6812b0b7c024815d044102461808060811f04c406d808d893e12c44d74087803a05f403ec31d135d01ae25b82c9090e087c11181fc80b70b9400540518592014202ac21d008b011411040518446087a027c1a500f9013617f839680930d9c0f8403182e60642017c3bd0255003e1de8128801b0bac19d82e880170d0c06880d303c2021c371802f00b6002c21e843f06c602a2005c0d101a61b8c017805b0016003404f809b010e00c400782cf06560c9c02480d50ace058c06b8549088e0dac063814306c610440b8835d0b0e0e241fc8027046213ac0bd804c8063100c0a1400f8dc600340bd80d101a61b8c017805b0092002c006809b01aa027c2b382bb088e021c1a181e10062013c1fc8197001e0bc417785950b0e05c421e400f8a7a0dac06880c701a60ce4216800f0b29013e06980d701a21524063804f0672095c12d8587070a1642027c0d101a6013a018c0490dc6002c006809b01a20354069809f0ace058c06b8549088e021c063804d07f200c4027c2f105de16541c5858680631b8c06980d10016003404f80c70092111c04d80d70a9203542b38163009a0fe4017805b010e0d0c0f080310b2a0df41c4855b087901360cb810b099d00c602486e30016003404d80d101aa034c04f856702c60aec06b8549088e021c1b580c7033610b4267853b021e042c282859107f2095c1c28586805f0124371800b001a026c06880d501a6027c2b381630576035c2a48447010e0dac063840b061e06d4017859505e2066c216853b0a7a1414267825704b6042c2c38591070a0fe2017c00d036a002c02486e30136034406a80d3013e159c0b180d70a92111c043836b018e00bc177858707020e2c2c883f9032e0562017c0870dc6002c006809b013e003c0da830f0816012406880d501a6159c15d8447018e27d2007c0d301ae03442a4825704b6161c1c08590801b002c371800d012e127400786e30016003404b80d301ae152c0d785b900921274026802d005e00c42d2404d81ae034c2a5825b021e06aa007c0d701a6152c1a78353001e082c2d9400d81a2013c2eb804900161b8c043849d01a2035c2a9800d02c60aec1b580910a3214440d785f68093002c371834f03d603440248097013617e4200800b0dc6012404b809b06a607bc02683a7095d01361df80490dc6002c04d809701a217e40f180ff034a0bcc043836b085e14cc29480d30456050c02d8405061e01340e78428809b0efc02486e30016026c04b80d10bf2078c07f81a505e6021c1b5842f0a7a034c115814300b6110c02680c7099e01440dc819e80a3110c06880c7099e06f406f85e0809b002c3718049012e034404d85f901aa15bc06b8553010e034c2eb800d009a08ac0a181e300b61014350404d8dc6002c024809b01a2025c02685f88093002c371834f03d6012406784008093034406984a7013e164a005c04900161b8c06985b701ae153408781af0361002e06880d3009202ac005403183de0784084400b8016034c02485b70dc603442c781b301aa15b406381e7069600c42018179086a0efc0a1805b088604cc0d482bb02c611dc4f083548063035406980490ada035c2a68031001a1664027c1eb03de03aa018c00b00aa034c02485b701a2163c0d980d70a9a021c1a781eb018e013c10a805100d606a41fe803106e608ac2d5868f032a0762035c0d301ae01242a68055009e085400585b701a2163c0d980d50ada021c0f580c703c2111c0b1808f03b201940348197032a16bc2cf85ab02a6)))) (q (q (ReplayFast.packedGroup 6 0x34c06a807d00c604b40cb86f500d21bf409d82830dee07c437a80878592056a03ec0010d6205dc26c8011001e0d3c1a5828105220ee403e81fd04521ce40798087078e1c1203ec56304521bd2034c2290ac5016e1af82c68003020400382e300b60004348817501a2034c11483fb0102001c079869880b70204003869c8003035c02d8081000e034401c803b04760004114869080030404000863e80b7020400480070d29003e02d86ad001e063a012c0d701a2034c2ee857f004a1542007c08100b6003c03e86c30012004c034407d87aa1c5202dc18f0312004c007808100b6067c0c4809900b6079c1a581ef03c2042436680fd06ca0eac21a80f900f903f60f381ef01fa1b2c07b822f0c2d067e004838c80b7040404c805b0206062e073814d0d9902660c4800f01ae034404c83d50026020407884ad0a6a1a6a0c4c1890d461abc1ea818e8313003c00c8081001201a622e84ad03a1003e02d817500d2003c096802f0312053437780810306062c00386a08317060c0cb86b883131bfc0c186d480fb0d4c0f7825e80d3002c1a1825880b701a402d81e703c2062c03e86b70d721a940bf800b03d226540808237096e26bc354407d80d2016c03e417181e6067a03ec1e703c2062c03e86eb0eb205f40f580f30df901f60c781e703c2062c040800b074a0b240c4807d035e05c436783d50e5d01f634b8081000e01f436a41718102002c1d282c901aa07ac126840f035212340b880a3014a019c0148578835312b40f9406983ce07840c5800b0592020438881a9031d016e034805a84b7188c4f2406983ce07840c580690d56062412d86a482c714d40b1425b8d72002c0f48995020208dc25b82578ab2279211bc2c90102035c068848d04ae00e435141e98102002c1d282c903d107ae040800b074a0b2403d81e9895a12ac24689ad03d101a60c781e703c2062c00582c9010201a438881a98db2060c0d786c107aa1c0a034c18f075e079c0c480690dba07ac0d481ff86be0d941ae41eb83ce07bc07c81eb0dce0d7c1b2839080d306240c7800b074a0b24040825b03fe1c74171824d00d210341b28236849b14bc298848d097207a60f4845c83ff063c0c4825b03ce07bc0ff836501f2062400583a50592020406b80d30722108c12686ff01e61102126c40d0a5e14c4246824d02e107fe00582c903ce07bc07e81fe84b7002c16481e703de0d7c07e806903ff07ac04081af0d960f5439341eb845e03dc30c406981020e9406880d50e3603dc27185db00d215ca0c4c17d02fe1bc2076c0f301d9046e1d983f0810301e40f581e703de0784310407983fe020403c8702810301e4172870e80f3046c03c80d101aa02040a8872c8237096c173811901a20354391808101060b9409e829302360a0413784f70972047c0ba826d00b60d9c1d683c1038d046e08c80d303ce078406a8063025a046c25b84f504e60b240c4425b8232096a173c72105ca1d1202dc34300b509b61a1834b04d90b9606880d5054e020a171c1e703de03e20c7c34306960b9c00581e703c2063a0c4c18900150b861db812685bf0b2415742cf829a0ae6072811301cd06a62198305035210da04fc3b7013d07b608b8056838b071404280c0830b06140f6429b853622ac15c895085370a2c4af82d711590a2e16982d1116d097e1d3838e83530a2c0d4416982d213fa0a3c147026b04d40934129876204a212bc01704ad0946128889711260b44448425191ee0b5c16a88e8841f113412841f1877a09f20dac3b7029a0fd20c8c039032200f20d8c3bd024d06a61d7827c82b70054114821082a70b540d740518506014204ac25f03e1022e1b38094809f11140274073876a027a035c06b00e60764045409b875a0d8c20e408b92f6022c04d897701f623aa04dc363075623ac05b897881170464025826b001a01944be801d02fa0b54107815b1072072c08380c3036a17d425b806f08b901ce045817d00e5022e035895280e70b4c00f80730136115c0d8845a80e70b4c00f808b014a122425984f1023e01cc142408b80de054a035c06b0352022c1358843008a092410e836704020afc16741a992ca01ae035808b035209ac14d8828835309ac14d81a906ce0d9416f820f01f6262216fc0fb107d06a605b826b05360b7c045c1a9035605f404542df908203ec1d5883e85370114124821d06ce080414d82cf83e2082a035c8e302fa03ec4b083650756258c141806a8117002400b845b135a11fc14080b50115056e16a857702b613ca050c17d023a12cc4c98158811706bc050808b02390b36080813d0597007c2d4405189ee1364028406b826226c403589ae858f10c44ec414f88ba059a083c14f020e039a15dc101044501ee00e807a85730b544ac42b385660d8c1b28920856724bc1b3891c84570a0c11542b18a46088a152c1030445056e036815a850f05fc0048275820600641c640b7850602dc0d54037816a00da136c2e30015096e1a7834b052204ea12cc34b05c9095e05a80a4849b12e40f4416b8a6a12dc256816a836312244d681b0845708ac1a0424b850606aa0fbc22903ed091623084f309ca153a121c22901e60f62087c283021d08e6010817f083108de2118390842700841094231876627420c6c46301fd016e0f0834b03ce063402d422b85a208ec2be4223803a) (q (ReplayFast.packedGroup 6 0x2640848111018d0456071815703ca045406340d783160a6408d80b1023605240c58299077a0834061820b068e057c0718157022a079406b415f84160d1c04c81090222035e21a8266818b03cc00840b182d202c2061c3610185023e10681a902be0a84102823b00da035c0da88ff01d205f415080c5011e262a0dac47b0466138408089ad04ad057e0d4820d00da05f40da8887103e0b5c0af41b583c606c60398842835f0e8411941a980e624aa0d3c1a70ed200243b641a7800a001c40e419d82fa01b2050c0f301410236098808c833318e44cf81fc817f08a405f403f877200fa06ec19906b9023604680dc81db03cc1e340e181d2038206cc4a3095a036428180ec821b05fc08640f9800e0912061c36906b903061dc819080db229c07c88c5033a225445c806d0516027c0c482430f9501b602c809f04d6003445c80c30042030403688c68187027c08381cb0186231c010806d85a2069c0258849048a05fc2fa806d00de16c20d3c8a3108e0b440108245000e1dba0d2c4e502b5067644a88b9034a067445741a581f22254462809f115e026c44e80b7118502ae09880aa81f303e445d410d800e043207cc0f91189067e0bf810d804208e4311838c81f301cc45740538776052c07c850e804b0ee40868023004a00fe16d828c804b0a7414c802500520414029803e833b06cc460419b88ce084a0cbc131050626c20cac195040505b6010816c8087010c4e64135826a26fa062c3af018a08b20cac0290401064615080c51321049e14f818a81f303e4093418f854209e20c6c01301e61752014c2990051020e079862680c30184041417982f20e320c5c3bd019906260c4817d0306245a0c4c89b02fe22da0c2c03b00be08020a9c18302a504de16e813682bb05740c1817f113105ee002806682f3006400e882282cb052c22c40f1802626640b240b981e6004c252850880cb21d4141886e80231fe400881790f89004606887f10022202c14187f900ca03c440280b90f9d004640980110ff105e602c881281e31f141ab80450f7600640788357008a1eec004845d02ce1f5a078c17901e205ec3f1817d0f9d05ee09a881282f30d5c02281030f7503c64098357008a1eec00c80d10fae03c425589ad135e04d43f14011853e00420b0c445088e0f12068c179033206740b084a3095a03440c2416182f206640b0817b045206120bdc179033200840b0859b03910346225850301a104ce11480210266166c07484ad01c604040684087810e09f2099c021045204cc225417982f200740bd4179831205e40ce8003093e05940c241898f660d7c3d84185832a203a0bcc357000a074c02281c882db115c23084a909b21852097c12f024d05060ef814082cb019c281844a82bf08fc08189bc826b0534021c2b906b204d40214147830a27bc0a280228287007400987ca8283045c0c840c18432030419282048157001405540eb83ba03aa055c00308ba127c055413b831a01ea09cc021033504de16c8024825f03e4095412982a20222033c01300cd048e00c81b8809b069402640ed8042075a068c01501d9015e132805680e70ed4068405f857e09a4012404d809a0bfc02f402f80e6053401740b1827204a414782af00c60c1c0584037802e00da01ec01903ad00ee01d81430079048628284cd097e04bc0a04085877a052c017812680bb054402e8084823706c4017c02f01f3069c0e082b901f1043609b818481fb089c4d3821081f3059401140f7827a01da06bc0e5059a038a06ac31f068a0cf414489e681a7008400e81ba813f0edc03ec147013e0534167812b00fa039a068c29f019b09fc062c27b040a105418d8301057a009205dc01903a102b609880f30a2d01e60908123038d01061b389ec807300e403c804080630a9c0a8808500620fc204ec09d10fe0a844ab409d853e0a8c436401186b2004413f409983b6079408440918636093a045c08111ca03dc3e9408181ea03cc3fd407d834e070c011407984c607b2000c25d054209241238279013a0002034c07110c9019e079815e80c30714062405f80be02b202dc05b0fd205f43e8405b830605fc3e4405982a20a9c10180e7063e0cf4161811b01760fca02ac13d13c901261b38044808704ac09381c1034e008a000c001041d00d60008054805300040e740278002022a012c00100c1008e000805880230004102831b082a09ec066809080170b440864001874a020437180010e460f5436380090d62115c4e280b5069e0d4c105869f0086002a007c3e90c4601da005c51f006900061a58353046a1c5c04081e703de1ac400086e3016a03e400840018002002c35e83d50dbd002e00780010092002c36283d50e41002e000808103de0784035800b07aa1b04084818a80170004040806b001e0d9c10f804900f20d3c1a182a90e5a1c0c1d981b5029a07d2000c0010d4a0004012808105c60044013802300ce118422b84e513261b844d482c9001605d407780f30da9009e00082290dc1009600a86e080230044012402381a603542b580d701aa15d401185468023035c06880d30022161c01185548023035c06880d30052009c2a4400180021ac400782e30022016c0bb84e501a2034c034822902b60b241698209055e03cc37b406981a6035439b86f502f205b40cb401180021ac40bb84e50022) (ReplayFast.packedGroup 6 0x2c470895f001a027c4ae400d922200d43fb400b8072009401d806d0016003400e800f05aa00fc11580330a6e03fc103848f094a118c07e804505aa060c111816f014604040a280a7009e038c1ed80e90502036c096809300c5011615d8512807f027c4bd400f813e260c04f81331035003601c800b004a00ec006806d003a012c00782d5007e072c0838059087a011429b80ff045600cc103848f00b603f40518665009e103429789a3073e11ea022c045011e03ba022c06b006a1f0201fc03f00e600cc3f3403f81ee247a007c06d01f201ac084805900e6260a005c025007609440368039003a003c04f8901008a03fc2478183007e040428980a50fb2214c005806f02ed011601c802500760114007403f8446118c07f88ee801f01b4086803f00b2003c03b403f822201b201dc089004b01ec04f803b11ce00fc012806c807f00fc03dc03b0072238c14d818900f61fe401a8243121d01ee4ac8243100100ee01d8015813e239c03d809f0ffe007404f80f3002a059443b407b813e22d201fc09f12d900ee01c88e3007600fc03d82d5003a060c04187dd032e020404287fc810703cc01a80f108b203343c4407b913600d43e5403f807622dc48b8189100202040b8808512d500ee4b68915006a1ffa01cc039013e24cc01f806d0076250c07f846300f500ee01c809f11b9009616a809f0306255c3ff803b0956009424d83988073042c01c8089012201b4041891b027603cc3f1408380da00740c082d5019e07640b98293091a029405987ed0106035a048c039011201b449681d912f9022612480908107022409e80828073042c49d815d114a007401c8113095a05cc01d87da82270b5424684f508ba02941c980b300de0a4c09488648073240c00e82d502e6123427a845d014a0e4c059806f052621ac01c84d30111042e46b810b00da0434088805911b2076403b411191de0764469410d91aa0764478410b843a0a4c465888f019e237a084c88102661f1a00ac09f0211002e11480150015042607880070f3d025604a88ce811f1f7c058878a80ef212c3ba88cd00ee023a07cc8d50fd204cc490400f80ee003c0cf80330ebe001c3de400f909a003c3bc40d790ce1fb406b879281ef00d440440ef90c61efc42c80ef05a20692077c0b90f7d03ae04f898481bf246443c816b0f45036602f892481af004c06ac0f302c5033e1c9857709e204f44c982b0819b05440038856818f13c44c9816e8103050c04080de80f71fcc4a780f300f500ee009803a816b14d40b340b1800e03c203fc1e300d901de010807680af052c03c8512808b027c477803f813e011410e824906b6080409782bf029601fc155803f07860c6402b821a813b1df4414800501862252007c007001d025602f88e88123080404a8320811f0b4407c405d854601740c9408586ca0eaa03bc0130fa9011e079804680eb040c0bd407380be0834030c1d900d900e601c80e280bf0834036801f0002017c3bd800102e614d447a8059109d017e106806d003e000402f813302e6018429a87c300b22032030c13300021d9202fc20d00da007c00087950fde03cc0ac84ad0a6a21a402c8944805703cc00980b902ce08bc286846f00560dda026c09b12fd00ae026802a808f14b4056403b81e603ba019c01505a208a401985d10015005e4928001802e0a84000821d002e0a8406a401780e6005a012c18305ae06bc0cd4017802e00ec0238017077a0094036805f003a1eac477887f1012001c076405f91fa26340c182d70486204a023c8dd0f2e21ac0038017077a00ec4a1802101da1fca01fc105018e038a012c3bd0002062c0c3812f028a009201dc001019e09240c58321068e061201ac01301b1005e00b88c4805300a43c14017806a005c442403580020924022821d06b60a740c282d90519005e00b803511a6247c485893105ae060c12187e6806b252c01a89010f0604344774035803a00d406c8809021a1d9a01ac17d103605c44c1881b131e0b7c12140338452269c0ad402983661eda00bc3b9000200fc0668029032a0a7402f803a801f05fc29a838d096e096a000c001024e210c000802f010a035c4624001801e20bc0238017001e01cc0008860802f00240078047004e00cc46a888d002e040c0754033808e003c047802700e600cc0048019020603da019c0091146005c001845d093e12b40ea81bd04760acc01a400f8362003c03988fc801f00cc0078073110a00061508191082a042c2d0835b048e000403081368067003c039808f10fe02740c884150b4200cc127818f064a1262007c00f050e002403980c31191011e039808f12f500ce13b8205082a0242007c073011e0ee401380cd052601b40048017016a1094007807708aa136411d8241047a04f409f847108fa080407280e712861cf439d8075040e03a408081fb03f2266c3d5803305ea0ad402380b081ef2284075c183071903660798459027a189a061c17d04e901e615c80e501d61892011c1450292030c01181ad00f1035e06b888481831f9400889d0811f01cc0478843018222140f188c480c30b1403040d78316046c14980f6819303d406c40c782260502000c0010b41030e0c3814681630554090409981920dba047c08f041a046c0c5829d0532035c100824f069216fc13080b1023605241de80c3022a))) (q (q (ReplayFast.packedGroup 6 0x140128009013e260c43f814b025e0ec4014802d00d900260128031076e00240128019002e00c64c1815300d900960128053013e21fa012c3bb003200240d182b709ee136428d8025006200a2012c2b70506135427e816103fa09c40128297052a0954177871f099203b40df4031813e0132014c09f1301009623081aa800700940018005013e20f2012c02900320014001809f1106052c01284588053000c00280290012006422e84ad04ea05d401883b7029a039409280e9044100c64c382a5117d00a60048003000a0d9c00c8029029a275c0ba810302f100a600488bf0052257200bc14d002d000e002809f0006210a016c2830306031c1604003800a007c00180111109000e4b280090032115c4c98003093e068c0de802d076207fc0768816805b136427b810f01e22062015c053110900a622a8043027a040c01b4017802e0b82012c0f31019005e095812d002d008e07a83ee802f05d400b401f800a027c4a54017871a266c08080e08023015c002c01711a2005c4148017000a009409e889502fa047c25989930549001600b801110561e1400280c3112d005e00b882f002e1f8c00c80f308b224ac0a88022802f005c00f80350f75007e00b80111089005e00880170f6a01d440a401782fe02ec25589ad00aa0092008c0170022234200bc0170022244a00bc011105e005c008809b1256007c08180190f1e0164012800510be04f422a8037113d007e49580f5003201640d381b6802f0004008801f002e0ecc018885b000220b4004810300ce1f8200fc011003e20ba011c0f30246217200fc01112560ecc4838031034e094c27b84d9021e24a2008c011003e209c3dc8023106e100c04d8831005220d2011c7b901e602340be8820803f00443cd88af000a030a008c011003e008a014c0fb0055008e0398838803f0044000883b002220a40088023077e007c0204023906602dc420401f803e2092008c00100320044011805f012a1e8c00280290136053c4b840298002017c3d18095003200ea011c011004600b404d8029000a006422e8032805300643bb87790efe089c014852100b200243b5402d80220064016800500c2118446c824b11d900b603087788047004400c80230072026c016806c8047006401180398ac200ca011c073004500b60ec80fb0f4d0046000801111e6004401683bf0082000400f88ba805b000400c802d000202ac3d6402d8f5e001401c40118022027200fc0fb01a1004600f8025027a00b402080190ac212b40818075007a004200fc019004a04f401f87b30082007c3b8403f816e02b43b0403b815625ca01cc0c3117900ce0b9806c805b006401680ab0ac212dc08f817d118500b600c810309be05f43b980470eb9009603c80e6804700043c987a3016e1ea200ec3b5003a02e414084e5010d007e0be8215018a138a007c00b001b00044b2400b8016007c1b1800d001e04d44c2400f801a003c0058049012a01144b7805f02661f82006c00b003e0d8c007809b06d600341dd813500860d74011810501c6045c198823b004a252c016803302660042019c8fb05060662016c00b003e00341b1813507760d74012894b06d608a40084025801e002c006801f06c604d4016400d8016007c1b1800f06d601240128033001a0ecc01c807300920dac1b183b3007204cc0604039923602dc06e400d801e00cc012800b003e0034024809b123e02dc4c04033801e00fc0398906804b002c0078049003e026c46d88eb004a08c402c836b0022008411481f70a420a0c01d4025804a234a00fc033013e007c005800f009200e44b8805f124500e6007800b0092007c0228033076600e402c81b30f4621e405a80131005011649e805f120900e603e8094803f0114007800b009200cc04f801f00720164025813300e61f92025c7a710fa001c0788806808b003c00580490066027c00f894100e6242200fc039001e00cc005804503660164024801e808b00fc0078033013e00e402c8021019201143c3853510a90116039800e807f003c0058049127d00e647c803911b6089c0078033013e01640108521004a1dd4003884a804b009401c403b8f02001c4284039801e002c02488ea8067003c01988fd0072253409988168073003c47e80330366252a019c00b001e00b6024897a804b002c007804900c1007e3d28805016221ea007c015001e256a00ec0b9017d003e489800b001e01b400e802512ca007c169817d0a4e05cc04d8293091a268c27a80a5012e09c40598129005a01c41d182ca805b01944324025801e254a00ec00f00da00744a98025003e0b4c0be81730a4e12344d18293014a02cc094802d126a01ac439402d842a0684034402585a623940be82170fa500764ab88e7003e0b4c016817d02e624e4121848d134613d403580a3014a02bc0d0828504e20be418a82250e520ab404c81cd0195003e4ad88e30016244c1b3801d001e00941b5809b12d203444e94025811600742018143010211640be813d0f9622c4056802a803b1fac009801d0136011c49b401d8fd6004c079893508b204f410a88a4801f04c40548050801b01cc495400b80160034007802501d601b400e8033030600e402c80df00be1f843c680d510b500e601980d9123200d4401403392ea017c49340258016003c0068095013e23d2007c089001b) (ReplayFast.packedGroup 3 0x622009c00f023200040c4800101160e6a007c00d0016026c00780270026034c011401380021e744aa80070042266c281838c801f009c0ce400d8002003400980f30142116409e851d1165003600087fd001a04f407280e701d204040074011804e01b2007c00101b612844c980bd0f95003600580010f36001c000813102861572005c00110e1000e0078002800b002c001c005013e23f40028003001300bc0064003800a027c4c28005013e210c002809f000a005400f80030012005c03f800500220ec4097814b1109004600d80190456004444540198022222200bc005013e0014001800900fe00aa004c01f0006)) (q (ReplayFast.packedGroup 2 0xc1da800b0026009c00a800f00021ff43f587630136001c0b687fa802b009c000818d000e1e6400e87908027002c009818d000e000401a87a0802700043fc400f80021fd2006c003000200340078013010a005400b811d096212cc24f899312a604e408080e301d2036a00bc00112cd005608c800f0002) (ReplayFast.packedGroup 1 0x5001200044898001000601744b240038006000447140038002000c0be817f002222da001c00d0262)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15226 : (runProg 6 (evenMask 217) (s15226,get4 s15226 0) p15226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h57 h66 h67 h74 h77 h83 h85 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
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
  have u115 := (R u51 Z2575 51)
  have u52 := (R u55 (R u51 (R u49 Z2576 49) 51) 55)
  have u59 := (R u55 (R u51 (R u49 Z2586 49) 51) 55)
  have u35 := (R u55 (R u51 (R u49 Z2587 49) 51) 55)
  have good : Claims4 f s15226 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z7008 u35 35) u70 70),(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z3104 u116 116),Z5280⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z7376,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z2136,Z3433,Z5849⟩,⟨⟨Z1148,(R (R Z7566 u59 59) u82 82),Z1148,Z1148⟩,(R u112 Z2375 112),Z3759,(R Z6400 u82 82)⟩,⟨⟨Z1485,(R Z7815 u59 59),Z1485,Z1485⟩,Z2774,Z5059,(R (R Z6803 u68 68) u82 82)⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),(R (R Z7073 u35 35) u77 77),(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,(R (R Z1923 u69 69) u97 97),Z3157,Z5480⟩,⟨⟨(R Z639 u9 9),(R (R Z7442 u59 59) u77 77),(R Z639 u9 9),(R Z639 u9 9)⟩,Z2230,Z3491,(R Z6026 u68 68)⟩,⟨⟨Z1281,Z7711,Z1281,Z1281⟩,(R u112 Z2434 112),Z3860,(R Z6574 u35 35)⟩,⟨(R u32 Z1533 32),(R u55 (R u51 Z2805 51) 55),Z5100,(R (R Z6855 u35 35) u68 68)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z7160 u52 52) u116 116),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u55 Z1997 55),Z3264,Z5652⟩,⟨⟨(R Z772 u77 77),(R (R (R Z7474 u52 52) u77 77) u116 116),(R Z772 u77 77),(R Z772 u77 77)⟩,(R u112 Z2279 112),Z3613,Z6126⟩,⟨⟨(R (R Z1382 u19 19) u59 59),(R Z7743 u98 98),(R (R Z1382 u19 19) u59 59),(R (R Z1382 u19 19) u59 59)⟩,(R u112 Z2475 112),Z3881,Z6636⟩,⟨(R u96 Z1599 96),Z2958,Z5152,(R Z6924 u70 70)⟩⟩,⟨⟨⟨(R u74 (R u66 Z505 66) 74),(R Z7351 u59 59),(R u74 (R u66 Z505 66) 74),(R u74 (R u66 Z505 66) 74)⟩,(R u112 Z2064 112),Z3327,Z5744⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R Z7532 u35 35) u82 82),(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,Z2342,Z3666,(R Z6318 u77 77)⟩,⟨⟨(R u32 Z1431 32),(R (R (R Z7782 u35 35) u52 52) u116 116),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R (R (R Z2574 u82 82) u98 98) u116 116),Z4858,(R (R (R Z6721 u68 68) u70 70) u98 98)⟩,⟨(R u96 Z1646 96),Z3031,Z5224,(R Z6985 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z7014 u59 59) u70 70),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1839 u35 35) u52 52),Z3115,Z5304⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z7395 u59 59),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R u74 Z2166 74),Z3445,Z5870⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z7692 u98 98),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R u112 Z2385 112),Z3764,(R (R Z6512 u52 52) u116 116)⟩,⟨⟨(R (R Z1513 u77 77) u85 85),(R (R Z7836 u52 52) u116 116),(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,Z2778,Z5065,(R (R Z6830 u35 35) u68 68)⟩⟩,⟨⟨⟨Z267,(R (R (R Z7089 u52 52) u82 82) u116 116),Z267,Z267⟩,Z1931,Z3180,Z5537⟩,⟨⟨Z679,(R (R Z7452 u77 77) u98 98),Z679,Z679⟩,Z2237,Z3521,(R (R Z6046 u70 70) u82 82)⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R (R Z7720 u52 52) u116 116),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,(R u48 Z2457 48),Z3868,(R Z6583 u35 35)⟩,⟨(R u96 Z1548 96),(R Z2892 u116 116),Z5114,(R Z6860 u68 68)⟩⟩,⟨⟨⟨Z360,(R (R (R Z7301 u52 52) u77 77) u116 116),Z360,Z360⟩,Z2016,(R u48 (R u32 Z3284 32) 48),Z5692⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7488 u59 59) u77 77),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2295,Z3617,(R (R Z6148 u52 52) u116 116)⟩,⟨⟨(R u83 Z1397 83),(R (R (R Z7756 u52 52) u98 98) u116 116),(R u83 Z1397 83),(R u83 Z1397 83)⟩,(R u112 Z2479 112),Z4751,(R (R Z6656 u52 52) u116 116)⟩,⟨(R u96 Z1606 96),Z2984,Z5178,(R (R Z6935 u70 70) u77 77)⟩⟩,⟨⟨⟨Z518,(R Z7355 u98 98),Z518,Z518⟩,(R u112 Z2074 112),Z3335,Z5748⟩,⟨⟨Z989,(R Z7539 u82 82),Z989,Z989⟩,(R Z2346 u77 77),Z3675,(R Z6332 u77 77)⟩,⟨⟨(R u96 Z1445 96),(R (R Z7794 u35 35) u59 59),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R (R Z2731 u85 85) u119 119),Z4910,(R Z6737 u68 68)⟩,⟨(R u96 Z1651 96),Z3041,Z5247,(R Z6991 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),(R (R (R Z7024 u52 52) u70 70) u116 116),(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R Z1896 u33 33) u53 53),Z3132,Z5368⟩,⟨⟨(R Z591 u10 10),(R (R Z7403 u77 77) u82 82),(R Z591 u10 10),(R Z591 u10 10)⟩,(R Z2183 u98 98),Z3452,(R (R Z5954 u68 68) u70 70)⟩,⟨⟨(R u96 Z1229 96),(R Z7698 u35 35),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2405 48),Z3827,Z6530⟩,⟨(R (R Z1517 u77 77) u85 85),Z2785,Z5069,(R (R (R Z6839 u35 35) u68 68) u98 98)⟩⟩,⟨⟨⟨Z309,(R (R Z7128 u35 35) u98 98),Z309,Z309⟩,Z1948,Z3189,Z5568⟩,⟨⟨(R (R Z721 u70 70) u77 77),(R (R Z7456 u35 35) u77 77),(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,(R u48 Z2249 48),Z3553,(R (R (R Z6078 u52 52) u70 70) u116 116)⟩,⟨⟨Z1316,(R Z7732 u59 59),Z1316,Z1316⟩,(R u48 Z2465 48),Z3872,Z6602⟩,⟨(R u32 Z1574 32),(R u113 Z2928 113),Z5137,(R (R (R Z6869 u52 52) u68 68) u116 116)⟩⟩,⟨⟨⟨Z379,(R Z7317 u82 82),Z379,Z379⟩,(R Z2028 u119 119),(R u112 (R u96 Z3310 96) 112),Z5712⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z7516 u52 52) u82 82) u116 116),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2312,Z3632,(R (R Z6270 u52 52) u116 116)⟩,⟨⟨(R u83 Z1406 83),(R Z7769 u35 35),(R u83 Z1406 83),(R u83 Z1406 83)⟩,(R u112 Z2484 112),Z4769,(R (R Z6672 u52 52) u116 116)⟩,⟨(R u32 Z1632 32),Z2990,Z5186,(R (R Z6945 u70 70) u77 77)⟩⟩,⟨⟨⟨Z531,(R (R (R Z7364 u35 35) u52 52) u116 116),Z531,Z531⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3384,Z5807⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R Z7545 u82 82),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,(R u48 Z2351 48),Z3701,(R Z6346 u77 77)⟩,⟨⟨(R u96 Z1457 96),Z7798,(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2750,Z4932,(R (R (R (R Z6787 u52 52) u68 68) u77 77) u116 116)⟩,⟨(R u96 Z1656 96),(R Z3049 u115 115),Z5261,(R (R (R (R Z6995 u52 52) u70 70) u98 98) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R (R Z7034 u59 59) u70 70),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,Z1905,Z3153,Z5455⟩,⟨⟨Z627,(R (R Z7434 u77 77) u98 98),Z627,Z627⟩,Z2217,Z3460,(R (R Z5974 u68 68) u82 82)⟩,⟨⟨Z1254,Z7705,Z1254,Z1254⟩,(R u112 Z2428 112),Z3832,(R (R (R Z6548 u52 52) u98 98) u116 116)⟩,⟨(R u32 Z1522 32),(R u55 (R u51 Z2794 51) 55),Z5083,(R (R Z6848 u35 35) u68 68)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z7146 u52 52) u116 116),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R (R Z1976 u70 70) u98 98),Z3210,Z5586⟩,⟨⟨Z737,(R (R (R Z7462 u52 52) u77 77) u116 116),Z737,Z737⟩,(R u48 Z2260 48),Z3561,(R Z6098 u70 70)⟩,⟨⟨(R u74 Z1343 74),(R (R (R Z7739 u35 35) u59 59) u98 98),(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u48 Z2471 48),Z3876,Z6618⟩,⟨(R u32 Z1579 32),(R u113 Z2936 113),Z5144,(R (R Z6892 u35 35) u70 70)⟩⟩,⟨⟨⟨(R u74 Z497 74),Z7345,(R u74 Z497 74),(R u74 Z497 74)⟩,(R u48 Z2048 48),Z3322,Z5730⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z7523 u82 82) u98 98),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z2326,Z3641,(R Z6306 u77 77)⟩,⟨⟨(R u32 Z1420 32),(R Z7775 u35 35),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u113 Z2508 113),Z4802,Z6706⟩,⟨(R u32 Z1642 32),Z2995,Z5203,(R (R (R Z6957 u59 59) u70 70) u82 82)⟩⟩,⟨⟨⟨Z544,Z7370,Z544,Z544⟩,(R (R Z2131 u73 73) u97 97),Z3395,Z5830⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z7552 u52 52) u82 82) u116 116),(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,(R u48 Z2361 48),Z3708,(R (R (R Z6380 u52 52) u82 82) u116 116)⟩,⟨⟨Z1476,(R (R Z7805 u52 52) u116 116),Z1476,Z1476⟩,Z2763,Z5003,(R (R Z6798 u68 68) u82 82)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z3077 u52 52) u59 59),Z5265,(R (R (R (R Z7003 u35 35) u52 52) u70 70) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R Z7009 u70 70),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3105,Z5293⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z7381 u59 59),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,Z2144,Z3434,Z5859⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),(R (R Z7688 u35 35) u98 98),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,(R u112 Z2376 112),Z3760,(R Z6498 u35 35)⟩,⟨⟨(R u21 Z1486 21),(R Z7817 u59 59),(R u21 Z1486 21),(R u21 Z1486 21)⟩,Z2775,Z5060,(R (R (R Z6804 u59 59) u68 68) u82 82)⟩⟩,⟨⟨⟨Z261,(R Z7075 u77 77),Z261,Z261⟩,Z1924,Z3158,Z5502⟩,⟨⟨(R Z643 u9 9),(R Z7443 u77 77),(R Z643 u9 9),(R Z643 u9 9)⟩,Z2231,Z3495,(R Z6030 u70 70)⟩,⟨⟨Z1284,Z7713,Z1284,Z1284⟩,(R u112 Z2435 112),Z3861,(R (R (R Z6578 u35 35) u52 52) u116 116)⟩,⟨(R u32 Z1534 32),(R u55 (R u51 Z2806 51) 55),Z5101,(R Z6856 u68 68)⟩⟩,⟨⟨⟨Z354,(R (R (R Z7161 u52 52) u59 59) u116 116),Z354,Z354⟩,(R Z1999 u35 35),(R u48 (R u32 Z3274 32) 48),Z5658⟩,⟨⟨(R Z773 u77 77),(R (R (R Z7476 u52 52) u77 77) u116 116),(R Z773 u77 77),(R Z773 u77 77)⟩,(R u112 Z2285 112),Z3614,(R Z6130 u98 98)⟩,⟨⟨(R Z1383 u59 59),(R (R Z7746 u59 59) u98 98),(R Z1383 u59 59),(R Z1383 u59 59)⟩,(R u112 Z2476 112),Z3885,Z6644⟩,⟨(R u96 Z1600 96),Z2959,Z5160,(R Z6925 u70 70)⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),Z7352,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,(R u112 Z2065 112),Z3328,Z5745⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R (R (R Z7533 u35 35) u52 52) u82 82) u116 116),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,(R Z2343 u77 77),Z3668,(R (R (R Z6326 u52 52) u77 77) u116 116)⟩,⟨⟨(R u32 Z1432 32),(R (R (R Z7784 u35 35) u52 52) u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u113 Z2712 113),Z4900,(R (R (R Z6722 u35 35) u68 68) u70 70)⟩,⟨(R u96 Z1647 96),Z3032,Z5230,(R (R (R Z6986 u52 52) u70 70) u116 116)⟩⟩⟩,⟨⟨⟨⟨Z146,(R (R (R Z7016 u52 52) u70 70) u116 116),Z146,Z146⟩,(R (R (R Z1870 u68 68) u98 98) u116 116),Z3121,Z5305⟩,⟨⟨Z565,(R Z7397 u59 59),Z565,Z565⟩,Z2168,Z3446,Z5871⟩,⟨⟨(R u32 Z1215 32),(R (R Z7695 u59 59) u98 98),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2402 48),Z3813,Z6516⟩,⟨⟨(R Z1514 u85 85),(R (R Z7841 u52 52) u116 116),(R Z1514 u85 85),(R Z1514 u85 85)⟩,Z2780,Z5066,(R Z6831 u68 68)⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z7094 u82 82),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1934,Z3181,Z5538⟩,⟨⟨Z680,(R (R Z7453 u35 35) u77 77),Z680,Z680⟩,Z2238,Z3522,(R Z6058 u70 70)⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R (R (R Z7721 u52 52) u59 59) u116 116),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,(R u48 Z2458 48),Z3869,(R Z6592 u35 35)⟩,⟨(R u96 Z1556 96),(R u113 Z2921 113),Z5122,(R (R Z6861 u59 59) u68 68)⟩⟩,⟨⟨⟨Z366,(R Z7309 u82 82),Z366,Z366⟩,Z2021,(R u112 (R u96 Z3300 96) 112),Z5704⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7512 u82 82) u98 98),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2304,Z3618,Z6150⟩,⟨⟨(R u83 Z1400 83),(R (R (R (R Z7757 u52 52) u59 59) u98 98) u116 116),(R u83 Z1400 83),(R u83 Z1400 83)⟩,(R u112 Z2480 112),Z4757,(R (R Z6664 u52 52) u116 116)⟩,⟨(R u96 Z1607 96),Z2985,Z5183,(R (R (R Z6937 u35 35) u70 70) u77 77)⟩⟩,⟨⟨⟨Z519,(R (R Z7360 u59 59) u98 98),Z519,Z519⟩,Z2083,Z3337,Z5749⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z7540 u52 52) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,(R Z2347 u77 77),Z3679,(R Z6338 u77 77)⟩,⟨⟨(R u96 Z1446 96),(R Z7795 u35 35),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2734,Z4912,(R (R Z6765 u68 68) u82 82)⟩,⟨(R u96 Z1653 96),Z3044,Z5253,(R (R (R Z6992 u35 35) u70 70) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R (R (R (R Z7025 u52 52) u59 59) u70 70) u116 116),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,(R (R Z1897 u33 33) u53 53),Z3133,Z5413⟩,⟨⟨(R Z616 u68 68),(R (R Z7404 u77 77) u82 82),(R Z616 u68 68),(R Z616 u68 68)⟩,Z2189,Z3454,(R (R Z5956 u68 68) u70 70)⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z7699 u35 35) u52 52) u116 116),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2407 48),Z3828,Z6532⟩,⟨(R (R Z1518 u77 77) u85 85),Z2786,Z5070,(R (R Z6840 u68 68) u98 98)⟩⟩,⟨⟨⟨Z321,(R (R (R Z7131 u52 52) u98 98) u116 116),Z321,Z321⟩,(R Z1971 u98 98),Z3206,Z5571⟩,⟨⟨Z724,(R (R Z7458 u35 35) u77 77),Z724,Z724⟩,(R u48 Z2254 48),Z3557,(R (R (R Z6080 u52 52) u70 70) u116 116)⟩,⟨⟨(R Z1330 u10 10),(R (R (R (R Z7735 u35 35) u52 52) u98 98) u116 116),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u48 Z2466 48),Z3873,(R (R Z6606 u52 52) u116 116)⟩,⟨(R u32 Z1575 32),(R u113 Z2930 113),Z5138,(R (R (R Z6871 u52 52) u68 68) u116 116)⟩⟩,⟨⟨⟨Z389,(R (R Z7318 u59 59) u82 82),Z389,Z389⟩,(R u48 Z2039 48),Z3317,Z5720⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7520 u59 59) u82 82),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2313,Z3635,(R (R Z6272 u52 52) u116 116)⟩,⟨⟨Z1409,(R (R (R Z7770 u35 35) u52 52) u116 116),Z1409,Z1409⟩,(R u112 Z2485 112),Z4773,Z6680⟩,⟨(R u32 Z1633 32),Z2991,Z5189,(R (R (R Z6950 u35 35) u70 70) u82 82)⟩⟩,⟨⟨⟨Z532,(R Z7365 u35 35),Z532,Z532⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3385,Z5812⟩,⟨⟨(R u21 Z1101 21),(R (R (R Z7546 u52 52) u82 82) u116 116),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u48 Z2352 48),Z3703,(R Z6348 u77 77)⟩,⟨⟨(R u96 Z1458 96),Z7800,(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2754,Z4955,(R (R Z6790 u68 68) u77 77)⟩,⟨(R u96 Z1657 96),(R Z3050 u115 115),Z5262,(R (R (R Z6999 u59 59) u70 70) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),(R (R Z7036 u59 59) u70 70),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1919 u69 69) u97 97),Z3154,Z5459⟩,⟨⟨Z628,(R (R Z7435 u35 35) u77 77),Z628,Z628⟩,Z2223,Z3462,(R (R Z5994 u35 35) u68 68)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7706 u52 52) u116 116),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u112 Z2429 112),Z3849,(R Z6550 u98 98)⟩,⟨(R u32 Z1523 32),(R u55 Z2795 55),Z5091,(R (R (R (R Z6850 u35 35) u52 52) u68 68) u116 116)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z7152 u52 52) u116 116),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1977,(R Z3234 u59 59),Z5597⟩,⟨⟨Z738,(R (R (R Z7468 u52 52) u77 77) u116 116),Z738,Z738⟩,(R u48 Z2261 48),Z3564,(R Z6100 u70 70)⟩,⟨⟨(R Z1355 u82 82),(R (R Z7740 u35 35) u98 98),(R Z1355 u82 82),(R Z1355 u82 82)⟩,(R u112 Z2472 112),Z3878,(R Z6621 u59 59)⟩,⟨(R u32 Z1580 32),(R u113 Z2937 113),Z5145,(R (R (R Z6895 u52 52) u70 70) u116 116)⟩⟩,⟨⟨⟨(R u74 Z498 74),Z7346,(R u74 Z498 74),(R u74 Z498 74)⟩,(R u48 Z2050 48),Z3323,Z5731⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R (R Z7525 u52 52) u82 82) u98 98) u116 116),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z2327,Z3656,(R Z6308 u77 77)⟩,⟨⟨(R u32 Z1425 32),(R (R (R Z7776 u35 35) u52 52) u116 116),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u113 Z2515 113),Z4812,Z6708⟩,⟨(R u96 Z1643 96),Z2998,Z5211,(R (R Z6982 u70 70) u98 98)⟩⟩,⟨⟨⟨Z545,(R (R Z7371 u52 52) u116 116),Z545,Z545⟩,(R (R Z2133 u73 73) u97 97),Z3397,Z5831⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R (R (R Z7554 u52 52) u82 82) u116 116),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R u48 Z2362 48),Z3710,(R Z6384 u82 82)⟩,⟨⟨(R u21 Z1480 21),(R (R (R Z7806 u52 52) u59 59) u116 116),(R u21 Z1480 21),(R u21 Z1480 21)⟩,Z2764,Z5007,(R (R Z6799 u68 68) u82 82)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z3078 u52 52),Z5266,(R (R Z7004 u35 35) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),(R (R (R Z7010 u52 52) u70 70) u116 116),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3108,Z5298⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R (R Z7386 u52 52) u59 59) u116 116),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R Z2159 u10 10),Z3437,Z5865⟩,⟨⟨(R u83 Z1180 83),(R Z7690 u98 98),(R u83 Z1180 83),(R u83 Z1180 83)⟩,(R u112 Z2377 112),Z3762,Z6502⟩,⟨⟨Z1499,(R (R (R Z7821 u52 52) u59 59) u116 116),Z1499,Z1499⟩,Z2776,Z5062,(R (R Z6805 u68 68) u82 82)⟩⟩,⟨⟨⟨Z262,(R (R (R Z7076 u52 52) u77 77) u116 116),Z262,Z262⟩,Z1925,Z3163,Z5505⟩,⟨⟨(R Z644 u9 9),(R (R (R Z7444 u35 35) u77 77) u98 98),(R Z644 u9 9),(R Z644 u9 9)⟩,Z2232,Z3496,(R (R Z6042 u70 70) u77 77)⟩,⟨⟨(R Z1302 u81 81),(R Z7716 u59 59),(R Z1302 u81 81),(R Z1302 u81 81)⟩,(R u112 Z2436 112),Z3862,(R (R (R Z6580 u35 35) u52 52) u116 116)⟩,⟨(R u32 Z1535 32),(R Z2866 u52 52),Z5104,(R (R (R Z6857 u52 52) u68 68) u116 116)⟩⟩,⟨⟨⟨Z357,(R (R Z7162 u52 52) u116 116),Z357,Z357⟩,Z2010,(R u48 (R u32 Z3280 32) 48),Z5662⟩,⟨⟨(R Z774 u77 77),(R (R (R (R Z7477 u52 52) u59 59) u77 77) u116 116),(R Z774 u77 77),(R Z774 u77 77)⟩,(R u112 Z2286 112),Z3615,Z6142⟩,⟨⟨(R u83 Z1388 83),(R (R Z7752 u59 59) u98 98),(R u83 Z1388 83),(R u83 Z1388 83)⟩,(R u112 Z2477 112),Z3886,(R Z6646 u59 59)⟩,⟨(R u96 Z1604 96),(R (R Z2967 u50 50) u57 57),Z5167,(R (R (R Z6926 u52 52) u70 70) u116 116)⟩⟩,⟨⟨⟨Z512,(R (R Z7353 u35 35) u98 98),Z512,Z512⟩,(R u112 Z2067 112),Z3331,Z5746⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R Z7534 u35 35) u82 82),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,(R Z2344 u77 77),Z3670,(R (R (R Z6328 u52 52) u77 77) u116 116)⟩,⟨⟨(R u96 Z1440 96),(R (R (R (R Z7785 u35 35) u52 52) u59 59) u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u113 Z2713 113),Z4903,(R (R Z6724 u68 68) u70 70)⟩,⟨(R u96 Z1649 96),Z3035,Z5236,(R Z6987 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z7020 u59 59) u70 70),Z158,Z158⟩,Z1871,(R (R Z3130 u53 53) u57 57),Z5306⟩,⟨⟨(R Z588 u10 10),(R (R Z7400 u77 77) u82 82),(R Z588 u10 10),(R Z588 u10 10)⟩,(R u74 Z2169 74),Z3447,(R Z5879 u70 70)⟩,⟨⟨(R u32 Z1218 32),(R Z7696 u98 98),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2403 48),Z3817,Z6524⟩,⟨⟨(R Z1515 u77 77),(R (R (R Z7842 u52 52) u59 59) u116 116),(R Z1515 u77 77),(R Z1515 u77 77)⟩,Z2782,Z5067,(R Z6832 u68 68)⟩⟩,⟨⟨⟨Z300,Z7121,Z300,Z300⟩,Z1937,Z3182,Z5540⟩,⟨⟨(R Z694 u10 10),(R (R Z7454 u35 35) u77 77),(R Z694 u10 10),(R Z694 u10 10)⟩,(R u48 Z2243 48),Z3524,(R (R Z6062 u70 70) u98 98)⟩,⟨⟨Z1307,(R (R Z7722 u52 52) u116 116),Z1307,Z1307⟩,(R u48 Z2461 48),Z3870,(R (R Z6594 u35 35) u59 59)⟩,⟨(R u96 Z1558 96),(R u113 Z2924 113),Z5127,(R (R (R Z6863 u52 52) u68 68) u116 116)⟩⟩,⟨⟨⟨Z377,(R Z7312 u82 82),Z377,Z377⟩,(R Z2024 u119 119),(R u112 (R u96 Z3306 96) 112),Z5706⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7514 u82 82),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2308,Z3619,(R Z6162 u59 59)⟩,⟨⟨(R u83 Z1401 83),(R (R Z7761 u59 59) u98 98),(R u83 Z1401 83),(R u83 Z1401 83)⟩,(R u112 Z2482 112),Z4763,(R (R (R Z6668 u52 52) u59 59) u116 116)⟩,⟨(R u32 Z1627 32),Z2988,Z5184,(R (R Z6938 u70 70) u77 77)⟩⟩,⟨⟨⟨Z529,(R Z7362 u35 35),Z529,Z529⟩,Z2084,Z3339,Z5752⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R Z7543 u82 82),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,(R u48 Z2349 48),Z3684,(R Z6340 u77 77)⟩,⟨⟨(R u96 Z1450 96),(R (R Z7796 u35 35) u59 59),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2748,Z4916,(R Z6768 u68 68)⟩,⟨(R u96 Z1654 96),(R Z3046 u115 115),Z5259,(R (R Z6993 u70 70) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),(R (R (R Z7026 u52 52) u70 70) u116 116),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1899,Z3147,Z5414⟩,⟨⟨Z621,(R (R (R (R Z7405 u52 52) u77 77) u82 82) u116 116),Z621,Z621⟩,Z2193,Z3455,(R Z5958 u68 68)⟩,⟨⟨(R u96 Z1238 96),(R (R Z7703 u35 35) u59 59),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2408 48),Z3829,(R (R Z6534 u35 35) u98 98)⟩,⟨(R u32 Z1520 32),(R u55 (R u51 Z2792 51) 55),Z5071,(R (R Z6841 u68 68) u98 98)⟩⟩,⟨⟨⟨Z322,(R Z7140 u35 35),Z322,Z322⟩,(R (R Z1972 u70 70) u98 98),Z3207,Z5580⟩,⟨⟨Z735,(R (R (R Z7459 u35 35) u59 59) u77 77),Z735,Z735⟩,(R u48 Z2255 48),Z3559,(R Z6084 u70 70)⟩,⟨⟨(R u74 Z1336 74),(R (R Z7736 u35 35) u98 98),(R u74 Z1336 74),(R u74 Z1336 74)⟩,(R u48 Z2467 48),Z3874,(R (R Z6608 u52 52) u116 116)⟩,⟨(R u32 Z1576 32),(R u113 Z2933 113),Z5141,(R (R (R Z6873 u52 52) u68 68) u116 116)⟩⟩,⟨⟨⟨(R Z403 u70 70),(R Z7343 u98 98),(R Z403 u70 70),(R Z403 u70 70)⟩,(R u48 Z2041 48),Z3319,Z5727⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7521 u82 82),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2314,Z3637,(R (R Z6294 u77 77) u82 82)⟩,⟨⟨(R u32 Z1414 32),(R Z7771 u35 35),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2487 112),Z4775,(R Z6684 u59 59)⟩,⟨(R u32 Z1636 32),Z2993,Z5192,(R (R Z6951 u70 70) u82 82)⟩⟩,⟨⟨⟨(R Z534 u9 9),(R Z7367 u35 35),(R Z534 u9 9),(R Z534 u9 9)⟩,Z2110,Z3392,Z5813⟩,⟨⟨(R u21 Z1102 21),(R (R Z7550 u59 59) u82 82),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u48 Z2359 48),Z3704,(R Z6370 u82 82)⟩,⟨⟨Z1466,Z7802,Z1466,Z1466⟩,(R (R Z2756 u50 50) u53 53),Z4957,(R (R Z6795 u68 68) u82 82)⟩,⟨(R u96 Z1658 96),(R Z3051 u115 115),Z5263,(R (R Z7001 u35 35) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z7057,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,(R (R Z1920 u69 69) u97 97),Z3155,Z5463⟩,⟨⟨Z632,(R (R (R Z7438 u52 52) u77 77) u116 116),Z632,Z632⟩,Z2226,Z3465,(R Z5998 u68 68)⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7707,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 Z2430 112),Z3854,(R Z6566 u98 98)⟩,⟨(R u32 Z1531 32),(R u55 Z2796 55),Z5093,(R (R Z6851 u35 35) u68 68)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z7156 u59 59),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u55 Z1987 55),(R Z3261 u119 119),Z5603⟩,⟨⟨Z740,(R Z7471 u77 77),Z740,Z740⟩,(R u112 Z2269 112),Z3572,(R Z6110 u77 77)⟩,⟨⟨Z1360,(R Z7741 u98 98),Z1360,Z1360⟩,(R u112 Z2473 112),Z3879,(R Z6623 u59 59)⟩,⟨(R u32 Z1581 32),(R u113 Z2939 113),Z5146,(R (R Z6918 u70 70) u82 82)⟩⟩,⟨⟨⟨(R u74 (R u66 Z500 66) 74),(R (R Z7347 u52 52) u116 116),(R u74 (R u66 Z500 66) 74),(R u74 (R u66 Z500 66) 74)⟩,(R u112 Z2058 112),Z3325,Z5733⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z7529 u59 59) u82 82) u98 98),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z2332,Z3661,(R (R Z6310 u77 77) u98 98)⟩,⟨⟨(R u32 Z1426 32),(R (R Z7780 u35 35) u59 59),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z4848,(R (R (R Z6716 u68 68) u70 70) u77 77)⟩,⟨(R u96 Z1644 96),Z3026,Z5213,(R (R Z6983 u35 35) u70 70)⟩⟩,⟨⟨⟨Z548,Z7372,Z548,Z548⟩,(R (R Z2134 u73 73) u97 97),Z3424,Z5833⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R (R (R (R Z7555 u52 52) u59 59) u82 82) u116 116),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,(R u48 Z2363 48),Z3756,(R Z6390 u82 82)⟩,⟨⟨(R u21 Z1483 21),(R (R Z7807 u52 52) u116 116),(R u21 Z1483 21),(R u21 Z1483 21)⟩,Z2769,Z5053,(R (R (R (R Z6800 u52 52) u68 68) u82 82) u116 116)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z3101,Z5267,(R (R Z7006 u35 35) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),(R Z7011 u70 70),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1818,Z3109,Z5303⟩,⟨⟨(R Z563 u67 67),(R (R Z7387 u52 52) u116 116),(R Z563 u67 67),(R Z563 u67 67)⟩,(R Z2162 u10 10),Z3439,Z5869⟩,⟨⟨(R u83 Z1191 83),(R (R (R Z7691 u52 52) u98 98) u116 116),(R u83 Z1191 83),(R u83 Z1191 83)⟩,(R u112 Z2378 112),Z3763,Z6508⟩,⟨⟨Z1505,(R Z7832 u59 59),Z1505,Z1505⟩,Z2777,Z5064,(R (R Z6829 u68 68) u98 98)⟩⟩,⟨⟨⟨Z263,(R (R Z7086 u35 35) u82 82),Z263,Z263⟩,Z1930,Z3179,Z5508⟩,⟨⟨Z671,(R (R (R (R Z7447 u52 52) u77 77) u98 98) u116 116),Z671,Z671⟩,Z2235,Z3517,(R (R Z6044 u70 70) u77 77)⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z7717,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,(R u48 Z2456 48),Z3866,(R Z6582 u35 35)⟩,⟨(R u96 Z1546 96),(R (R Z2891 u116 116) u119 119),Z5110,(R Z6858 u68 68)⟩⟩,⟨⟨⟨Z359,(R Z7296 u77 77),Z359,Z359⟩,Z2014,(R u48 (R u32 Z3283 32) 48),Z5679⟩,⟨⟨Z777,(R (R (R Z7478 u52 52) u77 77) u116 116),Z777,Z777⟩,(R u112 Z2287 112),Z3616,(R (R Z6146 u52 52) u116 116)⟩,⟨⟨Z1390,(R (R (R Z7754 u52 52) u98 98) u116 116),Z1390,Z1390⟩,(R u112 Z2478 112),Z4742,(R Z6648 u59 59)⟩,⟨(R u96 Z1605 96),Z2978,Z5173,(R Z6931 u70 70)⟩⟩,⟨⟨⟨Z517,(R Z7354 u98 98),Z517,Z517⟩,(R u112 Z2073 112),Z3333,Z5747⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R (R Z7537 u35 35) u59 59) u82 82),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,(R Z2345 u77 77),Z3672,(R Z6330 u77 77)⟩,⟨⟨(R u96 Z1444 96),(R (R (R Z7786 u35 35) u52 52) u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u113 Z2724 113),Z4904,(R (R (R Z6729 u59 59) u68 68) u70 70)⟩,⟨(R u96 Z1650 96),Z3037,Z5242,(R (R Z6990 u59 59) u70 70)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R (R Z7022 u52 52) u70 70) u116 116),Z159,Z159⟩,(R (R Z1894 u33 33) u53 53),(R (R Z3131 u53 53) u57 57),Z5309⟩,⟨⟨Z590,(R (R (R Z7401 u77 77) u82 82) u98 98),Z590,Z590⟩,(R u74 Z2172 74),Z3449,Z5951⟩,⟨⟨(R u32 Z1221 32),(R Z7697 u35 35),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2404 48),Z3823,(R Z6526 u59 59)⟩,⟨⟨(R (R Z1516 u77 77) u85 85),(R Z7852 u59 59),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,Z2784,Z5068,(R Z6834 u68 68)⟩⟩,⟨⟨⟨Z308,(R (R Z7122 u52 52) u116 116),Z308,Z308⟩,Z1943,Z3184,Z5541⟩,⟨⟨(R Z697 u10 10),(R (R (R (R Z7455 u35 35) u52 52) u77 77) u116 116),(R Z697 u10 10),(R Z697 u10 10)⟩,(R u48 Z2248 48),Z3525,(R (R Z6066 u35 35) u70 70)⟩,⟨⟨Z1312,Z7726,Z1312,Z1312⟩,(R u48 Z2462 48),Z3871,(R Z6598 u35 35)⟩,⟨(R u32 Z1573 32),(R u113 Z2927 113),Z5133,(R Z6866 u68 68)⟩⟩,⟨⟨⟨Z378,(R Z7313 u82 82),Z378,Z378⟩,(R Z2027 u119 119),(R u112 (R u96 Z3309 96) 112),Z5707⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7515 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2310,Z3620,Z6166⟩,⟨⟨(R u83 Z1404 83),(R (R Z7768 u59 59) u98 98),(R u83 Z1404 83),(R u83 Z1404 83)⟩,(R u112 Z2483 112),Z4767,(R (R Z6670 u52 52) u116 116)⟩,⟨(R u32 Z1628 32),Z2989,Z5185,(R (R (R (R Z6940 u52 52) u70 70) u77 77) u116 116)⟩⟩,⟨⟨⟨Z530,(R Z7363 u35 35),Z530,Z530⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3378,Z5784⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R Z7544 u59 59) u82 82),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,(R u48 Z2350 48),Z3697,(R (R Z6342 u59 59) u77 77)⟩,⟨⟨(R u96 Z1452 96),(R (R Z7797 u52 52) u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2749,Z4926,(R (R Z6782 u68 68) u77 77)⟩,⟨(R u96 Z1655 96),(R Z3047 u115 115),Z5260,(R (R Z6994 u70 70) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),(R (R Z7029 u59 59) u70 70),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1900,Z3152,Z5422⟩,⟨⟨Z622,(R (R Z7410 u77 77) u82 82),Z622,Z622⟩,Z2202,Z3456,(R (R Z5970 u68 68) u77 77)⟩,⟨⟨(R u96 Z1244 96),(R Z7704 u35 35),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2411 48),Z3830,(R (R (R Z6546 u52 52) u98 98) u116 116)⟩,⟨(R u32 Z1521 32),(R u55 (R u51 Z2793 51) 55),Z5072,(R (R (R Z6846 u59 59) u68 68) u98 98)⟩⟩,⟨⟨⟨Z326,(R Z7142 u35 35),Z326,Z326⟩,(R Z1974 u70 70),Z3208,Z5582⟩,⟨⟨Z736,(R (R Z7460 u35 35) u77 77),Z736,Z736⟩,(R u48 Z2259 48),Z3560,(R Z6090 u70 70)⟩,⟨⟨(R u74 Z1339 74),(R (R Z7738 u35 35) u98 98),(R u74 Z1339 74),(R u74 Z1339 74)⟩,(R u48 Z2468 48),Z3875,Z6610⟩,⟨(R u32 Z1578 32),(R u113 Z2934 113),Z5143,(R (R Z6876 u59 59) u68 68)⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),(R Z7344 u35 35),(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,(R u48 Z2045 48),Z3321,Z5728⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z7522 u35 35) u82 82) u98 98),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2315,Z3639,(R (R Z6296 u77 77) u82 82)⟩,⟨⟨(R u32 Z1419 32),(R (R Z7774 u35 35) u59 59),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u113 Z2507 113),Z4779,(R Z6704 u59 59)⟩,⟨(R u32 Z1638 32),Z2994,Z5197,(R (R (R (R Z6953 u52 52) u70 70) u82 82) u116 116)⟩⟩,⟨⟨⟨(R Z538 u9 9),(R (R Z7368 u35 35) u59 59),(R Z538 u9 9),(R Z538 u9 9)⟩,Z2121,Z3394,Z5816⟩,⟨⟨(R u21 Z1105 21),(R Z7551 u82 82),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u48 Z2360 48),Z3706,(R Z6374 u82 82)⟩,⟨⟨(R u21 Z1474 21),(R (R Z7803 u52 52) u116 116),(R u21 Z1474 21),(R u21 Z1474 21)⟩,(R (R Z2759 u50 50) u53 53),Z5001,(R (R (R Z6796 u68 68) u82 82) u98 98)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z3075 u59 59),Z5264,(R (R Z7002 u35 35) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),(R (R Z7062 u52 52) u116 116),(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1922 u69 69) u97 97),Z3156,Z5477⟩,⟨⟨Z634,(R Z7439 u77 77),Z634,Z634⟩,Z2229,Z3488,(R (R (R Z6006 u52 52) u68 68) u116 116)⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7710 u59 59),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 Z2432 112),Z3859,(R Z6569 u35 35)⟩,⟨(R u32 Z1532 32),(R u55 (R u51 Z2804 51) 55),Z5097,(R (R (R Z6854 u35 35) u59 59) u68 68)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R Z7158 u52 52) u116 116),(R Z351 u67 67),(R Z351 u67 67)⟩,(R u55 Z1993 55),(R Z3262 u119 119),Z5649⟩,⟨⟨Z749,(R (R Z7472 u59 59) u77 77),Z749,Z749⟩,(R u112 Z2273 112),Z3578,(R Z6112 u77 77)⟩,⟨⟨Z1372,(R (R (R Z7742 u52 52) u98 98) u116 116),Z1372,Z1372⟩,(R u112 Z2474 112),Z3880,(R (R Z6632 u52 52) u116 116)⟩,⟨(R u32 Z1582 32),Z2946,Z5147,(R Z6921 u70 70)⟩⟩,⟨⟨⟨(R u74 Z501 74),Z7348,(R u74 Z501 74),(R u74 Z501 74)⟩,(R u112 Z2061 112),Z3326,Z5743⟩,⟨⟨(R u83 Z967 83),(R (R Z7530 u82 82) u98 98),(R u83 Z967 83),(R u83 Z967 83)⟩,Z2338,Z3665,(R (R Z6314 u35 35) u77 77)⟩,⟨⟨(R u32 Z1430 32),(R Z7781 u35 35),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u113 Z2553 113),Z4854,(R (R (R Z6717 u68 68) u70 70) u82 82)⟩,⟨(R u96 Z1645 96),Z3029,Z5217,(R Z6984 u70 70)⟩⟩,⟨⟨⟨Z557,(R Z7375 u59 59),Z557,Z557⟩,(R (R Z2135 u73 73) u97 97),Z3427,Z5834⟩,⟨⟨(R (R Z1147 u70 70) u82 82),(R (R (R Z7556 u52 52) u82 82) u116 116),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,(R u48 Z2364 48),Z3758,(R Z6398 u82 82)⟩,⟨⟨(R u21 Z1484 21),(R Z7810 u59 59),(R u21 Z1484 21),(R u21 Z1484 21)⟩,Z2771,Z5058,(R (R Z6801 u68 68) u82 82)⟩,⟨Z1796,(R Z3103 u116 116),Z5272,(R (R (R Z7007 u35 35) u59 59) u70 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15226 ok15226)
