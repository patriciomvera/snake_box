import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s26073 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 57349) (lf 57349)) (node (lf 15637815465) (lf 8043591156435308150824) (lf 15637815465) (lf 15637815465)) (node (lf 59928551710789) (lf 675618017618608142) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590573) (lf 13153894450) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171471) (lf 7895918115857467949080) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 88519813840904) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 8707610881700160389140) (lf 14027432081) (lf 14027432081)) (node (lf 1153058410315186392) (lf 135253487173706) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10256632915856673923078) (lf 7822320290746845429784) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4094009373) (lf 5460875831733246869512) (lf 4094009373) (lf 4094009373)) (node (lf 14564270233) (lf 7305793441184017317910) (lf 14564270233) (lf 14564270233)) (lf 3178765)) (node (node (lf 121506572230797) (lf 8043681221830785957916) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459212463857246212) (lf 7231790286609372577804) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 761937) (lf 11140415526) (lf 761937) (lf 761937)) (lf 3424565))) (node (node (node (lf 4764852231) (lf 3342711) (lf 4764852231) (lf 4764852231)) (node (lf 12684992653) (lf 9298059825442386935848) (lf 12684992653) (lf 12684992653)) (node (lf 130305886871693) (lf 909805195020877838) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203907735727) (lf 1108013059601662002) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1187857) (lf 8043537104443686584344) (lf 1187857) (lf 1187857)) (node (lf 1107989974287310998) (lf 88520082276364) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 12544200349672429617172) (lf 1107966880112853012) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 14020102025499227422780) (lf 1108015258893467756) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 84122774184073) (lf 7896161310237346398232) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228341791) (lf 8781325793804024987656) (lf 4228341791) (lf 4228341791)) (node (lf 1810525) (lf 10067329046) (lf 1810525) (lf 1810525)) (lf 3162391)) (node (node (lf 86440483642843358226989070) (lf 7379454321087469649950) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1468220762757849094) (lf 693631316616495116) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1712289) (lf 9076707902657212792870) (lf 1712289) (lf 1712289)) (lf 3227973))) (node (node (node (lf 79791760605869319544422404) (lf 3539325) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131404458746023) (lf 8855401021365870575662) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197556239) (lf 8781695092272004923406) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192107241) (lf 8781560013969997512772) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10403094675) (lf 8043564126041450856472) (lf 10403094675) (lf 10403094675)) (node (lf 12416622761) (lf 1157560354097512468) (lf 12416622761) (lf 12416622761)) (node (lf 12618104422856315822150) (lf 127553281785876) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 1153061708849987774)) (node (node (lf 87421711769739) (lf 8855148809891132719132) (lf 87421711769739) (lf 87421711769739)) (node (lf 17114325167) (lf 1062924286098292744) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 909811792090644506) (lf 16980353237) (lf 16980353237)) (lf 3490077)) (node (node (lf 1319065) (lf 7600896314765679738910) (lf 1319065) (lf 1319065)) (node (lf 99135754527527676485861384) (lf 9395650572) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621357445551554600) (lf 129749620244522) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3391821))) (node (node (node (lf 42334217707533) (lf 6641530511643681980440) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686383) (lf 8043699252721969889338) (lf 16174686383) (lf 16174686383)) (node (lf 131406606491847) (lf 693635709294297108) (lf 131406606491847) (lf 131406606491847)) (node (lf 13798732086666477617206) (lf 8781695123058330501190) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 117108525670547) (lf 7822239225953552613400) (lf 117108525670547) (lf 117108525670547)) (node (lf 67623924883483) (lf 1318954) (lf 67623924883483) (lf 67623924883483)) (node (lf 1777753) (lf 8781397859094644441110) (lf 1777753) (lf 1777753)) (lf 3252619)) (node (node (lf 8043618171440365453450) (lf 8043564128240474112028) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548473) (lf 9076842994153359736840) (lf 1548473) (lf 1548473)) (node (lf 105785658223678075989245982) (lf 8707908122574102265882) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3244331)) (node (node (lf 100067236446375) (lf 8043708244528061857822) (lf 100067236446375) (lf 100067236446375)) (node (lf 8560262142083443753096) (lf 1062926486061547532) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68727060930605) (lf 111058862293034) (lf 68727060930605) (lf 68727060930605)) (lf 3293535)))) (node (node (node (node (lf 872488965) (lf 3211631) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 7896026211044618059816) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388872717) (lf 747675606824828942) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855504637150434525356) (lf 1062958370958917682) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 43432789811215) (lf 9297870665461944008728) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424767508503) (lf 725164211797442572) (lf 65424767508503) (lf 65424767508503)) (node (lf 14698602709) (lf 882786895388819476) (lf 14698602709) (lf 14698602709)) (node (lf 8523849851) (lf 9076861061328427384936) (lf 8523849851) (lf 8523849851))) (node (node (lf 118207768879251) (lf 9150485864056349065240) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685107373) (lf 7305550239107557474312) (lf 12685107373) (lf 12685107373)) (node (lf 52232909840411) (lf 891795197779296278) (lf 52232909840411) (lf 52232909840411)) (lf 3326221)) (node (node (lf 8117414157133615939732) (lf 8043708243428550230044) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 116561924391109) (lf 8781316788803793485836) (lf 116561924391109) (lf 116561924391109)) (node (lf 1827037) (lf 1062940778772709414) (lf 1827037) (lf 1827037)) (lf 3359035))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 8043744278822639026216) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 9529868302) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407411798191) (lf 1108015258624950322) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 44533509398537) (lf 9371702677753190219800) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825655849) (lf 1157509776561881108) (lf 3825655849) (lf 3825655849)) (node (lf 14564368581) (lf 8707745989688981749780) (lf 14564368581) (lf 14564368581)) (node (lf 140754468700348) (lf 16509780086) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 7969822190145161576584) (lf 9372062965723380514840) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8523341879) (lf 8781343808202534502408) (lf 8523341879) (lf 8523341879)) (node (lf 6241869853) (lf 8707610884998695272474) (lf 6241869853) (lf 6241869853)) (lf 3408153)) (node (node (lf 7010483411371519295630) (lf 9150341752166807830558) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 13826064583) (lf 8707610877302113878028) (lf 13826064583) (lf 13826064583)) (node (lf 15906709733) (lf 8781713119864653971494) (lf 15906709733) (lf 15906709733)) (lf 3211591))) (node (node (node (lf 109962438246537) (lf 3506559) (lf 109962438246537) (lf 109962438246537)) (node (lf 1071961176731410598) (lf 7822320306140008218676) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 100948774286038799349235726) (lf 1071934784827932686) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9445818464106941382832) (lf 127556503011396) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1269907) (lf 9371729699350954491928) (lf 1269907) (lf 1269907)) (node (lf 16711622825) (lf 88520753365014) (lf 16711622825) (lf 16711622825)) (node (lf 16577667287) (lf 129752305074196) (lf 16577667287) (lf 16577667287)) (lf 1056893)) (node (node (lf 120407060603027) (lf 6420223628153316507676) (lf 120407060603027) (lf 120407060603027)) (node (lf 516153) (lf 74774978379784) (lf 516153) (lf 516153)) (node (lf 16980353181) (lf 10335174682) (lf 16980353181) (lf 16980353181)) (lf 3522847)) (node (node (lf 15369412777) (lf 8855274911780210950174) (lf 15369412777) (lf 15369412777)) (node (lf 128107668906183) (lf 7453367388276404027404) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803273) (lf 8187691050) (lf 136905372803273) (lf 136905372803273)) (lf 3457359))) (node (node (node (lf 9887797121271134789636) (lf 7600761203478323494936) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11879653521) (lf 9150566947541339553850) (lf 11879653521) (lf 11879653521)) (node (lf 8191291231262545068174) (lf 7453178241490100633620) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140204310192311) (lf 130855172161606) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117110136316053) (lf 9297978751853001097240) (lf 117110136316053) (lf 117110136316053)) (node (lf 12752224443) (lf 2105394) (lf 12752224443) (lf 12752224443)) (node (lf 8120901717) (lf 82466727870486) (lf 8120901717) (lf 8120901717)) (lf 3318163)) (node (node (lf 33537051025429) (lf 7379517370382741323804) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515697) (lf 135249057988616) (lf 1515697) (lf 1515697)) (node (lf 14967070879) (lf 129752707727386) (lf 14967070879) (lf 14967070879)) (lf 3375405)) (node (node (lf 12215238823) (lf 9150566932148176764958) (lf 12215238823) (lf 12215238823)) (node (lf 181424653697099) (lf 135249326424076) (lf 181424653697099) (lf 181424653697099)) (node (lf 1639378441600868396) (lf 1071986461069115434) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3408225)))) (node (node (node (node (lf 4630618117) (lf 3342703) (lf 4630618117) (lf 4630618117)) (node (lf 163831125229611) (lf 7379535391378320605224) (lf 163831125229611) (lf 163831125229611)) (node (lf 100344237589254090412032012) (lf 78068681359374) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 1044946171204288562) (lf 1957999) (lf 1957999))) (node (node (lf 9961593105864873598982) (lf 6641584554839210524696) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 34638307581975) (lf 141296639754252) (lf 34638307581975) (lf 34638307581975)) (node (lf 14631485652) (lf 81372048080916) (lf 14631485652) (lf 14631485652)) (node (lf 8389615675) (lf 135255500439656) (lf 8389615675) (lf 8389615675))) (node (node (lf 963870386017198226) (lf 8043699234030272217112) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12685058205) (lf 666607514460258312) (lf 12685058205) (lf 12685058205)) (node (lf 12765696389844770185242) (lf 8781695096670051434518) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3326223)) (node (node (lf 17044242358287) (lf 9150566931048665137180) (lf 17044242358287) (lf 17044242358287)) (node (lf 1630279) (lf 675616913275142156) (lf 1630279) (lf 1630279)) (node (lf 1826977) (lf 91267652796454) (lf 1826977) (lf 1826977)) (lf 3408193))) (node (node (node (lf 22541129293829) (lf 3187075) (lf 22541129293829) (lf 22541129293829)) (node (lf 61026049810471) (lf 7379535393577343860780) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898132620) (lf 882783600478027790) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080995317913600174) (lf 130850071887922) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 82209907429036952849055752) (lf 6641611576436974796824) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825541145) (lf 81372517908500) (lf 3825541145) (lf 3825541145)) (node (lf 14295802005) (lf 108861583835156) (lf 14295802005) (lf 14295802005)) (lf 69827243729007)) (node (node (lf 50029859676187) (lf 6715326497336932417564) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325111) (lf 882780298319052808) (lf 12819325111) (lf 12819325111)) (node (lf 8389369933) (lf 882790193923702810) (lf 8389369933) (lf 8389369933)) (lf 3195163)) (node (node (lf 8191210140627843072142) (lf 6862972508620426952734) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535120453701) (lf 1062926485121482764) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941733) (lf 1071947978967466022) (lf 1941733) (lf 1941733)) (lf 3424585))) (node (node (node (lf 10403029131) (lf 8043483056850111528976) (lf 10403029131) (lf 10403029131)) (node (lf 3288719377) (lf 7822320307239519846454) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300559) (lf 5682272796012252938260) (lf 114912858300559) (lf 114912858300559)) (node (lf 1007667) (lf 130855037943876) (lf 1007667) (lf 1007667))) (node (node (lf 46731190542357) (lf 7600869289869380583448) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064422427) (lf 10805788698) (lf 33539064422427) (lf 33539064422427)) (node (lf 14967038151) (lf 135249863294996) (lf 14967038151) (lf 14967038151)) (lf 2105597)) (node (node (lf 102815008776339) (lf 8043537106642709839900) (lf 102815008776339) (lf 102815008776339)) (node (lf 1056829) (lf 882780301943144456) (lf 1056829) (lf 1056829)) (node (lf 8523604059) (lf 107762474844186) (lf 8523604059) (lf 8523604059)) (lf 3260711)) (node (node (lf 15302295720) (lf 7527172388865490616350) (lf 15302295720) (lf 15302295720)) (node (lf 114912455598217) (lf 108861046964236) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992018976014504) (lf 13153894442) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3539285))) (node (node (node (lf 112711552835723) (lf 6420178589958019465240) (lf 112711552835723) (lf 112711552835723)) (node (lf 3959873587) (lf 9372062992111659581512) (lf 3959873587) (lf 3959873587)) (node (lf 5436448785) (lf 84672327663636) (lf 5436448785) (lf 5436448785)) (node (lf 136356019486902) (lf 8781695125257353756746) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 954862087250813074) (lf 7600896311467144855576) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1548349) (lf 111059332448330) (lf 1548349) (lf 1548349)) (node (lf 14564384981) (lf 891795194289471510) (lf 14564384981) (lf 14564384981)) (lf 3449251)) (node (node (lf 51131384569883) (lf 7600896313666168111132) (lf 51131384569883) (lf 51131384569883)) (node (lf 2105521) (lf 639588116256112652) (lf 2105521) (lf 2105521)) (node (lf 17114587343) (lf 1071941381897699354) (lf 17114587343) (lf 17114587343)) (lf 3506477)) (node (node (lf 10920940892388331929608) (lf 7600833269868454576168) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 129206509478091) (lf 7231790287708884205582) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507057873069) (lf 16509747242) (lf 132507057873069) (lf 132507057873069)) (lf 3514795)))) (node (node (node (node (lf 2617319431) (lf 3506545) (lf 2617319431) (lf 2617319431)) (node (lf 90673421238059478307651596) (lf 8043618178033072422952) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082829) (lf 9529802766) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648379043718479918) (lf 1107996566926999602) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 927828394321764490) (lf 7527028270378879615000) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 135802102669479) (lf 882794047046451212) (lf 135802102669479) (lf 135802102669479)) (node (lf 14631485586) (lf 1044916484390141972) (lf 14631485586) (lf 14631485586)) (node (lf 69827243499579) (lf 9076870070726705397868) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 84626873552489231146975240) (lf 8855364980474223640600) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980091037) (lf 81372987424776) (lf 16980091037) (lf 16980091037)) (node (lf 14967070923) (lf 129752439291926) (lf 14967070923) (lf 14967070923)) (lf 3457297)) (node (node (lf 52228882915343) (lf 6420223629252828135454) (lf 52228882915343) (lf 52228882915343)) (node (lf 1468220762757857351) (lf 693631311247785996) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810593) (lf 108862791794726) (lf 1810593) (lf 1810593)) (lf 3522881))) (node (node (node (lf 40134926016521) (lf 3416479) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049777679) (lf 8043618181331607306286) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232104534087) (lf 8560199055398266290190) (lf 52232104534087) (lf 52232104534087)) (node (lf 62129856946281) (lf 8781541999571487998020) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7674638256168252850316) (lf 7527055291976643887128) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639157) (lf 909815645347594260) (lf 12416639157) (lf 12416639157)) (node (lf 48934106488855) (lf 111060607123476) (lf 48934106488855) (lf 48934106488855)) (lf 115457138711701987074490430)) (node (node (lf 1270064574955225115) (lf 7600770212876601507868) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12819292335) (lf 882780298319118344) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 10335109146) (lf 14832853197) (lf 14832853197)) (lf 3375389)) (node (node (lf 270361) (lf 6863008537417445982238) (lf 270361) (lf 270361)) (node (lf 57729259986953) (lf 891789696731332620) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 107756703334442) (lf 66528037642281) (lf 66528037642281)) (lf 3244363))) (node (node (node (lf 13624369291) (lf 8043681215233716191248) (lf 13624369291) (lf 13624369291)) (node (lf 7583703057) (lf 7822320309438543102010) (lf 7583703057) (lf 7583703057)) (node (lf 113813078204559) (lf 8559964871516177481748) (lf 113813078204559) (lf 113813078204559)) (node (lf 69827109511255) (lf 1107993268660912196) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 86321931657363) (lf 6863008534118911098904) (lf 86321931657363) (lf 86321931657363)) (node (lf 67624193450011) (lf 8657453098) (lf 67624193450011) (lf 67624193450011)) (node (lf 16577650839) (lf 84672461881366) (lf 16577650839) (lf 16577650839)) (lf 3187075)) (node (node (lf 6862900449933387776138) (lf 9297933718055750565916) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564857) (lf 111059801817096) (lf 1564857) (lf 1564857)) (node (lf 6376054815) (lf 891797396802551834) (lf 6376054815) (lf 6376054815)) (lf 3506473)) (node (node (lf 1324083581899038726) (lf 8043681222930297585694) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 8560262142083443769540) (lf 127552744914956) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943819) (lf 1044946171204288554) (lf 16040943819) (lf 16040943819)) (lf 3359067))) (node (node (node (lf 918820095555379338) (lf 7379409281792660979736) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1387141674337476628) (lf 725162012505718792) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 14027448521) (lf 747678905359712276) (lf 14027448521) (lf 14027448521)) (node (lf 13872528070710259286072) (lf 129755928952906) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 30238650343447) (lf 9297996766251510611992) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107771) (lf 2105466) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 1071939182068645910) (lf 14564368585) (lf 14564368585)) (lf 3383707)) (node (node (lf 85837127663781805736280076) (lf 8855274910680699322396) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 46734412128261) (lf 5682263784414951669772) (lf 46734412128261) (lf 46734412128261)) (node (lf 778333) (lf 91262820892710) (lf 778333) (lf 778333)) (lf 3195187)) (node (node (lf 11342766217) (lf 7379508369780556333096) (lf 11342766217) (lf 11342766217)) (node (lf 1053955576194228362) (lf 666610818363850766) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 139104396091597) (lf 909834881834975282) (lf 139104396091597) (lf 139104396091597)) (lf 3228009))))) (node (node (node (node (node (lf 17314136068) (lf 3244397) (lf 17314136068) (lf 17314136068)) (node (lf 12416524425) (lf 7379517376979811090472) (lf 12416524425) (lf 12416524425)) (node (lf 42336231399437) (lf 693632411296284686) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127393965) (lf 107760327360562) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 17043571204103) (lf 8043492068447412797464) (lf 17043571204103) (lf 17043571204103)) (node (lf 31339772796967) (lf 725160913262510092) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948553) (lf 91269397528596) (lf 16174948553) (lf 16174948553)) (node (lf 1153058410315055288) (lf 13556990026) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10256777031044749778950) (lf 7896107267041817853976) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8389107757) (lf 5534662808028219293704) (lf 8389107757) (lf 8389107757)) (node (lf 16711884953) (lf 107762206408726) (lf 16711884953) (lf 16711884953)) (lf 3244301)) (node (node (lf 103914386137229) (lf 9150485866255372320796) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111747322053) (lf 7305577262904345001996) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056861) (lf 91267652730918) (lf 1056861) (lf 1056861)) (lf 3359031))) (node (node (node (lf 2617434119) (lf 3375481) (lf 2617434119) (lf 2617434119)) (node (lf 15906349229) (lf 7822347321140702724136) (lf 15906349229) (lf 15906349229)) (node (lf 130306155323589) (lf 1044913185855258638) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507191861423) (lf 127551536955442) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 9346855575561) (lf 8855193843688383250456) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107986675685179542) (lf 725162013311025172) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1531274456747122708) (lf 81372048146452) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 114852675792889672121417788) (lf 135255903092846) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6789122479188201341064) (lf 8043744270026546003992) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8523341883) (lf 82472499068936) (lf 8523341883) (lf 8523341883)) (node (lf 6241869909) (lf 1107967979893473302) (lf 6241869909) (lf 6241869909)) (lf 3211543)) (node (node (lf 86441664369572614550798358) (lf 7527028273677414498334) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 118211393167559) (lf 747674506776330252) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445732885817342951584) (lf 909818392381833254) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293509))) (node (node (node (lf 110512261177481) (lf 3359103) (lf 110512261177481) (lf 110512261177481)) (node (lf 131403384938639) (lf 8855419035764380090414) (lf 131403384938639) (lf 131403384938639)) (node (lf 61029271330887) (lf 127552879132686) (lf 61029271330887) (lf 61029271330887)) (node (lf 9445818464107210014928) (lf 111063828348996) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1220755) (lf 8855220865286147522584) (lf 1220755) (lf 1220755)) (node (lf 12416622745) (lf 1062938032812687382) (lf 12416622745) (lf 12416622745)) (node (lf 12618104422856315822102) (lf 9076843000750429503508) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 1153061708313116862)) (node (node (lf 102815008792731) (lf 9150296715071022415900) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325151) (lf 1071931485487251464) (lf 17114325151) (lf 17114325151)) (node (lf 14832803997) (lf 1044919782925025306) (lf 14832803997) (lf 14832803997)) (lf 3522845)) (node (node (lf 1319057) (lf 7822257243650597011486) (lf 1319057) (lf 1319057)) (node (lf 114912455614661) (lf 1107962482066341900) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621361843598065704) (lf 130849266090026) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3457357))) (node (node (node (lf 42334217805837) (lf 6715317487938654404632) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686313) (lf 8043708259921224646714) (lf 11879686313) (lf 11879686313)) (node (lf 122609439662223) (lf 693635709831168020) (lf 122609439662223) (lf 122609439662223)) (node (lf 140204444672215) (lf 127556637229126) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 117110136283283) (lf 7896026202248525037592) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124558541550665770) (lf 111061479538738) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973401685) (lf 91269531746326) (lf 5973401685) (lf 5973401685)) (lf 3260675)) (node (node (lf 8043618172539877081226) (lf 8855220867485170778140) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548465) (lf 1044909888528777224) (lf 1548465) (lf 1548465)) (node (lf 14967070935) (lf 127553684439066) (lf 14967070935) (lf 14967070935)) (lf 3260715)) (node (node (lf 100067236446375) (lf 8043735266125826129950) (lf 100067236446375) (lf 100067236446375)) (node (lf 1663051) (lf 130851279847436) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 1071984262045827114) (lf 62129722466349) (lf 62129722466349)) (lf 3318163)))) (node (node (node (node (lf 1409359877) (lf 3244399) (lf 1409359877) (lf 1409359877)) (node (lf 1342104577880981547) (lf 8043600163634562908200) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 59929625468997) (lf 7231871352502177021966) (lf 59929625468997) (lf 59929625468997)) (node (lf 9298240007368015970476) (lf 1071965570347876402) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 43433863553039) (lf 9371657641756916432920) (lf 43433863553039) (lf 43433863553039)) (node (lf 34638307680279) (lf 693631317086257164) (lf 34638307680279) (lf 34638307680279)) (node (lf 14430150803) (lf 909808493555695636) (lf 14430150803) (lf 14430150803)) (node (lf 69827377979483) (lf 1062977063596425320) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 100615985488019) (lf 9298059816646293913624) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685107357) (lf 5534689829625983565832) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195803) (lf 111060741341206) (lf 67626341195803) (lf 67626341195803)) (lf 3211535)) (node (node (lf 8117414157133615939724) (lf 8043735265026314502172) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125358017413317) (lf 81373255860236) (lf 125358017413317) (lf 125358017413317)) (node (lf 1827033) (lf 1071947978161668134) (lf 1827033) (lf 1827033)) (lf 3506491))) (node (node (node (lf 13745036271623) (lf 3473785) (lf 13745036271623) (lf 13745036271623)) (node (lf 26941189349415) (lf 9150548923247225389096) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306960629901) (lf 1107963581577969678) (lf 130306960629901) (lf 130306960629901)) (node (lf 140203773255855) (lf 129750560243762) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 82208726765350394861289480) (lf 6420241640352802766872) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825655833) (lf 88520618491924) (lf 3825655833) (lf 3825655833)) (node (lf 14564368533) (lf 107762072190996) (lf 14564368533) (lf 14564368533)) (lf 1153060608667254972)) (node (node (lf 7969822190145161560200) (lf 6198817663272125448220) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228243487) (lf 747672308289945608) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 8781397861293667696666) (lf 6241820749) (lf 6241820749)) (lf 3424537)) (node (node (lf 8191075032088930599054) (lf 6862963501421172195358) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14362935495) (lf 8781397853597086302220) (lf 14362935495) (lf 14362935495)) (node (lf 15638241477) (lf 129753513033766) (lf 15638241477) (lf 15638241477)) (lf 3227975))) (node (node (node (lf 109962438312073) (lf 3539327) (lf 109962438312073) (lf 109962438312073)) (node (lf 1071953480082833550) (lf 7896107282434980642868) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 100949364644900102929432590) (lf 135249460641806) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9445818463007429755056) (lf 1044942873877610564) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1220629) (lf 6715425574329711493144) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 882794047985975322) (lf 16711622809) (lf 16711622809)) (node (lf 14564384919) (lf 9076861015148939018260) (lf 14564384919) (lf 14564384919)) (lf 1056889)) (node (node (lf 102814874558603) (lf 6862945485923151052828) (lf 102814874558603) (lf 102814874558603)) (node (lf 516145) (lf 8560172030501967134728) (lf 516145) (lf 516145)) (node (lf 1826911) (lf 1107970178647736346) (lf 1826911) (lf 1826911)) (lf 3162407)) (node (node (lf 15369412781) (lf 9150422816960100646942) (lf 15369412781) (lf 15369412781)) (node (lf 119310502125705) (lf 107761535320076) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803241) (lf 909834881834975274) (lf 136905372803241) (lf 136905372803241)) (lf 3391829))) (node (node (node (lf 95117487743115) (lf 8043483061248158040088) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686377) (lf 9298140900131284402234) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125297806) (lf 8559982885914686996500) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139654621749462) (lf 1071965571153510470) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 117110136348821) (lf 9371765728147973521432) (lf 117110136348821) (lf 117110136348821)) (node (lf 104466222637210) (lf 107762945048644) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973385241) (lf 10066673686) (lf 5973385241) (lf 5973385241)) (lf 3326211)) (node (node (lf 51129237069845) (lf 8043600157037493141532) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515681) (lf 9127804936) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 1062934182642941978) (lf 14967038159) (lf 14967038159)) (lf 3391789)) (node (node (lf 1384489) (lf 9298140884738121613342) (lf 1384489) (lf 1384489)) (node (lf 181425459003467) (lf 9396240396) (lf 181425459003467) (lf 181425459003467)) (node (lf 1639371844329504812) (lf 15838576682) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3440993)))) (node (node (node (node (lf 4630683653) (lf 3408241) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 7600896320263237877800) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 882783596853936142) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826572574799) (lf 1062960569982206002) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113809185431691) (lf 6715371531134182948888) (lf 113809185431691) (lf 113809185431691)) (node (lf 65425170161687) (lf 88520081686540) (lf 65425170161687) (lf 65425170161687)) (node (lf 119861130461330) (lf 882786895388885012) (lf 119861130461330) (lf 119861130461330)) (node (lf 68727731871803) (lf 15570255976) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 963870386419859607) (lf 7822347312344609701912) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091061) (lf 666607514997129224) (lf 16980091061) (lf 16980091061)) (node (lf 12765696388745191309338) (lf 127553416003606) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3375377)) (node (node (lf 34636696870935) (lf 9298140883638609985564) (lf 34636696870935) (lf 34636696870935)) (node (lf 47834058006599) (lf 8781325796003048243212) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810649) (lf 7453367402570055188518) (lf 1810649) (lf 1810649)) (lf 3440961))) (node (node (node (lf 40133315338245) (lf 3219847) (lf 40133315338245) (lf 40133315338245)) (node (lf 34637770743823) (lf 8043618180232095678508) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707854109071898083468) (lf 8560181040999756775438) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144046262788145326) (lf 16509747250) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 79724190736521) (lf 6715398552731947221016) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639529) (lf 141297176690708) (lf 8120639529) (lf 8120639529)) (node (lf 121510330671253) (lf 891794098267668500) (lf 121510330671253) (lf 121510330671253)) (lf 69826975227999)) (node (node (lf 50031738724379) (lf 6862900449926877265948) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 909801896485928968) (lf 12819325103) (lf 12819325103)) (node (lf 6241755165) (lf 891797393312661530) (lf 6241755165) (lf 6241755165)) (lf 3244315)) (node (node (lf 1318945) (lf 7379481342685233922078) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 1107962482066276364) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876165) (lf 135251071254566) (lf 1876165) (lf 1876165)) (lf 3490121))) (node (node (node (lf 13624254603) (lf 6862900443329807499280) (lf 13624254603) (lf 13624254603)) (node (lf 7583703087) (lf 7896107283534492270646) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967695) (lf 6124994653782087483412) (lf 131405666967695) (lf 131405666967695)) (node (lf 203417839386674) (lf 1071964471641882692) (lf 203417839386674) (lf 203417839386674))) (node (node (lf 46732801187861) (lf 7896017195049270280216) (lf 46732801187861) (lf 46732801187861)) (node (lf 67624059232283) (lf 1157560354500165658) (lf 67624059232283) (lf 67624059232283)) (node (lf 16577716439) (lf 9933111316) (lf 16577716439) (lf 16577716439)) (lf 2105593)) (node (node (lf 120407194820755) (lf 6862963500321660567580) (lf 120407194820755) (lf 120407194820755)) (node (lf 466993) (lf 108860778528776) (lf 466993) (lf 466993)) (node (lf 6376087583) (lf 9076680874462378754074) (lf 6376087583) (lf 6376087583)) (lf 3309863)) (node (node (lf 15302295724) (lf 7600959365160463040542) (lf 15302295724) (lf 15302295724)) (node (lf 128107668906181) (lf 891789700221157388) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117020815994978472) (lf 107760327360554) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3359063))) (node (node (node (lf 112711552868493) (lf 6641539518842936737816) (lf 112711552868493) (lf 112711552868493)) (node (lf 1378133375436881971) (lf 88519813898248) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436416017) (lf 9076491719979493965844) (lf 5436416017) (lf 5436416017)) (node (lf 139654554370230) (lf 127556905664586) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 954862087519248530) (lf 7896044216647034552344) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4094124085) (lf 15839010924) (lf 4094124085) (lf 4094124085)) (node (lf 14564384969) (lf 909809593067388950) (lf 14564384969) (lf 14564384969)) (lf 3482023)) (node (node (lf 85835946946058649289785356) (lf 7822257242551085383708) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9445588753034933305504) (lf 7231763265011608305676) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14966972575) (lf 135250265948186) (lf 14966972575) (lf 14966972575)) (lf 3522861)) (node (node (lf 10920940896786848227336) (lf 6641611585233067819048) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 129207314800843) (lf 7453151216593801478158) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104127639725) (lf 999466) (lf 139104127639725) (lf 139104127639725)) (lf 3539297)))) (node (node (node (node (lf 4764803079) (lf 3539313) (lf 4764803079) (lf 4764803079)) (node (lf 11068532865974057410572) (lf 7822320299542938452008) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 121509793849541) (lf 78073513197582) (lf 121509793849541) (lf 121509793849541)) (node (lf 1648386740299874350) (lf 111058862293042) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 927837190414786698) (lf 7600815246673852039192) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 135802505322663) (lf 1157532865769537548) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 1062930883168059412) (lf 1744981) (lf 1744981)) (node (lf 8255135803) (lf 1071986461874438252) (lf 8255135803) (lf 8255135803))) (node (node (lf 84628054252200188107210772) (lf 9150512885654113337368) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564735) (lf 9076464691784659927048) (lf 1564735) (lf 1564735)) (node (lf 14967070875) (lf 9076870023447705403414) (lf 14967070875) (lf 14967070875)) (lf 3490065)) (node (node (lf 52231030431771) (lf 6641584558137745408030) (lf 52231030431771) (lf 52231030431771)) (node (lf 12027664488512367419398) (lf 693631311784656908) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1777873) (lf 8707773021182350671910) (lf 1777873) (lf 1777873)) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 3441021) (lf 40134926082057) (lf 40134926082057)) (node (lf 91277957943850287122137102) (lf 7600959373956556062766) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197556295) (lf 8707773007988211138574) (lf 61028197556295) (lf 61028197556295)) (node (lf 111225898279995991998988336) (lf 108864805060676) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7674638256168252850312) (lf 7600842268271616311320) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639145) (lf 1157536164841340948) (lf 12416639145) (lf 12416639145)) (node (lf 52232641372183) (lf 9076707892761608142868) (lf 52232641372183) (lf 52232641372183)) (lf 140204310388959)) (node (node (lf 1270064576834273307) (lf 7822131141761518780444) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819292319) (lf 891787497708077064) (lf 12819292319) (lf 12819292319)) (node (lf 16980353243) (lf 1107970178647670810) (lf 16980353243) (lf 16980353243)) (lf 3391773)) (node (node (lf 270353) (lf 8043600158137004769310) (lf 270353) (lf 270353)) (node (lf 57730333745221) (lf 909804095509250060) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129453998121) (lf 108856349179946) (lf 62129453998121) (lf 62129453998121)) (lf 3260747))) (node (node (node (lf 1155085) (lf 5829873772398985314328) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 7896107285733515526202) (lf 11879702701) (lf 11879702701)) (node (lf 131406606491851) (lf 82473304375316) (lf 131406606491851) (lf 131406606491851)) (node (lf 69827109511223) (lf 8560199086184591867974) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 99516071190675) (lf 7379517368183718068248) (lf 99516071190675) (lf 99516071190675)) (node (lf 32439015923739) (lf 17247387690) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804653068487) (lf 9076491721079005593622) (lf 135804653068487) (lf 135804653068487)) (lf 3195139)) (node (node (lf 8043492070650799079562) (lf 6715398554930970476572) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564849) (lf 909801899707416584) (lf 1564849) (lf 1564849)) (node (lf 8523604047) (lf 8560199061995336056858) (lf 8523604047) (lf 8523604047)) (lf 3522857)) (node (node (lf 1324087979945549830) (lf 9150485867354883948574) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 7969930299079227113608) (lf 1044912087552032780) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130857723322570) (lf 1062960569982205994) (lf 130857723322570) (lf 130857723322570)) (lf 3391835))) (node (node (node (lf 918828891648401546) (lf 7526983234382605828120) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416622741) (lf 1071945231127920648) (lf 12416622741) (lf 12416622741)) (node (lf 16174948559) (lf 7231871355800711905300) (lf 16174948559) (lf 16174948559)) (node (lf 113643749955258445145505848) (lf 1062960570922008650) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 47830836387863) (lf 9371783742546483036184) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094074925) (lf 135250735743094) (lf 4094074925) (lf 4094074925)) (node (lf 16711885013) (lf 10066739222) (lf 16711885013) (lf 16711885013)) (lf 3178761)) (node (node (lf 85837127663781805736230924) (lf 9150422815860589019164) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459212463857270853) (lf 6124985642184786214924) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778329) (lf 882796790993469478) (lf 778329) (lf 778329)) (lf 3277107)) (node (node (lf 15637749927) (lf 7600869298665473605672) (lf 15637749927) (lf 15637749927)) (node (lf 1053962173263995018) (lf 675618012786769934) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 139104396091565) (lf 1044942872669356082) (lf 139104396091565) (lf 139104396091565)) (lf 3309929))))) (node (node (node (node (node (lf 1204363) (lf 3309933) (lf 1204363) (lf 1204363)) (node (lf 15637749897) (lf 7600878305864728363048) (lf 15637749897) (lf 15637749897)) (node (lf 59928551710733) (lf 84671925010446) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298240007368016167116) (lf 909835981346619442) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 25839664226311) (lf 8855148807692109463576) (lf 25839664226311) (lf 25839664226311)) (node (lf 31339772796951) (lf 666609719321985036) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027399313) (lf 747678910191550484) (lf 14027399313) (lf 14027399313)) (node (lf 9445854497302006923448) (lf 1107996567195795530) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10256777044238889312262) (lf 8043681219631762702360) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8389107741) (lf 6124958618387998687240) (lf 8389107741) (lf 8389107741)) (node (lf 1794139) (lf 882787998524538902) (lf 1794139) (lf 1794139)) (lf 3260685)) (node (node (lf 121506572181645) (lf 9371846795140289593372) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907840344261) (lf 7453151215494289850380) (lf 125907840344261) (lf 125907840344261)) (node (lf 1056849) (lf 882796790993535014) (lf 1056849) (lf 1056849)) (lf 3522871))) (node (node (node (lf 4764917767) (lf 3408249) (lf 4764917767) (lf 4764917767)) (node (lf 15906218125) (lf 9150512894450206359592) (lf 15906218125) (lf 15906218125)) (node (lf 114912724033677) (lf 1062927584633176078) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773485263) (lf 1071986461069115442) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 26939175854089) (lf 9150341748868272947224) (lf 26939175854089) (lf 26939175854089)) (node (lf 1515577) (lf 725164212334313492) (lf 1515577) (lf 1515577)) (node (lf 1531274456545656852) (lf 7305793440084505690132) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 14020102025498287898684) (lf 15972909166) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 7969714099905612644488) (lf 9150548914451132366872) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228309039) (lf 9076473698983914684424) (lf 4228309039) (lf 4228309039)) (node (lf 6241869901) (lf 747682203894595610) (lf 6241869901) (lf 6241869901)) (lf 3227927)) (node (node (lf 86441664369572614550765582) (lf 7822176178857304195102) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117661570236615) (lf 747674507313201164) (lf 117661570236615) (lf 117661570236615)) (node (lf 1925349) (lf 8707908129171172032550) (lf 1925349) (lf 1925349)) (lf 3342661))) (node (node (node (lf 92369178460297) (lf 3383707) (lf 92369178460297) (lf 92369178460297)) (node (lf 131404458745999) (lf 9298239972726016966702) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197523471) (lf 9076842997451894620174) (lf 61028197523471) (lf 61028197523471)) (node (lf 9445818464107210014896) (lf 909834885056249924) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10403111059) (lf 9150368770466037219352) (lf 10403111059) (lf 10403111059)) (node (lf 16711622837) (lf 1071945232067444758) (lf 16711622837) (lf 16711622837)) (node (lf 12618104422856248573974) (lf 1044916485598543892) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2105473)) (node (node (lf 120407194837147) (lf 9297870667660967264284) (lf 120407194837147) (lf 120407194837147)) (node (lf 9371806279240076607646) (lf 9127215112) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353229) (lf 1062934181702942746) (lf 16980353229) (lf 16980353229)) (lf 3359007)) (node (node (lf 12148121769) (lf 7896044219945569435678) (lf 12148121769) (lf 12148121769)) (node (lf 119310502125765) (lf 76974001635340) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835899561) (lf 409642) (lf 136904835899561) (lf 136904835899561)) (lf 3490125))) (node (node (node (lf 9887652997286160605188) (lf 6862891440528599253016) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11879686289) (lf 8043744288718243676218) (lf 11879686289) (lf 11879686289)) (node (lf 131405532684431) (lf 7231817312605183361044) (lf 131405532684431) (lf 131405532684431)) (node (lf 140204444672183) (lf 129755660517446) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 99516339658901) (lf 8043600154838469885976) (lf 99516339658901) (lf 99516339658901)) (node (lf 94905178124558541550665754) (lf 141300800766002) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901719) (lf 9076545764274534137878) (lf 8120901719) (lf 8120901719)) (lf 3285391)) (node (node (lf 1286173) (lf 6862999529118679597084) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 129751499767816) (lf 1548449) (lf 1548449)) (node (lf 14967070927) (lf 9076843004048964386842) (lf 14967070927) (lf 14967070927)) (lf 3309867)) (node (node (lf 11678318759) (lf 8043744273325080887326) (lf 11678318759) (lf 11678318759)) (node (lf 50033081294923) (lf 9076870017950147264524) (lf 50033081294923) (lf 50033081294923)) (node (lf 68726792233005) (lf 15570108458) (lf 68726792233005) (lf 68726792233005)) (lf 3342687)))) (node (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 163830319906859) (lf 9150404808059149271080) (lf 163830319906859) (lf 163830319906859)) (node (lf 51132458639373) (lf 91268994875406) (lf 51132458639373) (lf 51132458639373)) (node (lf 9298226494919463764140) (lf 13288128562) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961593097067841052678) (lf 6346436649659320827928) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 30239992635415) (lf 1157509776025010188) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698586259) (lf 1044916484390076436) (lf 14698586259) (lf 14698586259)) (node (lf 69827377979451) (lf 9076870068527682142312) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 118209782210711) (lf 9371846792941266337816) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091067) (lf 5682263782215928414216) (lf 16980091067) (lf 16980091067)) (node (lf 67626072629275) (lf 9076707893861119770646) (lf 67626072629275) (lf 67626072629275)) (lf 3244303)) (node (node (lf 8117414157133615890572) (lf 8043744272225569259548) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125358554284229) (lf 9076464693983683182604) (lf 125358554284229) (lf 125358554284229)) (node (lf 1827025) (lf 11140481062) (lf 1827025) (lf 1827025)) (lf 3350935))) (node (node (node (lf 40133315338247) (lf 3506553) (lf 40133315338247) (lf 40133315338247)) (node (lf 34637770743847) (lf 9298140890235679752232) (lf 34637770743847) (lf 34637770743847)) (node (lf 8707854109071898132676) (lf 78073513263118) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144046262788374734) (lf 15972810802) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 82209907429036952849072140) (lf 7379472332187444281368) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639543) (lf 141297176625172) (lf 8120639543) (lf 8120639543)) (node (lf 14832804037) (lf 9076680871163843870740) (lf 14832804037) (lf 14832804037)) (lf 1153060608667254972)) (node (node (lf 1269787) (lf 6346391615862070296604) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 8707610875103090622472) (lf 8523341871) (lf 8523341871)) (node (lf 8389369941) (lf 9076545766473557393434) (lf 8389369941) (lf 8389369941)) (lf 3490073)) (node (node (lf 8191210140627843104918) (lf 7379472335485979164702) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14362984647) (lf 9076545758776975998988) (lf 14362984647) (lf 14362984647)) (node (lf 1908965) (lf 9076861025044543668262) (lf 1908965) (lf 1908965)) (lf 3293511))) (node (node (node (lf 900812294652559497) (lf 5829873768000938803216) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1071961176731410574) (lf 8043681235024925491252) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 114912858300615) (lf 9530458126) (lf 114912858300615) (lf 114912858300615)) (node (lf 1007735) (lf 129755526299716) (lf 1007735) (lf 1007735))) (node (node (lf 15944596496389) (lf 7379508360984463310872) (lf 15944596496389) (lf 15944596496389)) (node (lf 1531963) (lf 882790198017556506) (lf 1531963) (lf 1531963)) (node (lf 135804250415303) (lf 130851816718356) (lf 135804250415303) (lf 135804250415303)) (lf 1056881)) (node (node (lf 120407060603019) (lf 7379454319987958022172) (lf 120407060603019) (lf 120407060603019)) (node (lf 499769) (lf 8781532959386884407304) (lf 499769) (lf 499769)) (node (lf 6376087639) (lf 7305793443383040573466) (lf 6376087639) (lf 6376087639)) (lf 3211559)) (node (node (lf 12081004712) (lf 9297996769550045495326) (lf 12081004712) (lf 12081004712)) (node (lf 128106595147913) (lf 9076680866765797359628) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789159081) (lf 1044942872669356074) (lf 132506789159081) (lf 132506789159081)) (lf 3424597))) (node (node (node (lf 95118293049483) (lf 6198817661073102192664) (lf 95118293049483) (lf 95118293049483)) (node (lf 16174686353) (lf 9371927876426256826426) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125265038) (lf 8707556838504631844884) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139654621749430) (lf 135253218738246) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 810733705035423890) (lf 7379535382582227583000) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12617998490) (lf 1044946175029739594) (lf 12617998490) (lf 12617998490)) (node (lf 5973286937) (lf 82471559708694) (lf 5973286937) (lf 5973286937)) (lf 3350935)) (node (node (lf 33537051025421) (lf 7379535384781250838556) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105529) (lf 1107960283312078856) (lf 2105529) (lf 2105529)) (node (lf 17114587351) (lf 130852219371546) (lf 17114587351) (lf 17114587351)) (lf 3440941)) (node (node (lf 31338833174537) (lf 9371927861033094037534) (lf 31338833174537) (lf 31338833174537)) (node (lf 181425459019851) (lf 6124985643284297842702) (lf 181425459019851) (lf 181425459019851)) (node (lf 13429788193594314162220) (lf 129750560243754) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3473761)))) (node (node (node (node (lf 1006706695) (lf 3457393) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964941) (lf 7822257249148155150376) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114897932) (lf 1044913185855193102) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826572574767) (lf 1071967769371164722) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113811198713999) (lf 6862945483724127797272) (lf 113811198713999) (lf 113811198713999)) (node (lf 65424633159703) (lf 76974471397388) (lf 65424633159703) (lf 65424633159703)) (node (lf 14363033746) (lf 891794094777843732) (lf 14363033746) (lf 14363033746)) (node (lf 8523833435) (lf 1108013059870212200) (lf 8523833435) (lf 8523833435))) (node (node (lf 963870386419851410) (lf 7896134288639582126104) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12684992669) (lf 8559955857719852957704) (lf 12684992669) (lf 12684992669)) (node (lf 14832853195) (lf 9076843001849941131286) (lf 14832853195) (lf 14832853195)) (lf 3408145)) (node (node (lf 52228882915351) (lf 9371927859933582409756) (lf 52228882915351) (lf 52228882915351)) (node (lf 43435608825863) (lf 82472767504396) (lf 43435608825863) (lf 43435608825863)) (node (lf 1810641) (lf 8781532975879558823974) (lf 1810641) (lf 1810641)) (lf 3473729))) (node (node (node (lf 22541666230281) (lf 3375485) (lf 22541666230281) (lf 22541666230281)) (node (lf 61027123585067) (lf 7822320301741961707564) (lf 61027123585067) (lf 61027123585067)) (node (lf 1695823) (lf 108861181181966) (lf 1695823) (lf 1695823)) (node (lf 1144045712696787118) (lf 999474) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 114908697059469) (lf 6862972505321892069400) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639513) (lf 882794047583322132) (lf 8120639513) (lf 8120639513)) (node (lf 990910679573102740) (lf 8560199058696801173524) (lf 990910679573102740) (lf 990910679573102740)) (lf 115457138711704186634616894)) (node (node (lf 50031738740763) (lf 7379409283991684235292) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 1044909887320309768) (lf 12819325087) (lf 12819325087)) (node (lf 8389369885) (lf 1062934181702877210) (lf 8389369885) (lf 8389369885)) (lf 3277083)) (node (node (lf 270367) (lf 8043564129339985739806) (lf 270367) (lf 270367)) (node (lf 57729259987013) (lf 76974001569804) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 11141070886) (lf 1908841) (lf 1908841)) (lf 3162443))) (node (node (node (lf 10403045515) (lf 8043492064049366286352) (lf 10403045515) (lf 10403045515)) (node (lf 3288702993) (lf 8043681236124437119030) (lf 3288702993) (lf 3288702993)) (node (lf 122609439695047) (lf 675621311321653268) (lf 122609439695047) (lf 122609439695047)) (node (lf 2023543) (lf 135253084520516) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931263069331460) (lf 8043591147639215128600) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 34638576115755) (lf 91270270042150) (lf 34638576115755) (lf 34638576115755)) (node (lf 16577650887) (lf 1107966880381845524) (lf 16577650887) (lf 16577650887)) (lf 2105585)) (node (node (lf 102815008776331) (lf 7379472334386467536924) (lf 102815008776331) (lf 102815008776331)) (node (lf 96718788214909369626001440) (lf 891787501197901832) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054863) (lf 882790197547794458) (lf 6376054863) (lf 6376054863)) (lf 3326247)) (node (node (lf 1368103) (lf 7822320294045380313118) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 9076707888363561631756) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960235) (lf 13288128554) (lf 16040960235) (lf 16040960235)) (lf 3424599))) (node (node (node (lf 112711552966797) (lf 6715326495137909162008) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 88520082333708) (lf 1482805) (lf 1482805)) (node (lf 7583965201) (lf 693635714663006228) (lf 7583965201) (lf 7583965201)) (node (lf 2039929) (lf 9076843030437243453514) (lf 2039929) (lf 2039929))) (node (node (lf 954862087519273109) (lf 8043618169236979400728) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4094124077) (lf 999457) (lf 4094124077) (lf 4094124077)) (node (lf 16711885015) (lf 1044917583901769750) (lf 16711885015) (lf 16711885015)) (lf 3514795)) (node (node (lf 85837127537679366701088780) (lf 7896044218846057807900) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1613893) (lf 7453124193896525578252) (lf 1613893) (lf 1613893)) (node (lf 17114587295) (lf 10335764506) (lf 17114587295) (lf 17114587295)) (lf 3359023)) (node (node (lf 11879653543) (lf 6715398561528040243240) (lf 11879653543) (lf 11879653543)) (node (lf 1053962173398221003) (lf 8559955861018387841038) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 130307900154029) (lf 135248118464554) (lf 130307900154029) (lf 130307900154029)) (lf 3178857)))) (node (node (node (node (lf 1543626759) (lf 3359091) (lf 1543626759) (lf 1543626759)) (node (lf 11879686285) (lf 7896107275837910876200) (lf 11879686285) (lf 11879686285)) (node (lf 130305886871749) (lf 882783596854001678) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090831) (lf 1062977062656868402) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 927837191354318991) (lf 7822176175558769311768) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135801968320663) (lf 10805673996) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972254741) (lf 1071938082557018132) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727732019293) (lf 135255768875116) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 84628054252200188107210760) (lf 9298086838244058185752) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341815) (lf 675614714251886600) (lf 4228341815) (lf 4228341815)) (node (lf 14698504347) (lf 1071939182874443798) (lf 14698504347) (lf 14698504347)) (lf 3522833)) (node (node (lf 34636696838159) (lf 6715371534432717832222) (lf 34636696838159) (lf 34636696838159)) (node (lf 1468216364308684806) (lf 7231817308207136849932) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 2105561) (lf 8781559997477323096102) (lf 2105561) (lf 2105561)) (lf 3178821))) (node (node (node (lf 79790579942186610048679940) (lf 3473789) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 131403519221927) (lf 7822320302841473335342) (lf 131403519221927) (lf 131403519221927)) (node (lf 43435743043599) (lf 111060204470286) (lf 43435743043599) (lf 43435743043599)) (node (lf 111225898279995991730552880) (lf 9076689904751377694788) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7674638256168252833928) (lf 7822203197156533583896) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639129) (lf 1157554856539291668) (lf 12416639129) (lf 12416639129)) (node (lf 65427317907479) (lf 909808496777183252) (lf 65427317907479) (lf 65427317907479)) (lf 140204310388927)) (node (node (lf 1270064576834289691) (lf 7895918118056491204636) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 17114325175) (lf 909801896485994504) (lf 17114325175) (lf 17114325175)) (node (lf 14832853149) (lf 882790193923768346) (lf 14832853149) (lf 14832853149)) (lf 3440925)) (node (node (lf 1319071) (lf 7379535385880762466334) (lf 1319071) (lf 1319071)) (node (lf 57729259970569) (lf 1062926485121548300) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621361844068098120) (lf 111055640870954) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3293515))) (node (node (node (lf 24740957921293) (lf 6198808653873847435288) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702697) (lf 8043681238323460374586) (lf 11879702697) (lf 11879702697)) (node (lf 122609439694991) (lf 675621316153491476) (lf 122609439694991) (lf 122609439694991)) (node (lf 66528440148023) (lf 111063962566726) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 117108257235091) (lf 7527091320773662916632) (lf 117108257235091) (lf 117108257235091)) (node (lf 67623924949035) (lf 111061479538730) (lf 67623924949035) (lf 67623924949035)) (node (lf 135804116066455) (lf 693636814174634006) (lf 135804116066455) (lf 135804116066455)) (lf 3219847)) (node (node (lf 8043618172539944263826) (lf 6862972507520915324956) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1564833) (lf 8707908112678497615880) (lf 1564833) (lf 1564833)) (node (lf 6375989279) (lf 8781559990880253329434) (lf 6375989279) (lf 6375989279)) (lf 3162411)) (node (node (lf 1324087980348203014) (lf 9298059819944828796958) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 8560262138234951729288) (lf 129751768203276) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941613) (lf 13556596778) (lf 1941613) (lf 1941613)) (lf 3490139))) (node (node (node (lf 918828892453707914) (lf 7600770210677578252312) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12685058197) (lf 10805641224) (lf 12685058197) (lf 12685058197)) (node (lf 14027432137) (lf 7453232284685629177876) (lf 14027432137) (lf 14027432137)) (node (lf 13872528070709319761976) (lf 130855440597066) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 47832447000599) (lf 7527172385566955733016) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074909) (lf 630578717978099720) (lf 4094074909) (lf 4094074909)) (node (lf 14564368537) (lf 1107967979624480790) (lf 14564368537) (lf 14564368537)) (lf 3211529)) (node (node (lf 86322065875085) (lf 9297996768450533867548) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459208065542299652) (lf 666609713483513868) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 778321) (lf 909818389160345638) (lf 778321) (lf 778321)) (lf 3309875)) (node (node (lf 97318121824393) (lf 7822230227550390878248) (lf 97318121824393) (lf 97318121824393)) (node (lf 1053962173398212746) (lf 7305586271203111387150) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507057627309) (lf 1062957271447273522) (lf 132507057627309) (lf 132507057627309)) (lf 3342697))))) (node (node (node (node (node (lf 1196170) (lf 3342701) (lf 1196170) (lf 1196170)) (node (lf 8560118009301034123400) (lf 7822239234749645635624) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928820162629) (lf 693632416128122894) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368016167084) (lf 1044943972181000242) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 25840603766799) (lf 9150296712871999160344) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772698647) (lf 1157506477490077708) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948497) (lf 81367216242708) (lf 16174948497) (lf 16174948497)) (node (lf 1153058409375531192) (lf 129757942218856) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10256777044239291965446) (lf 8855337958876459368472) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12685107381) (lf 639585917232857096) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978075) (lf 108861718052886) (lf 67626206978075) (lf 67626206978075)) (lf 3293453)) (node (node (lf 121508719730829) (lf 8043699236229295472668) (lf 121508719730829) (lf 121508719730829)) (node (lf 125908377215173) (lf 8559955859918876213260) (lf 125908377215173) (lf 125908377215173)) (node (lf 106390194915959185433296928) (lf 909818389160411174) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3227961))) (node (node (node (lf 4765048839) (lf 3424633) (lf 4765048839) (lf 4765048839)) (node (lf 1062952877965025420) (lf 7896161319033439420456) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 121509793800333) (lf 1071934784022134798) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773485231) (lf 15838576690) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44531361898505) (lf 9297915701458217795608) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825655861) (lf 693635715132768276) (lf 3825655861) (lf 3825655861)) (node (lf 12544200349672429617172) (lf 8560172037099036901396) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 140754468831420) (lf 1108016358405095534) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 7969822190145161576596) (lf 9371909843336049639448) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228309023) (lf 693629112761401352) (lf 4228309023) (lf 4228309023)) (node (lf 8389369947) (lf 7231871359099246788634) (lf 8389369947) (lf 8389369947)) (lf 3277079)) (node (node (lf 122608365592731) (lf 8043537107742221467678) (lf 122608365592731) (lf 122608365592731)) (node (lf 117661570236615) (lf 7231871351402665394188) (lf 117661570236615) (lf 117661570236615)) (node (lf 1917156) (lf 9076843010646034153510) (lf 1917156) (lf 1917156)) (lf 3162439))) (node (node (node (lf 109961364504713) (lf 3473791) (lf 109961364504713) (lf 109961364504713)) (node (lf 855780697969049742) (lf 8043618184630142189620) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61029271330831) (lf 129751902421006) (lf 61029271330831) (lf 61029271330831)) (node (lf 9445818464107209818288) (lf 8781695121958818873412) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1237139) (lf 9297942723055982067736) (lf 1237139) (lf 1237139)) (node (lf 12416524441) (lf 10805755926) (lf 12416524441) (lf 12416524441)) (node (lf 14564384967) (lf 8781713109969049321492) (lf 14564384967) (lf 14564384967)) (lf 1056895)) (node (node (lf 102814874558611) (lf 9371657643955939688476) (lf 102814874558611) (lf 102814874558611)) (node (lf 516157) (lf 1107960283043086344) (lf 516157) (lf 516157)) (node (lf 14832738461) (lf 1071941381091901466) (lf 14832738461) (lf 14832738461)) (lf 3490079)) (node (node (lf 15369347241) (lf 8043618172535514284062) (lf 15369347241) (lf 15369347241)) (node (lf 128106595147973) (lf 7305793435686459179020) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 135247849472042) (lf 128108474212521) (lf 128108474212521)) (lf 3359055))) (node (node (node (lf 9887797121270329483268) (lf 7379400274593406222360) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16174686381) (lf 8855419042361449857082) (lf 16174686381) (lf 16174686381)) (node (lf 131406606491791) (lf 7305604288900155785236) (lf 131406606491791) (lf 131406606491791)) (node (lf 136905775308983) (lf 1062958371898753094) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 117108525703317) (lf 9150404799263056248856) (lf 117108525703317) (lf 117108525703317)) (node (lf 104466222637210) (lf 1318962) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973401625) (lf 747680009703178262) (lf 5973401625) (lf 5973401625)) (lf 3293443)) (node (node (lf 15944730714125) (lf 6863008536317934354460) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105533) (lf 130851011411976) (lf 2105533) (lf 2105533)) (node (lf 17114587355) (lf 1044919784133427226) (lf 17114587355) (lf 17114587355)) (lf 3326251)) (node (node (lf 12215189671) (lf 8855419026968287068190) (lf 12215189671) (lf 12215189671)) (node (lf 1486237360290627659) (lf 1071933685316304908) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1639378441600868428) (lf 1108013059601661994) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3375457)))) (node (node (node (node (lf 1409392645) (lf 3309935) (lf 1409392645) (lf 1409392645)) (node (lf 163831125213227) (lf 9371765736944066543656) (lf 163831125213227) (lf 163831125213227)) (node (lf 59928551661581) (lf 747675611656667150) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007367613317292) (lf 108859839004722) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9961593105863934074886) (lf 6420223625954293252120) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 65424633258007) (lf 88520081621004) (lf 65424633258007) (lf 65424633258007)) (node (lf 14698602643) (lf 9932455956) (lf 14698602643) (lf 14698602643)) (node (lf 8389615707) (lf 1071984262851182696) (lf 8389615707) (lf 8389615707))) (node (node (lf 963857191877664914) (lf 7600977376260437671960) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12685058221) (lf 6124985639985762959368) (lf 12685058221) (lf 12685058221)) (node (lf 12765696389844770185290) (lf 909809596288811030) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3293455)) (node (node (lf 1302559) (lf 8855419025868775440412) (lf 1302559) (lf 1302559)) (node (lf 125358554316997) (lf 666609718852222988) (lf 125358554316997) (lf 125358554316997)) (node (lf 2105567) (lf 1107976775717503014) (lf 2105567) (lf 2105567)) (lf 3375425))) (node (node (node (lf 13745036271621) (lf 3539321) (lf 13745036271621) (lf 13745036271621)) (node (lf 25841409253391) (lf 9372062974519473537064) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117504253868195217548) (lf 8781532962685419290638) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144046262788374702) (lf 1108016358136594482) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 82209907429036952849072136) (lf 7600833261072361553944) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639541) (lf 88520618557460) (lf 8120639541) (lf 8120639541)) (node (lf 14832803989) (lf 882786899012911124) (lf 14832803989) (lf 14832803989)) (lf 2089087)) (node (node (lf 32437673631771) (lf 6420178592157042720796) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341855) (lf 9076545756577952743432) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 747682208726433818) (lf 6241820701) (lf 6241820701)) (lf 3522841)) (node (node (lf 8191210140627843104910) (lf 8043555122140730982430) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1646665) (lf 76969169731596) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 1062940779712708646) (lf 15906676933) (lf 15906676933)) (lf 3342663))) (node (node (node (lf 9597722763) (lf 6862891436130552741904) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664227982) (lf 8043618185729653817398) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405666967755) (lf 1107963581846962190) (lf 131405666967755) (lf 131405666967755)) (node (lf 974899) (lf 1062957272387125316) (lf 974899) (lf 974899))) (node (node (lf 29139004497941) (lf 7527082313574408159256) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064487979) (lf 1157532866709061658) (lf 33539064487979) (lf 33539064487979)) (node (lf 119311441649815) (lf 1071938083362816020) (lf 119311441649815) (lf 119311441649815)) (lf 2105599)) (node (node (lf 120409073885339) (lf 7600815248872875294748) (lf 120409073885339) (lf 120409073885339)) (node (lf 499761) (lf 107761266884616) (lf 499761) (lf 499761)) (node (lf 6376087631) (lf 8560172040397571784730) (lf 6376087631) (lf 6376087631)) (lf 3227943)) (node (node (lf 15302230184) (lf 9371783745845017919518) (lf 15302230184) (lf 15302230184)) (node (lf 128107132035269) (lf 882782500966400012) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835670185) (lf 1071964470836232234) (lf 136904835670185) (lf 136904835670185)) (lf 3473749))) (node (node (node (lf 112710479093899) (lf 6346391613663047041048) (lf 112710479093899) (lf 112710479093899)) (node (lf 32439284441139) (lf 9150539933640156676168) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465169) (lf 8781343814799604269076) (lf 5436465169) (lf 5436465169)) (node (lf 1144050661371592886) (lf 13288554566) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 954848893111279762) (lf 7527109335172172431384) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12752216218) (lf 111058862293025) (lf 12752216218) (lf 12752216218)) (node (lf 8120901657) (lf 882787994900512790) (lf 8120901657) (lf 8120901657)) (lf 3416479)) (node (node (lf 51129237069837) (lf 7527109337371195686940) (lf 51129237069837) (lf 51129237069837)) (node (lf 1450145) (lf 5460875833932270125068) (lf 1450145) (lf 1450145)) (node (lf 14967038111) (lf 9076870025646728658970) (lf 14967038111) (lf 14967038111)) (lf 3457325)) (node (node (lf 57727112241161) (lf 7379472340983537303592) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416455883) (lf 666610813532012558) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639378441399271468) (lf 15972810794) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3490145)))) (node (node (node (node (lf 1543577607) (lf 3482023) (lf 1543577607) (lf 1543577607)) (node (lf 11068316686594672508940) (lf 7896044225443127574568) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 114912724082885) (lf 1062927584633110542) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648386740367253582) (lf 13556596786) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 783713206245908618) (lf 7379454317788934766616) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93696104730989123407855638) (lf 141296639819788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14631469202) (lf 909808493555761172) (lf 14631469202) (lf 14631469202)) (node (lf 8523833403) (lf 130857722298476) (lf 8523833403) (lf 8523833403))) (node (node (lf 13745439023113) (lf 8043708241229526974488) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091053) (lf 8781316786604770230280) (lf 16980091053) (lf 16980091053)) (node (lf 14832853147) (lf 1044917585110171670) (lf 14832853147) (lf 14832853147)) (lf 3440913)) (node (node (lf 34636696870927) (lf 6346436652957855711262) (lf 34636696870927) (lf 34636696870927)) (node (lf 47833655336967) (lf 6125012663782550487052) (lf 47833655336967) (lf 47833655336967)) (node (lf 2105565) (lf 882796794617561126) (lf 2105565) (lf 2105565)) (lf 3506497))) (node (node (node (lf 40133852274697) (lf 3391869) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026049810447) (lf 7896044228741662457902) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523139655) (lf 891790799732785166) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 135248118464562) (lf 1974385) (lf 1974385))) (node (node (lf 97316510998665) (lf 7379481339386699038744) (lf 97316510998665) (lf 97316510998665)) (node (lf 94300641405253634983526424) (lf 1157532866306408468) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1761367) (lf 8781559987581718446100) (lf 1761367) (lf 1761367)) (lf 115457138711704186097745982)) (node (node (lf 1270046982769180699) (lf 7526983236581629083676) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 17114325179) (lf 9127149576) (lf 17114325179) (lf 17114325179)) (node (lf 14832853205) (lf 1071941381091835930) (lf 14832853205) (lf 14832853205)) (lf 3293467)) (node (node (lf 270365) (lf 7379508364282998194206) (lf 270365) (lf 270365)) (node (lf 40136939708425) (lf 882782497342373900) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 1107976775986495526) (lf 66528037642313) (lf 66528037642313)) (lf 3195211))) (node (node (node (lf 13624270987) (lf 8043618164838932889616) (lf 13624270987) (lf 13624270987)) (node (lf 3288670225) (lf 7896134305132256542774) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717255) (lf 7453160227091591118868) (lf 131405532717255) (lf 131405532717255)) (node (lf 8523817079) (lf 13154336836) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182981059645284720644) (lf 9150395792063801491480) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638576050203) (lf 10804936746) (lf 34638576050203) (lf 34638576050203)) (node (lf 14430036119) (lf 693636809342795798) (lf 14430036119) (lf 14430036119)) (lf 3162371)) (node (node (lf 120407194820747) (lf 8043555121041219354652) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564861) (lf 8560199052099731406856) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 108861986488346) (lf 8523604055) (lf 8523604055)) (lf 3424553)) (node (node (lf 10846928735012546469894) (lf 7896107270340352737310) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 128106595131529) (lf 909804098730672140) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 108859839004714) (lf 15906726091) (lf 15906726091)) (lf 3539287))) (node (node (node (lf 774704907479523466) (lf 6862900447727854010392) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11363464596172608782356) (lf 1319041) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14027448525) (lf 747678904822841364) (lf 14027448525) (lf 14027448525)) (node (lf 13872528070710259417176) (lf 1044946172412493898) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1237015) (lf 9150422813661565763608) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 1319034) (lf 4094124061) (lf 4094124061)) (node (lf 14564384921) (lf 1062931982679687190) (lf 14564384921) (lf 14564384921)) (lf 3547567)) (node (node (lf 85837127663781805736280084) (lf 8043618171436002656284) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 42336097181701) (lf 9076437672385918910476) (lf 42336097181701) (lf 42336097181701)) (node (lf 9371950412022486253726) (lf 1107970178916728858) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3408175)) (node (node (lf 12416524455) (lf 9150368779262130241576) (lf 12416524455) (lf 12416524455)) (node (lf 981897982156300426) (lf 81373390077966) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 132507057823917) (lf 891820483057057842) (lf 132507057823917) (lf 132507057823917)) (lf 3211625)))) (node (node (node (node (lf 2617368583) (lf 3252619) (lf 2617368583) (lf 2617368583)) (node (lf 15906250925) (lf 9150485872852442087464) (lf 15906250925) (lf 15906250925)) (node (lf 112713566560397) (lf 891790796242960398) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735759) (lf 15570108466) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 927837191354310794) (lf 7895963151853741735960) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 855785096552431766) (lf 1157560353560641548) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 51132995510293) (lf 9932521492) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727732019261) (lf 15838691436) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 84628054252200188107194376) (lf 9371873814539030609944) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341807) (lf 7305586267904576503816) (lf 4228341807) (lf 4228341807)) (node (lf 999920078253801626) (lf 135249997512726) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277077)) (node (node (lf 52228882882575) (lf 6862945487022662680606) (lf 52228882882575) (lf 52228882882575)) (node (lf 1468220762355195910) (lf 84671790792716) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1777825) (lf 111061815083046) (lf 1777825) (lf 1777825)) (lf 3195205))) (node (node (node (lf 79791760605864921497911300) (lf 3506557) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015105872015) (lf 8855355985369596788782) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104534031) (lf 909805198242299918) (lf 52232104534031) (lf 52232104534031)) (node (lf 111225898279994892218925104) (lf 8560199085085080240196) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10134659219) (lf 7895990173451506008088) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 10805739540) (lf 16711622839) (lf 16711622839)) (node (lf 65426780905495) (lf 8781695095570539806740) (lf 65426780905495) (lf 65426780905495)) (lf 140203773386943)) (node (node (lf 87421711769747) (lf 8043492070646436053020) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819226783) (lf 1044909887320375304) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 891797393312727066) (lf 14832804045) (lf 14832804045)) (lf 3473693)) (node (node (lf 1319069) (lf 7527109338470707314718) (lf 1319069) (lf 1319069)) (node (lf 99135754527527676485877768) (lf 1071933684510507020) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621361844068098088) (lf 127550328553514) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3342667))) (node (node (node (lf 42333143965709) (lf 6420169582758764707864) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702673) (lf 9150485882748046737466) (lf 11879702673) (lf 11879702673)) (node (lf 131405532717199) (lf 6125012668180596998164) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826975031351) (lf 909835984567877702) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99516339626131) (lf 7600878297068635340824) (lf 99516339626131) (lf 99516339626131)) (node (lf 67623924949019) (lf 141300800765994) (lf 67623924949019) (lf 67623924949019)) (node (lf 9076798002144061472918) (lf 747680004871340054) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227907)) (node (node (lf 8043618172539944263818) (lf 7379481341585722294300) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2105535) (lf 127552476479496) (lf 2105535) (lf 2105535)) (node (lf 8523603999) (lf 111061009776666) (lf 8523603999) (lf 8523603999)) (lf 3195179)) (node (node (lf 100617059377319) (lf 8043699237328807100446) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560262142083443769480) (lf 9076861010750892507148) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930637) (lf 1107996566926999594) (lf 68727060930637) (lf 68727060930637)) (lf 3162463))) (node (node (node (lf 918828892453732493) (lf 7822131139562495524888) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 103366442524820) (lf 1107974028146950152) (lf 103366442524820) (lf 103366442524820)) (node (lf 16174948557) (lf 8560036929110215540756) (lf 16174948557) (lf 16174948557)) (node (lf 136905775456441) (lf 1071967770176766026) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 47832447049751) (lf 7600959361861928157208) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107765) (lf 630578722809937928) (lf 8389107765) (lf 8389107765)) (node (lf 16711885001) (lf 82471559774230) (lf 16711885001) (lf 16711885001)) (lf 3326217)) (node (node (lf 121506572230805) (lf 9371783744745506291740) (lf 121506572230805) (lf 121506572230805)) (node (lf 1459212463588810756) (lf 666609714020384780) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 761945) (lf 1044926379994726438) (lf 761945) (lf 761945)) (lf 3391797)) (node (node (lf 101716168335497) (lf 7896017203845363302440) (lf 101716168335497) (lf 101716168335497)) (node (lf 1679437) (lf 82472901722126) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 1071964470836232242) (lf 139104127590605) (lf 139104127590605)) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p26073 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7a2488c87b15ba2442559c43d07392abe63c82db18ed28b655582db155e2acc1b947ff844204b401780a503760204005800900521fd418d835d024601c43ff887710f621cc19883370a660bf443a888b02f60a9c36388ef8e820d5437a87968fff0d740d583350ad215cc47788f507ca23c2038c071000d1fd6173857f0352048c43b457f837a070443b42e3843a08840b88165032204b407b8033005e00c4040800d005215fc17180710fea09ec07682c7057a07442d981e715bd1fd607b812d02ca15fc55681c503962b943fa8adf15c6079a3fac4b1071d0b8e0f083e3043a08941108165032204b407b8033005e00c40508081005201e436c8aad05c607145718ae48db30d641b5827b035203b407982c70a7e07444d085b308fa10b2171c0a102ca01e41ff8029010200c4017803301ee04b40c882210afe04cc17b81e1043a089410980a5014e06ec005800900022ab40e28ae506360d7c7888a21145a1b2429a865305c605ec39d874107d61bbc37a87b50f6e1ef4409883f0db21b7437486a30fea1ffc3918765020208342f582ad046e170c31e4a2d95b603dc5168a210ca60a1456e899c9443229c0948a2085c70bdc00580091b820b8c3c483eb0df21ed439c86d902f61ffc29a85ee95cb2b6c0d4837310da16747804adb837a07044364ad795b62b5c1b94add8ad206aa0f0c21302ca0644050800b001a32f40f08ae500a601e4787841f15ba324a572cc8b192e2b7616d813d1e1a083a0f0c21d044205c40b28191025a03dc019802f00620204014857f000e014c6be8ae503c207dc0f341e195ca2ab456e81c503c20cfc78e4ae59e362ab456e81c515c70cec78e4adf9b0a0b6c6bd4a2d945a282c142865295bb2b7416d8ae515c60dca56ecadd15be0dca6becd7d05b6361a65ec22102ca064409680f7006600bc0188081001600a4099800700a632f42bfc57f1e2e0d641b5827b035203b4163899e8aff0b9c2bf8359155a071478ec9a1025221b278dc27b057a03b278cc33105cd3c5e55681c5112a04a45084f1584f607dc0e84aad81da2ab40794f13936604a44384f118a8a1ab2787cc8b083e3222105c13d04163c3639a880d0ec52ab627e8f0095572aac55683729e170fa4766820e8253070428081289e030704094457f837a0cd40d44171832200bc018800902e215fc5e04ad981221d443d5457f800215fa40eceaf0f6d1f4e18286528e9f02443a78751903e1c323a5c00107391c9e42287888523000414a82908e43205c39f46b98d8e156c35c46e58d8e1ae2329c6c90a6a0d540bd87910bd320e439d45838d9a18f4143c355102a205c3ca41718ca606440178031014a00042c1817101160a1c2bfc28d052112e636486cd0bd10a1e0b28033005e00c40dd80a1001a0a1c17b830509721304282800d01421c9c25c800b0afe01e41ff83e9103a1ed22bfc005190e36e42588496898304f439a86e50f760fb225cc4b900f236e420f8dbc8973014c6de4287801a05943938ad900020a440058009052a0a1c3c787910df21bbc3e9873b02f615e42bf85330a6a000425c839d0002130439044b9903a1e9a0b8c1910ca6160c0b2802f006202840068efb051a2b64780830502e212e4393c72700fe36e42148dc08e4f08946e044b9806200bc77d828d0002076401780a70376003400480010e961d3c3a886d90dc21b943ff870d0e4e024408184b7086a2b647858555087a12e42c387e90dde1f0420885ee9e170eb46dd4f01806200bc0c88efb051a194c2c18165014a06ec005800900020a1c3c886ef0e7605ec29485330a6a3c040ec47218bde040c3ff88310e413c06050800d0e961d3436c86dd0ffe1edc2f78f0107d636f22c1c02f006202940dd800b0012000418082170ed61dbc37786f30f221cfc0bd8583050e0a4608087270dca1d440ed4287850e0a441aa4f09908a1f4a3e3c8450f8d3c1e3ae8f0590621ffa781cecd07d53c060298079083e10846fe4a959da61d7a329c653006208bc0008ed30ebe083240ec6d90ffe17ba329c031005e06441178efb05220a1c1468165014a06ec050800b0012000410983010ca605ec39d873f0dde1bcc3c8876f06aa086c36486cd152a01fc1ff85e70ffe1b643a581d88ca706440178001006208bc77d828d052a0a1c1488301037602942c1852906aa1e3c37c881d03b21d3436e8731027a0b843294eff8ce22f0a77ec77f0f021bbc37887910e7a0d542c1817a9df700040eb81010ea23be640687268f5b1f8c3d64ed79dae0fb236fc6df00053bde11782109deb3b5439946ed8dda1d9a779c7651de3000c373c6e90dcd3bbe1f68eed9d9a0842763cec707391d5637687549dd71bb43d7470b90661c2a774c7ad0fc61d4a3dcc81f0f713b9e20f838e9dcb059c00780689dc7009c0ed4ee18462083276fc0bf000d3b7600f823903b93b6e1da839c8ef30a3413987791066008c3a681da9db3030c003470190621c023bdc80d0ef53b5e00187b91dab207c36f4ed39d5e0762768cecb07d93b3e761837c9d9b1d94765c7e30f793b261d08ec79d721eda762c3eb07023b0e3da879d90621e72760c04f0166026a75fc04f000d3af620083809d77077475882109d7320cc3d44761903e1d8275bc4d709313ad61188ead1d670774758c75f1d5f20cc3a64ead84620842755c02703b9) (q (ReplayFast.packedGroup 6 0x1a34045820b191d1c861af835b06ae1c845724a9186be0d6c1ab84b315221aa418288888e43059409681c500ee21bc1768005060221dc0778a910e412b960b280c301d91fd6157865285d700a40178f0f006600c40b280a503760284040800b001a0024175887910da05940e2807f00ee001402987f5025a09f4077857f07061c8256bc2df1b710bae017803310f200c443680a1005204b456e826304420bac43b82e105be2b5a56ec07f00ee074c23e80530b6616b4572859307c103760b280f70382048c78080dd09fa140456e80f313420d5c7914f278b560e32791c12d03920e3417689bd0e430b846e841e182e2064409680f7006600bc01880a703760204005800d00120784390835906c20da41b68cbd1e4621b443c82c103ee21cc17e816516f62e9c54880f49e470da41b082c3058e2a5e0e68a2d83a216c4113472183c205c40c880f7006600bc01880a5014e06ec005800d001200a47878721145a2a5c4368f231e4a030c7934f2990fe0e3c297817b0e7e1bcc3b78f1104353c9e1ab827e9e23177423e8f110c9622142f088889e4707140c880f7152e21e45c7887305fa0d7c1ad835702ca03d45e78a9189660e0c43d853302f61cfc37987c3082a177435688890bbe221424185cd0c9528b60148009001a002c0dd80a5006200bc019817103c203dc787872106be0d5c0b28191145a21e45488f2104fe0594077886f17960c04259838310f614cc0bd873f0de61dbc10d85dd0bca1ab44444a91805e00a407b8f0f032200c4004800d001606ec01981e1014a05c43908a2d10da0714014802f01ee3c3c0c88009001a002c0dd80310066078405281710e4228b40b280ed171d28b61ae816501ee048c78084e109fa140407989a113aa14bc0e289ad060228b2390c19101ee02043908a9710da3c8c437830115223c94183831310ee222429a817b0e7e1bcc3b7821705b62a4c5bf4f2583a616cc0618b809e472a5c04081c510e60bf4548831711121b2429a817b0e821bd441f86a09e3b173c3434a9783820372390c16501ee2b744368f1d10de0c047908a93150e2dfc5418b7b03ea0dcc183831310ee222416d8535042e05ec390876e952709f4548c12d0afe2a4454b8a9303ea0dca549ca9305b62a3a54bcba305b62e92548ca9705b62a42790c0ed17023c7e2d981d29e3b04b40e280ed16fa2dfc16d82e295bb059407b8f0115ba138427e8501135a2754180852f145b05ec39e86f10f9a12820f0c171032204b407b8033005e00c405281bb0102002c0068009005207845168f17854a0d641b08cbd1e2e21b416082bb10e621d478682e70ffd3c3617e8f0c9e2f0d841ac82c71e2e0b9c4cf4a2d81420594002807900ee06ec0408f0f145a0d7406e886d10f2030c0e288731afb0bf463d887f0a5e05ec39e84a58de21f342524c7b88fa13e41c18d7d18f503760918f0101ba036c28082fd136d3c6e0e08f010b3a0dca516c12d05c60bdc06e886d018628b206ec1c102463c0406d80dd0a02140c4db89d513b60abc297817b04f21cf4414878095bb070456e81229e1f04b404081bd035204b455881331e1d28b609682e304c608845164f1785ee0a9416182c7057a266c4ce8f0d84de0c7477ecefd04ed32a62d485a695bb0704780859d09fa140407989a1155f0c3c36cc26306e50b8e65e857f06120b8a0f0c17102ca064409680f7006600bc01880a5014e0284040800b001a002401481e100fe01dc0298add06b20d8465e82e70ffe1b6455781f7039a0b0c43646d98db209ec63bc5b103a52b760b280a100ee014c03f8191025a03dc0dd808115ba2b7c3fa835718ee04cc7878879110611f429c8ae504fe074a63bc35b063603dc56f8191025a06ec558886f10da21e443b830106620ccc43a8f1303d203dc56f8c7918ee081c14282370b6a17342c188848feb2b7c0968cbd0fea0bdc0998aaf10de21b443c888303f607d423e8539145a0d9c57281d30626222429a817b0e7e1bcc3b7821b0bba1784325888495cb16c42d9842c95bf070409147f5997a1fd41b1836506ce048c437887710f20c1c186847d03a622242d885b30b5a192c65485e111092b760b28191025a03dc0408aad15ca04cc7868f0f15ba03bc43c84f908fa0e0c56f83e103f621b2787c35d010206ac19f858b0ad215cc78088c10116245a786c12d197a3c745568add01de21e427c847d07062b7c6bec1fb07c132f60de81a895cb03dc556827d032204b4040857f156203dc556827d15ba2b8e176887695bb03a47808adb89ee1252558c35d010206ac19a833f0b1615cc780891191e2022c45a457f85ce15fc0d482e390ee04a44de41e182e2064409680f7006600bc0188081001600a411082e303c20d641b582e703521ffc55781f710da268428081248fff267c163887683c30b8c10e8221032204b407b802f0062020401481e1038a2b6c572812310da06ac19a8569112a04cc45041e185c608741108191025a03dc01780310102002c006802903c2074456d8ae50b66048c6498c8910da0b6c19a889483c3002c0f082e3043a08840b88191025a03dc01780a50376020400680090052071c3ff82f7026628b418d835d06be048c5578071122214cc0bd873b0dde1e4464882db19262ac41c7838b06aa13e456e8873054e0abc43a888705361a0a56ec33b067e) (ReplayFast.packedGroup 6 0x150c2a3887f0eda21ea3f7c5cd18ee192a252c57f06ae064401780290012003400581bb014e02940188033025a03740b881a910b606fc572887f1afa062c290853d0a8e1524441841190f6222420886c90fde1a4c35084a5107535f60c8802f035200a4004800d001606ec05380a5006200cc09680dd02e22b9443f887901ee15fc4ea8f13011621f423c835f10b606fc000818500ea21ec29584110fde0b346be888b068a1b1c14081010e461b7439881390aa23c4444084f30ad6168a788c4e31e1f161c25087e90f9720e43e54d7d88f20d7c18d833d0ae221d42d1820b09fe1b2c44347ef8636000443b813706620cdc398887511161b7415386c70e460d54081879709c6155c37ac6f50fde161a4eac33313aa21da208c52b0afe0c6c0d480290012003400581bb014e0294018802f006604b40c880dd02e203dc000835105e621dc09b8331066e0ccc398887511163c4c36e808b0e46040c27185570cbe161c3f387e90df21bbc42187c10d6a1044260c50d09812b962bf8357032200bc0148009001a002c0dd80a7014a00c4019812d01ba05c40d4885b037e150c070818b00da001a4eac31b06720d0443a888b0bcb1b1c105457f832200bc0148009001a002c0dd80a7014a00c4019812d01ba05c40d4885b037e21b44ea83110afe06242a38549038a21ec444886f060617922bfc191005e00a4004800d001606ec05380a5006200cc09680dd02e206a442d89d5062206fc436808101be03ac43f81c510de129c1b9826b110a15fc3b6887b00df151c037818a8edb14ac2f18ab080df01bc003457f805200bc01980f7006221b442d8311038a21bc09682f50afd129e36886d30daa222444388850a5a0c0c27485e1094e086c3e688290ed92a4e2e3838e93ab00a4004800d001606ec05380a5006200bc019812d032203740b881a910da216c43989d515262b9418a81d3191316cc6554c7b870612d2572c1bf03120dcc2a3854904c621ec444886f05fe1792549c191005e00a4004800d001606ec05380a5006200cc09680dd02e206a4439887910da216c54982f1062a0c6443788890bca21ec23e8ae315ca0e140e94ae587c2171c0e94ae389c213cc27f84f91102221c43f82af0a5a07822f2c5310bca2ac610d84150ee21f163f887c4952706ec052802f032203740148009001a002c0538031006604b40b881a910e6275442d81bf10f221b407b837304c609ac12e886f110a3c4c17d86cd011621f43b489d7031614842a3854910f622242f2821b0d4a1dbc40b883c93af06fc0c289d68ed31b3417d80090002152c2b285710ad6220c4458881065a185454981010e461b74398813704121a6410b86b713b61da2549c2a70cbe2a461aa86e513bb1e3c4edc8451085275e23c85a309f2030c07849d58016000436286cf0da21b4c4458889110e0bfc15782790efe1bbc3c8835506460ca409b81010e6227464198722936f1b1436786d10da6222c4448887065a1cce17f82af046506a60148009001a002c0dd80a7014a00c40178033025a064406e817101ee02040de81a903560cec19f834315620c6c1ab85890b1616342b7857305c606240c586a70e421b1c10584bd135a1ccc447808b113526b645b808b11fd21a632d865f12491cce07580df0052072413783ad07b509be003806f071d082e17982a704de0d5410582768e432324045891e8d4f22cc04588de897b22c404588d085c7217c045886882e303dc04081c102463c04270858b0b26167427e85010a0613dc0d589a113ae27544ed89350d9603944db82af02e20784295852d13a2277418c837303160c6c03a89ad05f608ce13c835504171dfc41c879083c31b2c25387cb0dde1fa44128587097a19e20b8c26304ba26b478982fb04f21dfc3c086ef0de21e443b683550466085a06ec191025a03dc0178031014a06ec040800b00123c5c0f08171032203dc019802f0062029405381bb0102002c006800900523c3c06e886d10f2082c1718a8717022a145418b7b0b6607d40fd872106e61ccc43981c510de0c047948301070621ec299817b0e7e1bcc3b7821b0bba179435388888e670c6c17e873310fe14bc0bd873b0dde1e441aa82a7055e21d4443829b09fe1a12399c2fd063613e41c1887b0a6605ec39d86ef0f220d5415382af10ea221c14d86848e431ccc0e983070e411cce184872190ee0b845be42e390f2002c006800905c6059406180ef15222edc5d382df10ee0cc419981e885c700240148a9302ca002c006800900520b8c07642eb903e1cca171c12d1e4a0b8c17082df175d082e014802f01ee3c3c0c880330012003400581bb014e00c40f080dd02e20294175820b014206ec0c880f71e1e037443688790e420d7c1ad835702ca071403f886f18f60c0443f852f02f61cec39f86ef0de6204c3b7821704360b8443b83370666222c7898f110d8e08dc2da85cd0c7a2212105c009001a002c05081bb014e00bc018886d006621e4390802f10e60d7c1ab803310f2059409680a1001600340148add041632241708ae28417084c017803110da071c11282fd006621e40dd800b001a0024014820b1afa0e3a105c0a102ca00bc0198879006221b409680a70376002c0068009005231ec03c887b00a614cc0bd873f0de61f0c208850d110614dc28f85670d561594445888910fa))) (q (ReplayFast.packedGroup 6 0xc040b987390e761cfc37c86ef0de6210c3c8876f0862085a474c0a1155e2354040837305e209f44a78b7f11af06ec39082e30d4e05cc194828511dd22be004800b014a00bc01980f700de03740a18653010206f40d8858f0aea15cc2b785690b16152c0dd88af1e3a25a44d648d580a201da457c6d910c7173c33986848db3240c4338905121a23b446d865f0a520c8c34c81750d6a276c39c4653810206f40d885750ae615bc2c7858b0a9606ec183837304c609744d6872105c63c74186830102e61ce439d873f0df21bbc37988430f221dbc10b84310db21a9a218c32910d21b941aa8237055a2312186c8ab011622ba0a1c0f7010206f40d885750ade15a42a580dd00de00cc0178031014a029c0dd800b001a0024014830d10c2050c448885d114a228444f82fd1345050e01780dd01ee02040de81b10aea00a4004800d0016029c0528031006601bc18688610ade15a42c7854b197a06ec050814308621fd432948618d8e1b2c49447f581ee02040de81b10aea15bc36cc66b0541194e46a86d905e2218418b865306a223ac473886311d20c8c3fa465390ca23dc46c88fb11f20abc194865291ab001403b8f2490c3235443088d311ae268e294817309ca0a2a4c2c6f70fe510c6004800d0016028406e808101ee32f40de81b10b1e050c01480a5006200bc019806f061a15d42b9856f0ad216342c58589031e06ec00080ed02c2014402c8f2117022a145be8b850426098c0e3837305e20c5c11184310716233c4a782e3130a05cc140873b02021bbc39187910dba1d7c106820f01160c7c48d82af06a9253e12381fb129d26160dd86a70e420b8c15383510652194c47c48cf91aa23441f288ce861b03dc04081bd036215d42b4858f0b12152c0dd89851122217445488a105fa05cc29487390df21f6428886990d162254453830d0d51261604081bd036215d42b9856f0b1e16342c58cbd037602840a1895f135a24344b489838d8e05124b4c1df053d257e2e7894f875a0f7a0a2c8db119a0d444764143837a05440aa814304c60c241b9414380ee3c8206ec1bd00de03dc0198031014a029c0dd808100160034004802901ba0a941ac836905860b1c15e82cb197a06c42c585690ade15cc2ba8125129e05140a180e712be25a41a88a0b141212845034969942e28642508a1492bf28044fe84a113fd0516018894f00de0294040800b001205144aac1e7048d253e36386cb145d1fbe37888268a9305d4145c5870e7620e43f44145837605142a482fd02e61cec39e86ef0de21e443c0835504ee0a2c507832d13e915264a7808b129105164f9808b13f503760de80f702463c04270858b09fa140428184f7035606c4060831b066a0cec19f834301ba051407287310efe082c36386cb14e1082e3f785230a92292c1058a528fdf29341058a548eff29bc5248a510d96082a398ca5f0d96296452d8a5d0943148c2a440dd863603745088a1f1406253417b86cb055a0a4e477817281bb03cc18d80dd12be25a44c2898312da1b1c15681c512aa0bd41048355042e1e440d4c8390ed5037606e81730e7a1cfc37886f30f9a1dbc0e281a90a5e12820d4ca3514b228f4104821681bb0bdc18081c5146101be07b8033005e00c405280a703760204005800d000204b40c880dd00de0d641b0836b197a06a442d886d05820aec164887310ea221c3658351026e1cc436e872302060a4c0c4857f8a4214f42a1888310fe15262a68f10852706ec05380a5006200bc019819101ba01bc04080f7025a0d6465e81a910da0b24443800100160b0443982bb10ea1b2c1a881370e621b74391810309ca0a94149817088230e0c03d4351863a082a149c1bb014e0294018802f0066064406e806f010203dc0968359197a06a443682c9110e0b04439885b06d60d84152800b001a000417d82ff05e621bc4448137094a1524398887b03161b7403687230206139413c887f0a56078213cc0e1000d06a61b58361054a04b407b800b001a00a400082c3058e0af4165892b134226744cd89a90a02049407389a509d205c417d82f3132e04dc252873113461b74295872303c2040a0b8c6cb04f21dfc3778791104a0d54149867880df03740c8812d006600bc01880a5014e06ec005800d001200a40b881a910b621b443c81bf0afe0d5c1ad835f082201bc0c485430a8e152443f887b1112071443783030fdd01be208857f06be0d6c0c8802f00520024006800b0376029c0528031006604b406e81710352216c43c886d01d621fc0e2886f00de21ec1a887ef8a561db444284830b9a192c2ee8ab086a301bc0148009001a00bc019800b0376029c0528031025a064406e81710352216c436857f08220714075887f10f614ac437800106a20bd443b8137066e1cc444586dd0e46040c2ab8f1080df064401780290012003400581bb014e02940188033025a03740b881a910b615fc1ab841101be06fc03747698bb2169a252c1bf0a8e01d40c544118afe0d5c0c8802f00520024006800b0376029c0528031006604b406e81710352216c0df8873094a0624290853d0a86151c2a48883082221fa252c0290012003400581bb014e0294018802f006604b40c880dd02e206a443c80f70afe21cc4ea8f13011621f423c835f06b60d5c42d81bf10da129443782fb0fde22143b489d70316) (q (ReplayFast.packedGroup 6 0xbc05281bb0102002c0068009034e21e44338087033a067c04488b711fe097439088f9851222ce0e288ac8513097418081730e721cec37c86ef10861e44123824d03be184431588db121a1b1c372828906a91c860768aa5155231945bc85b306e60e9e11081d2834f04fc06e806f006600bc0508081001600340048029034e1c841d38aa5155231945bc8aaf00ee01fc02984270706124e45785650ad6124a457c479115e168a1d3c0f7014203bc1d38a89151a1e2613e8373173609740fa8b97053e0a343bfc875010e22ca1d3c77f038a0e9c03f47218142069c07b80810e422a945548c6516f22abc03f8c6108fa109c1c188d70b461e241b983070fea091c4a781fb09a20f7a3c4c25d03ea317c117878891af13cc24a47f5861a244410487899e26022445d4721814203bc3908a8d0eff2b3c398c1c5070601fa390c0f7014207141d3807f151209f41b98b9b04ba07d414f8b97051a1a9a1d3c4f908fa0e0c1f08acb04fa08041b941a781da2a945548b7915ba098c0a8c22106e504fe06e806f01ee00cc05280a70102002c0068009005207040918f010b16166c27e85010a0613dc09f8151034e03041d388d7000d0e9e06080f30fea0ccc19c81590cde014402c83a703920e345db8bcd17922f1c14784bf087a295a0d3c1a70417001424a41a781ee02844d980c31559054601480f71e0213dc28084fd0b3a166c2c581c102460374037803300620284040800d0012069c06080f3155e23540a8825d0fea235c0ac82cd04ea003400481f503920e345db8779174d05460e081231e0213f4060815101e5069e780850109fa070409180a101021e2449480f3034e1fd209fc0f71e0213dc280859b0b16070409181bb0142020439089a306360cf419b813f0182235c0ac413f9e0213dc28084fd0b36162c0e081230416001407988f9027d082e78084f70a06140427e859b0b2626cc0a081c7071a2e745668079044a10b41f7873104161dfa4d9c13f135b071403b49a39e0213dc280859b0b1624a44d188d780b2235a4d1c1c102463c0427e80c101e605644c1c30705d124a678084f70a0213f42ce859b0b160704091878901e62abc09f807711f3014c46bc3ab08d11c8607b8f010a0213f40e0812301421fd412e83411e361c84060827d01e51fd63fa808b011226ca3fac9d3010e28ea390c0f70f121c820d3c25d034d1e26780850109fa0704091800501b605041318f1b0442071c1c68b9c8e4303dc780829189ee13f424a41a78382048c0a8c27d1e35050603b8f1f173904fe5ce81c90719037603780f7006600bc01880a50102002c004802901ba05041ac8cbd027e05420c0c6b502ab27741aa415181ee02040de8359036215d42b485890a960db41b081bb02a2217445488a10a5205d439c86f90fb2144434586a9114d054607b8081037a0d640d885750ae615bc2c6858b197a0a940dd82c105760b244308181034e23a40a88155000d069e1b48359129d06060dd872105c612f435382fd0652235c77e414181ba06f407b802f006202040a0833f0522069c447808b0302226a0d3c291037a03dc04081a7030315cc3c4417f8a86151c0c0817f07122e020d3c29102820d0c19f833b066a0d7c1ab80dd037a01bc019802f014a06ec005800d0d4e26b439089110d8e0d4425e87f50b12162c2b781a70312218c434866f0316037c075826f9aa6072413747f5852206f407b80810f1304fc0d5443188622e3429dc1c500f510c6075817d08622f32148c14106860cfc19d833506be0c6c06e81bd00de00cc0178031014a06ec00580090522225c42e88a9112a224c44786c705ee022c0b9889b0e721cec2b984790df21bbc3c4879106aa0ab414288a505ca13fc34c868d0b46228429d88a6852305041a1833f06760cd41af835b06ae0c6c06e81bd031e01bc07b8033005e02940dd8081001600243fa88fb11f215cc14881aa91f30d0c19f833b066a0d7c18d88f891f7219c48688ed11b61b1c17b81730e721cec37c86ef0f121e441aa828505ca1a643468905121614ec354429180520a4432985cf0cd90a4601780310142002c004802911f6001c0608653038a07ec46a8b7b05222e3247dc479005e00c400680090052014402c865308d20f1c0f48bcd05222e9a47cc1bb0d4e26b4390891105c61b1c17b81730e761bbc3c88355055a23bc47bc4ff1e3923be48d808b11891fd60a08343067e0cec19a835b01ba06f407b8033005e02940dd80810016003400480290b1e23a42b981ab01921fd2474c983121922be1e284688c5f176431747f588f203b4003805100b22e0436cc469078e194e0f482068b1f06ec353891105c612f40a1c2a71e19050607b8081197a050c09fc13f0282001a10bcbc3051a07d45d6414381ee02040de81b10aea15a42c785890a960374037802f006206ec00580090286085c42e88a9114214a40ba87390df21f6428886990d16225445383070d51085e07b8081037a06c42ba858f0b160374019802f042e1b1c4308f1d1219085e04080f7037a06c40a185750ae615bc2b4854b01ba01bc019802f014a06ec00580090ca6085c4d689690db1085e45780290012002c052802f01ee01bc06e8143010232f40de81b10b1e15d42b9856f0b1a162c2a587f5042d10c60e4838e842f2abc0dd88e904ba1c84171830d0d4e) (ReplayFast.packedGroup 6 0xdc45db828d174d0dc625988af0ad619bc1b8828f051a2eb21b8c74b1dfd08060eb80e3027e037407b8033005e02840058009005208041b881c511aa2a1c54182e30f0209741b94781805e037409f837103ae0804004800b0142038c0e288d5060e2dfc5c78b7d05ba21dc04488f08ef3168c1ef856307590b8e171834486e308040eb827501c6037401880a10102002c00680090f020dbc1b8826311aa2e040e481f50ece2dec0ae82cd0ef22dfa3c4c1d91d623bda3c0c1c511aa2a1c5c08a8303920dcc0afc3070ece05760af800502b91d9e23c856504ee22bc2d183ef042f13e41c7420183ae038c09f80dd006600bc050800d001200a406087210402085c077474d8ac6168a10bc25d042d1cf631485a68c971b54241864a8403028406080ef0e4203dc17183451306056402c8201042f09f4258873c84030dc41b7847909f203dc04081f504023c7414f83e107be1dfc25983a3115e15c43378217051e1d2e14a8ba48e7b2a6454d83728e630e0c29f842e8e4703040034721838a2352374c56508f20d7c1ae853907de168c23584690792090410346dd86120ba22bbc6d50c95075e07180c903ad12f61ff821300160034166830915563c2c25e83731576107c55b44bd956a107c55c42e38116022478941d7827e038c0a880dd00de00bc05281bb00160034004802903ae0b8c114833302ba0564282805100b23c845be8b85042608343b286e90f7a1cc41f642e386be0d740a88081000e014402c8a8517021c842d9849305c60572249c33116fe1dfc14681e916f5075e09f80e302a20374037802f014a06ec040800b001a00240eb822904ba001c0288059150e2a147908a8316fa091c5c2821306e6077c184820d02ba1d9428286e90f7a0fb4044887510ee0d4443941d782a20204003805100b22a1c5c08f2115062df42d9826306e60c240ae81d705c7159445782778a6e14e41c741d7950e2a0c1b982f103760b8c25e891102e61cf4378878103ae0b745c741d784ee0abc47781a78da623da0a8c0c101d9038e09f80dd00de03dc019802f014a06ec050800b001a00240d3800503ae21e4043819d116e05444d980e30aed054612e800502821ab40a886ad119a219c24980f48d5b0d04199833911d1124e17e81730e761bbc3c8825d054625a425988db054e1f4c1aa890b0d8a1b3418b86ad0bf6241a0ebc1a7000a01bc050800b0012075c2498577935a2de21a2c87d010e22ea0ebc57706be0d740d38005027e03740378033005e00c405280a10102002c0068009005200040a08213092631945bc8aa7044a01e463083ff08fa107c2138c690e961c8421a88af0e460fa42c5857107be1edc1a281fb0dba0a0462f874d045e075a3a5c02f014a06ec0058229041a1d9437487bd07d21cc604489d510e51c8618d81bb05c612f439082fd02e613fc39d88ef0dde0abc353c79106a915de0d38005027e0374037802f0142002c00485770d4e071403b8b79151203dc3c446a7935a2a322bbc1a7000a01bc050800b001a00240a08263092605465528aa902a22de2249c0c3034d0a8e5678b9d159605420d3c13f01ba01bc019802f014a06ec0058009034e0c6c1ab835f054621e404388b7061b0d04199833911f50a8e0d3835f06ba01bc05080810016003400482a30aee31945bc81c500ee01fc02984270706124c037800b0aee0034632800916f2028415181c500fe10a4636807700a631a41c1847d18c200a40d3835b06be04fc06e8033005e00c405288d7061a08a419c8c630b1e317c12081fb18de192463584410c7224622c7c28d1df6022446f430d838a2a9c1af831b01ee06ec171830d0fea0c0419881730d4e1cec37787911e3a0d5415688ee8aef0a8c0d3813f00de028400480290aee2e7c23c80ef09f20d7c1ae873107b607141d1807f0a7e168c2b284988aef04fc15181a700de00240148b9f01de13e41af835d01421cc40e2807f08fa14fc2d183db08c313441d642a38052069c09f806f0142002c006800901da31945bc85b315ba318410982250aee163c23c806f001631b40048b79001a31941ad8033010200a40038053054608a4106875f0dba1ea4404874b078e1184103824108d51d2e21a874b18cd118621a83c708c231ac63786d98c721862151c0290102002c037800d18ca03dc003800916f2014c36c80dd006600bc1a284ad09f211e41af835d010222bc2b5872307be173c0fd866b05451c8e23c8c6d06be0d6c1e3846118d6192c63782370c72230a1a2c43500160034632802906b60d1432982cd078e083c63387671dd61d2a36cc47906b615c41a0833d0db115de01480a100de002c09f80ed00122de456e800d18ca16cc2bb858f80e20e3a2bbc00900160294017813f034e163c03780ed01422de4630802915ba084c553800d18ca00cc00084f9070601e40298c690e4208a41998339041a1d7c3b28c630dba1ba439187a90f7a253c2bb83c31566319a2bbc06f00162a9c1af835d005e02940dd80010b4615dc25b856302060414467808906a223c22bbc00b00de0374017802912be15dc337850518e60fb4147808910e9253e005806f001a12b4632492981fe237a390c35f06b60c6c0dd82e3097a0bf40b9873b0dde1e441aa82a7055e1a9c47785cf0d0a0a6c103458f86820cf419b858e834f04fc06e806f0066)))) (q (q (ReplayFast.packedGroup 6 0xa4e29e85431182128445e415f89ca0abc36585650ae223044648659030222d40af826304d622ac46182fb06aa1e3c3c887930df21bbc37888430ed6209c372821b034f18e433d4181855e1b2c0c0415588f215ac1d1814308d211b436786d50c5d03c6014800d0016029c052802f0066037407180d900de06ec040887301e208a412e89d5051e21d40aa81a7110d055607181bf01ba00bc05281bb0016000436582af06a2055443b809106161c341b986e10da21c94444810305fe13940b8428f84ba077c1234155855e1b2c0df835110ee0c2c1b986cf0da21b544458889110a0ca432d82ff0c26055435c414b8da63c72078c873037e03dc0dd82e31e2603c40a5859309e613fc27c8ae31102221c43f88890d96128418c8883031205240a6c14d000d052e43989b708f206fc0a18881051e3c7444386cb02950a3e0a1888110e621d478e88870d960d4443b857f028f0c2c0df81890247051c0a040f190e626dc0df81230b16164c27c8ae301e22224060831913ae062a144c4a510f5048e0df8873136e23dc44386cb08f2050c44081230297052c2bf85a282970abc365854b0aca15c4441888b0cb20cb40a5815f10ee060617986990301057e0df830b06620dca0a5c32d055e1b2c131826b10de221417d86151521050e23c81bf0ad60e8c2d183df07b6150c2a38a92824721cc0df89b711ee221c365887506a221dc157847911021394091887f03c2128429083dd1105048e44388751102197423c81bf0a86168c2b8866f01c20c2c09181418296001a091c543037e062c6a98007070e01b40e940d9837e03dc0918f0101ce036456d40f5867225a2071c0dd00de00cc0178031014a06ec005800901c60a9407a8143112e26844a682c3059606744fc8141143d050e15282c1058e0b24466887910ce050c48440f581c60da41ac82a501ba01bc0178031014a06ec040800b001203d40af886d10ba021c0ce8089111e226c13b829305fa224415c895484ef11e41b683690d8e1b2c36688a9114a228c31582018b9219220afc2a501020b0c15e82cb02be0da41ac895483af16b40e841cb86c20d64173415f8376057c043819d13e625240a089f682bf24ac4cd89a9133a266417e86cb064a0a4a07ac0e306d20d6415280dd00de00bc05280810016002416082bb058e0b2407a815e82eb02041b4835901e9057e0dd877f02be021c192885b10e60504443415f90e2217c45888c5028706740a0c2fd0d960a4a094c08b011221c207ac1f7048d038e06e806f01ee00cc0178031014e06ec00580090052038c07a889713422534780819f09c213f42818a1b143e14bc365854881eb038c06e806f01ee00bc01880a5014e06ec0508081001600340048029025221b442e8087033a067c044888f113603d40a08143150e2e0454185b303a2073c3b3830f04b605740a8c33306e5050e004800d001600a407b812910da217444d814108f2014403c8143112205441ae835f06660ce40ae88930aca14e407f85a309e6227a0a8c8d504b6072c39e824c82872174005800902a20ccc19c88950286224a0a8c8d504b6014403c84bd019205620a0c0f7154a2aa46328aa70b6607440e7876704b60c3c45083730a520d04199833902ea22a444a88930e721a6407f86f9113e210c279856b0746137c32a86b481eb11e407b812910ba21b407a81410182054407784f90e46016439888990a6605d439f86f30f8610542ee815f07c209f42d681d682bf03040778151070e075c1b2836702bd075e0e7825b044d05065448a8d173a2a2c2d981d1039e1d9c13e825b11420dcc5cd852906820ccc19c81751152225444987390d320a3c37c88430d6903d607b8129028203d40b9c0c10401050623c835d06be0ce444980ff113e13cc2b583a30b460f7c1ed84690b5612cc77340f581ee04a442e80f50282225417b81730e7e1bcc3b780c301ee04a442e80f50282225417b847901de001c02981d7111a01fc10d83830a7e177421641d784b612c41514141860e0b9a09fc38307b503d607680f5000a050403c825b07060a8a071c0dd00de03dc019802f014a06ec05080810016002409f80e303ae21e44338087033a067c04488b711fe09dc19b8a87150a2a0c144835706190a2612e828911f20dcc4568309048e077c0a243378016235419b87210d590cde433800b0012071436e8969119a23b40a188da84ef219c0a888f906ae0d7c186420180a2001a0ebc0e3027e037401780a10102002c006800903ae08041ae835f066e1c845c081c904ee1d9c0ae8333092509de0eb83370012002c05080dd01c6080439081c9001a2e0409f80f7006600bc01482e306820ccc19c815d04ee03240ac8059170a0dc427984ff078a19bc5c18b8d087a12fc48a43718a0a00a4017803301ee0374171800b001a00245c0835f06ba0d6c0008371040e09045c4877908820f0c1f68ec717050dc61e7851b0b450cde100835f06ba038c09f80dd006600bc00680090052030407784f90e46014402c83370666057429b837108f20f762b285a286e304fc07180c101de037410080290012003401780330e46014402c83370666057419c822909f200c42588bb70b1e12245d381fb075a0f7219bc4f906be0d7407b82e308f20cdc0ae85650a6e168a19bc35b06be0d740408331066e1dfc32985cf03f6) (q (ReplayFast.packedGroup 6 0x266c4ce89a90a021b2c092835101ce1ffc4d284e902e20bec4cb80f1839605f451640d981c6037407b8033005e00c405280a703760284040800b001a002401480f101b221b444b8087033a067c044888f113605140a686c50da21b4c51088a502fe0b9c44e417f8daa228c0758a87156e16cc1c181cf113208942ef8abc829b05340bf889d02c6164c279889f09420c94450417f862211e40df854309f203ac2d18189031a15ac028889f01fe224c19c837304b601ec1c183e10b5a073a0a2c0f71122051436286d10da6288439988a4828b224444b8479037e05340a2889d02c613842c5859309e613fc44f88a509420abc45081e10a5a14ac453889907de11ac457842d0c5217fc2d34163913a11e40a8815f1142128444f4145912e13e40a2414d8d960534452415f88f206fc2b583a30b460f7c1ed85470b560e3a0a6c4790d8e1b3445488a30c5609841004145912e11e40df85430b4615ac44f80ff11260ce40a2837304b607320a2c315039903c607181bf01ba01bc07b8033005e029405381bb01420204005800d001200a406c80f110f2021c0ce819f011222dc47f825d028a0c440b1837302be0d04199833909c2164c48688ed11b603fc48184f109ea2404484865b06e224140a4814d09e2166c2c581c9071a34f46a9828d099a349c120846c82c71b1436886d3121624240b180eb05ce24020b1c6d5120e1b444858a8715522adc0e28051115a01ec2f084291579057e188825d037e0dcc1a083330672243447688db01fe240c2b5815f1212196c0b1890109d20dc448281a702a1058e18881bf0a8603ac2d18189031a11dc028853a82bf236c47681bf02be24040b1817f0b46069e23d8477120e23f445982f50ed9058e0e4838d0d0e34f40fd828d1a4d057e18880eb04fd051612e81bf119a1ab40a283730d8a1b44369890b0e6624220a2c30b0632242c36480f5028903c60148009001a002c05380a5005e00cc06e80e301b206fc03780f7037603c4188815f033a067c0b184e10b26167427984ff09f2069c12e837306820ccc19c82ad04de238c49388f310d20dc4192892284df0d0419c8861064a0b8a0d3c087037622fc46288bd0d96128419288c082c702240cf819d0376028404082a302c61b1436886d3034e09bc149891b123a244c173c4e905e109be14786d30d9e19bc13788e3124e21a41af426f8da61b3c362859701fe0b8c47588e702921964137833715810ab647080ff1241069e0758a8715522adc0e280510821058e12e8311037e0dcc1a0833306723c7443081630526247c47888df1236196c1568469122613a41b889170a7a158c2d1847d0906243c48c852b0b0e1f9c3f487eb0df21bbc37888430f82209c37281a70829058e18881bf04ba0dcc1a0833306723c74430830d08f205440b182e311c6249449388f31242248c274886906e10b8e07f88e1094223920b1c311037e150c0758189031a014406481628547067c04380f7037602041718155117e0a8c45e84e305ce1b1436888c705e314b478742e788f2054446084a10d963c74462415f8376028404082f106620a3c43a82e710fa0a4c440814b110e19740af88751102221c32e86cb08f2097418881bf06e605441a088830cde12841b3887e85cf0a3c43a831b0d8a1b3c36886d30daa222c4448887110a156c19482ad0cb6184c37288430df21e3c1aa830305cd0c6e147887504ba0c440df837306360d04199888b10ee156c2188f1d110e196c234887f09d20f741b888830a7a1d321b8c6c70a461a642c383710d6911a618881bf0a8603ac0c4818d00a2122c0034431862206fc12e83730682222c363828f10ea220432f88630cde0d9c43f84a1110614f40a4814d04df0c440df826f03150f762ad86c708fa120c43d88850a56184c2c386e506e3276c3f34367862206fc2a180eb031206346568051070610c2178c1bb01020b8c17883318b2613cc27f84f91102221c43f86cb0942220c192c49502930c440df80df02920622178c47902aa22040a588870d960a8c43f84a11106054425382e7838a21ba151c311037e150c0758189031a08ce02880c9000d057e367866f06bd05460df832481e300a4004800d0016029c052802f0066037407180d900de03dc0dd808101e206740cf808902be0a8c270859d09e613fc27c82e7061a03d412e81bf0466238c49282a70d960d440b888f305e20542119c25d037e03fc47388e10d960abc11984a106e60784472852b0dd22372186c915051e24a2151c25d061a0a8c23c814b05260a3c0df833111c62494365835111e60c2c19983730d9e19bc493865b06bd0cc607f88e704660cc436788eb0cde19641afcac115a60cde0be8a9e866306fc1b98341066623ac46c865903022394192c53d07b908ce15786cb05e208ca151c25d037e0a3c46f82a7064a052c48d86cb06a223c418583730da20a8c48e432586820ccc48f85e511e10c36468829305cf234c07f88cb051f0ce4147429388f215ac1d183df08da171c39e415f810e06fc07b81bb01020b8c458847902be13842c585930b3a13cc27f84f9117e231445e86cb055e12840f088c10a5a14ac46388b907de22bc217842d00ea17fc0e9415f88f2021c0cf819d037602040a588c50d960abc0aa88bf01fe1dfc149815f0da2231c151c2ff0465057e0df815f0b45) (ReplayFast.packedGroup 6 0x1c4611481e486130c24113470f842a10142f7470d886a0fa2384c3e9075e0ffc1c547078cde3ae41cf43a180420e82381c051018205f40b046ff880a0fa21d0c43d07411b4e31d84eb82fe1ae2019c1b7006509be0dc826e827f1b2409f40f5857603d219bc4eb066d10be275842e86e31b241b841418d96050203ac6d300e919f6365867c8cf71b2c33d46778d9619da0bcc1b702f105de0db817682f706dc0bd46b58d8e1ad235bc6c70d6d02ae0dd80aa8cf31b2c33c40b1837602c2056c1bb015918fe366863e823f06e408f411b8372046a08cc1b9023104760dc811c8d431b2435046a58d921a92351c6c90d4518ee366863a8dfb1e6c3b946fb8f361d0a37cc7f10fb91bde3f887b28de71fc43a346818f1a1a02378c78d0e111bbe3c686fe8d0b1f8c34246eb8fc61cda374c7e30e0d1b9e40b87c88dcb205c3e146e3902e1dba370c8290fa91b7641487b08db720e43ed46d7908a1f6236ac80d0e691b46406871e8d9f207c40146c5903e1c0a361c8330fed1b0641986fc8b0f1fcc2c346b98fda161a356c7eb0b0d1aae3f485868d531f9c2c345618fca1582343c7df0ac11a163f0856086ab1e5c1aa46838f2a0d5215bc787056d000e36b80028d031bac001466f8db6000a287c6c90aa21a2c293850e834706d40d141a1836a0682057c1bb015d06960da81a4870f1b441c3432983760ca20a1c6cd028501b627c806c8cbf11f439840bd838602f205dc1c3017506260df81888173070c05c41b1837a06c20d6c1bd0359192636a86488c8f1b5432346458daa1912321c6d50c8504ae0e0812a824f0704093465d8da61a1a32dc6d30d09194e36986828c7b1b4c34041ab837a06aa0d7c1bd035d18be36786c28c1f1b3c360460b8da21aaa2ffc6d10d51052629e81488bcb20a43ab45e186aa161c4c287988bbf1e3c1aa45c786aa1e6c3cc435b88ca0eb2127c04f016601ea125c24b06b6093a2cec8450ee9165e57c865115d1163e3718002828f051c1ce457f8f1a1c422adc74f03b9152e3f1870e897f032425f454983de076a29dc3a11d721d7a295c5210f55143e28786b50fba1fc44244521903e202a27bceaf0f3d13a628683ec89c3077426fc0030dce1d4a25fc51d093112f61d084b380061ea441986da894f20cc40444a58d1229aa249c405042a124a250c3b506f9124e781820e8917022404589b488d3064400e84318122000c76a870c885f06dc06882b1023d104630c83e907df3b2c40743dd88fa14e42d143db8d9a18f21c3c5410d5106360df818c86e30c14351419d8b5606721b6c5af07150d9e279856b08f2168a1afc1bb00be14cc0bd435180063bd409b426f856a13bc2c3826f02350d160298ed883e71d640f9433781a214bc0c0433390320cc63f8871a8653096423a80ac864b135c087431b907e1fc43a0430b861626544bf8135128d0c2e18589cf026229b218cc0c71d6d0c3637b8748850f0a1c31f430b826604bc4f642fb85c2083a178c5b3071d03162d9838c80ab01540624279837214d40678278830306e40c042e786aa04743c982e390521caa156c79306a90a960dc811f01621cac414871685471bdc3c24293908a1e0a145c7f10e590a2602b8006814f03040534279860a05ea13bc58704df1cac41487ea84031bcc38c41e1908a1d120e5c157000d069e2d7838e833f20ec37887cd0945060608f818102f506761eb838a83171bdc38e41818e7620e4394417f8de620520bac06b000d05c630785a50c15058e1ba814482bf07cc37b875a82ab08140e740c5818a001a0a8c053000d053e02c8006829b0e7c0a3c37f0f3a1e9a0a2c0cb0969050e12c84750c7d050617f86a4827f0c1429a867d0d4a2094094c839106d04963f187a2824716c42d340f18dee1cba073c1f903cd038e00180410dae038641886fa81bb135c1d640d98192029e02a8006814b1b3c2b885a280eb172c34340338a521534019406f80de0be417a895880df254c181897c80db11f409f4033851605ea018c033005e00c405280a703760204005800d005201bc06e80e3037e0364152836d01ce01b44368897010e06740cf8089111e226c13b847901c222740b184e10b16164c27984ff113e229407f84a11126228415c81e10a5622641f788af085e01d40e640e188f20db40df854309f2168c0a885710ad62284454889f01fe224c15f82b9114a224432c8181112a048c1b08f1880db05d415d80e7010204a43bf834500da021c07f88b7117e13cc0aa406d81ce04a41a282bb0efe0b24160836d06c20a940dd887910e6221c36583510ffe01b443f84e902e20bec43780e109e6220425081e1110614ac0a7828881c311e40a1815111021284441406d82520d1423c82bb0efe0b241b681bf0a8613e42d181430ae22204445866f0cbe051c07081410a860b041b081bf0316354c1c381d300da09e2073c36906c20a940df80f703760b0c16382bd059605140cf8089029a27e45018a1f01fe1b2c50e835109ee284409280e7143613a40b882fb01e227ba0a6c2cb057a0b1c161836d054a06fc07b8501024a039c0a6847902a205fc0af8a2b144e28a436584e90a463c3a0bfc0ff1416281c506852309d207820a6c36906c20a9451289fb140a288c36584e906a205c450982fb01e227c20a2c2cb057a0b1c161836906c20a940df80f71342))) (q (q (ReplayFast.packedGroup 6 0x171c47688e911de04bc2ae8559032a21444c4898d052e0944315866912b523be30881c3037a215445d825113ce18844da48ed8c22070c0de88ed025e215445d846f13ce187c4f048ed8c22070c0df8851117611bc4c7861f13111a762cc83650c1606f40df88eb13261a7457948eb825e14d44f54883837a06fc0e08883025e21aa474c6cb056a13bc422867a91cf18440e181bd036606fc0e089c710ae29ac4bb88f514d21b2429a82b509de19ec415882d02fe22ec533861f14c6157423786f4894b06f40df830b0b320d9430588e511c612923a7c0f905561d3c0d248e5837a06fc34c868d10b9238e0de81bf0d1621e643c89cc91c3237401387af07391ef600980d3070114f629e83148aeb236c2ba41bb836e06d43de4065836e06ec032456f846e1862086c10d0ade06b2162c2c50cb9237e20e83fa91bb009c34048db875611e41d648d987f611dc1fe4889801a222246bc41f07ed234e2548f2691a317641fe48cf83f617423a2c5a10b3210b40e181bf00f110ce2d085990e8a169c2d48432919b1eb41ce48cb838606f422c809891931a442f74325837a07040638324855b0b8c15648c7860a1a82070c0e100052316067827285730b0415c81e6918708940e948c1879a0ea245fc36906c20ae454b48bd888a3b6a45dc25908ea0f6a12ec2bb04ba077c10348b989f213c41d5421d843a0884177431386260e1a45bc04f047e025c19d81e89167015c22c83f891630ea41d684f307c122be0fc85ad0f32074440b88ad83ce0ce415c8596915716cc0e8454b8a96203a2bac3e107550d0e45583430882111470243439c2a10f470541af868615d40d748ab984e307c21d8c20915313fc27d80c4914f16cc17883fb071613e42b2853708f20dca452c3a9075a0f762b183dc9147200c35048a183a60b040e7489f877a0df244ec4830c91226e0fc8890913313fc32e4897848607a244ace07076e37ea449c53f06e503b613e80ec9123073c18781d0911f07ec0f3488d8cda19cc27a865c911715c431746ef8dde1e92444c3b706f9010608b804087bb13cc1ee488788820fb2442c2bf0cb918d620d83c506e5181e2b985750c6915160e181c103f2011223dc6070c120c4c2a285fe84c311ec31182610c91190e2418642910315ac1b947b388020fa2392c28d0fed17a602780b3049e01e418ac3150311168e06384d90929052e164814a854f0c7415386a682f314d409485e903521a8c0bc82e1043104ae28182cb0255060e281812681db060c07644af842a1e5438f820c84cb10a41c541858a7214fc24b40f380fa01e413280ba81df164c0c284af01e603bc1618f00820f007438589d101221c9408345978b2e1eca166c59705990f762cb83dc86cf165c1b343738b2e168a177c59706e50bb6176835705dd1d063a0837e90ff00841ce487d87fe21ee21a83f890bb21744f54879826225f243ac5c10e7217aa439c32f0d6d1fe631c85bd0db214843fc48719df20402437c55f065e1782436c98713be04bc5304869925a26bc09989aa90cf02cc023486385c20842430c43b1051217e0f581d890bb29ac0978992909314341708eee908f08543b348458fde1ab2421c6cf0bd5152e2a58090907306443b9c2110ee6024241bc9c5137203f443b48338d16273a418c43d004220a676383e88caf195c35a48278caa1ad2412c1f90095207e77683e8902f07e40e7481586fa1e743ae480d8baa169a3b3c76707d11fce3f9863a9017064404848098472007c0ec410b821606b2401c1290d551ffe76887648fef137c0ed47f580123bc23f9c17f108d1fc60fc81e48fdb16c43f5c5d70b4d1fa629b851e8fcf0c5411347e5867e06ba3f1c4b307391f861d785d08fbf097c05e472984521ca23eec43b07d11f6e09486a68fb310041c083eb0fab126c28284968fa73bcc10747cd82ce01a43e4c6c50dbd04160fd810503cd191e2d68205079a1e4c0e783a904ce191a3e1c0c719f11e2e24d84948df30b9428886f90f151ce610987388f83007438647bd8b1e1b5409c47b3861e096c1b947b1802e1c323cdc79b04191ea6779820c8e5f07ac39747978b661e5c135838b0f4f11fc2bb47a3880a10045db470980421c223cdc213039d1e660fd81e48e570ef439547978b66192c1358267039d1e5610a80668f2716b410283cd0ba11d9e3b387be8f230f5c793478f801a005c36f470d8dbe1de43dc870c820b0a04082478d8a460e023c3c2bf0ca51c2621e87088f0b124425b838d075e1d1a384c70907391e0e3a083808e1b0ebc38647818a0a12dc24c477f818e12623bcc74106f91dd600b800b0b1d191e23d86468ee7152c3b2476f8de21e923b6c3ad075610d41d7876b9d9e0fa23b3c6ed04191d6e15a85e08eb30f0c1d44757846e08323a7c6f306a91d360c7809e8e9714141f64749845e007c0ee4747804e0e7a166c5ab1e4e0e2c278853f0b45056616681588e8b16ac2d347439d860fa23a0c79d00051cf6117820c8e770ee41cf473983d6073a39bc1f903991cd6010843d1d920fa2082c1170016005c0828ef90b1d1cce11e81f503c91cc6213838e8e5f09d40e6472d83f21c42395c401001a0df2386c70d07511ca614081e88e4b12dc391c43507591c863dc83ec8e3f1ba43b2471d8486079238dc2290c6e18c238cc0150146002436f86c500cd) (ReplayFast.packedGroup 6 0x167c0d981bf0b421a0c2e386a706aa1b8c0bf884105161b844ec81690226046c10d85e111d614cc0b5852f10da047c4f185f900520e0c32d83e10b6a0a1a10dc15d019e04bc0de89a713b2070c42a82f7015217742d0836f0af209e431d865b0b9a192410d885d0d461a4c30f86210916278210dc1c3037a0574067812f10aa0bdc05485dd037e17ec434805d043509e604081bd02ba033c0978591037e16841ae8611088e278423683a313ca155c0bdc62f0615046e0d980cf05ee1a9c0b485c710821a0c0bf8201038606f40ae812f10aa02a42ee8591037e0d7408d80ad0af2017402f886910da180c2fe885d0cb61a8c439869302f318443174169838606f40ae80cf025e215417b80a90bba06fc238847510da196c2fc85fd10ba21a402e817882371a0c2f0820102de02b2067c1c111ea0a942ac86cb0386215c0de89c702ba06cc1b28599019e299c08d85ff14d5033e0de89c702ba16440df835d019e0cbc195830b147204fe310862e819f070447a82a50ab213bc365817b02d2070c42b80a90bba06cc0df85a106de04fc2da8649019e171c13c88411466017454e807f0bf2217429a86a4819f070447a82a50ab213bc36581690386215c0de89c702ba02a42ee81b3037e09541288a331472033c2fe862110ba298418585350d4a11c42af8802827f1b2c2ee813f0cfa29ac41785fb0b8e095451942a582f605a40e18857038223d40ae80a90bba167c1b581b30f0e29dc32e85b5050e299c03a85c91432013401a8a7c82f7070447a82b50ab20ac450c83530b3e0dac1b2859900ea299c2ff817b10b909e6067885d0a6a070c42b81bd138e02a42ee85910b4205ec53385fd14c211c402f827904021b9405684130102021c04483e31472298c311846a84f3070c42b80a9019e21740bd8a670bfa298402f8169038223d41b583650e7e0d7c13c80cb04fe291a0bdc5350d9205a40e18857038223d40de89c702ba02a42ee859f06d606cc0df811b08ea156432e87870b6a050c40c881b02fe0cc42e388ed05562864474814b0a0e297418584ed0abe1ae2067c1690386215c0e088f5015217ec3018a6714c2017c29982a50e7e05ec06582fd019e291a17ec36b06ca09fa152c1c310ae11d412c80a90bba16442d082010dca05fc19484130c76020422083e30c2211ac531416982ba02a41a6834f060205b417e8169060a28cc5238a6b0bf6299c35881c310ae11d40e088f5015217742cf80b1054a0cc427788190ab218fc2da82c48d6328cc52381c310ae070447a8035038a2862143c25908ea0a1a275c47509d6050a32dc1bd037e263c09789e6807706f40df815d0b220d74307830b0b3e0dac32d88830152070c0e086410b96172402688ef0d6200d401d885891df06f40df8951025e269a476c035056202c40b685c68d632a0453f86b114f515660ae855914d121760ae81bd037e21722acc1bd037e1562474c15d037a06fc52789b90262259a473c4d509312346654865c90f3117c468487384b218ea369c25908ea1b4a3adc4ef0eb520ce2eb805308420fea0aec1bd02b91a4e41986930d1a27b2419c833138d02a60de80a902bb06fc0ae8ad0815302a457b42ad81e2062c15642ff837a0e8c22b89bd0b6e2bb2137c2ff033707144b241958abe21ca08dc25909de0ad4182826f033606640ca835506620a2c08d426f860a14d423a825909de0ad42f08587032e064c0c5832902ce09ba3c3c1bd138e06fc19783270616141c52746e185160cc427684a48d5b167c0de82b10296269a34fc59f06d6212c332c6b50caa194a331c59f06d6198c329460b837a06fc18e832313760a4e283830a82270ac412b803506aa044c19882928bbf167c3c345078b3e19943c344a5806e11cc156c11f0527059c0584113806a095c156811e81fb00a41ef40a98b2206f40df835d0382129430782930cca198c08980a90bbe220c07e812f131a141c4b540fd837a070408989bb13ca03f456345df837a070408989c714ca293c283c0ff158d02a62c8835d0c1e1954317859906ca182c0de81b30382141c28582d30cf620ac36480a902621a7441b89c509ce130e35686e1098502a636481bd0382044c0e181b3037e24cc427896712ea03e4155832709ce130c56187d71e121a7c07885df0d5202a408e42d3837a06fc43c4293894a16641b2860b037a06fc14982d310f304d4099869312890b4e2c8835d0c1e195431781c3037e20b4169869d0262213c23a846f12f2187c4b842d38cf613bc15a859906ca182c41586c90a16141c0d982d290cb070c0de885304b22722416c1bd037e272c098897a905706f40df88788d3b070c0de885308ea11bc4e4861f138119ee0de81bf03822194098887685a71bd44168678852716441ae84a50c1e19542cc83650c16070c0de81b30b420dbc0e082930aee208c16989c710ae29ac47a8a6914ce1b2418282b509de096433d818b01e2171c0cb819302370ca40b3811a85a7070c0de81b305a60b64441812f13d227ac42a869d13cd208e0e181b3037e07044bb899313222144435898f05a60b6434ec6c9056a13bc12c85c70cf720bc33c42938b220d74252860f0caa18bc2cc83650c1606f40df85b511ce0b7c16982d90d3a0a4c2acc991025e27a2149c8830caa070c0d981bf0d960ad4277867b104620ac417829302fe)) (q (ReplayFast.packedGroup 6 0xaac2a8829311d1016e015815d007604c40de8133133e0574015803b026607040de813110ee070c429803504ae272c05485dd0b3e0dac0df865d01060224058805b00ba017c43489bf0bea10ca044c1bd0386214c1b5859f0cba020c2da81c110ee00d412b82b10b321c5c19882e30dba2064217863f138627242e489bd09da0f040b1811e810711d423989c90b9226f201dc02b02ba02a42ee859f06d6070c0df80cd015a197401d80cf0cf6213c041808908ea11cc4bc85c912d902260e181bf109e252c01a825701f602ba041c1c3037e213c4a5803504ae0ac40de893306d6167c32e85b50bba02040c8808912e2044c0418978822716440e185a103821724320804d08da29e426e83aa81f7070c0df884f129600d412b82b1037a24cc2a9836b0b3e19742da81b30b32070438b833103160b8c36e88190c7e25e42e4804d12da29cc27683c10b0e047c1ba8523019612d44b940cf86d6167c015865d0b6a057405481c3037a06fc0e08135109a216c49582b104ae00d406789410b921904026893514f607cc0df81c3037a213423981c110b613b42c885a106621bdc05783bf01020e44222846d1271033e0de81c1037e0574015813510b6070c426803504ae0ac405485dd0107050c0af881a8077057401580cd06d6167c32e85b50152177401d814b019e070c0de81b3037e19ec427893312f225b42a986cd04b211d40a184ed006e206419886f70dea02bc05883c10a4a148c04180110f05033e1b5859f005619742da815d015217740e181bd036606fc0e08135109a216c4a089350d9a096423a814309da00dc40c817f06621bdc05780b1077e0f0401080110d021e9406786b90a4a1e32067c02b02ba06f40df85510a9a0c2c331893c819b06f40df882d026a250a056c59f06d6194a01dc59f06d606fc01d807512f500ee015815d0b3e0dac0de81bf026a01d44a1402b815200ec015815d037e25dc0e1885104b2196c12a811312ad021e0c8819904ee0472036c4ef056a0b9a015c11b005500be2f986010b4d00ae06781bf007625dc0ae81bd127e0c840e1885110ba03342bc85310a5a21b44c5812f00da0c2c043802b015e1c4c05689db104d00ae0e081bf10d6070c4288037005e00ac4c0877907062baa056c1bf007625dc42e82f90d9206f449f8321038221ac2cf836b03660cc41aa82b50ca61562043c1bd037e0574097803b127e070c42885910b4202040c8808915922624043832508d9021e01d81bf037a24fc0e1885101122624043896102ba01b4185812f019e25dc05485dd0c22188c0ca87f30cb501b60df81bd007624fc0e188510b220d74056898900da021c4b0862b0c5d01b601d81bf015a262442e80cd0a5a262c0de815d0a6221b42bc897705f21b24067893f0642070443581c310a206cc3a7896b0a0e156415a868306aa080437980af034a00a401b80fb130226341d1806c815b06fc01d885d019a14b44c581bd02ba14c4436857912ee0be436480cf127e0c840e0886b038621440d980890e9e25ac2838559056a1a0c10086e7015e02b4014803700b6260432f806d07c60e44224412f837e00ec4bb815d05c22b82066c1bf007625dc42e82f90d92033c0de893f0642070443581c310a205740d9812f0d1a0c2c0668989011215743a7875b12d6141c2ac40cd8b220d740de81bf02ba217401d89770d1a0c2c30786550c5e02a42cf836b019a18944688822825f06fc01d897705f21b240de893f06420704435815d015217742cf836b03661a8c41a884113b6171c15582b512d61564283830b0abe1992067c1bf007625dc0de893f0642070443581c310a2057405485dd0b3e06cc2c2858108e211d4237886d0cb626242fe85f910ba01bc06686a31082171c15882ab056a25444b585590b962212066c15d0b2206f40df835d0d1a02ae185861f0c5d00ee0ae80a90bba070c0de80cf110604bc42a816902d600ec1a482d9063e182c2ac84ef035221744758371107620f442082e30402086c08f82ad023a059c066846f08d202aa10dc15d019e04bc0de81c310aa220c0b4816b00760d2405485dd05b206a4475885d06e220fc37089d9107a05fc18f89b5063a26ec0148035134e09742da85cd0286196a0d4c15d019e220c097816902d600ec305855909de06f40df832306160c7c4da831d13760b5c0e1885505ee02a42ee85910366168410d865b08ea06a4434860313be017c299827910320cc43e286f5015a104c21f808107c62784315846a84f3070c0de885508ea0dbc1ae863f10e616e430889a70493077c12441a988ea017410c877103520cc440980b10c7e00a401a85b504ba269a10dc1bd038621540df85f90bf6277c03f805f151d05ae0e181bd02ba033c0978855015206fc36686c90cb627ac2fc85fb13be01fc02f8a7482d3070c0de815d019e04bc42a82590cb602a40df825510d2044e2fb85f10b4d00ee0de815d019e04bc17b8883036606fc1b28599007615ec27384ef09da27942ac89d90cc61ab418585c70d3e17fc472403b837a0574067812f110602a42ee81bf02260aac15a89bb0ab2141c185811b10ba23ac4728371107e20d44ed803b0aae279433385de8077070c0de815d019e04bc42a81b30dea11d435a865b0caa00ea08dc3650b3217fa089c1c3037a0574067812f10aa0bdc44180a90bba) (ReplayFast.packedGroup 6 0xd1c18e8931063e24bc043805f0dfa0b5c1a581c3109a17740d9836f06ba00dc35c817f00de24dc03088690bf62504369808300b90186030821880df00dc2ee81bd037e17e40378940810f06f40df83650b32149c2ff894480df06fc0e181bd109a0dbc1ae80830c7601764958611049100be0de81bf02ba016c185803b005600d409981c1026a216c27781c3109a1b2c05485dd0b220d74017881b00ba21a417a825500be16042938525128a24dc2fc894102f218ea02fc8410bba06f40d981bf0b0e1a8c01b894480bb06fc0e181bd109a06cc02e858708e211d449b85fd128101760de81bf00b900be01d815d005600d409981bd038206fc09a885b056a070c42686cb015206cc02f8869005e01762938525128a180c49b402f82ba06fc0de802b006a04d40d9803b0d9604cc0e1884d0382216c15a805f10d202a402e802f1289017e17a82550b8d017601d815d005600d409981bd038206fc09a885b056a13bc0e1884d0d9602a42ee81b305f21a8c2e3883f04b2095437a894110d211c42fe893680b700ec0ae802b006a04cc0de81c1037e04d442d82b509de070c42686cb015217740d986990aa20c8c02d89450a4e0be4351883f10821bd42e3847108ea095449b89410bfa21a202dc035064600ac2a886990076057409981bd038206fc09a885b056a070c42686cb015217742cf81b30b42016c2928523126e24ec2fc8603128221a412c82f5050e171c2da85b7109624d435b86b50706184c32c83d912720e8c49e405b815205740158035026604d401b83230aa21a6401d81bd038206fc42d84ef0d9606cc35489db0cad00de0df81c3037a21342388475126e17e44a0403580760574015867b056a13bc36580a9038606cc0df805d0aa604c4427803712f2096423a805b12a600d404385270a4a20ac301896e806b06fc015815d00ba04c402d8953015200d4017882a806b00ac0ae805d026206fc33d81c3109e00d44a5805b12a600dc4bc847504b2154c01d82b509de1b2c0d985270b0e01bc13785c680b70574015805b0a4e046c415405b838606fc015815d00ba04c4427803712f211d412c8553007619ec27786cb015217740d983650b321b4c308805f00b501be01d815d005619ec27781c3037e0174098884f006e25e423a86cb0aa606cc2c3818b0152177427585b5056a02b44a58259032e0cac19380af12ba23a4014825c80bf00ec27781b30d960ad40ae8591037a06fc1ae830310de05ea01bc1c3037e00ac0ae805d0262213c2a9803b0cf60ad427786cb015217742c881bd03660d7406680ab1296017c2c386b90dea062c372883f0162254c12a803712de17e4044882b00de1a2c2f0830b065618bc310895c816303340df85dd0bf620ac0a0819a806f070c0df884f0b3e168412a806101621054014803706ea25b42e683e0811303342ee81bf0bfa17e403786a31055017e015815d00ba04c40df80ab1296070c427803b0cf60ad436580a9037a11c4237847312de25c44b685fd0b9a254c044825506160cbc067805e815702a40ae802b026203340e181bf109e154c01d867b056a13bc3658591037a06cc1ae80ad08e211bc4b789710bf220ac07d868b015503ee09881bf0386213c0d9867b0aa60334056847112de17e441585fd00de00d412b85dd00be1a8c0c9883b05c60472066c1bf0a4e149441585f912dd02b601a8257010f021c2c38075831602ba02fc1c3037e213c2ee81b30b0211c44b785fd0bf201bc41585c710821a8a02ec03b02ba00ac33d82b509de02a42cf81c3037a06fc2cc8853126614a403a899f006a017c18580fb019e11c423a89bf139217f4434830100ba2a8419b8181085205144e1405f837a01d44cf803b00560574054859106ba017c34e862e80bf19ec0de81c310a600d412b81bf126614a415a84ef0d9617740d983650b320ab442085870a16017a041c5b9028501d60de81c310a6057405481bf0b420dbc03a886504aa094443489b10bfa26fc23880fb010618843244075805606f40df89330a52070c429803b02ba19ec15a84ef0d9602a42ee81b300ea0c2c2a880ad137a033406780fb08e211d423789bf139227042fe85f904c221a441589b106021a8c19687da81f7057401581bd037e0c2c0678551126614a401d867b09de1b2c05485dd03660d942cc86f5107e017a067c3650b3217fc47140cd837a070c42981b30b6a173406640ad806e11cc156858680eb00ac0de81bf126614a40e188530076057433d82b509de1b2c05485dd036601d405685b50106033627589c8810716441ae8082815b06f40df89330386214c2cf81b30b420dbc05689c90c920224308869d0c422704354858713621f1c0c580f1055a022c22584a500520e441ef89bc815b17742c881b306ba05e43694075837a0574015867b007602a42ee859106ba15f4284854f0a9a27044e280750112272431781bd037e24cc0e18853056a13bc2cf85a10c220bfc439881910361b8415680fd137902262d0836f0c3e192203ac1bd0afa17742c8835d0b6a01d431f89c9010719043174075837a142c0df89330a5217741b28599102604a402fc37100b717fc415403b8056057405485dd0b3e0dac0e181bd036606fc0e0803b026214a4099885310ee272c02d814b0cba01d44de85b50106272443284ed0d9a050c40c86e10dea))))) (q (q (q (ReplayFast.packedGroup 6 0x32c2d88e2708c2098401285ad01960ca470f426184c2032c70b44cb83de076225dc0c3192d12960618c9e86531004194448f8ce62214335444b81863262205c0c91a850ff606480c719ad0d960638cf2868f03246a040cb8b66032c15e431d818e030c62942b381923572065c2b30196132a159c2b3076a0d1c009802501960c7425a82db0d0207cc2c787af0f4a1df436a839f06fe12dc24d84910a0a04f409d80ff01a609ca1a3c5b101961372159c0cb037716c424740cb86ca0ed418e82b305b604b40dd85dd04c2102c065801309da1004418877906fa1e843b087b904221ecc1148435018e2ffc1fe8ec1068d102e0dd80c70186316a1b2c1bb018e16b468942b3894a06ee18e84eb004a1184009864f0d021ff43d287af062a0d941da84a106fe0e7c20584070bc6126c24e84b7097617042de84910d960acc2828679037621121b2c31d09d60b6c230801303e61d941088229004a000c38086810f4a1efc09685dd04c2140420087b30896222421a85ad06ca310c7608b5e89d71184009802509d514260648d5a89d713ac2008779076a0324283c5ad1ac511861e0812d08660ed401280f704c211242008779105220c421a80c3001a0044130839108c110fe064843e8a0316b473944ef9d861282276c0c71a1513ae13084e78192357a245c0c3091513760618cc8863b0c74267c5b11bd5132e2d880c71a3112d62d880c91ad1129606480c719b1123e2d68e86891703240638c50863b0c740098470888f030c646431d8b5a111c2008de5018e0ed418e8cea88e3030c647446197162c641528bf688970084340843d0f7e0fa2224c0c31971111e1308ddc887f030c63543bf80220ed43bc43858b62351217fc0c91a91098617f8261070716cc700426184c2030c17f83bf070a0e0c0078c88877f0bfc0638025077d0e162d985b11de21d9417f80c904c20e141c18e4d0832374217fc0c304c20bfc008801317150bfe2d685b10186031c064826105fe009421f844707fb346462d8b9519b2059c1fe4447818e344a21fc0c719d50bfe2d685b10192098400182ff0e0210fc21983659ac62f641b28e86887f0bfc2d68de4886716b40618cc0885f0854034441985b6105610a820e87fb004410a83fc8827031c67d43fd881e0c041fdc76f00d10f4e2b981ac8783030c0648c70877f16cc68143858b6635421c1c5b317950dc62d98dfa85a70b4c339436582ce0854207806886bf103c3c1431583e60b6c18a435386a600440078cae86a72f3c0098b8e869f103c3bc434b84ce15da180c40f094109862d9830104c23802180c261057b194472b42618696030c1a783010186031c1a5835305fe009c01282b519be2fec05981f903ce011415e826086a70d2c2d68e1e8603030c1a58301069f004c64f4301869616b4180434d80422b641ce434b81860d24063834b0ca20bfc0128d2085ff0ed417f434b8b5a194474942ff8b4a001434082fe8693004c19541418b4a001409e81370a0a05043de43478036009459143018602387a19fc20703990cde3288d74865719446694329876a004c3bc4327804a111411b8838864b18e42b742b580360ad2190c01b0ef10c760128778862b1d941074301876a00842d28005058e0bfe3bc87af07fe21ec1ce42fd893612f425b849085eb1d9439e42f38cea170a173c0211de10b666e98d5505b6380a169c6af0c350b1e010868085770b6c10742b5804a2c72158c65116d50a4e00d8292855b30a4153c65118990a9613285890b1a162c2f4805b070a0f642d4842c80b702cc02d4293876e0e7202dc86700b60122145c261008909de0028276850f210c3d0427985c21f4a13bc0b304ca15a404c425f84be0bba137c02304dd0996002826484df08c43d4426581663b0404c833f0359098656f81270a02012212ec07700f6151c0c442578aca1fa212ac0bb00fd0926200870c84370f3402541c186220c3c0e0836306220c3c05d8076843313c425a41f3804a3bc20a4c14900f9070e282848f0e460fb20e0c07d090201da0dfc45508c106f618a807a8373131c45c849483670ff446c8880835316242c584b483371e941bf4195857a049a0c9c291024d060e22b818187fa22941fc417b859219720bcc2e11d5905ae1e484cf075505a629b853f07f5058e029844f08320fe20afc4cb0929057629b837282970f341d5414587ba0ff20a1c6cf0f4105061ff83fa80db06e4036413f80461c92097c2f3054d047e1e186348237229c1fc4113857622fa086c021117903f629a88c681f7175c46f40cf87a6234a066c05311ad02c610a820c815b009c0ec40378b6200da055c33b021902a602b88ca811316c446140878a8a22ba041c4ff029501be2d7826480c30b2c0c1405f8b660e2a02ec00d077a0dfa02dc2c7024d00ee14e81e8806f08940e7403584a60f6a017cc33188210ec61c402b8b2206f40df835d015217740ae802b006a04cc09a805b061600dc01785790afa153c49c811b128a0be4351883d02fe18bc0df81c3037a2134308861f10e6250201bc3650b3217fc169402f837a06fc0ae805b061600ec01580350266070409a885b09de070c42686cb015217742c881b306ba00bc1a3831f125e021c01b89450d4620fc37a8475027e250201bc0a900761b2c0ae802b006a04cc09a81bd038206fc42d84ef005e) (q (ReplayFast.packedGroup 6 0x18e417a83af07760ea421a83e9011a10443db87b50f76127c3618f050ef6179c2f583030426082435081d3039e20ec13a81eb0fde09cc2df82850cf10bd603e82f4870b004c0b2435d89ce193c74080c71a16135403e85a70ca2004c2ee8101875a10d46f085db06b630fc08081131b450c1e26a8ea885eb0df43cf87a10d861b3c43a40cb803e0bd203ec0c7019601f467d42a589aa33f2036c6cb00d90a863278d1e83bf0b6c00f8ef31ded076e0618b0a819701f406380a98ca2348203ec0cb00fa3754054807d099d06063858090820f0c1c13f40a980fa11c4054807d020e0d7420080130eda13543278df0820f030c03e8c8f020e008c0098248820f030c03e81070656321a083c0a9051a004c01180c900fa16940028ae11bba34e42998183183237bc0c88239020e19ba054cdc500fb02a403e857c8283030c658407d815216c40618cc90192030c03e8181051a02a401180f703b6050416d8ecb1de2193c0e18011001a15dc3d98435075a134426a8b1b189609945c641db81520f020e1c22f03223bdc083875e83031294054c0a9002601f40118181051a032c77881410192355a0c0c0cb1c1a02a6009807d004602a40c0828d1de2050425a4181830202a6009807d00460924054828d01923bc43a981411abe14cc3a48c0482831df43b2875305b60aec13982130e5e076a089c22f08d102a603e8023002609242d685b106ea032470b80a90a661334614407d8196030c03e8cb100fa030c2d88cc900fa030c641807d01860cac0a084f3080201f406480c301ee318c58981f90fe2079c1148281022600445bf81df17de0644083875f10c6328a089c7f103f2079c19c807d0282030c07b87c10eda2fbc26a81df022501f6065807d1b3201f42d88dab00fa004c0a084010eda13540cacd8d012b193c6d9407d8b62032c03e8e6500fa16b400981410192030c07b80cb0802355c7068e63020230d404a8b53077a005c3bc4095819616b47318d5707c607e43f8871d045239a431c83e50822085421a82a517a101f62d685b10026050407b837500fa02540ca8c470c9e3a7426a83ab0eda100c5ee81df16ca15d43c784f90f72070c24841df8192030c0fc81df03cd065604a81818b62389a0b2c4d50ed9025603e80130282032406180f7080213cc3b684d5012a2d1461481f90fe2079c11f81df0227044c15040958282004c200876d09aa1344279807d019203dc04a81458c9e35ca04ac2a70b5a0324327809516d23a4431c818107ca08545f44095819202ac0618b671d4607e43f884d5048e079c1d68195012a011203ec5b10026050406487c1003a100c200858f0dbe19bc36a8751028a0e145de819100f905160098101096905060a081650186032c2248cb1018605120b2c1650196383406583258ca239ba0b2c1410a46169400281650a160c946144433818607e43f881e7067209341b1836904b60d4613f81cc864b00142d2850b054d05962d88e791c2e004c06485011abe30f416d80ab1cfa18e43278e8109aa0eac1d683af086a059437686810422005c11487f116b105963fe881108c1050606180cb028232c40a080cb1b3203240658e0d0026032c0808d568283030c0a08c830b5a16c400e80c9018616941ba844909d6059421a832518da326c663819105b61572192c3750b4a16b427580c3003a0f0421981910a6105062bc85ad0b6216941ba835109d6059421a8325096a0074009858f0daa3bc43be87650d021e940c88469028208dc712432586ea059421a85a50b5a13ac00e80130d02204406485810a0e0c946b6458186ea16942d684eb0026032408084cc86a303246af80131c2e04060c8801d0b1e3be4778877d0eca0b6c1088351045207a414088c50201050616d814104221ca4139455d846e1dca291cd9f0aba148a1aec35d1b0115e66c6854d8ca236d21aec5810a9a030c647835d05ff161417f435d802600742d681910cde1b041ae81eb03f22cdc2bc8de48b0b032419b4581819637522bec0c3019632c2279c00d08c7005c12443e58576071e78385ea830302cc13288b7086a118c114841080fb0d740e3807c82cb16b42d28005075a0ea41fc818109e611f42a283e080fb0ffc002807c811b1ecc7618ebc80fb01ec03e80a102ca02341f28138879713541ad41df816622dc23181df009201141e5819488c702cc0028ec1012e118c0d6457b846e11a22bcc3bd008115362a68ddc8aef2fdc2998cb88ae71dec139456f8ca2368a2aec5330ab319446074557846e08422a9c6511b050d760f381e505020d722a8c6fb0fa1136e26d8463075915362998c1885eb3bc417a454b850e0e02266c01d0b4a00146a48e1f15ce37147168191099914ce2d280050a1505162d28005157e05145fb45318b4a00146478abf199a133611b84cd086a0602294c35b08ca136c13245258652016a291c5a5000a2b540a28c08899b152c36c436f8daa04f21aec229020d091e26683cb075502a62d685a5000a115c0c184eb07520d741b780a90c96091c318450b81520512275c00508ae060c2d08545116102ae002835b0486225c23280ab013d137616f8dd688c316f430b86750d5e19aa216c01d0d010f26338833d867a222a1c1c3c904c313341d54145916611641d481450759032e13080cb08250ca62c9859b085a17a2130c0cb0706) (ReplayFast.packedGroup 6 0x2e1c58a810518fe07e421941058896030c082844b051a031c06480c30a5233145fa82df0386111a055c1bf00fa023406180c90056177400283750156082426782b3022612ea159c0c300fa100438680170046169c2668b0e822731f4089864f1975044e26a83ad06b610d45f98113191508262ee8cb70c8e10043d88b16815732d465f84010e1a00740118bf5015631fa0dfc6110bba01f40a2c5db0b4d04163278cc2811b01f401580c7020a02343b480130bba00140a28cf91a222b1432381ab037e2c8467080190c9e346c26a83830b4e0eac1d688db075e11641f883f306e60d3c248854301e62e4a0a2c08d020a004c0a283bb002605140cdc64f0ca23a9a0a2c07d09aa169c1d583ad03360ebc22c83f30922126c1bf87a5085a1944624408d80fa00ac00980c90bba00141ba808d028a0ff46a0840b099e100469280230e190516063808d019205143288cdc828b04140468013019204060a2807d0056031c06184d50b4e0eac1d68101041218a4312866b0ce619fc2e781e5053e0d5c13f81d0841300ac26a80c90202052c5948463056504061838508811b041400980c70056177403e800506ea04040468cf319f233d4267840119be1c3400c85a7099a2c72046c2090202041400980c900560d941e0808d082219341248e1a878317743238b4308c638521b2c3c10c9a388a104c101020a004c06385dd00fa00141ba84d504120d941d68e1519e610d423284cf1b7a30840898d868203031c08084e7054113ae3288d2289cf040406382090ca2343a266c8c10c3a1e4a252c1d1093f224413f43c181923a3473a84010e1a00740118c450156369a080c013018e00ac03e864f0ca20f040808e8515f610040d584a50e19040603e85a70026177426a820902010f0673982091d210d7616e8d2e83571e640fd81d1115a073a082c35d0026041406380c900fa169c6a4864f0ca206ac26a8d7684df193c748410586ba184400980c70056177403e8105093e191c27084cd09ca3bc43b284e7078209bc118886319fd139e3cc81fb04521e6a272cdc70c9a3722270c07d0b4e031c26a83ab075a0ebc22c83f30922126c1bf87a5185210b434080151639127e7118dbf19ea193471084d5075a10d422c857b1845041603e85a70c22004c06385dd0c9e19440d584b709aa37d474a8d23054a191c6db810516d90d763088013093e059601584e7080203242ee816507fa102c32387b1164d059603e802b09ce10042ee800506ea13840b284cf06b9138632780c902ca359224fc02b093d12d615c8596893f184400980c70bba01f40028375093e12d4200870d09c233d43238b1d0032133c66f44e1800a005c0118e1f0c8e133c59544cd818e133400b847188e233f2266c4cd0c9a2d243238e22899b38843238b46896b01f4063800506ea384467984b5099e361a25ac26f1b79127e03e86110026031c2ee800506ea193c24f84010e1a082425a84cd002e3454267c1fb0865133621981fb03f22d8225ac4b519ca345400c8647164912d600b8023165e191c6d344a59a46008c6db449f80fa00141ba84ed093e10cc0fd8e72893f37741528d9e88c319c4335833d075911260068b108083005c020443383a2073c44881e703ca0ae412d822706721d1410e41838bb2060a0cdc5d90335023670c8e370802023428687bf07d50d9603e85a700260dd426a820907560eb470a8365086a0d6c3148625184236f4335811309fe361c3f88574880f005c08b83bd01c50c1e200876c811b1bb40638dc71c6e33f434080170046218c5a3872d1b1d00ae183808d00fa030c01585a70bb20dee64e8651199d00ae183802b01190a9601182a48057030c01580331946193465040338c9e194466a402b80fa169c06482ed0c72184406185b50bba0dd426a837b07560eb446d8011075e190c21a845508b20fc41f9802b092213e42ba83730a861504219824b191e00cc118823717d900ce31c89630ff228fc5208a43148a0c1436584e5080e00ca183c3070026023403e85a70bb211243e183bb09aa066e1d583ad075e11641f98c27092210b424d819a889301f42d380130c720dec1c2ce330c9a38d21bdc4d507560eb41d7843507e6124424d837f0f3e1b0c2538460860f023406386510c9e004c03e85a7060e06ae1d583ad075e11641f9849109360dfc3d28c4d085a3482046c08d094a023422480c30c9e0e1431c8cd1018e032406184010ca213541d583ad075e10d40d5849109361d0c1bd41ab89aa1594666835b18ba3244176851f17f206ac29c8c7505b606444df43858186193c1c284d519a10e16200807d07560eb41d7843507d21edc3da86c31e0a21d2152c2db051a3ad2046c08d054a0e1217ac0c90a490a9610480c701921004009876d0e1a0bd47168411054a11c63268cfe8823008c00e83c101560f96615864d18590f066c8864d1b1d0eee717864d1c610bd600984010c720bd41d783a9086a0fa43db87b5094e3c1430b85e70d1238d21c2c08d1c2d09be118802304de19bc1098eaf10be073a1aec64f0192031c69d8d6f1a5a336c181c231050b008c14684e084e711042bd408d84e60234328864f019235da046c27306ba031c3278df11a3e004c200870d025a19443278023003a02347518db70156313a139c35d041310041c2408d88021944327801300fa))) (q (q (ReplayFast.packedGroup 6 0x2d222bacb450c9e2da22aec4d5075615742ba44c1832213022e5cf150b950de675f8b0683730ed421e883106f206e22e5c23f04fa0bba2e4ced90b89171e22283c08b8b00340098b188b8715a43f2456b89aa13d2190c3b70641067e0cf86a0884315ac210450b878e142a2dfc5ad0b4d16f62d981008b7310a40ce4523881e08542f740d78b66074c0e7827503d6035c020849b0a45132624b84950a2a13241b9415f8956057a2dbc40f111116d614c829b043906c611781ef0f110486090804b8096011424283d882b7056c0d881608b53194474145a18ca23aa22cfc5051d89166e25b878b06fd16662d88e9e8b2f100441845918f5a04941ce887d06f9161e28e858709310b2626c82c90b45135e26b84f48b1319443278e588b0f169428e80590136125a27ac15d093102961d688db014911b62cd84f5075611b2126c35706c609322b2c56508d51616220801d1dad0d061a0860e86d32e641b48ba0866712b417842af87ea16941c742ab91760ccc12b426b84d6173444e411d855e19f207cc0f90556047219ac2cb0a063c020d8c3350361160629f847d06e5095e23a8256896b134c24c4339867212d22bec5d9083e046a2bdc43b04623bba2bbc4ff08f20dca1dec1c316722cec1da8b3e838722541dc83bd1bed068e16a855f05b60b740d181c30d69157627c84948a9304a438a431b863605da09dc7650dd604ea28bcdfd0806384a258c369178a0b6c5d0436985c20b745cd425784b202ba0e5c36306d209fa0b5c0c309620f72087c29d09b204540e5849881bb037418c84d702d6159412b88db0a2e0dca05fc0bf0242043a0ffc1fd03fe0bba23bc47709f70f3c1c544df8ad60e2c23b842084af125412b849882eb05542d68205011a05d41e642cd8b560e2c21282cc879b0f3402443dd892a137c1ee44b589be12d212fc4df04bd108626f84208137137c04d423f89be08fa0d5c4df0355060e26f8182843b137c10e411f89be047a08dc4df02350b3626f82cc86cf137c1b340a589be02921b9c4df06e50bbe26f82ee83730ed40dc800106fe3b0c1f641b9876a0e7439087aa82bb137c1d6856511b612540dc815c85930a740f386710b8a0b2427d865c8a8b015c43c4537888e16b402f85fd0ba112ce01084b28867137c29b84d511b610cc1d6439b8d021ebc1cd44e9887613a229cc41d0bae1812299cecb0fb9018e031813a83bb03fc0ee42098a1a0822298c3b711c114ae11b85299de6084226fc4df15cd149610a8314841f1d9440288c9041d148e1d780c48a1713541d5450987fe017a01fc0e1007d141e1178eb31ded14067798862899f133c77b44f38b5e1832186c5ad061913b620e836c89cf12dc38344e1880a08bc42344df8ca22bda267ceb10e9112ce259887e899b16c440644bb89aa0eb2245c7ff04190f262d683c8890f22a404183c7058a22aa232c4031d89118e02b809e8897111430d412789fa049a134c1a707b102f613480bc82ab16b40aa444980a2014c28f425f8672097a223c5b3039d02e624380b887a7098c3f3421b80a63b7a0c6c3110319076600f821a838f08c40ec41b3838e0832093c0e9024d05a66d88d2b0a1a367204dc1690365025e04b83d301350e1e2a18188817309b405c40d7822e002c06b43178c12181418b8386836713c40d943dd87ba0e3221fc40307d50ba6174833502b50f761c783dd092d10ce2b2837288430e341c584f11125104620f838a87fb373c11c8d7a87e308bc11c8dc2860300441804041801601021ddc19b077503be06180ee82c717640b1405d89ee01721e5c457075906ae2d681aa879308140e8436b981e0a9460d436586ca0daa1e0c6d90a560e720a4c00502910dae0138eb91d5e0e741b580ac847f07440e981f7043907a614d823f03d10e0e008868086f7189c0f4436f9da619ba0a4c833084208940a4808886d707ac3f043658c6e18621afc4df1db9086e26f87488213007c340408d811a052c102810904350c7600c8548861b07ec0e7413d832204f2183c2df1bd90ace3268e1884b70b8477b4209803a06441b7858e83b70f2433541d780223bc2080c5450201070e186884a81b708c477887530eca036a0dfc013077a07bc02e86ef00810596008835e822708c406dc20d0e720762046c205079a036c046821a81b708140eb80db0435041616d80ab9de21d94756408d80c2174a015c08d018e030c0158c550ca23172015c08d0192030c0158c630ca231d2015c07d01561da404680c306f601f4061802b011a06fc0b285dd00fa02ac3b4802b011a191c06181050226003458941bf83f606ac0e8889106d609fa0b2c0c318f2194464241138bba01f405587690056023432380c3020a030c651864d09c23282082c651054a3242015c08d018600ac22586511989040644d87f103f2205c0f381d104b60ce415c82ee8157023406480c3005601f4055848b18c610fc082861104122c340068100820b00ac046843f0192030c2ee8647161a00340b240ab80fa023406180c7005617740558c571546316420081ab063a04140ed82090c8d041600680190e1902ae03e808d018617740028375037e02ac00681050226133c1048449161e030c58982db051a193c0e18b1b07962c02104c4cd0b4d044e3238b16820b02ac0068011037e01f404680c3005617740028375197e) (ReplayFast.packedGroup 6 0x340426c8e3c828f10ec0a344339dd20a4a218c8e709aa091c2198494826b007c11784310a5204d476b4175888a08e40ba45919a66060c69b4431803e08bc21844fd876e164205dc0f309fa02ea300c64f17650db61d7836c85fb0bf43c143a585b60e922fdc01916110dbe00f836e8be7134c0d4c1a909210f0e25683c28747031c75f407f874601fa2e6c3b7028d1706200881e841b084c114820c8a2b14546014147828e0e7424d87ab092e1ee43a54567887614f625e87811dad14663c083ec89e7136427945158ca2301a27cc567091d0e2e212838a87df0cdc6a443cd9ad619446a2436591ba120a196cd710ca2351a108cd590ca234fa0aec4d5005605744734175894e0d9205cc231087602e434b869b0c360fbc1f640b9887608c42bd832d0421024e10288c102ea1e4c1e680930171127e2d9816b03f6171c24f88aa89e7031c2d1829d093219cc2b387e889e315a405f414d893605321afc01f06bd017602e831c87ab08e4236434f80220d3a1e8c3b50b2d07f621a8312816f0f541e84045816e07f402244eb8ca236ba017c02f09d639c421e8e6089d711142208e5a89bb31243288c268993159c339448d9c32377c2fe8e8488ef13ac67e445d8ca2339a22cc65119d9026e24b809b09310c1e22c845b060e34d222dc2dd05b635aa22ccdc11c560b846a24451895a17ca227c31100fd109e2eb84f287eb132428c849687b3014c03c43c38bb20fd4227845a862f16bc2eb8316871f114422e4309878a0c221c6c4ed0c890c6602c851d07ee0c642134309871a14f418484550a290e3615785a5071e12a425683ab07860dcc22a83ac871312341c6434b89521222187c30f1b761374699430f861e0e241708e0e861f34fc16e8d58844f072c187822684db1e9c136834a820f3c7c4508106874711f41ec438985be0b6c6eb407b89e201ea157c2af09a2131c20b844d074611dc1c442af8eb21344263841708ee122415743098a7a12241fa426384c60c221b3c3670821109e22c84f887bf0dcc2c684270b560f7a2cfc4ad092d109e25684268b1b12b439843d187a20dca1c6c07d0719105e20d84168aa317f46e5451586660dca27bc42307a20db20bbc55102ed12c62d184d90936167c24c44838f7e173222bc4450f5a21fa1e5c5fd1a790d06008840f0bf50a1e207828706f90c4e265871b0b81082e00684f7113d060e189845703060ea42c684570bb211f424183f90c6218b410584d50681060e1e58183092d04c64e6897d026229aa244c51909610f2e0c185190a2a0dcc26384948627115c2ec83a907961344244831307e90b6616c860105c20b7469e460195ae34c22fec2dd07490d2e3d3834b06c609721fdc01107f60df22fdc8150161060e00281828b8307bc2e040e3802a038a2fcc1f503ee0bba29ac1b70a6a228a2fbc01d1de10bce25b82f28beb19445f5431b80420c6a2f9c0a50cd5048e5ee85a5024517c603e80068bdf01f42b5453b8c9e2f7a0afc021088a14ec2ab412182be04820dac1b5036e04e22f3c6df0d021ee42e6c7a50fb1171e14c888e83ff07fc0f245b9851a07621b7c22f06dd10be2028167001e10ba22ec45d06e501f62d9807c878b0f1426383aa8afb064408b857d0ee9116e22d83728b43007440545878046161a130c3c504c1161e00e80171609109e21383888b03193c736413d85b604f22b6c2371ba101f603e82bd0ad915de2da81e68adb01f470043fd85020b4a1c3c3fd070e302a1fec3fd045e08dc6ca44b18a2a0dca085c33b02150da62588369175e0b7c5da4115853a045227cc0c90b99010e2dc804288db00842e3432f89fe11b2190c00d064105c60b88f1e858713e463d410f860a0b0a06ec0c701b90306060810e834b0cbc0d2402d88e600b22afc64f0b4114e600d873a82bf030c0af45078b5e14e2046c5ad011910a60648586862713e42c0426b8ce215b433641a7885208940b88088815b08bc21e80ad103a0fa20b8c4470b66069c02f831302e218342ea826a890312043ef44cb8032132a09dc2db0276084227ec36303110aae1db83b5055512be3278bac88a70b6c29443d7881e12ba0d2c55f03490e1e1c38c2e874b007c1468506870f08c460942678132119c133431b887a1f8a161c0fd0a6a0c6a133c45306e5085e1338648833f14b40cf40c589aa0e92023c3d5018a13f40234127876e1d1a075c29b05320bba039c41d0b5e085c276406f89aa11542bb83aa808701bc2148089044a00dc1e883d504d2010c03f831101d60e1a026c19d0f220f5c0aa83c9040a01cc02682c3024d178e10981548293014c0a480068bc3006c1db843b0fc5177e117873d003e2a5229bc20507ae14da2e9c01b0fe917460be88d48b9b147402c83f708aa113424b849902b613c42a183728843071c7588ee0878f0f1c2104509875e1422196c75f094e0c8e34a861a810b0c2c191832f065a26c2016c02d04a202140574417882e0dca26bc0c709ad1726064858702d514f6226875888ef134403dc4ad06e501e603c853d00f510862d583ab075211dc2d584208afb3be408145758b360e7a095c0530af90446088812b0ce10bce17986708abb1af414d888c86f307ac0e7c1e703a2079419c81ce83730034158800d0b920014008857503560dd457e8b3f046615740298379164e2cec59e81b90a1a)) (q (ReplayFast.packedGroup 6 0xac1c8812d05da0214049865509aa135c0d7808d19be33a467c8cff07e205e41708a371362133c3af8199032e3abc26288090fae0aa41518296811b135c09684d5035e195402e818304960e4422c82db08ba007c1178ebb08a628dc4d882810506004c00681990ce213143eb80f1023222d419a82cb0a06023432e409389ae00ac1e340858056135c67786511a0901860ae802b04e60574104802b80ba03dc04181690caa05740308085012611a403e802b08d5024e042809300fa00ac2d385d70799024e042839101ba024c0ad82848127194469740859a4e34c41e58d5480c303dc041816909aa06bc02e818302ba092c0c881bf00c215aa037c3590c5d018607b808309aa06bc32a82ed00ba060c049807d018600ac23083ad0b4e01bc03085d707e60c1c4e38491106e150c2a0833d061602142878130837f092c176838705b226c20d7c1af197a0cec339415d89aa01740c181ab09760eac2f7846111b6040419783e082b708e4117859081bb00440a88b9717362e842fe8b988107017425f805d00b2032418c851d098e13440ad854706e6113423e83a880bb017404983d280bb017413082ae80bb057402e847101ba024c0418d0c82bb06fc02e808d0126057404183470919020e2d684d507ca020c2b5866b03a22244061867f04fd0d1e3268de116b6386c00685b882bb06fc049815c86130c0c73f41bf80ba06ac0498476818b003406d405d8126017426b83c480bb0c2423880c50126057424684d5099a01747088e1300560d7c2188495192e2cf424d81be80bb0a3402e80c90c1a00ac22d84ce80bb0d7c14684d5086212542e2849b0b720172184c093018a11c400f815d091a16a47088dbd07e2386c1af8c9700260dbc28081ef068e10c459e42b389361d020aecdf90aa23912062c09308e203141598d931b4213340ae42b3870a0abe04982b2818b11c4062415d82ba366a062c093018a1354740411f855e0c241d583ad08aa047a23bc56f1b0d11c6049864d1d0501766e58b3300ba3762235c7eb1a8911a62b58d4a87c715ac1ae42b38566024c1f1445185ba14aa159c2b31c350f8e328864f1d090f4e6108651187d0f16687865119e50a563948468848f002c5a541d9852a07620a5c14b0016003c57e414b962600245bf409382d213541f18093075a17bc2d388db078a052c123848e81270f8c0b4826101260f4c1fe86510883171459c800b19250ff62e28b51001632ba1e9c16906bf030c2b5426189aa142c2b5807d04c2236c1d685a7078a123a191c32316e6003c5f84323802600445b74295801a004457e42498016327a0eccb3900122eda0cdc19b16a2004457f419b801200345e7409389ae024c0cd829517f502962d9816a8127066c14a81d9184e024c01180a50b62036c60841138ea61d9408940a5852a024c12480230149076614a80930492008c26680a5814a076214ac19b054d020e26a83e50756020c3354249833630a40cd82f083b3066c60e82491849066e0cd84d719f6066c26b80a883370a540ec80930336007c778880f09aa0fc4716844107fa0d7a14ac1d90126007c7788753051a0d7c3a48dee8337024c0ec819b003e1a041e982951c5e38dc11c832287a7024c1af83ba833703dc0cd80928197032c39c836e83b305a4049801f014a076470081690126007c1e980a58a1602921e9c1d905790a860e883d303a507660b48093099a076400f82491c563704307861d1a8907662668093003e0a34124865103b237b20cdc2a1033608e414243e589aa17bc2d383ad11b60f12191c4410f7e20441918886878f0f1c23b41ff85de08f40ff43c78c9a3482045c6ff080a02c404587948353193c74440c5875a236c27a846b0aca030c0d44093818a024c1f1816909aa12ec2f783ab11b6169c1e286730cd60a6444c43c58ae2189423543858bde169c2b580c309aa236c1d584bb070a1894314866b010607921c2c4d508c211ac2b284870be50d761f282f18ca21392139c4d708e1082626b82a0832b38ac3268e2882d3157c1c240c58c32135c062801d19c503160ca809302d215346c280a589aa03142828491117212b4052848e818b1a043df84d51dae0fac21a83ff018a0bc41e2848708a105a626b82490a9a364466f8d791b1216c44068d8b0b0a1a6c295413d8c9e36b2049c1ab1b1a06ac049409588021daa049c09309ae1172049c093012a0f1c6cb8c0b0412349a049c08d0b0e024c12484ea812702342c385530b5a025440685590b1e1b5434087bf07c6024c0b4827306ba14aa049c13d110e34aa046c08d0126001a2adc64f199514d61828534820f16cc083453f803e156a01ec01700790a1e0088286862f107418b438d913a0e32213c0150af90cbe2c5832e88371074213433388360cca161c53f0585188e006889e8c4316b4467455d86b2157230fc00d0bc11876064856a8c33156460444e58c9e313a16fc4e50c31082616f820889cb194427246199bea193c6e446138ca2300204ac0c909ea135404a460f85c20822145cb490c9a2d1a12ec3b507810836059828b06b20d8404b820d04b900f608b803c86271fec189436d87fe0db2306cdcb0056376a2e8c2130ba110ce3278bd4838f009c21d8433038d182e0278ede8c131a043df8403087e1f543c1416d82da067a302c22f003e14a413881d88c07) (ReplayFast.packedGroup 6 0x23418840a780a20a5c5e082ad0022032a028c02b064a049c09180c31d7e0a5c05380a90b520ab4056828d045e10f4267805102fa056429f412380560c9401380a70186048a093c0a700aa05a405fcedf031213640938157017d049e0c485a309b213c43f4409b82c6030c04d40ad855a02a41d283ee814f030c0a880c305120a5c15686510c0a00445f54055814e029402a8e0080af04b46ff405580aa00ac05380ad0186051c2d885ad1c1a16940158023052e2d147138e1f041600340dd82310eaa38b402b81270621015e1db805702a6117c18941478056029c70680a70186066c1888b45001a051c0938e2d101a389a093c40111121e7c3d08eb90f72049c3c083ea833702b4061828880ab029c056802b014a06cc3058055033636e46fb8e031a7a2edc6fc82d901ae14346fe857b0b6220346ff419b815a06cc30580a7014a07640b48bc1070a0c42053c0a5014e0af20a7c02b0ca2066c19240a7829e029c0158325018619440cdc0a91d260d1c5b5414f80560c94056860b0366053a053c387015a030c75f819b014e06c42df85d9052e0fbc32880a9054a3a920d8c0ad0366066e0158325029f030c01381238ca216a40468bea814f029c056c14f0b5a00ac15080c3014a02b470082ad0336048c6dd8e07061e06c459d419b829e10a42d885ad018600ac0ea819b04420ba42828297045e082c7038b3b1c120744702419b80560dac091c293052d02b605280ad00560a840cd82bc815b05cc156814f085216b401580c3014a0c9415e802b05420c440918297011a02b432882ec870f029415e4175801a14c20a7c14f014a380405282bd029f0e340a7802b054205d414b8387061e2cec60f81b11c0d0e1e14b8175071a0ab40618293845e082e70f820b168905d61c6802b1c1a0ab414b838d029e00ac15083ef070e38b40ba844502261d7c3d6825b05262d221c3c02b05420e342df83870bb20c421c6c14f00560a840cdc297055a0fbc328822f16d60034229414f82e6053c0cd802b0622383401582a118520e1e061843d06c22d120cdc297055a0294328819b0c090e1620182a886c300342e6414f8186053a19fc58b0ac613e2011c027004633c2110c36306c209f4110833e87070edc59a42e982fa0144174870286df09f41d34225844a02242ea864108f50db60048b4e86d736ec7038bb9183e0464704436780563832105c027001a082c265435f876a21821aec02b0022100c18182a91a0d0d1e146834686b7009c089843b11990d66013853302250d1e013800d04160c7219ecb75187630e417ec40f077d09a6008840307060bf43df82688247100420181228677004446e4153801a054a062c01901890cd600880da865f16cc013843b02261eb4765839d0a121f7218cc01916a90a5e14b8dc4862316a470b42a1803e0c42131c0270b66044c21d87ad1d960fa41b6839c83a7074c45582a104c6058218bc2dd08290c4601385fa86170a04179c1ef07720bcc29c42ed95fe07bc5ed41438056050a166c02b0c050b2e3648534855f00ac1ef403f801200fa01ec00b00790076012801c8553031c258426d88fe09b2107c215041d06fe0df83ec854702c4783852280e700ac03942698a0a0f9a105c755037506fe3db870b011d00ee063803a83771e943d781be80e713dc03941978d021e9403e81bb076a166c3834073832e13b4039841d04d212241e141bd8192053a0cbc4ed00e6107410582690a8217fc18b8363071903060608110828716ac0cb4131888a10f473e409b8262026a079c5b70286148a05dc0bb037a03ca14ec6511ba50a5e3288df2850b006c581427396c60edc725426180560c92051c51d0852032425f859f06ce033201fc015014600fa127c02b1ba9007600e80171611092e28e8114819f00ac06783de8217042c144423988761bfa10bc4010641082e20d82170a0d054e00d84fc8217090c44b854508be176423181530c0e042a104cef3057507f6207832082b3063c0ac41dd802e045c438877483b70ed41db8b568133015c04f809909020fda0e8c72b08021e843dc83ea8313031c0c44111818e04420dfc3b50ae906ce0638288832f03241ee84a9032e126428d83df035f109427d419789a6065c166414780360edc0a3414d876e045624c814d092d00ee26c803b0312170c08a414d896e05320cbc3cf00f5062626c849882230a7426c8110830710540048ef282bb003c0ae417984623aaa0aecef30161056e22284b2825b009c1dc812c8263122425583f4825b07f41ce411f896e006c1dc87068233103c1178215068206cc2dd85de81e309c429440df803a10b42fb80030f7e1d94380808a80ef001405982250112093c03b842b0622037c0c4402b805605a42b580c309aa0eac1ad85ef097603c40ed867f0b9e1292078c02b02d213541d5835b0976136c0ed84ff00dd0376008800f192501be247806f0cb9035e28682e10925024e105831c811b004430440858426035a041c01108c901863288ea080bb1f24217402b8056017406383e280bb00ac041851500ba00ac0c184dd02d2135402e8083035e0bb40c18061049600ac0428c0917f630b4608802302f20b84118875f136228dc75781dc810b00ac03086130ca20daa030c05d0056047c0ae835c8057017408f802b00c2135c0418cd880c301740c180610496)))) (q (q (ReplayFast.packedGroup 6 0x109402d826706e60b0c2b4878480af16341ee812d095202da00cc02b00ba007c00c807d0b6616c42d680dd00ae033c01581270d02024c3d28e651cc61cac71d41278b8a002c65540938c9e01f401581270bce024a093ce5502ae3922067c5b10b6601f400f8b65169e17142f340578b6216cc00f8441019e00ac70685ad0b6600ac0e1807d0b4a19bc34085670e0e3ae475786c30f4a12dc24a849b06fe015c1b840cf80fa00ac5a08b3b06ca2ce200cc05d0032033c01b80890582075400f81cb040e08940d3802b0ca20af415883250c3e3a92067c03703d6069c0158b45029e01440e38e0c8033017400f815300320cac067802b02b1033e015865102d20ac409f8e930286002c1f7860505b60ab404283a30151006600f8c9f003200ac5a28e2700a2085c706401982a6017400f81d502d22d1470f85bf0032002c0d785db019e134c35d80cb0ce619ac1568281057e0e8c3fb829f03d60d5c0934153803e054c1958c9e82b30c9432882bd0562085c74f41538056054c19281690562002c0ab415386ce054c0b48b4502af07bc01388dd0fee1ebc3fe830a82a7002c5a2405d80ba0a5a0a3c80d1c290176188802b00ba16c40a3803302a601440a7840306b238320a9c15304c638320a9c5b1029f2034716414780662f0202ec297028e00ac0198e0d004e007c5e083111c4e053c15680d907de035c02e8ca2829f10f42704147803e00cc5e0800f193d04fe0138318827722a416241378d221052042c7750cde1f4c36886c1010904d600781f28013003c0048b18825b0cfc25a40b7816e0e2c1b94107848a119c35f863281bb3afc15040b981ba2dfc0098bb6806700ac14b8651003e00cc03e85b30b5a0d4c0288beb1cde3a4c19d8027037500ce3288107017219440198107820e003c5f54107803e334a019c65117d618140198651003e0c9401381070dbe1b1409a880d025904d606c8c4c825b3a7c74183ef085e334a019c651003e00cc1a980b9825a1da430280270ca202e462480d903660cb468e82090e7204fa096c6050ca230dc3b481b31cd60c0c68440338ca2007c1a980390c0a194409b813b00662f5c46e87a50ca2007c0968bcf17b604d45f04033828e181417880270dbe1b1400f80d90ca2193c6bb8ea11d0a10bc01941478072009c778876501721814328801f025a051c0a780d91861053e16c84151c9d051e013814701920364046833c828f009c46e87a5028e39dc1808e7a828f100c15483bf1a2e048c2928d668277194409d80d9186d04ee328801f17a6194472f830f1966399c10884150e3e10ba09bc6050ca204dc09d80b9101a312209dc1370c0a30d209bc0d9027602e409b880d17c504de05c8137101a394209bc0b901b21944013801f101a163c36a8d711cfe333c16d816708a609a40468137045210d4002874c82772f44327801f028e3534652880d02ce38e411882a502760b3468085050efd051e2c08e5d101a0d74734413588021282099c537025b055411383c8824f09fc45540ab80b202aa091ce8f101a3a2a01cc039168a00e415840ab815602fe06480f0807300e405f811b8b66014205fc297017e007c0a580191de2044c7168bc100323bc43b280030e021a0440387bf0b4e20342ec83111c4e08540c1840501621bfc387806907d608b42a786910a4e0be409986f8817f00ac14b8651003e02fc0828ea5017239ba083c6511d4a39bc19785a8820b002c0048b8e817f1da43088651003239bc2d48cd317d62bd440685d300163a7c34080030ea6201410a818302ba1efc380827105aa0b3c115831d017d03c619980590a3a074c113818d020e058205fc0bf050607b477140bf880a1bfc03484370b0617b436487db01f902ae2eb841d0235024e0cb8e64807302fc05585ad0b62169400f85c501e200ac14b83750386389c0b48e1f1782085401c834103de103c14385df1c5a08a431180930c6e0ab43cf82810c623ae436182f3086a117c3b58e0481e302ac00c85ad00fa157c328814f0b4616645f5849b02c900e61188019007102ae05580c584c20d9a01cc21506820f5c01c8420815702ac05f40b9804e3bc43a980b8817f0ac45a240b9846203c40bc40ab803e171405f80ab06ea03140828bc5177602e45df880d177a1e8c19041058ca22f5c30f832117ce10044068be081570edc01380c5020a1da40918bbf06d202aa082c0270ca21da40918be7020a2e82062cbb50ca22eba05fc01f0b8a0a5c05f812706ea0c84201840f0a2e20340628e14824f193c32883b7004e0cec0ba870706421e942aa84030812103c206837f1cf62bc457784e3101a0c2426140bf824e0edc013833b02ea1c1c19087a5086a12dc1ff840f06fe126c24a800507f2031405f41278ca20edc013833b02ea1c1c19087a5086a12dc1ff840f06fe126c24a800507f203142eb85d91d35048e064824a817f175c2ec8e24814f0ed41c14055843602fa00fc0a5003e014615e8e00803f00ac028801f0b6216b47138e1f1c1a05a42d280c3004e0ed417e8bc11d7e0ab41e883d5062238b4029809a803f014402a80c30056029c75f836f024605a41568311017e383414b822f003e10f409383ef026a212467f81910b420d3438583770f6e0fa2093c2e90a0a06fc24580a10ba1048e1a280a780a200ac70680510186009c05382891782) (q (ReplayFast.packedGroup 6 0x98405481f30eca17d420c80c30b6605ac18880bf066d030e05482610bea026c0ea80df0c2202ec061829681bf0984054802501be030474b40df8152098401286df0f72026c0ea82391bde030e01286df0f72000c38081f3100a1d9418b8215080a037c20a80b108321bfc387806707d60b5421c852704a2030a066c1ab0135030e11d85110db61dda05dc6511d3d01ce04d82610b621774054802500f204043288b631cee187c091405384c2014c05480250bea00f42d440538152098401281f3100a17d404d829700a616b432880630fd63a7a031c215081e0d3c2f583af00e5014e2fa829700a60984054802500f207cc3b287ed00c62d7418b8b6280c70984054802500061e742db83b700f21b7c175837f0642126c03785050a3a0c1c6b080630fa5014e13080a9004a01e404d81f9010e014c0de82db05ba359a03cc6810185014e38885288053014c014841f068a0ccc02f80bb090a11e403c80cc81f716f404d4037804208dc16384450cde14ac40880370c3503d627981b3007503c609e8d8881db0b1c00f40d781ae34f2071c247194d03863288e4e81af380c6fe80d7176d0186327806081bb030472940db808e0ab205bc43d016d00fe38c8509007d02ce05984d30991033e10c806e8173008405c4005800a053200fc005003d032e00281148193001409640c7800a0d82061c005037503060028566817300142f340b7800a14f205ac00502a102ce00284b4815b00141ee40a1800a064a04cc00501d9025e0028288811b00140c24085800a0a4203ec005092901be002849680bb001424c4047800a3afa003c005000d01060028593092e12642558218807b001404640298852017200ec01107ad005e037863c801700ac09040058032005c056857901720bfc05a8005035601f40808b5e800b001416d81ab00820094014800b016e02143288272800b06ac02080250186032407b807d0166193c59a8de7022e002c06081eb018e001411480f50486378c2c7801d007a3be41d780a7086a0e4c21d81031b9a37640c78389008e026201ec041004a07cc25e880f096e0b4a002c1e9018207ac005804101ee001404b80a101c200f2063c0c103d6002c020811703563054213819101c60e4c14a81dc816b02d403e8101056102d602083b90169030603e81ce817302b4061832a816f002c020807d062a1ce400e40ad802e15e46e280c3015a09240618c9f015a06ac0208025005602dc0e183b9010a388c170840a816f010405ac07d06f20072056c0b31689005e1b380170056050200bc579049e00ac0d580b3016a398c0158b5305b600ac0208017001602b40428e3a816b03240158d56816701f408040ad8026010403e8017080e1ce410440ab838a079c19c81e48083031c020409588760252040c4ef0fb9016e00c8cde808302a42094015802a016a00ec0170082002c07040158102008400e8015163d028e1b68bca813700642bc409389d23b3417d407783f215dc39b40738c6e1882038c5f1020100ee164803b0202030202ec51d00b203242e480fb014603c202dc01d050a2ff202bc0c109e5013611b844502be155c3b9876301fe15ca021c5b1020100e60928300806705dc251402780a6176404d40238ca20ff200fc43d0f5e1efc28c83a0801f003c3e64019852e00ac02b804d003e00640218149006600e402d80b90b62032c0138bb91c16307c19a81b30045009e2d88027029e0cd45e0405b829204cc03940578032010c0a4803900ae14dc028405780e60142026c4cd0087010c03e8019009a0544019404d808601f400c8151008601f400c8289023616b45e082ad1c4e046470f4043809a010c00f832a809b010c00f8c9e8087010c130804d0086006401380130ca21da406d8ea4809b010c13080430066013400c4047808e3b9a026c053003e194415e87691d3e107c77383330822028c7528047075e015c15683d51d25010e0158e0d0032010c01380130ed2036c71640438086014400c802b003e3b9c0958411075e011c0268e0c80af06bc0ce80ba809b009c71682ad08ae044a023c4a901460ccc20f838f019a0d2c05a83d8808701440158019003e02ac5e08e271c6a38346a4800f042a009c13c401980320a5a01bc1a303010066188805d003200dc02185b10b660132021c07d1d7e16c42d9802b003e010c6fb8c951c12307c00981090905010e01385ad0b6216cc03e801f185210f429e8e010026326c1e88c98806f006402e8037008e007c11980770056010c028832b07de0ab400981de808f017400c8037008e0136328802b003e01440b4832506563a7c2008027002618143bc85e705520a9c1d782f4808f1944026858d0056007c0ea8169064a0cbc7528057000a03240638093015a1bb4023403780320174038803700b501de03b8ebe806f00dc102802b00a2053c70f8e0d076a0d6a02dc071005638340288e27080205a400f802701660ab475f80d9018e0ca402d83af105210d413282770be502ce20083d1045e10f470f85e30ecd01c6026802b01663832026c04d02aa06740638070816705a41978e2d034e163400f81d500ae001406480c707de024c2bf86ed008e0ab4117843d0b42096c67f4047816617a41068047084a09b4101817b06e6041c14f826a8127031c06480050b1a007c3d787bf0e120ab405985e9008e) (ReplayFast.packedGroup 6 0x7407982a30a46200440288070d9e129c37481250dda1e54180837d082a09441d983b105ee0c7c01980d301a204d41738ef111ba02bc1ca83970e261c5c198820103c2167439387ef0bca068411d81f100de141401686170d8e1a5c1aa86b905ca1acc1388677056d00b636686150d0a1ae200ec52f042a103c008803b021e03f424e883d0642080400e837d050e0d3c3d080210d8a095c3ca401d81fa20f40bf8201106a1b5c0f0840f0642085400883b1076a0b2c016801d0f2a1b1437487010dbe1d9440287b5004200941ca8397082a17ac37f831f006a144c0d086150d0d00b610a802d0eca1d741738f0504ae17aa016c2150162094401680af1de21d5c40288bb0bd500ee10a840f0022010c3ca803b0bd6201c376813680871ba43b2813680770c14364852f036e103c008825908ea00ec2db837d07661a4420a875f0eca1d8437684a7006604d436f82e7072a0e5c05782ab0e260804347868903c21ae430d8561046a0682019c52f006500ee3d08761026d00e610a840f00220e042a587a10f4a1b143b086cf0f2a01a420a852304b211d434880fd107a08041638321015d003e0088043008a012c10a840f03fa003c1c0854b0f421e9436286cf0f2a01a4291825908ea03f4163803b1079003e0228039009607f420782150086004424d806f00fa141425b800f06820fec1be828704a61e7c3d08eb90d8a1b3c1cf83990f2a148c010846f015e152407e400f83fa103c10a801107660ec41da8057100e208429185eb097214b402d87050dd21b4436a87650162105412982d705a2067c3508167001e20d441d8129027206d4010802503c21fbc17181a500c6198408e806d01a9018e09780f901a9016e772816d00d1015e10a86f10dda1e547728069016209440b784a3058e01d43e8404b8096014e00b8e268097193c01cc04b00a6008c02180171d42103c01c832116d900e60228043002e012c02980231d42085471b808705763a5401c876480a7012c00480450086004400b8cff1c5600940eb8079100a018c711404d802e3622025c019008636d2022cdc50032010c00480451b69010e008804b05c2010c10a840f082a1d7c3b2875d0e161ba40928f0500ca019c0348ee5060216dc1be8381097217ac239852f0766096425187d10f9e1f2c0c5817f0d56095c1ed84430332008411b80908087010c00b8651003236240118194809719446e2404580460b7a021c2970012005c170804319ee016c20a8765024a0c042db8cf5010e2c72021c0190022005c012827900f2084c10a8e1d061a362201ec0851e0100ee10080ae802f031401e8017001205a4011c023007500f600b80318ca200646da4017813600ac2d88017006213343f6814702022d0c00d80c70686011c01e8bbe8063010c00b81b900620a2c3f68057167a0ad40604031802e06e42d885e10b4e175c188401780a2026c06285af01f605a405684ad0952127c06483730846017c1d7816b0222002415a880d02e2088c10f80eb002e12dc0d3814b0e0d00a600c80090af2008e06c80f4803f06ac2bc4009813606ac04d8169001200ac00f8031004600a4052804b037207e403b87f103ce0ae4055827d05360114177404b803e008c04d82610012011c0b48031005205cc15680a5015237346a782db064e391c0138e3f087a13047254029809616cc2de80ad0192169c01484a90aba0abc11f8425039604ec029404b816a00ac02681f9046601dc15c80c90142010602585930a3e0102026c1b901c5008e0048169009a026c01180a50aba00c403f827b04fa07fc039407f814a01dc039c1b900a1008e01880230b660d240284023809a05a404d80090aba032401881010b4e08fc0e58023015a04ec25482af084a014e02f848500a616d422780ea80a70dec336404d813605a400480470056014c2d9804d03f201dc3f881e7057202ac12680eb04fe011612f804500920214072807e809b026c13080530b6600c400f8009008e02a401281b90099014e018801f0136098400480470152009408081b9005201361568e511c9a2d3c22283b90ada0f02014c5a7008e00a42ed4031813609840048047009a00c42de802901da0c42018c05104c202a40128031009a03b403c8e72809b036c0044031816a002200fc0a904c200940048149008e069c15685b1101a007c026831b00e6390472284511b95007e04d80430012069c0dc829d0152026c1308009008e0ab40d380430b62203404482750372028c0188149004a19447228e53087a007c11b857f011d013604d82610012022413a85b1101a010c02382ad034e02a401280530372028c1dc82731b9a013472340a3804a2d445988b4d009b0b740264053813609840218009008e0ab40d381490152009405f80b703b50026029809b001216f42fa801100a1002605180530b6605ac0048651020a2bfa051c053013606e405140538176014c0b4809b04c216c40548025093e203406480ad095a12a41b9842302e2017c111821f075e03ac2738017802e19c2029c053017602fe3f682610152009432884cd01ba391205dc0df0bea014c06680c3017602fc0708261015207cc3b2809b0ca2374c08180ff1c95040e16c841481ff1474080805d023e2d4206fc053018602ec72140bf81c2098405481f30eca374420c8d510852390a05dc2970176))) (q (q (ReplayFast.packedGroup 5 0x3802009c017175e00746e0401180fa1fa402e400f8002005c3cb807b0c6611e426f4001819a0002006c09d013e013c05e400181360004005c02b06ce002401185808003026c006800b052e000400b81690046002402885b3019202b42d384a90bb6105c02f83af002e387c156801b1c4d003600685b3002e025c0a2400d80020034701800100521622006c001002e00343288dfc801b011c00582970002025c06c8651176e37e469e82150125002e1dd80190af2008c0048e2c800b008c0048db8800300040058005003235fa002c00100160014006800f016a3762007c047182a10042cb80b90e6a0ebc0538013096e20940fc8007191a01f4074804900d61cda005c00500020034015800b001200440118047016a08cc01782ad0c9e3a3473a8d65046e003a008c0310015003e16d85c08017000470f4005800200145ec4001802200340028001001600645d2400b801600645d5400b80160ed400d8019181a00a4257400b80322e8a000c011000a00045d7800900461802000c011076a0034002800100162efc00d800f16e2025c5dd400b800a00340088001076a0dd4004802300f206e400981f900162e2400d8323001e025c2194001876a00040108025003e008c01680330866193c04b8b7680670ed4200876b0c9e10ec5f2402d804200045df8b71012e02545dd401f80122e42008c3b5001a011c1568597016a00446ee401b846e11b2008c021076a165c0988e7d046e0972007c40106bd003600c8017001a38746d28009004606a2006c005002e0ed40068011176237046f48047001e056c60b4011800a003400b8011177a38940238c25046e04343d587610a42155c22586971c55004600280170012008c0078011008e14ea008c00901ee005c32782f1006e3a62007c00900460dd400b81b9002607e4005855a801b0ed400c80171b122ea46d48009074630340ad800d002603c4596805519010016016801f003a003c00880171c3a3514712803300b214740388b4100360012019c01106ea145c0408e12805b006400f801d0099007e328802d0012007400780170066007c2d181890936141428e80831cf500ce00b80191a5100b60048023003f007400b8060803b103c0078011003a00b424d83810f421ee469c80331be619346f88189003d00ce282851d087e3772016c01d1be619346f885a3003f00246e2401d881e003c0088215007200741fd806907620ed43748765100a02c420a85230bd60be42968253003e0f6c40981290d221a8200fc52d0eca02c420a831f05f2126c10a8ee1041e1a8441a872705ca002400f85a304dd007601c849b081e003c00881b70a5e) (ReplayFast.packedGroup 4 0xc14c829b007a026439982ee800705a40008023000a039c001800903f607dc0fa855d05de00f404c400982d2008c0048001000a039c00180a501de009c01580150166002c0f18241047a172c2d683bd0a3e006c03781b90565000e0b4800100460014004800d0aba002c059802b002a079c0fb81f50bf2087444680131e3e11041de80030f3a007400d837f016a126c28f806e802f0014224801700b900760028595030e023412a4017800a11240674013800207241bd85a680230a642da8350801b16b40fd85c70949002e11980058026036400980010e3a07ec0b4810b0192001425b8010800b0004009824300161fc438e81690046042c0fd80c903d206b4004801d00560ef40ec82b5000a147c2ca800d086a0e6a002c0010026090c00587f102d2008c004801702161c740fd801d000a007c01583bd03b20ad4065401f81ae37e200ec01300021c740fd81690216032412188970b6602b406c87e900ba003e334800e8027007c02881690046002400b8e27001605a40118009003a2f02002c169004600240098004803f008400f8296804305a4011800900a5007e0b485b302d6007c0f58023001216f40a58bc1005605a40118015000216cc3b4800900061b7c38087610f720ab410a803f01162cf200fc017088e089c455401b8012)) (q (ReplayFast.packedGroup 2 0x4004800d03ea0a3c2fc80b5000e007428f801700ba01bc2d9800e801b00240008169000a000c2da830d0192004422381cd06c6007400b81c0801305a401180030532000405080050b6a0c34064800b005616f40fc80b5008100060b4800305320a6c0028001001201dc13e81fe801305a400280010046) (ReplayFast.packedGroup 0 0x642bc8005008e002c0b4800500060a6c2da830d0192))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26073 : (runProg 6 (evenMask 217) (s26073,get4 s26073 0) p26073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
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
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h58 h66 h67 h82 h85 h89 h105 h115 h122 h125
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s26073 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1028 82),Z5347,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1930,(R Z7067 u125 125),Z1930,Z1930⟩,⟨Z2778,(R (R (R Z7694 u58 58) u89 89) u122 122),Z2778,Z2778⟩⟩,⟨⟨Z300,Z4931,Z300,Z300⟩,⟨Z1360,(R Z6026 u125 125),Z1360,Z1360⟩,⟨(R u112 Z2071 112),Z7222,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3099 u122 122),(R (R Z7815 u58 58) u122 122),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R Z533 u9 9),Z5014,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1533 32),Z6731,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2286 112),Z7353,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3372⟩,⟨⟨Z706,Z5152,Z706,Z706⟩,⟨(R (R Z1737 u33 33) u50 50),Z6907,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2462 48),(R (R (R Z7575 u58 58) u85 85) u122 122),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3857,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u82 Z1138 82),Z5380,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1960,(R Z7120 u89 89),Z1960,Z1960⟩,⟨Z2822,(R Z7721 u89 89),Z2822,Z2822⟩⟩,⟨⟨Z353,Z4947,Z353,Z353⟩,⟨(R Z1409 u89 89),(R Z6098 u125 125),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R Z2158 u41 41),(R Z7246 u89 89),(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨(R Z3181 u58 58),(R Z7848 u125 125),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z593,Z5036,Z593,Z593⟩,⟨(R u32 Z1575 32),Z6775,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2348,(R (R (R Z7396 u58 58) u122 122) u125 125),Z2348,Z2348⟩,Z3422⟩,⟨⟨Z745,Z5198,Z745,Z745⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6945 u125 125),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2485 112),Z7610,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3635⟩⟩,⟨⟨⟨Z165,Z3879,Z165,Z165⟩,⟨Z1192,Z5573,Z1192,Z1192⟩,⟨Z1993,Z7159,Z1993,Z1993⟩,⟨Z2867,Z7744,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z437 65),Z4974,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1450 96),Z6228,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2210 u41 41),(R (R Z7280 u58 58) u122 122),(R Z2210 u41 41),(R Z2210 u41 41)⟩,(R Z3260 u125 125)⟩,⟨⟨Z646,Z5069,Z646,Z646⟩,⟨(R u96 Z1607 96),(R Z6834 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2386 112),(R Z7436 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3456⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5260,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1844,(R (R (R Z6989 u58 58) u89 89) u122 122),Z1844,Z1844⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7638 u85 85) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3672⟩⟩,⟨⟨⟨Z263,Z4908,Z263,Z263⟩,⟨(R u96 Z1236 96),Z5720,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2020,(R Z7190 u85 85),Z2020,Z2020⟩,⟨(R Z3024 u51 51),Z7783,(R Z3024 u51 51),(R Z3024 u51 51)⟩⟩,⟨⟨Z492,Z4995,Z492,Z492⟩,⟨Z1486,(R (R (R Z6482 u58 58) u85 85) u122 122),Z1486,Z1486⟩,⟨Z2242,Z7328,Z2242,Z2242⟩,Z3322⟩,⟨⟨Z669,Z5110,Z669,Z669⟩,⟨(R u96 Z1648 96),Z6872,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2427,Z7474,Z2427,Z2427⟩,Z3521⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5287,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1870,(R Z7030 u125 125),Z1870,Z1870⟩,⟨Z2749,(R (R Z7666 u85 85) u125 125),Z2749,Z2749⟩,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3820,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,Z5357,Z1044,Z1044⟩,⟨Z1937,(R Z7096 u89 89),Z1937,Z1937⟩,⟨Z2783,(R Z7700 u89 89),Z2783,Z2783⟩⟩,⟨⟨Z309,Z4935,Z309,Z309⟩,⟨Z1370,Z6042,Z1370,Z1370⟩,⟨(R u105 Z2110 105),(R Z7228 u85 85),(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R u57 Z3106 57),Z7835,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z542,Z5018,Z542,Z542⟩,⟨(R u96 Z1547 96),Z6739,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2310,(R Z7369 u125 125),Z2310,Z2310⟩,Z3380⟩,⟨⟨Z720,Z5167,Z720,Z720⟩,⟨(R (R Z1760 u66 66) u97 97),Z6913,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2472 112),(R Z7583 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3589⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨Z1148,Z5403,Z1148,Z1148⟩,⟨Z1969,(R (R (R Z7125 u58 58) u89 89) u122 122),Z1969,Z1969⟩,⟨Z2829,(R Z7725 u89 89),Z2829,Z2829⟩⟩,⟨⟨Z372,Z4951,Z372,Z372⟩,⟨(R u32 Z1418 32),Z6176,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 Z2164 105),Z7252,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R (R Z3207 u122 122) u125 125),(R (R (R Z7852 u58 58) u122 122) u125 125),(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨Z616,Z5055,Z616,Z616⟩,⟨(R u32 Z1579 32),Z6789,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2352 48),Z7418,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3433⟩,⟨⟨Z771,Z5205,Z771,Z771⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6966,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2549 113),Z7623,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3885,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1196 u85 85),Z5610,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1999,(R Z7169 u125 125),Z1999,Z1999⟩,⟨Z2891,(R (R Z7756 u58 58) u122 122),Z2891,Z2891⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4978,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨(R u96 Z1457 96),(R Z6290 u125 125),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 Z2218 105),(R (R Z7284 u58 58) u122 122),(R u105 Z2218 105),(R u105 Z2218 105)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z651,Z5074,Z651,Z651⟩,⟨(R u32 Z1628 32),(R (R Z6838 u89 89) u125 125),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2390 112),(R (R (R Z7441 u58 58) u89 89) u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3467⟩,⟨⟨(R u82 Z924 82),Z5264,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1852,Z6993,Z1852,Z1852⟩,⟨Z2671,(R (R (R Z7642 u85 85) u89 89) u125 125),Z2671,Z2671⟩,Z3684⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4913,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u96 Z1244 96),Z5744,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2025,Z7194,Z2025,Z2025⟩,⟨Z3044,(R (R Z7791 u58 58) u122 122),Z3044,Z3044⟩⟩,⟨⟨Z501,Z5000,Z501,Z501⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z6524 u58 58) u89 89) u122 122),(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨(R u48 Z2254 48),(R (R Z7332 u85 85) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3326⟩,⟨⟨Z677,Z5128,Z677,Z677⟩,⟨(R u96 Z1652 96),(R (R Z6881 u58 58) u122 122),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2431 112),(R (R Z7480 u58 58) u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3527⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5304,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7034 u58 58) u122 122),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7678 u85 85),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3825,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5363,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1946,(R (R Z7107 u85 85) u89 89),Z1946,Z1946⟩,⟨Z2787,(R Z7706 u89 89),Z2787,Z2787⟩⟩,⟨⟨(R Z326 u5 5),Z4939,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1377,(R Z6056 u85 85),Z1377,Z1377⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R Z7237 u85 85) u125 125),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R u57 Z3112 57),(R (R Z7840 u58 58) u122 122),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z562 u67 67),Z5024,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1557 96),(R Z6752 u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2318 u41 41),Z7384,(R Z2318 u41 41),(R Z2318 u41 41)⟩,Z3390⟩,⟨⟨Z735,Z5184,Z735,Z735⟩,⟨Z1765,(R Z6921 u89 89),Z1765,Z1765⟩,⟨(R u112 Z2476 112),(R (R Z7587 u89 89) u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3615⟩⟩,⟨⟨⟨Z153,Z3866,Z153,Z153⟩,⟨Z1161,Z5454,Z1161,Z1161⟩,⟨Z1974,(R Z7136 u125 125),Z1974,Z1974⟩,⟨(R Z2836 u115 115),(R (R Z7729 u89 89) u125 125),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z379,Z4966,Z379,Z379⟩,⟨(R u32 Z1430 32),(R Z6191 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2171 105),(R (R Z7262 u58 58) u122 122),(R u105 Z2171 105),(R u105 Z2171 105)⟩,Z3222⟩,⟨⟨Z622,Z5061,Z622,Z622⟩,⟨(R u96 Z1599 96),(R Z6819 u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2362 48),(R Z7424 u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3443⟩,⟨⟨Z775,Z5224,Z775,Z775⟩,⟨Z1819,(R Z6977 u85 85),Z1819,Z1819⟩,⟨(R u113 (R u82 Z2555 82) 113),(R Z7629 u125 125),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4763,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1209 32),Z5665,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2007,Z7173,Z2007,Z2007⟩,⟨(R u57 (R u49 Z2911 49) 57),(R (R Z7763 u58 58) u122 122),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z472,Z4983,Z472,Z472⟩,⟨Z1474,(R (R Z6338 u58 58) u122 122),Z1474,Z1474⟩,⟨(R u105 Z2226 105),(R (R Z7290 u58 58) u122 122),(R u105 Z2226 105),(R u105 Z2226 105)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z656,Z5083,Z656,Z656⟩,⟨(R u32 Z1635 32),(R Z6847 u125 125),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2404 48),(R (R Z7450 u58 58) u122 122),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3503⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z5268,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1857,(R (R Z7006 u58 58) u122 122),Z1857,Z1857⟩,⟨(R Z2677 u115 115),(R (R (R Z7649 u58 58) u85 85) u122 122),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3715⟩⟩,⟨⟨⟨Z283,Z4923,Z283,Z283⟩,⟨(R u57 Z1267 57),Z5787,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u48 Z2045 48),(R (R Z7199 u58 58) u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3049 u115 115) u121 121),Z7804,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R Z509 u66 66),Z5004,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1519,(R Z6627 u125 125),Z1519,Z1519⟩,⟨(R u112 Z2269 112),(R Z7344 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3333⟩,⟨⟨Z681,Z5140,Z681,Z681⟩,⟨(R u96 Z1656 96),(R Z6890 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2435 112),(R Z7485 u125 125),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3533⟩,⟨⟨(R Z1012 u18 18),Z5319,(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨Z1900,Z7043,Z1900,Z1900⟩,⟨Z2764,(R (R (R Z7685 u58 58) u85 85) u122 122),Z2764,Z2764⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3831,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1119,Z5368,Z1119,Z1119⟩,⟨Z1954,(R (R (R Z7115 u58 58) u85 85) u122 122),Z1954,Z1954⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7710 u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z348 u67 67),Z4943,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1395,Z6062,Z1395,Z1395⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),(R Z7242 u89 89),(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨Z3121,Z7844,Z3121,Z3121⟩⟩,⟨⟨Z586,Z5032,Z586,Z586⟩,⟨(R u96 Z1561 96),(R (R Z6761 u58 58) u122 122),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u105 Z2332 105),(R (R Z7389 u58 58) u122 122),(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3395⟩,⟨⟨Z739,Z5194,Z739,Z739⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6934 u85 85),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2480 112),(R (R Z7602 u58 58) u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3619⟩⟩,⟨⟨⟨Z160,Z3875,Z160,Z160⟩,⟨Z1167,Z5537,Z1167,Z1167⟩,⟨Z1988,Z7146,Z1988,Z1988⟩,⟨Z2841,Z7737,Z2841,Z2841⟩⟩,⟨⟨Z403,Z4970,Z403,Z403⟩,⟨(R u96 Z1440 96),Z6202,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2198,(R (R Z7269 u58 58) u122 122),Z2198,Z2198⟩,Z3236⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5065,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),(R Z6829 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2376 112),(R (R (R Z7431 u58 58) u85 85) u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3451⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5247,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1828,(R Z6983 u89 89),Z1828,Z1828⟩,⟨Z2646,(R (R Z7633 u85 85) u89 89),Z2646,Z2646⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4863,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1221 32),Z5710,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2016,Z7182,Z2016,Z2016⟩,⟨Z3005,(R Z7768 u125 125),Z3005,Z3005⟩⟩,⟨⟨Z486,Z4991,Z486,Z486⟩,⟨Z1482,(R (R Z6451 u85 85) u89 89),Z1482,Z1482⟩,⟨(R u105 Z2231 105),(R (R Z7304 u58 58) u122 122),(R u105 Z2231 105),(R u105 Z2231 105)⟩,Z3318⟩,⟨⟨Z665,Z5100,Z665,Z665⟩,⟨(R u96 Z1644 96),(R (R Z6860 u58 58) u122 122),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2408 48),(R Z7460 u125 125),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3514⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5272,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1865,(R (R Z7024 u58 58) u122 122),Z1865,Z1865⟩,⟨(R u113 Z2719 113),(R Z7661 u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3733⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4927,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R Z1333 u18 18) u58 58),Z5966,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨(R u112 Z2061 112),(R Z7216 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3075 u58 58),(R (R Z7809 u58 58) u122 122),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z518,Z5010,Z518,Z518⟩,⟨(R u32 Z1523 32),(R (R (R Z6708 u58 58) u122 122) u125 125),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2279 112),(R Z7349 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3341⟩,⟨⟨Z695,Z5144,Z695,Z695⟩,⟨Z1730,Z6902,Z1730,Z1730⟩,⟨(R u48 Z2456 48),(R (R Z7567 u85 85) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3555⟩,⟨⟨(R u82 Z1018 82),Z5342,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z1920 u97 97),(R Z7052 u125 125),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2774,(R Z7689 u89 89),Z2774,Z2774⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3813,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u82 Z1029 82),Z5353,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1931,(R Z7071 u89 89),Z1931,Z1931⟩,⟨Z2780,(R (R Z7696 u89 89) u125 125),Z2780,Z2780⟩⟩,⟨⟨Z305,Z4932,Z305,Z305⟩,⟨Z1362,Z6034,Z1362,Z1362⟩,⟨(R u112 Z2073 112),(R (R Z7224 u58 58) u122 122),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3101 u122 122),(R (R (R Z7816 u58 58) u122 122) u125 125),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R Z534 u9 9),Z5015,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1534 32),Z6732,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2287 112),(R (R Z7359 u58 58) u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3375⟩,⟨⟨Z714,Z5154,Z714,Z714⟩,⟨Z1749,Z6908,Z1749,Z1749⟩,⟨(R u48 Z2463 48),(R (R Z7577 u85 85) u125 125),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3858,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u82 Z1139 82),Z5390,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1962,(R Z7122 u89 89),Z1962,Z1962⟩,⟨Z2823,(R (R Z7722 u89 89) u125 125),Z2823,Z2823⟩⟩,⟨⟨Z354,Z4948,Z354,Z354⟩,⟨(R Z1410 u89 89),Z6170,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R (R Z2159 u41 41) u58 58),(R (R Z7247 u89 89) u125 125),(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨Z3182,(R (R Z7849 u58 58) u122 122),Z3182,Z3182⟩⟩,⟨⟨Z612,Z5042,Z612,Z612⟩,⟨(R u32 Z1576 32),(R (R Z6776 u58 58) u122 122),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2349 48),(R Z7397 u125 125),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3424⟩,⟨⟨Z747,Z5199,Z747,Z747⟩,⟨Z1796,(R Z6959 u85 85),Z1796,Z1796⟩,⟨(R u112 Z2487 112),(R Z7611 u125 125),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3639⟩⟩,⟨⟨⟨Z186,Z3880,Z186,Z186⟩,⟨Z1193,Z5577,Z1193,Z1193⟩,⟨Z1994,(R (R Z7160 u58 58) u122 122),Z1994,Z1994⟩,⟨Z2887,(R (R Z7745 u58 58) u122 122),Z2887,Z2887⟩⟩,⟨⟨(R u105 (R u65 Z441 65) 105),Z4975,(R u105 (R u65 Z441 65) 105),(R u105 (R u65 Z441 65) 105)⟩,⟨(R u96 Z1451 96),Z6274,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2212 u41 41),Z7281,(R Z2212 u41 41),(R Z2212 u41 41)⟩,(R Z3261 u125 125)⟩,⟨⟨Z647,Z5070,Z647,Z647⟩,⟨(R u96 Z1608 96),(R Z6835 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2387 112),(R Z7438 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3458⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5261,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1845,(R Z6990 u89 89),Z1845,Z1845⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7639 u85 85) u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3675⟩⟩,⟨⟨⟨Z267,Z4909,Z267,Z267⟩,⟨(R u96 Z1238 96),Z5727,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2021,(R Z7191 u89 89),Z2021,Z2021⟩,⟨Z3031,(R (R Z7784 u58 58) u122 122),Z3031,Z3031⟩⟩,⟨⟨Z495,Z4996,Z495,Z495⟩,⟨Z1488,(R Z6502 u89 89),Z1488,Z1488⟩,⟨(R u48 Z2243 48),(R (R Z7329 u58 58) u122 122),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3323⟩,⟨⟨Z670,Z5111,Z670,Z670⟩,⟨(R u96 Z1649 96),(R Z6873 u125 125),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2428 112),(R (R Z7476 u58 58) u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3522⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5293,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1871,(R (R Z7031 u58 58) u122 122),Z1871,Z1871⟩,⟨Z2750,(R Z7674 u85 85),Z2750,Z2750⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3821,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5358,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1941,Z7097,Z1941,Z1941⟩,⟨Z2784,(R Z7701 u89 89),Z2784,Z2784⟩⟩,⟨⟨Z310,Z4936,Z310,Z310⟩,⟨Z1372,Z6043,Z1372,Z1372⟩,⟨(R u105 Z2113 105),(R Z7230 u85 85),(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨Z3108,(R Z7836 u125 125),Z3108,Z3108⟩⟩,⟨⟨Z550,Z5019,Z550,Z550⟩,⟨(R u96 Z1548 96),Z6748,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2311,(R (R Z7374 u58 58) u122 122),Z2311,Z2311⟩,Z3384⟩,⟨⟨Z721,Z5173,Z721,Z721⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z6914 u58 58) u122 122),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2473 112),(R Z7584 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3595⟩⟩,⟨⟨⟨Z146,Z3862,Z146,Z146⟩,⟨Z1149,Z5405,Z1149,Z1149⟩,⟨Z1970,(R Z7126 u89 89),Z1970,Z1970⟩,⟨Z2833,(R (R Z7726 u89 89) u125 125),Z2833,Z2833⟩⟩,⟨⟨Z374,Z4952,Z374,Z374⟩,⟨(R u32 Z1419 32),(R Z6186 u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 Z2166 105),(R (R Z7254 u58 58) u122 122),(R u105 Z2166 105),(R u105 Z2166 105)⟩,(R Z3208 u125 125)⟩,⟨⟨Z617,Z5057,Z617,Z617⟩,⟨(R u32 Z1580 32),(R Z6807 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2359 48),Z7419,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3434⟩,⟨⟨Z772,Z5211,Z772,Z772⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6967,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2551 113),(R (R Z7624 u58 58) u122 122),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3886,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1197 u85 85),Z5611,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2002,(R (R Z7170 u58 58) u122 122),Z2002,Z2002⟩,⟨Z2892,(R Z7758 u125 125),Z2892,Z2892⟩⟩,⟨⟨Z459,Z4979,Z459,Z459⟩,⟨(R u96 Z1458 96),Z6310,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u105 Z2219 105),Z7285,(R u105 Z2219 105),(R u105 Z2219 105)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z652,Z5077,Z652,Z652⟩,⟨(R u32 Z1629 32),Z6842,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2401,(R Z7442 u89 89),Z2401,Z2401⟩,Z3498⟩,⟨⟨(R u82 Z927 82),Z5265,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1853,(R (R Z6998 u58 58) u122 122),Z1853,Z1853⟩,⟨Z2672,(R Z7644 u85 85),Z2672,Z2672⟩,Z3708⟩⟩,⟨⟨⟨Z276,Z4916,Z276,Z276⟩,⟨(R u96 Z1245 96),Z5745,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2027,Z7196,Z2027,Z2027⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7793 u125 125),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z504,Z5001,Z504,Z504⟩,⟨(R (R Z1516 u85 85) u125 125),(R Z6566 u125 125),(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R u48 Z2255 48),(R (R (R Z7340 u58 58) u85 85) u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3327⟩,⟨⟨Z678,Z5133,Z678,Z678⟩,⟨(R u96 Z1653 96),(R (R (R Z6882 u58 58) u122 122) u125 125),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2432 112),(R Z7482 u125 125),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3528⟩,⟨⟨Z989,Z5305,Z989,Z989⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z7035 u58 58) u122 122) u125 125),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R (R Z7679 u58 58) u85 85) u122 122),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3827,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,Z5365,Z1095,Z1095⟩,⟨Z1948,(R Z7108 u85 85),Z1948,Z1948⟩,⟨Z2795,(R Z7707 u89 89),Z2795,Z2795⟩⟩,⟨⟨Z330,Z4940,Z330,Z330⟩,⟨Z1379,(R Z6058 u89 89),Z1379,Z1379⟩,⟨(R u105 (R Z2131 u97 97) 105),(R Z7238 u89 89),(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨Z3115,(R (R (R Z7841 u58 58) u122 122) u125 125),Z3115,Z3115⟩⟩,⟨⟨(R Z563 u67 67),Z5029,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1558 96),(R Z6753 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2320 u41 41),(R (R Z7385 u58 58) u122 122),(R Z2320 u41 41),(R Z2320 u41 41)⟩,Z3392⟩,⟨⟨Z736,Z5185,Z736,Z736⟩,⟨Z1770,Z6928,Z1770,Z1770⟩,⟨(R u112 Z2477 112),Z7589,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3616⟩⟩,⟨⟨⟨Z154,Z3868,Z154,Z154⟩,⟨Z1162,Z5459,Z1162,Z1162⟩,⟨Z1976,Z7139,Z1976,Z1976⟩,⟨(R Z2838 u115 115),(R (R (R Z7730 u58 58) u89 89) u122 122),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z380,Z4967,Z380,Z380⟩,⟨(R u32 Z1431 32),(R Z6192 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2180,(R Z7264 u125 125),Z2180,Z2180⟩,Z3228⟩,⟨⟨Z628,Z5062,Z628,Z628⟩,⟨(R u96 Z1600 96),(R Z6821 u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2363 48),(R Z7425 u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3445⟩,⟨⟨Z777,Z5225,Z777,Z777⟩,⟨Z1820,(R Z6980 u85 85),Z1820,Z1820⟩,⟨(R u113 (R u82 Z2558 82) 113),(R (R Z7630 u58 58) u122 122),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4773,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1210 32),Z5666,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2013,Z7175,Z2013,Z2013⟩,⟨(R (R u57 (R Z2916 u41 41) 57) u58 58),(R Z7765 u125 125),(R (R u57 (R Z2916 u41 41) 57) u58 58),(R (R u57 (R Z2916 u41 41) 57) u58 58)⟩⟩,⟨⟨Z478,Z4985,Z478,Z478⟩,⟨Z1476,Z6344,Z1476,Z1476⟩,⟨(R u105 Z2227 105),(R (R (R Z7291 u58 58) u122 122) u125 125),(R u105 Z2227 105),(R u105 Z2227 105)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z657,Z5091,Z657,Z657⟩,⟨(R u32 Z1636 32),(R (R Z6853 u58 58) u122 122),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2405 48),Z7451,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3505⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z5269,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z1858,(R Z7008 u125 125),Z1858,Z1858⟩,⟨(R Z2678 u115 115),(R (R Z7651 u85 85) u125 125),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3716⟩⟩,⟨⟨⟨Z289,Z4924,Z289,Z289⟩,⟨(R (R Z1275 u9 9) u17 17),Z5875,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2048 48),Z7200,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7805 u58 58) u122 122),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R Z510 u66 66),Z5006,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1520 32),(R (R Z6678 u58 58) u122 122),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2273 112),(R Z7345 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3335⟩,⟨⟨Z692,Z5141,Z692,Z692⟩,⟨(R u96 Z1658 96),Z6891,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2436 112),(R (R Z7486 u58 58) u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3534⟩,⟨⟨(R Z1015 u18 18),Z5327,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1911,Z7045,Z1911,Z1911⟩,⟨Z2769,(R (R (R (R Z7686 u58 58) u85 85) u122 122) u125 125),Z2769,Z2769⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3832,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1121 u18 18),Z5375,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1955,(R (R Z7117 u85 85) u125 125),Z1955,Z1955⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7711 u89 89) u125 125),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z349 u67 67),Z4944,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1404,Z6064,Z1404,Z1404⟩,⟨Z2136,(R Z7243 u89 89),Z2136,Z2136⟩,⟨(R u57 Z3124 57),(R Z7845 u125 125),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z588,Z5033,Z588,Z588⟩,⟨Z1572,Z6762,Z1572,Z1572⟩,⟨(R u105 Z2334 105),Z7393,(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3397⟩,⟨⟨Z740,Z5195,Z740,Z740⟩,⟨(R Z1787 u33 33),(R Z6935 u89 89),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2481 112),Z7607,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3620⟩⟩,⟨⟨⟨Z161,Z3876,Z161,Z161⟩,⟨Z1173,Z5543,Z1173,Z1173⟩,⟨Z1989,Z7147,Z1989,Z1989⟩,⟨Z2864,(R (R Z7738 u58 58) u122 122),Z2864,Z2864⟩⟩,⟨⟨Z404,Z4971,Z404,Z404⟩,⟨(R u96 Z1444 96),Z6204,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2207,Z7270,Z2207,Z2207⟩,Z3254⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5066,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1604 96),(R Z6830 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2377 112),(R Z7432 u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3452⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5253,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1832,(R Z6984 u89 89),Z1832,Z1832⟩,⟨Z2647,(R (R Z7634 u85 85) u89 89),Z2647,Z2647⟩,Z3666⟩⟩,⟨⟨⟨Z247,Z4904,Z247,Z247⟩,⟨(R u96 Z1229 96),Z5711,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2017,(R (R Z7185 u58 58) u122 122),Z2017,Z2017⟩,⟨Z3006,Z7770,Z3006,Z3006⟩⟩,⟨⟨Z488,Z4992,Z488,Z488⟩,⟨Z1483,(R (R Z6452 u85 85) u89 89),Z1483,Z1483⟩,⟨Z2232,Z7305,Z2232,Z2232⟩,Z3319⟩,⟨⟨Z666,Z5103,Z666,Z666⟩,⟨(R u96 Z1645 96),(R Z6862 u125 125),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2409 48),Z7462,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3515⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5274,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1866,(R Z7026 u125 125),Z1866,Z1866⟩,⟨(R (R Z2731 u85 85) u125 125),(R Z7662 u85 85),(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩,Z3735⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4928,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u82 Z1347 82),Z6014,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u112 Z2064 112),Z7217,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3077,(R Z7811 u125 125),Z3077,Z3077⟩⟩,⟨⟨Z519,Z5011,Z519,Z519⟩,⟨(R u32 Z1530 32),(R Z6710 u125 125),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2280 112),(R (R (R Z7350 u58 58) u89 89) u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3351⟩,⟨⟨Z697,Z5145,Z697,Z697⟩,⟨(R (R Z1733 u33 33) u50 50),Z6904,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2457 48),(R Z7568 u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3559⟩,⟨⟨(R u82 Z1019 82),Z5344,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R Z1922 u97 97),(R Z7057 u89 89),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2775,(R Z7691 u89 89),Z2775,Z2775⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3816,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1031 82),Z5355,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1934,(R (R Z7079 u58 58) u122 122),Z1934,Z1934⟩,⟨Z2781,(R Z7697 u89 89),Z2781,Z2781⟩⟩,⟨⟨Z306,Z4933,Z306,Z306⟩,⟨Z1363,Z6035,Z1363,Z1363⟩,⟨(R u112 Z2074 112),(R Z7226 u125 125),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3103,(R Z7817 u125 125),Z3103,Z3103⟩⟩,⟨⟨(R Z536 u9 9),Z5016,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1535 32),Z6735,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2295,(R Z7361 u125 125),Z2295,Z2295⟩,Z3376⟩,⟨⟨Z715,Z5156,Z715,Z715⟩,⟨Z1750,Z6909,Z1750,Z1750⟩,⟨(R u48 Z2468 48),(R Z7578 u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3859,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u82 Z1140 82),Z5394,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1963,(R Z7123 u89 89),Z1963,Z1963⟩,⟨Z2827,(R Z7723 u89 89),Z2827,Z2827⟩⟩,⟨⟨Z359,Z4949,Z359,Z359⟩,⟨Z1413,Z6174,Z1413,Z1413⟩,⟨(R (R Z2161 u41 41) u58 58),Z7248,(R (R Z2161 u41 41) u58 58),(R (R Z2161 u41 41) u58 58)⟩,⟨(R Z3184 u58 58),(R (R (R Z7850 u58 58) u122 122) u125 125),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z613,Z5044,Z613,Z613⟩,⟨(R u32 Z1577 32),Z6777,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2350 48),(R Z7412 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3425⟩,⟨⟨Z749,Z5201,Z749,Z749⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6960 u89 89),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u113 Z2507 113),Z7618,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3881,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1194,Z5582,Z1194,Z1194⟩,⟨Z1996,Z7161,Z1996,Z1996⟩,⟨Z2888,(R Z7747 u125 125),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z443 65),Z4976,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1452 96),Z6278,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2215 u41 41),(R Z7282 u125 125),(R Z2215 u41 41),(R Z2215 u41 41)⟩,Z3264⟩,⟨⟨Z648,Z5071,Z648,Z648⟩,⟨Z1624,(R (R (R Z6836 u58 58) u89 89) u122 122),Z1624,Z1624⟩,⟨(R u112 Z2388 112),(R Z7439 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3460⟩,⟨⟨(R u82 Z920 82),Z5262,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1846,(R (R Z6991 u89 89) u125 125),Z1846,Z1846⟩,⟨Z2669,(R (R (R (R Z7640 u58 58) u85 85) u89 89) u122 122),Z2669,Z2669⟩,Z3677⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4910,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u96 Z1241 96),Z5738,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2022,Z7192,Z2022,Z2022⟩,⟨Z3032,(R (R Z7788 u58 58) u122 122),Z3032,Z3032⟩⟩,⟨⟨Z497,Z4997,Z497,Z497⟩,⟨Z1489,(R Z6504 u89 89),Z1489,Z1489⟩,⟨(R u48 Z2248 48),Z7330,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3324⟩,⟨⟨Z671,Z5116,Z671,Z671⟩,⟨(R u96 Z1650 96),(R (R Z6875 u58 58) u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2429 112),Z7477,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3524⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5298,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1873,Z7032,Z1873,Z1873⟩,⟨Z2754,(R (R (R Z7675 u58 58) u85 85) u122 122),Z2754,Z2754⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5360,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1942,(R (R Z7104 u58 58) u122 122),Z1942,Z1942⟩,⟨Z2785,(R (R (R Z7702 u58 58) u89 89) u122 122),Z2785,Z2785⟩⟩,⟨⟨(R Z322 u5 5),Z4937,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z1374,Z6044,Z1374,Z1374⟩,⟨(R u105 Z2116 105),(R Z7232 u85 85),(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨Z3109,Z7838,Z3109,Z3109⟩⟩,⟨⟨Z557,Z5020,Z557,Z557⟩,⟨(R u96 Z1549 96),Z6749,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2315,Z7375,Z2315,Z2315⟩,Z3385⟩,⟨⟨Z723,Z5178,Z723,Z723⟩,⟨(R (R Z1762 u66 66) u97 97),Z6915,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2474 112),(R (R (R Z7585 u58 58) u89 89) u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3613⟩⟩,⟨⟨⟨Z148,Z3863,Z148,Z148⟩,⟨Z1159,Z5410,Z1159,Z1159⟩,⟨Z1971,(R (R Z7127 u89 89) u125 125),Z1971,Z1971⟩,⟨(R Z2834 u115 115),(R (R (R Z7727 u58 58) u89 89) u122 122),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z377,Z4956,Z377,Z377⟩,⟨(R u32 Z1420 32),(R Z6188 u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 Z2167 105),Z7255,(R u105 Z2167 105),(R u105 Z2167 105)⟩,(R Z3210 u122 122)⟩,⟨⟨Z618,Z5058,Z618,Z618⟩,⟨(R u32 Z1581 32),Z6813,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2360 48),Z7421,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3437⟩,⟨⟨Z773,Z5212,Z773,Z773⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6969,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u113 (R u82 Z2552 82) 113),Z7625,(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,Z3649⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4751,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1198 u85 85),Z5612,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2004,(R (R (R Z7171 u58 58) u122 122) u125 125),Z2004,Z2004⟩,⟨(R u57 (R u49 Z2904 49) 57),(R (R Z7760 u58 58) u122 122),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z470,Z4981,Z470,Z470⟩,⟨Z1466,Z6311,Z1466,Z1466⟩,⟨Z2223,(R (R Z7287 u58 58) u122 122),Z2223,Z2223⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z653,Z5078,Z653,Z653⟩,⟨(R u32 Z1632 32),Z6844,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2402 48),Z7444,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3500⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5266,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1854,Z6999,Z1854,Z1854⟩,⟨Z2673,(R Z7646 u85 85),Z2673,Z2673⟩,Z3710⟩⟩,⟨⟨⟨Z281,Z4921,Z281,Z281⟩,⟨(R u96 Z1247 96),Z5746,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2028,Z7197,Z2028,Z2028⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7794 u58 58) u122 122),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R Z506 u66 66),Z5002,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z6606,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨(R u48 Z2260 48),(R (R Z7342 u85 85) u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3328⟩,⟨⟨Z679,Z5138,Z679,Z679⟩,⟨(R u96 Z1654 96),(R Z6883 u125 125),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2433 112),(R (R Z7483 u58 58) u122 122),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3530⟩,⟨⟨Z997,Z5306,Z997,Z997⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7040,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2758 u53 53),(R (R Z7681 u85 85) u125 125),(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3829,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1105,Z5366,Z1105,Z1105⟩,⟨Z1950,(R Z7112 u85 85),Z1950,Z1950⟩,⟨Z2796,(R Z7708 u89 89),Z2796,Z2796⟩⟩,⟨⟨Z336,Z4941,Z336,Z336⟩,⟨Z1380,(R Z6059 u89 89),Z1380,Z1380⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),(R Z7239 u89 89),(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨(R u57 Z3117 57),(R Z7842 u125 125),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z564 u67 67),Z5030,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1559 96),Z6758,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u105 Z2326 105),Z7386,(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3393⟩,⟨⟨Z737,Z5186,Z737,Z737⟩,⟨Z1772,(R (R Z6929 u58 58) u122 122),Z1772,Z1772⟩,⟨(R u112 Z2478 112),Z7593,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3617⟩⟩,⟨⟨⟨Z158,Z3873,Z158,Z158⟩,⟨Z1163,Z5466,Z1163,Z1163⟩,⟨Z1977,(R (R Z7142 u58 58) u122 122),Z1977,Z1977⟩,⟨(R Z2839 u115 115),(R (R (R (R Z7731 u58 58) u89 89) u122 122) u125 125),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z383,Z4968,Z383,Z383⟩,⟨(R u32 Z1432 32),Z6194,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2188 u122 122),Z7266,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3234⟩,⟨⟨Z634,Z5063,Z634,Z634⟩,⟨(R u96 Z1601 96),(R Z6823 u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2364 48),(R Z7429 u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3446⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5230,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1821,(R (R Z6981 u85 85) u125 125),Z1821,Z1821⟩,⟨Z2628,(R (R (R Z7631 u58 58) u122 122) u125 125),Z2628,Z2628⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4779,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1215 32),Z5667,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2014,(R Z7177 u89 89),Z2014,Z2014⟩,⟨Z2999,(R (R Z7766 u58 58) u122 122),Z2999,Z2999⟩⟩,⟨⟨(R Z480 u9 9),Z4986,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1477,(R Z6406 u89 89),Z1477,Z1477⟩,⟨(R u105 Z2229 105),(R Z7292 u125 125),(R u105 Z2229 105),(R u105 Z2229 105)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z658,Z5092,Z658,Z658⟩,⟨(R u32 Z1642 32),(R Z6855 u125 125),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2406 48),(R Z7452 u125 125),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3506⟩,⟨⟨Z936,Z5270,Z936,Z936⟩,⟨Z1859,Z7014,Z1859,Z1859⟩,⟨(R u113 Z2708 113),(R (R (R Z7657 u58 58) u85 85) u122 122),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3719⟩⟩,⟨⟨⟨Z293,Z4925,Z293,Z293⟩,⟨Z1307,Z5879,Z1307,Z1307⟩,⟨(R u48 Z2050 48),(R Z7201 u125 125),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3052,Z7806,Z3052,Z3052⟩⟩,⟨⟨(R Z511 u66 66),Z5007,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1521 32),(R (R (R Z6705 u58 58) u122 122) u125 125),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2274 112),(R Z7347 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3337⟩,⟨⟨Z693,Z5142,Z693,Z693⟩,⟨Z1712,Z6893,Z1712,Z1712⟩,⟨(R u112 Z2437 112),(R (R (R Z7487 u58 58) u122 122) u125 125),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3536⟩,⟨⟨(R u82 Z1016 82),Z5328,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1918 u97 97),Z7047,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2770,(R (R Z7687 u85 85) u125 125),Z2770,Z2770⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3833,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u82 Z1133 82),Z5376,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1956,(R Z7118 u89 89),Z1956,Z1956⟩,⟨Z2816,(R Z7718 u89 89),Z2816,Z2816⟩⟩,⟨⟨(R Z351 u67 67),Z4945,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1406,(R (R Z6090 u58 58) u122 122),Z1406,Z1406⟩,⟨Z2151,(R Z7244 u89 89),Z2151,Z2151⟩,⟨Z3166,(R (R Z7846 u58 58) u122 122),Z3166,Z3166⟩⟩,⟨⟨Z590,Z5034,Z590,Z590⟩,⟨(R u32 Z1573 32),(R Z6768 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u105 Z2339 105),(R Z7394 u125 125),(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3399⟩,⟨⟨Z741,Z5196,Z741,Z741⟩,⟨(R (R Z1788 u33 33) u51 51),Z6936,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2482 112),Z7608,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3632⟩⟩,⟨⟨⟨Z162,Z3877,Z162,Z162⟩,⟨Z1181,Z5544,Z1181,Z1181⟩,⟨Z1990,(R (R Z7149 u58 58) u122 122),Z1990,Z1990⟩,⟨Z2865,Z7739,Z2865,Z2865⟩⟩,⟨⟨Z405,Z4972,Z405,Z405⟩,⟨(R u96 Z1445 96),Z6216,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2208,(R Z7271 u125 125),Z2208,Z2208⟩,Z3255⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5067,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1605 96),(R Z6831 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2378 112),(R Z7434 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3454⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5258,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1834,(R Z6987 u89 89),Z1834,Z1834⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7635 u85 85) u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3668⟩⟩,⟨⟨⟨Z261,Z4905,Z261,Z261⟩,⟨(R u96 Z1232 96),Z5712,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2018,(R Z7187 u125 125),Z2018,Z2018⟩,⟨Z3009,(R (R Z7773 u58 58) u122 122),Z3009,Z3009⟩⟩,⟨⟨Z489,Z4993,Z489,Z489⟩,⟨Z1484,(R Z6462 u85 85),Z1484,Z1484⟩,⟨Z2235,(R Z7306 u125 125),Z2235,Z2235⟩,Z3320⟩,⟨⟨Z667,Z5104,Z667,Z667⟩,⟨(R u96 Z1646 96),Z6869,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2410 48),Z7464,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3517⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5275,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1868,(R (R Z7028 u58 58) u122 122),Z1868,Z1868⟩,⟨Z2734,(R (R (R Z7664 u58 58) u85 85) u122 122),Z2734,Z2734⟩,Z3739⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4929,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u82 Z1350 82),(R (R Z6018 u58 58) u122 122),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u112 Z2067 112),Z7219,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3078 u58 58),(R (R Z7812 u58 58) u122 122),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z522,Z5012,Z522,Z522⟩,⟨(R u32 Z1531 32),(R Z6720 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2281 112),(R Z7351 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3352⟩,⟨⟨Z702,Z5146,Z702,Z702⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6905 u85 85),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R Z7570 u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3560⟩,⟨⟨Z1021,Z5345,Z1021,Z1021⟩,⟨(R Z1923 u97 97),Z7059,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2776,(R Z7692 u89 89),Z2776,Z2776⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3817,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1040,Z5356,Z1040,Z1040⟩,⟨Z1936,(R Z7081 u125 125),Z1936,Z1936⟩,⟨Z2782,(R Z7699 u89 89),Z2782,Z2782⟩⟩,⟨⟨Z308,Z4934,Z308,Z308⟩,⟨Z1368,Z6036,Z1368,Z1368⟩,⟨(R u112 Z2076 112),(R (R Z7227 u85 85) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3104 u122 122),(R (R Z7834 u58 58) u122 122),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R Z538 u9 9),Z5017,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1546 96),(R Z6737 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2305,(R (R Z7367 u58 58) u122 122),Z2305,Z2305⟩,Z3378⟩,⟨⟨Z717,Z5160,Z717,Z717⟩,⟨Z1752,Z6911,Z1752,Z1752⟩,⟨(R u48 Z2471 48),(R Z7580 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3583⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1145 u85 85),Z5397,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1968,(R Z7124 u89 89),Z1968,Z1968⟩,⟨Z2828,(R (R (R Z7724 u58 58) u89 89) u122 122),Z2828,Z2828⟩⟩,⟨⟨Z360,Z4950,Z360,Z360⟩,⟨(R u32 Z1414 32),Z6175,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2162 u58 58),Z7251,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R Z3206 u122 122) u125 125),(R Z7851 u125 125),(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨Z614,Z5046,Z614,Z614⟩,⟨(R u32 Z1578 32),(R Z6782 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2351 48),Z7413,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3427⟩,⟨⟨Z766,Z5203,Z766,Z766⟩,⟨(R (R Z1813 u67 67) u97 97),Z6961,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),Z7621,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121)⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3884,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1195 u85 85),Z5603,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1997,(R (R Z7164 u58 58) u122 122),Z1997,Z1997⟩,⟨Z2890,Z7755,Z2890,Z2890⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4977,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨(R u96 Z1456 96),(R (R Z6282 u58 58) u122 122),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u105 Z2217 105),Z7283,(R u105 Z2217 105),(R u105 Z2217 105)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z650,Z5072,Z650,Z650⟩,⟨(R u32 Z1627 32),(R Z6837 u89 89),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2389 112),(R Z7440 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3465⟩,⟨⟨(R u82 Z922 82),Z5263,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1847,Z6992,Z1847,Z1847⟩,⟨Z2670,(R (R Z7641 u85 85) u89 89),Z2670,Z2670⟩,Z3680⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4911,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 Z1242 96),Z5743,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2023,Z7193,Z2023,Z2023⟩,⟨Z3035,(R Z7790 u125 125),Z3035,Z3035⟩⟩,⟨⟨Z498,Z4999,Z498,Z498⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R (R Z6522 u58 58) u89 89) u122 122),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2249 48),(R Z7331 u125 125),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3325⟩,⟨⟨Z676,Z5127,Z676,Z676⟩,⟨(R u96 Z1651 96),(R (R Z6878 u58 58) u122 122),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2430 112),(R Z7478 u125 125),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3525⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5303,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z7033 u125 125),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7676 u85 85),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3824,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5362,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1943,(R Z7106 u125 125),Z1943,Z1943⟩,⟨Z2786,(R (R Z7704 u89 89) u125 125),Z2786,Z2786⟩⟩,⟨⟨(R Z323 u5 5),Z4938,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1376,(R Z6054 u85 85),Z1376,Z1376⟩,⟨(R u105 Z2122 105),(R (R (R Z7235 u58 58) u85 85) u122 122),(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨(R u57 Z3111 57),(R Z7839 u125 125),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z560 u67 67),Z5021,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1556 96),Z6751,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2316 u41 41),(R Z7376 u125 125),(R Z2316 u41 41),(R Z2316 u41 41)⟩,Z3388⟩,⟨⟨Z724,Z5183,Z724,Z724⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6916 u125 125),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2475 112),(R Z7586 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3614⟩⟩,⟨⟨⟨Z152,Z3864,Z152,Z152⟩,⟨Z1160,Z5416,Z1160,Z1160⟩,⟨Z1972,Z7133,Z1972,Z1972⟩,⟨(R Z2835 u115 115),(R Z7728 u89 89),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z378,Z4958,Z378,Z378⟩,⟨(R u32 Z1426 32),(R Z6190 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 Z2169 105),(R Z7256 u125 125),(R u105 Z2169 105),(R u105 Z2169 105)⟩,Z3211⟩,⟨⟨Z621,Z5059,Z621,Z621⟩,⟨(R u32 Z1582 32),Z6816,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2361 48),(R Z7422 u125 125),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3439⟩,⟨⟨Z774,Z5217,Z774,Z774⟩,⟨Z1818,(R (R Z6971 u85 85) u89 89),Z1818,Z1818⟩,⟨(R u113 Z2554 113),(R Z7626 u125 125),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4757,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1200 u85 85),Z5658,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2006,(R Z7172 u125 125),Z2006,Z2006⟩,⟨(R u57 (R u49 Z2908 49) 57),(R Z7762 u125 125),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨Z471,Z4982,Z471,Z471⟩,⟨Z1471,Z6312,Z1471,Z1471⟩,⟨Z2224,(R Z7289 u125 125),Z2224,Z2224⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z654,Z5080,Z654,Z654⟩,⟨(R u32 Z1633 32),(R (R Z6845 u58 58) u122 122),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2403 48),Z7447,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3501⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z5267,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1856,(R Z7000 u125 125),Z1856,Z1856⟩,⟨Z2674,(R Z7648 u85 85),Z2674,Z2674⟩,Z3712⟩⟩,⟨⟨⟨Z282,Z4922,Z282,Z282⟩,⟨Z1255,Z5771,Z1255,Z1255⟩,⟨(R u48 Z2039 48),Z7198,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3048 u121 121),(R (R (R Z7795 u58 58) u122 122) u125 125),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R Z507 u66 66),Z5003,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),(R Z6625 u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨(R u48 Z2261 48),(R Z7343 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3331⟩,⟨⟨Z680,Z5139,Z680,Z680⟩,⟨(R u96 Z1655 96),Z6884,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2434 112),Z7484,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3531⟩,⟨⟨Z999,Z5317,Z999,Z999⟩,⟨Z1899,(R Z7042 u89 89),Z1899,Z1899⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R (R Z7682 u58 58) u85 85) u122 122),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3830,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1116 u18 18),Z5367,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨Z1951,(R Z7113 u85 85),Z1951,Z1951⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R (R Z7709 u58 58) u89 89) u122 122),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R Z347 u67 67),Z4942,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1383,(R Z6060 u89 89),Z1383,Z1383⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),(R Z7240 u89 89),(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨(R u57 Z3118 57),(R (R Z7843 u58 58) u122 122),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z567,Z5031,Z567,Z567⟩,⟨(R u96 Z1560 96),Z6760,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u105 Z2328 105),(R Z7387 u125 125),(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3394⟩,⟨⟨Z738,Z5193,Z738,Z738⟩,⟨Z1774,Z6933,Z1774,Z1774⟩,⟨(R u112 Z2479 112),(R Z7596 u125 125),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3618⟩⟩,⟨⟨⟨Z159,Z3874,Z159,Z159⟩,⟨Z1164,Z5536,Z1164,Z1164⟩,⟨Z1978,(R Z7144 u125 125),Z1978,Z1978⟩,⟨Z2840,(R (R Z7732 u89 89) u125 125),Z2840,Z2840⟩⟩,⟨⟨Z391,Z4969,Z391,Z391⟩,⟨Z1437,Z6196,Z1437,Z1437⟩,⟨Z2189,Z7268,Z2189,Z2189⟩,Z3235⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5064,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1602 96),(R (R (R Z6826 u58 58) u85 85) u122 122),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2375 112),(R Z7430 u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3447⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5237,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1822,(R Z6982 u89 89),Z1822,Z1822⟩,⟨Z2645,(R Z7632 u125 125),Z2645,Z2645⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1218 32),Z5681,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2015,Z7180,Z2015,Z2015⟩,⟨(R u57 Z3000 57),(R (R (R Z7767 u58 58) u122 122) u125 125),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z483 u9 9),Z4988,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1480,(R (R Z6450 u85 85) u89 89),Z1480,Z1480⟩,⟨(R u105 Z2230 105),(R Z7296 u89 89),(R u105 Z2230 105),(R u105 Z2230 105)⟩,Z3317⟩,⟨⟨Z659,Z5097,Z659,Z659⟩,⟨(R u96 Z1643 96),Z6857,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2407 48),(R (R Z7458 u58 58) u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3510⟩,⟨⟨(R Z957 u17 17),Z5271,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1860,(R Z7015 u125 125),Z1860,Z1860⟩,⟨(R u113 Z2713 113),(R (R Z7659 u85 85) u125 125),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3724⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4926,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1328 u18 18),(R (R Z5943 u58 58) u122 122),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u112 Z2058 112),(R Z7215 u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3073 u58 58),(R Z7807 u125 125),(R Z3073 u58 58),(R Z3073 u58 58)⟩⟩,⟨⟨Z512,Z5009,Z512,Z512⟩,⟨(R u32 Z1522 32),(R (R (R Z6706 u58 58) u122 122) u125 125),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2275 112),(R Z7348 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3339⟩,⟨⟨Z694,Z5143,Z694,Z694⟩,⟨Z1725,Z6899,Z1725,Z1725⟩,⟨Z2453,(R Z7488 u125 125),Z2453,Z2453⟩,Z3538⟩,⟨⟨(R u82 Z1017 82),Z5337,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R Z1919 u97 97),(R (R Z7050 u58 58) u122 122),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2773,(R Z7688 u89 89),Z2773,Z2773⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3854,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u82 Z1134 82),Z5379,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1957,(R Z7119 u89 89),Z1957,Z1957⟩,⟨Z2821,(R (R (R Z7720 u58 58) u89 89) u122 122),Z2821,Z2821⟩⟩,⟨⟨(R Z352 u67 67),Z4946,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R Z1407 u89 89),Z6096,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2154,(R (R (R Z7245 u58 58) u89 89) u122 122),Z2154,Z2154⟩,⟨Z3167,(R (R (R Z7847 u58 58) u122 122) u125 125),Z3167,Z3167⟩⟩,⟨⟨Z591,Z5035,Z591,Z591⟩,⟨(R u32 Z1574 32),Z6770,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2345 u125 125),(R (R Z7395 u58 58) u122 122),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3417⟩,⟨⟨Z742,Z5197,Z742,Z742⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z6943 u58 58) u122 122),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R (R Z7609 u58 58) u122 122),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3633⟩⟩,⟨⟨⟨Z164,Z3878,Z164,Z164⟩,⟨Z1191,Z5555,Z1191,Z1191⟩,⟨Z1992,(R Z7151 u125 125),Z1992,Z1992⟩,⟨Z2866,Z7742,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z434 65),Z4973,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1446 96),(R (R Z6222 u58 58) u122 122),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2209,Z7279,Z2209,Z2209⟩,Z3257⟩,⟨⟨Z645,Z5068,Z645,Z645⟩,⟨(R u96 Z1606 96),(R Z6833 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2385 112),(R Z7435 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3455⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5259,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1843,(R Z6988 u89 89),Z1843,Z1843⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7637 u85 85) u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3670⟩⟩,⟨⟨⟨Z262,Z4907,Z262,Z262⟩,⟨(R u96 Z1235 96),Z5714,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2019,Z7189,Z2019,Z2019⟩,⟨Z3018,(R Z7775 u125 125),Z3018,Z3018⟩⟩,⟨⟨Z491,Z4994,Z491,Z491⟩,⟨Z1485,(R Z6464 u85 85),Z1485,Z1485⟩,⟨Z2240,(R Z7321 u89 89),Z2240,Z2240⟩,Z3321⟩,⟨⟨Z668,Z5105,Z668,Z668⟩,⟨(R u96 Z1647 96),(R (R Z6871 u58 58) u122 122),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2411 48),(R (R Z7465 u58 58) u122 122),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3519⟩,⟨⟨Z967,Z5280,Z967,Z967⟩,⟨Z1869,Z7029,Z1869,Z1869⟩,⟨Z2748,(R Z7665 u85 85),Z2748,Z2748⟩,Z3750⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4930,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R Z1356 u89 89) u122 122),Z6022,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R u112 Z2070 112),Z7221,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3087,(R Z7814 u125 125),Z3087,Z3087⟩⟩,⟨⟨Z531,Z5013,Z531,Z531⟩,⟨(R u32 Z1532 32),(R Z6730 u125 125),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2285 112),(R (R Z7352 u89 89) u125 125),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3359⟩,⟨⟨Z704,Z5147,Z704,Z704⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6906 u89 89),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2461 48),(R Z7572 u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3564⟩,⟨⟨Z1023,Z5346,Z1023,Z1023⟩,⟨Z1924,(R (R Z7065 u58 58) u122 122),Z1924,Z1924⟩,⟨Z2777,(R Z7693 u89 89),Z2777,Z2777⟩,Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26073 ok26073)
