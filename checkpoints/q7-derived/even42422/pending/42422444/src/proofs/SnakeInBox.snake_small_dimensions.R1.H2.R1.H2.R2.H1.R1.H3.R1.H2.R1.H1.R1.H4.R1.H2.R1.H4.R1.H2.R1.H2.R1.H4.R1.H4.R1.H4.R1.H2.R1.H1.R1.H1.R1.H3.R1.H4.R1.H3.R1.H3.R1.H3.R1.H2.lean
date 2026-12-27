import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s28415 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 11068316686594672459788) (lf 7822230220953321111580) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 122609439694991) (lf 666609714020384780) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974385) (lf 1098968476816916516) (lf 1974385) (lf 1974385))) (node (node (lf 25840603766799) (lf 1144003926154002462) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322458773) (lf 9371864816135868874792) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 6051198666989325418510) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1121531563521802424) (lf 1071967769371164722) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10330573028833030774804) (lf 1080977171206242382) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12685058221) (lf 7822320307239519846454) (lf 12685058221) (lf 12685058221)) (node (lf 8191345281055680184474) (lf 9003083042754686468110) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293461)) (node (node (lf 8191210140627843104910) (lf 6862900447727854010392) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1646665) (lf 747682209196195866) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 8560027925209495666714) (lf 1990891) (lf 1990891)) (lf 3539273))) (node (node (node (lf 11342585989) (lf 734173610343907344) (lf 11342585989) (lf 11342585989)) (node (lf 91277957943850287122137102) (lf 8855419025868775440412) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436416017) (lf 9224065668171392303116) (lf 5436416017) (lf 5436416017)) (node (lf 16577880275) (lf 8560235096289913225252) (lf 16577880275) (lf 16577880275))) (node (node (lf 113811198828687) (lf 918828892922937388) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825655861) (lf 8043600165833586163756) (lf 3825655861) (lf 3825655861)) (node (lf 16577650899) (lf 8781343811501069385742) (lf 16577650899) (lf 16577650899)) (node (lf 9372076526007534436538) (lf 7748542345840383574084) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 102815008792731) (lf 6420151563962208682000) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325111) (lf 8043735281518988918842) (lf 12819325111) (lf 12819325111)) (node (lf 1810645) (lf 738671706104954900) (lf 1810645) (lf 1810645)) (lf 3473695)) (node (node (lf 160532187676709) (lf 6715425574329711493144) (lf 160532187676709) (lf 160532187676709)) (node (lf 1663051) (lf 882795691481792545) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 945840589646479386) (lf 136904835670185) (lf 136904835670185)) (lf 3277139))) (node (node (node (lf 10403045515) (lf 774708756306296856) (lf 10403045515) (lf 10403045515)) (node (lf 7583703085) (lf 7527109338470707314718) (lf 7583703085) (lf 7583703085)) (node (lf 185823237144659) (lf 9076545758776975998988) (lf 185823237144659) (lf 185823237144659)) (node (lf 1117027414004367540) (lf 1125991174495420454) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 11879456909) (lf 1144009973803499566) (lf 11879456909) (lf 11879456909)) (node (lf 16711622825) (lf 8043735273822407524396) (lf 16711622825) (lf 16711622825)) (node (lf 16711885015) (lf 7748380186566983991310) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186097745982) (lf 9224471022924181962820) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 51129237069837) (lf 6641539514444890226704) (lf 51129237069837) (lf 51129237069837)) (node (lf 1056825) (lf 88520081686540) (lf 1056825) (lf 1056825)) (node (lf 14967070935) (lf 909808493555761172) (lf 14967070935) (lf 14967070935)) (lf 3244331)) (node (node (lf 100066833784994) (lf 7896107267041817853976) (lf 100066833784994) (lf 100066833784994)) (node (lf 42336231399437) (lf 135247849472033) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 9002920919765170602010) (lf 16040943819) (lf 16040943819)) (lf 3514795))) (node (node (node (lf 95118293049483) (lf 954852741669879836) (lf 95118293049483) (lf 95118293049483)) (node (lf 168229171789875) (lf 7379508369780556333096) (lf 168229171789875) (lf 168229171789875)) (node (lf 102762974726248130400632852) (lf 9224254819355742208012) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310192311) (lf 9224317884044176670758) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 954848893111279748) (lf 900822190994817082) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 137451705696443) (lf 9371783757939645825076) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626072629275) (lf 9002893891570336563214) (lf 67626072629275) (lf 67626072629275)) (node (lf 3416479) (lf 9224480033421971603530) (lf 3416479) (lf 3416479))) (node (node (lf 8117414157133615939724) (lf 8855274904083629555728) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 178125984563269) (lf 88520618557460) (lf 178125984563269) (lf 178125984563269)) (node (lf 1056857) (lf 9002920916466635718676) (lf 1056857) (lf 1056857)) (lf 3350935)) (node (node (lf 12416524453) (lf 8043492070646436053020) (lf 12416524453) (lf 12416524453)) (node (lf 52232104534031) (lf 5460875833932270125068) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826572574767) (lf 9224470999834437779482) (lf 69826572574767) (lf 69826572574767)) (lf 3441009)))) (node (node (node (node (lf 1155205) (lf 3309947) (lf 1155205) (lf 1155205)) (node (lf 11611185293) (lf 7379535384781250838556) (lf 11611185293) (lf 11611185293)) (node (lf 16040714383) (lf 8559955859918876213260) (lf 16040714383) (lf 16040714383)) (node (lf 16175194345) (lf 7748515306650433257508) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301854223) (lf 819747502097350696) (lf 5301854223) (lf 5301854223)) (node (lf 1098979476296204436) (lf 8043744278822639026216) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1761367) (lf 7453151216593801478158) (lf 1761367) (lf 1761367)) (node (lf 69827243630683) (lf 1044950569250865202) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1515673) (lf 1080980469741125716) (lf 1515673) (lf 1515673)) (node (lf 1548461) (lf 9371864823832450269238) (lf 1548461) (lf 1548461)) (node (lf 9224371956382669815962) (lf 9224480000436622770190) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424537)) (node (node (lf 270361) (lf 7822131139562495524888) (lf 270361) (lf 270361)) (node (lf 14564270277) (lf 945840589646340122) (lf 14564270277) (lf 14564270277)) (node (lf 1908841) (lf 9224110711864247484442) (lf 1908841) (lf 1908841)) (lf 3293515))) (node (node (node (lf 11342651537) (lf 810737552788455440) (lf 11342651537) (lf 11342651537)) (node (lf 131404458745999) (lf 8043537107742221467678) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948559) (lf 7748371178268217606156) (lf 16174948559) (lf 16174948559)) (node (lf 204517216788564) (lf 9224317882944665042980) (lf 204517216788564) (lf 204517216788564))) (node (node (lf 927837191354318991) (lf 1144008874291871788) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825639465) (lf 7896044227642150830124) (lf 3825639465) (lf 3825639465)) (node (lf 2023639) (lf 6125057700878335901710) (lf 2023639) (lf 2023639)) (node (lf 2056381) (lf 9076707919149887209540) (lf 2056381) (lf 2056381))) (node (node (lf 120409073885339) (lf 8043465042451602014224) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292335) (lf 8855419042361449857082) (lf 12819292335) (lf 12819292335)) (node (lf 1810589) (lf 8781388850795878055956) (lf 1810589) (lf 1810589)) (lf 3195173)) (node (node (lf 774711505958748292) (lf 7822230218754297856024) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1486246157188956235) (lf 1098968479837356068) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 136355079848104) (lf 1107970178647736346) (lf 136355079848104) (lf 136355079848104)) (lf 3539285))) (node (node (node (lf 1155085) (lf 954852741401444376) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 9150422816960100646942) (lf 11879702701) (lf 11879702701)) (node (lf 133605361377491) (lf 945832893065084940) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440148023) (lf 8781532975879558823974) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 29139004497941) (lf 918833290969448500) (lf 29139004497941) (lf 29139004497941)) (node (lf 67624059232283) (lf 9371927868729675431980) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368537) (lf 882783596854001678) (lf 14564368537) (lf 14564368537)) (node (lf 140204578824415) (lf 9002956974950468698186) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 85837127663781805736230924) (lf 7822131135164449013776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564857) (lf 1125988426924900364) (lf 1564857) (lf 1564857)) (node (lf 14967038159) (lf 1098959680723894292) (lf 14967038159) (lf 14967038159)) (lf 3457325)) (node (node (lf 57727112241189) (lf 9371864807339775852568) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082885) (lf 945863682545041476) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175161517) (lf 8781596019677272358938) (lf 16175161517) (lf 16175161517)) (lf 3228003))) (node (node (node (lf 112710479126669) (lf 774708756708950046) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538661834789) (lf 6863008542915004121128) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510330785941) (lf 9002920912068589207564) (lf 121510330785941) (lf 121510330785941)) (node (lf 1144050111280234678) (lf 9003083055948826001446) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12282224793) (lf 963872585778118714) (lf 12282224793) (lf 12282224793)) (node (lf 137451705688218) (lf 9371864822732938641460) (lf 137451705688218) (lf 137451705688218)) (node (lf 138003542139091) (lf 8560199055398266290190) (lf 138003542139091) (lf 138003542139091)) (node (lf 3547567) (lf 9224444009022999085138) (lf 3547567) (lf 3547567))) (node (node (lf 52228882915343) (lf 5829873772398985314328) (lf 52228882915343) (lf 52228882915343)) (node (lf 112713432342661) (lf 909808497246945300) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827037) (lf 8781596016378737475604) (lf 1827037) (lf 1827037)) (lf 3473729)) (node (node (lf 3959808045) (lf 6862945485923151052828) (lf 3959808045) (lf 3959808045)) (node (lf 100949364644900102929465358) (lf 639588116256112652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503521126143666798638) (lf 7453232293481722200100) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3539313)))) (node (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 3288719399) (lf 8855274910680699322396) (lf 3288719399) (lf 3288719399)) (node (lf 5436465229) (lf 6051225687487578062860) (lf 5436465229) (lf 5436465229)) (node (lf 132507191877809) (lf 9076680879959936892964) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 96216999387275) (lf 927833893154439208) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339772796967) (lf 7379508371979579588652) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384979) (lf 9224038647673139658766) (lf 14564384979) (lf 14564384979)) (node (lf 17114816755) (lf 1126015363751493682) (lf 17114816755) (lf 17114816755))) (node (node (lf 32437673631771) (lf 1080983768276009050) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341791) (lf 9371927874227233570870) (lf 4228341791) (lf 4228341791)) (node (lf 6241820749) (lf 7231817312605183361044) (lf 6241820749) (lf 6241820749)) (lf 3277083)) (node (node (lf 1319065) (lf 9371657641756916432920) (lf 1319065) (lf 1319065)) (node (lf 1712329) (lf 1071945232335880218) (lf 1712329) (lf 1712329)) (node (lf 66527500509225) (lf 7748380193164053757978) (lf 66527500509225) (lf 66527500509225)) (lf 3457357))) (node (node (node (lf 92369178460292) (lf 927831143100301328) (lf 92369178460292) (lf 92369178460292)) (node (lf 1071961176731410574) (lf 7527055295275178770462) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027432081) (lf 9224110704167666089996) (lf 14027432081) (lf 14027432081)) (node (lf 16712114419) (lf 9076870031144286797860) (lf 16712114419) (lf 16712114419))) (node (node (lf 10035244966473436872716) (lf 900815593925050414) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 12416639157) (lf 7896107278036934131756) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 7748371179367729233934) (lf 8120901719) (lf 8120901719)) (node (lf 1810621) (lf 9002956971651933814852) (lf 1810621) (lf 1810621))) (node (node (lf 981886983952629915) (lf 6862891436130552741904) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325167) (lf 8043735291414593568844) (lf 17114325167) (lf 17114325167)) (node (lf 8523604059) (lf 747678905359712276) (lf 8523604059) (lf 8523604059)) (lf 3326245)) (node (node (lf 30239724216359) (lf 7822239225953552613400) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416439435) (lf 1071947978161569825) (lf 120410416439435) (lf 120410416439435)) (node (lf 909419) (lf 8560172040397571784730) (lf 909419) (lf 909419)) (lf 3391835))) (node (node (node (lf 42334217805837) (lf 756694358065217564) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686313) (lf 8043699237328807100446) (lf 11879686313) (lf 11879686313)) (node (lf 133055538446547) (lf 1107962482066341900) (lf 133055538446547) (lf 133055538446547)) (node (lf 1684412239320891446) (lf 7748542329347709157414) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1243039678521868309) (lf 981883685752750132) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 3959840795) (lf 9150539919346505515054) (lf 3959840795) (lf 3959840795)) (node (lf 1794139) (lf 1071934784022134798) (lf 1794139) (lf 1794139)) (node (lf 1148555359906676926) (lf 9003056054142271029322) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 103914386186381) (lf 8043555114444149587984) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548465) (lf 738668412871671822) (lf 1548465) (lf 1548465)) (node (lf 14966972575) (lf 7748515297854340235284) (lf 14966972575) (lf 14966972575)) (lf 3195187)) (node (node (lf 11342766245) (lf 6420178592157042720796) (lf 11342766245) (lf 11342766245)) (node (lf 13758980293) (lf 945866977925742625) (lf 13758980293) (lf 13758980293)) (node (lf 1974477) (lf 8781695098869074690074) (lf 1974477) (lf 1974477)) (lf 3178857))) (node (node (node (lf 6346382602072256233604) (lf 837759151492251678) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64324987412501) (lf 7822320299542938452008) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771141) (lf 8781596011980690964492) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955258445950812216) (lf 945863679390810162) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12215107736) (lf 1144016570873266234) (lf 12215107736) (lf 12215107736)) (node (lf 4094124061) (lf 9371909858729212428340) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066955) (lf 9224281842053018107918) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375377) (lf 9224480053213180903534) (lf 3375377) (lf 3375377))) (node (node (lf 10551960982613844549646) (lf 6862891440528599253016) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 112163609419908) (lf 1098959680723755028) (lf 112163609419908) (lf 112163609419908)) (node (lf 1810649) (lf 9003083046053221351444) (lf 1810649) (lf 1810649)) (lf 3178821)) (node (node (lf 163834346455084) (lf 7527046286976412385308) (lf 163834346455084) (lf 163834346455084)) (node (lf 114912858300559) (lf 8559928838321111941132) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735727) (lf 9002758795676143108132) (lf 140203907735727) (lf 140203907735727)) (lf 3342709)))) (node (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 8043699236229295472668) (lf 7449468967) (lf 7449468967)) (node (lf 5436448841) (lf 7748326142271943819276) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 8781559996377811468324) (lf 16577896691) (lf 16577896691))) (node (node (lf 113811198713999) (lf 1144006675268616232) (lf 113811198713999) (lf 113811198713999)) (node (lf 16577454263) (lf 9371756731943835041836) (lf 16577454263) (lf 16577454263)) (node (lf 14967038163) (lf 7231817309306648477710) (lf 14967038163) (lf 14967038163)) (node (lf 16846315707) (lf 1099009158747635762) (lf 16846315707) (lf 16846315707))) (node (node (lf 1270046982769180699) (lf 1144050655733727352) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8523341879) (lf 7896125300132025040954) (lf 8523341879) (lf 8523341879)) (node (lf 14832853197) (lf 9002704743684521541652) (lf 14832853197) (lf 14832853197)) (lf 3473693)) (node (node (lf 1351717) (lf 6641602569237720039448) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 747687708901818404) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361843598065704) (lf 9076545766473557393434) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3457359))) (node (node (node (lf 109962438312080) (lf 1116982327450206224) (lf 109962438312080) (lf 109962438312080)) (node (lf 3288719377) (lf 8043591150937750011934) (lf 3288719377) (lf 3288719377)) (node (lf 8855378520966094717072) (lf 7748380185467472363532) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16712114389) (lf 945847186716246054) (lf 16712114389) (lf 16712114389))) (node (node (lf 10035389090458612408332) (lf 963865988708352046) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12416622761) (lf 7896125292435443646508) (lf 12416622761) (lf 12416622761)) (node (lf 5973286937) (lf 9224110705267177717774) (lf 5973286937) (lf 5973286937)) (node (lf 69827243728991) (lf 9224416979728653418564) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 15944730714125) (lf 9371648630159615164432) (lf 15944730714125) (lf 15944730714125)) (node (lf 1056831) (lf 134151224172660) (lf 1056831) (lf 1056831)) (node (lf 6376054815) (lf 8781397857995132813332) (lf 6376054815) (lf 6376054815)) (lf 3506473)) (node (node (lf 1324087980348211239) (lf 7896044216647034552344) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1053962173263995018) (lf 111059332055090) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1958123) (lf 9224254827052323602458) (lf 1958123) (lf 1958123)) (lf 3408225))) (node (node (node (lf 1207006484530167821) (lf 837759151358033948) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16174686353) (lf 8855419026968287068190) (lf 16174686353) (lf 16174686353)) (node (lf 46734814781461) (lf 8560172032700990390284) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775538359) (lf 9076707902657212792870) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 117108525703317) (lf 837769597188259894) (lf 117108525703317) (lf 117108525703317)) (node (lf 94905178124558541550665754) (lf 7379535397975390371892) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626341195851) (lf 7453367389375915655182) (lf 67626341195851) (lf 67626341195851)) (node (lf 1056881) (lf 9076870052035007725642) (lf 1056881) (lf 1056881))) (node (node (lf 121506572181645) (lf 7822230214356251344912) (lf 121506572181645) (lf 121506572181645)) (node (lf 1450145) (lf 738671705165406228) (lf 1450145) (lf 1450145)) (node (lf 778273) (lf 9224254823753788719124) (lf 778273) (lf 778273)) (lf 3326259)) (node (node (lf 12416524455) (lf 7526983236581629083676) (lf 12416524455) (lf 12416524455)) (node (lf 13758980237) (lf 1098993768604794962) (lf 13758980237) (lf 13758980237)) (node (lf 131957100478636) (lf 9003083049351756234778) (lf 131957100478636) (lf 131957100478636)) (lf 3244399))) (node (node (node (lf 7527046286980775231620) (lf 963859941058854942) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593337364) (lf 7600977385056530694184) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206549) (lf 9224416948942327840780) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775554777) (lf 1107993268392067122) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14362787998) (lf 927853684363739212) (lf 14362787998) (lf 14362787998)) (node (lf 12685107381) (lf 7527109351664846848054) (lf 12685107381) (lf 12685107381)) (node (lf 120410684874907) (lf 9076743918260092289038) (lf 120410684874907) (lf 120410684874907)) (lf 3490065)) (node (node (lf 12819095695) (lf 6198817661073102192664) (lf 12819095695) (lf 12819095695)) (node (lf 14362984648) (lf 738675003700289562) (lf 14362984648) (lf 14362984648)) (node (lf 1777825) (lf 738675004639838234) (lf 1777825) (lf 1777825)) (lf 3293509)) (node (node (lf 3288703013) (lf 9371720694350722990108) (lf 3288703013) (lf 3288703013)) (node (lf 14966972619) (lf 9224011624975863758860) (lf 14966972619) (lf 14966972619)) (node (lf 1144046262788374702) (lf 909817289648783396) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3309943))))) (node (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 11879686309) (lf 8043591149838238384156) (lf 11879686309) (lf 11879686309)) (node (lf 131405532717199) (lf 7231790286609372577804) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380161132323012656) (lf 1107975676205875236) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 43432789811215) (lf 774711505823563816) (lf 43432789811215) (lf 43432789811215)) (node (lf 846777897163456660) (lf 7896161319033439420456) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 9002984002601856041108) (lf 6124985643284297842702) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531562716496056) (lf 1098989367538040882) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1261056277933719577) (lf 1117005968225271886) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12685058205) (lf 7896107283534492270646) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675162) (lf 9076870019049658892302) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326229)) (node (node (lf 1318945) (lf 7379409281792660979736) (lf 1318945) (lf 1318945)) (node (lf 1477237858288402505) (lf 88521021210650) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 1925283) (lf 8781388854094412939290) (lf 1925283) (lf 1925283)) (lf 3162443))) (node (node (node (lf 13490069637) (lf 756694357259911184) (lf 13490069637) (lf 13490069637)) (node (lf 131403519221927) (lf 9150566931048665137180) (lf 131403519221927) (lf 131403519221927)) (node (lf 7583965201) (lf 6125057699778824273932) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 8781596025174830497828) (lf 16846315731) (lf 16846315731))) (node (node (lf 783713206245908618) (lf 927836092177694764) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825655849) (lf 9371765739143089799212) (lf 3825655849) (lf 3825655849)) (node (lf 16577716439) (lf 9002704740385986658318) (lf 16577716439) (lf 16577716439)) (node (lf 2056437) (lf 8560199085085080240196) (lf 2056437) (lf 2056437))) (node (node (lf 120407194837147) (lf 6862873421732043227152) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325103) (lf 9371900854828492554298) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 7231862348601457147924) (lf 14832803997) (lf 14832803997)) (lf 3490079)) (node (node (lf 99517413531813) (lf 6862999526919656341528) (lf 99517413531813) (lf 99517413531813)) (node (lf 50033081294923) (lf 909817295487451172) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355549880520) (lf 1044919782925025306) (lf 136355549880520) (lf 136355549880520)) (lf 3293523))) (node (node (node (lf 13624270987) (lf 783715955561054232) (lf 13624270987) (lf 13624270987)) (node (lf 3288670225) (lf 7822257243650597011486) (lf 3288670225) (lf 3288670225)) (node (lf 185823505580115) (lf 9224119711366920847372) (lf 185823505580115) (lf 185823505580115)) (node (lf 2023543) (lf 7453367402570055188518) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 819754099167117364) (lf 14026940557) (lf 14026940557)) (node (lf 16711622809) (lf 9371900847131911159852) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 8781397854696597929998) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711701987074490430) (lf 9224480030123436720196) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 85837127537679366701088780) (lf 6862900443329807499280) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 401441) (lf 882782497342234636) (lf 401441) (lf 401441)) (node (lf 14967070927) (lf 945837291111596052) (lf 14967070927) (lf 14967070927)) (lf 3260715)) (node (node (lf 100067236438178) (lf 8043681219631762702360) (lf 100067236438178) (lf 100067236438178)) (node (lf 12249052440094493458500) (lf 135250735710258) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16846250187) (lf 9076707896060143026202) (lf 16846250187) (lf 16846250187)) (lf 3539297))) (node (node (node (lf 112710479093899) (lf 981874339434151964) (lf 112710479093899) (lf 112710479093899)) (node (lf 168229171806259) (lf 7527082322370501181480) (lf 168229171806259) (lf 168229171806259)) (node (lf 119311307530437) (lf 7748542315054057996300) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144050661371822294) (lf 8781695105466144456742) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 954862087519273109) (lf 918836589504331834) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1126004373065261210) (lf 7896107282434980642868) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 104576584825608357357961242) (lf 9076680867865308987406) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3449251) (lf 9003056058540317540434) (lf 3449251) (lf 3449251))) (node (node (lf 8117414157133615890572) (lf 9371783738148436525072) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 178126521434181) (lf 882786895388745748) (lf 178126521434181) (lf 178126521434181)) (node (lf 729121) (lf 9076707892761608142868) (lf 729121) (lf 729121)) (lf 3375425)) (node (node (lf 15637749925) (lf 8855148809891132719132) (lf 15637749925) (lf 15637749925)) (node (lf 61028197556239) (lf 5682236762817187397644) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856700463) (lf 9224480007033692536858) (lf 62129856700463) (lf 62129856700463)) (lf 3457393)))) (node (node (node (node (lf 1220741) (lf 3342715) (lf 1220741) (lf 1220741)) (node (lf 12684992653) (lf 7527109337371195686940) (lf 12684992653) (lf 12684992653)) (node (lf 131406606491791) (lf 8781316788803793485836) (lf 131406606491791) (lf 131406606491791)) (node (lf 16175194321) (lf 8560172045895129923620) (lf 16175194321) (lf 16175194321))) (node (node (lf 5301985295) (lf 837761900606865448) (lf 5301985295) (lf 5301985295)) (node (lf 1098981675319459988) (lf 9371909852132142661672) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 12618104422856315822162) (lf 7748299121773691174926) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 69827243499579) (lf 1071972167417741362) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1777817) (lf 1144030864524427348) (lf 1777817) (lf 1777817)) (node (lf 1548445) (lf 9371900852629469298742) (lf 1548445) (lf 1548445)) (node (lf 6241869909) (lf 6051225691885624573972) (lf 6241869909) (lf 6241869909)) (lf 3490073)) (node (node (lf 270353) (lf 8043492068447412797464) (lf 270353) (lf 270353)) (node (lf 15638012101) (lf 945844442769276954) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642313) (lf 747682203894595610) (lf 66528037642313) (lf 66528037642313)) (lf 3342667))) (node (node (node (lf 13490135185) (lf 837759150552727568) (lf 13490135185) (lf 13490135185)) (node (lf 855780697969049742) (lf 6862963501421172195358) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448465) (lf 8560027917512914272268) (lf 14027448465) (lf 14027448465)) (node (lf 204517216788532) (lf 8781695104366632828964) (lf 204517216788532) (lf 204517216788532))) (node (node (lf 927837191354310794) (lf 810743601377476654) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825639449) (lf 8043618180232095678508) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 738668407570071566) (lf 1777753) (lf 1777753)) (node (lf 2007261) (lf 9224281871739832057924) (lf 2007261) (lf 2007261))) (node (node (lf 102815008776331) (lf 8855121781696298680336) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819292319) (lf 9150566947541339553850) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 9002749779680795328532) (lf 1826911) (lf 1826911)) (lf 3227941)) (node (node (lf 810740302977712260) (lf 7896017195049270280216) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1486246157188972619) (lf 1107975676205760545) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1925227) (lf 1125984577425653786) (lf 1925227) (lf 1925227)) (lf 3359063))) (node (node (node (lf 24740957921293) (lf 1080953530968047640) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702697) (lf 9371783745845017919518) (lf 11879702697) (lf 11879702697)) (node (lf 119861130461395) (lf 1044912086343630860) (lf 119861130461395) (lf 119861130461395)) (node (lf 69826975031351) (lf 9002893904764476096550) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 46731190542357) (lf 927840490224205876) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341811) (lf 7822230230848925761582) (lf 4228341811) (lf 4228341811)) (node (lf 16711885001) (lf 909805195020877838) (lf 16711885001) (lf 16711885001)) (node (lf 140204578824383) (lf 9076743951245441122378) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 86322065875085) (lf 7895918111459421437968) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564849) (lf 725164211931660302) (lf 1564849) (lf 1564849)) (node (lf 17114587351) (lf 1107966880112853012) (lf 17114587351) (lf 17114587351)) (lf 3457327)) (node (node (lf 10920724719606218145828) (lf 9371900836136794882072) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14027432139) (lf 1098986069003108385) (lf 14027432139) (lf 14027432139)) (node (lf 1925325) (lf 9002956948562189631514) (lf 1925325) (lf 1925325)) (lf 3260771))) (node (node (node (lf 112711552868493) (lf 783715955963707422) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325524299827) (lf 7379517376979811090472) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704470319301) (lf 9076707888363561631756) (lf 134704470319301) (lf 134704470319301)) (node (lf 2039929) (lf 9224443984833743274022) (lf 2039929) (lf 2039929))) (node (node (lf 14429708441) (lf 981886984287633466) (lf 14429708441) (lf 14429708441)) (node (lf 1548349) (lf 9371900851529957670964) (lf 1548349) (lf 1548349)) (node (lf 121510733439131) (lf 8781559984283183562766) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178765) (lf 9076897078030818508882) (lf 3178765) (lf 3178765))) (node (node (lf 52231030431771) (lf 6198808653873847435288) (lf 52231030431771) (lf 52231030431771)) (node (lf 117111747289221) (lf 945837291111456788) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827033) (lf 9002956945263654748180) (lf 1827033) (lf 1827033)) (lf 3506497)) (node (node (lf 7181033517) (lf 6715389547731715719196) (lf 7181033517) (lf 7181033517)) (node (lf 12322920488879407095822) (lf 7231763265011608305676) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 13503584176538449985582) (lf 7748380198661611896868) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3178869)))) (node (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (node (lf 3288719375) (lf 9150422815860589019164) (lf 3288719375) (lf 3288719375)) (node (lf 5436465225) (lf 6125012663782550487052) (lf 5436465225) (lf 5436465225)) (node (lf 16175145169) (lf 9224254832549881741348) (lf 16175145169) (lf 16175145169))) (node (node (lf 113809185431691) (lf 981877088682983464) (lf 113809185431691) (lf 113809185431691)) (node (lf 65424633258023) (lf 7527082324569524437036) (lf 65424633258023) (lf 65424633258023)) (node (lf 16577667287) (lf 6051225688587089690638) (lf 16577667287) (lf 16577667287)) (node (lf 17114816731) (lf 1071984262045827122) (lf 17114816731) (lf 17114816731))) (node (node (lf 50029859676187) (lf 1144034163059310682) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341883) (lf 7896107285733515526202) (lf 8523341883) (lf 8523341883)) (node (lf 6241820701) (lf 7453178241490100633620) (lf 6241820701) (lf 6241820701)) (lf 3293467)) (node (node (lf 1319057) (lf 6715371531134182948888) (lf 1319057) (lf 1319057)) (node (lf 15638143177) (lf 1098966830100152346) (lf 15638143177) (lf 15638143177)) (node (lf 1621361844068098120) (lf 8560036932408750424090) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3490125))) (node (node (node (lf 109961364504708) (lf 954852740864573456) (lf 109961364504708) (lf 109961364504708)) (node (lf 1071961176664227982) (lf 7822203200455068467230) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174948553) (lf 747674507313201164) (lf 16174948553) (lf 16174948553)) (node (lf 16443662549) (lf 9224443983734231646244) (lf 16443662549) (lf 16443662549))) (node (node (lf 10035389081661512728588) (lf 918829992434565166) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12416639145) (lf 8043681230626878980140) (lf 12416639145) (lf 12416639145)) (node (lf 5973401625) (lf 8781388847497343172622) (lf 5973401625) (lf 5973401625)) (node (lf 137455329837244) (lf 9076743947946906239044) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 981886983818403978) (lf 7600761199080276983824) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 17114325151) (lf 9150539935839179931724) (lf 17114325151) (lf 17114325151)) (node (lf 6376087583) (lf 7231871355800711905300) (lf 6376087583) (lf 6376087583)) (lf 3211559)) (node (node (lf 3154452519) (lf 7896026202248525037592) (lf 3154452519) (lf 3154452519)) (node (lf 1053962173398221003) (lf 107762944606258) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 8255266891) (lf 8781532969282489057306) (lf 8255266891) (lf 8255266891)) (lf 3440987))) (node (node (node (lf 1206988891270283277) (lf 774708756574732316) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 11879686289) (lf 8043708244528061857822) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 1125976880844259340) (lf 1744981) (lf 1744981)) (node (lf 1684415537855774774) (lf 8560199068592405823526) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1243039680132481045) (lf 1080962877555081268) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8254873651) (lf 6863008549512073887796) (lf 8254873651) (lf 8254873651)) (node (lf 51133398278219) (lf 1098956382189010958) (lf 51133398278219) (lf 51133398278219)) (node (lf 1148553160883421374) (lf 9076843030437243453514) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 121506572230797) (lf 9371720687753653223440) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548449) (lf 78073983025166) (lf 1548449) (lf 1548449)) (node (lf 17114587295) (lf 8560172037099036901396) (lf 17114587295) (lf 17114587295)) (lf 3227955)) (node (node (lf 128104447402149) (lf 6641539521041959993372) (lf 128104447402149) (lf 128104447402149)) (node (lf 112713566560397) (lf 1071967769371164705) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974445) (lf 9003056027753991962650) (lf 1974445) (lf 1974445)) (lf 3211625))) (node (node (node (lf 7526974222789667537028) (lf 918823944785068062) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 33538661720085) (lf 7896107275837910876200) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311307415701) (lf 9002956940865608237068) (lf 119311307415701) (lf 119311307415701)) (node (lf 113643749955258445145505848) (lf 1044942872669356082) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14362591384) (lf 981894680869027912) (lf 14362591384) (lf 14362591384)) (node (lf 4094074925) (lf 9371927873127721943092) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356819) (lf 8560235084195285319694) (lf 138003676356819) (lf 138003676356819)) (lf 3408145)) (node (node (lf 10671579279) (lf 7379400274593406222360) (lf 10671579279) (lf 10671579279)) (node (lf 116561655931012) (lf 1098966829697499156) (lf 116561655931012) (lf 116561655931012)) (node (lf 1810641) (lf 9224443974938138624020) (lf 1810641) (lf 1810641)) (lf 3195205)) (node (node (lf 163834346553388) (lf 7822194192156302082076) (lf 163834346553388) (lf 163834346553388)) (node (lf 16040730831) (lf 8781289767206029213708) (lf 16040730831) (lf 16040730831)) (node (lf 132507191861423) (lf 9076545771971115532324) (lf 132507191861423) (lf 132507191861423)) (lf 3211639)))) (node (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 4228243471) (lf 7822347314543632957468) (lf 4228243471) (lf 4228243471)) (node (lf 7583965261) (lf 8559982881516640485388) (lf 7583965261) (lf 7583965261)) (node (lf 16846332147) (lf 9002920925262728740900) (lf 16846332147) (lf 16846332147))) (node (node (lf 96217938911371) (lf 783720904101576748) (lf 96217938911371) (lf 96217938911371)) (node (lf 16577388711) (lf 7379517379178834346028) (lf 16577388711) (lf 16577388711)) (node (lf 14967038163) (lf 7453178238191565750286) (lf 14967038163) (lf 14967038163)) (node (lf 16846119099) (lf 1108016358136594482) (lf 16846119099) (lf 16846119099))) (node (node (lf 1270064576834273307) (lf 5756068777307456864272) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228243487) (lf 8043699252721969889338) (lf 4228243487) (lf 4228243487)) (node (lf 1810651) (lf 9076491719979493965844) (lf 1810651) (lf 1810651)) (lf 3490077)) (node (node (lf 29140078370853) (lf 6715389545532692463640) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564270277) (lf 90163309215777) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803273) (lf 9224119719063502241818) (lf 136905372803273) (lf 136905372803273)) (lf 3162451))) (node (node (node (lf 9597722763) (lf 1144003925214478352) (lf 9597722763) (lf 9597722763)) (node (lf 7583703087) (lf 6863008537417445982238) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 8560036924712169029644) (lf 1728595) (lf 1728595)) (node (lf 16712114357) (lf 1071947978161668134) (lf 16712114357) (lf 16712114357))) (node (node (lf 9731956877) (lf 981880387217866798) (lf 9731956877) (lf 9731956877)) (node (lf 12416622745) (lf 8043699245025388494892) (lf 12416622745) (lf 12416622745)) (node (lf 8120901657) (lf 747675606824828942) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186634747998) (lf 9003083072441500418116) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 33537051025429) (lf 6198817656675055681552) (lf 33537051025429) (lf 33537051025429)) (node (lf 499769) (lf 137449759055994) (lf 499769) (lf 499769)) (node (lf 8523604047) (lf 9002758786880050085908) (lf 8523604047) (lf 8523604047)) (lf 3522857)) (node (node (lf 100617059377319) (lf 8043618169236979400728) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173398212746) (lf 115459526115378) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2056427) (lf 7748542322750639390746) (lf 2056427) (lf 2056427)) (lf 3440993))) (node (node (node (lf 86321394720907) (lf 900809546141335580) (lf 86321394720907) (lf 86321394720907)) (node (lf 32439284441139) (lf 9150566932148176764958) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158293) (lf 8781532961585907662860) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204444672215) (lf 9224281855247157641254) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 117108257235077) (lf 927841589735833654) (lf 117108257235077) (lf 117108257235077)) (node (lf 138001394393243) (lf 7822257255745224917044) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072694859) (lf 7748515294555805351950) (lf 67626072694859) (lf 67626072694859)) (node (lf 3187075) (lf 9224444004624952574026) (lf 3187075) (lf 3187075))) (node (node (lf 6936696433977169445004) (lf 7527109330774125920272) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 855787295642878112) (lf 738678859507204116) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 761945) (lf 7748542319452104507412) (lf 761945) (lf 761945)) (lf 3391797)) (node (node (lf 128105521160359) (lf 7600770212876601507868) (lf 128105521160359) (lf 128105521160359)) (node (lf 13758931085) (lf 1126015366369067090) (lf 13758931085) (lf 13758931085)) (node (lf 1957999) (lf 9076870025646728658970) (lf 1957999) (lf 1957999)) (lf 3285391))) (node (node (node (lf 7527046286980976582788) (lf 981874339568369694) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 93091568025198314593222676) (lf 7822338313941447966760) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470204565) (lf 9003083041655174840332) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641107641) (lf 1126007667169984562) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1253401) (lf 954875282128011340) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 7822257256844736544822) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855771) (lf 9224317870850037137422) (lf 138003407855771) (lf 138003407855771)) (lf 3522833)) (node (node (lf 14966579343) (lf 6346391613663047041048) (lf 14966579343) (lf 14966579343)) (node (lf 1687752) (lf 738678859909857306) (lf 1687752) (lf 1687752)) (node (lf 1712289) (lf 7231862351899992031258) (lf 1712289) (lf 1712289)) (lf 3342661)) (node (node (lf 4094009381) (lf 6862972507520915324956) (lf 4094009381) (lf 4094009381)) (node (lf 16040714443) (lf 5682263784414951669772) (lf 16040714443) (lf 16040714443)) (node (lf 1080995317913600174) (lf 945846087204618276) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3424633))))) (node (node (node (node (node (lf 1335435) (lf 3244411) (lf 1335435) (lf 1335435)) (node (lf 11879686285) (lf 6863008536317934354460) (lf 11879686285) (lf 11879686285)) (node (lf 16040845519) (lf 7453151215494289850380) (lf 16040845519) (lf 16040845519)) (node (lf 111225898279995991730552880) (lf 1125990074983792676) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 43433863553039) (lf 783718705078321192) (lf 43433863553039) (lf 43433863553039)) (node (lf 1098981675520925860) (lf 8043735271623384268840) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9003002017000365523092) (lf 666610813532012558) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121530463204868280) (lf 1107996566926999602) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10330573028833030774804) (lf 1144027565989544014) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1548469) (lf 8043681236124437119030) (lf 1548469) (lf 1548469)) (node (lf 9224371956933029609626) (lf 9224443971639603740686) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375385)) (node (node (lf 270367) (lf 7526983234382605828120) (lf 270367) (lf 270367)) (node (lf 12101532535098593321028) (lf 882794047985975322) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1990819) (lf 9002749782979330211866) (lf 1990819) (lf 1990819)) (lf 3244363))) (node (node (node (lf 13490135173) (lf 774708755769425936) (lf 13490135173) (lf 13490135173)) (node (lf 131404458746023) (lf 9371927859933582409756) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448525) (lf 738667308058443788) (lf 14027448525) (lf 14027448525)) (node (lf 1126035163149394130) (lf 9002956954059747770404) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 927828394321764490) (lf 954857689941966892) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825655833) (lf 7379535393577343860780) (lf 3825655833) (lf 3825655833)) (node (lf 1827031) (lf 9076491716680959082510) (lf 1827031) (lf 1827031)) (node (lf 16846332125) (lf 8781560013969997512772) (lf 16846332125) (lf 16846332125))) (node (node (lf 102814874558603) (lf 7526956208386795044880) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819325087) (lf 8043744288718243676218) (lf 12819325087) (lf 12819325087)) (node (lf 1810637) (lf 7453223277486374420500) (lf 1810637) (lf 1810637)) (lf 3522847)) (node (node (lf 6641602578041397330052) (lf 7379508360984463310872) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12175328519692063703115) (lf 945846087204503585) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 136355549880488) (lf 1071941381091901466) (lf 136355549880488) (lf 136355549880488)) (lf 3342675))) (node (node (node (lf 13624369291) (lf 810737553325326360) (lf 13624369291) (lf 13624369291)) (node (lf 7583703081) (lf 8043618172535514284062) (lf 7583703081) (lf 7583703081)) (node (lf 185823505596499) (lf 882782497342373900) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827109511255) (lf 7748515307749944885286) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7674638256168252850316) (lf 837768497676632116) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9150418326558640242840) (lf 8043744281021662281772) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564368585) (lf 9002758783581515202574) (lf 14564368585) (lf 14564368585)) (node (lf 140204578889967) (lf 8560235117180634153034) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 85837127663781805736280084) (lf 7526983229984559317008) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788214909369626001440) (lf 945844441829752844) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587355) (lf 1044916484390141972) (lf 17114587355) (lf 17114587355)) (lf 3309867)) (node (node (lf 1384489) (lf 9371846792941266337816) (lf 1384489) (lf 1384489)) (node (lf 12249052440094493458444) (lf 945863679390810145) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1974507) (lf 9224281848650087874586) (lf 1974507) (lf 1974507)) (lf 3162467))) (node (node (node (lf 112711552835723) (lf 1080953531236483100) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 8043591156435308150824) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 8560199054298754662412) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144050661371822262) (lf 9003056034351061729318) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 954862087250813060) (lf 927843788759089210) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1126004373065261210) (lf 9371846808334429126708) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 104576584825608357357895706) (lf 9224254820455253835790) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3482023) (lf 9076843034835289964626) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 7822338300747308433424) (lf 1302559) (lf 1302559)) (node (lf 178126521466949) (lf 882794047583322132) (lf 178126521466949) (lf 178126521466949)) (node (lf 663585) (lf 9224281845351552991252) (lf 663585) (lf 663585)) (lf 3408193)) (node (node (lf 15637881001) (lf 9150296715071022415900) (lf 15637881001) (lf 15637881001)) (node (lf 61029271330831) (lf 6051171644292049518604) (lf 61029271330831) (lf 61029271330831)) (node (lf 61030076637231) (lf 747687701452734500) (lf 61030076637231) (lf 61030076637231)) (lf 3482023)))) (node (node (node (node (lf 1351813) (lf 3416479) (lf 1351813) (lf 1351813)) (node (lf 846773498580074636) (lf 7822257242551085383708) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8781650092566125297806) (lf 9002677717688710758412) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194289) (lf 8781532974780047196196) (lf 16175194289) (lf 16175194289))) (node (node (lf 43433863667727) (lf 900812295390167080) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857885867424645268) (lf 9371927866530652176424) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1540295950055702615) (lf 8781316789903305113614) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 1702428286225432634) (lf 1098993765584617522) (lf 1702428286225432634) (lf 1702428286225432634))) (node (node (lf 14563877013) (lf 1080981569252753494) (lf 14563877013) (lf 14563877013)) (node (lf 1564735) (lf 8043744286519220420662) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 6125012668180596998164) (lf 6241869901) (lf 6241869901)) (lf 3522841)) (node (node (lf 1319071) (lf 8855148807692109463576) (lf 1319071) (lf 1319071)) (node (lf 1646789) (lf 945840592800858138) (lf 1646789) (lf 1646789)) (node (lf 66528037642281) (lf 7231871359099246788634) (lf 66528037642281) (lf 66528037642281)) (lf 3391821))) (node (node (node (lf 13490266257) (lf 900809545336029200) (lf 13490266257) (lf 13490266257)) (node (lf 1071961176731410598) (lf 8043555122140730982430) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027432137) (lf 9002749775282748817420) (lf 14027432137) (lf 14027432137)) (node (lf 1675405039931916340) (lf 9224416962136467374116) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1187857) (lf 819750800632234030) (lf 1187857) (lf 1187857)) (node (lf 3825541145) (lf 9371783753541599313964) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 7231862345302922264590) (lf 5973401685) (lf 5973401685)) (node (lf 2007229) (lf 8560235113882099269700) (lf 2007229) (lf 2007229))) (node (node (lf 837756402579759242) (lf 5829873768000938803216) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 17114325175) (lf 9371927876426256826426) (lf 17114325175) (lf 17114325175)) (node (lf 6376087639) (lf 9076536755975767752724) (lf 6376087639) (lf 6376087639)) (lf 3260709)) (node (node (lf 810742502000967812) (lf 9371756720948718764056) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 120410416455883) (lf 91262820859937) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255299691) (lf 7453367395972985421850) (lf 8255299691) (lf 8255299691)) (lf 3424599))) (node (node (node (lf 42333143965709) (lf 1144003925751349272) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702673) (lf 8043681222930297585694) (lf 11879702673) (lf 11879702673)) (node (lf 133055269994707) (lf 1071933684510507020) (lf 133055269994707) (lf 133055269994707)) (node (lf 1684415537923154006) (lf 9076680881059448520742) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 46732801155093) (lf 954862087988478004) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341787) (lf 7822257252446690033710) (lf 4228341787) (lf 4228341787)) (node (lf 14564270233) (lf 945833992576712718) (lf 14564270233) (lf 14564270233)) (node (lf 1148555360443678942) (lf 9224317903835385970762) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 103914386186389) (lf 8043492064049366286352) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564833) (lf 693632416597884942) (lf 1564833) (lf 1564833)) (node (lf 14967038111) (lf 1125981278890770452) (lf 14967038111) (lf 14967038111)) (lf 3522863)) (node (node (lf 10920940896786848227366) (lf 6198817663272125448220) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 114912724082829) (lf 1098986072023400516) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925293) (lf 9076743924857162055706) (lf 1925293) (lf 1925293)) (lf 3309923))) (node (node (node (lf 95118293049477) (lf 810737553727979550) (lf 95118293049477) (lf 95118293049477)) (node (lf 29140480991253) (lf 7896026211044618059816) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112149942421) (lf 9224281840953506480140) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528440393833) (lf 9224480013630762303526) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429905049) (lf 1080966176089964602) (lf 14429905049) (lf 14429905049)) (node (lf 4094124085) (lf 8043744285419708792884) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139083) (lf 9002920913168100835342) (lf 138003542139083) (lf 138003542139083)) (node (lf 3244301) (lf 9076870068527682142312) (lf 3244301) (lf 3244301))) (node (node (lf 10551960982613844549658) (lf 6346382606463792283672) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 116561924391109) (lf 945844442366623764) (lf 116561924391109) (lf 116561924391109)) (node (lf 1827025) (lf 9076743921558627172372) (lf 1827025) (lf 1827025)) (lf 3522881)) (node (node (lf 7181131823) (lf 6862963500321660567580) (lf 7181131823) (lf 7181131823)) (node (lf 14027448523) (lf 7453124193896525578252) (lf 14027448523) (lf 14027448523)) (node (lf 132507192090831) (lf 8560036937906308562980) (lf 132507192090831) (lf 132507192090831)) (lf 3277173)))) (node (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 9371783744745506291740) (lf 7449485359) (lf 7449485359)) (node (lf 7583965263) (lf 693631311784656908) (lf 7583965263) (lf 7583965263)) (node (lf 16174948529) (lf 7748542328248197529636) (lf 16174948529) (lf 16174948529))) (node (node (lf 96217938927759) (lf 1080956280485314600) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639143) (lf 7822230229749414133804) (lf 12416639143) (lf 12416639143)) (node (lf 1777879) (lf 6125012664882062114830) (lf 1777879) (lf 1777879)) (node (lf 17114816699) (lf 1099005860212703282) (lf 17114816699) (lf 17114816699))) (node (node (lf 50031738724379) (lf 1117024659922944112) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309039) (lf 9371846811632964010042) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 7748326146669990330388) (lf 6241755165) (lf 6241755165)) (lf 3375389)) (node (node (lf 1351843) (lf 7895963151853741735960) (lf 1351843) (lf 1351843)) (node (lf 1777865) (lf 1107974029354909722) (lf 1777865) (lf 1777865)) (node (lf 1621361844068098088) (lf 8781397861293667696666) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3408207))) (node (node (node (lf 109962438246532) (lf 981874338628845584) (lf 109962438246532) (lf 109962438246532)) (node (lf 1450033) (lf 6862999530218191224862) (lf 1450033) (lf 1450033)) (node (lf 14027399313) (lf 7231871351402665394188) (lf 14027399313) (lf 14027399313)) (node (lf 16443662517) (lf 882796790993535014) (lf 16443662517) (lf 16443662517))) (node (node (lf 82209907429036952849072140) (lf 927837191689322542) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639129) (lf 9371846803936382615596) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 9002749776382260445198) (lf 5973385289) (lf 5973385289)) (node (lf 2089087) (lf 9224317900536851087428) (lf 2089087) (lf 2089087))) (node (node (lf 981886983952621706) (lf 7895909104260166680592) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9371806279240076607646) (lf 88520082333708) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376054863) (lf 7453232284685629177876) (lf 6376054863) (lf 6376054863)) (lf 3326247)) (node (node (lf 3691323431) (lf 8043600154838469885976) (lf 3691323431) (lf 3691323431)) (node (lf 981897982156300426) (lf 111055640870945) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1007723) (lf 9002893898167406329882) (lf 1007723) (lf 1007723)) (lf 3318163))) (node (node (node (lf 1207006483456327693) (lf 783715955829489692) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 11879653521) (lf 8043735266125826129950) (lf 11879653521) (lf 11879653521)) (node (lf 48933972369477) (lf 7453367388276404027404) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204444672243) (lf 8781559997477323096102) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1243039680132513813) (lf 1116991674574110772) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 67623924949019) (lf 7379517383576880857140) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626206978131) (lf 1107963581577969678) (lf 67626206978131) (lf 67626206978131)) (node (lf 1056895) (lf 9224416983027188301898) (lf 1056895) (lf 1056895))) (node (node (lf 121508719730843) (lf 7822203192758487072784) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515697) (lf 1098956383061966862) (lf 1515697) (lf 1515697)) (node (lf 778333) (lf 8781532965983954173972) (lf 778333) (lf 778333)) (lf 3277107)) (node (node (lf 11879653543) (lf 6862900449926877265948) (lf 11879653543) (lf 11879653543)) (node (lf 14832738507) (lf 1071967770646528074) (lf 14832738507) (lf 14832738507)) (node (lf 16174915757) (lf 9076843004048964386842) (lf 16174915757) (lf 16174915757)) (lf 3309929))) (node (node (node (lf 7527046280383705464964) (lf 927831144039825438) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64324987297813) (lf 8043681228427855724584) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 9076743917160580661260) (lf 134704738771093) (lf 134704738771093)) (node (lf 113643749955257345633878072) (lf 1071964470836232242) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14362787992) (lf 1080973872671359048) (lf 14362787992) (lf 14362787992)) (node (lf 4094074909) (lf 9372062981116543303732) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356811) (lf 8781596013080202592270) (lf 138003676356811) (lf 138003676356811)) (lf 3440913)) (node (node (lf 12819095707) (lf 8043483061248158040088) (lf 12819095707) (lf 12819095707)) (node (lf 116561924366468) (lf 1107974028952256532) (lf 116561924366468) (lf 116561924366468)) (node (lf 1810593) (lf 9224470996535902896148) (lf 1810593) (lf 1810593)) (lf 3227973)) (node (node (lf 163834346553390) (lf 7895981168451274506268) (lf 163834346553390) (lf 163834346553390)) (node (lf 14027448463) (lf 9002650696090946486284) (lf 14027448463) (lf 14027448463)) (node (lf 140203773255855) (lf 9224119724561060380708) (lf 140203773255855) (lf 140203773255855)) (lf 3252619)))) (node (node (node (node (lf 319503) (lf 734170311808974864) (lf 319503) (lf 319503)) (node (lf 7449600047) (lf 8043735265026314502172) (lf 7449600047) (lf 7449600047)) (node (lf 5436448785) (lf 9002704739286475030540) (lf 5436448785) (lf 5436448785)) (node (lf 16443662547) (lf 9076707901557701165092) (lf 16443662547) (lf 16443662547))) (node (node (lf 113810124955787) (lf 810742501865848876) (lf 113810124955787) (lf 113810124955787)) (node (lf 1107989974287311014) (lf 7527091331768779194412) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16577650899) (lf 7748326143371455447054) (lf 16577650899) (lf 16577650899)) (node (lf 140204578857179) (lf 1126030756914511922) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 1270064576834289691) (lf 5829855753602429288464) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8523341871) (lf 9371864826031473524794) (lf 8523341871) (lf 8523341871)) (node (lf 14832853149) (lf 9224065672569438814228) (lf 14832853149) (lf 14832853149)) (lf 3359007)) (node (node (lf 160531650773029) (lf 7822194189957278826520) (lf 160531650773029) (lf 160531650773029)) (node (lf 15638012101) (lf 90170758414372) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803241) (lf 882790193923768346) (lf 136905372803241) (lf 136905372803241)) (lf 3195219))) (node (node (node (lf 10403029131) (lf 734172511369134104) (lf 10403029131) (lf 10403029131)) (node (lf 3288703017) (lf 8043600158137004769310) (lf 3288703017) (lf 3288703017)) (node (lf 50033618231379) (lf 8781397853597086302220) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641074869) (lf 1098969576328544294) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 11879456911) (lf 1080959579020197934) (lf 11879456911) (lf 11879456911)) (node (lf 16711622837) (lf 9371864818334892130348) (lf 16711622837) (lf 16711622837)) (node (lf 14564384981) (lf 7231871352502177021966) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186634747966) (lf 9076870048736472842308) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 51129237069845) (lf 6346391609265000529936) (lf 51129237069845) (lf 51129237069845)) (node (lf 499761) (lf 639588115115261964) (lf 499761) (lf 499761)) (node (lf 6375989279) (lf 9224119715764967358484) (lf 6375989279) (lf 6375989279)) (lf 3162411)) (node (node (lf 819750800968704162) (lf 9371783742546483036184) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1679437) (lf 127554154201138) (lf 1679437) (lf 1679437)) (node (lf 1925323) (lf 8560199061995336056858) (lf 1925323) (lf 1925323)) (lf 3473761))) (node (node (node (lf 95117487743115) (lf 918823944650850332) (lf 95117487743115) (lf 95117487743115)) (node (lf 1378133375436881971) (lf 9371927861033094037534) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 64327135043605) (lf 9002893890470824935436) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204444672183) (lf 8781596026274342125606) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 117108525670533) (lf 1080963977066709046) (lf 117108525670533) (lf 117108525670533)) (node (lf 138001528610971) (lf 7896044232040197341236) (lf 138001528610971) (lf 138001528610971)) (node (lf 50033349713947) (lf 8560172033800502018062) (lf 50033349713947) (lf 50033349713947)) (node (lf 3252619) (lf 9076897073632771997770) (lf 3252619) (lf 3252619))) (node (node (lf 8117288054694580748428) (lf 7822257235954015617040) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 747678904554364948) (lf 1613893) (lf 1613893)) (node (lf 761937) (lf 8560199058696801173524) (lf 761937) (lf 761937)) (lf 3359035)) (node (node (lf 15637749927) (lf 7822131141761518780444) (lf 15637749927) (lf 15637749927)) (node (lf 8117504253868195217548) (lf 1071984262045827105) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856929839) (lf 9224443978236673507354) (lf 62129856929839) (lf 62129856929839)) (lf 3309935))) (node (node (node (lf 1171471) (lf 1080953531370700830) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 7896125290236420390952) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406084) (lf 9224443970540092112908) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521933528) (lf 945866977925742642) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1261038684137005076) (lf 1080976071694614604) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 12685107357) (lf 7896044233139708969014) (lf 12685107357) (lf 12685107357)) (node (lf 138003407790235) (lf 8781695092272004923406) (lf 138003407790235) (lf 138003407790235)) (lf 3178773)) (node (node (lf 14966841503) (lf 6420178589958019465240) (lf 14966841503) (lf 14966841503)) (node (lf 1753288) (lf 747682203089248282) (lf 1753288) (lf 1753288)) (node (lf 999920078052524192) (lf 7453223280784909303834) (lf 999920078052524192) (lf 999920078052524192)) (lf 3424585)) (node (node (lf 3020201997) (lf 7822203199355556839452) (lf 3020201997) (lf 3020201997)) (node (lf 13893197967) (lf 6051198665889813790732) (lf 13893197967) (lf 13893197967)) (node (lf 1144046262788145326) (lf 1044925280483164196) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3449251))))) (node (node (node (node (node (lf 10872766596) (lf 3277179) (lf 10872766596) (lf 10872766596)) (node (lf 12684992677) (lf 8043600157037493141532) (lf 12684992677) (lf 12684992677)) (node (lf 14966972559) (lf 7748299120674179547148) (lf 14966972559) (lf 14966972559)) (node (lf 13577380161131920359472) (lf 7453367401470543560740) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 3154370575) (lf 810740302842593320) (lf 3154370575) (lf 3154370575)) (node (lf 1098981675520925844) (lf 9371900844932887904296) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 9003002018649834291348) (lf 7231790287708884205582) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056315) (lf 1126010965704917042) (lf 2056315) (lf 2056315))) (node (node (lf 1253525) (lf 981901277938794580) (lf 1253525) (lf 1253525)) (node (lf 12684992669) (lf 9371846809433940754486) (lf 12684992669) (lf 12684992669)) (node (lf 9224362949183415074970) (lf 9224470993237368012814) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3408153)) (node (node (lf 270365) (lf 7600770210677578252312) (lf 270365) (lf 270365)) (node (lf 14027399365) (lf 909815645750247450) (lf 14027399365) (lf 14027399365)) (node (lf 16242262178) (lf 9076536759274302636058) (lf 16242262178) (lf 16242262178)) (lf 3260747))) (node (node (node (lf 13490266245) (lf 783715955024183312) (lf 13490266245) (lf 13490266245)) (node (lf 131403384938639) (lf 6862945487022662680606) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448521) (lf 7231862344203410636812) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 9076743930354720194596) (lf 2007157) (lf 2007157))) (node (node (lf 927837190414786698) (lf 1080958479508570156) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639543) (lf 7527109346167288709164) (lf 8120639543) (lf 8120639543)) (node (lf 16577716439) (lf 9224065669270903930894) (lf 16577716439) (lf 16577716439)) (node (lf 2056413) (lf 9002920942854914785348) (lf 2056413) (lf 2056413))) (node (node (lf 120407060603019) (lf 7600743184681767469072) (lf 120407060603019) (lf 120407060603019)) (node (lf 17114325179) (lf 9371909862027747311674) (lf 17114325179) (lf 17114325179)) (node (lf 14832738461) (lf 7748371182666264117268) (lf 14832738461) (lf 14832738461)) (lf 3178789)) (node (node (lf 810742502202319010) (lf 7527082313574408159256) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1486246156383649867) (lf 1071946882073083940) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 131957033337000) (lf 1098962979258777626) (lf 131957033337000) (lf 131957033337000)) (lf 3391829))) (node (node (node (lf 909811796654784651) (lf 837759151089598488) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 7583703057) (lf 8855274911780210950174) (lf 7583703057) (lf 7583703057)) (node (lf 120410953392339) (lf 909804095509250060) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827109511223) (lf 8560172046994641551398) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1220629) (lf 900818892459933748) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 9371909854331165917228) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 9224119712466432475150) (lf 16711885013) (lf 16711885013)) (node (lf 140204578889951) (lf 8781596046065551425610) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 85837127663781805736280076) (lf 7600770206279531741200) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 1098966829160628236) (lf 1564861) (lf 1564861)) (node (lf 14967070879) (lf 1071938082557018132) (lf 14967070879) (lf 14967070879)) (lf 3326251)) (node (node (lf 26940786663461) (lf 7822338305145354944536) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249052440094493409292) (lf 945863684692525124) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16175161549) (lf 8560235090792355086362) (lf 16175161549) (lf 16175161549)) (lf 3195235))) (node (node (node (lf 95118293082253) (lf 756694358199435294) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339638579237) (lf 9371756729744811786280) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330785989) (lf 8781559983183671934988) (lf 121510330785989) (lf 121510330785989)) (node (lf 1117028513516011702) (lf 9224416963235979001894) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 954862087519248516) (lf 954865386523361338) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 137451571470490) (lf 7896125296833490157620) (lf 137451571470490) (lf 137451571470490)) (node (lf 121510733439179) (lf 7748542316153569624078) (lf 121510733439179) (lf 121510733439179)) (node (lf 3514795) (lf 9003083080138081812562) (lf 3514795) (lf 3514795))) (node (node (lf 34636696870927) (lf 9371864802941729341456) (lf 34636696870927) (lf 34636696870927)) (node (lf 117111747322053) (lf 909808493555621908) (lf 117111747322053) (lf 117111747322053)) (node (lf 106390194915959185433296928) (lf 8560235087493820203028) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3440961)) (node (node (lf 8560118009301034123428) (lf 9371657643955939688476) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12322848423588720623630) (lf 6124958620587021942796) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 69826438094895) (lf 7231871364596804927524) (lf 69826438094895) (lf 69826438094895)) (lf 3506545)))) (node (node (node (node (lf 1613957) (lf 3359103) (lf 1613957) (lf 1613957)) (node (lf 1433647) (lf 8043618171436002656284) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 9224038646573628030988) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 9002893903664964468772) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 87420906365067) (lf 918826693899681832) (lf 87420906365067) (lf 87420906365067)) (node (lf 1499191) (lf 6862999537914772619308) (lf 1499191) (lf 1499191)) (node (lf 14564384979) (lf 9002677718788222386190) (lf 14564384979) (lf 14564384979)) (node (lf 13946306040904549089338) (lf 1108000964973576242) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1269787) (lf 1144031964036055126) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 9371909859828724056118) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 693635709831168020) (lf 6241869853) (lf 6241869853)) (lf 3244315)) (node (node (lf 1319069) (lf 9150296712871999160344) (lf 1319069) (lf 1319069)) (node (lf 15638077641) (lf 1044923634571608090) (lf 15638077641) (lf 15638077641)) (node (lf 62129453998121) (lf 7453232287984164061210) (lf 62129453998121) (lf 62129453998121)) (lf 3440973))) (node (node (node (lf 13490266265) (lf 918823943845543952) (lf 13490266265) (lf 13490266265)) (node (lf 1071953480082833550) (lf 7379481342685233922078) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16174948557) (lf 9076536751577721241612) (lf 16174948557) (lf 16174948557)) (node (lf 204517015191604) (lf 9003083054849314373668) (lf 204517015191604) (lf 204517015191604))) (node (node (lf 44531361898509) (lf 837765199141748782) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639513) (lf 7822320301741961707564) (lf 8120639513) (lf 8120639513)) (node (lf 5973401673) (lf 7453223274187839537166) (lf 5973401673) (lf 5973401673)) (node (lf 16443482301) (lf 8781596042767016542276) (lf 16443482301) (lf 16443482301))) (node (node (lf 981871590655615114) (lf 6420169578360718196752) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819226783) (lf 7896161336625625464904) (lf 12819226783) (lf 12819226783)) (node (lf 6376087631) (lf 9224110708565712601108) (lf 6376087631) (lf 6376087631)) (lf 3309861)) (node (node (lf 1368103) (lf 6863008534118911098904) (lf 1368103) (lf 1368103)) (node (lf 113813212455051) (lf 91268122558502) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449960523) (lf 7748515301152875118618) (lf 7449960523) (lf 7449960523)) (lf 3490135))) (node (node (node (lf 42334217707533) (lf 734173611149213724) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686383) (lf 7822338308443889827870) (lf 16174686383) (lf 16174686383)) (node (lf 133055538430163) (lf 1098955282677383180) (lf 133055538430163) (lf 133055538430163)) (node (lf 1684415537923153974) (lf 9224254833649393369126) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 46732801187861) (lf 963869287243235380) (lf 46732801187861) (lf 46732801187861)) (node (lf 8254906427) (lf 8043618181331607306286) (lf 8254906427) (lf 8254906427)) (node (lf 16711884953) (lf 1044913185855258638) (lf 16711884953) (lf 16711884953)) (node (lf 1148555360443547838) (lf 8781695125257353756746) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 121506572230805) (lf 6862963493724590800912) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548473) (lf 738678859104550926) (lf 1548473) (lf 1548473)) (node (lf 17114587343) (lf 7453367392674450538516) (lf 17114587343) (lf 17114587343)) (lf 3162419)) (node (node (lf 10920940896786848227364) (lf 6346391615862070296604) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 121509793849541) (lf 1107993268392067105) (lf 121509793849541) (lf 121509793849541)) (node (lf 15772262573) (lf 9224317877447106904090) (lf 15772262573) (lf 15772262573)) (lf 3342691))) (node (node (node (lf 112711552835717) (lf 819744752982736926) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987412517) (lf 7379535391378320605224) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319253) (lf 8560235083095773691916) (lf 134704470319253) (lf 134704470319253)) (node (lf 113643749955258445950943288) (lf 909834881834975282) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429905055) (lf 1116994973108994106) (lf 14429905055) (lf 14429905055)) (node (lf 4094124077) (lf 9150548929844295155764) (lf 4094124077) (lf 4094124077)) (node (lf 121510733373595) (lf 9076707889463073259534) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293453) (lf 9224471042715391262824) (lf 3293453) (lf 3293453))) (node (node (lf 86441664369572614550798350) (lf 6420169582758764707864) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 954875284611965060) (lf 1044923634168954900) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1826977) (lf 9003056024455457079316) (lf 1826977) (lf 1826977)) (lf 3547567)) (node (node (lf 163831125229612) (lf 7379472334386467536924) (lf 163831125229612) (lf 163831125229612)) (node (lf 131405666967755) (lf 7748272099076415275020) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735759) (lf 8781397866791225835556) (lf 140203907735759) (lf 140203907735759)) (lf 3309941)))) (node (node (node (node (lf 11074183301) (lf 3473791) (lf 11074183301) (lf 11074183301)) (node (lf 3154436111) (lf 7822338307344378200092) (lf 3154436111) (lf 3154436111)) (node (lf 5436465169) (lf 7231817308207136849932) (lf 5436465169) (lf 5436465169)) (node (lf 1085498367650955440) (lf 8560199067492894195748) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 113810124972175) (lf 1116985077504344104) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819292327) (lf 7896017206044386557996) (lf 12819292327) (lf 12819292327)) (node (lf 16577667287) (lf 693632411296284686) (lf 16577667287) (lf 16577667287)) (node (lf 16846315739) (lf 1126027458379579442) (lf 16846315739) (lf 16846315739))) (node (node (lf 50031738740763) (lf 1144046257687216240) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309023) (lf 7822338323837052616762) (lf 4228309023) (lf 4228309023)) (node (lf 14832853205) (lf 8559982885914686996500) (lf 14832853205) (lf 14832853205)) (lf 3391773)) (node (node (lf 1368227) (lf 9371702677753190219800) (lf 1368227) (lf 1368227)) (node (lf 1908937) (lf 1125988427864424474) (lf 1908937) (lf 1908937)) (node (lf 1621357445551554600) (lf 9002758790178584969242) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3440975))) (node (node (node (lf 109962438312068) (lf 1080953530431176720) (lf 109962438312068) (lf 109962438312068)) (node (lf 3288719405) (lf 7822230222052832739358) (lf 3288719405) (lf 3288719405)) (node (lf 16174948497) (lf 7453232280287582666764) (lf 16174948497) (lf 16174948497)) (node (lf 134706483601589) (lf 909818389160411174) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10035389090458612408334) (lf 954858789453594670) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 16711622839) (lf 7822338316140471222316) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 9076536752677232869390) (lf 5973385241) (lf 5973385241)) (node (lf 69827243729007) (lf 9076843027138708570180) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1286173) (lf 8043483056850111528976) (lf 1286173) (lf 1286173)) (node (lf 516129) (lf 88521021857818) (lf 516129) (lf 516129)) (node (lf 8523604055) (lf 7748380189865518874644) (lf 8523604055) (lf 8523604055)) (lf 3424553)) (node (node (lf 3691372583) (lf 9371765728147973521432) (lf 3691372583) (lf 3691372583)) (node (lf 1053955576194228362) (lf 111061479538738) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 876619) (lf 9076680874462378754074) (lf 876619) (lf 876619)) (lf 3375457))) (node (node (node (lf 1207006484530069517) (lf 810737553593761820) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16174686377) (lf 8043744273325080887326) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158341) (lf 7748515293456293724172) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775538391) (lf 9002920926362240368678) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 99516339658901) (lf 1144013272338382900) (lf 99516339658901) (lf 99516339658901)) (node (lf 8254873627) (lf 9371765743541136310324) (lf 8254873627) (lf 8254873627)) (node (lf 67626206978123) (lf 1125977980355887118) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056889) (lf 9003083075740035301450) (lf 1056889) (lf 1056889))) (node (node (lf 103914386137229) (lf 6862999522521609830416) (lf 103914386137229) (lf 103914386137229)) (node (lf 1515681) (lf 725164212334313492) (lf 1515681) (lf 1515681)) (node (lf 778329) (lf 9076680871163843870740) (lf 778329) (lf 778329)) (lf 3309875)) (node (node (lf 128104984289447) (lf 7379409283991684235292) (lf 128104984289447) (lf 128104984289447)) (node (lf 121509793849485) (lf 1098993765584617505) (lf 121509793849485) (lf 121509793849485)) (node (lf 1679533) (lf 9224416956638909235226) (lf 1679533) (lf 1679533)) (lf 3211631))) (node (node (node (lf 7527046286980976582794) (lf 954852741804097566) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 93089501971846011145191444) (lf 9371846801737359360040) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330671253) (lf 9224317869750525509644) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775554793) (lf 1098986069003108402) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 117659959279768) (lf 1117002669690388552) (lf 117659959279768) (lf 117659959279768)) (node (lf 4094009373) (lf 7379535399074901999670) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855819) (lf 9002956941965119864846) (lf 138003407855819) (lf 138003407855819)) (lf 3457297)) (node (node (lf 14966579355) (lf 8855139800492854706200) (lf 14966579355) (lf 14966579355)) (node (lf 14430101705) (lf 1125988427461771284) (lf 14430101705) (lf 14430101705)) (node (lf 1777873) (lf 6125057707475405668378) (lf 1777873) (lf 1777873)) (lf 3260741)) (node (node (lf 1417261) (lf 8043555121041219354652) (lf 1417261) (lf 1417261)) (node (lf 131405666967695) (lf 9076437672385918910476) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144046262788374734) (lf 882795691481907236) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3277175)))) (node (node (node (node (lf 10268844165) (lf 734172510832263184) (lf 10268844165) (lf 10268844165)) (node (lf 7449468943) (lf 9371900838335818137628) (lf 7449468943) (lf 7449468943)) (node (lf 7583965257) (lf 9076491715581447454732) (lf 7583965257) (lf 7583965257)) (node (lf 16846348531) (lf 9224281854147646013476) (lf 16846348531) (lf 16846348531))) (node (node (lf 113811198697611) (lf 837764099630121004) (lf 113811198697611) (lf 113811198697611)) (node (lf 1515577) (lf 7822239236948668891180) (lf 1515577) (lf 1515577)) (node (lf 1761491) (lf 8559982882616152113166) (lf 1761491) (lf 1761491)) (node (lf 140204578660539) (lf 1126034055449444402) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 87421711769739) (lf 6346364587667236257808) (lf 87421711769739) (lf 87421711769739)) (node (lf 8523341855) (lf 8043708259921224646714) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 6125057704176870785044) (lf 14832804045) (lf 14832804045)) (lf 3440927)) (node (node (lf 160532187643941) (lf 7895981166252251250712) (lf 160532187643941) (lf 160532187643941)) (node (lf 15638077641) (lf 90168610930724) (lf 15638077641) (lf 15638077641)) (node (lf 132506789159081) (lf 909811792090644506) (lf 132506789159081) (lf 132506789159081)) (lf 3227987))) (node (node (node (lf 13624254603) (lf 734173610880778264) (lf 13624254603) (lf 13624254603)) (node (lf 3288702993) (lf 7379535385880762466334) (lf 3288702993) (lf 3288702993)) (node (lf 1522266157846528083) (lf 9002758782482003574796) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16443416757) (lf 1107976775717503014) (lf 16443416757) (lf 16443416757))) (node (node (lf 14026940559) (lf 1116988376039227438) (lf 14026940559) (lf 14026940559)) (node (lf 12416524441) (lf 7896161321232462676012) (lf 12416524441) (lf 12416524441)) (node (lf 14564384969) (lf 7453232281387094294542) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186634616894) (lf 9224444001326417690692) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 33537051025421) (lf 6420178585559972954128) (lf 33537051025421) (lf 33537051025421)) (node (lf 466977) (lf 725164211797442572) (lf 466977) (lf 466977)) (node (lf 8523603999) (lf 882786895388885012) (lf 8523603999) (lf 8523603999)) (lf 3195179)) (node (node (lf 95668787273890) (lf 7822320290746845429784) (lf 95668787273890) (lf 95668787273890)) (node (lf 44535388921925) (lf 134151224066098) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846282987) (lf 8781559990880253329434) (lf 16846282987) (lf 16846282987)) (lf 3490145))) (node (node (node (lf 112709673787531) (lf 927831143905607708) (lf 112709673787531) (lf 112709673787531)) (node (lf 168228903354419) (lf 7527055300772736909352) (lf 168228903354419) (lf 168228903354419)) (node (lf 102762089264516544363790356) (lf 9076680866765797359628) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905775308983) (lf 9002956955159259398182) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 810733705035423876) (lf 1144014371850010678) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 104466222637210) (lf 8043618184630142189620) (lf 104466222637210) (lf 104466222637210)) (node (lf 67626072694811) (lf 8781532962685419290638) (lf 67626072694811) (lf 67626072694811)) (node (lf 3350935) (lf 9224471026222716846154) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939732) (lf 8043618164838932889616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 46734412161093) (lf 747678910661312532) (lf 46734412161093) (lf 46734412161093)) (node (lf 761889) (lf 8781559987581718446100) (lf 761889) (lf 761889)) (lf 3391803)) (node (node (lf 11879653541) (lf 7895918118056491204636) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 1108019656671526945) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 9076897047244492931098) (lf 69826572574799) (lf 69826572574799)) (lf 3375473))) (node (node (node (lf 2080514063) (lf 1116982328389730334) (lf 2080514063) (lf 2080514063)) (node (lf 134702859460757) (lf 8043699242826365239336) (lf 134702859460757) (lf 134702859460757)) (node (lf 8117540287063797563540) (lf 5682263785514463297550) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1121531563521933496) (lf 1044946171204288562) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1261056276323049492) (lf 1144026466477916236) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 1548475) (lf 8043618185729653817398) (lf 1548475) (lf 1548475)) (node (lf 9224371956933029675210) (lf 9003056021156922195982) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277077)) (node (node (lf 122608365592719) (lf 6641539518842936737816) (lf 122608365592719) (lf 122608365592719)) (node (lf 1753294) (lf 747686059164614682) (lf 1753294) (lf 1753294)) (node (lf 2900074) (lf 7748371185964799000602) (lf 2900074) (lf 2900074)) (lf 3490121)) (node (node (lf 4094009357) (lf 6862999529118679597084) (lf 4094009357) (lf 4094009357)) (node (lf 131406606491851) (lf 6124985642184786214924) (lf 131406606491851) (lf 131406606491851)) (node (lf 1144045712696787118) (lf 1071946878650040356) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p28415 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6340c047378ffa1cda3dfc2630eaa07ca3b6c3450ace1efc3b647638ec60d1282ac3450ede1db27c9c26303ea1d567c98754a0a705cc0525037807602ec03a480588120dfa3e4c1f1036606723d1c57f1e661f343e487b50fea1e8c402903708893bf626d87d987563e3c22242338afe3bf43ec422f845e0d2c11950518b5a40e2404c72703391e2634788090f11413e0b98fd0a09b00247da4fd98cda19423fbc7db0fed201e3ed880681b7001c06d80f28e4f15fc7ec8726a0971fd43ec4f0b8b5a1adc785504989c23cb2823c5b309c20eaa785c68f1e162012822c4df0f95410e0fe81f2a083083c7874f858d1e3e14222503f82e603e2405c28f1e651d1e3a3868f0ec2202a3e5c7cb088940f62da8f0ea07700b405250398d6e17aa3ebc8030fad1f3e3e7857ea06f192c34750358b6e3cda819c051126d04160c380cb055a0412818c6330b0d40be36c82450b1e181a816c25301891f762d785e9074e3c943ee502b885a14642be46058db21812814c4350189409e31f90258a421aca811c2bd0c761a020b1c18f02c53df60078f7ca04312fc2a484270af9407e2dc85fea03b0d7c20c83c68f6f159c3db8170a037062c0268515029140660c382f70096052237bc61d08de113a080c2af0976159c37b81008e2f1c5c1b1501780223ed280ac49f06f9404e06585131fed40463f386f98f821be2807c247084602d2806c0111fc9297624f80f29497003c806471b8f821c6a512c6190b0d28565258a25142a045c4f34a4b94ba292c0898b2ca01b0e341b847258c3a3c12374c6e90e493e1e7c3860694bb04540888a5c92a70b5c0f94939a01a24e40288952a01b013402789f8a0170e341b95009871a00ca370c1870dc13fde0c48ff68ecf0d1408187670e131ff438450078ece0d127e0cfc1068940161b38486a007062408280b920031c243fe86f48e171f043854fff8086001a7fec5b90bed3fee2b380b50dca1ef23dbc71d0f6d20462b386f78e121ff43dd46e58dca1bda38ec8110e393fe600c83749fef041438381488fe7200c3f94ff588823d4c12f4ff3820e03d27e9c4db1fa53fc626f8fd2835706540d54f7d873a0dc2788cf7d033d1bee37486fa8dbb1b747884fef8ee20d923e2c7c50afd3cde2bf8f37074d3fb61b087179efa0672383c717101a1c1a3f1c6e50fc53fae00980069fd300240034fe786ba031c243473b8dd21cea7f2c03f000d3f8e02280069fc306240824fdf848e108c30346e38fc21b8c39b81ce9fbb3f741b246db8afe1b6c3e24fdd8ef63db40d04f7d8e5e1de63da87788e631cc47be83648e1b1ba43864027804e001a370c1450e2e1b84383810480db018403680069fb70d843b8c57f0ee23f6640087c49faf002c0034fd5820e03c27e9c2d31ea93f4602081349f9f05cc0974f2987823ca27e6c49f06fd3f2e02080069f9309d40d04fc78a9e15f27e2c325025606027e1c59d0d093f063d38766824b04940034fbf807a01d27dec5671f16203c3db4fbb831e0bf47dcc32106b53ede7d385009deb0d541a48ef49f6b00f40034fb3898a12027d5c5431f5a3eaa7d8c4c506e93ebe1b3851f07b93eb628b851906e91d963b283449dff15fc77f81f09f57109c7d4c3890af93e9e225844d0c4614127d1cfa306891fee30f86628f7f1ba43e147a78dc61fea22fc50b0a5a117a13bc30f04ed117e256843d0ace117c3dc880d0f4d1b9e37387bf0acd1e4e3e087929f4b0a8432583451f163e8e3b1880f9022203a7d0ce2909ba387a13bc2ed0542096c1a28fa104ed1d6e406875a84f709ec1a28fa18eb620343b2470f8f3e1fd438745a18b421a127cfc5bb0bb1068e1288301034608327cec61f0b0d3e6e0d1830105093e662dd85869f2f1b2c2fc4f9586420b7a7c9c7db0e853e4679381f29f1f1e143cf48098f6a2022361c6d50a6e1b0a3aec8110eb93e362df85869f171b543614f89901a1c5a7c3c3450fc61f943b44f858f3e3e0e3fa88048f5720443d54f81850206b23e3c7c70afd3dfe1ef8f2c8dbf1b7c3a34f7d8dbe1dea7bdc5b71ef30eac79381f48e6b1b7c39a4f77893e03e27bac00f000d1e163fa87849ee71dc4400874e9ee30e341be47418e82067436e872a9edf115c7ac4f6d8dbe1cc27b5c5b11e1d1b6e36d872703411cf679f873c9ed3115c7b3c4431ecb0d947b1cf190f351bf640086fc9ec304e408d4f5f891211127aec2611ea6110a7adc7b50f451f2e3e5857e9eb315fc22187cb8f961e863ed87a09eaf08640f84f55888a098c7a9c7a30f6a1d5a7a8c1c9033d3d3e1498f338afe3ccc1314f4d802a001a7a5c13901a93d2614982629e8f1f2c2bf4f4584de3d0e79c8f4183421d3c79fc8010e4d3cf679c8f3b9e6615fa79cc26f04c11bae40086ea9e6f3bf43c24f358afe0984799c7cb1e631f6c3aa4f2f9e0207ca796cf1f07553cae79283aa9e530ea478dcf1b06c13c9e3a28f258f6a1e22791cf1f07513c8600a8f129def16c477b4f1f9e161e1278ec3a906ca3c6e3c18f1990021dc278bc13900b13c560048f138076001a788c74103e53c3e2bf8eff03e93c363fa87409e171b74784c7c90afd3c1e2c08f05893e1142781c48906fd3bde77b8f018afe3bfe3a08efd8fea1f22399c8030e653bee10c8ef98b6207d277bc21903e93bd60cb822a9de7107c122858f0c09) (q (ReplayFast.packedGroup 6 0x42828cfc71d02d946760b686e90acd465e11c9196a3371f0c3e2519985a607d28cbc16f016e1b94390519584ea067a8c9c1fd1f9146467b18440a31f16dc7c950d38b6e434a8c6c1970b0d462e22990aaa31316e42c350d3a1a60e9a119c23320a1461e2d6857ea30b16c40f8518387fa456a8c0c38122cd1d1e3a381f4a2ff115c3fe517da2120d8a3fac3c10fe945ee1e08f36a2f323042ef88bca2ef06542c347418e8207ca7f5c1951fd545d67ef9011201d45ce22987718ee20d8a795cf2b0e8945c61698f32a2df44242cc516d89b611123e5c4db0f9545ae32787f71e8d3cee79d825ea2d312a41bf516789520df28b2c02d06f5458e16985b51e9d45863e387cd0b31457e07780a8a10b136c8424eff84323bfa845c1fd211545763f18816a2b716f401f83d9076d45663cc8816901307f4404515785a61efa8aac5bd076d454e15b8682a2a300040628255006d453e0ae8161060603928a6c52305fa05828a5c5170a0945261978180a28f188c27d844ea28b0ca48a1c2b5053945063358650a27f083c846480b841e07a4405513d85a2432289dc38106f944e6609803b192944de14790daa26b0a3c0e05133864a0b7a405c80b038544c627d90e29ee713ec7b9512f8aa20602896c4091f9944ae180824906b52e2e5c5835a9f2f16fc1128f96a25319b42cc512783c6449600681a8a2470a4c0dc51218526097a88fc66d0c55447622b8d3aa23711f40705119835606a413281f704be1d540f85117820e039288ac42906f5444e0e981be9f473e8c360508989ba3c242bf87851eb64222888c7450eae4172887c489088144360f183970b4d442e2209109870212241be50d3a1a61e2a883c4890ca543361ce90cca0df41bc1d55103893e3f341be8427220544163bc8364a2070df4871839321c93dce24f90e280f73dcc1b2407780f6000403b51018c46113c226848f21c943fe1948230a1fb002401b50fb856e1a0287cc3f3071e0dea36ec6dd0e5543de3aa8260a1eb0b447a450f3871a4052878c3df1f9943be234844e8c9b19b4326480187022002876c5a70b460b0434050eb83ca1a02874c00f06e9439e007836ea1cb13a4279857c88d711ac22650e38c461142870d05f1f2542168428444a1bf16fc3f550dd83b60a540e050db84ca097a86cc3ab21af3e3c22150d583ba06fa0ebc22303ae06fa0a9c12f031e054c2be50d38dbe07c2805c00f201543461c3837aa19f087c0f850cd801e0dca865c3bd1ef943261498f92a18f0e5c1bd50c58e460d12861c39706f943063cc87baa17f0e2c1be50bd8b4e168c16090bb89821a0285cc107216f002c01b50b584de097a859c2b501e542c610b81f0a15f09940d64fa59f4a1b02856c28f038a0702855c66d0c5942a60c8818d01e51ff63fe857ea14f07440e050a58eae097a851cf091e8e3c34798905ca14307440d4509f89ba3c8a84dc2db21354276138825ea1370b741ad5099899e039284bc6910b0d4256294830b02c51b2636485f6a12718b43e1874ea12307440d2508f83a206fa400c80106f5423614781c2a1173c2478681f1041e1f1479f81bf038a0672844c7c107562036244880ca10f13741bd837d07be12241d58f8f0f8142167c79056a10707140df50819eb61cba83fc227037d41f6204837aa0f709b4834507988b609c47fa5077851e41d60e181c1041e07148364f5589ba1f04168879f1eaa41ce7869071851e07d410781c2a0df0f7c1bd506d8e8207c23fac4590fe941ae397874520c941a67a0825ea0cf3c6c1d35065833a418e0f89061838a417e10781be9e9b00f47a6505d85a2416e13081f304ca07dc0d6502f8cda1f1c3f98650a03b16fc3f6501388ae11027d2c6e71031193632685930d6a18042fb480d87be0dfa401c66d08b618b23edc1950fb520061ef83a68ffb3d6c22047f59eca11023f6c1950fd7186c2c347e589ba0b441d582630eb21e2a3edc0131f691f4e26e83aa8f83137422247b586323e92080c18902011ebe25b9012820b12dc082476f8a22407233ac6d70ce919ce36b86728cdf1b5c3374147830e051a0a2c1870289050e0c381428293061c0a446bf8daa1afa360c6d50d811aee36a86ba8d7b1b5435e40b1831602c2059c18b016519c636b86708173062c05c40b5831602d2303c6d90c0d03fe0c480fe81fb062407e41038312040a301c6d90c051d363b7874c8eff1f043d747618f821dfa391c7c10e451d663b087588e071d8438147138f6a1c4a380c7b50e011bbe3da86ee8f331f943cc47918fca1e423a5c7e50e951d263f287488f5b1ff43d6477d8ffa1df23d8c80d0f611e36406878c8ebf20343af47d18fb61fb2388c7db0e211bfe3ed86fe8ddb1fd437647cd90061f4a3e1c8010fd51ef640087d08aff1f342bf45678f86159a3ddc7bd0acd1ee63dd85668ed71ee42b343458ed60d123b4c769068905b60c2816c82df06140b740b7831602da0b8c18502e1107e20f902ea05b064c8165029832640a282cc01b06e53e0600b8f80a01f062c8074fdf8db23f7a7e2c18d1f893ebe2168fae9f370ae47cd415f831e057a062c193018905760c7815c82b7063c0ad4161831e058282bc5b707513bce36c8ef2837f065c0df41c1832e07020e1c197038506f60cb81bc835306540d441a5832a06920d3c195034d06b60ca81ac8303) (ReplayFast.packedGroup 6 0x50e1a98575031a063c0988b970326259c3598633166e060c1ac8191204e2e0c1698943129e248c498895d0a66175c2e9850f096e032c4ad896116ae106c140876b041a3e24024814292cf06340c78131172e064c4af893985a62e0a319c1f7031a063c0988b9706ae064c1a9857506b20d34359863316f607f459f807707b22e1c26d8b8b0dee2d5c5c1828305a609b44ab463386a615d40c6818f02622e5c0c986b303ee4b5459f863312b6014449c868b1261256e4ad868b12cd18ce0c6818f026206547c08b5703260d5c1a98359069a172c9448b8707a22e148bb86330c3a2e0c5c582d308b22572944c18d031e04c41ab835306b20d3426d928917154b561a985750d6606340c78131172e0d5c0c98359069a01dc92c83d9204e18d45c384db089e2e2a930c38124c14b4e26d8f22a5a3085c86952cf87c6087c86952cd81522d2a960c70d0df64b02965c5670df602da8e3c53f238d296e0b3900082d705ac21182470eda0d1409e870b1fc105ae123816b02d20d1437c870b14b54b0e475818d148a063c18f8317142a4b1457f4a298e161be425c92c28c7b15e40c682ad055628a451c863d0b414b262bc835710361afc32192c78c721a0294ec5790ade0d5c1a6865b253a1a0295fd2c5142949961568243068a499437c92bea58b15e42b7834d0cba4a7487d52c388424b067f092bf827202e295ec7091fc149961219264a577166c01c52b98f724ade3d6848aa56b064c0c68943048e291a959c18d031e29240898a12a56306340c7819112e2044c4c04a5ba01e04e47f04a239446044452d498b831a063c0c8898b022225d2957c2a5255b43140b852ab89520a6c07b52a9843244f23c4c5af05aa138482386b70f114a9e925857ca54b0dec1bf92a3870212249224d2ba54634ac22c8e0ea547115c22d8d22a54307f40ce529f830e062c0c2892d0056275a2f4c21f0b6217a25e0c521061603640b14bab978209bc5d5529d8d9e437c36950fda1fa031294dc2bd0c7a1a1294cc3d107714a5e1be842706fd4a56816842b086e17f2949c30904920832948c61f0b761a82947c3b9084a0eea946c7cd0e514a2e2148616a51318748bb5287822a0982942c7530f3e0984221826508a6039a7e7c0011f9d4a0e2a986cea503115c85551f98b6215fa687c4250c46343c31190e323f2113a93fc459088549f62328491089549ee2e083baa4f31bfc3965277a2aa150c1dc51b586ae06341a6819101e246d4079527583260644939c009006549c624480f2a4df11647b3526d838a16a2935c5790aea0db41b88019090149a60c9818d24cf0ff40524f419e82098252ec18d032229727c8c193031a028a38ad0570b6e3e420a2c14502da1c7438a52659fc21c2480352638a7e0c7c0b75261838a00e292fc0cb01923c4292ec28f01e148de2159236a4b70ae415881c0a4b3004c10481aca37b145c2a091bca4af137c2225255806200dc21a902ca4a70ac40d55251806e00c425f84350af9400615784bb0206400405b524f81020c6c0b8524d89be110a925c4c5097a0df2924c5070a0a150c24c837e8407081c101835aa48f115c922c4411ec73d8c1b14661865a152c33086d28fab1de43ea524380860ff41db5241a44a445430b523f849e47f4912837aa47b0a5c0e1512b8e061dea889c1d1001a444c0d590a103820ca4158912aa4770ccc2a98180a473424415890a6a46f093404c80c4a46b153c919c32d0d9d48c61bd837f24271504909522f87820d82916c54d2291436626d90d8a457136c22152298a4e058a913c00d03c206aa912c4330c2d0c0600681d10601488e11381c2a443147c2be430183520c040d5521f895203d2848c00d21214876332866909821a1290dc54f0da1486615f80f0a42f150c2a48450a42b13dc8715213897e40aa908d1530cb2161a7d4c3cf1f51483e2a8840d084e03bc1be520d8aa2154c2ff520b84a20bec1ad520988ba0d8a903c4430e061e92902c193032200340e88030a40711f47c0847ea4030b8409651ff8bb20c1429286b2a3fb10a42f9824f0c2d47ee2178616a3f312f48fbc5490af945c62da9170a3eb1b1433151f3891203ec14780f4a3e313dc1dc51ef8086170c1dc51eda1f619647cc51eb8cbe43ea8f4c4c10d05479e25086210899168616085a0a3cb0c3c1508764a3c7090430151e18a960cb433086cea2ab0f448aa51df897e133407a51dd801600240b1415782ae004406f51db9efa120c24384a10c42145c22847078e0e3f82057c7230dce02bc0b751d9899e1a128ebc623089d475630491d3066217da8e9c6090bf5343e28c851f089d0ba630485d885cf0b4c16b8d0e85170b9c1a382e885130a2c1a78288a3a30b4c81e51cf9eb61fba8aed15d0c0947361698f349e233c441b151cb87fa0eea7afc4d11ebd472622d8f58a38f0c7c36051c584e23cea8e1c28f091241e28e0c80f0d8146fe50c8a5102222c6a516c4fb025d28ae4e78a2d022a28aa8dec4470a0146ee05d8032a3731f343f98599215a19428d4cf090f0a46a27bfc4891efe0dfa8dbc2d703e9414e0209052a36b12a414e51b385a63e4a8d8c2d31e1d46be27082d71ef540de0049036a35b137422151ab88ae0d8a8d4d0f107553c7e798825e874b3c7c1d251a7843e3c3a8d2c45306c5468e36f81f4a34309bc79d50a1801a))) (q (q (ReplayFast.packedGroup 6 0x91c2118f8692bb063c0c98937141e01ec11f824713ee25462e9893292731074026876b0f1a0f12230c18d031e01ec351875b0f52044c28792b10c4e064431c863b01c6290c51a84b701960aac23047a980f61d6c95886a30c4e063c0c886390c76038c50689ff0a1612dc15580cd08c32ddc26f84610f521c347f0475b8d4601ec0c6818f022a045c42787df142a1a2c0c68191031e25a431c863b01c627744e980cd16ed09e60c6818f00f62784188898b0c4e060c16482d50c7218ec50e8a03055603343b2875b04f124ce0c6818f1442044452c492f925e15e41ab8683032606442ce92ba925f15ec1ac86190cee462430b47df8ade0d3436886cf09a716e4512436980f60da4595439d8af20d5c1a98575018e032c064828709022b6a1b4c18d031e288a0a2c07b031a063c57f8a3b02262812054c2d10526236203dc18d031e04c40548b3f00f616ec0c983690c4605142c38005000601ca0a2c36900f6188c0c6818f026202a459f85bb089e114c0a28b870b6e1a8c5c985790aea06441ed84870022037c13287c50f8618ba1b4c36921510dae01f83b886d30d341a9818d031e04c41ab8359171606340c7813100f61a8c5c980a9167e02bc5c287df254649d2057c3db149502a60c6818f026201ec3518b9306ae0d4c2bd857506b20d340c88049015224bc05783dd1266188c30f8b8317162e54269836906d60dcc00c80f116ae0a3c83c436b8af206340c785750322114c1b5848108821e9407880df0eb244da1b4c57b0aea0f741b48faf073a063c0c8879d0882116c0708b56873b0e044a8839d171d134e0c6819124e102be0c6818f026202a403d86a317260d5c1a98359069a064449c86230c3e2e2c5ca80af24d6134c938838108821e744a88f7d171d254633691b889a7114c22d8ff916ad02be1ab857900f61a8c0c6818f026224bc5c389390c3e1a041a6835306b2188c5c58b93166e064c0c1857503222e1423e83c10fbe2c5c5988965142e293c4e3836516660bc429984d300960c4425d8775055e02bc78683450b6e08e40f8493980f616ec8c680a8925f06340c7813100f61a8c5c985bb125e0ee41d9800112721a844a886c5172245dc5c185b116f609bc36dc1fd0db525462b7834d07f61b4a49cc18d0322188c078834d06a60d5c1ac8b8b17062e4c2bc818d031e15d40c8828f01e612241bb907906e2446c5ab492f815206340c7813100f61a8c5c983bd07a22e143ef83650eee1e8449789338b761a840cb8594925f0d5c0c6835306b20d340c88623171649c422045958b76425a054c0a9031a063c0988b7f00f61a8c5c985bb125e2e142ca9298925f1f7c49783bd06ca1de48fc8b910b2a0fec93d459580861652497d1ef0b291f7e1ab835306b20d34229845723ae2e2a2cac01d169508ce2d88efe815306340c78131170e16dc1198f37031a063c0988b870b6e2dfc024807b0d462e4c2dd819306b20d341ef87df03ee07f45bd80a9171e1f1c7a387cd0fa216545ca92910d8a2e4411683e3259916560c981910cda24bc300859324c21652497c57b0aea17641ee801b215e447a054c3df0b760d641a680a9045a18242fb869122ed02a61ef8193031a02a48e98b4b07c62e423efc18d031e04c41ef85b71e02064c0c690b103e22d2c10780a8846706340c78131170e2dfc1e08b85219606340c781310b6e064c3e786df046607dc85881f11696083c10c80a908122e42119c18f0b6e01ec3e783bd0b76064c2bd83590bb2185c11983a30fbe013c81947df8326063c4a8804d13ed08ce36f818d031e04c40c9801d169608cc0f8820f081202a2119c193031e013c0288931126607a42f9892e828716b4119407b831a063c0988b970ade0d340a187df0b7224e44b0895d00f525861a985750d65257651286ce9273257449c88ae92bb064c0c68005032e2dfc051821716951f7e2b783530aea0d34368807b0d6518ce310849d08a117260219266828706340c78131172e06340c7813117060b4c107903c80f7050c0c6818f02622e5c03d85c90c322e0c5ca82d3148a2cb4319831f0a7e1adc594842312b6467c3ef495b848e180a319c633129f174c5554633831e063409885d10c65172603d8143031a063c0988b970b6a256c475894f0b0e171c2e486331555256e0c6818f026224e45cb49578b8a161a4a7c18d031e04c44758b2d1652161c2de85b9170e2e442f085df1ef101ee0c6818f026201ec5c145cb8d6e194a03dc18d031e04c45cb807b05a616d479741478b7a051601f83d9077101ee0c6818f02622e5c169814306ae0d4c1ac834d032207dc11f8633077a051459f83d907b62e1c5c284d709b62e2c37b8b570b960bdc0a387190e9208040cc826d0506268c13080cb00f5172e0c6818f02622d5c1ab835325aa2dec141826d13fd05160c6818f026218cc0a2804b10b2172c2c3463383ee064c0c78077167e013c0258a0a828b06340c7813106ae064c1a98359069a16042c2861d17062e2c16984db170e05140fb863300ee0ee459f800103fa2dec31a81ac8c6707dc1a6835306ae0d645c58579031e15d41ec83d1167e2e140fe804b16f63e049018b5708b228320a2c2d30b6a06340c8925d0f7d050e0c6818f02622e5c4b381431706064c0c6818f03220b4c4a189231262258c4ab85330a1e0c7c06482f50289) (ReplayFast.packedGroup 6 0x4b042b34105831a21c41a985750b2a1aca07ec13b00f615e41ab8193031a060c0c7819101fa044c2878115128621c44c08a49020a059c2d086851f8628fc2c4813f148e4ad425c86d91fbe1f9c51486e7054a14c495f814482cf04ec03d80fd0226063408a84611491041609d807b01fa044c0c681151492289c230807b027603f408a8191031a044c0c9894304862924438857906ae063c3408685027e041405c804b009a28ac52085cf0b0e196432b80f6820b06340c9894306ae15e4342813f0b1206444c08243055a15d437a86f90e121df43f381050c0e290c523859b147e12e41c28fe71fc104fe2118421148e166c51f40fd827601ec2bc83570326063c10087a902d61a1409f833b256224c407e816708461084508859b1411059e0c9818f126227a41218369016d03f60c9818f126227a412182ad031a27541ab85790d0a16240c1835302ce0f1450886d91fbe25843f387e90e161cec07e81cf018e0664139828d13fd0f162cd916686d3064c0c7893113d2090c1ab85790d0a16240c886f90fce181c95d8a1086770d5c2bc813b0f521a142c4807b032606340c78191022e273419d92bb13c50cee0c68191031e01ec09d811712d2064c4968243055a108c7ef87e70fd21be439d80b7003a073209fc07b027608041ab85790f521a142c4813f0b420cec0c9818d031e24c44ea8a11048e108c7ef87e70df201fc05b433b86ae15e409d87a90d0a162403d8193031a063c0c88117125a25a44f189d708463f7c25c82c98fce09e63b08382840306340c792b3022e27920b5c13b0af20d5c3d48680827f04ec2bc8357031e04fc50987a91f8504fe09d807b0af20d5c0c6818f022e27943ad8fc2827704ec4ae813e82d305a44088102828312ec1578766827f063c0c9813b126e06344f0807f031e04ec507807b031a2784188819112ea218c0c183530aea04fc34382c90d661f7c50a86d50a7e09e419d413f827e063c09d8a0f031a27841888193126e15e41ab8183016e1be40a0820106d21a040b590230d46280c59d82ed068908060c78193027624dc09f8191200225d20a0c18f032604ec49b813f016e1be40c88975028240041b44141831e04ec507818d13c20c44431818302d60f141a282ef05da27dc50185cd040205021e2c18f0276218c03d818d0daa2cec2ca8a1482d706440c7813b12ea218c15282ab140e05ac501433b86d20abc95642018caa161a09fc18f0276283c0c68193126e04fc03d413d8e12040a09dc07b0276080419d82cd02790cee0c9818d00f604ec088894d031e1b6449985d10ba6294403b804d166908060c9818d00f604ec088894d031e08fc1238951145504f60c6807b0276044443d82f11316060c0c783530aea04f42ab84b3096e12ec25c8a5714aa0da4526929d0c7a285482a92c90d0e18e4359413d831a01ec09d811110f6262c09e82a5055e0aac51e8369147205ae96281418af20d4c2ba90230c764a44359413d8326063403d813b02222534178898b03061da43b283450e921e443f18f890e1628a40a0926502d608043b6813d1fc1080603d813b0222063452685550676180c4998193031a01ec09d8111129a0bc44c5818f0ba617445158a510096080480c925f078d0cee0c6807b0276044443d856f031e0d342ed83e514a60ddc52b85370cea28520b5c18302760bc40a087690dca064c0c6807b022225340c780b50096013451585d7237d05060c9818d00f604ec088894d031e04fe20e8423237e1744499413b80f60d5c0c9818d0306063c2bd8359069a06444758a451376257c09d833b078a156c1b486d7097604fc35187df142a0c7c29f816b165215842c486170bb616e40a08b1f23fa2b3c512823901021da4957874b028a08840d7829c8283060c03d818d148a064c4af81911376156c1b486d709760f1409d818f027e23ac35187df142a0c7c0b58b290a7e105c0418141047e253a0a0c7690eda1b940a080b4827f06444dd855b06d212ec36b83c50276064c4af818d148a01ec0c1813f1652091c2118a5b02d519d636886d30be7187c7cc413f8676064c4af818f027e2aac0258b470ba201da2b0c6d70cea1ffc2e99055047e2aaa2adc3c5067604ec0c9895f032201ec2bc835703064b0c2ad8b390d0a16244b08b291f864aea2adc07b25860f1409d819312be06444dd818d148a23ac0c1818f0d461f7c50a86d50ab62ca40b584b70c722c822adc8eb125d0f160c889bb055e0aac1b48adf0c7606444dd82af06d20a940a288eb0af20d4c2ba91ed0d650cee0c889bb11d615e41a985750c4e1acc19d82a5055e05148f6836886770d4c2ba86270d6616ec0c889bb11d615e419d80c701962c84240833d8c46161a19dc19312be0cec555823f027606444dd807b03060cf42b0855b097640641b4871b25860d1219ec19312be0cec555804b047e06444dd833d0aba400a19ec19312be06444dd833b15561c1c80c433b8c4e04fa0a4c5f3081904fe09d819312be06444dd85d30bae2ca458d804d0a2a04fc38c8149018e0cec0648ade86770d5c1a98286827f064c4af8423048e15bc2bd86e50f221f8c80783c50c0601f41f183a10bb6103458f413b80f60cec19e82f7027e0bd409d8aab15be174c594819312be108c0c889bb0af202e480186f9096e12ec3f38b2106d2181c2c4929a92c3)) (q (ReplayFast.packedGroup 6 0x2e5e3e78f3b1eda2e5a7bcc1c916972d2c3e7478fa0ee41ea1c2c3850efa1e3a78fc2d116661d563aa8f389dff11643b8497592ea1d3a5edc45723592b3e5678f4a972f42b45a34b9588ba25d25c9c381006d2e460e492a0971f1bf43a74b8ba20a47e25c3c25504e52e160189029006d2e0e22c845718192dfe1368c0c96f7418c9504b2184de2c825bbc27114112d2e7b68b46969313f41dd4b4784da067a59fc0ad0069202e0fa880b03e52cee335859896730a4c6db4b3784e23d7259acdb905a239ea4b2c26d12c907860f0827d03492cce16881f2878f125c1e34b2b806600c41c081c51fd92ca614d81c096431cbc0d047278b621c9a58fc4570e2d2c6e93c80d2962f42048ca4adf9eda4652567d12b06c92aae126835a94b713448e44a59897a11fa52bc543229529562db908894a71cbc400c7791e4a20041b04a518342293e3978a4d8ef23d6c524d10b06c50f3601f83cd0afa0fb41db4a47893e430a522c3bb076e150428c8502947b0fe41e64a3b850a0c0c0704a398b6e16d46784071831e064c0384a35a4b60d6a515c5b50f890be617c82848e33137438c4a29857603821ebc5b10f9d0f361e683d6944f0e440194a23872a0df2510c2fd02bd28567b6820f2106067a509cf470afe1fdc3bc917d1fb12846925844c941f0b44506c7cf1e661b7c8384a0b8b6e16c46754a0985a20982503c3bb251e47da502c29524320702243c5690ad6121a501c5730aee121a4ffc1d9038127a622689e908a127de0ee81c093db06440c780de93ab2754647826d19a527a628b848693c3123c1c9837c837b0a3c0de49df833e277678f872c93b30cc4368420b841608141ad49d785a216dc79e49639eda1d644b149d584de09d464249d384de258a4e3c489218526ee2db857e931716dc66549759e7e3c643e1819f06c61644316436b877a0daa4b3c4dd07512596397875712c7067c0e2913504bd25861c8837a92bf0b44666495d8b6a34124adc2d71df525462d88764929f1d6c1be493984de334249bc393126712541be49318e5e067a497c5170a3e0ee23ffc1c919d11fa62db83aa8fcb0fec1bf47df84de44823dac3fb1f990dae268836a8f5f004407247a9898603923b3c49108991d962bf87790eb61c6a27bd23107750f9627b83e51a1e0eea3b0c011222d1d6e24487fc8e9309bc0cf8f3f0e9e3ce23a3c3df22d11c6e89d8362890b0e5c8b34483890a15c42414719a1ae0ea2386c4db0b663d62385c2d31e791c1e1688f3887af0f5c2be46fb8a0601ea34cc3fb06f60dfc1db9213077519d626183788cab093c115463f88ae1164647463d89a20ef41dc463783124aba301c6d50f69173626491da8b8f16d43a34153807a054a2d0c5b70fc9165617691e48acf0e1c7d44561832a480a0b5c42502d511ae30e846a82d3091c0b44105847604122adc2b324a5155e1e892768a1316fc7ce4507801246ea25bc5bd253111ee00c847b06e511862dc91d487cb170c8f843c78c3e47d21d3c5b7074d0f160219268873b0ccc9414369a40a444a19dc2c323b10ab626091ea851b06547c0427388560312100c3d1149506ee30485a482d7109c1b84169884602d4808895a82cf14242b48506828b0a6c0e141418a361aca09fc249045504ee17f86990d65004e0098209035104162f186048203092c19481bb045503f67f480c480ff3e64359407b831a063c03d80fd142a04ec03f8117022a213c2ca83530aea1f7c35940fd80fe0c4c09d85310d1603f403d8115031a06440c7811712d20abc0c9892d0dae060c080850d13b217442eb89e31456091c177896120aa162c40d89d70d821afc2ef864513b60ddc4ef410180f604ec03f8115022e040429880fd031a06440c78969055e12ec36b81830ace1c340c68191031e040c4b44101831e064c0c6892d083a108c4ec85d113c501fe09d818d031e01ec03f86a30202044c43887df142a14c40c989430a1e03f495884bb0dae060c08283bd009a24e427084dd16922f6c03b861d0b9a161a082c13b00f60404089818d031e01fc35188710fbe285429881931286143c07e92b1055e12ec36b8a41020a17542e38a2b05ee012c7fb80c9146a1ebc2c38637148504160c681931286060c52392b5027d04060c6818f00f604ec4ea8533032624c407e92b1055e12ec36b8183020204145088141047e174c4f64141831e060c9588193126206344ea8533020a28440a28166820b091c2118166820306340c789d500f601fc35188590fbe285418f813b032624c495880fd0dae060c286850b02d2282c5068a110bae18fc12389ed13fe0bcc0a0407f80f604ec0b581010226063c2868a0b0a1628340c98931020a284407e92b100fe064c0c789310846091c15784bb0af215d405b86f50df21c243f38fe11fbe031c2c5848706ce28220b5c193031e04ec03d8101022624c40828a110846091c29980fd25620abc25d86d70306059a082c18f027601ec08081130a6603f495884bb0dae060c0b4816b0ace1bec2e989ed020a064c0c78931047e013c05c416b827601ec0808113028905a60c7850d0209059e0b492ca828b064c0c78931083a04162e88a0a820306340c98943020a040420e842314821744523410180f604ec0c6818f142a14c44ea850f01fa4ac436b83530aea1acc2dd86a10c460e74080413f8846) (ReplayFast.packedGroup 6 0x2f161af920e96e310dc9864b6b81da057428e844a96c72d8c5e28b6b08ba2f5a5b1cb7116c6116c5e54b7188ae11645b8527182e649c2996c32b24c14c96183835b04a24c92995c25303514ca6090932785fa3e52992c25300614c8e08380dea64306240c3818b030a25a400f892ca63f0c6c0b74fb985623ee287bc2d121ee2cca5c7c45b04e22e3c84e520788b6481c7a54225844a48f298ec45301c94956005810724a94c6e06f80e50a46058298cc5170a8a15f2943d28708854c5e64e8ce709c233ea907d20f262e137426f8eaaa62f3ad42708ea0a41f36e46d784db1b593e867d08d891afe136c6be4fa19f42138426f8e14a293483c2a8914903854c5600d81aaa60b39ac6ca84e11ca946ee8dd8e611b22138472851bba376137c26d8d8ea37746ec6cd511d925e4c121d6c519075a1412828c7d720a134de69b8e451c96116c6994d37a62a447469b531588ba116472f5313857603c2987c2ed261d4c4621b8616a61f0aa43b1474d8e9a206a986c25901894c2e194824f06b54c26265867c8d93101436453078c1240962ec830920494c1625e8a06a60700142c183cb076d4c060b590d0a5ff03ec07a52fd8a2e12f42a0857ca5f710cc2ec52f9860a0a0a973d2e706e54bde2188032a5eb000c21392f3885600ca1d4c3c107514bc62a8837e8cf719ec26780f501e64bbe195829ca5db154407c52eb85c20c8407c4f8f85160b84192812e92cf1f047c78966a5d3152c35052e786ea484c22752e58a8e03ca910c37306e212f49105115871e44542d152e3842e087c72e52e1832e001a96fc3fd169118de18b86368c0714dc30144ef808a13ba8abc5b522ad4b760cb8f9ca3a70e848e943e58b860f924a9c5b512a5078600b81e0a36f065c82644158b6a46da082c4150209155e2de8556a013003c8044ff7808a3fda5a4c04516914b6e26882c7026919d62668674a5b30aec14252d784ca039296ac19514494b3676b92cb8c3616ec8c652c9872e16a286dc75721b543fe86381dd037e27dc1fd83fd21fd4b160cb92c2a31f083c147918ea587170c3f552c18b6e386a8c7c2d1231d2cfe0058b3e8f7f07f43df463d8f4a1dec31e52bf8b6a07d295dc3fd06f54ad66fa801d19710f1602183c4a56718242d146db8b621b6a958c27124cd4abe268927e9fef170c7fb4b498b862d22954ce8522b63142952cd050b5e33c294ec8070d194a6e0f18012a53337fc2d68e04a513007465552839c3e16b470c51d3a3a616cc6ee52798b5e16cc74e52778b7616f474352758a961b32277c5bd09dd171e35b85c6a4d718242d352698b661f3a933c45d21554996857909ca4c30acc14e525f8b661f2a929c5b1210548c601b803304aa079a911c4951445172e2d685ca9f33186c7cc506b88ae41ac7e1520383ee17628fbc1c522451c3e3878f609ecb11641fe924307760ef42688f64a3eb16c495451f187f20dfa7b2cf6524fd46fe3ac91be9ea70b549268f531e9147be280807aa3db0b4c26d87a28cef186433b507385a63c248399170a3d709b412f875920fd47967ad927e98570f046154b8f971e034a8edc5b50b623ba27f4c5791fd147662da85b71d993fa62ba847d1fd1475e3ac8fc2a3ab329c2d68ca0a3a716bc2d68dc4a37f115c7e144ef87da0fe42be83d509de0ee238ac3c103fa1c52320c26516761902524c4571491421e13791649eff06d412f47cb89b63dfc3e546fb8df60e048434f638b66136c7b74bdb8a4611fa37dc4571ec62f6a171c34d0aea0d4c17186faa377137472d51b9821e03da8d6d1ff0359202e169880aa3470ff48b44fc19f8219c258dcb1b033d467e71d801d19a1465600e8ccaa2fb152c36846778cee148423f49dd93ba2d1a8b2c9630f9d41161fe8f0320893d7e7af83b4a2bf0ff41bf4fa99f52198a8a5c01d1909172e7a387f70b9509269028248a27f3e2c0b886e98dd2206a89dc459254944d62e18f9c8cef19dc320512b803a326a88fced9081233ba850c01d19cd28d6244880486031904352847e84930c0484781d1214207040d58249065228d288dc409218d444e1698d9aa2170ff48635105803a33d286bc01d19990f362e183cca15b37ac0a2c01d196103de07b8145215a45a42a891488d33170434c50cb8b860cf2858c3bd248542be3a787c3215542b68b480f701420512854c4a91009425e00e8e36a0db08648364f559e12087c78691b68beb0cc42fa921a8b4316dc16884dd1eaa12241bf83df0b4244fc7bd4295852a27fa841c2d11e6642063e781b7234503de14d84a922ce070401780f6a0ff11647e15071803a324a567c27508ba0f04567506383fa418a835cf6d0eb2274a831c3c1100241aa81ec5b7141d3be610f8ef8a067101c1fa857ca04f20042bf4b9784da2e5a811c4092549259677f8964a03316bc1f18f2ca007128c7fcc40506fd3fde27e83b89fdb16c44a74fe983220d4c0c78357050a038a51ec5b1141d0f3651e84f509da0f327f3c2d304c5089e4028409044e488c83f916522bd3f7e1cb90868ff33d6c3fc4efb85a23bea51ec3bb147a0ee2249c493144513de194822a878b0f1427b4fc38f4a1dec5244eff88b229324a7c459129e3bfa31ec3650c7a110a4a7c381129d3ebe10f81f49f53199c196921a89ef490c1fe84f69f0f14043504f8188b6110a7bec7910f75)))) (q (q (ReplayFast.packedGroup 6 0x163c2b285630686177c095c2c90c0903f62db91a080db0084074806d0042018c0c3818b030a24b494f884f0052030c06089cd01fa16242c7859113c6049e4f28617099e17b490840fd830e018c0c28021031624b401489cd01824a7c07e8187030a27342b2856306860cfc0e682790e7103f60d784f703662742036c02100c6061c0c581851e0601b4015837a80db24b4077893480bb03a4010c06300da061c0c4818512d203bc010883d0316246c00380fd12da094c02e810184e640a41bc40fd8312061c031883d030a25a40368021000e062c48d80fd086a04040628351049a25bc0f4897102563e52080c1870312018c41e818512d201b4077832b209a4bc40c040fd8312061c031883d030a25a403680ef0042001c01b810112de07a44b88fc50aa20de2010c1870312062c48d85650ac60024010802312d625cc5b889770b1e0b2420f406d830e0624031883d0316246c0c28969012e023c0778bca80c703f4031806d065606240c1812705620c0c1ad9329034a094c05e8283023e0554093830302a10a0e0c0856902c1069614180fd00da0c0c0c4818b26520cac0c182b106b61b8c99281a485070c0c158800d00160a0a293c11f0301049e185806d0bfa049c07e8063065606240c1852702b60d6c08f815102ab04940aa824d0dc7092c01845fd81fa018c0368355069e0acc2fe8151170917f60b9815b82b6002c98d452782422f5a1b7c12502ab055400341a59242247c0f48922824f03f4031806d0656060c1838127264a0c1c0a8c52923b9049e1aa820d001a156a07ec0e900d9018e03680e9001206240c58063017600ec40e800680c70024036832b0312060c031806700b6030499481a506b6054409280fd25c2210427b8126834b01b4031932900b6019c0048189024a001c77a81559082049e0f48842824b211c0034063801201b419581890306062c8a68031103a247c1598101124207a449181211f7648ec0c0800704ae151c2a88063007e24ac2fe8929124e24942f183a317a501b60c4836f030a0494036803d001220fc0034125831606140c4836f123a20fc0368155001a156c092897b04a63eec0938189030a0dbc0aa800d0ab6062c48e812512f6094c0c1830706b60cb42f8897d107e01b401681e313063f2c14c80f316e209cc94a91e9131a261c4c785e30b162f72092c155001a06140c4836f107e01b40d281251302149c98641a583ee0554006855b031606140c4836f123a20fc0368183034a0c0c2f8897d03d204944c0415586160552293cfcb02010556036836f030a062449e852712f6055441f812500da0dbc0c28189127a149c4bd81550316247441f8183130207a44be85f10566049e5c989832052049c7e84527860e08320aac1850312062c48e802112f2008c4c1800b001e00040c1893f1282055417e8303130204d44bf81e9033625f45ac86e3246e263421b852713124bf41bc4527831606140c4891d06be11644c28ba509f2149a4a0c189030a062c48e80231306002c8ee9229128124f60c5818503120dbc48e835104a609344bd897d03d2260449e800f0016008c8ee893f2452260c4a0c523130a0d7c4c4493d80da06140c4836f107e04921b7c10706dd24ee128820c8dc70d0c19f858f0dc6107a2f8c3291555149e21883dc86df0dbc84a451d84a60832093c127000d0dbe0368009031606141b788211f690dbe03682b506de14740a8818301823eec1ad8329030a00f4004904d212207a4435451d830a21a4826436f80da062c0c2806710424132036c36f00da147400480bb0316061441080068a3b0c2c5bc436f80da06240c1818b030a00ec2f8836f123a02f4048897d03d2260417e8fb917ad0dbe2f881f700da010c01d8001030a0ad428e80bd017e0244014802b1f7624ec293810702b605741818523034a0dbc49e893f06be28fc0f48a2e927f2d0c0fe8ba0927b290c0f48a328a4f28c40f48a408a3b01b401d818b030a14744a28527020e057228ec185031601b42f8803b16f20bf44a181e9127e027c4a38043020e03b40ae894b0a4614744a48b6b129a10f41d18bd08be301b401d818b030a17c44a0893c8be301b401d85f112830c1c5bc45f180da024c0c4818512f600ac2f8493b8a4e05741ee80d906e517c60c2818912f603b41bc406d8be2041c2f8893b003e01b44a0805b0182264415a8fbb030a40b40f4909190e2001a816c18510d2001a4c8c93b128217c400f805b0182264415a8183030a0d6c194902c932317c449d801f1282030402d8185068e2644816c86b000d2646970822a9283056c0ae83510ae6031249dc93b12820c2c0ad493b8316061449d93271285250608385f0927701b400485f1020e06140c5893d03d224fc080893b13220c0c4a081a5265d2646294815e80db062c0c28307132220840368b798a5205822f8c1890316061448e85f113230c1c033902d0ae605822f8c18b030a062448e856506860cfc19b8559030625ec993898103d225f40808329049a08c411589790bb606bc91c835b060625fc0cd81cb0e6e42445bc88150fc20b5c36091e3132217c44c65239830a06244bd82b1247225fc997c19b16f20b445cd502d80ce40b2986c1e912f92f5e5eb815a81fb02ec06080fca29b00c4159932497af453400580e49797001c011837881fb0cac0c0856d01f9) (q (ReplayFast.packedGroup 6 0x194985479780ca44723c0c065140d1df603293188e77019497e46dd80ca4a9a0d2c065034913be03284ee8d33019481943cd80ca0f321f2c06507c91756032869884170194105420380ca080a2bec06524a115d603292128adf0194687456780ca482a2b1c0650acd155e032910289ef019488044e580ca439225bc065213511ce032902a87bb0194810435b80ca3eaa1acc0651f8d0d4e032857c869b01941ad434389123f62093c06507f2049a172c06507a20dd41b6800107120e1c2ab84b70a3615f2171c3fd22a908262d7909e83a716ec96e419189a206420c9c1fd0dba4a820c8c3c120ad063e2d98efc831b07f478f415380164b8203dc7131ec101c613789de80cb074c032807102a62d02038c4f700e2158c032807b03a606340c78353069a0b7c5db8bb3173a04bc1e081fd00020d0a038c06500f606340c78353069a0b7c39d812e80cb0d6403881d300ca13dc5d9407189f213f4171406583a60d640328b4109a206340c88bb70782415c3c387a100e203cc2448a5d03262e740fe834283270d745dd83dd16c2116421f407186b206340c78001025a1a6c172406589a2064c0c6818f06a60d3401e812d09ca01c41708bbb002213f45b08065176e116403b85b7077a3c72038c193031e01c4104807286b3074c52e8bbb0ade15d4281847309a206341ac8191236a03cc07885d509120a3c5e184450f3a1fcc87f8bbd1fb24b2c5df41d394ba074a3b5c1fd1e5d1cee1a9834d008a0b7a39cc26d13b91cc600080328dc70f441b84605832e3dd22bcc0030065074e0e9873123690e2e00580e083a71b8c0c7819103a6181400c80e113da114c132818d032203c4079828f06af12247fa41d38dc615e42ba84810e76074c5ab856316e60d4c1ab8287032606445ad826f0e72115c8048b6483a72dcc1a98357050e06340c891b501e203cc2ea828f09120ab45ba81d316b609bc835825f16ca1d443f98fd916de277c1c5926c83a72dd40c6818f03a61104222845709a22d94097801b008a01940d641d3831a063c3ce87a50fe61d647ec826316de0b1c0e9812d000206aa39dc73b04da09c42b18ba88e771b8c0c9818d03221cec07880f3051e122412f87571eb6110422c900917991cee0c6819101e2470c0794739831a063c5008a37022604447ae46e3831a064492e91b509ee1b8c398d2cb05c51b8e5e3857906ae064c0c783530aea06445ec847d0c0a2db4143909d04e211743ab8a0112b21de41b28363009a0e049398b448c0b15e42ba847d031e064407080171fd113de0c8819320110b8e171818d031e0d4c1a684f705c2011409642e38ade0b8a2fec61f08ed17560c681912555173e1f1821f207115ee2db81f080cb01942b1d20523690b9617284e509ed1566311847685cb15bc1a98575069a0b9227fc5b922ed13de2b783530aea0d3417084ff00f511ce2b783530aea0d3423944e5831a063c1a9834d145a4802172c2e50a0a01ea23bc5bb22ed01be2d890ce80cb01941ac8353041a064c0c7847700e6001401e806f0b76161c037856f0aea188c280815288ef0d641a980090419107e79581f080df15bc2ba8505083d01961ac8353041a019403792e106ae064c1ac8191006600c41cb81e688e70b7c8f743839f921174398420984120e0a20fc07b0af215bc0c683530af60d3423943dd8af2063c2ba819113da0384140847c870701bc1ee83bd07b20e0a1eec35d0af615d41d083dd00de0194970841e82a715e42b7818d06a615ec1a6807b02a60b7a239c15305c9107e2ba857b06ba0e841ee806500de17542e7820903ee0ef41a6847308ee04fc2fd83df083e2e649688b4e88ef15d42bd835d07420f740328193031a02941de857b0aea0d741d083dd00ca07dc1ef8f91041e434a239c193031a0d641a6822d014607dc20f8ba7259e2d3a20fc1f706850e0e0fb8ba30687064c0c88b2a867f11cc23b857c866f1ddc3e8862e859314a40b1428381da00da13cc51f090109ce2639098834b06940e1832f06b5094e00d81df265600e20e7d2370071073626590fa834b070412581c28307130c264844c82ab0b5c0a8c2d31af104ae25e81278a4215f2082c32b01e902f61b8847e80db109429283dc80c71dac02ec7b109c9008601080e900ba018c0c3818b030a24b4990884f00da0244003406d830e018c0c28021031624b401489cd00ba02fc05e929f264201f42b2856306860cfc2ac89d1020a278c0368797024e213c03e83830f021cec0e6821907d60542093c589024e185c4ed85db07d501b60c2818700c6008402e9321253e062c4968029139a15942b1833f0f4e1df403689db02aa04ac4f386430cba27942c8867280db061c0c2884f031601b44964127909e16242c8812682ab1df40318187030a2744010818b125a00a44e6805d253e01f42b28563066e15642f3812b0c863e2c40b879907d504ae1c185890b2227942679152820b061c0c289d1031624b42b2856306860cfc2c78105039a086409541058b1e213c39b87e1020a05464ed806d8126001a02ec02100c615941a1818703160614036805d125a4a7c0148b71139a278c2c7815113b609cc91b825313a2273c0aa87370fc2181a0aac343067e07340e7821703fa2cf20a8c58f031606140c3892d0aca158c0a889e7065a0b240828ef313a2176c126823082a3) (ReplayFast.packedGroup 6 0x97c324862c96af09c485791208ecf1e7c3c2906e88cb0d1c1a8822a82d711943b34015828e456c2a183d9002a1b8c0b58375098a3eb41a94b4f84de07f48344b458cda45825a1c1fd0af52d0610c9184967b0ac414e834705092cc61e090668d734a5c1a9814f07151a7600c837106e6109419f405f86ce041c80482530862017c062833f094a00640838929006605ec05f833e89db13b434e8353086617da26cc52b0d9e136435c8b2c965748f414b832f01e1038608380e501c2496c5954a3b94760392595c30305092aae1a8835505092a56005810701c203940a6811f050a0ac40784a8fa44613ba541d19b0c591e5e8a780e08abb1e5c22744778bfe0dfc35a9106841b11dc10645558d8a16fc2fc441381020c6c2aa855d232d0fae20983ea94bb1b54176868b1f45295e29f808d0bce44fa3a6cf8b0e9a0882521c3170a7a05c2118c34706a208c2520c543081928fe19886ce946f119c8744a33a52617621dac3b500020dd2518c4a50fc128be49f85d48deb12fc1a945678642159a1a0c6f50dca1c243dd8341020528b6160834c88df1874237844c943b14ec20986e69433095c2cf9224942f18e434249998a623e9228ac31102dd144e289899901962a52289c0cf01922672287c50f0a26285c2858a188a2714342888a1c8a1f144c28a850f166128a621e852d2571281e1a9869912f528067e78fca93db147c4f3c42d06a514d626782c30d010fae29a83ea838f196c85d41418556071a03fc07f0d2e05024f2d2e31981278e3048ffc93bb099498e492fa51e127c1fc844b125e1b72347c68f03ea1ad4107901e93b7132c213835293a322d448085e112090dbe001800506dd128e251837e939f20643919262939b000c0188435006d26466548f3d19892186016800305820adc16188610ada15f407a486185860adc07a899105860adc430499185860adc4c7c4c101e926362528352930f22140cd889a90c300b44c3835285eb0334064886085e30bc417b82f5151d262607a89878a9a03c24c2ca830a2229f24b7c197056625ba4c1c257005a065c0ca84c3057e0d4c30781e69303065c930497f82da1ba435f42458db209143b145398a7214fc487497d81f203cc1909142925b00141458323125925ee252837e8cab19542fb4979897e12944bbc39106a525ce016837d092a1a624b7c32d053925b6125822a92d300b41be837b0a9225361f9835291f7065c079914501f122962c2844d0a82113a446c58509320dfc2a18450907b085c10c81688d5f10f45e4845e8d4b06540cb802d0006001401482bf0216079c1a98251084a01d22c5c0cf019a20f215dc19505764be2089c003000a23ac08990908a5310b421785a28a4b225444b858b111904160828180805b148401643e991e2179c457402d805a25342c28003000a160c0ca85250a3614a41ba83b9089e039c3558959120e1a9445283090d4e00140ca83e88d4b14940ca802d00060dd44a6852901ce161428d844f0d56256447d8861000a07dc0288079185a1a94016819517fa09c461246a5805a25342c28003000a160c0ca85250a36148429483750772234422788cd01ce256435286af07d33e841f4813292b334ac7048e2508ba349a4a5c1951c0a0b446c44865803a3322431c2751801216e27082d711d500b6294802c8fc734641368da68ed335841368e828d631d1417dc71302350b9e0ca82fb041900b6173802c8837000c002802900e50b36166826d04ea3a52166cd6f04de35120e3c0cd1fc100b601686b10006001428d85250ba601e442986a703fa0fa4099896b10b100b60e386a70006148429283750a36218c2c180050772161422781950d6217641f48251026608349078073129600b442d41c7929a16140018197000a160c28d85210a4a113c1dc80e706ea0b9c42b886110a2217443186a703360aa4429830907d204cc42c91bb05da071c0e482cd0ba6219436c841b0fc61da43558b628837106c30342cd85960b32173c9690a361a9c17382ff07d10b9e4a680030a42039c353851b000a04cc00185210a4a0dd42c180050a360ee42c2844f0d5625b44b882e712de239c47589591a22115c68a49719a9a09bc6ba496f85ce23ac27084df1ab525b61368275019e3a0c74f8da709c2241a4b4c0030a4214941ba894d0b06001428d83b90b0a113c46688d112da04cc46286a7241e1aac4b4496d8a360bfc35383e9800a3e3a167c41107460fa2166c2cd059e36aa3aac75503e525ae4b58c5305a230824b5c2d705a630524b4c11512d2115c48d4969822a37841698da692b337046e584db1bc125362908003032a0c1429486ab051228a4142494b90c20d7c42e4949800600c24a3c04b009a22824a2c0030069250e34382e0855f0abc08146e1822a1b824a0c77b1eda1dd478681fd16f5056e1bf92970a860d4a030c001020e037c030830702b524fe0028f8c927b05cc079493583fa0682496c12f05fa0b82495cfcd1e0a127c2ab89370a86248494b84eb06a524a608380f283b307540ec834c924f14a4185815e924b10941cc8370924715241b884250fc124862268a5708a100ee610803b194d247e1cb8034923b136c796491b9b9e0b4c6d0484181be038413284531fe9205e2e183c480cb113403292e68be301942f847e180ca488219fc065067d04ae032812a8f63))) (q (q (ReplayFast.packedGroup 6 0xfc7f5441d87f20fb400c833f0d3a158c1ba43c38d1617aa187c1070e610bc6310918884e71444139413d8c9604f2164c1c303cd0b0e1d983b7008a140a139c41906be0f0a066c18b0dcd02c606681950162032e182863a816303340588861000609cc50b9116816303340ca819710c2072c00180b101960b0626782c081972184016868306a6196c32e855301f102c60668195032e21840e58003016203ec06582c1899600da065c2c301f606540cb88610396000c164802d06a6400c30b40c98192032c46640b1819a0b0c01682c1099e0cec1a984a701610b060668195032e21840e5800305820b2612c8030858303340ca819710c2072c16180030592197c14c82c101e608ac04a80308593218401685851312487433c835285830b0c2e9886105320d3417f836e8397095c0f340b18b0a0b0c334864310c200b433c863906a614ac14c830f04b2093c0588829119e233446b8845115612b4074831d10da493c52b871f11961eb42a1848b087a2342058c30f049e095c12c8235005a0d4c29585d3000a065405888a91132230441d884d05e6066c154818b01d2028c440831b249e020438e8b510ec502c636a830f04ae096411a802d06a614ac2e980b1113622e444288b7104e210c17984ad0552062c074886b063e0d143bf848c81631b54187825906a208d401683530a56174c18e82c901d2008405882a905e21074179819b0582415439b881b039608647c5441d90d2493c41242f185521b5438e8723261e20645b286bf1286227a058c25704b20d4411a888305e2208c433872101021b9405b80b1083a0124025888f24522142187c6ad06990bc612c82571046493c43342c9805a0d4c97880f2858721840cb91e90d0619ec33f42c18daa0c7480342bd8daa3e8a13bc511096a1eec3c8876e834f005c0d441418f8618aa066c0cd12ae186432b86590281061e6a18d4908ae34fa0a0c33b01e904f618c86c2827730b45bf8c4e819b033433f863112ad03363358355069e0a7c16182bd05820adc30b85c50ba2174c2ed8587034e18c4984867d0ae212ac26084c70d6604ec1b686870d22188c34b8141027a061c0668ae114ce2b945748af315ae2bac57882ef061e08f420c850d06be14b421e8bc90ed903361648277160e2c245888b0b136e033458742c995022a345438a771516265c066c41906be03343574277847a066c164827716462c545968b27163a10f41af8e0884ef096c1878b9f1bee38042ca827708ba043c06380c9124e287a164c9c5139226f44e5825b06be37da0c3c189136e26b44cb89bd0336096c5cd413d830e0b2409e82f108be192c5d58bde88bf06244c989b1136a066c21e8ba485e30bcc29b86d505e208f4301850f15fe2be457d89af08320d7c066845e8a1f1b5418991c1261d0bc636a82f10d82206440d9055046e143c289850d0a222a12289ca7f0a1629ea287c6d50dce287420c8a7923fa297a178c313063229a209ec5370daa0bc436088190a1e04f45328a630a1a1064373450f8312157c2b289a1134e26a41af89ee827b08f429b82f10d82206c36a905505de04f44d142f186260c64569413d8a6e1b0409e881485931b54178823d05922bb457389ab15ba14c4286841903120c4c177876c85e31b545368a7d130a26545448319083206244cc42c985e608f40cd82c915fa2c344d983130a62062452e42c98daa0c641648b25163226e4298850d083206243b642c984b637dc7008dfb08ae11048e78628830f1b540c38b0315c62cbc4e08b1314e60624066823d033609da0c3c6d50a6e061c56a8ad914c2269418c82ef047a06247d14187830e29bc5358a7113e629d20c3c2f3047a066c178818716020b244df42f1960a270c164c1890c05061e29b843d1c4e2e943258af7062629720a0c8110282143c4f582c90a260bc40c387b9133e2b143708aa88f731b5429b89f50832266c3dc92bd133920465518a9915922b1c55e8aad156a2b0c12d843d06be39c20a0c14105932a6c5578a9115622a944f98ab282831b54164899f157e2ae45628a970312144420c853110220502164c6d50a6e27d420c82c9018e27c44cdc4190daa0d7c28889ef13362a840c4845e93df14dc36a83190c962f3c7de42c9859201244f749f5956e2aec54e8aa7152627ce21e864b04b63a3a4f7c5370daa10644f789f1953e267456083190c9606242868fbc93df10645b1876f0a223df24f5c9eb13e227bc07189f90a1e27d44f9831908322d8c5e1c6d50a6e192c7de463b857a18ec1424adf897e130495944e584ea42ac0e48adf0fe1126e1a9856b0ada1394311849a977f0f241a9449b893611425dec3ed21a12eee24c846706a52ede8cd90aa9767125c5d4c4a706a52e9e1f883b69747114c2254ba19402413c17e8162923b16cc48e4b9d89123fca4a6c40512991dde016837d252e477c1a9471b8dfe1ddc38d4b998a4611f25c9c1c1231e06fa5bdc15706992de62a0850496eb16d48e6407780ee3efc4934b73886217625b7c6231f192db60b2848901f12dae02191ca893b12743afc4510dbb113428bc37f252e150c28b86dc8b2b0bb412d85950ebe0b625b2c23d05e60d121e6c03f07992d862a1842506a52d6e265868096b3003c492d0c3219a292c86384bd0a3e1524492835284bf115c923826f06c63f0c3bb87590fa2) (ReplayFast.packedGroup 6 0x31c2a6804d08561b4a297c353098614ba369c49506a516460c3845b08ba39c22c5c0c306a514be06282550af914760ca83090a390e660268097018e0e641e4c4bf06f50e6602680c70a9a00b405f8352809b031c075804c816702cc8ba86f311ea242447e878d0edd0bd6414917511a50b160cb8be717d20a4c5fb4169897a05a2026c04d0af105a622391bd08fa0f241b84121888e3eca026c0c70a9a00b425f8353085a10cc2c185d9005a031c2a6804d01d616140018309041a09442be404d85ea031c0758583000a00b41ee854d097e0d4c21683b70b0a000c0398075060e0134090859122661ebc8de86a0809b000c00280c70a9a00b425f8353085a01d4102843300e60c1c024804d0cb20bd4075858b081e0f7439883330d260d341628399030201f405380850bb61b4c39b8169122a212c480852f11f91cde2c58839103a20c4417852f897614bc34146d3906a05a448843998666160c2a6819702e604fc2fd84a90da50c9611d8247104d01362c18005005a031c1ee854d097e0d4c21683b70006013403a8861018e153401685850b061a8c10590bb038e0c940ba84a11f0d013643082f5018e03ac2c18005005a0f742a684bf06a610b41db8433081e16140018197032a1a1c35185d914661aa485d81c70d0a08342fd80a70cfe190c2c48399069608d40c0812101be013217ac0c701d6153401684bf06a610b421980030b061a8c2ec8f9b0af9032617a80c910ad196e32d86d28e6303bc063470f87ea0dea373c8db115a179c46f40c7a52e00b406386e394460d4a2c5c18b03122072064c2f5019221122a9c19725dd031e0638553064a0bfc0bb82de8aa716142c185470aa61a8217ac58b05ea212209dc5710276218c61246af832a4b622c8c121124d01463578051114101360268ceb003a3952026c003000a01cc0ca86e30dce16441e0804d1c1a355475d82751051164647f88fd0a761642026c195078201347068d551d7609d442b46e790be20c402688f88dc7065c5f9801d187904862c285830246048435046e1832e1b822c6c9030b1a2402370c0a1045d1b1e0cb832b22851aee1958980810b065c19780848b23457435d458f8b2224542c788f68b2316342c888f48d8709442ec40518d5e014442946af8d86012c35746c3903e013c42e46af905e01464a3805110491a7602781688d37000c15f80328b3b0acc15a89cc8aef15dc340859c8577065c2c1842b057617ea34bc24b0bf61a4621285d88d070b3c28690c08c1f0fdc0028583014e10dc2fd459d8c1e0e7c2d14085849608b2041c08310d602144104083811a020c41341cb90c2065c0ca859d039519160018437086600d2063d297018d18c604087b68577093411540c7818e03e2086c10d057517c60cb8005045a08bc12680a48b9b000c0cb81952461031e85980c7065a00b40cb829d01e61b1c189431186220d4a29cc217043e398a288c539032e144465d4539832e085c10f8e3a8a27001405f80a28a23086466844e3825e0b7a256c8f10c8a23ba211c8f1118207a4454431382160d4a188c10b01e50aae15c82f8818f031c07c415b886e17da063c0c70b0a160c07982b502da1a84079837d099a00b40ad416d832e18c2066c19712f9031e2c28003000a1a1c32186690ff60dfc0b68879110214dc36a80c710ee12b4155869b21220c4c35f8819091a150c0168b6106a621cc207842b0a22033441042ab895a220429b85850b061a1c350887b05fe0c8416f850b087a043c27192b70f65031e0b6888110f214dc1bf87fb0b0a19a4321802d000a160c31c84c7018e1a8428982ff06420b7c240812f01b203ca063c4c70c721b540ca80cb10da00b400180050d0e1a6c2a18b612122276c1a9887306e20c4c17684290856280c35f887d1042031c409881b048e062c7c4905520360aac42780d9107d05b61bf87fb10c216143348643005a1a1c0b680f3099e108c18885390a862d841a984cb0b9a242c7db810f0d05173607984cf10c218e42e68a168a73190c2c286690ff621841bf816d065203cc2678423062200b400285830d0e1a8428982ff05be043c09786830d2d108e194802d0b0a160c343840f06a6150c35082ff05be17c43d8810f0d06245c211883a8623161433487fb10c205b419481850c86160c34383110d420bfc16f87b1021e1a0c4878913122e12b428586d914510c462c28453089a1fec0b680f3099e14e40c2837f0c8600b4343869b0a862d841a984290996140408786830d22243c47889170a2212b418886d92339132e0cb83ef07e208ba0b6c37f0ff61614016858302da0bfc350854313b60df2246c4cf01e505b629c837f0ff616143348643005a00142c1868706fa132c4ed888d0a861a8419082df021e04bc0798683121e230418d816d0e3e1eb424684ad0d2f242c31c80d909011a4643988ff0d0714e418f897e8cff274433dd1790bce178c48b45cd9252173217cc19505f1197e1fb83528cbb08f415e411382260454088887a8cb31b6436b89148caf1b048e3853710f118ee0d885e3198518c6190829c8c570ccc05546038a3215041a944eb87da0d4a1cdc39b20b21324019446989d611a422545c580163f2a2cac3d11f621b8a2b8c13b04e209bc5fe45658b5a3ebc10f90510e7d157e3bc8f5b1491144e31084508a1f137c387924c88bf)) (q (ReplayFast.packedGroup 6 0x1ac03380a910d622d4457831705b6071c0fc811701ae0a7c15082f90281045e44d82f3022e0aac0a041f980ce226c11a823d048212dc44288bd03ca4c420e3c8af009a020c34a867f04b2431c9884117913600140558003032a0bdc179885502820a2455586af02962e1206bc04d10d614f40c28687057a1a5446040a9809a04fc041806b1692019c063802d032e0654343821f062a02a406b887510d208dc08b886703620a8c5d88e551bde0f840fd82bd06f622042a583da822f019c026886901061a1c12a84b7053e218415f82b910fe20fc0a086d703120bcc3b1880f0a3a1a5444040d7843e013409f808300d6019c04688a301ae045c25b8861086a065c44885a5036216347314117843e020c0cb819504aa2aac44881410362066c6f740d7809a10dc12c8617096e21840f2841b0b5102a606b887080d70134063802d00d60d9c054808302230f6c1bd40d7811a2392054c0a900d60d9c002804d0156019c063802d032a035c6558511192e226c43588af022e07f445d8be922b646f4280837b086613da06bc06b000a0134055806701ae04440e3889b10d622d4456853d062e06141778197032a0b4464a8c93169a05bc14881f92189071e0cb82d104323252088c8af11ca179410c8197032a264206bc195059102a60358005009a02ac0338195058a071c054811101ae0b266508cb31a020b441378261113e22bc79881eb1e8d0446002804d015633442888c97059221ac08b86931175035e16480d7114607a445a40d78cb2035c43e8915114e237445e81850a7a0c5c15382ef046e4ab206bc1950bc6226c43588bf115a0bbc12081850a7a0c5c153825b068a18dc455872310860a240b780d702222152164c8ed115e178c47240a98b0a065c33f86651942334466180a91a05071e002804d0156031c0ca866b10c2071c33f8ca119a232cc68082d101cd0b160358367009a031c016808307b60b2416288610982071c34283350b4e09541a642c5859200b4063806b06ce013404183db00ce10d42d1813f07320b140a084398d5e03c2164c305069e00b4063806b06ce013404183db027e019c0a082c909821a142d38435805203c2164c34f06a206542d182c907320b121edc4bf086a0d4a1b3c0c70b0a160c2a092e8858b065c29c8195115e261c12d8dfc80d7013403380c70b0601ac1b383db058a176400280ab0006065421c807916e2020c0288be917ea2f945f189d717d910e60168003000a0bf451082df02c20d2403a82f9086e0d4c25e87a8858b0f6c035804d00ce031c2b5854b05fe0b7c1a482c5094e1a02162c67f0dce00b42c28665058a28840838988858b0014055800300f22dc4041805105890f6e03580c707b6152c2e8867e87b701ac02680c7005a08340ca8431085a10bc33f83270cb60b7c294894506a20d3c1644367809a031c0028583076e0eec34f820b0cfe10bc301406b80d60dea106c3530417130c07841419156232c046886c81cf3ce413781410e9d01ae17f80c7097e0134033802d05be0d241a582f90416039c035836713da223423e406b809a019c03580d901e1039e0028067005a000c07380e502c208340158074841b0e04002804d0156031c244858500d215d41ed8083089e1bca105c4bf000a02ac244802d0b06057c03583bd085a15d480283530f022294105841b0105082e6508a0b19d6259c67a406b800a02ac00180792052020c0288bf280cf0134063802d0b0a00142c1820d0416019c03584bf086a0d4c2a0854b0d4204bc1848f95083700ac078413f90de236c04688ac80d701340358003006e10e41cf85cc80d70834105806700d6030c21c846101760134063802d0b0a065c00285830986106c1a985490a82152c1db813f0d4204bc2e983090bf63e5433f83990cca3b3c7318e9319fa374477685b70a7244f2230c0c7005a21842608ba923d110e6106820b01860134063802d0b0a160c2e985a70b4600a40f284c106a615042a586a10ace03c209fc197027e08ba105c0c70006082c26184bf00650e7e15980f08733163c292413f832e160c09f86cb0ba617da105c04d018e00b40cb80050ba60e64105858b073e04fc23083dd12d1107e2db841e873f031c01685830bf615541ee86a321d90bd610c8ca885bb0864662420b818e174c1cc802d05ea0f742d186a3055a21840e3800300660834002854906a61094039820b0d3201340168197045e0cd416e810714410bd60268197000a029411780830ba60e7c33f8cd1032a32cc1cc8589041a01240fb80030d46175c8ad8d0100e6282c1378f1f05ea32840a58288873f174c063802d0a960d4c1cf85d708710e7e01680c70a960d4c1cf8399809a065c0ca839904a2079c15992188733031c01683991319162e052840b0cbd14768e386bd10fe191c437420d8bae174c0ca804d018e12242c28003000a160c3518a330612147410680a3069609442c585490a82152c2fd86a10cfe251416f8381025e25245e088a506ea1bcc041c08310ea20c404088b48de7340466f924719e9162e28e80c7005a162c1a984c3097e15e22c5c58506120834128851d07310f26438882b010222ba1ccc003072200d2026c04d079214742c1804d000600b4063854d07320f24297843116e217621e4c04d018e1534016858b0de60f2406347318b9a17442d146f3805a) (ReplayFast.packedGroup 6 0xf5c36f806e80d748fc0df40699ffe001c019803f22a1019e1368cb280bb16dc72d4051865e0ca4078404d85a21ac40fa404b8d46012c063804d00a213041e3405180a2019c0644051809a129c063404d80d2019c18580510096176c02680c7032e160c0ca8687016201ac08b80830a5615242a080ff0bfe095c191822b0c1217440f3805d05bd01ae05a80c680cf0144025804d0d8a25bc90c80c700961b14028896f0a9601a4033804d041600b400180050b060d4c2bb806b0c220d4412582550bf60f7421285cd00ea02a2058c861217501a6028804b009a02c403486c512de03c2034c04d00a202c41cf804b018e01340288111016201a404184c101e20f1c0b64083805a00142c18353017604840cb808281770fdc0ad858a81630444028804b009a031c0168197000a160c26180b10052162c03489830bf2020e191896c80d3031c2c1854900d2020c05d40b180a2012c033804d018e00b42a586cb0d8a02c41a94111818e044408b80b5897e130c0268051009602d40788197032a0acc56f81e6822f0d9c064c02d01920d4a088c04d06ce01440258067018e00b436586c5130202c410640b584aa15e2058c5830162184434b40b193024864035c197032a15dc0f34051832a01440888051022e0134989405d80fa043c02e887311fe273c8e340518096176c033804d018e00b40cb85830d0e01441ee806b0ada14ac2a0854b06ce01a407f85ff0646093c4f185d1069a0b7c11580b1053e043c03e805d016a232202ec05d025605bc39087230f3220643608905059e244a02ec87510f6143416783a300ba1e52095c18506720c7c18b89051232244c46f84110d060ad425d884c816b21cc45088ff111e0614179831f0cb901ae0638051097e00b4033858306a610b497d4051809601ac30680b500a2012c02680c7005a160c10680ff8a92152c2fb40b580d60d2c07f804a80d7012c063802d00d6130c05a834700d20d4c07fc003006a191405f82ba816b031c03584c3009600b42c180ff069a1b2c09583530a9202d2095c04b0d960322090c5f9085217fa07fc10900d5032602580670b06182c34885f68177013406380050a82032205ac36701070c8c2ff406b80a2020a034c2ff06cd014606380030505012e035805106aa0d2402582b505660d3c06382ad00ce00b42c180b500d2176430b85a907ba431a034c197045a0134063802d0006001405d80ab018a43f42be80690aea03262718366817700b400183dd006d02d6028804b056a0acc4a4407983fa08ca035c0510b3a012a028c0c700961984033802d032e01441a5829d094e03b424b83530006160c30a806b0bb210b401940518096019c063802d0b0a000c2c18195027e0d3419083670d42014403c80bb06f6109405a40bb8aea4bea03cc3530256130c51d4051827e00b42c1858500960d3419086a106ce0ca41868117018e0ab4033804d00060144493816309fa01e42ec8077086e4c4405d840d218d01e60cb81950aea174403485a303ce2512028c0ed055a00b40018005025a01e402885750e6101e609081690e750146001800500f203b401680c900a20d4c25f80330a5e01f42558003000a108c1b780ff0e0a1c740a0886b038e42420a0c53f02e101462c185d90006001403c806b0866014209fc04b018e01340168585032e00142c18347053a129c076849709420d4c17f830b0d4204b4280813f086210b42bc413f876e0f742158578822f06541588111860a0a12041c04d01e101460ca828900a2000c1b88c01181a302c60185b10ae23d1c46388c90fa20d7c317404b805a031c02580830a92019c026820d0b0602d621485d88153041c0b14083809a031c0258549005a1094106404b80ce0134063802d032e00142c1804b045e17c4052832306ce0834035c43716e5012e033804d000a0654055806b021e020c0548117113621ac45a88ad104e061418b853d082e08fc0b787210e3a1b9405a804b10aa03c408888ab05e60a843b18b5516a609bc5a84117810601ac5a4804d00ce050416380050156045c09f4141800a02ac09f8141025a052c08880f0838f07a4434414b918a07a444e411186061aba054c0c7005a02a41b3811081af086466f40a9809a01ac041810f05b602a414f8861029610e406b4117822e0014055851114163cf20a5c2c7000a0134055806b1692020c505814b027e3c3a0a5c0a910c2020c0358005009a02ac0338141113621ac45a88ad03f222fc4c382f30a7a1b5c15f863710850506288826f022d035e002804d0156019c45588cb10da230c44e88d5027e061418b853d046e1b5c98f871d03f61d8a054c08300d6043c002804d0156019c0cb82f9096e095412c80a901ae045c09f826f11a6232c461863b110d04fe0cb819505ea32ca08bc19705ba340206bc89b10d622d445688ab110a22f40c283170a7a0a8417982450e3a05ba054c195195614444c388aa810701ac002804d0156019c063802d010604fc054851110d622d41bd831707b6152c1b384a305fe07e408b814b05f212dc0a08259054219ec06b414b800a01340558511018e00b404183db0a9623041b3886b062e22d41aa829f10c240a406b88bf00920f8c32392a88153013409f806b000a02ac001819501520b1c12d812d02820a2455583030d5e0a140a582b9170902a6026813f0106))))) (q (q (q (ReplayFast.packedGroup 6 0xb400184f1018e0d4c23992f6818f160c00283bb09e2163a02cc04b005a00142c18147049e016410783cb0a22031c1db85fb0bfe10bc2a283530b1e140a063c059079614441278147009600b40028543018e140c2c784668797051c2c183c480b3111c00281470b0601641db83cb049e111c016804b0a821244281405980960a2c02c824f088e00b42a08503115e16740a3444780960a2c02c88af049e051c016858506fe150c265850314220d4a032c66311f5016602c837f00b2012c12785430b0a00b436e850280b3093c0a38059009600b42c280030a82140c2238065096e169406383dd08a21676265859c8b4b012c1278147005a150428193030b3b12441a94451916622dc1af88b0849f051c02c804b0516093c228455d899e03c2228c583000a0eec025802d0b0a065c1e287e507f20df4288822f13b622ec4578fa90d161b34460424f828e00142c1928f00b2012c145802d032e0f142ea8bb3049d0e962c280050b061574228414780b2012c14585850b3a16440a389210b0a113c25e804b005a065c3198699129a093e93a8511045e230445d868b115d051e2ce8591049e01640168197028e17241ee83a50e1e0fcc2d243a580b2093c0a3859d0b2200b42e483dd11e6012c14588eb0b820f7c2da80030fc20d4c25b84bd120e0d7c1d245c98b8200b494b86e28b8316742c8824f00b216140cb854908a2051c20384050b4b144411788ba8b23012c01685430a09093e025802d049e22342828590849f012c0b3828b1b3e093c16288ea8b3b00b41bd897906fd16462c28f04849f016416b8d9e828f136c2708da080b3012c02c8c530b3a093c8ad8543028d093e0258dab049e1644748459d809636ac1278e9100b2314c0168503028e164652a8e868b1f16140c184910b1b0414079424f832e012c720802d0b0a160c00e8cd7111a3c141e2850480b3012c2c78e7b1496012c2c78e7b1b560ef4025858d032e39040ca8e050006160c4928e97003a2e4466b872f0e560f143778f251e1a3a1c02c85b7049e415a2c7c04b032e39042c7801d19ae00b491186990871163e2c78197009639040ca8e05005a160c00e8cd72486488c74386990b6e2004863872f17223a5a2c7c04b032e3904002858307823a1c1db801d07fa335a2c6c19503fa3812297c4571505146616a8260898f16f481242e387e20b8a1c3c21f043232fa1b6c36d070d11b62ed821913c910de21b80a688cf17041db83b907de08f2231c04b16dd0e269718cf486db118c1c4836c870f0e1c5de858d07f214ba1c3c3770b021134231846706fa0e1c8f8835286e7006423683728933146428f844a890f0d4c26084c71f4d0fb6236844a876b1144225861d090d0dde1da8499091e0f3c1f6837717760db21dad0d10932123c1e78bbb047a0ed22c6cbbd047a0eca17bcb6b05ee17222bbc7450dde3c5a2bac04b0fd50f3e1e78bbe8acf072415e43d5808a0f2c2de804509de0eda1e5c5bd07aa0f2c30187808aab184c85e453d85a6159229cc043174d14be51b83528a5307dc292c5e90c023e7a1c9d29707260df223dc38d08f514761078414894716d44a043fb87f6128c1bd87e5097e17041d984a509cd128e3da84a30baa01143f285410a36140a284c4a70f8d140667d801d1cc113b600e8dea847b13c411e44e787aa0f2c1a944e3966a12de16b82d31b39129e3f987cd0c99128e1fd837b0fca12fc2e08a2f09460ecc1ea843889470fec1bd87e5097e170427a84ec892f088c502834c88c3332410b8e34887f30b422b8c2688730dec1bf84a513cd10d600e8cda87270e4c1a9442d87ae108e0fe8f6d0dbe419215bc2ad056e2d6c1be441b968a442481744018d0214d44c7427986e609e41b8425184a228b21fbc4dd0ece10fa1f2ce4f09b639121f0c01d17dd0f6e00e8bea878f1174272438b820e0e2a1d6c55f13750e7e80987f91fb10e6e132836780160d5c925847d0a464c8a0a9c153038a0d9a1ccc55f23f10d0e3f9834286df041c187803704aa023c0f383490572149c06f4367837e041c04843578016445a126c10725ae067a048c001006e00c4048824d20510d168f0923506fd0d0602283e48673157c2bf433580961422197c26f0b6e4592191c453222d0c5e950906116850c0e1e085b7060220040e28745037e083c5a143018b6e0f0452992a085f300247f242f78862180a17ac4af17850ba62dc82e883b307640df403da272010401e8be685e70f8c10f8f7a85df19b48b542e388020d4a16fc2d70ac90b7600e8e4085b7465471b42cf803a327a164c01d1c710b161628e9109c239f2162c4dd09be3a1a15ec2930e710aee2548f7080e30a4c03842ab8b6a16dc75542a3938e1ff2141cb171f0109661138a3d1d49093e08a81f2849742347f34249a50e0352122c357218509061de8718847f007466e40d7847e035c65e423f842e087c724423d89ce0d4a11ac04b21bd08b6336916f1fb108ae25491691252041c106c5510209082e04e912e83f32fbc0fe8cb083eb003c7b8838d260228c20e3c31d0e9905be0c4834080ff146c03f416d8c4e16420b4c45b16ad056e2d992d2829716e498341418b66436209fc00f073504ae18f81408243003c1244117898e4b1a088c04305c503262df86c8818f150c1d640b5801a0922058c6210939020e30d830080eb) (q (ReplayFast.packedGroup 6 0x100c20585ef06b2164491988ed095623ac11d853300960a2c46c88af063602142ed806500fa0164001800502e21c7c39087090e96088414881b1111600a40818124814b001403280a5015602142048064814b0014025828b00064244032807d032e029405d88d902561c7c384832911f60a740768861024a23bc25d82ae81770014025828b0006424418f853f0d6a02142ed806500fa00b42c1864b0c8e04ac47488ef0e46130443088190226162c05d809906a6150493d80c6814b0014025828b0006424418f853f010a176c032807d227d021604280a506fd029e02580050da2276431540a5810a0194025802d0b0a02940538fa90cd217d42a7921b0666144c2ae8352814f029404292ed00960a2c04288e9014a236408688f10c9614dc36a80bf014e019403e802d13b62384257815f05c60d4c2c880e9081e10ac214842511d622bc41588ed11c6045c0c582470a1a3fea0afc085099e03d2086c54f0d9902fe025830d0632486c47840a780960a2c05288ef014e211c04288e911b2192415384b100ca016401680f90142025c457882b031602fc0748239016e0b8c08688c481d30214025828b0b0a1644490824f02be23aa05fc197032a37cc10c8e30816f1b5c13782691f81029e04292fe814b019400180a5012e0cac07480a7130200c2053c04b051602144748003000a029407481250966019405088af0656486c478831d0a6e025c41582390aa201f401685850c863ea44ed88e1084202dc378816f101e1eac35f848b0876135428188ea814b0214079810b00ca00b434c408580960a2c042854b11e2019403e800500061534848812b0e421e642a488e5014a177c476854111d614ac2e888e308220e8c1f340a580960a2c05388af010a15242a685f1065223641a4854b11e200140019091063e15042b58583005a1e04295806500fa031c40c872302550216032802d092a0d4c05f804b051605e405388af00ca00b40018005014a0214075857c82f300b424a835300960a2c05388af13b223c4032807d000600142158429084a1b8441588ed2122045c80786f10e3a04aa08bc583032a045a053c065005a001410780a701de02ac1ee8972814f083c032804b0516029c42384c301d6044e01680050156144c2a48352814f012c14588d9062a083c0328059005a16140ca80fb03120a94078898902f245f447886d5092a0d4c05381130a0a0a4c0d888eb111614c40af84a10cca3e8410c82111f16206c82a82eb03f6094444f415f8096057c10c8ef109c2376a0afc2191db1044e025828b11e2083c032802d032e029c28288eb260a0fa42f088e5085223b2053c0050b0614e41f88431014d023602c804b05a2246a032c065011a00b4089815f041a03ca0afc5490da5044e03292f50119019604680650aa20ee2032c11302be0234025802d0b0a065c11785f509960ffc1a984c3099e0192089c15f022602341c48313003a0582189c04b051600b40cb88af0792085c10f842b1b2a0f2c1ff83a511d60d4c6c884c309920c4a1c4c113011a0164025828b005a065c6538c9505a622bc10c8ca107fe0fbc1e58353074a23ac26184c9193a0c4e474843d11cd057e089808d00960a2c0cb8313071222bc1e98c950432057c65043d38626012c1458389115e02341e482170856093c24885108713012c0898466862702340cb815f045d058602c804b032e444a0afc40507e6144208bc0491465044e046805900960a2c01685850006065c16883890626164428888eb0856109c21288e106e2238c1e9811310b2045c1e4846502be03642278bc511cd045e025828b00b20b44189808d0b2223ac1c48511085610a44768427000610941b888e307a6045c2ed8005212214cc08988590a1a20ac12386d90316103c01685850d3a227c183815f02c20364024844f11ce3fec9078455262d045e415804b032e08bc45783c901ae045c1e084e1107a331a1e9c389077303a407587768627023401683890b0a0c4c0c184ea86270e2401684f106250e2602c82d1011a012c145802d032e00142c1856b0a92150c2a8849111d223ac08988590a8e0ffc1dc822f115e0e2421e88e701b211fc1e9815c8713065c23683888a8f012c145805905a202342a188eb0922093c2a3885b09be42822a3c08d0922093c025828b00b20b442a188eb003a33c426e93168a2300b418943cb8a860f2a278c04b005a00142c1856d0a064a3a248c585242d119e02c819705a6329c223c01d1b3502364bd808d005a0dec33a89768797012c01685850a06060c1a94117832e0e1c67540c780960a2c47580590b0a065c7c586430526191c8dd88ef022e113a046c04b0516000c0cb80050b06031c0468447092217fc23388e5212222bc1f484b711d64c14025828b042e0f2a25bc04b005a151c2824491832e160c11780510ca9119e22380c70b06119c2ff8450888f012c91d80f323c203c2046c0c70096160c0b280f301e20eec8f084470bfe0234228846780b2012c0cb82d105a637146cd8ca704320f8c45a445180b2012c16882d31bb9111e0cb8583045e119477a87b10bed0236025828b11ca160c45785ff07d202341e5cca119d6216c68243bb809600b45bc424f8096059c02c828b032e46ec475814785a2444a063c04b005a00142c183bb018e140c52292e4818f160c00283bb076e) (ReplayFast.packedGroup 6 0x19e43be406580ca0dea05cc49f0ebd02de5238dba81670b4c95f40ab8b5a050c50a87ce8153187449540a5a16e14d42d44097895245a4115809d125102567f989290656082c1bf408d893e02d47f9892906560a74042c27d244d02060e28b4480e70d4c4a6896080cf000c17c4059843e3daa025c26d163500d626484c5006500b606081d5006100a624f844a800b4a8479f8a2a8007000c1c880348007000c1bf802d000a130c4c64005800600a400280ef06fd00a60028029005a05dc36980f4800b00a4025800500ce04bc09a82fd00b1019e01680f3006a150437a405985c20c84078403580060dea010c0671919000e01a802100b200b400180730a921304979835280e70df401ac059005a0f7404289da804301642678029009600b400180050b0600842a480eb06a610a4212842b006a01cc09685d905fe02aa01ac02d00b2133c010854906a610942148583006a0c1c2ec4035805a02a42c1802d00b2133c010854906a610a421285d903ee025c01480eb000a023409a84d10856103c001886107be065c0ca8049040a00d40f38589010220b44198837105e12d405d8095041e107a040c04b031602042fa80a5048e181c80880b8814b242448b88f510fa23f436a853f04ed020605980bb10fa020445e408d805a016426780210a920d4c21584250852103c075800312462184014804b05fa04a4170892d061a0c9c8b3849f23d216240838a5902c6012405d8909122e23d4488887d117a20dc25a850b0daa14c40c2863080430164267802d00420d4c042c085011a0bf40524021816e000c2158035084a0dc4214856d081e041c02c84cf0052043c025802d0b0a160c0ca85d9012e0c2c84a80cb089a1acc12880490d4a19dc18681750b1223ec07c832d004202ec486891711ea21f445e8837095e1b5429b808108261eda05dc3250c0e1f9c37c8793017220b4419876f105d02de001842b006a109421480050b06065403985d9061224ea052c029000a05dc2a1812e812f109421480590096160c31c9024811b00a4025817725d6021202cd223012e00a4016805902ee0d4c2158579128a0afc04b802d005201640bb83530852168c2158425128a065c0ca81e70b061b0a02cc097005a029402c808506a610ac0468944814b025c014802d000600140528085025a0d4c214842b0b4600d404b802d032e06540f385cd06a21a9405440a5812e012c0168197032a02942a48353085210ac2d1894503ce0d2c1a882e081570b9c1a582e0814b012c07c832105fe0b8204bc029005a16141ee842724460d641a9866302ee0334042409584e60d7c1c2408d88561a6a042c029000a150c2a8813480cb123c34c405980960d241a782e0805302140328029014200b402c83dd01e6133434c405980ca25cc014c37b012e02ec01481c9218e0252014c0a500ca0014014817b207500a60528029015615ac0168438805322440528085017600a4032807d00b206541a38349069608a4194817f066211444448867011a096c149829114864894443871f0b12166c14287a7112e189c33740ab911e00142c183b71122029429580850052019403e805900960b2c16882d31b8a0e8c44983bb096e15142f888671132176c28a86e90cad029e89b80e4814b00b41bd922312ed025e014805900960654168815112950256014805900960b441698dd6811b225444c85df112102160148065000a160c042808d015617ec0528451014e19fa046c065080e012c04a8097005a140c45d8029012a025c0468065005a1a6492588b7087a125445c409780ca012c01685850b060f1434c848f1241025605d802900ca102410c8450810b021405f837e810b02dc032840900ca025c04a8085017e00b41a9810b005a012c2c28fa901ea154c1aa8393251502fe032802d012e025436940bb805201641688160816f019404b8095000a02ac05b802d06a612fc4b940b7805a0c4204ac065000a029420380aa810b019404a817b0396019404b802d0006021204bc005085210da04ac065005a0014055869909821232042c2c106a500a6014808521520192014c08500ca0164025828b005a16142c1819500520e744788095115e483430785ff063a0d4c20180970956164441588eb031608e405d88d901de154c4748921053e21841588fa111de12b405b88c48177012c1458029073a23c40428583012a17fc03284030b2223ac29888af012e20ac11c818b005a4834307835309560c742fc86d50bb601640cb819501760a4c14881b11f16222c40a881b0396095c3d3905511de19cc338858904d6079c15c88c48177012c1458029073a23c40428583012a17fc03284030b2223ac29888af012e20ac11c860f241a176c03e802d038e093c323848711dd0256025828b0052019405088e5012a20ac20b807d0006001405d86c70aa61aec0928861111623bc12190008177012c145802900ca0284472839d11e202142ed807d005a236405d80bf06a6477c470849511d204f48ac83ea817f012c1458029073a23c418c80650142239404a882b082e062c29d80850b0617dc36a85db00fa0014219842f11c20edc47184b711d6143434182f5097223a40758846817700a4052c17b00c900a6025828b014a23c40148a3f0a9623ea014c04b051602944788005000642440428065005a22bc05580a30a26))) (q (q (ReplayFast.packedGroup 6 0x4a62db8128825700ac351805f02550486090808c82ff071408641218242155c6d0815f1b960adc137911521860e5c86380ed094a4acc20685071b921b6c60c406580ca0df2090c5571afd0236046812102fe361c6cc8db71baa36a40c4815f1bbd06260e480c082ff05fc6c98d771b1a362c0c4818b82be365a0c4c45704de4a0452687ee830b4a046cb417f82fe36c46bd81c91b3a01c40af8db482ff00ac05b817b8b6e1f1c3e7815f0e663db43ac817b039200745c8819d02de448c0f48f4882df000c0b7417b9b461f7c6e940b78b6e057c05b4121824205e66e681718c4602e2090c08d0241058e0f481b88243000c2dd8121067a3642090c15f005604842dd81630b6e1f1479f8171052609bc8e2819f1ea2345c0e28dc7093e00c20b8c0030f8a3cfc6d1801d172205be64b8f151829058e001833d1b95048600185bb067a35fa046c02b02be02340908db702c30eb46ef412d803a3292090c08d02be00ac090812d1b6a35ec6c68db31b3a0a4c3ef87510fe6430c1cb848922824aca096c02b02be0234090812c8287475c3ef412d805604ac2db81291b2a362c6cb825f025a0302094cf470f8a3cc478c814308ae1f7c8d58da5070204a40e2926a8287376400e911b194504b60e28160825735dc6c18d850b6e00748bf8a35192504862d7805f1b6a35ec6c680bf9e8e3cc43ef8d9c80bf16bc05b8f471e6202fc3e387330f8a3c647a38f31043208cc02f8da7235624dc1c0837d0aaa1294089c6a706a502fe6c58d9704de02fc85a40b786723612046c08d0aae3732046c15f0056023405b40f1841e11da05bc5571b920e5c959926b03ca1002046c5af0006155c6c88d7f1b9608cc6d081fd0526471400e8c191a2a044c64e405fa242066c891402b80be02dc14d808d00be048401540c788b609c4932402b9b8602dc147808d00be00ac6d680c71b7a03c46e0839f09120a5c1bf8d9f001a4b8404a820b1a2603cc07d8b8e818f02341b4805e816f0234853805e811b07d46be8dad016e000c04685ab025a28946e040b79b5a35f406380f11b82370c01582b7016e36f42af87ef02564a0205bc02b016e07140a140b7816e16c40464161870249aa078c08d00be16d49658dc4818f35f46d68161038a017c0e180c71b3e00ac07880fb020e344c22c804a81e303c491680f4818f023402f8227018d05860e0805e811b023405a805e811b07d4046415f80063e62046c08d1b59050e0608d9e827b1f3c3e287711eda1ef42298641033d04b6015805f0abe1cbc3ab89d31b3d04ae1378d9e82531f3c7f78f6d077a06740fb82e88183115c1378a4d1261023604680c11af90496229835681d3077407440c18f9e3db40cf82651b3e2d2c689800b0646030208bc1bf0382083c1478143101a172a089c0111e25043693581cd03750236015808d06723702046c1c500be02346e281bf041e3c3c1698d9e81d30e5c935408da596017e02f82bb011900de00790b9006e042c13c405f811a03a40158d8f1b86367c8058a4b0a3e2d646de838d00be344c0b48dc108e2043424483790d3244aa086c08d01d200ac6c78dc31b3e402c229838d05263fd422082650f3a4c5439981c52246007464d907d043236fa02fc0031496402c02f8fd681d3000c6e18d8f1b3e0a4c6be808d01d236f40e487391a263f5c075c38d01d503a65ac808d9b1e36b404680971a2600ac22c8a4d0afe007464d90a9018d025e00180971fad02366c78dad011a000c0068dc31b3e0a4c0158007020636f40748dc108ae2d5c1cf8d1309120252074c003001a00ac0038dc301d2344c22c810d0912007464d880512a236fa086c00d052600ac3fe8ff5088209943ce87a503561ccc3ac81c5224607b47a44103801a078c863929b221a247c0498b7081d30a04030828c811b370c6c78d9f052636b40158d7d011a370422b826f048a040a066c26d08b23fd2046c0031b5a35f46e18d8f1b3e0a4c015808d1b7a072439c89df1a2609940058fd7020e0394229847908ea0334074838107221dc41b1924506a61dcc2448ff90e661f346df91230bba165a074c30f01d242e2066c0cd25463fca046c293011a186c8b88dc48207000c0158dad1afa36f46c781c901960e0422b84e51a2603be7eb80eb861e42e406680e984aa0acc0f340cd80063f5c0058ff31faa12941b740cba3561f5489440c78b6236fa046c0032186431c1cb8587091216ac7a387f70ca219ac2d185ed0b760232060c765005502fe8bf86490a5d023e001858680b73fcc494832b053a09f403081e08063000c0058929020e3f5c7f9832b00622cf414e808f01be0d5402d8b848177099488b40b7837636fa046cdbf0b96371203bd129251a067a015cdbb005643cc6d6402b805602d401580b71b76363c03b8dbd015637040468dc323ce145c319408d9b3e190c0468d1308ba2d5a055c61d0dba1c9203bc49f1b7500ae6cf80b71b76000c6de8d7d093e02fc6e0826f01760dfc1ef837d01621d7c6e186231b8a02ac6df9223044e08947fc80730302126407c80f312520a3c012802b000e344c83d804703ee01da05fc0bb0c3a11bc8c68d130b562e5a05dcd8f093e000c0e480bb1b8209bc0cf87291e7e0df43e687c5070216ac2cc85870cda18846e140bb839218742378d130e720af41478dc30cce19a48f392971e0a) (ReplayFast.packedGroup 6 0x9941368453042a094661087611a3906262db818882f316dc2bf8f5b10020f04526845902f230841238d1c845702a401d802b259616dc10ec57f0abe15fc40083c11b4e3074526916508a609943b087e2816f02a46bd843b005602dc6c48fa10b6649a42bf8f470dbe3c947ad8807075249fc6088d0b002208343f48c9307be0f8c6c181550d1d02961cb80a4815302a40b0c0f7007502a601d802b015235fc0b08dcf24d21b7c6d082158b66202a0b0c15f1b9616dc7a387cf1e623db44e98da0815305c4054803b0056378c2d98d871b524594137826d1bbe346c0b086f682cf16cc3e786df0f8e1f5c10f8ef920320f8c1e140a982e202a401d802b02ce08546dc8db10b66367405c849f1f9a18741ef8db51e5a19b413784d117462a0a10ac12b0055076e004800683af030c51341679b02362493486df1af216cc8cc820f038606fc05c828f038a187420d8d84827b13a487740a9827a02a401d802b148e36bc0b38dcd1b9e368448d81d7068a0a3c0e0826f1b96099c134828b171a2e2449b829709b2076c6e486090b7217dc355894c83b716cc35b91870b963c2c3e38f0f1002135c3f98215043a0efc32784b10ed9075e2d99041038507062d982d303820a3c12e874f0ea63cfc786819f20c246620e0c5b30382070c0e2820f033e1cf48cc41b183ba4b220c4cdab0b9e325a0b0c51b249104f6054803b005604f42ab8daf1b9605846e486091f2e075c86e86a9069905862db8da104de0f5c2bf8f6d100206840cf83bd03ee07147cf81c1037e437435487b0827b4b2c01d40a99afe02a401d813d01d2360a09ec02b007627846c385571b1216cc08b83d70f8e076c36f87d70d02173c88a8c9313c224ac24f9015140e05542c0859f0932480c0f940a9815235fa01dc1f5005604f40d88d9b0b6600ec6c6818909b6058430c8d8d02fe136c6ca91f92032056c7ad83c124fe304c01e8d0d0022001a0c4c0b11b2105867b78d9682a31ff479b83bd08a6439a09ec13d057600ea09ec03b005606c4128826b027a05446bd8db91b6236746da85b303922d2c137827682a300ac0b082731b56375c0c48de0827b06c4135803b0056186409e8d7b1b7236c46ce85b303921f145a587bd1a2208ac8b3825507022cea09ec03b04a206c4135802b02a209cc0158dd7039218648b3838102fe474c09e4151887600ac6c48fa10b663d1c0a8929c82c310ec0158d891f4205846c242778afe3cec6888f5b051e2e748b642738e8e2472135c485007509568b484a91f5109460d8803b005616dc0588dcf1b42246c8409170849f0724836422ba15208aa123c0110419000e00192c2848b000c7f24069800601a2121c00305e108ee00185c48473000c5d042278006403203fc00300fd08860018a008423000c7f1420d80063c4a105c0031ffd08160018f9c83f7000c86541e7800644d20f2c00309a5078e0018fd683c3000c82641d580063d32013c003004d07360018fca81b7000c06d41cb80063ed20e3c003206106ee00190168373000c79040078006001a0d8c03b032f000c2f94195871a03ba0bfc003231104b62298bb6807707d401d40bfa4d643ac959405f8e7a3d5a01dc02b00be00ec6db8db91af6363405f812d1b6216cc26d87c51e7e49a43ac8d9d03923d645a3912108a634441328356825b06c46dc40bf807636dc6c6805f1af636bc0158db90b66291c6d881c90172127c1be861d07022d146da403b80be00ac05f803b0006378c26d85b31b323d1c2bf87a11e4a49fc1d48d1b183e0044789812c8077017c05f802b0076497c6cd4179923a0f7c781916c807705e402f80bf005605fc01d85b309b615fc79283a91e8e1e8493f87c50f7a3c6479f819507020d841de819703923d440ce859704ca07dc30081b9027a16042ec4197832e368a0cac19506f906e60658771183a346422987608077375c0e4802b1b560af468e85b7000615fc00e8fd710020f0401d40ef800603ba0bfc02b02fe06c62d981919e8e1e840c8419785a63d3a0cac48922d906464e3916c82ff00ac2db800300561f3c3ac8dab224209b468e90c71fae0f7c8bd817b803a00ea0bcc05f017e10ec0158d771f42000c6c485b31e8e15fc3d08f2524fe0ea46858c1100223c4c83841618b663dba05fc05f017e361c6e6802b1bc616cc6cc8a471baa36a40e487cf1eda3d445a3826f1a36127c2378dde82530f047f740bf80be00ac2db8129017e03f46c840bf8b6e02fc0958dc7039200743e7857f101232747b68c19033a07dc81b83bd100104ae2db80fc817f362405f91711af104a602f802b025236446cd8d770b6e02346cb870b1b1504a601585b70afe291c00e8c9d10020f04090cc19021b000c78a40fd8afe3c947e6849f07be0df43f4838109a21dc42298028817f0a4c6bc408d8c3a02e202fc08d00be02fc6c68d7b1b6207246db828f005616dc0af841b1b6902fe05f8129017e017c046802b016e0a3c015815f02f6365c6c984570b6e284a05fc17900be0234015815f017e16ec147808f0c46368407e8dca817f0a3c6bb8d7f1b02000c0af8d850b6e00748178f09192612243c28f1521c60644608405f811a048402f8d7b1b1a36dc01586a31b6a02fc2d78db3021a07140388d9c80bf017c094c02b0d46058202fc02b02561a8c02f81291b2e36546c5817f0181)) (q (ReplayFast.packedGroup 6 0x17c6af41b583fa15dc5a1406596b20192064cc4723263a0a049cf25074d0196010803b0192024c01b81b52236431c1cb810d043a0fd4032852109ed08767578c5703fa2d043a28f5b02be0934102c9d71d6106d6010803b0192024c0da85570b6e0b444eb8f4f0b76057c12841b58192155c86383df006e043488d80931d16312410c83c103fa434a089cf6d0dbe1f22064c1130042032401d4189900a127c8548eca8227008404985571cf9024e0498021040a00ea049c0210076024c064c2d1006e446c77b8397021a319c0fe823302be459c76b821d1db103061248a4d1f861d5c3818189018206d485a4093804200dc01d80c903c6431c1cb8093061d03265ac82b1223613740648e75218e043410c83df02263112064c5b709ba043406483c105663d9c22c8d468193300422c80c8856716dc0fe83a91e4e2d02158cd411cde116415890231d010ac62d8829f88b20a8a066c20d18a903261cb90c309120fda052c1e118a900de00e80cd004200dc01d80c9014a07540d982bb17ed032601080370076033400e80c9052602940ea85b71e7606cc152826f053e11ec5fa40a58042033400e80a516b2033214fc1d517c1033601080370076032400e829f019a07840d98bea819b008401b803b0192007414f80cd03c206cc7b98bee819b008401b803b0192007414f85b7019a06cc152829704ca07842db81af17c20abe077800b020e0e04153d17301c903360f080cc852f1f3c14b8f3a854b09b45a581b51e7503360d990c3050612242548be117ee0a4c06641b383fa16dc3e788090dbe06cc2bd429f99b20a7c67482a51ee6339a152c2a517221cbc3bc8f5b02be2924676429f853e155c673429f99b20a7c152c1e117d90a7e0fe823319d608d46768b4f036a030214bcf6d036a067a148c72f00c71de47ad836506c61104221852d0a1a12bc20c80628507078c863839704e70c3c5c390b881930324010803700760074667898b03922024141411383fa107a064c021006e00ec13982910c12032449b90f902250a4600e8cd10b5e1f3c36f821916860a0e0f08be884fb07dc1de904b0a4909ce0109194849b39c486184890f8100de0b8803684830d44555931a820b188c782849f020e050c27981048287127c494413d8c4604f2061c28f16d900de01b8021003a339c0af8ccd13ae33da05dc009218e430c48f854901861032038ca4b0482402a01bc02100e200740a18037015e137405d8cdd0b6e07243518ce123921f3c7ac8c871eda114c008824c817713742db86a304e600243e78f591eda114c31f80bb1ea109ce7b78cfe806f008400e814319d2072401b8cd919960b4477b8ceb046a03046764143828608162db8fde828716ec2ba8205199600dc6768cef19b2115c0a140a5835e33a466581c9071a03bc8b38c89057a33ba038c1f5014900de0cb8cef1996057c6768071038a00da120c45304810296139843504e60f6c1398021021e007466c84dd014a33740e486a319c20a0c13e8c86814b16ec2ba8cc9040a33841378ce3240e01c464381c501490a1606f8b9901c909ce139810f004209f602381e284e7008400e827319162fbc6738acf02be33da139c01d004209cc5f48bed17c209b426e927f0f361e9479f875904f909ce00e8273003a332c644826d08b23d2c37f87010e5a1d5c13ecf7f033d09ce26e83c124de13747b486a3191d092622c84571ac107ee1368248831335843b48f4a804307ec0c480210b8600741e28cb08313205c0338021031213f45a48ff70ade00740fc83fb09de33d449b821519e506260c48021003a07ec64e402180ce008212ec3fb1b65008640b8273004209747fb804503c60ef400e8cad04d2320422c8b8a84e709dc12ec25d20e2008640b825d004209f413942779fee09dc5a4427d808a003a13bc3f9079e158c499402180420f6c0fe83fb003a08cc66f402184ba0a1413e82771fee078c1de801d00422f842ea845917162fca010c01d03fa08cc2ea8c8d004211647ee427784ba09da13ec25d04fa0a16022827387f600741398be284fb078c432825d04ee3fdc1de914b08b20d943bc91f9003a17546684277803a2f8c2ea827383fa08cc650425d902e0972135c39508e509760c4825d003a09a61fd8cb284bb494c12e42678d46256212ec81703124a2212ac0d7227a338a128c2051dd5093e00e8be882171254085858c8313019c40b83fb0312170c0fa801d0aea093c66f807917d5093e00e824f0abe1cbc8fc8bf303fa24e40d0424f803a340403c8bf4845709bc1688f42843b0a4c5a742158b62093a0c4c18902e2205c10c8f6b003a257a02fc5b103fa017c0d041bd838a20220c4c3fb102e05c488241798086078a0b0c26f0db5054622c8128806f0e3401b412182423272096c20f0379003e0078006816f0e347b8837b09120f7c0a840a984de04b201dc1f502c202dc054803b005605e40c4925f1b7106262db92cb1b6a421c6ce4179815208ac01d802b02f236a46f182d30382136c38a826504da307c68d8011041a329480c8ddb052a041c112802d16f505e62db8179042a062410e8225123a0f7c1bf84a50d9e060480f86ad092d08562db8dab0afe1f3c8b28a4d08460994136845304a106262db87cf0dbe06246d282151bb906262db857f10020f043e786df0f8e1f5c0c49165149a) (ReplayFast.packedGroup 6 0x127c03883a101e200ec5238ded1cce3f3405583df05a2138482391af0f0e1c44798811d1e72021c66240f1893e01c42db8a471bda399c169812b1c8e07542358c3b01e2399206cc92b0c42127c94b8fcd217e2904206802902ee0ed47bb80f3056a036414e8321026103c60fe875481bb09b44b840cb83fa3d12038c3a100e200ec2db8fcd07be291c8248e9680e3127c2db90151f9a0e041ef81e1218643cc6258b311ce5003e2db805f006e0084038803b0082043400781e3184a37dc133812880e300dc0658dff0b6e043461280711bee0f0410440cb8b6e16fc402840920fa42a424483811c0608d42848e0080bf00dc0658e27028a00dc6fd802100be388c10c85af227a00ec0208173021a30a40078e0907823bdc96d8f22819700dc254916922ce0f7c1c08f711c1203041e08c29021a0512060cf1b074d017e01b8145006e2014244805f2152389a02fc0371bf616dc149902f046a3892025c7591e9100de025805f004203740608ec50c46032c01b8f05093e13ec402849d00763b3c8fa8ed2818300dc060823b018216dc06e80cb0096017c01b802100760b440788623027903c604b8f4f1dc9030606e804b00be00dc06080f109f6451c0f080cc81e307840d98c6e81830374065804b00be00dc010803b05a2275c0788623057635bc0608f05093e11ac26887151aa503c60af8ee281bb03c4311819f01ba00dc0da813d827a05ac24d849f02d906d601b862301960084782849f093a13ec4028d63007647d46af40f1806e012c010819f01ba356c065824718c607240fe8b91042a1ca476387330fe606d42df8409052603c4891419f82e203740e480cb009600dc01085b7033e3d3c3e387cf0e66044c0f49122833f067c01d80410372078c6b641b989520bac8b3419f8b6e043c168874103fa094404b824718e903760cf80cb03922d1c3968f310ace09b4025803700421c9c0da849f226203720dacecb21523b1a0cfc2bb019506562d5808e81bb282401d40cd81ba08e2065c171019a032c025805f006e3a2474581c9215241f474783810b6e2d1411a8e8c819b0084066803b1ee6012c02f8037032a3a22066c171019a012c01b8195842a03ae0fe82b0819b032c02f8037019a188c78284d105c60acc8798e72819b00dc02f804b019608640668d67021a31bc0da83bd0782292c75640cd843206bc1238c6f16861d143bc81e301d603bc7568381245d032e02580370042032c73e912d1d01032e0658021019a00da0b6c69907220de2066c2210429032e010805f1cfd012e0fa804a81830434604404b81aa00dc02580c1019616dc14b826f021a1a8c62e40cb8182012c06a805f006e06bc2db82b7054a0994137810d0b6e0abc3518c0c8183012c01b80210182032c62a80090199032e06a81c900be00dc01081af021a05b460281e301de01041c0803b012e0b441268ef701960b0411a8c6882db07241368459057a3c448c08c6a8183012c02f803700420652025c1b3033e072406a8037004206e40fe8b9110121ca4397872b0e5a1ccc7868f3102da0b440f69123009642a4754404b806e008401d80411eb6072406a81e301821164025844101f649c20b6c263036e07ba060c687046a03040b641b9833e035401b80210d0e2e4403c872f0e5a2f4c5ea8ea50e023d6c79881b91abe11640fd80628373008400581cd0076025c87a8ed8833f017c0108ea300be008406a80791d9e00dc02f802120fa42a41c08ed304be08d47684195821a319206ac19701aa017c01b802105ce00dc0dc85b700be06cc62581c90f8a3cfc0cf819502be04ea173c6871d0a39fc0dc81c9188e4a8493b872900f23a04402840920fa08d42448381094e3a0a0cac05f035e065206ac0d5006e008473781b3053d04be22d86a31d4d0356097805f006e008422c80d505ce16dc254916722d20e041ef83630eea1e143e9803b05d70734012893c85cf39fc8b381c907021c5c110c1fd04390356097845900be00dc010822101aa0b8c086845918a213943518c4e85c7043462540d58b6e0f040fe80d48443116473f821d149e2e42097c221006e00840978a55047600ea170c1c910110b2e844803a825f088402f80371a8a07242db8809025d08860108e6f006e00846a0822104390b060868c66849b0434635422180f2017c01b80211d0239fc0fe907d03c607241c0893f163e186c741418784ca4a020b6cd4f1ac22da45b3824904de0932032c18702da1164746405f80ca00dc11d805e81bb073406e822080bf00dc032805f228e13ec08682398442148c11c405f80be019401b82bf8082003a126c2910341029e0058173020e029c7ea405f80be00dc11d806480bf017c12681b3006e094415882bb84da0ade2db829685630434624424d80be06cc12685b700ca0a5c0f0815f0ae1093601b824d053f0434622424d806e04bc2db829e825f043460040d586ca044c3bd405f806e0194010804100be04bc10e826d01aa0434631421d821a311a097c1db180903560528041043a1164086911b149a47e4633405f80be353c737826d2236093202fc0d51ab639f488d826d00bd03560fe817301aa08cc15840d583fa010410e81a108b21cbc3808f5b01aa04dc957812e85630ac4136911b1d010ac688d8d5e84a30434603405f80be3b1a126c05f1d4908760ed8c052236)))) (q (q (q (ReplayFast.packedGroup 6 0x2e600c804b07f601dc6578171011a28e4111407f8032012c1fd8077195e176c05c8209197e3f3404680b1223e33b4149826f13be01fc3ff40b980960fec01d801900ee32bc7e68171011a06046788ced1eee0b54137828f13be28e40e290e080ef012c1fd801900ee381c24f837d011a0e0470d80b901c602ac1438d2481c700641fd8171056a387a05cc01907f607ec1fd801902e2387c01d82d5093e3fe42c6808d1c360df41c08fcd1c0e06047bb828f04c61d5c3bc9209020e3492055c49f016202341be8fcd08d225348ef924b099a49f44948b3d0246038a03bc04b093e0df41c0808d003201dc0b880ab07f60b4c0da40ab87f6092a03bc2b50032012c05580b107f6127c7e6837d02e202e45238ff90702063477085811daa09bc03b81c5236e488c03981bf093204f451940ab80960fec00c803b01560b540a1849f06fa02341c081b58162097c00e8e571e721d5c3bc9209006234d20a1c2b50157012c00c814301560fec0b8824a81570fec01d8019015605c46b2818d04da03a45bb845d12ea3b52055c3fb01563f320c6c3fb011a3b7a0a1c3fb02e23aaa055c1810285012e02580db0002127c05540db8002127c05c9297202a3f342c083f9028a13e40f4823c815702e494b8fcd01561034014855101b60ed206cc779036902ae224837f252e2902025c0ab01b2467c06c80ab009606346558cbb048a01e45f442c1803a37920c6c0d90156012c0b8801d05ba16b41088f551b150366055804b02e203640c68269003a37ba0c6c18d195208440588c9323ea32da0c6c18d003a08440588d771be60aee87882de831b00746fa40d98156012c0b880d9031a330c68280b122c6340a0c6c2bb003a06341088d94831b127c1228c3d0b6a07f40c690f71cd209b42378d388577007473540d98156012c0b882bb0582084412280d9192a2f9c0fe83d70dbe254a160ccc7042202c410c8ca71a1216c489e42bb85760af62d682d3234d0aee055804b02e208441578446857316d484542b7855e362215ac5b520e5072e2da81ca8157012c0b880ab000d0ace2d8842c855f0b4402c40ab893e40547e6808d21860ebc1d880ab098e00a2143c27104a3482422e8336839707f483a828f22ad03c61368d34809703c400c81cb01e2006416d804b01e200641288cbf19d601e45f64251803203c40b8825084bf007472141cb83f632ba025c0f100320b6c07881710032097c65f8cf119d6072c2d680b100761f3c67782d50095097e00c8251849616d400c801d049b39541c391b08497007472d4247803a3362111d08719d903c600c80f102e202c41118e191bf232bc70f8e1d04733f3416983df0ac9088e05880190446127c1be837f252e0e041ef8a410896114c123823919b1091e1b1877923f23b6c2518c6684733a94754853d1d55088e6238e871d0216b421640f18396127c1bf929701e1083e2d69072841332fc01b8cae83f700746f441ed84e237c20eacd1f04de34ea0c1c0b5093e050c1048ff28063127c0a18ff308de4cb401840fda0e630c200cc0b1003103661698ef68033041404690f303da060c0fd8019035e0e8407e8cdf19ca338c6648ce10d6e0a4c1778cdd01b23f340ea8c9881fb07b40c181fb01f907561ef8788830702c487981ed08c605fc30e85b9074228e424f8fcd06fa01fc1ef838103da1f1407e8f2d1e6e1ef46718ce119ba13441de866d03a90416311849f1e0a44c4279858d0306041435190f313d1041624f9131020908262ad92ee83f70e840fd414b8b5e16cc719407f9f9a24dc24f894d09320ba40a5830900fe00a20fdc5b3254907b600e801883b30d3411181d8830345242a88225030104c616b813083d313342c641c18782409a04ac1c3037e0a3c0e2841a810309bc5db401982e202c400c407187be04c200cc019010201c40468fcd07be16dc07e90f31cf239dc33687c51e5a1f0c268802908a618a2038c0b500e1020600c812b016a020404690f31c260cbc76040818b6641ca00cc0b102e200645238095011a04ac0e080810cda16dc7e683df202a0e0405c85810f8e3cb479b87cd09a20ef40eac5930052180481241c183ea393204ace670b660034003808d21e6391c24f90151f9a0e041ef9067078230ec3ed925900260254077c2b9060a0a1a00cc1710162006473680ef21e63932077c5b301f9006609580190b6643cc727401980e21f3c3ac812b148e02340e080f500320204144866d01dd07068798de681eb43cc71a40ef893e09bc85a828f1eee03d41ce833b15ea192c5774081a1e6392a00cc49f010200641b983ed06b60dfa040ce4b01de00c41c08080836b4694014419f85a6416a081c00d0206001a032c35d00c9042e2b5810a82db0e3c2aa416b85ee490a0a4c275172905164978fcc827b10a40a4402d801200b201bc199006d04c62da868e824f109c09340f1948210348a48130818316cc2d78e6a815728640354071874201c424f80f106fe0f7c060803b172604f405590c31c5902ae0e282d1093e02ac52387491ddd04f682391af0f0e083c798824a8183127c1bf83df06fa0e04879813d148e382c06081e1185504f624f837d06fe43cc1ef83810b6e291c09e8eb91662078463c413d893e02ac1bf83a1027a3fe4911807308d20b340e0413d893e4a5c520840d02ee04c60a183b481e3) (ReplayFast.packedGroup 6 0xdc76682d51e9e006400e818919cd017e01480191d8e39f42d880191d8e017c7288f091e1a3bea02fc019147a3b1a014c1f50051015602f80371c4100a652a802900aa41f41c080a1003239c42db813d00320ac202aca55014200647458029016216bc15883c11e4600640508e8b019a02c401480b51c720ac40068007058a0f0410c85af0afe3c3c3778779022a48bc1b286a300aa0e0403280ad061d03562d792791bfe035471d40cd8b6e422405080191d1637ec01480cd218e0f7c03b8e39006e08648d78e90819b028400c8e8b1bf63a242d780a10052006407587c51e7e3c247868019033a08540f881c520be38e2058c0a11cea16bc00c90891ce1028652a80a1016103068e881b722e102c6014903d003204342db82d11e123c3c7998f0d036e2ccc6f581fd187101de8618397218e01dc4fb402994aa00a2023c217082900a605880290032333405a82c88027011c04b8012817f122402d40bb80c2078a058c029014316dc046c00d2145022692c8046805300a40448a5500323a442d98ccd058a40647a38e8b100e3c247968f0d07be04c2044c029011a295404480a10b66138416a80a3a2d20f7c1d5929d0f0d022600c80a10b660b540448cc11e9e33e2044c2d509c216cc04440a180321402046c0290b420232044cf471e5a1c44044811c811b00648ec8a0e8063430c1cb90c701d227dc0ee90d501da02ec0e74029832e00a41cb8937006208d405f40318052431c86184a5081a057c0b6402d858232aa014ca55003200a40188e890b6e00646fd80371c724b2c74682950f8a07040a48c491a86041c3548b2b005a0d32018c0190062388402f903d1bd500c601486a3006e023401b80190142275c14a822503b216dc00c8b9722ca07046b58265006231ca046c08d003202864eb8e5e811b00641978a3d1dcd00c60838156805300640138e091ce24b2c10240279c8a00dc704401980520064058849f004e007c050802b003205c40138029093e20140508031001a02e404680a31d0e041474040a38172428a046d0a31c6d00c600c80b102e202340138029093e201486180a121e600c404e80a301823a146fc8e831cfe0f1c6a040c18182387476c8edd1dc209bc2d68296818303040a180cd0b5a3b3c2b38d5e819b35942b38ed481830a4c0718f4e8147396c71b80c105aa03c479a40a1893e457c00c409d9d52390c7518e6f1c0e159c6a7402982560064879849f016200a40d7801f100a05c404e8d9d24f239ec27091a8813b006424f80b1005206bc00f90f302e2027400685b709c6428c04fcf4f1b6d007e0b98041039a24f481f8109003e0a7419480a2813b006424f8805016200a4861817121e604341d0803b0b6e138c0a587c51e9e3cfc75b8b9118bd00a60958028804f127c1be837f003202740038027004a06fc05080f2813b127c1be837f0032027404f80f3005e06fa014c019021a43cc0b880b10052003405a85b7039a060c72780f5186a34cc2718d8d222204e427082fa805316dc01490f3093e00640588171021a201473d8e351cea39e46fb8c45037a045a014d0f3093e0064402808d021a00a47248c351bce05847254029893e0dfc00c83df21e604340b885b71e5a134401480cd09c628320a5ce0d23ea384202ec5b500b905162d885b505560fec75f407783ba435407680768287052c941413d87823f6a060c0c1027903c60788de8827b39542d68e5a81c70b54071412783aa09b40f641238b6e16d474340d986c6129c3b940ab83be449204cc5b7017102462de83c480ef026401c404b801a423c0e88091000d006600c83fb00ee127c06c92150162048c02580ab193e329465391d5192a325c65086b705260bbc651872509a20b4c78540ab80320fec03b80b10246127c90a80ab1a06330c66891631a0902ae00c80770246127c90a80ab1976041466b404b8206012a055c01900ee02c4091849f242a02ac2d682d51e663d1c14787111eee059408e84d11f9a00a49258127202902ae66391f51a1101de00c80ab00ed041616b8ef680ef02c403b8123020a006406c813d003203641fd801d1b32366c11c8d9481b313e40228f07028901de058812300ee036400e8e3e81b300641fd8077020a048c00e8e3b0576390203bc077020a048c1688019003a050c2da80d881b7021c08e40d98032012c24f80db06fe0df4003911107020ec406c414387f6016473540778246041400c83fb016201dc00e8e4f0576392209ec01d1b1503be006821080330064077813d016233ba09ec0ef0032332c0918cbf02e233c41698a391e9d03be879804b020604f2009d25901de004a09ec01d0096006409e81430246396431084fe828700640b881231caa396c2d6824d1c6d04f600c81710246390c7298e371cb600640468e5700960b4c2da8a2b1e123c6478681f303ee127c1be8381168a48240e281a71a69048e05a804a81c73b7c8e28d64817316d42d88eda809743cc02540ab86ee0db41be837f07f2158a04ac2d11ed501fe16b8ef880ef0074726404b8032012c1fd80771996425c00c804b07f601dc6fc807f02e23a1c2da87cf084646dc623407f8032012c1fd807704863a1401d8171011a3a1c74182d70b6a01fc0748e7e80ff410404a407780960fec00c807719b232bc03f80b9093e0df404680ab070233b464489d504a1)) (q (ReplayFast.packedGroup 6 0x2241328281030903e6083826505090206081803a80e3031c0098d8d0102065c0388d33003239141f28e4f05a601cc72481e51c9634dc59b407385a616dc94e87870e861fa405983df0bce0dfc2448f8480e3065c00581cd197a124c00c8e4507ca393c16982f31c92400c039814f250a3c343c28070815307f403a4081818e393400c80131b1a16dc0408de7001a040c72380a901fa057c1f28e4f05a6073465e82f31c9205fc31a85b92446003491381ad03ee080c8ab81750d56174c14780f901fe01ca08bc1412456022c3cf8f0d016503f66998e4b1a6e02e2054c103001a16dc726808501520a340af81f71c9e455c1478fd502ea080a054c1e31c8e00647259223020e0a141328bb71e76114c147838b023e3f52040c5b7015234cc13680811c9e0b4c130875303c23c348218c34810316dc72680191c8a057c7258d3701020a8c72340a98b6e06ec61a81fd0152057c72780cd85a63cba054c00b039a078c0dd81991c9a392c1418a950152391a063c0c7019a004c05a803b022e078405a85b70232070407e41198b6e07042db857f259610fc52641178b6e418c4b28013016a00ec0f08117023241cc60741198b6e045208bd165022a4b2c09d4115801645942bf810584ca0c8c52640dd89b60f0479491092109036e9118295020e2a54112847d0a4603740ec40cd805e0332038cf8300e21fa2066c013016a00ec00c80f50b6e03347088e0b01b602fc2db90732596384a073c295020e08940ec814d04fe037a06dc1e3016a03342db801920e6384c9659223152a148423e40cd83c203342db80a1172e300a066c0b503c216dc06d80cd0142316206dc5b70142317a066c1e103c616dc050907318c24b2c62e80a9152902fe05f8e0e818f006406380b5002600ec0f080cd185203662db81c0819b031c05a8013007616dc831801903c203345f790271e120ef482580d901b631c206ec30501bd036e00c9073210e31dc11a8c7281b3059c1f180750a5231da066c01903c201040f18b970382301a063c013016a00ec00c8e090b6e00645cb8d510376028462b40bf92b2348c05cc271176d02863e78f6d0dbe0c5a02fcdb71b6236d40638d10805f459c594829b005e487a014c3831ad1004e0fa8013005202e471b80a1016237e405f80130052017c73780a1021e006406682c51eb2116404b8d40819b15fc2af86a31d0502fe2fe8122817346e4050c05f0052004c7428e6f014238dc0588df9020639fc05c85ab024616c4740901d1d06115c8ca907d081220141c0848901b102e6009802900be39bc0588df9020639fc00c8f470e221e8405c8e87058a0b5c926927f0236114c0738d4081733d1c3e886a31d06115c3368628816300dc09187cf003a044c1108cca8143004c0148e8501ea39fc05080b51bf1028601480131cde017c00c80a1024616c474082351d06115c2af866d0fde18b4132827506ce3502050c029002639bc02f80191e8e1f3c2bf87110dbe108c2af821d1d06332c3518e87058a0b5c06d8414813747ac6b24087851e2e72018c2d50a1d004e014810f010e00c406680dd0136189c050800d000e02c408480b92152004a058c00d000e040c02f84570b6200a405880bf01d641f44028381091246448d540eb803a33ba05fd1bf21e902c60d7810f1d9e3b641498169073e02fc6af40a1810e00c401480cd01ba026c02f91bf0141026e2d885b50b5600a4075809b02124b54058409b8b6216d402f85ab0052026c08280b91dc20a4c00e90f514721d443ac84090fe641fc23b8d6504520214101828c81370034003805f035e00a476b8edd0526007487a8ced0ea21d6420487f320fe11dc6b082290136021414e8fd481d703ac0bf8e188213187c0ca41058b561fb206ec05f0052021c01880cd0032043c0cc803701720a2c0bf82d10b6a04147708619012e0374144848304922b6a082c5b5006e02e400e90f514721d3c88d810d1e7e3b545c88c6c819b05142d880371d4a381c19a901d02063aa47538ea30526007487a8cd90ea20d0c4024031810e16ac02f8029021e00c406682d10b6a16c404780f708ae041402e8de90c3e00340818e59000e394c336810904ca09c40d680611a6904268498260820b02d414a8e1f1c32089435481d881ef16ac04785b501d602d408240eb9c3e186c96040cd80be16ac08780eb011e033407b861f00b9033601485ab011e0334082c05d0c36395a066c5ab011e16c400c8029052a023411281d90d521ab4312408da59a02e2018c5ab1c86038c12c918d028a0b4430d861f1d4e3aa401880cd1d45021e84180870052283c0468de881eb01dc01840e39c8602d47034087a106021c07140eb8abe1d5c3834087810e066402f8029141e32fc0868c3703fa2ccc87b874504ca03c40928a4c810f00a402f82d10332283c7a387111e6215fc7878261149a021c07884530232039e09b838a81c700a45078e42814300a40878b7721ea0282058c5b51dbd028669280971c39017e00c80291cfa017c0718e51014202c470a81031d8a16ac00c91d905a2407419a8ec91d9600747a48ce70ea241f420488050702122425340b18032038c0588e50814300640148e7d00be038c72880a1011a3852071ca0f0b56023c00c80b51c2a03a476291d905a246e430d8ecb1d92033633680e6816300dc8ec40a18032) (ReplayFast.packedGroup 6 0x1e743d282651c361fcc3ac86511fce19ac0418e1e800b0024009802b007a014401281e1003a015402d80050092121401b8d5d1daa09b42da8296809331ac6778ed300f2446c76c400580b600dc0e48049037231ac0028ee080b700dc14991710135015600581cd009300dc00e80c119e1009601e8009002600ac0248ea9003a336402080248093002401e80130056014400e804904763362028c0191c2a00dc0f08ecd23b2318c169819300f207247638ec522364282012c025090a3a8a012c1e31a9e072439c828f22ce487c0128006809300246a7826d007a00dc75581af0c860a4c890809d0ea21d5c86187f31eb6122432984450d161a247a7403d80260024015803d009201547218de91cb2078461b81fd00a2395c04081e1186e07f400581cd197e01d40f28e5480ab017c02a81e120d600bc6358edd03964b2c7704049807a004c004802b0092390c02d8de8810334d4078845914a1016e0f08c3703fa014472b815f1cb601740664049807a002407a804901c6385c02d8d2508b22934039c7ef0afe4ac407b405b8032038c07a8e170016488c083805b0c4e01b62af82850fde061a02dc0f71c3641cc9658e1e809300f40098009005601244b2906b03c2016c6028d6103964b2c6b2405b809200f408a8013001200ac0f1800b009200f4835801900b6036c00580e6809303d401e80091d4601b46a7826d172e258c2d582ab0fe2023c30d804880db002407a8ea3002600ac0f180a503963aac9658ea704de258c3f8918b1529017e0178e1c80b716c40464055805e3aa2028c55f1641012609790ab1d4d00f60098009005600647508e511c2a078463180491d8e00f4765833503963b3201ec0090032004c0158e1500923b1c0748ec503c2318c0fe817f00a2002c6ad826d0f1e258c8ec87f10c3600f2028c01900123854009802b03c2318c0248ec701d200647628e1503963b3430d8ec904de258c3f890ab24ce114c0708d5a809300640f082b318c500f69338ec8806b16dc05b4027a0ee2d3a004c1f5004e036401e800d000e040c004803500a2004c004803d006a040c006804880a30784020801d17e1012660d820d059d00d601e800d000e00240098035018205ec0f08041003a2fe201ac049004e002401e801d00aa0034003804103c216dc3e787590afe17f45fb912104ca06b40fb823317e600d480e8b83149900d600687cf0eb2448413281ad052616ec003804103c23d1c3fb8019020e0214101805108ee003489082650d4606ac0728285170e00d202ac02700260024024803d00aa16dc2bf805b1dfe2fea02dc00d000e06bc009809700b6307c2448293073e1a8c60e4055803a16dc2bf800d041a015477f8c7e80ab0034106810b000e06bc04b810700b632940eb8489094a0a4c1a98159108100f602480270012004c02f803d007606cc1e085b702521f3c0ad845308b200743ac8cb9014e34ba01ec05f002600240138049007a16dc00e803b00aa0a940608c0f04762fe202fc0130012009c024803d0076036401b85b700ab06bc00e8be50082078c5fe84590ffa06e4244801e8093009c004801300aa012406c8019001a001c60c804107c1012600c804903c200740904055804e002402f805501b201b2038c1c9060101b600c80c118ed015600c803700aa30a486383c107be0e9c3c586df003a32c488d8e2304322d043ee81f70c0201b47cf405f802600f60f0803a804f002401e802700be01cc004803d004e017c2db81af03c201c416980930112020400e809f003e12247e9818f05260f7c8638eb6813f338c5f582930f7d024e00c8e091d5a315c86181fd03e61d0c2548f311e923aca038c5b700323ad475c90c3218e007424483df19ca1f6488d84d109523afc8278ec304320b1c864405f81260034038805f039a0b4c2db891d1e9e00741ef916919c5017e00681cd00bd01c60068070812716dc04f804103c6024a04fc0c100bd024e0608e131ef23562044c485037208fa040ce130322382a02fc01d19c9009e01e800900be009c039c00d020600740e68cdc804f00dc70581972186122400c81af004e00dc708829302be383c83c8d230376034a02fc03d0012017c2fe800d0b6e00747a387c71e621fdc39987cd00e607346714073835e0a4c89082650356071489181cd01ae40741168ce080e3006400e81cd19b5017e0cb85b7006e00640d780271e8e00743d08cad0082078c133910f003d00f60048013003216dc01e920f09c636e405185b7013d00f601d85fd0b6e36dc149803b001a020400c8daf1e76099435181ad0176017a004c0c700e2002401e80d9011207840cb8c4309b601cc61e8f6303ca30fa044c019032e3984169801903c230e41e085b71e0202cc0f981f703fa37ac00681ad000e0994020826119821d5c0458092807b00f404481e101b216dc62091ed1885034e00581cd050502260f080d90b6e15fc0af855f187d00f600c81e101b230e2004c5b700e2031c00980191b2200246cc803b007a304c06e85fd1b3500f600c80710026031c004803b001a001c6cc8d91009200f42fe8d9b012e343422c8116801300646c885b701fe002460983c11fde115c0c54009803236442db80811b2600ec7a387d10dfe002410681db01fa3434044845904ca1ff406991f31e7503fe6c891bb028e1e8c6cd40fd8076))) (q (q (ReplayFast.packedGroup 6 0x8c427e8045034a04d2053c06707f63aec63d896503fa35c40f1800b008a041c14a8025048228ec1c08b8508a6071438b40a58b62421c10f8f6b00ce0b1c16880a5042213f4022813300164252052c0a91839028e1388802814300b4694407b89a201ea02ac04300ce015204fc5b1210d02762d88d47189a464c74c409b9d76032c62d40938b6239d2047c02d1c4502360bc80128113495c7f8879f051e3c3428e81c28107108c610408189be0b5c2e3406b8b6a3a7201ed25f1be900b62ed802c806311643ad915e805b0064009802d0b8600840fa83c5074200c40358de5045e37ac01e821f0d460a242418127159500c600980311bf601fe51e8d7f151e2d22018c013006237dc038d1f90abe4b2c70040318b6201b401891f904ce2932018c5c3078a32b4705821f147a3dac6bd82c70f8e2d2427e87d707be17ac35a92cb252200c2036c1b121864b1415689f680d708240108ca880bb0e6465a404d80d6095c9204031817e3842016c019006238140168d791bf6137c94c8d2100260134655820100fe37dc8f28744809b411400940318026020402e806d009a0804856808300ce00c4038404d947a0202018c459006201345f240839a460134656406d810201741578cb880bb004c08883fd0086020401582d100ba28f404181db22d201b47138f4f1bd501b626f806d011247d4696408988b200c47a98c2e8107379c8b4814a80bb004c0fa805c810300b46c480771926055402c40778122004a039c0091c29013626f85ad00fe087c3a28743009a3d6c7988443019e1462038cd1f003a3202036c7a31be500b6016800f8742003a01ecd1f08b2379a016c06d002600f401692b505a60af477b8ca8807b00ac01e80711bf634844a78df680e341cc7148e131fda34ba036c2bf012238546928e0708b2387c02fca4d230d01767148e131a5e016e1fe913a80af28f46bf405181860472025ca3d1925010626f8f60807b0114302402b8b6a16c471940239ab206ec630401f97d607f4013400987420022009c023003e003c01e8e37002600ac00680070082465201ec0b50047008c00f800f016237e2011c01f001e37e471b81f5003e003c737801300560784011800b1a82007c0078c47007a006400f800f1cfa11645da8bb900261a1c96580630e5e0322011c00f002600ac0f0801f001e311c011803d8246422a011c01f001e39bc5da8bb9003239f4009868725963a0c22b92230522311c0fe80c9034203e46a0400f83ea003c0068023003e004c003803d0096078402080d9049d012e011801f0026007406c816e807b00340038d9d00822192007c013003e00ec01181e1007a003c86190c709120f7c028805b0096430c24487f501a63482025d0c707be0f041d387830dd6430c244839703fa0c040258057038a2cfa02dcc25006e063c6294051a18e0f7c0d78df7188a00dc0fe8e7b09b6107c2308219223639d2007c5b7007a078400c805100b60f0402e8dfd02b63814007928880bb0f0401b807102b63a5a02dc5b703c2309401b8c5309b600742bf8be91eb6010493f805583c63002028ce731bee0b84622404b806e1fd40c78d4c807b006473881e1003237ec01b8e910b660704624402383ea008c00f8013007a012c0f080b501b230ca025c0b51b1500f605a8e348047004c01d80510082001c01e907d0812008c829403d802600ec028804103c6078401e801f0096007c03b805501b216dc6258c0108b21c34629815f03a6313c09d8bb718a1015600f85b7053e02846fb40518b6e004c01d81e1007a007c02a80511c6a2ebc5d68cbb1bca30cc0fe830107822004397874503422d0c0f982a90426086c17687630eba056c16c405183c2014406c85b703c215fc14a822503b2157c3568c4e80ab004c01d81e1007a007c02a8e35197637946198e3b03fa0f049674055803e014406c85b7189a2fa41f1891d00ea40d4784827d18a501462db8df701423112025ce3501aa30cc0a88d30807b007c00c8e391ce202d400c801f007a312400981e11b4100f600c801f060637ea00fc1f50012004c0158005003e040c0068007008200f4025805100aa03ac00e8c8908b229342bf85fd14710156149801d191233a40b48ced22e2015480e8cf080ab0a4c00e8ceb141608641eb91190e6a47da028c03d002600240158005003e012c00680070082078402a80eb003a041c012921f07020a3c02881091471015600680070082078400c829322e200746788107244600941c080510b561fb467682850abe436a028cf3b13ba1dc2025c013001200ac002800d000e0104123801e807b004c004802b000a00340038041003e0064850401f800a040c00681990012007c01e80b51c86394c69a845920fe293436f875923f239540398e59066a396c02e819e8093116c05c403d80120014009802b0092390c0068007008200f41ca8381003e041c0258e590952487c494828f053205dc29386b901be114c1328a4d2149012e72181031ca6003400c804b00da395a025c00d0332189c14080f7054d01260048013005600140f08107009500f60f0800d000e0104012c27306f5007e00c80b51ca100160fa8013001200ac01e8005003a32bc00f81b91c39007e00480051c0e004c015803d00a2006400e8caf0082078c6928459035e190c149801f091212542208ff520f2) (ReplayFast.packedGroup 6 0x8c1fd800f001a007410884e30082316c5f58c1723ea01c2020c211028a0fec00c800700de4444389807323ea020c8b483fd19ca321c0208cda80e7006475f807300823552041ceb31d8601046ab406f84ba326410c83fd1f2645a459c40238026003c01181e7001a0064081821104160fec00380830b6200740378c8d1a0633f40b486a31a01020e0068007003a428c1058c9d18fe329464f81690d46328a011c013001a084410583fb051600340d7822f0032001c04185b50b62476c030802318fa377422c8139042e042c1688acd17b627ea041c01d21460304653407f87a216541ba86a7090101c68d18c5e80d7010c7b24029926e00a2030c5b50b6235ca003c019000d011e00b8210800f011c009801700fe004c0238007002e082c00e80c119f5011e0238281051a004c0f1804500c1011e00381f5008e05140fa804700d6004c00b820b10c901ae0238013000e005c0fa820b03c601142718f471e1e085c67280391931011e02385ab0026001c0fa822700d5011e0098071002e082c00381e3008a3d1c3e787a10dbe011c22b801d19ae493464b40479d3e334c0238da680e3005c009820b000e07d411381e3020e0114038917f091216342b4856b00ef11f43cb40719e8e00746838039194501ae00b820b03c601c403581a323fe2dc418783fb1431001e2ac8077000e005c009807f803a082c666407780ee001c03f8017003d01fe03f85b1003a262c1fd8cd080ff17f40af807f003a01f464b407f835e043c2bf801d1eb6334c809808509123fcc0838929053a05f42c6407d80a2004a03bc00f000e005c0fa8077041639ba03bc00703ea2192003c00f000d01ce75083fb1d5d001e00b8007003f082c00940078bfa007c003801d00df339c2d883fb19e9001e3e78759002e00740038cf919ce011487a8c9c803f005c081801f002608441fd820b000e07d404b810b00e609941408077003a44843a787530eb21f0c78683d700de4a046804077803a32949298d02803f004c00b800703ea082c1fd8211012e042c039826500ee44843ac801d003d01de6db8ebd055e338a039c107002e018407280df0a461582038c085020e005c0d6925901be039410382032636148c23e84bd02ea03ca037ccfd1df6327a036cbbd0b860b941e8833f09ea0eca035d2550351017e00c807280bb012c6f5403580fa00d2002c1990009012e03b8004807b012c01e80051952015e0108012809700f465c800519520304655403d800a00642768035800a007401a802d005e37ba01ac03d02be007400280351bd20fec6f7821f1bca014404a8d76806b00740028df10b6e00d46f384570096379c0948c2280970e840dd86fb007500f600e80051bea00f46f483fb1bde0af46f2403d800a007401e402b8b6e0b2a011c5b112b900462d8806a800b004c00880050046381465583fb253237fc01680511eaa35e2011c0050056004c02e805100960fec00c802300ae388a011c3fb0046360c0448489020e0dfc1fc858c80470fec10f8023051e070c4ff8231034a3f5202ec01307f600ac0058005002232e47198211056d012e025826880570014008802d00260fec719802b20e500e63888f310071008e2da91b2800b0014011801100ba335c66585b500321f2c666405d8032333466b83fb19a2017400a8cc9044e321422c801900be333202eccd705722fa2011c027004501360fb80748047004c008800500460fec15c8c4d043e3dac4b59223005313bc1ea837e80470014008802318a6009e0338012804707f400983fb00ea3a72002c2b50009007e1eb8cde800b0014008800919e20fec68285b1147a0f5c5cb8ca7192206ec2118bf8800b001400880230052007c15a801907f63ba44b28d73044e31f40fe800b042237741688027020a3d0200fc2b507f6013400f8ebe804700a415e80190046019c02e80a918ed01762d8896500ce283c3e784230106303c028c04503c5008e10783fb009a16c45068b970f9e1b7c03781fd003e008c27140398f420b5426f925700a2098a014d0c303ba27dc1cb80ed0072169c0338b70803f16f41e882e5038e131a008c011003e07d40098df707f637fc00c80711bf5007e965800f003200440148e7d003233341fd8e8b07ae1b7c03781fd003e3122014c029005f0fec0094029802200a46698cd103ea0e6466440298026004403681f5009a00a4033802f1d3231342af81fd0e5e15fc0ce8153013900be2d891f90f9e157c2118c4e805339d40548075188a07dc1ec8f9e804f07f439787450eae4a840f78263038a04b200fd223079900460028029003e4b2c00c83fb19ea16c46588cf7004e09140088b971915009e00c83fb19ea16c46588bef03f2009a00fc029003e00bc9658cad07f60174659402f87f632cc13b804a803f0fec01481f500ce4b2c01785b1003e16c4835842d17e9007e00f8ce0805f337c8358d00805307d4002801907f600bc014807f1c4500a601783fb0032019c04d8eaf18e207f401492cb1dcd00a604f82111fee002c1de8028813f08ac6e4409b805e4b2c033809f003202a4639402f813601b496583fb003202947068e2f1c56115c52687ef005e38c405190ab07360282052c02d03c601140528a3d073235ea052ca3d1b09026e965806707f60294053906b18b62d3c04d828f058e0b440e189ff1b66)) (q (ReplayFast.packedGroup 6 0xb4c5ba917123a201541508237062a07fc13d4003809600146f3801300320174001803c800b0014008805f003200f402180110042078c0474005807a003c00280911c0d001601e8013000701a43d0804307fa4aec1c08009077a3d7c8af4001802616f40198001004e30cc0fe83fb00ea38ea000c00100060b4c00d400387f6000401a86df011200bc02c80910009000600c80011c723644168802307f6397402c808b000a07f48c18c38800300040018d8b008a137c0328f8300ad000e0008199000600ec1fd80451b2a00d415e86df000a02248c18c128007000401c8068800300a40018013003e38d41fd8e3b0b861a8c005807908ae13440398b6b000230ca00fc029003e0b440388048803f00a4001802b1b1a2e045be803700c6005622b80488007004c001800b003e362c00a803518263db401f401f8006002c00f82d100e1007e00a8c3303fa0fec00f402b83320e840154033878a0012000c0a90001007e00f8033102e01d400240498d46002a00dc01b0051011616982d71b1500ce0088e3a800b00140004031810a00d2017c1e1187900a600980191cc207d4727802908b234f40138c4300a200bc6fa80191cc200c469e8459005100c672081fd00fa366c168808a80530064014402f9b36003403d8e4080530104730402580363632010c3fb00bd007602c800080370074019802d00360004010803d03c230cc054802f1c75008600682110025006e00d80131692124c277401b80260064016801b00fa00c47fb83bd00ee00b403e815f0016006c0128d331c9a01240148e46803709dc009400b801600bc734400b8026002c1008e4a8017006c6f8801300ce30fc0fe80450026006472f820b0016016c69d401da5be004a00dc01d0036004c010800100b2004c0778d9705a238f2010c0191cbe170c1058b6b002e134469b806c8037007400c801b0026008403f401d802601340378000802300740084049803a0122045c01d1e5d01ce00e8072811300748214085803a044a041c01d052d020600e8f0e80f700748514079803a3dba03bc01d1fdd01c600e8f3c80db00747ac406b803a1ff2034c01d1e8d019600e8f0880c3007482e4057803a1a3202ac01d03e5014e00e8f32809b014c009843b0bb601342de800d224e02ac8d691fb0c2e4a2c2b9856d0585014e00c8e5e809f08446c8404580ea000201fc26f126900d600e87ce801300747ed4001997600040048cbe800300d40228c95000200fc00e90a3197500fe01f8035806a080465e403f803a00fc5f38cbb007a011464a82d10ed500fe100803f197901065268036807f00fc01ac1e3006900de00e857e806b0074641857f00323bfc6604033800e00dc01e40318d4634da010c41d00d9007e0038020803b007c00e800700ad007600c801d005e026200ec01f0b6216d4018801d07f63afc0888d04806316d42d885ab003a0fec8ed8d05008601ac0f18060803f007c016c0b50095007e00f8012804b0d0413b8e44803f0fec2d585b10b6a16dc7358e55003239740188e49005a00940868043041630f40f1800d1a7237bc00f863c804b16c42da8e6b003239740188e49005a16dc72a85ab045e330c0338c3d004a34e40198001001a18f401a801f9eda464c00f40338b6216d473585b71caa006472e80311c9200b466180251a72019c61e82111b2a042c09c80330ad20fe423f815d1436022c4fe40338422042c2738033088212242c680fb0e360342019c21100ce1e7c3cd86ed0dfa3c64068836301f60e0403480330ae602b405e815d00a607ac4fe402580ce078c028810b00821e6c78c836307020092020c10700161104244858d0ad21a8c03b40318b6216dc1008e54805b115c00f402380320024728401f8d4639a2008c0110026019c1278013004600b401880550023004400f402d803e00640078e7d07f63a2c03c8c49003a460c666402380462194086802310ca008c00f8c4505c239cc8858012804702bc00f802300260fec00e8be900f23342011c1110025007e003803d005e37fc046802c80231f3c0fe8112800f004c22f80230022004c2de92d5000e057c0208d4b003a007a020c011002616f496a815f0402003400e804f00ca007e009800d07f600640208219003e335c666808101de325a032c0191d1e01ac66a404f803a004c1058cc88083082c66840118022004c22f80070046003400e820b1909004600983fb0032117c2de8007035e008c0208103090600440f3807100ca01ec041806b01de08bc04285b1043208cc7f787fd03ee013c24480ab02022552042ce9b1d323a4c668866d042e2b44085867c81070064003806507f63a2c2d88fef2162435a03dc019189201ac1274071800e004c22f8023003201041fd85bd0126007403d4011800e004c22f8023003201041fd85bd0022007403d80651fde0ef49218ccd19ae03bc038407b803239c473b8cc914b62daa039cfef06d63d62038c5b507f600747848f0d129e337c4ad8c9880df00341054041801a2ef41c68111201609e409f84c904a60312011c1f5002601040f385c300460fec00380ef00de16c462d8d551b663af4168801d21ea337c3ab807b16d501be00981e7001a03bc2e183fb003a01bc16891110e2601c41fe8b6b2486134427a826b023a0de40b2849502d501c60d7825480df205c64c40418026) (ReplayFast.packedGroup 3 0x18005000200d439a8007010600240cd816300a500260018001000a020c0db825b0101001e0008031000500160088001805a0004001c1f5000602d400180050026001c71a800907f63924006820b0039002616982d1004a393a002c003000a001c0148009002a0102002c003000a00260068019000e38e400c8007002601940348f0d1e62018402740058006004c0038005006e3d6c004924d0016362c035808722e1002e02380028013000c0098005002e08440328f0d000e115c005828d03ee011402a40058082000c009845908ae117c0038bff16be2d740328f0d1a62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28415 : (runProg 6 (evenMask 217) (s28415,get4 s28415 0) p28415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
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
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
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
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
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
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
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
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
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
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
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
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h57 h68 h73 h75 h85 h89 h99 h114 h115 h118 h126
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s28415 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1121 u54 54),Z5120,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2018,(R Z6906 u89 89),Z2018,Z2018⟩,⟨Z2840,(R Z7519 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z308,Z4250,Z308,Z308⟩,⟨Z1353,Z5389,Z1353,Z1353⟩,⟨Z2185,Z7039,Z2185,Z2185⟩,⟨(R Z3101 u128 128),(R Z7708 u89 89),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z588 u11 11),Z4634,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1556 96),Z5665,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2343,Z7167,Z2343,Z2343⟩,Z3418⟩,⟨⟨Z774,Z4926,Z774,Z774⟩,⟨Z1818,Z6299,Z1818,Z1818⟩,⟨(R u113 Z2515 113),Z7405,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3660⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3982,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1173,Z5183,Z1173,Z1173⟩,⟨(R u48 Z2048 48),Z6945,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2933 113),Z7546,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z346,Z4334,Z346,Z346⟩,⟨(R u32 Z1414 32),Z5449,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2231 75),Z7078,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3157,Z7741,Z3157,Z3157⟩⟩,⟨⟨Z647,Z4737,Z647,Z647⟩,⟨(R u96 Z1599 96),Z5733,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z7204 u89 89),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3464⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4979,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1871,Z6361,Z1871,Z1871⟩,⟨Z2674,(R Z7437 u89 89),Z2674,Z2674⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4062,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1216 32),Z5259,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6969,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2996 u114 114),(R Z7587 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u68 Z391 68),Z4418,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1457 96),Z5489,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2274 112),Z7100,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3235,Z7767,Z3235,Z3235⟩⟩,⟨⟨Z680,Z4771,Z680,Z680⟩,⟨(R u32 Z1638 32),(R Z6058 u89 89),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2428 112),(R Z7240 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3521⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5015,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1931,(R Z6525 u89 89),Z1931,Z1931⟩,⟨(R u113 Z2719 113),Z7465,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3763⟩⟩,⟨⟨⟨Z281,Z4162,Z281,Z281⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5342,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2159,Z7000,Z2159,Z2159⟩,⟨Z3044,Z7617,Z3044,Z3044⟩⟩,⟨⟨(R Z507 u73 73),Z4514,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5607,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2315,Z7134,Z2315,Z2315⟩,⟨Z3331,Z7817,Z3331,Z3331⟩⟩,⟨⟨Z721,Z4855,Z721,Z721⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6190 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2466 48),Z7269,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3613⟩,⟨⟨(R u68 Z1029 68),Z5068,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1992,Z6884,Z1992,Z1992⟩,⟨Z2796,Z7487,Z2796,Z2796⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3871,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u118 Z1140 118),Z5138,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u99 Z2022 99),Z6911,(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨(R u118 Z2867 118),Z7524,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u3 Z318 3),Z4266,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R Z1357 u89 89),Z5403,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2189,Z7045,Z2189,Z2189⟩,⟨Z3119,(R Z7712 u89 89),Z3119,Z3119⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z4658,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u126 (R u96 Z1560 96) 126),Z5679,(R u126 (R u96 Z1560 96) 126),(R u126 (R u96 Z1560 96) 126)⟩,⟨Z2347,Z7172,Z2347,Z2347⟩,Z3434⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4930,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u99 Z1846 99),Z6321,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2628,Z7410,Z2628,Z2628⟩,Z3668⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3998,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1194,Z5203,Z1194,Z1194⟩,⟨(R u112 Z2064 112),Z6952,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u62 62),Z7551,(R (R (R Z2967 u50 50) u57 57) u62 62),(R (R (R Z2967 u50 50) u57 57) u62 62)⟩⟩,⟨⟨(R Z351 u67 67),Z4366,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1424 32),Z5458,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u99 (R u75 Z2235 75) 99),Z7082,(R u99 (R u75 Z2235 75) 99),(R u99 (R u75 Z2235 75) 99)⟩,⟨(R u126 (R u118 Z3193 118) 126),Z7746,(R u126 (R u118 Z3193 118) 126),(R u126 (R u118 Z3193 118) 126)⟩⟩,⟨⟨Z654,Z4746,Z654,Z654⟩,⟨(R u96 Z1603 96),Z5743,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7211,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3489⟩,⟨⟨(R Z932 u114 114),Z4984,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6390,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7442 u89 89),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3715⟩⟩,⟨⟨⟨Z247,Z4094,Z247,Z247⟩,⟨(R u96 Z1229 96),Z5265,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2121,(R Z6985 u89 89),Z2121,Z2121⟩,⟨Z3009,Z7593,Z3009,Z3009⟩⟩,⟨⟨Z471,Z4434,Z471,Z471⟩,⟨Z1476,Z5502,Z1476,Z1476⟩,⟨(R u112 Z2281 112),(R Z7118 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3251,Z7800,Z3251,Z3251⟩⟩,⟨⟨Z697,Z4777,Z697,Z697⟩,⟨(R u96 Z1644 96),Z6098,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2432 112),(R Z7245 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3531⟩,⟨⟨Z993,Z5028,Z993,Z993⟩,⟨Z1951,Z6543,Z1951,Z1951⟩,⟨(R u118 Z2764 118),Z7470,(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3769⟩⟩,⟨⟨⟨Z288,Z4194,Z288,Z288⟩,⟨Z1312,Z5352,Z1312,Z1312⟩,⟨Z2169,Z7013,Z2169,Z2169⟩,⟨(R Z3051 u115 115),Z7627,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u75 Z544 75),Z4530,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5624,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2327,Z7146,Z2327,Z2327⟩,⟨Z3339,Z7829,Z3339,Z3339⟩⟩,⟨⟨Z739,Z4904,Z739,Z739⟩,⟨Z1751,Z6203,Z1751,Z1751⟩,⟨(R u112 Z2472 112),Z7274,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3617⟩,⟨⟨(R u21 Z1044 21),Z5077,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2001,(R Z6890 u89 89),Z2001,Z2001⟩,⟨(R Z2810 u51 51),Z7493,(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1149 21),Z5144,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2032 48),Z6932,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2876,Z7529,Z2876,Z2876⟩⟩,⟨⟨Z329,Z4282,Z329,Z329⟩,⟨Z1362,Z5433,Z1362,Z1362⟩,⟨(R u75 Z2219 75),Z7052,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u126 Z3132 126),(R Z7717 u89 89),(R u126 Z3132 126),(R u126 Z3132 126)⟩⟩,⟨⟨Z621,Z4694,Z621,Z621⟩,⟨(R u32 Z1575 32),Z5701,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2359 48),Z7192,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3446⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4936,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u99 (R u68 Z1851 68) 99),Z6334,(R u99 (R u68 Z1851 68) 99),(R u99 (R u68 Z1851 68) 99)⟩,⟨Z2648,Z7416,Z2648,Z2648⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z4018,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨(R Z1198 u85 85),Z5226,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2071 112),Z6958,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u126 Z2973 126),Z7562,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z374 u4 4),Z4382,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u96 Z1440 96),Z5467,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),Z7088,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u126 (R u118 Z3204 118) 126),Z7751,(R u126 (R u118 Z3204 118) 126),(R u126 (R u118 Z3204 118) 126)⟩⟩,⟨⟨(R Z667 u73 73),Z4757,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1607 96),Z5797,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2404 48),(R Z7216 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3496⟩,⟨⟨Z941,Z4995,Z941,Z941⟩,⟨Z1912,Z6433,Z1912,Z1912⟩,⟨(R u49 (R u21 Z2694 21) 49),Z7447,(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,Z3735⟩⟩,⟨⟨⟨Z267,Z4126,Z267,Z267⟩,⟨(R u96 Z1238 96),Z5280,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6990 u89 89),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7605,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4450,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u21 Z1483 21),Z5569,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2295,(R Z7124 u89 89),Z2295,Z2295⟩,⟨(R Z3261 u128 128),Z7805,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z705,Z4808,Z705,Z705⟩,⟨(R u96 Z1649 96),Z6115,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2436 112),Z7250,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3555⟩,⟨⟨(R u68 Z1018 68),Z5059,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u118 Z1956 118),Z6601,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u126 (R u118 Z2774 118) 126),Z7475,(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩,Z3793⟩⟩,⟨⟨⟨Z294,Z4210,Z294,Z294⟩,⟨Z1317,Z5375,Z1317,Z1317⟩,⟨Z2176,Z7018,Z2176,Z2176⟩,⟨Z3075,(R Z7690 u89 89),Z3075,Z3075⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4550,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1522 32),Z5642,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2332,Z7151,Z2332,Z2332⟩,⟨Z3392,Z7851,Z3392,Z3392⟩⟩,⟨⟨(R Z749 u11 11),Z4910,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z1761 u97 97) u114 114),Z6221,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2477 112),Z7287,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3632⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z5093,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨Z2007,Z6895,Z2007,Z2007⟩,⟨Z2822,Z7498,Z2822,Z2822⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1161 21),Z5160,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2041 48),Z6939,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2921 113),Z7542,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z336,Z4310,Z336,Z336⟩,⟨(R u75 Z1405 75),Z5442,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u99 Z2226 99),Z7072,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u126 Z3138 126),(R Z7727 u89 89),(R u126 Z3138 126),(R u126 Z3138 126)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4726,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1579 32),Z5719,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2376 112),Z7199,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3455⟩,⟨⟨Z883,Z4953,Z883,Z883⟩,⟨Z1856,Z6350,Z1856,Z1856⟩,⟨(R (R Z2652 u50 50) u51 51),Z7421,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z4038,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u32 Z1209 32),Z5242,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2079,Z6964,Z2079,Z2079⟩,⟨(R u126 Z2984 126),(R Z7581 u89 89),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z379 u4 4),Z4398,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1450 96),Z5475,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2260 48),Z7094,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3223,Z7758,Z3223,Z3223⟩⟩,⟨⟨Z676,Z4767,Z676,Z676⟩,⟨(R u32 Z1631 32),Z5943,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2408 48),Z7223,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3514⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5006,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1922 u97 97),(R Z6503 u89 89),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7452,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4146,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1247 96),Z5303,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2145,Z6995,Z2145,Z2145⟩,⟨Z3029,Z7610,Z3029,Z3029⟩⟩,⟨⟨Z498,Z4470,Z498,Z498⟩,⟨Z1489,Z5598,Z1489,Z1489⟩,⟨Z2309,Z7129,Z2309,Z2309⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7813,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z715,Z4831,Z715,Z715⟩,⟨(R u96 Z1655 96),Z6177,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2460 48),Z7256,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3561⟩,⟨⟨(R u68 Z1023 68),Z5064,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R u118 Z1960 118),Z6642,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z7483,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,Z3821⟩⟩,⟨⟨⟨Z298,Z4230,Z298,Z298⟩,⟨Z1330,Z5382,Z1330,Z1330⟩,⟨Z2181,Z7026,Z2181,Z2181⟩,⟨Z3081,(R Z7695 u89 89),Z3081,Z3081⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4590,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1546 96),Z5654,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2339,Z7156,Z2339,Z2339⟩,Z3397⟩,⟨⟨(R u75 Z767 75),Z4921,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z6293,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u112 Z2483 112),(R Z7400 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3639⟩,⟨⟨(R u21 Z1096 21),Z5101,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u99 Z2014 99),Z6900,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R Z2835 u115 115),(R Z7514 u89 89),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u118 Z1134 118),Z5122,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2019,Z6907,Z2019,Z2019⟩,⟨(R Z2864 u54 54),(R Z7520 u89 89),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z309,Z4254,Z309,Z309⟩,⟨(R Z1354 u89 89),Z5397,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2186,Z7040,Z2186,Z2186⟩,⟨(R Z3103 u128 128),(R Z7709 u89 89),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z4638,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1557 96),Z5666,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2344,Z7168,Z2344,Z2344⟩,Z3420⟩,⟨⟨Z777,Z4927,Z777,Z777⟩,⟨(R (R Z1843 u4 4) u35 35),(R Z6306 u89 89),(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,⟨(R u113 Z2517 113),Z7407,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3986,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1181,Z5184,Z1181,Z1181⟩,⟨(R u48 Z2050 48),Z6946,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2936 113),Z7548,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z347 u67 67),Z4338,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1418 32),Z5453,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u99 Z2232 99),Z7079,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u126 (R u118 Z3189 118) 126),Z7742,(R u126 (R u118 Z3189 118) 126),(R u126 (R u118 Z3189 118) 126)⟩⟩,⟨⟨Z648,Z4740,Z648,Z648⟩,⟨(R u96 Z1600 96),Z5737,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2387 112),Z7205,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3465⟩,⟨⟨Z920,Z4980,Z920,Z920⟩,⟨Z1873,Z6370,Z1873,Z1873⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7438 u89 89),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4066,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1218 32),Z5261,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6970,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2999,Z7589,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z392 68),Z4422,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u96 Z1458 96),Z5493,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2275 112),Z7103,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3236,Z7768,Z3236,Z3236⟩⟩,⟨⟨Z693,Z4773,Z693,Z693⟩,⟨(R u32 Z1639 32),Z6061,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2429 112),(R Z7241 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3522⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5016,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R Z1945 u54 54),(R Z6526 u89 89),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u113 Z2724 113),Z7466,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3764⟩⟩,⟨⟨⟨Z282,Z4170,Z282,Z282⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5343,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2164,Z7009,Z2164,Z2164⟩,⟨(R Z3046 u115 115),Z7619,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z508 u73 73),Z4518,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R Z1515 u89 89),Z5611,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2318,Z7135,Z2318,Z2318⟩,⟨Z3333,Z7820,Z3333,Z3333⟩⟩,⟨⟨Z723,Z4858,Z723,Z723⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6193,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2467 48),Z7270,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3614⟩,⟨⟨(R u68 Z1031 68),Z5069,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1993,Z6886,Z1993,Z1993⟩,⟨Z2797,Z7488,Z2797,Z2797⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3872,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u118 Z1141 118),Z5139,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2023,Z6913,Z2023,Z2023⟩,⟨(R u118 Z2869 118),Z7525,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u3 Z319 3),Z4270,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R Z1358 u89 89),Z5407,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R Z2212 u11 11),Z7046,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3121,(R Z7714 u89 89),Z3121,Z3121⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z4670,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u126 (R u96 Z1561 96) 126),Z5692,(R u126 (R u96 Z1561 96) 126),(R u126 (R u96 Z1561 96) 126)⟩,⟨(R u48 Z2349 48),Z7188,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3437⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4932,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u99 Z1847 99),Z6322,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2645,(R Z7412 u89 89),Z2645,Z2645⟩,Z3670⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4006,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R Z1195 u85 85),Z5211,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2065 112),Z6953,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u62 62),Z7553,(R (R (R Z2968 u50 50) u57 57) u62 62),(R (R (R Z2968 u50 50) u57 57) u62 62)⟩⟩,⟨⟨(R Z352 u67 67),Z4370,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1425 32),Z5459,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2242,(R Z7084 u89 89),Z2242,Z2242⟩,⟨(R u126 (R u118 Z3201 118) 126),Z7747,(R u126 (R u118 Z3201 118) 126),(R u126 (R u118 Z3201 118) 126)⟩⟩,⟨⟨Z658,Z4747,Z658,Z658⟩,⟨(R u96 Z1604 96),Z5744,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2401,Z7212,Z2401,Z2401⟩,Z3491⟩,⟨⟨(R Z933 u114 114),Z4985,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6393,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2681,(R Z7443 u89 89),Z2681,Z2681⟩,Z3716⟩⟩,⟨⟨⟨Z261,Z4106,Z261,Z261⟩,⟨(R u96 Z1232 96),Z5267,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6986 u89 89),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3018,Z7594,Z3018,Z3018⟩⟩,⟨⟨Z472,Z4438,Z472,Z472⟩,⟨(R u21 Z1477 21),Z5514,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2285 112),(R Z7120 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3252,Z7801,Z3252,Z3252⟩⟩,⟨⟨Z702,Z4778,Z702,Z702⟩,⟨(R u96 Z1645 96),Z6110,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2433 112),(R Z7246 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3540⟩,⟨⟨(R Z1010 u4 4),Z5041,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u118 Z1953 118),Z6557,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u126 (R u118 Z2768 118) 126),Z7471,(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩,Z3771⟩⟩,⟨⟨⟨Z289,Z4198,Z289,Z289⟩,⟨Z1314,Z5353,Z1314,Z1314⟩,⟨Z2170,Z7014,Z2170,Z2170⟩,⟨Z3052,Z7629,Z3052,Z3052⟩⟩,⟨⟨(R u75 Z545 75),Z4534,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1519,Z5637,Z1519,Z1519⟩,⟨Z2328,Z7148,Z2328,Z2328⟩,⟨Z3372,Z7830,Z3372,Z3372⟩⟩,⟨⟨Z740,Z4905,Z740,Z740⟩,⟨Z1756,Z6205,Z1756,Z1756⟩,⟨(R u112 Z2473 112),Z7275,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3618⟩,⟨⟨(R u21 Z1046 21),Z5090,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R Z2002 u35 35),Z6891,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R Z2813 u51 51),Z7494,(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1151 21),Z5145,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2035 48),Z6933,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 Z2878 118),Z7530,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z330,Z4294,Z330,Z330⟩,⟨Z1375,Z5434,Z1375,Z1375⟩,⟨(R u99 Z2223 99),Z7068,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u126 Z3134 126),(R Z7719 u89 89),(R u126 Z3134 126),(R u126 Z3134 126)⟩⟩,⟨⟨Z622,Z4706,Z622,Z622⟩,⟨(R u32 Z1576 32),Z5711,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2361 48),Z7194,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3447⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4940,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u99 Z1852 99),Z6338,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7417,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z4022,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨(R Z1200 u85 85),Z5228,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2073 112),(R Z6960 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u126 Z2978 126),Z7563,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z375 u4 4),Z4386,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u96 Z1444 96),Z5468,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2249 48),Z7091,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R u126 Z3207 126) u128 128),Z7752,(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨(R Z669 u73 73),Z4760,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1608 96),Z5799,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2405 48),Z7217,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3500⟩,⟨⟨(R u3 Z942 3),Z4996,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R Z1918 u97 97),(R Z6494 u89 89),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u49 Z2698 49),Z7449,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3737⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4130,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1241 96),Z5287,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2136,(R Z6991 u89 89),Z2136,Z2136⟩,⟨(R (R Z3025 u51 51) u57 57),Z7606,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4454,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u21 Z1484 21),Z5587,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2300,(R Z7125 u89 89),Z2300,Z2300⟩,⟨(R Z3262 u128 128),Z7806,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z706,Z4812,Z706,Z706⟩,⟨(R u96 Z1650 96),(R Z6127 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2437 112),Z7251,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3557⟩,⟨⟨Z1019,Z5060,Z1019,Z1019⟩,⟨Z1957,Z6613,Z1957,Z1957⟩,⟨(R u126 (R u118 Z2775 118) 126),Z7476,(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩,Z3794⟩⟩,⟨⟨⟨Z295,Z4218,Z295,Z295⟩,⟨Z1324,Z5376,Z1324,Z1324⟩,⟨Z2177,Z7019,Z2177,Z2177⟩,⟨Z3077,(R Z7691 u89 89),Z3077,Z3077⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4570,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1530 32),Z5646,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2333,Z7152,Z2333,Z2333⟩,Z3393⟩,⟨⟨(R u75 Z761 75),Z4911,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R Z1762 u97 97) u114 114),Z6222,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2478 112),Z7289,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3633⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z5095,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u99 Z2009 99),Z6897,(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨Z2823,Z7499,Z2823,Z2823⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1162 21),Z5165,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u48 Z2044 48),Z6940,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2924 113),Z7543,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z340,Z4314,Z340,Z340⟩,⟨(R u75 Z1406 75),Z5444,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u75 Z2228 75),Z7074,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u126 Z3141 126),(R Z7728 u89 89),(R u126 Z3141 126),(R u126 Z3141 126)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4733,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1580 32),Z5720,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7200,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3456⟩,⟨⟨Z894,Z4954,Z894,Z894⟩,⟨(R u68 Z1859 68),(R Z6357 u89 89),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2671,Z7422,Z2671,Z2671⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4046,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1210 32),Z5247,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2083,Z6965,Z2083,Z2083⟩,⟨(R u126 Z2985 126),(R Z7584 u89 89),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨(R u68 Z380 68),Z4402,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1451 96),Z5476,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2261 48),(R Z7096 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3232,Z7763,Z3232,Z3232⟩⟩,⟨⟨Z677,Z4768,Z677,Z677⟩,⟨(R u32 Z1632 32),Z5951,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2409 48),Z7224,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3515⟩,⟨⟨Z967,Z5007,Z967,Z967⟩,⟨(R Z1923 u97 97),(R Z6506 u89 89),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7461,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3760⟩⟩,⟨⟨⟨Z275,Z4150,Z275,Z275⟩,⟨Z1255,Z5304,Z1255,Z1255⟩,⟨Z2146,Z6997,Z2146,Z2146⟩,⟨Z3031,Z7611,Z3031,Z3031⟩⟩,⟨⟨Z500,Z4482,Z500,Z500⟩,⟨Z1502,Z5601,Z1502,Z1502⟩,⟨Z2312,Z7130,Z2312,Z2312⟩,⟨Z3318,Z7814,Z3318,Z3318⟩⟩,⟨⟨Z718,Z4850,Z718,Z718⟩,⟨(R (R u96 Z1658 96) u128 128),Z6178,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u48 Z2461 48),Z7265,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3564⟩,⟨⟨Z1024,Z5065,Z1024,Z1024⟩,⟨(R u118 Z1969 118),Z6650,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2787,Z7484,Z2787,Z2787⟩,Z3823⟩⟩,⟨⟨⟨Z299,Z4234,Z299,Z299⟩,⟨Z1333,Z5383,Z1333,Z1333⟩,⟨Z2182,Z7031,Z2182,Z2182⟩,⟨Z3094,(R Z7696 u89 89),Z3094,Z3094⟩⟩,⟨⟨Z565,Z4594,Z565,Z565⟩,⟨(R u96 Z1547 96),Z5656,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2340,Z7157,Z2340,Z2340⟩,Z3399⟩,⟨⟨(R u75 Z768 75),Z4922,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z6294,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2485 112),Z7401,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3641⟩,⟨⟨(R u21 Z1100 21),Z5104,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u99 Z2015 99),Z6902,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R Z2836 u115 115),(R Z7515 u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3869,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u118 Z1137 118),Z5127,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u99 Z2020 99),Z6909,(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨Z2865,(R Z7521 u89 89),Z2865,Z2865⟩⟩,⟨⟨Z310,Z4258,Z310,Z310⟩,⟨(R Z1355 u89 89),Z5398,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2187,(R Z7042 u89 89),Z2187,Z2187⟩,⟨(R Z3104 u128 128),(R Z7710 u89 89),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z591 u4 4),Z4646,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u126 (R u96 Z1558 96) 126),Z5667,(R u126 (R u96 Z1558 96) 126),(R u126 (R u96 Z1558 96) 126)⟩,⟨Z2345,Z7169,Z2345,Z2345⟩,Z3432⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4928,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1844 u4 4),Z6310,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u113 Z2519 113),Z7408,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3990,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1192,Z5186,Z1192,Z1192⟩,⟨(R u112 Z2058 112),(R Z6948 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2942 u89 89),Z7549,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z348 u67 67),Z4342,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1419 32),Z5454,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u99 (R u75 Z2233 75) 99),Z7080,(R u99 (R u75 Z2233 75) 99),(R u99 (R u75 Z2233 75) 99)⟩,⟨(R u126 Z3190 126),Z7744,(R u126 Z3190 126),(R u126 Z3190 126)⟩⟩,⟨⟨Z652,Z4742,Z652,Z652⟩,⟨(R u96 Z1601 96),Z5738,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z7207,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3467⟩,⟨⟨Z930,Z4981,Z930,Z930⟩,⟨(R Z1892 u33 33),Z6373,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7440 u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4070,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1219 32),Z5263,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6982 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3005,Z7590,Z3005,Z3005⟩⟩,⟨⟨Z403,Z4426,Z403,Z403⟩,⟨Z1463,Z5494,Z1463,Z1463⟩,⟨(R u112 Z2279 112),Z7104,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3248,Z7797,Z3248,Z3248⟩⟩,⟨⟨Z694,Z4775,Z694,Z694⟩,⟨(R u32 Z1642 32),Z6074,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2430 112),(R Z7242 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3524⟩,⟨⟨Z989,Z5020,Z989,Z989⟩,⟨(R Z1948 u54 54),Z6541,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u126 (R u118 Z2762 118) 126),Z7467,(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩,Z3765⟩⟩,⟨⟨⟨Z283,Z4174,Z283,Z283⟩,⟨Z1307,Z5347,Z1307,Z1307⟩,⟨Z2166,Z7010,Z2166,Z2166⟩,⟨(R Z3047 u115 115),Z7620,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z509 u73 73),Z4522,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R Z1516 u85 85),Z5616,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2319,Z7136,Z2319,Z2319⟩,⟨Z3335,Z7821,Z3335,Z3335⟩⟩,⟨⟨Z724,Z4869,Z724,Z724⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6194,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2469 48),Z7271,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3615⟩,⟨⟨(R u68 Z1035 68),Z5070,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1997,Z6887,Z1997,Z1997⟩,⟨Z2803,(R Z7490 u89 89),Z2803,Z2803⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3875,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1142 u85 85),Z5141,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2027,Z6914,Z2027,Z2027⟩,⟨(R u118 Z2870 118),Z7527,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z320,Z4274,Z320,Z320⟩,⟨Z1359,Z5411,Z1359,Z1359⟩,⟨(R (R Z2214 u11 11) u35 35),Z7049,(R (R Z2214 u11 11) u35 35),(R (R Z2214 u11 11) u35 35)⟩,⟨(R (R Z3130 u57 57) u62 62),(R Z7715 u89 89),(R (R Z3130 u57 57) u62 62),(R (R Z3130 u57 57) u62 62)⟩⟩,⟨⟨(R u68 Z606 68),Z4678,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨Z1572,Z5693,Z1572,Z1572⟩,⟨(R u48 Z2350 48),Z7189,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3439⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4933,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u99 (R u68 Z1848 68) 99),Z6323,(R u99 (R u68 Z1848 68) 99),(R u99 (R u68 Z1848 68) 99)⟩,⟨Z2646,Z7413,Z2646,Z2646⟩,Z3672⟩⟩,⟨⟨⟨(R u68 Z186 68),Z4010,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R Z1196 u85 85),Z5217,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2067 112),Z6956,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7556,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z353,Z4374,Z353,Z353⟩,⟨(R u32 Z1430 32),Z5463,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),Z7085,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u126 (R u118 Z3202 118) 126),Z7748,(R u126 (R u118 Z3202 118) 126),(R u126 (R u118 Z3202 118) 126)⟩⟩,⟨⟨(R Z665 u73 73),Z4751,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1605 96),Z5746,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2402 48),Z7213,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3493⟩,⟨⟨(R Z934 u114 114),Z4990,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1899,(R Z6405 u89 89),Z1899,Z1899⟩,⟨(R u49 Z2692 49),Z7445,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3719⟩⟩,⟨⟨⟨Z262,Z4118,Z262,Z262⟩,⟨(R u96 Z1235 96),Z5272,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6988 u89 89),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7595,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z475,Z4442,Z475,Z475⟩,⟨(R u21 Z1480 21),Z5535,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2286 112),(R Z7121 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3258 u128 128),Z7802,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z703,Z4779,Z703,Z703⟩,⟨(R u96 Z1646 96),Z6111,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2434 112),(R Z7247 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3543⟩,⟨⟨(R Z1014 u4 4),Z5057,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1954,Z6558,Z1954,Z1954⟩,⟨(R u126 (R u118 Z2769 118) 126),Z7472,(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩,Z3773⟩⟩,⟨⟨⟨Z290,Z4202,Z290,Z290⟩,⟨Z1315,Z5357,Z1315,Z1315⟩,⟨Z2171,Z7015,Z2171,Z2171⟩,⟨Z3054,Z7632,Z3054,Z3054⟩⟩,⟨⟨(R u75 Z548 75),Z4538,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1520 32),Z5638,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2329,Z7149,Z2329,Z2329⟩,⟨Z3375,Z7838,Z3375,Z3375⟩⟩,⟨⟨(R Z747 u11 11),Z4906,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R Z1759 u97 97) u114 114),Z6206,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2474 112),Z7276,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3619⟩,⟨⟨(R u21 Z1057 21),Z5091,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u99 Z2004 99),Z6893,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2816,Z7495,Z2816,Z2816⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1152 21),Z5147,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u48 Z2038 48),(R Z6935 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z2882 118),Z7539,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z334,Z4298,Z334,Z334⟩,⟨(R u75 Z1394 75),Z5436,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u99 (R u75 Z2224 75) 99),Z7069,(R u99 (R u75 Z2224 75) 99),(R u99 (R u75 Z2224 75) 99)⟩,⟨(R u126 Z3135 126),(R Z7720 u89 89),(R u126 Z3135 126),(R u126 Z3135 126)⟩⟩,⟨⟨Z628,Z4710,Z628,Z628⟩,⟨(R u32 Z1577 32),Z5716,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),Z7195,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3451⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4946,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u99 (R u68 Z1853 68) 99),Z6342,(R u99 (R u68 Z1853 68) 99),(R u99 (R u68 Z1853 68) 99)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7419,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z4030,(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,⟨Z1201,Z5236,Z1201,Z1201⟩,⟨(R u112 Z2074 112),Z6961,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u126 Z2979 126),(R Z7578 u89 89),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z377,Z4390,Z377,Z377⟩,⟨(R u96 Z1445 96),Z5472,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2253 48),Z7092,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3211,Z7753,Z3211,Z3211⟩⟩,⟨⟨(R Z670 u73 73),Z4762,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1624,Z5879,Z1624,Z1624⟩,⟨(R u48 Z2406 48),Z7219,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3506⟩,⟨⟨(R u3 Z944 3),Z4997,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R Z1919 u97 97),(R Z6501 u89 89),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u49 (R u21 Z2699 21) 49),Z7450,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4134,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1244 96),Z5293,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2138,Z6993,Z2138,Z2138⟩,⟨Z3026,Z7608,Z3026,Z3026⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4458,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1485,Z5588,Z1485,Z1485⟩,⟨Z2301,(R Z7126 u89 89),Z2301,Z2301⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7807,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z707,Z4819,Z707,Z707⟩,⟨(R u96 Z1652 96),Z6159,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2456 48),Z7253,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3559⟩,⟨⟨(R u68 Z1021 68),Z5062,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u118 Z1958 118),Z6615,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2776 118),Z7477,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3799⟩⟩,⟨⟨⟨Z296,Z4222,Z296,Z296⟩,⟨Z1327,Z5377,Z1327,Z1327⟩,⟨Z2178,Z7020,Z2178,Z2178⟩,⟨Z3078,(R Z7693 u89 89),Z3078,Z3078⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4574,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1531 32),Z5651,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2335,Z7154,Z2335,Z2335⟩,Z3394⟩,⟨⟨(R u75 Z762 75),Z4916,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R Z1763 u97 97) u114 114),Z6226,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2480 112),Z7291,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3635⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z5096,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u99 Z2010 99),Z6898,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z2833,Z7500,Z2833,Z2833⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3974,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u21 Z1163 21),Z5173,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2045 48),Z6943,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2927 113),Z7544,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z341,Z4318,Z341,Z341⟩,⟨(R Z1408 u89 89),Z5445,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u99 Z2229 99),Z7075,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3143,(R Z7729 u89 89),Z3143,Z3143⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4734,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1581 32),Z5724,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2378 112),Z7201,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3460⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4959,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u68 Z1860 68),(R Z6358 u89 89),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2672,(R Z7434 u89 89),Z2672,Z2672⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4050,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1212 32),Z5253,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2084,Z6967,Z2084,Z2084⟩,⟨Z2988,(R Z7585 u89 89),Z2988,Z2988⟩⟩,⟨⟨(R u68 Z385 68),Z4406,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u96 Z1452 96),Z5480,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2269 112),Z7097,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3233,Z7764,Z3233,Z3233⟩⟩,⟨⟨Z678,Z4769,Z678,Z678⟩,⟨(R u32 Z1633 32),Z6029,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2410 48),Z7226,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3517⟩,⟨⟨(R Z984 u115 115),Z5011,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1924,(R Z6510 u89 89),Z1924,Z1924⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7462,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3761⟩⟩,⟨⟨⟨Z276,Z4154,Z276,Z276⟩,⟨(R (R Z1275 u9 9) u17 17),Z5306,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2156,Z6998,Z2156,Z2156⟩,⟨Z3032,Z7614,Z3032,Z3032⟩⟩,⟨⟨Z503,Z4498,Z503,Z503⟩,⟨Z1508,Z5602,Z1508,Z1508⟩,⟨Z2313,Z7131,Z2313,Z2313⟩,⟨Z3322,Z7815,Z3322,Z3322⟩⟩,⟨⟨Z719,Z4852,Z719,Z719⟩,⟨Z1712,Z6181,Z1712,Z1712⟩,⟨(R u48 Z2462 48),Z7266,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3589⟩,⟨⟨(R u68 Z1025 68),Z5066,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1972,Z6657,Z1972,Z1972⟩,⟨Z2791,Z7485,Z2791,Z2791⟩,Z3824⟩⟩,⟨⟨⟨Z300,Z4238,Z300,Z300⟩,⟨Z1347,Z5384,Z1347,Z1347⟩,⟨Z2183,Z7033,Z2183,Z2183⟩,⟨(R Z3099 u128 128),(R Z7705 u89 89),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z586 u4 4) u11 11),Z4606,(R (R Z586 u4 4) u11 11),(R (R Z586 u4 4) u11 11)⟩,⟨(R u96 Z1548 96),Z5657,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2341,Z7159,Z2341,Z2341⟩,Z3412⟩,⟨⟨(R u75 Z769 75),Z4923,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z6297,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R (R u112 Z2487 112) u128 128),Z7403,(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z3654⟩,⟨⟨(R u21 Z1101 21),Z5108,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u99 Z2016 99),Z6903,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R Z2838 u115 115),(R Z7516 u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),Z3870,(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97)⟩,⟨(R u118 Z1139 118),Z5133,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u99 Z2021 99),Z6910,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R Z2866 u54 54),Z7523,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u3 Z317 3),Z4262,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R Z1356 u89 89),Z5402,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2188,Z7043,Z2188,Z2188⟩,⟨Z3105,(R Z7711 u89 89),Z3105,Z3105⟩⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z4654,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u96 Z1559 96),Z5671,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2346,Z7171,Z2346,Z2346⟩,Z3433⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4929,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u99 Z1845 99),Z6318,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),Z7409,(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115)⟩,Z3666⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3994,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1193,Z5197,Z1193,Z1193⟩,⟨(R u112 Z2061 112),Z6949,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2946,Z7550,Z2946,Z2946⟩⟩,⟨⟨(R Z349 u67 67),Z4354,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1420 32),Z5455,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2234 75),Z7081,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u126 (R u118 Z3192 118) 126),Z7745,(R u126 (R u118 Z3192 118) 126),(R u126 (R u118 Z3192 118) 126)⟩⟩,⟨⟨Z653,Z4743,Z653,Z653⟩,⟨(R u96 Z1602 96),Z5742,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2389 112),Z7208,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3488⟩,⟨⟨(R Z931 u114 114),Z4982,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6386,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7441 u89 89),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3708⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4078,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u32 Z1221 32),Z5264,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2110,(R Z6984 u89 89),Z2110,Z2110⟩,⟨Z3006,Z7591,Z3006,Z3006⟩⟩,⟨⟨Z459,Z4430,Z459,Z459⟩,⟨Z1466,Z5498,Z1466,Z1466⟩,⟨(R u112 Z2280 112),Z7106,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3249,Z7799,Z3249,Z3249⟩⟩,⟨⟨Z695,Z4776,Z695,Z695⟩,⟨(R u96 Z1643 96),Z6090,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2431 112),(R Z7244 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3525⟩,⟨⟨Z990,Z5022,Z990,Z990⟩,⟨(R Z1950 u54 54),Z6542,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2763 118),Z7468,(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z3767⟩⟩,⟨⟨⟨Z287,Z4190,Z287,Z287⟩,⟨Z1309,Z5351,Z1309,Z1309⟩,⟨Z2167,Z7012,Z2167,Z2167⟩,⟨(R Z3049 u115 115),Z7622,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z510 u73 73),Z4526,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5619,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2326,Z7145,Z2326,Z2326⟩,⟨Z3337,Z7827,Z3337,Z3337⟩⟩,⟨⟨Z738,Z4875,Z738,Z738⟩,⟨Z1749,Z6201,Z1749,Z1749⟩,⟨(R u48 Z2471 48),Z7272,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3616⟩,⟨⟨Z1037,Z5072,Z1037,Z1037⟩,⟨(R Z1999 u35 35),Z6888,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2807,Z7491,Z2807,Z2807⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3880,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1148,Z5143,Z1148,Z1148⟩,⟨Z2030,Z6916,Z2030,Z2030⟩,⟨Z2872,Z7528,Z2872,Z2872⟩⟩,⟨⟨Z328,Z4278,Z328,Z328⟩,⟨Z1360,Z5432,Z1360,Z1360⟩,⟨(R u99 Z2217 99),Z7050,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R Z3131 u57 57),(R Z7716 u89 89),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z618,Z4690,Z618,Z618⟩,⟨(R u32 Z1573 32),Z5697,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2352 48),(R Z7191 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3445⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4934,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u99 Z1850 99),Z6326,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2647,Z7415,Z2647,Z2647⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4014,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R Z1197 u85 85),Z5225,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2070 112),Z6957,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u62 62),Z7561,(R (R (R Z2971 u50 50) u57 57) u62 62),(R (R (R Z2971 u50 50) u57 57) u62 62)⟩⟩,⟨⟨Z357,Z4378,Z357,Z357⟩,⟨(R u32 Z1432 32),Z5466,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2247 48),Z7087,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u126 Z3203 126),Z7750,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z666 u73 73),Z4754,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1606 96),Z5768,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2403 48),Z7214,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3495⟩,⟨⟨Z936,Z4991,Z936,Z936⟩,⟨Z1901,(R Z6407 u89 89),Z1901,Z1901⟩,⟨(R u49 Z2693 49),Z7446,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3722⟩⟩,⟨⟨⟨Z263,Z4122,Z263,Z263⟩,⟨(R u96 Z1236 96),Z5278,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6989 u89 89),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7596,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z478,Z4446,Z478,Z478⟩,⟨(R u21 Z1481 21),Z5537,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2287 112),(R Z7122 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3260 u128 128),Z7804,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z704,Z4802,Z704,Z704⟩,⟨(R u96 Z1648 96),Z6114,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2435 112),Z7249,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3553⟩,⟨⟨(R Z1015 u4 4),Z5058,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1955,Z6561,Z1955,Z1955⟩,⟨(R u118 Z2770 118),Z7473,(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3774⟩⟩,⟨⟨⟨Z292,Z4206,Z292,Z292⟩,⟨Z1316,Z5363,Z1316,Z1316⟩,⟨Z2172,Z7016,Z2172,Z2172⟩,⟨Z3074,(R Z7689 u89 89),Z3074,Z3074⟩⟩,⟨⟨(R u75 Z557 75),Z4542,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1521 32),Z5640,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2330,Z7150,Z2330,Z2330⟩,⟨Z3378,Z7841,Z3378,Z3378⟩⟩,⟨⟨Z748,Z4907,Z748,Z748⟩,⟨(R Z1760 u97 97),Z6210,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2476 112),Z7280,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3620⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5092,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z2006,Z6894,Z2006,Z2006⟩,⟨Z2821,Z7497,Z2821,Z2821⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3884,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1160 21),Z5158,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2039 48),Z6936,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2891 u128 128),Z7540,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z335,Z4302,Z335,Z335⟩,⟨(R u75 Z1403 75),Z5437,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u75 Z2225 75),(R Z7071 u89 89),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R u126 Z3137 126),(R Z7722 u89 89),(R u126 Z3137 126),(R u126 Z3137 126)⟩⟩,⟨⟨Z634,Z4718,Z634,Z634⟩,⟨(R u32 Z1578 32),Z5718,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2375 112),Z7196,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4951,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u99 (R u68 Z1854 68) 99),Z6346,(R u99 (R u68 Z1854 68) 99),(R u99 (R u68 Z1854 68) 99)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7420,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z4034,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,⟨(R u32 Z1203 32),Z5240,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2076 112),Z6963,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2982,(R Z7580 u89 89),Z2982,Z2982⟩⟩,⟨⟨(R Z378 u4 4),Z4394,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1446 96),Z5474,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2255 48),Z7093,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3222,Z7757,Z3222,Z3222⟩⟩,⟨⟨Z671,Z4763,Z671,Z671⟩,⟨(R u32 Z1630 32),Z5895,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2407 48),Z7220,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3510⟩,⟨⟨(R u3 Z953 3),Z5001,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R Z1920 u97 97),(R Z6502 u89 89),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u49 (R u21 Z2700 21) 49),Z7451,(R u49 (R u21 Z2700 21) 49),(R u49 (R u21 Z2700 21) 49)⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4138,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1245 96),Z5298,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2144,Z6994,Z2144,Z2144⟩,⟨Z3028,Z7609,Z3028,Z3028⟩⟩,⟨⟨Z497,Z4466,Z497,Z497⟩,⟨(R u21 Z1486 21),Z5597,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2303,(R Z7127 u89 89),Z2303,Z2303⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7812,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z714,Z4827,Z714,Z714⟩,⟨(R u96 Z1653 96),Z6174,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2457 48),Z7255,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3560⟩,⟨⟨Z1022,Z5063,Z1022,Z1022⟩,⟨Z1959,Z6641,Z1959,Z1959⟩,⟨(R u126 (R u118 Z2780 118) 126),Z7478,(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩,Z3820⟩⟩,⟨⟨⟨Z297,Z4226,Z297,Z297⟩,⟨Z1328,Z5381,Z1328,Z1328⟩,⟨Z2180,Z7021,Z2180,Z2180⟩,⟨Z3080,(R Z7694 u89 89),Z3080,Z3080⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4578,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1533 32),Z5653,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2338,Z7155,Z2338,Z2338⟩,Z3395⟩,⟨⟨(R u75 Z763 75),Z4917,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u99 Z1796 99),Z6230,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u112 Z2481 112),Z7398,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3637⟩,⟨⟨Z1095,Z5097,Z1095,Z1095⟩,⟨Z2013,Z6899,Z2013,Z2013⟩,⟨(R Z2834 u115 115),(R Z7512 u89 89),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u68 Z178 68),Z3978,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u21 Z1164 21),Z5177,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2047 48),Z6944,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2930 113),Z7545,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z342,Z4326,Z342,Z342⟩,⟨Z1413,Z5447,Z1413,Z1413⟩,⟨(R u99 (R u75 Z2230 75) 99),Z7076,(R u99 (R u75 Z2230 75) 99),(R u99 (R u75 Z2230 75) 99)⟩,⟨Z3147,(R Z7731 u89 89),Z3147,Z3147⟩⟩,⟨⟨Z646,Z4736,Z646,Z646⟩,⟨(R u32 Z1582 32),Z5727,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2385 112),Z7202,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3463⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4960,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u68 Z1863 68),(R Z6359 u89 89),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2673,(R Z7436 u89 89),Z2673,Z2673⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4054,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1215 32),Z5258,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6968,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u126 Z2991 126),(R Z7586 u89 89),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u68 Z386 68),Z4410,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u96 Z1456 96),Z5488,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2273 112),Z7099,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3234,Z7765,Z3234,Z3234⟩⟩,⟨⟨Z679,Z4770,Z679,Z679⟩,⟨(R u32 Z1637 32),Z6042,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2411 48),(R Z7238 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3519⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5014,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1925,(R Z6522 u89 89),Z1925,Z1925⟩,⟨(R u113 Z2718 113),Z7464,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3762⟩⟩,⟨⟨⟨Z277,Z4158,Z277,Z277⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5331,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2158,Z6999,Z2158,Z2158⟩,⟨Z3035,Z7615,Z3035,Z3035⟩⟩,⟨⟨(R Z506 u73 73),Z4510,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5603,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2314,Z7133,Z2314,Z2314⟩,⟨Z3328,Z7816,Z3328,Z3328⟩⟩,⟨⟨Z720,Z4854,Z720,Z720⟩,⟨Z1723,Z6183,Z1723,Z1723⟩,⟨(R u48 Z2464 48),Z7268,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3591⟩,⟨⟨(R u68 Z1027 68),Z5067,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1977,Z6701,Z1977,Z1977⟩,⟨Z2795,Z7486,Z2795,Z2795⟩,Z3826⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4242,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1352,Z5385,Z1352,Z1352⟩,⟨Z2184,Z7038,Z2184,Z2184⟩,⟨(R Z3100 u128 128),(R Z7706 u89 89),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z587 u4 4) u11 11),Z4618,(R (R Z587 u4 4) u11 11),(R (R Z587 u4 4) u11 11)⟩,⟨(R u126 (R u96 Z1549 96) 126),Z5658,(R u126 (R u96 Z1549 96) 126),(R u126 (R u96 Z1549 96) 126)⟩,⟨Z2342,Z7160,Z2342,Z2342⟩,Z3417⟩,⟨⟨Z770,Z4924,Z770,Z770⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z6298,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7404,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3658⟩,⟨⟨(R u21 Z1103 21),Z5116,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2017,Z6904,Z2017,Z2017⟩,⟨(R Z2839 u115 115),(R Z7518 u89 89),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28415 ok28415)
