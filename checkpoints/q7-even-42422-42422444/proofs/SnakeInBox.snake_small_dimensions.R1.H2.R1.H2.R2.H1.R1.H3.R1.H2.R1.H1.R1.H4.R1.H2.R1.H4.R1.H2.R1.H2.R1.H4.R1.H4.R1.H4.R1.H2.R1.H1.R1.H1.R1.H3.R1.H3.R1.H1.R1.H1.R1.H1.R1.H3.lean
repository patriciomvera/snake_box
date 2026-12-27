import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s19905 : Store4 := (node (node (node (node (node (node (lf 122889) (lf 9297996775047603634216) (lf 122889) (lf 122889)) (node (lf 137451571470490) (lf 1125991174495322120) (lf 137451571470490) (lf 137451571470490)) (node (lf 6241820749) (lf 1071947978161602598) (lf 6241820749) (lf 6241820749)) (lf 3293467)) (node (node (lf 117110136316053) (lf 9371927876426256826426) (lf 117110136316053) (lf 117110136316053)) (node (lf 125358017413317) (lf 107761535320076) (lf 125358017413317) (lf 125358017413317)) (node (lf 66528037642281) (lf 1107996566926999602) (lf 66528037642281) (lf 66528037642281)) (lf 3391829)) (node (node (lf 1315079681447624741) (lf 1157559254048997388) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 113813078204559) (lf 9002920913168100835342) (lf 113813078204559) (lf 113813078204559)) (lf 66528305913909) (lf 9371648630159615164432)) (node (node (lf 11879702697) (lf 17248583748) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748167) (lf 10335174682) (lf 119311441748167) (lf 119311441748167)) (lf 9372081034555501134010) (lf 6863008536317934354460))) (node (node (node (lf 1269903) (lf 9150503889449974857772) (lf 1269903) (lf 1269903)) (node (lf 9298010295745849426076) (lf 13153894408) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8523604059) (lf 9002920926362240368678) (lf 8523604059) (lf 8523604059)) (lf 3424553)) (node (node (lf 10330573028833030774804) (lf 9298239989218691383372) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 99135754527527676485861384) (lf 693632410356760590) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925227) (lf 111063962566726) (lf 1925227) (lf 1925227)) (lf 3309923)) (node (node (lf 57727112241161) (lf 882794047583322132) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027448521) (lf 693635709831168020) (lf 14027448521) (lf 14027448521)) (lf 9298276040563618382004) (lf 8043618164838932889616)) (node (node (lf 64324987297813) (lf 17248927854) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385241) (lf 127553684439066) (lf 5973385241) (lf 5973385241)) (lf 2089087) (lf 8043708243428550230044))) (node (node (node (lf 1171471) (lf 9372026949020989390894) (lf 1171471) (lf 1171471)) (node (lf 17114325151) (lf 16778215432) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 909834881834975274) (lf 17114587295) (lf 17114587295)) (lf 3350935)) (node (node (lf 14698143899) (lf 9372063002007264231514) (lf 14698143899) (lf 14698143899)) (node (lf 1486246157188956235) (lf 1107963581577854990) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 13503584176538449985582) (lf 134154512400466) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3342709)) (node (node (lf 33538124898341) (lf 1157540563290570778) (lf 33538124898341) (lf 33538124898341)) (node (lf 133055538430163) (lf 134150351650836) (lf 133055538430163) (lf 133055538430163)) (lf 1144050661371822294) (lf 6198817663272125448220)) (node (node (lf 135802505322663) (lf 9529573384) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909905995) (lf 1071947978161569828) (lf 52232909905995) (lf 52232909905995)) (lf 1056893) (lf 7379481342685233922078))) (node (node (node (lf 82209907356971112272592904) (lf 9371873831031705026614) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1515681) (lf 9002704739286475030540) (lf 1515681) (lf 1515681)) (node (lf 2105561) (lf 15972810794) (lf 2105561) (lf 2105561)) (lf 3424585)) (node (node (lf 52231030431771) (lf 141300398063624) (lf 52231030431771) (lf 52231030431771)) (node (lf 112713566560397) (lf 1071934784022069262) (lf 112713566560397) (lf 112713566560397)) (lf 111225898279995991730552880) (lf 3416479)) (node (node (lf 131403384938639) (lf 17248337958) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319253) (lf 8781397861293667696666) (lf 134704470319253) (lf 134704470319253)) (lf 2056315) (lf 6346436651858344083484)) (node (node (lf 16711622837) (lf 1125984577425457160) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066907) (lf 13288128548) (lf 122610245066907) (lf 122610245066907)) (lf 3326217) (lf 9371783745845017919518)))) (node (node (node (node (lf 581647) (lf 9371864816135868874792) (lf 581647) (lf 581647)) (node (lf 4094124061) (lf 115454224187400) (lf 4094124061) (lf 4094124061)) (node (lf 6241755165) (lf 909818389160411174) (lf 6241755165) (lf 6241755165)) (lf 3490077)) (node (node (lf 954862087519273109) (lf 9372062984415078187066) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 5839118407) (lf 9224281840953506480140) (lf 5839118407) (lf 5839118407)) (node (lf 132506789388489) (lf 15972810802) (lf 132506789388489) (lf 132506789388489)) (lf 3318163)) (node (node (lf 1368103) (lf 747675612126429198) (lf 1368103) (lf 1368103)) (node (lf 131405532684431) (lf 127552879132686) (lf 131405532684431) (lf 131405532684431)) (lf 139104664576213) (lf 8043492064049366286352)) (node (node (lf 16174686377) (lf 13288874054) (lf 16174686377) (lf 16174686377)) (node (lf 14967038163) (lf 107762474844186) (lf 14967038163) (lf 14967038163)) (lf 9372076526007534436538) (lf 7822257242551085383708))) (node (node (node (lf 1155085) (lf 9372026947921477763116) (lf 1155085) (lf 1155085)) (node (lf 8523341883) (lf 13288128520) (lf 8523341883) (lf 8523341883)) (node (lf 8523604047) (lf 8781695105466144456742) (lf 8523604047) (lf 8523604047)) (lf 3260715)) (node (node (lf 14563877013) (lf 9372026966613175435342) (lf 14563877013) (lf 14563877013)) (node (lf 128107132035271) (lf 84671925010446) (lf 128107132035271) (lf 128107132035271)) (node (lf 8255266891) (lf 115462277578826) (lf 8255266891) (lf 8255266891)) (lf 3342697)) (node (node (lf 128105521160359) (lf 1157540562887917588) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027399313) (lf 9224065672569438814228) (lf 14027399313) (lf 14027399313)) (lf 2023543) (lf 9372026932528314974224)) (node (node (lf 134153036562613) (lf 16778535034) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564384981) (lf 130852219371546) (lf 14564384981) (lf 14564384981)) (lf 115457138711704186634616894) (lf 9150566931048665137180))) (node (node (node (lf 43433863553039) (lf 8043618184630142189620) (lf 43433863553039) (lf 43433863553039)) (node (lf 466993) (lf 5682236762817187397644) (lf 466993) (lf 466993)) (node (lf 1056857) (lf 13288128554) (lf 1056857) (lf 1056857)) (lf 3473729)) (node (node (lf 51129237069845) (lf 9372081028500401651824) (lf 51129237069845) (lf 51129237069845)) (node (lf 14698520779) (lf 7231871352502177021966) (lf 14698520779) (lf 14698520779)) (node (lf 140203907735727) (lf 135256305746036) (lf 140203907735727) (lf 140203907735727)) (lf 3408249)) (node (node (lf 11812577420) (lf 17248239642) (lf 11812577420) (lf 11812577420)) (node (lf 51132995625029) (lf 84665751076890) (lf 51132995625029) (lf 51132995625029)) (lf 1144050111280234678) (lf 6715326497336932417564)) (node (node (lf 3825655849) (lf 81367216062472) (lf 3825655849) (lf 3825655849)) (node (lf 67626341195803) (lf 108856349114404) (lf 67626341195803) (lf 67626341195803)) (lf 2105597) (lf 6863008537417445982238))) (node (node (node (lf 792721505079378060) (lf 9372062982216054931510) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 2105505) (lf 9395535884) (lf 2105505) (lf 2105505)) (node (lf 9445732885817342951584) (lf 1108016358136594474) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293515)) (node (node (lf 10671579279) (lf 127554154201096) (lf 10671579279) (lf 10671579279)) (node (lf 990906280989769868) (lf 882783596854001678) (lf 990906280989769868) (lf 990906280989769868)) (lf 9445818464106941382832) (lf 3359103)) (node (node (lf 1071961176731410574) (lf 17247387690) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 134705007206597) (lf 891797393312661530) (lf 134705007206597) (lf 134705007206597)) (lf 68727731871803) (lf 6862963500321660567580)) (node (node (lf 33539064422427) (lf 107756703219720) (lf 33539064422427) (lf 33539064422427)) (node (lf 138003407855771) (lf 1126010965704917028) (lf 138003407855771) (lf 138003407855771)) (lf 3490065) (lf 8043708244528061857822)))) (node (node (node (node (lf 22541666230281) (lf 9372080988917983051816) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094009373) (lf 137447141097480) (lf 4094009373) (lf 4094009373)) (node (lf 16980353243) (lf 8560172046994641551398) (lf 16980353243) (lf 16980353243)) (lf 3522847)) (node (node (lf 14429708441) (lf 9371873840927309676616) (lf 14429708441) (lf 14429708441)) (node (lf 13826064583) (lf 130851279847436) (lf 13826064583) (lf 13826064583)) (node (lf 136905372803241) (lf 9002920942854914785348) (lf 136905372803241) (lf 136905372803241)) (lf 3473761)) (node (node (lf 1324087980348211239) (lf 17248141326) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8781650092566125265038) (lf 137448483930126) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 136905641205973) (lf 7379472327789397770256)) (node (node (lf 168228903354419) (lf 945866983227408458) (lf 168228903354419) (lf 168228903354419)) (node (lf 135804653068487) (lf 9002902905366661087258) (lf 135804653068487) (lf 135804653068487)) (lf 114852675792889672658288700) (lf 9150422815860589019164))) (node (node (node (lf 42334217805837) (lf 8043618181331607306286) (lf 42334217805837) (lf 42334217805837)) (node (lf 8523341871) (lf 1098989367538040840) (lf 8523341871) (lf 8523341871)) (node (lf 14967070927) (lf 9224443984833743274022) (lf 14967070927) (lf 14967070927)) (lf 3162419)) (node (node (lf 50029859676187) (lf 9298140914424935563348) (lf 50029859676187) (lf 50029859676187)) (node (lf 8560262142083443769540) (lf 9224065669270903930894) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943819) (lf 137452510462026) (lf 16040943819) (lf 16040943819)) (lf 3408241)) (node (node (lf 127555698294953) (lf 17248190484) (lf 127555698294953) (lf 127555698294953)) (node (lf 50033618231379) (lf 1071938082556952596) (lf 50033618231379) (lf 50033618231379)) (lf 1684415537923154006) (lf 6862891440528599253016)) (node (node (lf 1098981675520925844) (lf 747674506507681800) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14564368585) (lf 9224443978236673507354) (lf 14564368585) (lf 14564368585)) (lf 140204578824415) (lf 9372062967922403770396))) (node (node (node (lf 13892837519) (lf 9150566944242804670516) (lf 13892837519) (lf 13892837519)) (node (lf 1564849) (lf 7453124193896525578252) (lf 1564849) (lf 1564849)) (node (lf 1827033) (lf 13556596778) (lf 1827033) (lf 1827033)) (lf 3178821)) (node (node (lf 103914386137229) (lf 2105377) (lf 103914386137229) (lf 103914386137229)) (node (lf 1053962173398221003) (lf 9076545759876487626766) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 140203773255855) (lf 3506553)) (node (node (lf 1433647) (lf 141302814277668) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 1044919782924910618) (lf 64327135043605) (lf 64327135043605)) (lf 113643749955258445145505848) (lf 7600770212876601507868)) (node (node (lf 8120639541) (lf 747682203089190920) (lf 8120639541) (lf 8120639541)) (node (lf 67626072629275) (lf 137447141097508) (lf 67626072629275) (lf 67626072629275)) (lf 3252619) (lf 7527109338470707314718))) (node (node (node (lf 1220629) (lf 8043708259921224646714) (lf 1220629) (lf 1220629)) (node (lf 1459212463857270853) (lf 8781397853597086302220) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1990891) (lf 1071964470836232242) (lf 1990891) (lf 1990891)) (lf 3359055)) (node (node (lf 270365) (lf 141303619682312) (lf 270365) (lf 270365)) (node (lf 43435743043599) (lf 1125977980355887118) (lf 43435743043599) (lf 43435743043599)) (lf 16443662547) (lf 3506559)) (node (node (lf 3288719405) (lf 1318962) (lf 3288719405) (lf 3288719405)) (node (lf 8117540287063797563540) (lf 1071941381091835930) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140204713140467) (lf 8043555121041219354652)) (node (node (lf 67623924949035) (lf 135247849357320) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675162) (lf 16375513124) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3375385) (lf 9150566932148176764958)))) (node (node (node (node (lf 9740205152083657228297) (lf 8043618180232095678508) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 12685058221) (lf 130849266089992) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 9224254833649393369126) (lf 14832738461) (lf 14832738461)) (lf 3260709)) (node (node (lf 14362591384) (lf 9372081006510169096264) (lf 14362591384) (lf 14362591384)) (node (lf 57729259987013) (lf 9224443970540092112908) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621449384) (lf 127556503011396) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3162467)) (node (node (lf 12215238823) (lf 1157559254183215118) (lf 12215238823) (lf 12215238823)) (node (lf 7583965257) (lf 9224470993237368012814) (lf 7583965257) (lf 7583965257)) (lf 139104664330421) (lf 9371720687753653223440)) (node (node (lf 29140480991253) (lf 1157552661676752978) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401685) (lf 115459056353306) (lf 5973401685) (lf 5973401685)) (lf 139105067245757) (lf 8043681221830785957916))) (node (node (node (lf 13758505101) (lf 7600959373956556062766) (lf 13758505101) (lf 13758505101)) (node (lf 12819292319) (lf 1071984262045827080) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 111055640870954) (lf 17114587351) (lf 17114587351)) (lf 3309875)) (node (node (lf 1270064576834273307) (lf 9372081014206750490710) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1663051) (lf 891790796242845710) (lf 1663051) (lf 1663051)) (node (lf 69826572574799) (lf 9224471026222716846154) (lf 69826572574799) (lf 69826572574799)) (lf 3506545)) (node (node (lf 1342130966965354539) (lf 1157562553120800788) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 185823505596499) (lf 108861583835156) (lf 185823505596499) (lf 185823505596499)) (lf 140204444672183) (lf 9371765728147973521432)) (node (node (lf 65424633258023) (lf 1071933684510195720) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564270233) (lf 91262820859940) (lf 14564270233) (lf 14564270233)) (lf 9445881521099197104318) (lf 6862963501421172195358))) (node (node (node (lf 26939175854093) (lf 9372080995515052818484) (lf 26939175854093) (lf 26939175854093)) (node (lf 1548465) (lf 81373255860236) (lf 1548465) (lf 1548465)) (node (lf 1810641) (lf 14093533226) (lf 1810641) (lf 1810641)) (lf 3293509)) (node (node (lf 8117414157133615939724) (lf 88520215609352) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 100344237589254090412032012) (lf 909805195020812302) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1144046262788145326) (lf 3244411)) (node (node (lf 61026049777679) (lf 91270269976614) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510330785989) (lf 1107970178647621658) (lf 121510330785989) (lf 121510330785989)) (lf 9445854497302812360920) (lf 8855148809891132719132)) (node (node (lf 12416639145) (lf 10334978056) (lf 12416639145) (lf 12416639145)) (node (lf 121510733439131) (lf 137447141163044) (lf 121510733439131) (lf 121510733439131)) (lf 3482023) (lf 8043618172535514284062))) (node (node (node (lf 1243022086335823893) (lf 8043744288718243676218) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 117111747322053) (lf 9395650572) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 13288128562) (lf 16443547845) (lf 16443547845)) (lf 3227987)) (node (node (lf 1319069) (lf 1157540562351046668) (lf 1319069) (lf 1319069)) (node (lf 131405666967751) (lf 7748542316153569624078) (lf 131405666967751) (lf 131405666967751)) (lf 1126035163149394130) (lf 6862891436130552741904)) (node (node (lf 7583703085) (lf 1157533969039278148) (lf 7583703085) (lf 7583703085)) (node (lf 65426915254355) (lf 882790193923768346) (lf 65426915254355) (lf 65426915254355)) (lf 140204578857179) (lf 8043564128240474112028)) (node (node (lf 104466222637210) (lf 882796790993436680) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241869909) (lf 882796790993469478) (lf 6241869909) (lf 6241869909)) (lf 3490073) (lf 9372080983420424912926))))) (node (node (node (node (node (lf 319497) (lf 9371783751342576058408) (lf 319497) (lf 319497)) (node (lf 137451705688218) (lf 3355787272) (lf 137451705688218) (lf 137451705688218)) (node (lf 8389369941) (lf 1098969576328478758) (lf 8389369941) (lf 8389369941)) (lf 3375389)) (node (node (lf 117110136348821) (lf 9298239979323086733370) (lf 117110136348821) (lf 117110136348821)) (node (lf 125358554284229) (lf 108861046964236) (lf 125358554284229) (lf 125358554284229)) (node (lf 66527500509225) (lf 1126010965704917042) (lf 66527500509225) (lf 66527500509225)) (lf 3424597)) (node (node (lf 160531650773029) (lf 1157560353560641548) (lf 160531650773029) (lf 160531650773029)) (node (lf 131405532717199) (lf 9076707889463073259534) (lf 131405532717199) (lf 131405532717199)) (lf 68727329169461) (lf 6346391609265000529936)) (node (node (lf 16174686383) (lf 945864784204152902) (lf 16174686383) (lf 16174686383)) (node (lf 14564384979) (lf 1098962979258777626) (lf 14564384979) (lf 14564384979)) (lf 9372081034555501002938) (lf 7379535384781250838556))) (node (node (node (lf 1663119) (lf 9298077842039919706156) (lf 1663119) (lf 1663119)) (node (lf 4228341815) (lf 1071964470836232200) (lf 4228341815) (lf 4228341815)) (node (lf 6376087583) (lf 9224281855247157641254) (lf 6376087583) (lf 6376087583)) (lf 3162411)) (node (node (lf 10330573028833030774792) (lf 9372026965513663807564) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 114912455614661) (lf 6125012664882062114830) (lf 114912455614661) (lf 114912455614661)) (node (lf 8255299691) (lf 115462009143366) (lf 8255299691) (lf 8255299691)) (lf 3342691)) (node (node (lf 57727112224777) (lf 891801246838079508) (lf 57727112224777) (lf 57727112224777)) (node (lf 16174948559) (lf 7305604288900155785236) (lf 16174948559) (lf 16174948559)) (lf 9150688575524852891828) (lf 7527172381168909221904)) (node (node (lf 93091568025198314593222676) (lf 17248977012) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8120901705) (lf 9003056027753991962650) (lf 8120901705) (lf 8120901705)) (lf 69827243729007) (lf 8043735265026314502172))) (node (node (node (lf 2080514063) (lf 9372062977818008420398) (lf 2080514063) (lf 2080514063)) (node (lf 516153) (lf 1099009158747635720) (lf 516153) (lf 516153)) (node (lf 778329) (lf 13153894442) (lf 778329) (lf 778329)) (lf 3375425)) (node (node (lf 981886983952629915) (lf 9372081016405773746266) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1486246157188972619) (lf 1125977980355772430) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 140203907735787) (lf 135254024044626) (lf 140203907735787) (lf 140203907735787)) (lf 3211639)) (node (node (lf 24741897609229) (lf 10335035418) (lf 24741897609229) (lf 24741897609229)) (node (lf 133055538446547) (lf 9224443974938138624020) (lf 133055538446547) (lf 133055538446547)) (lf 1144050661371822262) (lf 6346391615862070296604)) (node (node (lf 16577388711) (lf 693635708220506120) (lf 16577388711) (lf 16577388711)) (node (lf 52232909905947) (lf 1107976775717404708) (lf 52232909905947) (lf 52232909905947)) (lf 1056889) (lf 8043564129339985739806))) (node (node (node (lf 82209907429036952849072140) (lf 9371900852629469298742) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 2105529) (lf 9076491715581447454732) (lf 2105529) (lf 2105529)) (node (lf 1777825) (lf 16375513130) (lf 1777825) (lf 1777825)) (lf 3195211)) (node (node (lf 10551960966121102983182) (lf 108862456250376) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 121509793800333) (lf 1098956382188945422) (lf 121509793800333) (lf 121509793800333)) (lf 13577380161131920359472) (lf 3473789)) (node (node (lf 855780697969049742) (lf 1071947981584711718) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 134704738771141) (lf 9224119719063502241818) (lf 134704738771141) (lf 134704738771141)) (lf 69827377979499) (lf 8043537106642709839900)) (node (node (lf 12416524441) (lf 91262015537160) (lf 12416524441) (lf 12416524441)) (node (lf 138003676356811) (lf 945866977925742628) (lf 138003676356811) (lf 138003676356811)) (lf 3244301) (lf 7600959365160463040542)))) (node (node (node (node (lf 581671) (lf 9298140890235679752232) (lf 581671) (lf 581671)) (node (lf 8389107771) (lf 344072) (lf 8389107771) (lf 8389107771)) (node (lf 8389369885) (lf 11140481062) (lf 8389369885) (lf 8389369885)) (lf 3359007)) (node (node (lf 116560313385109) (lf 9372080998813587701818) (lf 116560313385109) (lf 116560313385109)) (node (lf 1468220762757857351) (lf 115458116829196) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 136904835899561) (lf 16778215474) (lf 136904835899561) (lf 136904835899561)) (lf 3375457)) (node (node (lf 3154452519) (lf 1157516373229092878) (lf 3154452519) (lf 3154452519)) (node (lf 8781650092566125297862) (lf 130851414065166) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104664576181) (lf 6346436645261274316816)) (node (node (lf 16174686353) (lf 17248600134) (lf 16174686353) (lf 16174686353)) (node (lf 135804116164807) (lf 9224254827052323602458) (lf 135804116164807) (lf 135804116164807)) (lf 2072701) (lf 7896044218846057807900))) (node (node (node (lf 24740957921293) (lf 9372062976718496792620) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228309023) (lf 945866977925742600) (lf 4228309023) (lf 4228309023)) (node (lf 6375989279) (lf 9076843010646034153510) (lf 6375989279) (lf 6375989279)) (lf 3309867)) (node (node (lf 972878685320454292) (lf 9372062995410194464846) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 128107668906183) (lf 8781343811501069385742) (lf 128107668906183) (lf 128107668906183)) (node (lf 8255266859) (lf 127556905664586) (lf 8255266859) (lf 8255266859)) (lf 3211631)) (node (node (lf 101166882300070) (lf 1044923634168954900) (lf 101166882300070) (lf 101166882300070)) (node (lf 16174948497) (lf 1071938082556903444) (lf 16174948497) (lf 16174948497)) (lf 69827109511255) (lf 9372062961325334003728)) (node (node (lf 1098981675520925844) (lf 17249026170) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14564384969) (lf 134150754304026) (lf 14564384969) (lf 14564384969)) (lf 115457138711704186097745982) (lf 9298140883638609985564))) (node (node (node (lf 5301854223) (lf 9150422829054728552500) (lf 5301854223) (lf 5301854223)) (node (lf 96718788214909369626001440) (lf 639588115316588556) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 729121) (lf 1071965570347876394) (lf 729121) (lf 729121)) (lf 3506497)) (node (node (lf 85837127663781805736280084) (lf 9372081032898448162936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15772262603) (lf 7453232281387094294542) (lf 15772262603) (lf 15772262603)) (node (lf 132507191861423) (lf 9224471046013926146158) (lf 132507191861423) (lf 132507191861423)) (lf 3424633)) (node (node (lf 103365905588364) (lf 1157559254988521498) (lf 103365905588364) (lf 103365905588364)) (node (lf 64327135158341) (lf 891797393312612378) (lf 64327135158341) (lf 64327135158341)) (lf 2039929) (lf 6862900449926877265948)) (node (node (lf 3825655833) (lf 9932275720) (lf 3825655833) (lf 3825655833)) (node (lf 67626072694859) (lf 111055640805412) (lf 67626072694859) (lf 67626072694859)) (lf 2105593) (lf 8043600158137004769310))) (node (node (node (lf 7674638256168252850316) (lf 9372080996614564446262) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9445588753034933305504) (lf 7231871351402665394188) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2900074) (lf 1126030756914511914) (lf 2900074) (lf 2900074)) (lf 3342667)) (node (node (lf 8191210140627843104910) (lf 141302814277640) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 990906280989720716) (lf 909805195020877838) (lf 990906280989720716) (lf 990906280989720716)) (lf 1153054011328954544) (lf 3383707)) (node (node (lf 8781505959783715618958) (lf 1318954) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330671253) (lf 945840589646413850) (lf 121510330671253) (lf 121510330671253)) (lf 69827243499579) (lf 7379472334386467536924)) (node (node (lf 67624059232283) (lf 294920) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003407790235) (lf 14093533220) (lf 138003407790235) (lf 138003407790235)) (lf 3522833) (lf 8043735266125826129950)))) (node (node (node (node (lf 40133852274697) (lf 9371729710346070769708) (lf 40133852274697) (lf 40133852274697)) (node (lf 8389107757) (lf 107756703334408) (lf 8389107757) (lf 8389107757)) (node (lf 14832853149) (lf 107763280150566) (lf 14832853149) (lf 14832853149)) (lf 3178789)) (node (node (lf 14429905049) (lf 9150666034429723279432) (lf 14429905049) (lf 14429905049)) (node (lf 14362935495) (lf 134149814779916) (lf 14362935495) (lf 14362935495)) (node (lf 132506789159081) (lf 9076707919149887209540) (lf 132506789159081) (lf 132506789159081)) (lf 3490145)) (node (node (lf 100617059377319) (lf 1071945231530573838) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436465229) (lf 9003083042754686468110) (lf 5436465229) (lf 5436465229)) (lf 136905641074869) (lf 7822194185559232315408)) (node (node (lf 168229171789875) (lf 1044946175029739594) (lf 168229171789875) (lf 168229171789875)) (node (lf 14967038151) (lf 9076689881661633511450) (lf 14967038151) (lf 14967038151)) (lf 14020102025499227422780) (lf 9297996768450533867548))) (node (node (node (lf 1207006483456327693) (lf 8855274920576303972398) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 8523341855) (lf 1126010965704917000) (lf 8523341855) (lf 8523341855)) (node (lf 17114587355) (lf 9076897053841562697766) (lf 17114587355) (lf 17114587355)) (lf 3195187)) (node (node (lf 50031738724379) (lf 9372026969911710318676) (lf 50031738724379) (lf 50031738724379)) (node (lf 972891882211819716) (lf 747675606019506190) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16846250187) (lf 9076870052035007725642) (lf 16846250187) (lf 16846250187)) (lf 3441009)) (node (node (lf 32438747504683) (lf 1098966829697499156) (lf 32438747504683) (lf 32438747504683)) (node (lf 1522266157846528083) (lf 1098959680723828756) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 1684412239320891446) (lf 8043483061248158040088)) (node (node (lf 1499191) (lf 76968632614920) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 9076897047244492931098) (lf 16711885013) (lf 16711885013)) (lf 140204578824383) (lf 9372080982320913285148))) (node (node (node (lf 113811198828687) (lf 9298140896832749518900) (lf 113811198828687) (lf 113811198828687)) (node (lf 1564833) (lf 78074720927756) (lf 1564833) (lf 1564833)) (node (lf 2105567) (lf 1071967769371164714) (lf 2105567) (lf 2105567)) (lf 3195205)) (node (node (lf 121508719730837) (lf 137449759055994) (lf 121508719730837) (lf 121508719730837)) (node (lf 1679437) (lf 9224119712466432475150) (lf 1679437) (lf 1679437)) (lf 1144046262788374734) (lf 3539321)) (node (node (lf 25841409253391) (lf 1318948) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974726248130400632852) (lf 10335059994) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 113643749955257345633878072) (lf 7822131141761518780444)) (node (node (lf 3825541145) (lf 84665214124040) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608357357961242) (lf 111055640870948) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3350935) (lf 7600896314765679738910))) (node (node (node (lf 29139004497941) (lf 8855364999165921312826) (lf 29139004497941) (lf 29139004497941)) (node (lf 178125984563269) (lf 9395585036) (lf 178125984563269) (lf 178125984563269)) (node (lf 16242262244) (lf 1107993268392067122) (lf 16242262244) (lf 16242262244)) (lf 3539279)) (node (node (lf 270361) (lf 141303753916424) (lf 270361) (lf 270361)) (node (lf 61028197556239) (lf 7453367389375915655182) (lf 61028197556239) (lf 61028197556239)) (lf 16846348531) (lf 3539327)) (node (node (lf 3288719377) (lf 2105394) (lf 3288719377) (lf 3288719377)) (node (lf 9003002018649834406036) (lf 1098962979258712090) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140204713140459) (lf 9297933718055750565916)) (node (node (lf 67623924949019) (lf 137447141048328) (lf 67623924949019) (lf 67623924949019)) (node (lf 9224371956933029609626) (lf 1099009158747635748) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3408153) (lf 9298140884738121613342)))) (node (node (node (node (lf 1171597) (lf 9297996777246626889772) (lf 1171597) (lf 1171597)) (node (lf 12685058205) (lf 134148203626504) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 108862791794726) (lf 16980353181) (lf 16980353181)) (lf 3309861)) (node (node (lf 14362787992) (lf 9298113888429124780108) (lf 14362787992) (lf 14362787992)) (node (lf 40136939708425) (lf 666610812995141646) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992018976014504) (lf 134153572876356) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3195235)) (node (node (lf 1384489) (lf 88520618442772) (lf 1384489) (lf 1384489)) (node (lf 5436416017) (lf 9224480000436622770190) (lf 5436416017) (lf 5436416017)) (lf 134705544077493) (lf 7379481334988652527632)) (node (node (lf 64324987412517) (lf 14094180434) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901719) (lf 9002956948562189631514) (lf 8120901719) (lf 8120901719)) (lf 139104664395965) (lf 7822338307344378200092))) (node (node (node (lf 13758603405) (lf 9298086850338686091310) (lf 13758603405) (lf 13758603405)) (node (lf 17114325175) (lf 15972810760) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 409642) (lf 14967038111) (lf 14967038111)) (lf 3326259)) (node (node (lf 1270064576834289691) (lf 9298239996915272777818) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 50033081294923) (lf 909805195020763150) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574767) (lf 9224480033421971603530) (lf 69826572574767) (lf 69826572574767)) (lf 3539313)) (node (node (lf 1342130966965370923) (lf 747686059164614682) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 120410953392339) (lf 115458653700116) (lf 120410953392339) (lf 120410953392339)) (lf 136905775308983) (lf 8043618169236979400728)) (node (node (lf 12416639143) (lf 1098955282677071880) (lf 12416639143) (lf 12416639143)) (node (lf 1794139) (lf 882796790993436708) (lf 1794139) (lf 1794139)) (lf 9445881518900173848766) (lf 7527046288075924013086))) (node (node (node (lf 44531361898509) (lf 8043618185729653817398) (lf 44531361898509) (lf 44531361898509)) (node (lf 1548449) (lf 6125012663782550487052) (lf 1548449) (lf 1548449)) (node (lf 2105565) (lf 15570108458) (lf 2105565) (lf 2105565)) (lf 3342661)) (node (node (lf 8117414157133615890572) (lf 141296773742600) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12249052440094493409292) (lf 945833992576647182) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 1144045712696787118) (lf 3277179)) (node (node (lf 91277957943850287122137102) (lf 882796797234806822) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330785941) (lf 1125984577425539098) (lf 121510330785941) (lf 121510330785941)) (lf 9445854497302812229816) (lf 9150296715071022415900)) (node (node (lf 12416639129) (lf 1071941381091704840) (lf 12416639129) (lf 12416639129)) (node (lf 138003542139083) (lf 909834881834975268) (lf 138003542139083) (lf 138003542139083)) (lf 3514795) (lf 8855274911780210950174))) (node (node (node (lf 1243039678521868309) (lf 8855419042361449857082) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 125907840344261) (lf 1071933684510507020) (lf 125907840344261) (lf 125907840344261)) (node (lf 134155989721284) (lf 1126008766681628722) (lf 134155989721284) (lf 134155989721284)) (lf 3277139)) (node (node (lf 1319065) (lf 9395511308) (lf 1319065) (lf 1319065)) (node (lf 114912858267791) (lf 8560199055398266290190) (lf 114912858267791) (lf 114912858267791)) (lf 2007157) (lf 7379400270195359711248)) (node (node (lf 3288670225) (lf 1044942876494856260) (lf 3288670225) (lf 3288670225)) (node (lf 65427317907539) (lf 891797393312727066) (lf 65427317907539) (lf 65427317907539)) (lf 140204578791643) (lf 9371729701549977747484)) (node (node (lf 137451705696443) (lf 909818389160312840) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869901) (lf 909818389160345638) (lf 6241869901) (lf 6241869901)) (lf 3522841) (lf 7527046293573482151976))))) (node (node (node (node (node (lf 581641) (lf 8855337967672552390696) (lf 581641) (lf 581641)) (node (lf 4094124085) (lf 107756703268872) (lf 4094124085) (lf 4094124085)) (node (lf 6241820701) (lf 1107976775717437478) (lf 6241820701) (lf 6241820701)) (lf 3391773)) (node (node (lf 98966516727957) (lf 9372026955618059157562) (lf 98966516727957) (lf 98966516727957)) (node (lf 125358554316997) (lf 111060070252556) (lf 125358554316997) (lf 125358554316997)) (node (lf 1621361844068098120) (lf 14093533234) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3359063)) (node (node (lf 160532187643941) (lf 1157509776159227918) (lf 160532187643941) (lf 160532187643941)) (node (lf 131406606491847) (lf 9224281842053018107918) (lf 131406606491847) (lf 131406606491847)) (lf 1675407239156768820) (lf 6862900443329807499280)) (node (node (lf 16174686381) (lf 1044943976006484038) (lf 16174686381) (lf 16174686381)) (node (lf 14564384967) (lf 1107970178647736346) (lf 14564384967) (lf 14564384967)) (lf 9372081034554964132026) (lf 7527109337371195686940))) (node (node (node (lf 1663131) (lf 9371864818334892130348) (lf 1663131) (lf 1663131)) (node (lf 4228341807) (lf 1107993268392067080) (lf 4228341807) (lf 4228341807)) (node (lf 8523604055) (lf 115459861659686) (lf 8523604055) (lf 8523604055)) (lf 3195179)) (node (node (lf 84628054252200188107194376) (lf 9372062994310682837068) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 119310502125765) (lf 693632410759413774) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449960523) (lf 127556637229126) (lf 7449960523) (lf 7449960523)) (lf 3178857)) (node (node (lf 89464347826477860678582280) (lf 909815645347594260) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027432137) (lf 84672327663636) (lf 14027432137) (lf 14027432137)) (lf 9298262528114529304756) (lf 7600959357463881646096)) (node (node (lf 134702859460757) (lf 16510099574) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973286937) (lf 9076843004048964386842) (lf 5973286937) (lf 5973286937)) (lf 69827243728959) (lf 9298113862040845713436))) (node (node (node (lf 25840603766799) (lf 9372080992216517935150) (lf 25840603766799) (lf 25840603766799)) (node (lf 516145) (lf 1126030756914511880) (lf 516145) (lf 516145)) (node (lf 778321) (lf 1098986069003108394) (lf 778321) (lf 778321)) (lf 3408193)) (node (node (lf 1286173) (lf 9298276037806919712880) (lf 1286173) (lf 1286173)) (node (lf 120410416455883) (lf 747675606287958030) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192090799) (lf 134155988795496) (lf 132507192090799) (lf 132507192090799)) (lf 3252619)) (node (node (lf 103365905588364) (lf 10805788698) (lf 103365905588364) (lf 103365905588364)) (node (lf 1744981) (lf 747682203089272858) (lf 1744981) (lf 1744981)) (lf 1117028513516011702) (lf 6420178592157042720796)) (node (node (lf 1107989974287311014) (lf 81366276538376) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 67626341195851) (lf 1125991174495322148) (lf 67626341195851) (lf 67626341195851)) (lf 1056881) (lf 6862999530218191224862))) (node (node (node (lf 82209907429036952849072136) (lf 9371909859828724056118) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1450145) (lf 9224065668171392303116) (lf 1450145) (lf 1450145)) (node (lf 2105553) (lf 16778215466) (lf 2105553) (lf 2105553)) (lf 3244363)) (node (node (lf 10551960982613844549658) (lf 141300532297736) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 990906280989769924) (lf 1107963581577904142) (lf 990906280989769924) (lf 990906280989769924)) (lf 132507191877809) (lf 3506557)) (node (node (lf 1071961176731410598) (lf 1098969579348983846) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 119311307415701) (lf 84665751126042) (lf 119311307415701) (lf 119311307415701)) (lf 69827377979483) (lf 9371702679952213475356)) (node (node (lf 16711622825) (lf 2818867208) (lf 16711622825) (lf 16711622825)) (node (lf 138003407855819) (lf 1071967769371164708) (lf 138003407855819) (lf 138003407855819)) (lf 3440913) (lf 8043681222930297585694)))) (node (node (node (node (lf 1677860873) (lf 9371927866530652176424) (lf 1677860873) (lf 1677860873)) (node (lf 4094074909) (lf 134148203560968) (lf 4094074909) (lf 4094074909)) (node (lf 14832853205) (lf 1071947978161668134) (lf 14832853205) (lf 14832853205)) (lf 3408159)) (node (node (lf 116560313417877) (lf 8855365006862502707272) (lf 116560313417877) (lf 116560313417877)) (node (lf 118211393167559) (lf 127552744914956) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108474212521) (lf 1126030756914511922) (lf 128108474212521) (lf 128108474212521)) (lf 3408225)) (node (node (lf 3691323431) (lf 1044923633766301710) (lf 3691323431) (lf 3691323431)) (node (lf 8191291231262545068174) (lf 134149948997646) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104933028053) (lf 6715389541134645952528)) (node (node (lf 32439284441139) (lf 1157555959406379078) (lf 32439284441139) (lf 32439284441139)) (node (lf 14430134471) (lf 7748524308352129875994) (lf 14430134471) (lf 14430134471)) (lf 68727732084797) (lf 8043618171436002656284))) (node (node (node (lf 42333143965709) (lf 9372080991117006307372) (lf 42333143965709) (lf 42333143965709)) (node (lf 8523341879) (lf 13556596744) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 134151559610406) (lf 8523603999) (lf 8523603999)) (lf 3326251)) (node (node (lf 1269787) (lf 9372081009808703979598) (lf 1269787) (lf 1269787)) (node (lf 128107132035269) (lf 9002704740385986658318) (lf 128107132035269) (lf 128107132035269)) (node (lf 7181262891) (lf 130855440597066) (lf 7181262891) (lf 7181262891)) (lf 3244399)) (node (node (lf 1044936280432255142) (lf 1157552657516003348) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8855378520966094717072) (lf 8781397857995132813332) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 66528440148023) (lf 9372080975723843518480)) (node (node (lf 134152768102548) (lf 1126035157578367094) (lf 134152768102548) (lf 134152768102548)) (node (lf 16711885015) (lf 135250265948186) (lf 16711885015) (lf 16711885015)) (lf 115457138711701987074490430) (lf 9371927859933582409756))) (node (node (node (lf 43433863667727) (lf 9371783757939645825076) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564861) (lf 6124958620587021942796) (lf 1564861) (lf 1564861)) (node (lf 106390194915959185433296928) (lf 1107994367903711274) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522881)) (node (node (lf 85837127663781805736280076) (lf 88520216551438) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 129207314800843) (lf 91268994875406) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773485263) (lf 9224480053213180903534) (lf 140203773485263) (lf 140203773485263)) (lf 3449251)) (node (node (lf 12617883788) (lf 1157562553523453978) (lf 12617883788) (lf 12617883788)) (node (lf 46734814781461) (lf 909811792090529818) (lf 46734814781461) (lf 46734814781461)) (lf 66528440393833) (lf 7379409283991684235292)) (node (node (lf 8120639543) (lf 1098959680723648520) (lf 8120639543) (lf 8120639543)) (node (lf 50033349713947) (lf 130849266024484) (lf 50033349713947) (lf 50033349713947)) (lf 2105585) (lf 9371765731446508404766))) (node (node (node (lf 936845490254913678) (lf 8043681238323460374586) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1613893) (lf 8560036924712169029644) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 1108019656671526954) (lf 1925349) (lf 1925349)) (lf 3391821)) (node (node (lf 1318945) (lf 2105352) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 9529868302) (lf 1695823) (lf 1695823)) (lf 16577896691) (lf 3408255)) (node (node (lf 1071961176664227982) (lf 2105386) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470204565) (lf 1044919782924959770) (lf 134704470204565) (lf 134704470204565)) (lf 13946297033705294348346) (lf 7527046286976412385308)) (node (node (lf 67624193450011) (lf 130849265975304) (lf 67624193450011) (lf 67624193450011)) (node (lf 9224371956933029675210) (lf 1126015363751493668) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293461) (lf 8043744273325080887326)))) (node (node (node (node (lf 40134926016521) (lf 9371765739143089799212) (lf 40134926016521) (lf 40134926016521)) (node (lf 8389107741) (lf 111055640870920) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 8781532975879558823974) (lf 14832804045) (lf 14832804045)) (lf 3195173)) (node (node (lf 14429905055) (lf 9372026963314640552008) (lf 14429905055) (lf 14429905055)) (node (lf 14362984647) (lf 135249326424076) (lf 14362984647) (lf 14362984647)) (node (lf 136904835670185) (lf 9224281871739832057924) (lf 136904835670185) (lf 136904835670185)) (lf 3514795)) (node (node (lf 11678318759) (lf 1157555955648282638) (lf 11678318759) (lf 11678318759)) (node (lf 5436465169) (lf 9076870019049658892302) (lf 5436465169) (lf 5436465169)) (lf 139104664461525) (lf 9150359758868735950864)) (node (node (lf 168229171806259) (lf 13557309514) (lf 168229171806259) (lf 168229171806259)) (node (lf 16577650887) (lf 9224263834251578359834) (lf 16577650887) (lf 16577650887)) (lf 14020102025498824769596) (lf 9371783744745506291740))) (node (node (node (lf 1207006484530167821) (lf 9297996778346138517550) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12819325111) (lf 14093533192) (lf 12819325111) (lf 12819325111)) (node (lf 14967070879) (lf 107756703334442) (lf 14967070879) (lf 14967070879)) (lf 3227955)) (node (node (lf 50031738740763) (lf 9372081013107238862932) (lf 50031738740763) (lf 50031738740763)) (node (lf 1044953874766045382) (lf 78068144439310) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 137454927306954) (lf 9224444004624952574026) (lf 137454927306954) (lf 137454927306954)) (lf 3457393)) (node (node (lf 1342104577880981547) (lf 1157559254585868308) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 185823237144659) (lf 1044916484390141972) (lf 185823237144659) (lf 185823237144659)) (lf 1684415537855774774) (lf 6862900447727854010392)) (node (node (lf 65424767508531) (lf 882782497342062600) (lf 65424767508531) (lf 65424767508531)) (node (lf 14564368537) (lf 9224480007033692536858) (lf 14564368537) (lf 14564368537)) (lf 9445881521099734106334) (lf 6862945487022662680606))) (node (node (node (lf 927837191354318991) (lf 9371927873127721943092) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 2105535) (lf 8781289767206029213708) (lf 2105535) (lf 2105535)) (node (lf 1826977) (lf 1107996566926999594) (lf 1826977) (lf 1826977)) (lf 3227973)) (node (node (lf 8117288054694580748428) (lf 88520081375240) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 44535388921925) (lf 78068681359374) (lf 44535388921925) (lf 44535388921925)) (lf 1144046262788374702) (lf 3187075)) (node (node (lf 61026049810471) (lf 2105380) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762974726248130400518164) (lf 1071941381091786778) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 136905775554793) (lf 7895918118056491204636)) (node (node (lf 8120639513) (lf 84665750994952) (lf 8120639513) (lf 8120639513)) (node (lf 121510733439179) (lf 409636) (lf 121510733439179) (lf 121510733439179)) (lf 3416479) (lf 7822257243650597011486))) (node (node (node (lf 46731190542357) (lf 9371873833230728282170) (lf 46731190542357) (lf 46731190542357)) (node (lf 178126521434181) (lf 1125976880844193804) (lf 178126521434181) (lf 178126521434181)) (node (lf 16443580645) (lf 1126007667169984562) (lf 16443580645) (lf 16443580645)) (lf 3162451)) (node (node (lf 270353) (lf 137449758998536) (lf 270353) (lf 270353)) (node (lf 100949364644900102929432590) (lf 107761669537806) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577880275) (lf 5829873768000938803216)) (node (node (lf 3288703017) (lf 141304022384690) (lf 3288703017) (lf 3288703017)) (node (lf 9003002018649834291348) (lf 1107970178647670810) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140204713140443) (lf 9371720694350722990108)) (node (node (lf 67623924883483) (lf 91262283989000) (lf 67623924883483) (lf 67623924883483)) (node (lf 9224362949183415074970) (lf 1126030756914511908) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3424537) (lf 9371927861033094037534)))) (node (node (node (node (lf 1269901) (lf 7527172396562072010796) (lf 1269901) (lf 1269901)) (node (lf 16980091061) (lf 137447141163016) (lf 16980091061) (lf 16980091061)) (node (lf 6376087639) (lf 111061815083046) (lf 6376087639) (lf 6376087639)) (lf 3326245)) (node (node (lf 117659959279768) (lf 9371900864724097204300) (lf 117659959279768) (lf 117659959279768)) (node (lf 57729259986953) (lf 7453151216593801478158) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020815994978472) (lf 135253084520516) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3228003)) (node (node (lf 22542605918217) (lf 747686058761961492) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965201) (lf 693635708891643924) (lf 7583965201) (lf 7583965201)) (lf 9298276040563618513108) (lf 9371729694952907980816)) (node (node (lf 64324987412501) (lf 17248698450) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973401625) (lf 9076743924857162055706) (lf 5973401625) (lf 5973401625)) (lf 1153060609606779068) (lf 8043699236229295472668))) (node (node (node (lf 13758734477) (lf 9371873826633658515502) (lf 13758734477) (lf 13758734477)) (node (lf 12819226783) (lf 16375513096) (lf 12819226783) (lf 12819226783)) (node (lf 17114587343) (lf 130849266090026) (lf 17114587343) (lf 17114587343)) (lf 3424565)) (node (node (lf 120407194837147) (lf 9372026973210245202010) (lf 120407194837147) (lf 120407194837147)) (node (lf 12175328519692063703115) (lf 9529753614) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 62129856700463) (lf 127557442535506) (lf 62129856700463) (lf 62129856700463)) (lf 3178869)) (node (node (lf 1417261) (lf 141297579278362) (lf 1417261) (lf 1417261)) (node (lf 119861130461395) (lf 127553281785876) (lf 119861130461395) (lf 119861130461395)) (lf 140204310421719) (lf 9372026936926361485336)) (node (node (lf 135802102669479) (lf 1125976880843948040) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398212635) (lf 909818389160312868) (lf 51133398212635) (lf 51133398212635)) (lf 2105473) (lf 8043555122140730982430))) (node (node (node (lf 26939175854089) (lf 9371846809433940754486) (lf 26939175854089) (lf 26939175854089)) (node (lf 2105533) (lf 693631311784656908) (lf 2105533) (lf 2105533)) (node (lf 1810593) (lf 1071984262045827114) (lf 1810593) (lf 1810593)) (lf 3211591)) (node (node (lf 34636696870927) (lf 91268122460168) (lf 34636696870927) (lf 34636696870927)) (node (lf 114912724082885) (lf 1044913185855193102) (lf 114912724082885) (lf 114912724082885)) (lf 1974385) (lf 3309947)) (node (node (lf 131403519221927) (lf 909818394999078950) (lf 131403519221927) (lf 131403519221927)) (node (lf 134704470319301) (lf 747682203894595610) (lf 134704470319301) (lf 134704470319301)) (lf 9445854497302006923448) (lf 9297870667660967264284)) (node (node (lf 16711622839) (lf 1098962979258581000) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 1044942872669356068) (lf 122610245066955) (lf 122610245066955)) (lf 3547567) (lf 9150422816960100646942))) (node (node (node (lf 99516339658901) (lf 9150566947541339553850) (lf 99516339658901) (lf 99516339658901)) (node (lf 1026937276964864197) (lf 1107962482066341900) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1908841) (lf 13556596786) (lf 1908841) (lf 1908841)) (lf 3293523)) (node (node (lf 1319057) (lf 9396297740) (lf 1319057) (lf 1319057)) (node (lf 122609439695047) (lf 111060204470286) (lf 122609439695047) (lf 122609439695047)) (lf 68727597867093) (lf 7822122127965194256400)) (node (node (lf 7583703057) (lf 1157552660737228868) (lf 7583703057) (lf 7583703057)) (node (lf 65426781003847) (lf 945840589646479386) (lf 65426781003847) (lf 65426781003847)) (lf 140204578660539) (lf 6862999529118679597084)) (node (node (lf 1126004373065261210) (lf 11140382728) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8389369947) (lf 945847186716180518) (lf 8389369947) (lf 8389369947)) (lf 3244315) (lf 9371765736944066543656))))) (node (node (node (node (node (lf 319503) (lf 9371846801737359360040) (lf 319503) (lf 319503)) (node (lf 4094124077) (lf 111055640805384) (lf 4094124077) (lf 4094124077)) (node (lf 8389369933) (lf 1125991174495354918) (lf 8389369933) (lf 8389369933)) (lf 3440925)) (node (node (lf 116558702772373) (lf 9298276008120105762874) (lf 116558702772373) (lf 116558702772373)) (node (lf 1630279) (lf 8781559983183671934988) (lf 1630279) (lf 1630279)) (node (lf 1621361843598065704) (lf 1099005860212703282) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3539291)) (node (node (lf 160532187676709) (lf 747686058359308302) (lf 160532187676709) (lf 160532187676709)) (node (lf 122609439662223) (lf 115458251046926) (lf 122609439662223) (lf 122609439662223)) (lf 1675405039931916340) (lf 7379409277394614468624)) (node (node (lf 11879653521) (lf 1157552660871446598) (lf 11879653521) (lf 11879653521)) (node (lf 122609976631495) (lf 1125984577425653786) (lf 122609976631495) (lf 122609976631495)) (lf 9298289549712696230074) (lf 7600896313666168111132))) (node (node (node (lf 111061010333836) (lf 9298140892434703007788) (lf 111061010333836) (lf 111061010333836)) (node (lf 4228341791) (lf 1126007667169984520) (lf 4228341791) (lf 4228341791)) (node (lf 6376054815) (lf 127554489745446) (lf 6376054815) (lf 6376054815)) (lf 3244331)) (node (node (lf 12416393365) (lf 9372081008709192351820) (lf 12416393365) (lf 12416393365)) (node (lf 128106595147973) (lf 693632411296284686) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960491) (lf 134153707094086) (lf 7449960491) (lf 7449960491)) (lf 3211625)) (node (node (lf 128104984289447) (lf 1157536164841340948) (lf 128104984289447) (lf 128104984289447)) (node (lf 16174948553) (lf 9002704743684521541652) (lf 16174948553) (lf 16174948553)) (lf 9298276040562678857908) (lf 7822338300747308433424)) (node (node (lf 103366442524820) (lf 17248993398) (lf 103366442524820) (lf 103366442524820)) (node (lf 8120901657) (lf 9224416956638909235226) (lf 8120901657) (lf 8120901657)) (lf 69826975227999) (lf 8855419025868775440412))) (node (node (node (lf 43432789811215) (lf 9371765743541136310324) (lf 43432789811215) (lf 43432789811215)) (node (lf 1056831) (lf 1126034055449444360) (lf 1056831) (lf 1056831)) (node (lf 761945) (lf 1126007667169984554) (lf 761945) (lf 761945)) (lf 3440961)) (node (node (lf 15944730714125) (lf 9372063014101892137072) (lf 15944730714125) (lf 15944730714125)) (node (lf 13893214411) (lf 747675606824828942) (lf 13893214411) (lf 13893214411)) (node (lf 140203907735759) (lf 137454926381166) (lf 140203907735759) (lf 140203907735759)) (lf 3277175)) (node (node (lf 12617908397) (lf 10335821850) (lf 12617908397) (lf 12617908397)) (node (lf 48933972369477) (lf 84665214205978) (lf 48933972369477) (lf 48933972369477)) (lf 1144050661371592886) (lf 6641539521041959993372)) (node (node (lf 3825655861) (lf 81366679191560) (lf 3825655861) (lf 3825655861)) (node (lf 52232909840411) (lf 3355787300) (lf 52232909840411) (lf 52232909840411)) (lf 2105599) (lf 8043591150937750011934))) (node (node (node (lf 82209907429036952849055752) (lf 9372026953419035902006) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 2105521) (lf 747674506507878412) (lf 2105521) (lf 2105521)) (node (lf 1712289) (lf 1099009158747635754) (lf 1712289) (lf 1712289)) (lf 3260747)) (node (node (lf 10551960982613844549646) (lf 141301337702408) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8117504253868195217548) (lf 1125977980355821582) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1153054011731607728) (lf 3539325)) (node (node (lf 1071953480082833550) (lf 1125991177113255974) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 134704738771093) (lf 882790193923702810) (lf 134704738771093) (lf 134704738771093)) (lf 69827377979451) (lf 6715389547731715719196)) (node (node (lf 1531963) (lf 3355738120) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 1107996566926999588) (lf 120410684874907) (lf 120410684874907)) (lf 3457297) (lf 8043699237328807100446)))) (node (node (node (node (lf 4899282953) (lf 9372026945722454507560) (lf 4899282953) (lf 4899282953)) (node (lf 8389107765) (lf 135247849406472) (lf 8389107765) (lf 8389107765)) (node (lf 14832853197) (lf 1125991174495420454) (lf 14832853197) (lf 14832853197)) (lf 3490079)) (node (node (lf 12282224793) (lf 9298086864632337252424) (lf 12282224793) (lf 12282224793)) (node (lf 117661570236615) (lf 9003056020057410568204) (lf 117661570236615) (lf 117661570236615)) (node (lf 136905372803273) (lf 8781560013969997512772) (lf 136905372803273) (lf 136905372803273)) (lf 3440993)) (node (node (lf 3691372583) (lf 10805690382) (lf 3691372583) (lf 3691372583)) (node (lf 8781650092566125297806) (lf 135249460641806) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104933028021) (lf 6862963493724590800912)) (node (node (lf 1378133375436881971) (lf 1126008769299300422) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16577650899) (lf 108861986488346) (lf 16577650899) (lf 16577650899)) (lf 14020102025499227619388) (lf 8855274910680699322396))) (node (node (node (lf 42334217707533) (lf 7600896323561772761134) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228243487) (lf 1071967769371164680) (lf 4228243487) (lf 4228243487)) (node (lf 14967070935) (lf 9003083055948826001446) (lf 14967070935) (lf 14967070935)) (lf 3359023)) (node (node (lf 32437673631771) (lf 9150566961834990714964) (lf 32437673631771) (lf 32437673631771)) (node (lf 128107668906181) (lf 9076491716680959082510) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846282987) (lf 134153975529546) (lf 16846282987) (lf 16846282987)) (lf 3285391)) (node (node (lf 1044936280432255142) (lf 10805739540) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1728595) (lf 9076545763175022510100) (lf 1728595) (lf 1728595)) (lf 69826975031351) (lf 5829873772398985314328)) (node (node (lf 134153036538004) (lf 693631310173929480) (lf 134153036538004) (lf 134153036538004)) (node (lf 14564384921) (lf 137449289236506) (lf 14564384921) (lf 14564384921)) (lf 140204578889967) (lf 9372026939125384740892))) (node (node (node (lf 113811198713999) (lf 9371864822732938641460) (lf 113811198713999) (lf 113811198713999)) (node (lf 1564857) (lf 639588116256112652) (lf 1564857) (lf 1564857)) (node (lf 1827037) (lf 1126008766681628714) (lf 1827037) (lf 1827037)) (lf 3547567)) (node (node (lf 85837127663781805736230924) (lf 88520619204628) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14698537163) (lf 8781397854696597929998) (lf 14698537163) (lf 14698537163)) (lf 140203773485231) (lf 3473785)) (node (node (lf 103365905588364) (lf 91270269943844) (lf 103365905588364) (lf 103365905588364)) (node (lf 64327135158293) (lf 945840589646364698) (lf 64327135158293) (lf 64327135158293)) (lf 113643749955258445950812216) (lf 7526983236581629083676)) (node (node (lf 3825639449) (lf 84664811470856) (lf 3825639449) (lf 3825639449)) (node (lf 67626072694811) (lf 135247849406500) (lf 67626072694811) (lf 67626072694811)) (lf 3187075) (lf 7379535385880762466334))) (node (node (node (lf 936845490254913676) (lf 8043699252721969889338) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 46734412161093) (lf 91268860657676) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 1126034055449444394) (lf 1990885) (lf 1990885)) (lf 3490125)) (node (node (lf 270367) (lf 134151224066056) (lf 270367) (lf 270367)) (node (lf 61028197556295) (lf 1071934784022134798) (lf 61028197556295) (lf 61028197556295)) (lf 16846332147) (lf 3473791)) (node (node (lf 1450033) (lf 141304022384682) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 10335109146) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13946306040904549089338) (lf 7822194192156302082076)) (node (node (lf 32439015923739) (lf 134148203511816) (lf 32439015923739) (lf 32439015923739)) (node (lf 8191345281055680184474) (lf 15570108452) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3326229) (lf 8855419026968287068190)))) (node (node (node (node (lf 40134926082057) (lf 7527109346167288709164) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685107357) (lf 409608) (lf 12685107357) (lf 12685107357)) (node (lf 14832803997) (lf 9076680881059448520742) (lf 14832803997) (lf 14832803997)) (lf 3227941)) (node (node (lf 12215107736) (lf 9372062992111659581512) (lf 12215107736) (lf 12215107736)) (node (lf 1646665) (lf 137448349712396) (lf 1646665) (lf 1646665)) (node (lf 1117024664621449416) (lf 115461874925636) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3539297)) (node (node (lf 12215189671) (lf 1098966829294845966) (lf 12215189671) (lf 12215189671)) (node (lf 7583965261) (lf 9224443971639603740686) (lf 7583965261) (lf 7583965261)) (lf 139104664461493) (lf 9297933711458680799248)) (node (node (lf 1482805) (lf 17248632906) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 111061009776666) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139105067245789) (lf 7527172387765978988572))) (node (node (node (lf 11611021453) (lf 9371783754641110941742) (lf 11611021453) (lf 11611021453)) (node (lf 12819325103) (lf 15570108424) (lf 12819325103) (lf 12819325103)) (node (lf 14967038159) (lf 108856349179946) (lf 14967038159) (lf 14967038159)) (lf 3277107)) (node (node (lf 1270046982769180699) (lf 9372026971011221946454) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1044953874766045380) (lf 78068681310222) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1957999) (lf 9076897073632771997770) (lf 1957999) (lf 1957999)) (lf 3482023)) (node (node (lf 1342130966160048171) (lf 1107974028952256532) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 185823505580115) (lf 107762072190996) (lf 185823505580115) (lf 185823505580115)) (lf 140204444672215) (lf 8043492068447412797464)) (node (node (lf 65425170161715) (lf 9395339272) (lf 65425170161715) (lf 65425170161715)) (node (lf 16711885001) (lf 91262283989028) (lf 16711885001) (lf 16711885001)) (lf 9445881521099733975230) (lf 8043537107742221467678))) (node (node (node (lf 9346855575561) (lf 9372026952319524274228) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548473) (lf 9224011624975863758860) (lf 1548473) (lf 1548473)) (node (lf 1810649) (lf 1126010965704917034) (lf 1810649) (lf 1810649)) (lf 3260741)) (node (node (lf 8117414157133615939732) (lf 141296639508488) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 42336231399437) (lf 882783596853936142) (lf 42336231399437) (lf 42336231399437)) (lf 1080995317913600174) (lf 3219847)) (node (node (lf 61026049810447) (lf 141303619682340) (lf 61026049810447) (lf 61026049810447)) (node (lf 119311307530437) (lf 1098962979258662938) (lf 119311307530437) (lf 119311307530437)) (lf 136905641238713) (lf 8043492070646436053020)) (node (node (lf 12416639157) (lf 945840589646282760) (lf 12416639157) (lf 12416639157)) (node (lf 138003542139091) (lf 130849266090020) (lf 138003542139091) (lf 138003542139091)) (lf 3449251) (lf 7896044219945569435678))) (node (node (node (lf 46732801155093) (lf 8043735281518988918842) (lf 46732801155093) (lf 46732801155093)) (node (lf 178126521466949) (lf 909804095509250060) (lf 178126521466949) (lf 178126521466949)) (node (lf 15638241477) (lf 909835981346619442) (lf 15638241477) (lf 15638241477)) (lf 3195219)) (node (node (lf 1319071) (lf 1157532865769537548) (lf 1319071) (lf 1319071)) (node (lf 114912858300615) (lf 108861181181966) (lf 114912858300615) (lf 114912858300615)) (lf 16846315731) (lf 6346382602065745772560)) (node (node (lf 3288702993) (lf 891820489163980868) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 1125984577425588250) (lf 1761367) (lf 1761367)) (lf 139105067163867) (lf 6862972507520915324956)) (node (node (lf 94905178124558541550665754) (lf 91262820859912) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956382669815962) (lf 91262820892710) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3473689) (lf 9372026940224896368670)))) (node (node (node (node (lf 1663117) (lf 8855355984270085161004) (lf 1663117) (lf 1663117)) (node (lf 16980091037) (lf 1044942872669356040) (lf 16980091037) (lf 16980091037)) (node (lf 6376087631) (lf 8781559997477323096102) (lf 6376087631) (lf 6376087631)) (lf 3326247)) (node (node (lf 14362787998) (lf 9150666036628746534988) (lf 14362787998) (lf 14362787998)) (node (lf 57729259970569) (lf 81373390077966) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621220008) (lf 9224444001326417690692) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3260771)) (node (node (lf 57727112241189) (lf 88520618557460) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448525) (lf 693635709294297108) (lf 14027448525) (lf 14027448525)) (lf 9298276040563618513076) (lf 9371765723749927010320)) (node (node (lf 64325255864357) (lf 17248878696) (lf 64325255864357) (lf 64325255864357)) (node (lf 8120901717) (lf 9224317877447106904090) (lf 8120901717) (lf 8120901717)) (lf 1153060609204125884) (lf 9298077833243826683932))) (node (node (node (lf 918828892453732493) (lf 9298140893534214635566) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 17114325167) (lf 16509747208) (lf 17114325167) (lf 17114325167)) (node (lf 14966972575) (lf 137447141163050) (lf 14966972575) (lf 14966972575)) (lf 3391803)) (node (node (lf 14698127515) (lf 9298276025712291807322) (lf 14698127515) (lf 14698127515)) (node (lf 1486246156383649867) (lf 1071934784022020110) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 69826438094895) (lf 130855977467986) (lf 69826438094895) (lf 69826438094895)) (lf 3277173)) (node (node (lf 26941055131685) (lf 141297579343898) (lf 26941055131685) (lf 26941055131685)) (node (lf 133055269994707) (lf 9003056024455457079316) (lf 133055269994707) (lf 133055269994707)) (lf 140204310192311) (lf 9372080980121890029592)) (node (node (lf 12819292327) (lf 909805195020582920) (lf 12819292327) (lf 12819292327)) (node (lf 67626206978075) (lf 11140382756) (lf 67626206978075) (lf 67626206978075)) (lf 1056895) (lf 6862972508620426952734))) (node (node (node (lf 44531361898505) (lf 9371864823832450269238) (lf 44531361898505) (lf 44531361898505)) (node (lf 1515697) (lf 84671790792716) (lf 1515697) (lf 1515697)) (node (lf 1777873) (lf 1099005860212703274) (lf 1777873) (lf 1777873)) (lf 3293511)) (node (node (lf 52228882915343) (lf 107762944606216) (lf 52228882915343) (lf 52228882915343)) (node (lf 121509793849541) (lf 9529802766) (lf 121509793849541) (lf 121509793849541)) (lf 13577380161132323012656) (lf 3391869)) (node (node (lf 131404458746023) (lf 945847192018108454) (lf 131404458746023) (lf 131404458746023)) (node (lf 117112149942421) (lf 91269800181786) (lf 117112149942421) (lf 117112149942421)) (lf 9445854496202495295672) (lf 9371657643955939688476)) (node (node (lf 12416622761) (lf 1107970178647539720) (lf 12416622761) (lf 12416622761)) (node (lf 138003676356819) (lf 1071964470836232228) (lf 138003676356819) (lf 138003676356819)) (lf 3383707) (lf 9297996769550045495326))) (node (node (node (lf 117108525703317) (lf 9298140900131284402234) (lf 117108525703317) (lf 117108525703317)) (node (lf 116561924391109) (lf 1125976880844259340) (lf 116561924391109) (lf 116561924391109)) (node (lf 66528037642313) (lf 1071967769371164722) (lf 66528037642313) (lf 66528037642313)) (lf 3342675)) (node (node (lf 29140078370853) (lf 17248124940) (lf 29140078370853) (lf 29140078370853)) (node (lf 131405532717255) (lf 8781559984283183562766) (lf 131405532717255) (lf 131405532717255)) (lf 68727597867061) (lf 8043483056850111528976)) (node (node (lf 11879702701) (lf 13154656324) (lf 11879702701) (lf 11879702701)) (node (lf 12617996333166656897094) (lf 1044919782925025306) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 9372081034555501134042) (lf 8043591149838238384156)) (node (node (lf 1126004373065261210) (lf 1071947978161569800) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241869853) (lf 11140415526) (lf 6241869853) (lf 6241869853)) (lf 3277083) (lf 8043618178033072422952))))))
set_option maxRecDepth 524288 in
private def p19905 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c022e7c11b09de19440cb89ab12aa041430985cf0c62064c33ac1f112d9194627884ef0b9617242908345133a26ac13a86510b9e19d419b83cf079625240128996820304046bf82748ffb25cc4d3826304aa1ff244ec06f0e51225e42e846508c20adc2e685cb0b8e225c4cf88c7112a120e241880e912f119423082b70b96171c4cf898111da0a7c44b88698902201a03ec5cb0b9201fc03e852090cf172c2e485c7119614b445c484f8b96172428f80830a39202614d89868f9b0db43e647398b96171c45285c9114e098c12e880903521ce44d14809909e046c4338808909f255440485c70b9622942e488a7109e227427e89a30a421f3442f819713020a5c4348272909f25cc4aa88090b8e172c45285c9114e0d14427898104ee228c328819709fe06642e789a3126218c433a84750a3e0d8427684ef133a269c4d58335066e14b42b48194909f25cc4aa85cb0b8e22942e488a711ca213c27f819913460db449848e584c609746a381a6914709dc434cd7f0209219e23a8d828bd717742f5482584ce171c12e814f1aee2092431c01111d521761338263026120262e385cb114a1734451826704c6267c24081311011211e1458ce508d520562e585c908c2116c28f852109e20dc201fc46504d2099c6c7803e834703c40d147fd92c207140dc81788e7313fc42746998d3211aa38fc46b19fa0afa35ac6050dc217ca359c5d90d69149e47288e1053223aa290c52708de14820bcc5c70b9a219c38f885d0632172c434847f0b9221ac6c388150b7a05e427186b30bae17d43fe89a309fe211c431873903aa03cc1d1826304ba06c403880a09b0f099c12e814690cb01c41ba48638ffa218c2e385cb10d21724435846104d2098c4d184ff1b0e211a3fec5cd0b961c7c3fe886490c717242e3886b0b9621a443184fd0e3e219442f89a290cb171c2e688670e3e21742e5886910c311fc4cf485f8b9a172c3fec475092d1f3623c82848e3f119423087cd056a11f4430826d0b8e173443387fd10be0c5c2e4886b080e16f4134826710ca00a416d866d0baa1ac4271817d0e3e363e00d806c8f9b1f34432c5c70ffa217c232826904ce2192430c5c70ffa217c232826904ce2184432c06f1b1e1c7a430c46108ca0acc3e6c5c708ca09a4133801d003635ac03689110f9a1c7c0238861051a027a3fec46508b636442e485c710d6172c434886309fa17344338d930ffa1204169899f134611d44324d9384ce098c6c9847d0261364e6c989a305a6119422d899f091a219413c8d9705d5219614b85c70b96172423084530a4e14740cb84ed09e2269c4ce8973032218c42e7865104e62604153898b072e0df44324d9788ca116c13c8d95803e0b926c9c5c70b9621a42e4886b08ca116c27e88631b2309e4172801f05d5363e2e3826704ba23fc017814b1029363601280d89b1705f418e84e29b131b8436f4d87810202aa6c2c3531aa61b226c1c5cb0b9a1262694c46b1a521a626c0c65b0c3a041a6bfc61b0cb31a2432c45fb8bba17ea6bec2731af711ac3288d798daa1a626bbc96d11fe050c4aa4d758c12176c37285949ae725b44d0815512c135c61c682949adf068408340bf882602fc06c4d6d9ada082c10387729adb1da410987929aab35540674d5b88a6171c6ad4d6b84aa114c0754d6988ee0a126b3c44d0b521ba43454d658fc60fba6b1c17f029513ae2e6832709d535862e684ea9abf19141254cd788d6335c09b4d5d8642357423447e3867a0cfc27b83f28f831f8c02480470f811f8e3f18045107135466a8824a9abb0a941864d5b861a0c4425884d49ab3177434b4d578bae1b2a6aac44d0c0a1b843464d538dc21a02349c5db0d261132337c6950cdd354632186e98dd61ba25f6cbed079a2fa26a7c3b70ab917f636285fc9a9b07cc61a4d4b88ae0ada6a4c4770505351e1b681a89a8b12542af463d89660b920d1c0cf0346181c366863c9a8713cc2394d41843206a269fc6af0c5134f620a83749a77189c33c46dd8d121b7269cc4af08e516b62df85ac9a6f1704205824b019e191437086048d6f1714270824b0d6a1adc3244d358cf234ce36286d88ce31bac338469b8d3611aa32fc6890cbd18b61768cec8ba7174c3164d31895a33d61618cf50275187e2e9861e9a5f0e3404f4d2d895e19962e685c709a5189e36286648ba3189c08185d10c2d18762e9861c9a57129c6714d298b9e184c0834d279a0e188a692c27719d733ac33a4d2386ee0ce2690c4ff09fa064c68983369a3f1a2433e4d1d805e23fa34fc69f08d5346e2818d1988d60cdc34fc69f0cf71abc33d4d17854e125a68ac339032a344e33e86890c7134460dc8cfb88d633ec0ca4d0f83720652686c69f08d5342e0cd8cff1a13041c3188d078daa184a682c9a31a0733fc680ccfb08d533fe0cd819299fb33543324cfb8d3e33e6357863699b3336409c4ced99da0b0a67bc46b05de1a8467982c299eb18ac679c6890cd133c667682c099df129c6684ced99be1992331c00311d9197632e866299d71b543284ce98b96171c1c5854099cf09e41724035818e00d2672c69b0cbb1b5c32e4ce388d6335c09d4ce18d8a189a66fc5d10d3b1a742354cdd88e2336e1c6834299a3334466cc46b19af189c66ac6c50d39334e253813a99a3055409d4ccf894e25b2096c1130259) (ReplayFast.packedGroup 6 0x231c27e84ff0bb5033e2e385cd08ca099c13480cd00de1ca406780cd00bd033e39c80cd0b9a171c68e882880bf099c12e814480bb011c488405b86760dc202cc05d00b2175430280cd0b9a171c232845b05d6033c02d805f116609e444a40cf8b8e1734066825d04ce053c414846504d200ac44e405d819a17342e3826704ba1ce40a78829006223fa02dc5c70b9a11941338269019a01bc39486810c0a1724464840b01e2172c463845b09fa0e7c02e87cd06aa00b4136805a80bb17342e3846104d2098c038807500b9017e2e385cd08ca099c13480cd00de1ca42e488c9042a102c078846104c6033c46b807100260176055873c80b70bac41240598b8e173407880cd0b96231c232826904ce17cc364805910ae016c39e83a703aa028c050807100de1ca4008880f0b7a099c131825d036204c427d847d0aa5016e06685c70b9a11941348267113a171c2e585cd118e068c45b839b0d1a18342e488c9081603c406685bd00ba090c0e68179011e1fdc213844d01ce017c02d88d680bb1b242e385cd0b96231c0d188b7073605c434686450c1a17244648215081603c406685bd04ba0954125805d0356153c2968179011e1fdc2138227089a22140fc80ad034e038c02f88d682e317342e3846104d2098c124817b101e02ac2e385cb0b9a231c2de81ab02e2154a0d1c5c70b9a016442b86c90c8a1724464821501e203342e588c70b7a119413482670122024c3fb8179039a08ac125805d0356020403788b30e520e7c0bd8553101e05c623e885c80bb1184134826301550166322860d0be617242e385cd1192085407880cd0b96231c2de846504d2099c0e881710e7a068c221839b116e024404987f702f208ac12580e7008201ac394805900b90b261b682c880b317342e3824500b2039c04887f680bb171c2e685cb118e068c1cd88b7088617cc0b8873d03a2191430685c91192085407880cd0b7a024404987f702f208ac12580e700ba235a0d1c5c70b9a172c46385f302e21cf4230826904c6068c03880aa834f1a3430685c90b8e1734464840b01e203342e588c70b7a119413482670a5a05e404787f7084e1134071804100b601ac39441a38b8e172c2e688c703a2172446484ff0b7a1b242a985f302e21cf4230826904c602ac0d1847d0b8e172c2e688c7032e0314066846504d2099c131806f0e5200b441281a70262120a0d3c46508c20adc13c808c834711f42e385cb0b9a231c0e885c9119213fc10a840b019a099c13181a311ae04c4091880e82e3074407883a700e60282066c5c90b8e173446485cb118e00a4066873d01e60e9c0ea817110ae1ad422d826904ba069c00e80d6834f17242e385cd1192172c463817110ae13fc01d8101134505c62e385cd02e2203c131825d034e01c42e385cd10121fdc2e588c7019a1cf40ea83a701e6172446485bd04ba095405085f5003a175c0fc8647110a082c113824b02f605d43948037105105c62e385cd10121fdc30385cb118e033439e81d5074e03cc2e488c90b7a098c48580711296350441482130142025c2fa81130bae2104323822f02e2092a4a5c90b020201c42e385cb0b9a231c066873d03aa0e9c07985c9119202842f9803b0baa1ebc043840b06da33f2485c26304ba069a482c5cb0b920d74278851c917b1b342fa4815834e205235ac7af081601cc3e686b5014122a6323824a901309a400d88088c0f22a44b6860712c122a600d86631215182e23b84968c0f17342e3826704aa01040a981631081180e07980a500ce177e2fa86cd0bc9176e459808310ad033601485cd0b8e172446485cb118e119422d8269019a006c00e801f115201c46b587af0fee03c420587cd0c0e175c34181ab117a252c0bc810101260b9445b826d06da0e6c1aa88b2835717242e385cd1192172c46384fd09fe22cc0408856819b00a42e685c704d2097412a801b003a007c4548d6b0f5e1fdc0d588bd02f2024c45b8427120a17242e385cd1192085420580f10b7a097412a80cd0c0618242ef85db0c161b940728591044e15840ff8884917b17242e385cd1192085420580f10b7a116c229822b1a26033430186090bbe176c30586e501ca1644211856107e622f2689c5c70b9a097412a89049297171c2e682691ad61fdc12e82551296241605781f9110906ae2e385cd0b9223242e588c704c6097427d84ff0356215a454c5c90b8e173446485cb118e116c134825d003a00ec06b810100fe22cc27e89a2859317342e3846508b609a4133825d05ce0b240118025058e22f403580d91ad622a439487af0fee011c058890499fb119422d86050f9a00a41754ce58da2261e34a85f890d3070c2a147cd842a033a293c5270f99120e2e685c710d211fc24148698b9a171c434889490c712044314979889a018c2ec869091cb2294345468788b609a412e8d8d010d179e2fa86cd0d1d17662ec85e68bbb177434348a58dd6182a3e6c97912fa0a7447041018f9a040244bc38d067d1b0e36b86c290bf172c2e485c709da15042a1851f06ee06cc0cb884f866a344c0c84809803a35aa293c527053e2022328c98b133a0df44d345cf88c21194159885e8203225c23a85cd0b96126424b829712e62604133811b08ea1ce42e585c90b8e119413485cf0a3e14744278197068a361c01f806f12aa23fc0808031005e)) (q (ReplayFast.packedGroup 6 0x9a4232845b04ce097400d802100460364037846508b60ba4067403f85d209fa00bc5cd0b960a9c3054015922217242e385cb04d21194229826704aa01b4396807d002a03ac048808f10d6151c43388f300ae0074481401584d2171c2e4846504ce01b439682550ff2011442281630b92171c3fc801500ba119413382690baa01b43968047115a0a3445c84270b96232c1cd82a7007e098c230807d013e0114422807100b20c7407a80170b7a116c12e8113035220446c1885908de035c03f836f1b0e1ecc1a1882d041a0b3c0158d5505ca102445340d78b8e172400b85cb119622d4280895701fe040203ec26300ba00542ea82a701ae005c12e845b08c20dbc0d4807c81af17242e385cb11961cfc1d381d500ba00542ea82a7007e01c402c846504ce09a4036872d063a05f407a847d050e16f42298255065e0e346b880a1117202642f885f901d61bac34a86850d720dfc270841d096e230c1f3830e80fb171c2e488590e7e017400a85d5054e00fc038847d0b96232c2de88b50a020b2a01fc0170b92171c134846108b6098c12e81b1015600fc1ba88590e7e24d403b88b4802b171c2e480590b96232c44c847f002a23ac2e585cd00ba125c23b8293071a01f200ac5c90b8e226402e80170b96232c02c85cd04d21194230845b04ce098c036872d01ea05f402b8013002a1cfc408813105260a4424b838d0122024c236846f08ee1fe4435836f039a08ac45a80d711ee24041a588f881af01642e485c70b96232c23f831908ca116c229825d04aa00746c3801f105a0c3c1f784b70afe1adc0ff8207111501f6470801711e217242e3846108b6239c1b7834b1169017e27a8ce880bb171c2e4826700ba09740a28d77105901762e485c710121fe42e385c908ca099c134806d0e5a114c00f830d00ba22b201fc0170b92171c2e588cb08c2116c131825d03620dd442c8501116900e634a85e8806f05f418e8062802f017c01c826304ba20542e485c70b96232c134826300721184055873f074e075427d801708fa16f42a980f3006e1b2c366868f0d921b84336846508b6099c12e826d0b2a00fc13c88a700fa036c03787b30e5a00b447f407d80b20c5c2e485c70b7a09a422d845304ba00a400e80d70f66102422682d905720fbc46183c1078e250201fc5c90b8e16f427d801708fa09a4131803908c202ac39f85cb11960b2c02f845b04ba22d414280750f6600ec06d40378b96005c02f85cd092d005e01c826908b6097400b80d7003a036a00bc5c70b9200e42e588cb00b209a4232846104ce098c01b80ab056e1cfc44c847f11d6005c10940378b8e172401c8037113201642e485c70b96232c23f826908ca11841338263015623ac39f80130e5a363c03740378b8e17243d980390b96232c02c826908c2098c055873f00fa05e401f885d1022218c01b872c82f3165402f80390b9617242e3845b08a609e417088b50a3a01d427789291272249c1f683cb1185017e2e485c700be04066c3882c80bf171c2e4805f0a36216423a84790b92171c2e588cb08ca1184133826302620adc408848301fe254202fc5c90b9611d423c85c711960164232846100be0ac4430889880bf11bc44b847508f200e42e485c70b96232c02c846508c2116c1b888b500be11fc15b889880bf24b44be834d133100e6232845b020200e4236846f08f236540d5403980be00e42e485c708ca11840bc82b51132149c2e7c36d050505e602f80390b8e17242e5846108a6173c2ca836d0a3a13b41cb86511171017e0bc805e8be713b42edc47508e505e601e81008073040403e8029003a007c01d803902f2175408085cd0b96119422d8475092e0a9c17245d5933e17242e385cb1196016413382630902084e098881082f313ec02c85cb0b8e16f413382630bb61ec43ba8701042605e436f85d50d62362c23e848102621d922edc07109f616f40788215081635d43e645d7871a02622cac47912090d56276885f068a1472165c0f303aa0e9c0508ce50aa50b2637286950c1106ae232845b035611ca0e8c47908e5038e07187ad0f2a02d43af40e381c61f840588880835711e417541a784f20baa0d1c4f119b5033606681a303e607d44b441a392de07bc4ba40cd927a25340f8893e80fb033422d825d04d201f406c802308ca116c134826705d201bc06740cd88b60974134807d01b21194133806b00be033406782c705961994133825502d21194134806b0b8e25b447f89111342055c38e877b0056204a066c46504ce09a4035845b04ba03642e382e90e7204040d188ff019a1c020d1c94911fe031c49841798b92171c3d985bd08b6114c2ca858f07fa15841f987ac82e301642e585c71112120440140e3816602bc3fa408383ea04e203ec46508b609a4133825d004a0084035807d01b6020c067c7390b8e099c12e88ff0296033438080310e310336016802f0ee9020e22d802508ca0ba203ec46508b60ba4080405981c6033402c81711201016606780cd0b8e173402c87af04ba116c13480db0b92172c03e82c90a4101f62e385cd00b21ebc12e80cd08b609a406d807d019e1194041868705d105c62e385cd08ca099c13480cd00de1ca407188f100ae24642e385cd04d2033422d825d00b21ebc01080d881c70974066845b04d2171c2e680590f5e036c2e488c90b96) (ReplayFast.packedGroup 6 0x242e0f88cfa920b0f2c19c44bf879612fa481ccf319c20b0c480c375027120fe68081909067159c41f482f906620ba47cc395052920ce2e685c7106620da47bc395052520ce25c883291e707c42558d1091e3159c6904095812a0152475c15519ad1e560a1879491cf0eec0f38582878b159467643a382861a8a1cfc2991af90b6e20385bd0aca0f1402c831705b61a4c1d1839f04e9092626885ba81eb03d4347868d0bb222f403282490149239606a80d90436022a470c45708a20ed41d78d6491b710341f9405380a6232a46bc18309cd059e0b381690302045a465c23d01d523260f180aa918f0ec41d4828e8f5b05443d648c382a204cc44e48bb85de0afa407c1ef101d22e621e830a916f0a5c14948b5841622ce2c88d891abd22b60d98116914f001450c489d8a12046210cc21902fe09aa44cc54d090d14162a68504912f0e5c04c4185830a139a44ac3af072d22461918290911b35442d54775879a1a7423586271a3e1dd2445c6c50d2922161bb829490eb0cd4414c29706ee0a4a335c8290cd51aae355811890e727440f789f690bf0e346b882930642217a435c1510275217e149885f05560f5a0eec1dd0ab50be617c82a90521219e08a849309ad218e31b81928d7f0e34149451b85da35c2242c54d090911ee14b86be87bf146c23d43d787ae0f7c234486186ba0cfa42fc4f706852166257882c90af04a40dd8116908b0c8c2734841832e148241ec4af03a120ee0ae8127022920e61a78334905b13bc2ed48298ba604da413c2a30521161615382908b0716142388582904b0474081481582ae04da409c67b06692046177828a901f06e436c460f8c1e092a406c2a705251f3623b87cd08d520261d6855a8f9b33cc68f82bf05a61f3413e480388ee11ca3fcc19b0321054e0a981368fef06cc08d81168feb153428346bd8d7a11aa3e6c34506691ece27784af0b12161c2d9859904d51ec617182848d7f1afc14847af8246040a3d6c1b302311e5634e8ce1026e054434c8d07022a1dee08d81028eeb1a5416186c586ee1b123b2c11b02291d7e0b081148e7f0c24148473d869e0674427470f8366046408b815102361c3a396c701020e06cc30b811919c2054409b4729879a1a540f786791a2a1c96670871d836604ec0a881188e330a5c17682908e1f174409b47019a120642370c1030daf04dc36ac11b02a204520e8c4ef03a114ce34d86c30a6501fe117807e8d9b1a4c37844dd852e0a42242c531090a168426e84d28d8b0bb414a46bf85da0afa35ecd1f0669197632e82be8d5f349419a46a7879a07bc16181950c7619aa34ac3cd067101be077806e80bb03cc02e468981e234da0a2c3a10289023e2e0808e8c83172c6a245538b86154a2a8c5c30aa1032e07880ca8b5316fc2d445ab8b7e16aa030c0f500c1153e2e1854e8b1f17042c7406781ea019a031c0f500c5138e2e284e2814b03cc05240a181e60282051c0f3014516462e085908b2717042c944df8b8a137a307c6950c1d18ee320863a8bdf19042f745e18c821782300c6890c0117b634485ec8d071b3434146618d9a198231fc6e10c7d1a9635786be8bff1abc2ff45e38d8a178a350c6d70d4d1a5e36a86bc8d231b54352446b8d4211aa226c69708991a3e348844c8d1b1a3c226468b8d1a1132325c68b0899092e325824a8c931924125406581ea0192073c0ef01cd03962e380e48dd7172c6a7403781ea00da05fc0f9017d01a607e806880d703f403540d581f2035206cc0f901b113a62e684e889cf173427346df895a0b02055c0fb0155167e2e4859e8abf172c2af45bb8b8e16ea2aec5cb0ab9156e2e5855a8ab3172c2ac40eb81ee03aa2dcc5c70b7116de2e385b68b6b171c2da459d8b921672323c1250496191c310c6cd0c411b760ca863702711936125844d1ab2193236dc003142d190e321824a8c9f092c327864c8db3065409d86379a7e18da365c30905291b2609b810b02051b1e25484ab18a11ab61e582c31a760ce20b6c46b19aa1ab20b3c16704a205b235ac4a5132d0f4e25183d28c5f1bac31746ab83660652351c609020512f62e585c70a8606cc25e469f800a002446d4687877633b2342c66312c119a62b786dd0cd11a060048914897b11ac3508cfb0d120dd425e467d89462682336c54d0a6519162e485c707ca15fa309c6af0d8d184635786da8c1b0fac2bf460b894a33da304c46b1af2184a303c5cb0b8e01644608481101918161e788808bf317342e480591176159c43d45f587760ce22f4c4a30b4617a22f8c4a907a20b0a2f4c56f19be1b622f3c2ed0bbb054426c45d58ade34d419c459581d2027a293c2690b9a171c43984bb10e914260d98cfa89c30df425fc69f067112f633e8338890712ac6714427895a17242e3883d10760f9e2b3856519e90f4e2d184c087371b5c355437f8d4611aa1bac56b0ad2005218cc9a105de262a189c4ad0e3d0b8640b8769005a1c3a16cc2d30e3d0b2e40c8567104d09a625f84bd00b1084e02380490f8506ae41c8891097622320bcc7c10e490516078807503a60292080c5090a2a11ca072c4330b75036e192840f08d1035e2e284e0812317240f0850f0ab5023e10a859280ff03bc189804d00fb113447280e680df03941e985dd0c2101b62788361068101760ea83a7089a179c0504015802a))) (q (q (ReplayFast.packedGroup 6 0x260402785cd0b96126408d85c908c225544b6819f0c3618ac08181051aee065c06689a306de0d2c45884ff115d03364cb804f0b9a172c25485610b92171c28f801d08e2033443584d4833f265c2e585cd009e05c424b82db002e26041e582970952172432c8cf3105209d416189a3068a0bb428e84710cc905064cb817105b6005c02785cd0b96125c02f89a112da269c4c088d1052e126408d847d0952172434e846b0d32179c67086270cb2341c36f827505aa0d144aa813f028204140cb85211346140c280819f002a23142d286b682e305c44b642bd8d3a189c686867b078a0af21aac04f0b9617241aa4171932e05c41ba83d109521a74670813904ee35da0b8c9970952158416d845b08a605c41f6869d0c4e0de21e2c2ed1a460a520b8c99f02e221743034171933e265c1338263078a079c0988170878b12a434e83c51a6615b2246c3770c5a0a52213c1f502750f9e34f898a85b723b4002898a858f0e540e2405990fe02bc3d5404f80b2013c4cb41ff83e2338a027c96d08da171c2e6804f09a60bb423784d502a2202c4d585c708da173402784d305da13540a8896d058e09dc0ff42c787a207d46984277803a25220ffc46d0b9a171c02784d502a2134c176846f03fe202c4b641ff935625b46bb85e7009d04f64c082d711fd013e02782c7091a2172027c059132e016425e82c70236255409e853110a6268423a847700b21724232845312da013c0ff830b1296223a0ffc0151302268c02c85c908c2116c22984271356168c4d3805f06de26741f6834b079622c2027c059097a26844b682c7023614c4232845b08ee0b9423a89a3130209dc33183e712aa1834014847d0b96171c12e8255009e16f441581331112109c00e81fe809f016425e89a112da0f9c16a88d1058e046c237846d101626ac30b813f09c61ae401c866f009e13fc082861b0cb233cc16d82c2809f172c2e3826704aa210c45581690082013c01b872a87cf11bc23684bb09720f9c3284663858e046c02c84bd08ca14c423b895508ea268c2e685cb08a616f4449894b0522006c18745bd89fe16f2306c5cd0b96172439c86631142183444f466388de11b425d84b91202194640589aa8c1b13fc27e88a284ef25542e585c91aee23fc08182d70c36208c410865909fa09da2dec609020914c642e82c6897b1ad44d044278b8e1724236846f0b02079c2bf83bb00b21ad4134869c8633355c34642c780b2268435a846f08da11942298997058e0c2c18c896d06f6202c4d58427127a06cc485897286f7054408a8d72858f268416389ab00b21ad41bd869c858f268425e82c7134e01644cb846f0a6217a42a0c67512e514c61dd83cb0686267225ec9a100b2265c29883cb097914c602c86b51a1a0ddc33d8339097b0e344ce42c780b2265c35a846f0b96171c2a0854300be0ddc0d9899d058e12fc4d542c7933a11bc23685c90b8e15fc2c083bb03ce0b1a1bdc059132e1ad4237846d0b92171c2bf85810776079c134896c86f3146c161431799f2064209ec13d0d45016602c846d062e24a44d04317931601644d085c708da173426983030d3d01be0cb83450a41016623785cb0b8e198c4b0886900de12f44d5860d0b8e1724237846d0afe16040f38ccf133a269c4a483bb1a1a19ec19c865100b214bc162ccfb12e5016600a8059077623442de869d1a1a17f433d8339066e0ddc1bc837b08060a541628739062e1a2c05c84c19b12023a25ec4b70cfa01bc4ce846f12e6130429884bd134d14c625b867d0b9617242d1869b06fe343400a86c30c7619ec2988339066a13f41ba8345134621040c944c1896e19f423785cb0b8e099c13183770a82269c32885a30d361ff4149829507360bb42608151022a191624681308c1b11bc23685c90b8e1832163cd1512e5033e0ab8ce280df11b4322826704ba09540378665004a35c40ff80cd004605a406786811319033e293882e80df11b4322832f0b9a1724232845b08a6099c12e825512820e340fd80250046007c16382cf019a356c075806b1ac603640678d77102e206c3b488190f72101c2108565016208cc037494b9316260414d88ec928311bc1678342927f0adc14949018d3a33c46708375027523c632c827491cf0df435e48bf868a09d2423c52b108d220e0a8896d10ab12b42e485c706fe11ac2e98cf30276239c16145dd8b92171c1bf8d0d0ba619ec09d88e706710f162b28567095217342e383c506fe1a7417685d304d204ec2ee89a090a70bb414883188dbf12a42e685c7057e1b7c176837510d613622f3c4a906fe1a742e98627120217342e381370bce0b0a34bc6970d3121460f8813a901712b42e485c70afe16041dd81e719e920060a18d6e8cd7172c2e485c710a2214c47888548bf312b433582be82e317e40b883750c0d17e62e685cb0b9217e41ba85651106221c24088008bf317242fc88bf0902202c2b387fe917f172c2e488bf0ace21f20b6c16d07a524f61338255022e059249cc54d0a61191627b8644926b128c23549319b0209ca496c4ab026d24a62e685c705fe134a493c34b0d7920a668f8659105124661a5833290530d2c13a88290665240e16b871e84d33384313813b04d20b0a2e8c5d10271185e081861b1206185a419c5c90bf212ec4198830922b362434549119af609d2419c4bb1065) (ReplayFast.packedGroup 6 0x4c18d80470d1e03d42ec80c700c114ae07c878d08ba096c2b0859d10fe102c10a80f70fb210b411980fb0e7603f439085bf01da119c132860f0496193c37985ad0a52192443d8d610a5621f4247886d06360e94326452b81f21e3422e825b0ac2167443f840b0ac603dc3ec842d01f61cec07e87210b7e03b429583a710f21a4c18d831510da211c438828d13111926076864f0d7603ec39d80fd0e42118c130831d0b96193423e83a70aba21f2307c0f70fb210b411980fb0e7603f439085bf08c6098407681d3039607540e787ff10b621f4424856b10f60c74307855d06d214a429d88770b5a21e41cc86cc8c1f11f424a80d710da1ae41d286928ad7119c13284911ac1039e22e825b0ac2167407b80f901c609dc2b2878d10fe08543ec842d046603f439085bf08ce099425b84e710f612ec0be831d04ce03ec39d80fd0e4203dc3ec80ed04ca094c0b281690082039c42d81130ffe00440e9806580ca176432440e78396183c0734567872a070c04e427781ee03e42b5856704ed159607b80f90aca067e0cf87de8cfb05544074675894a07cc1e885f10b4619a232ec2ef05060a1414b82d30cba2042337c3b1040119ae0a181028ccb185449f441388260362331c5b710b216ea1b4c1e10a26157a1b1c36306d20802328c1c308a51856149832105290b36350861480f70b3403d4641894e11aa31ac3571a9118b6153847709350b1e13080f704a603ec04b82c70131185e2d784d28a830d2c2a089188c1b03dc07d81c3012d181e08d849c8baf03dc07d85d68c0b155428f45e7917a22a202dc05b0131177e10a859080b7118c22e805a8bbb0a7c14c88e283af077c0eb8116829b0f3c19c4149829209640a645cd894a22ea2e5c17d063a035a2e4c1d5074e028c2ef80648b8f011411780e6825b07640c0812c8b7b07542a743b187620ea414945a5889e11641874581869615fe19a854199d609d226cc29509ae1364257823a8a6313ac4488d60837f06fc08c4527864a352c175450b83b6045a280c23f0491138e2c1858909de167a25ec4d30907136c0c18d6088d30a4414a80db885e036a232c2d704e510ee21d88ca88c324542c8445b853e09ca229c1610231112e20a8200887b0e5404d43eb887a16e2124c43d04910f9e0f1809687af125409840db8756036a179c2f305850f1616f82a504010dee1a8827486f312ac48543758a7607721aac3ad0ab90c0e22384490896159c11488b285cb0e3c27a833e85b7079432041c78446071c6af423b887208ec29f85b6859b003401942c5858a00b40188710858b1dac01786fa857b1314273428b9ac2139c135c59d095e09a6416859e8433142c10e8473095e1672094c129037a045a00ac0150431098e00a885e84bb00543d94255802a0f5a06dc01501b5080e00a8d5c8403005423441af802a09aa0d6c201049a080a027c1af04ae06b200bc37d051500564aa801712e609544d08ccf002a013c2778d04802f25cc4b68015002e17242e381e703de160c1f5894884ab005469680170966098a027c017002a12cc2e485c704ba09542bf858107d607e200ac017009e11c400a866504c70c0c49483e6802b097412a81fb135615041318015065e005c012826884c700544d5867d009e172c2e4825d04aa0af427681fb12da25cc4d181f1058a25b44d5804f057a25cc0f8801509da268c12e825503f619f42e582630aca348468d81a910950b1644385cb0b8e33ec1bf81b30c76151c0c983770a021af215ec9a1057a26aa00ac04f135600544ce84f513420af62d189a6802b267400a804f1356172c2e3826304ba095427881fb12da25cc4d181f1111206a427f884c84ef01643f9419f81621e4a027c017009e067c258847284d325244d585c708b6114c4ce83f10c09067e0cf89a112da26ac12e825512e607ec0f8852712da26ac4b981f10905067e4d089ab12da12ac12e825512e607ec0f8819f04d2054444e426985da09a2133c267106909a64b689ab03e212ac2e585c702761b6431281b30736150c1e989a684cf20dc2b28830833f268400b804f0b92171c133825502ca35cc41b88350aca11cc166883282e310b41198d66828308cc2d5413d83660ddc39e40cd8f3a1f9c057886e80df205c3b680af0f75017e3a187bd01661ee200bc68512e6265c02782db002e26ac02f899d09ee25b469c89a1097a01bc1dd83e9129207bc134851b1a6218d40a886aa80df013c00b89ab00be267427b82db19ba11ca02fc97312da005c4d5806f097a255434c8d070d0a017c2ee837b11861dea037c0171356265c2e685c71a5a12bc176806e80bf0b6c1bb829505da005c4d589970b9a171c02f84af00df220c26a405f8d0a25b44cb84bd002e26ac34e862705b60ddc14a82ed0b92171c42a82c302a20eec08c85830366079c162401785b6265c232845b095205c400b82e5019a01bc39c85a3134e017c4ce83cb057901be16d8171002e265c2b0845b08a604f4037801d07e501be4cb82db02e2005c09e806f07a209da037c2db02e2005c4c0804f0b9a172c24b80cd052e126408d89970952098c12e895500de269c02f899d12e60d540a089a280df172c2e485c70b4611ac34c80151182196468385bd04ea041403789a2828306a40cd866a819b26840a08997133a0f2c22d856108a60fb416d8171002e)) (q (ReplayFast.packedGroup 6 0x1f943f88091029e038c0ad81770c9e05ec0be87b707921fba0bbc46301ee074c0e787b70f8e144c16d415b88c6098407b86f30dce16a4294855b09f614341eb414f88c6115413082530a6e1574331855a812303dc07c822304521f2c21480e280cb03dc06680af01fa1c24104826700c2098407680f904b602443db801102f6074c0ad80e300ca1fbc2e2831d02ee088c3e584290fe212040a7860300ce01c403985e50f8e355c2a984fb0361053e07b80f904b60994014802b029e017a0bbc1d302f600441258177007207aa032c0fd01ee1c24076846704ca139c26382bd0fd201543e1831504260894466806482b7099c0e980fd01ee02bc384817b00220824076846704ca16fc11481770c9e092c06386f30072019c222831d0b561fbc25b84e6812303dc06680af01fa1c24133806101da03e412d845d030a056c12181cb03aa073c3e587f10f8e15ac3f7831d0852038c04885290a761fb421285a90de21a4c13b81dd8a1e167a048c0f701f202bc21480e301fa1c2418e820908c6098407680910aba077413b87f30b0611f427d89ad0b221b8c37286b30d26169c2e5442988c6115413082530a72157433181dc82b7033405780f700c203e40ad8225044608a43e187cb01c6044c21484df04c2094c0e244df8b5e26a2214c26504a6059215ec46704ca1324273415b819a02bc0c280fd01ee1c2403080ed01f2096c233845d04ca056c0b9817d0f861fbc15e84e7079212dc26584c90fca1fa407184e3063610a42ce85ab04ee1b321ebc5910fe5056e06680af01ee056c3e3826701fa1c240768185041222a445e864f0dce096c22e83d70b3e146424887ea82b703b406680af030a082445488bd04ce01cc0ad80a4892301d400680a487af0334057806101ee09dc04787f28793119c13284931ac10efe009831b059702940f5c0c700cd061607b85c50b861fbc2b587f082b7033407b80af04ce03f40068708819b099c13080fd01ee03b407c825b08ba099407d87570dfe089c06687ab0b3e056c287850d0efe02243d18205039e01dc1d088cf02ee1d8c2b587a702fa22a445e80a500260f5c3cc4177802205ec2f380a482b7117412d80f9019a1eac2ce859f09de03dc3ab822704ce119c13287a903aa0e9c0ad8d610f4e05dc2b98185040a1dfc28b8472830b03e407e86ff063a05f41d381d50b8613ec22a80ed04a6193c36986bb0b7a14a42dd84b709bd05de07c80fd0dfe099423380cd0f56099c3d481d5074e056c6b087a702fa170c22e825b0b3a167c27780f70eae089c03080ed0b12038c25084b3085a25ac0f4864f0de616ac25c8ced1329056e07c87a90b86117412d859d0b3e13ec07b8757044e03f437f80ed08ce099423e88590aa6139c36987a702fa193c10381470ee1039e22a82530ae617cc33140cd81ee03e43ab822701fa1bfc13384670b16082c07387a903d6160c066847d02b605dc0b9817d0ee21de43d384c90309056e2c58583074e07542e080f901fa1bfc07b875708aa03b4129864f0c861b4c33986bb0c5e154429485bb096e124435b87a7098e13243d087790856011c17a800b02b503362c581d5074e07ac2c185c101f203f437f845501da119c13282531ac21e9c0be831d0c9e1b4c06685510d6e14a425b85ba819b1b9c07c826508ce35843d3858b00c203dc22e847f0f32163c2c9854d09fa101c4d287a3019a13cc13c863d0b0d07ae03089a881cf162c03080e701eb160c4d440e78b16118c22a826104a6039c2dd85b70ab612bc277858681cf03dc07d80f480c3115407b825301f6158403085b701ce03d629c85370139039e030845d04b615842ce80f701f2039c07a80b5016615a43ae40f58ac2115412985b70a5216e407e80f90ac607ac07a82cb01621be418e83150f1e131c3c340f5848e0e9c0ea845d04b615842ce819f0b820f241df80fd01da03e4233826501ea1a4c23e86d11ac2153c2c6864d0a5602c437c817d0f1d14ae07e80f70e0a05f43ed41eb8ac2091c22a82530b7212dc2db85290a5607aa2b1c0f701f21f740588790833f03dc07c819e8a5703f407c82cb016208bc37c8777063a13243c742cb81fa03dc382831d062a1f6c26387d2848f03dc07c80fb0e6202c439a41eb848a091c1e483bf01ee03b407c846704ca0e9c07a869308fa1ae46b084df0fb602c43c740e78ac2115412980610b7212dc22e825b0b3a03f407b80ed08ce099407d80e71ac2158c0f587d90e4221fc39d887d10f6170410a81d5074e05f418e82cb0bd617ec32780dd03db00dc06380a083d703f407b80ed03d607b413380af0fe21fcc384852b0fdd158e07e80ed01f203ec3c687ab0f521bfc39987a703d607b4295c5c103aa05f418e864f05971aec26f40e78ac2115412980610b6e14a42dc845d04b6167423e82cb01cd124625b80fd01f21bfc2e583150f4e131c3d042cb83ea25aa13bc0af08161fca133c0f701f203ec39b80af0e6503d62e181d5074e0c642a840e7896e03f407b80ed01f203ec3ec872110fe1e3439d887d0b82102c0ea83a70aa21b3c36886b30b9621ec263887108560c54349406188ba096c2b0859d01fa03dc07680f908ce099407d80e30b7e09dc2b287d90e4221fc3c6873b085a102c073852b02ee05f40bd8173059621ec3ff8267030a35842488493099621f44368871074e) (q (ReplayFast.packedGroup 6 0x158c1d380f701f201143a583ff01da01cc22681d501fa1c1403a80c98a560034047c5fb0bd60b2a039c059008e158c07b80f9008a1d2c1ff824700c210741e383c3083e1f5c3e980750fb6023c03984cd019226a4048c5af0121032607b828d05fe1f3c23f89928123118c22a825b08ba0e5c27b858701220d02039c3a701ee03e43a5845504b6117412985bb0b7214a429e80b10966161c239859f0a2e13ec28a87c50b7a1f540398d8481631154233830b07162642047c04501ee016420f87d300ea14ac20e87d7048e011c2b183a703aa03f438280f90e96115412d846708ba094c23e808f0b7616e4294853d0aa21b4406687cf051a22e425985f30b3e161a047c47d008a03dc3ed805901f21d2c1ff80fd0e0a018425b80af0b96067c26086b080eb119c13284c709cd011e05080f7008a016407c8075011e011c20e84210fae053c07140a181ee011403080f904b6119c22e82650b8a16fc2e088d30fb6038c3ef8d6101ce167a047c0f7008a03e43a58059048e118c13083a1073a0e943ea87d70f9e053c07180650a5601f4047855d0abe0da429d850d0f8a1f240cf820f00e6073c1168688811f019429580f70fb601d407e870504ca094c23e84950f6a00440e980670bca00e431086b9024a035c08484b7097605943df407d81ee03f438280f90e96119c22e8029005a069c3e8406588ce0994032407581ee03f4382846704ca0c7418d87db0f9e01962478d60808f016407b80f9008a1d2c1ff80ed0d26113437285fb00b203dc07c80450e960ffc123806104b6117402384fb0b3e023c0cf404781ee03f438280f90e96096c22e85df0fbe167c286850f0faa1f140e78490808b016412380fd01ee03b407c825b08ba03ec05884230df2011407185bf008e1e3c18e80650b3a167c27184fb096601d42b1850d0a1e1e243be808907f20e8403b868b124a354c1e6835280eb117412d80650b3a011427184b308da167c27d80fd01f2016405886f9008e1e3c18e80f701c616fc211824708ce07541d3807d014211fc3c1807501f2016405880470f1e108c07b804501c616fc07e86f9063a117412d80650b3a138c12383a712d6128403080ed0d261bc41bf80c90ba612ec09d40a181da264c2a983bd063101f62a580fd01f21be43c7831d01da119c22e847d092e154c368869300eb0fec1fc878519ce1e22032c04500c203d202ac25b08ba12bc2714047808a0184233826509ce358405780f4808b03f407c805901621be407b846704ca011c3c784e7057a131c3bb8055008a243a023c05901ee03ec023806500ea158a032c0fd01f202c437c8777063a1714211824701da0e9c032864b114a171a032c0f904b611741fe879301421672023c06500b202c422a80f904a6011c2dd85b90a5201f42b180dd07fa1e4c050c5730141037602c8247074e075407e80f901621be418e817d0b8a019421180ed04b61174132864d0d261b442a784fb0b3e051c6b6407d81ee03ec03ac429029e0272023c0fd01f202c437c831d0b8a108c12380ed096e133c2688787008e028403a8563029e1e2c1ce807c80eb0e9c03a40a181f2096c22e83fd07f21e4c3c480918202167a03ac0fd01f21be418e817d0b8a118c07684670d26192c35c867101ae0bd423e847f050e0ad43c1406581fa03e402c80b10df2091c07b824504660374117822b01c61ddc3c082bd08521e3c2b1831d001a172202cc0f701f201943ec80a110f60164119822f01c60af4418405981f201943c680f70fb2119c13280a110f6139c6b080af00b2085420584b701f61cec03a887d074e075404880fd0e42018407680df01c610b42d586f10de61a4c327831502e621c4265883081bf119c13284e701fa1c8407b87d901da0af4263883110e205cc21583150c9903262168140815f096c22e826a814303ec032873b00ea21f41d381d5012203e43c680fd0e4203dc3ec80ed04b61174132817d063a02bc02c859d0b3e03240508211028e2062064c0fb0e7603f439080f70fb203e411980dd045e08ac07185c91062216c0738011025a1ffa050c0df063a05f4326824b0192261c05040df82fa037a057c17d074e075410a80af01bf038406f824b0072261c0f640af842a102c18e817d074e0754326844d01ba17ac01b80c700b901d6048806501f61cec07c878d01fa1c8407b87d900c2118c13080ed04b611740ad807503a6072c0e787ff10b621242b5842910f6038c18e842d015e167c2ad82db00b214a4436840b074a05c2057c0fb0e7603e43c680f70fb203b427d85130a1e21dc02c840507421182048c06501ee1f6403080f904b6119c22e82650b8a16fc2e088d310f6038c02c857304d2358203ac06502ee056c04880fb0e7603e43c680fd0e4203dc3ec806101da096c22e824b1abe261c6c480750ffe00440a28877015e167c02c840b011d01d6032817702b60244030807482ef03dc3ec80f9046608ac071842910b5056e07c80650f1a03dc3ec825b08ba083410a884903ba016203ac0fb0e7603e43c680fd0e4203dc3ec846301da092c6af89871b12033443682db015e21dc1d08075014103364c38039074a0efa057c4fb0a1a01642058590812303f4390817b02fa1ffc2b5887a80cb018407e80f701da03e413380cd015e082438480650886112422383a1073a0e941d387eb0fda) (ReplayFast.packedGroup 6 0x1ca0f5c3a906e107a621888da83bb186c0eac65919e611ec13941d38cb2347c0e7c87504e903160d4821b010d02e606280b88397046c08241c7894e0dfa0d8c23f0a8505de11a8176833f11bc0cf41a78c3a05443b28104833f0e041d8833e814f029c0498117030b04640c0813082ff07bc1bf8cfb0ba61c720bec1ef032505ee0dd83e7022d05de11b811882e71534425417181f603e4042416d87020aac1494169820a059618b861882b708fc2dc414f8c3a18ec0a0414b833605020a2c3cd05810506082811b115a0642096c51b0be104961c0829282030aac1c2829281eb186c08240c9894a0322076c4ad0585039e57e84ad15bd038623680e081c70bfc14a40e185561224100843309a5037e17f8d7081af2a742568a9a819311ac32c80d701910376206820081af0ddc35e40cd9a0e18c467f40c9916e09d2061cb1109522bf205ac2ff11f102ce1f8800c81630ebc14740af894a1972052c4ad0d4d028e10281c681430a8c1e24091801a097202ec5c300b9023e278886080fb12bc6a140778816177a03ac4790b9d01ce257861680cf0abc31a4065875a0dd2031c3b91191018623c837280bf0fdc22783f480b3070c08c405582fe058a024c5870b0613cc1244047894e23aa022c57110050106251816c8073168c29a400d81ee03e4061800d128900de23a8555092d004e23a8555093100461e58cf0801b118c13080fd01ee03b407c825b08ba03ec0308059008a02d4059872f0dea00443ac85c502fa0c740098037096e00340718055045216742d5875d0dda1bbc37483fd04163624359864b0b22035c1d384fb08fa157c3ad400d806e12dc00980f900b2011405a80fd01ee02cc37a80110eb20c742e280ed04b6117401c800d0b961ae434983fd07f21d743a9859d0b3e15cc080400d80b2011405a80b3006e004c07c80f700221d6403084df08fa00e407c80fd01ee1bd418e817d0b8a03ec397846304c215743ad81d508fe1d3402080f901fa03dc37a80fb001a1cba020c0f901fa03dc37a80fb0e5e03b4233845d014617dc45e85d90d1a019c1fd83f900521d3c0d38752806f018412d845d006e167c07a80f900b2011405a80f70166117412d859f0eba082c1fe801301fa1bd40088759063a171403080ed00721a2c6c48592807303e407b80fb0e5e0e741d38755029e1d6a01bc01301f2016402280b501fa03dc05986f500221d6418e817d0b8a03ec397806101da13ec01b875d07fa082c2c886e50d260e841ce83a70ea61d543ad8513029e1d1c07181cf060500de00980f900b2011405a80fd01ee02cc37a80110eb20c740be85c501f61cbc076825b08ba167427780370a1e146428b875b0ea611cc0ea83a707f215cc34980e30452092c0f4896a806f117412d859d002603e402c8045016a03f407b80b30dea00443ac817d0b8a03ec397806101da119c13282530e8e08140e7804701c6138c11484b30496193c01c86f30b5612ec3a28169008200dc01482e902961d3c017805e808f03e407b874708ba096c2ce80fb0e5e15cc0808753011201dc497401380b2011405a80f901ee02cc07d872f08aa096c22e8253083a10841e383c3083e1d540718751002616ec2dc853f0a7a02c43a484b308e6161c2cf85150a2e1d4c3a3808900ee063448f401381f2016402280b3016a03dc12d845d0026082c102875d0e8e167c28b82188027011402c80b5016603dc07c842101c6107c3a884d10e8a089426684b701f61cbc20e8755029e1d6c0ea80fd0dea00443ac831d02fa018407686b708fe1d3414680910476263c08c800b12cd004602c8045016602d407b80f908ce099427380110842107c07184c70ea1004602c8045016a02cc024804701ee03e4233826509ce3584057875d04160ff42e0847d01fa1bd407d872f00c2118c13080ed0d26113434686e50bf619842c884fb00221d3400982a104da018c3ad855b11ea16bc2c1406389f603dc07d80f90e5e118c22e81d509fa02944328752802313ec02480f701f2119c13284e71ac202bc3ae80fd0dea03ec397826104b601941e4875b0e82075427f80110e8e029403881b0809303dc07d80f90e5e0e941d3874d00ca1d6a023c04501ee016405a80b301f2119c13284e71ac202bc3ae820b0b8212dc07e86f501f61cbc03080ed088a0c5418d87510e9a01d4265806501c61d143ad822902e60754446404580b2018407e80f701da03e412d846708ba099412380450e961c1405080470ac607540248445063a0c543ed87d309ce01d4265828b096e038c3df819f046205cc10a888c8093016412380470ac60e9c0ea80a101ee03e4022874b07fe03f4382806101da119c132804901c61084349844d0de217ac2fd806309ce12dc2d58245077e023c3e7801107921ed2031c059048e011c2b183a701da03dc07c80450e960ffc050804901c6108406e404980b2091c0238563074e075405080f701f201143a583ff01fa1c14076846704ca01cc226804909ce0322024c0a100b2091c0238563074e03dc07c80450e960ffc0768073089a17ec2f586930da2075407e870508ce099406687d301be358415e847d015e1efc2a9819f02e6012427e83bf00c61f5403e87ce81bf03dc02280a100b2091c0238563074e03e43a583ff01da01cc06ec44d03aa03f40648704819b028402c8247008e))))) (q (q (q (ReplayFast.packedGroup 6 0x8c0fc8537007d0136032804d00fa18341f6404d80ca013409e807d01ee03ec04b81c30016144c2a8891c809b0194026807d0c1a002c4b2407d80ca0a1c059404d80ca0a1c05981fb00ca0a1c0ca860d01ee03ec04b80990a7e01f4231845508ce0994129846d08f211d41588d6102f200940108163061a1354026407d832a183403283ed01ee03ec04c83770c1a119c22e801d004a01f4174816b050a0d141b683ef001624740cc894e82d7002c4ad896309be2572026c46704ca13a4130812f04a605ac02689071226236448681ab0242201425c8806832b019414380b301ee03ec04b81c301f603dc04c8377012e06cc032825b04a607e400683bb0a7a002c68a893b03de2562059c46308aa03dc07d889680cb26240328195016625fc4cd855301ee03ec04b81b3125e0c644a940b381660074059847908ce1174012829d85d20a120cac0fb01ee02641bb809703660b1c14e855300ca266c231845504c2119c22e834506e20fbc19a8479032e19fc31d819503ce0034059802103f6009427781d10aee12bc28f830f0b0a1572059c54f0165154e4cd855101f203ec0434065933603e407d8065010e15460b88345032e0fbe07b80fb012e02640d98377109d01964cd83ef124624cc07b80fb058e025c04c829d03660ddc03289371236066c1858191124218cc361866d125605a415384770c0d0fbe4cd813d07de23bc0008916827b03dc07d8097027a02621f7c02300420fba0fdc0b3004a07ea2a7c1d109660fba059c455016514f607b80fb012e02640e1839512be002c4c144c38a86130c24b429d81ee03ec2b34179853a05e44bb4137895a04da29dc009000a23621f6c00b12bd0a760bc897b053a237a0fdc45504b6117412981fb07da00321f7c45504b6117412983ee8a73129c40a4537867600321f7c1f907dd013607e80f7009905e62ee88e905362612026c7c102f21c6c026870682f303f407b8178828f096c13281468a6b0eec6784153904a349c0a944cb83f200321b5c0a906ce021a1b2c36506d6080220bc477093902761da809c8657045c0c08118847307d40f88b48842708e404d406b865601aa0dfc1ef10c6084a0afc15f037d0216042808b082e03621e9c3d316b62d3c1e58b4c87a72fb41e883cf17c50c46337831086470c8c26588d687370e6c1e9441b96b2168c5aa418b88360362035c18b00d514ae27883408a530edc2ac41e189de149428e83b703c2157228cc40d075210bc100439785220e5a06dc283050a036c1a04517886e0c3a225c28305020ea422545158552224424b442b804a2d1a03fc42b00fd0c56157831489cb11d427240838956020a213c4ab084d144e07d80f9010e2472058c3b90161143e2568ca08a1b062429844ff896620b227ec001141913ae17f888506691396276860489c70df426fc4a505de11ac35e865f102209bc38f44d98696204a267c005140513360028a0e898f00144fe44c1800628a225dc00513c912462528266891b0a641be857e890712740c484e688ff2f5c2518bd888f72fa42518be488c312942548c8c889b10e42da4449800228d2120c2410b75111e25481fc888b19dc19a4039894600e2221cab500022792185c34b0616073a216c4a70cf910a6554800113b1109617e82948847282c210c00115bd0c5618a8c50883f0b5c53743ef87de00321bcc1f10d3a1c941bc43198332064431d831887ff315c2518c5287ef0fdc3638c6487fb12a42528cc687f732c42518cac87ef12ac2568cb087eb07cc63243f1941602944fe422b832e08ac29143e783360f220fec3cb091a12fa059c25308ba096c0fe80b2827307c409c43d7981a001c577422f800e2baa0b2c165045d0f260a7837e877b07d42f4430186020a52184c3090ebe02541de8493052100e6686861300710f1e27685550a450f160f78cd08787000c50443bf8552139a00ac1d700290ef6184816109b2114a1d7c5250a3a0d560f08354875b07cc68843a783de07cc5e843a5872a1b2a1d0c001142d0e7634e815719c2109a1bac23f09a20faa052c4ad03de0f343948377052a0bb405287ad1a610da60038bfe86a72a7c00089ca86a32b6c18ec00114110c6e00089ec86330d340e7431782fe0c562538cac8617187431d814a860b12b40bf4303961211d458642f582ae334a16dcca508ea329a165c30705f6080215ec1d508d5090e0cc824285430f3425282a0855f12942568c6085430a8468f888b19d90aae182829485431294235428f894e05fa10cc1f103290256365830902c2114c3af82190129073e33f865b039d04ee0ab813a851707cc6274277800a28520f6c07303da1394275424386fe20fc30e8242846308c41bf4229845211e423b8cc481e71fdc0c740f183de084c31b8cfe80f303c4079807884d700145164269895a099e1e6846b19da347c144869484bb309c23a8c2c8497316c23a8c6284932fc423a8bee848f1a0c1a94245995611d465742438fee08ba11dc479150108de64b8479198108d61a6834b168108ce36b866a82fb06740be42318c3a08be0cc8104845b001451a41398276230c09c422b8a96121a114cc9b08ea3262112cc47171607bc63a4219830e06ea109c1ef027106ee08a8119037604c2108c4a30415083e00289ea841b070c08b420b83e6340a104c351198107b623685af0906) (ReplayFast.packedGroup 6 0x13ec5348229044e0014541861d04bb11d4000800314e6294c53781c704970254548423b84762a4a06dc0db150509261af82d8848b066c25683c88453092c18180010a0d061e261824504520b5c1258303049212b40a181870bf218ac17881d505b5092e26182450492142c12e824b0536186c315801b0a26134214dc4c3048a08a414d82d70036134214dc6590a0e130c122824b095a08a40ea827305360b6a289c66b0a231b540c341dd85ae12b40ee81d5023618ac08a8151030d142e001850683bb12b416b81dd0cd5130e2618507947a11d451b44d1952611d454644c38002008c181407b8bde031c03d40cd819a102a259c1f5027504961528124893b2edc24bc00313c9125600089ea85c7001c607422f845e30220f1c1e30a1509fe171827e85cf0b9c41f448383720192236c00114511156127813088732ba40008a12886f120c24b43d587aa0592205c19b044d10261af8d48844f048c08240ef81de089a10ac46d09850046254801080ef085403b43c788ee115209ec46f02790d0627b8340840311dc100424188820902070c2a901c108762aa84ed08ea147410e83c6880f151421c8542880b071c2e9853888072b7c1fccabd0286294a194c4370872134a023c143008d088e1d5832902c9032e16b8a528147088c051407780ee102c06543eb96d20df45b543e582460474608424787f2091a08fc121143e047c4fc43e187c205920e0c3d906b60cf202dc8f711f20e540e18059041a027c24a823d0a8e134402d41bd838206f40a3439b89660f9416840458ae6011209dc4a30276055c1cd8624868713d41a1405b91f20e5402d83eb0a8d100619a8ada85d3165c1744203854e080a12dc47904b50b7616e8401080610143cf440185ba1e6c205889a85bb100420384090f4905de0bb8146824327a45ee812117750b2616e82c913fd0b7608e811f147104ae16e8164806f15542368037093a062409541fb85a207ec14a449989ea1262281c35d0a5513a617b8826801b11dc00644e7870e0d640b242618d2e1fd2101c47705260a4413084770405137e23c835d05051356237833e84ab12a412a44cb945a12e62568a0a87e710bc1f9449f89ee34e216cc2f105b20a12179c4a505e510d621a88ca89330e2c102c34303ef0cfc14a8615086210341d88164814708140c680a30c7e07da1dfc49d077e1262101c4370405073e1a58581033609d40e786570c761a940c8852d0a0d126e25981d08917093412c8162840320342c282a7086e0802140c19b02861c02097c18102c6093c0974187828604da034c18700d108061408283063e0802234c3db0af2059419384d288cf12cc277847284370a4c04c80a9056d075e19f8087814e022c04381d70435118e05380c5818a022a10dc21b03510b36166848688bb11bc1c7813d05c90dc6472808680c301841b8434187ca0d02113c5c1044e22d222ac2a70b0a2034080843705ee06ac0b282df04f90c3e218830e88a308fc2db419d833206745ab441d86b21074142425184a216da20ec3590839112e13e841d88de0d021f7c2d108da0a120f2c4771a2e18b40f2880910190fb62788361067d0ed61c6833c876702ac0b281db086e027a1ccc32502c90dd65f08c4906cb050c541436382b20554573432199f219ec3088193066e140c2b6431985f205b40b2838705550b2661481231781084e10980ea81970b240654311964e06645c1430d861a06640d08c86861b2cfc0cd8b3485cf000c1314235966e08d459d42cb828629ba163cacd058b00044fe42bf800e2702159cb530563297c0a18b6e848f10741988399048e1a32006c35f001908ce32d861d0caa33840a18232853b10c414a40f98132027c1da80f884cb03a404c41e99ae2336c1c68179020210c40f4861507b205920adc1c3072a0a541498119022e056c332849500b60dd42a3415b88a20edc02d854709a2056a131c26313ce27bc0ce89c484c7098c50d81a11391098e0cd81991399098618f82ad050107a619f81e90685096e278835d001909561e58cec84a72e7c0f88b7c801b003419f407386420c9c03940dd87b6059206dc46f19b60e3406e400d801a036a00ac00d0029080e006844a840300341b241fb801a14620fcc00d062106be00682ca81c3003407041ab801a0d8a0cac00d08d1028600680a082f300341314171801a09520b5c00d040505960068200828f00340d740dd801a0a542188615067e067c06e413d8386045c2a2848b03ca14441d9855e81fb03a42ca80fb813203e60ed80aa81ef0bbc2f840f1855e0afa059c4a90d5901f60a180f080b713cc2a2404d869a15fa01fc76f005a1c4a006c971001a01342eb8988801b01342338463007e175c00682b100fa05e422e80050a76006c0a382e700b6235203ec0230a75016e07e80f9058a1e5c391802b10390036026826101f2096c07d800d010e0d840d48170801b013401f85d708c6098407b846704ca094c07d82b3001a0b9404b81b3038a14ec02d811302c2139c24d849f08ea156a02dc1150236254c032892e801b003401f80f701f6016a006c25b001a094c0fc80210a7501960cc8164807f013401f85d708c6119c15a853b08ee119c22e801b00ca008c14e406581ee013407d809904a6096c19d8021099500fe02680f701f6026429d825b08ce117412980210036)) (q (ReplayFast.packedGroup 6 0x17417f829101c60ddc14b80150056013462c4015802a008c1a94033803e0bfc1a080e1073500ae00f84b100aa13bc239801900ba052424d82ff0522038c00a8025004600cc169839b05a20f8c1ed81eb01aa088c015803f069a28d45cc8b0700ae031c37b402b828600ac1a68bea8067007c258805509de11cc00c805d05fe0a4414b8025004609cc32a85e30bfa00d415984030286031c0198043016e07bc5ea4035896201542778473003e0bfc148829700ba09cc32a85e30032009401a8b53126206645c0405d80aa126c01180c080ab008c02a80630182005402a801f02260d04031806f09620bfc01280e305220eac17c805d07b60b441698377052e09c432a865b0bc61abc51a8b99167601ec545405d82ca0bac21782d080ab0bfc14880e3075612c402a805d09d209ec25e82d10b62037202ec2ff0522038c1d5801500ba0d0469e839a80bb0bfc148805503da038c1bb8297002a12c402e806f00e209cc039865719861364664407180de325c64d8c99193a01c4222407384e6194c3578cc1197a01c636186a10909017617f829101c60eac1bb8297002a12c401182d305a20eec1f183db02ca0c9c03984d30b42017403780bd04ea194c32b86c30cf60ccc6608cbd1272330a037c23500de325c1a78c9a80df0d34104405d944228d42a08a3c80ab0bfc14884b11a720174168832500aa12f42d880a080bb0bfc14880e3075612c41f1846880ab0bfc148801f0a4d009e0ae817b028d005617f8085004612c414882d107b60f8c07183ab02ca0c9c26985b309ae009c15182a900e6009421d857908e615d402a816304be007c24580bf00e2071404b808105ba0052016c3c317f9005617f802309620a4416883db07c6038c1d58165064e134c2d984d702c6097c03981c502de007c24580bf055204bc2ba80150af211cc2be8025087605441aa82a304460a5c0cb8561035213ec06d80b101de041c02e82e101ca00b403780771045017602e8a6681df006430d865901620b84072802d0ff6207c1398171104212040c340e58e2a1c0c3868717039a03ba06dc403000e0b12069c143003102c63b487670e861dcc3b081c901dd01560ae817b028e06941ef8462802b005402a408585a6009c17f84b100460a4414a8393070a007c19280a1056e20b41488295052e35c41bb81970182021405884431262100c2bf834b09f902c604e89310806050c06d409d892a2af2042c09d06a1009e17f8085049a096412b80e5011602340588217043e034c0138291032a0c942c185b102c90606148829507260e62013c2ff016212c401182d107c60a440718165064e01cc26b84d30126058c2bc8027022d039612b8259049a0bfc01284b100460d14463801f0522038c089829706ee03841cd82d103f60eec2068327054601cc1b784d70dd613ec0b1813d0262045c0d980e5030210e411b8d1503de2e220c0c2ff05220a5c01182750cae19ec275813588922c1a072c02302e209d432b867b03150386148827901c9021607082ff09620a4404284e904f207ea042c0e105fe007c08980e306ee0a4414b8025010a0d14258802301ca0e6c0fd832709ae0544053818104ea195432b8ce10cf604d40c5c40109d60c7209ac18b07f204d457681ef1551062e003833518490606609800715e905c656b800114090396148832501c9044e17f84b100c60be40fd80e5882a0baa070c2ff004a12c4046801f01b2104c20c82d08183288405ec00115e902765458beb028624c2034c4b10652038a031c2ff0b0901860e3803d828618742e986e0805f0254153873e804f009c11d823f01ca05842198501022610340178069012e027c04e818b00c20e5c07080a6805f0fa419d802f013d009e0138501022608fc0728161086600f405e8063052201a40c540bd847e03940b08113012e01a60608434807b08fc07281610afa15d40c08147022600f405e8096807b044c2808575004e08ec11f80e502c215f42198181028e02a405e809f0c8a0e5a013c23b047e039426481610afa15d40c081470a02044c1f4833f07060d040178171012e02ac3228027065a01a4068808c804f009c068803d044102f621a80bd003a0524110423b8af611ca0c5c097112a027a04ec3a9013904f627785990a3d00c60008a06805f11041208161119500ae01586fd005e1e6a015c02b00621c9a044c3930539006600c8a7880bb001c5254019936e00640008a7314a607bc0108a5e8033036c5298a73003201745374019803218c4683863b027a29a404481050236045c08a875f0366054454884a70db104f623e81c71522025416c8a8281b700044db4019803233fc534401984760064549408994d2066c114405d800626da00cc9b70032000c5374019936e0a6c0cb8a6908ea09b453c819914b204f416c8a8300320ddc33282930c2a02a41db821b0112148410f818b01d20004529401985b22a0c27d89b7045211d400c845b0cb200045398a530c82092a00cc2d901b62a2c27d8229136e0a7c5348a790afe0d241a38a830536066409188fd11f611d4000825d14e6294c2f0861d004602543d78a8515220c5409f82d50c821a6468f86910672121c1e0805d12f2006216cc005136d04f627d89b7053629a453c819914b208a414f847504da0d141b38361151615fc1bb8665027a2a0c2468a948537) (q (ReplayFast.packedGroup 6 0x246197814d07d612fc5bb405580aa0472045c017026a2e5c04880e101162eb2057c01b14c5022e0bd8b8101162c940cc80e4811705240bd808b08f220f41b68ba9171e0df4057412f86220f22093c16f07ce047a078c3c916b103865cb8b53170204d400b80e11756066c072c149079103860a480e104862c92070c83d08f20524100807506da0a9414281e10d3a0b4c2cb862701e20bb40c040d581aa0dfc30e80e101ca06841a7826081cb2c8420589c281c32dfc18683c881ab2e0c4ee8ba3164e048c11840b98d360dfc350861d0c7603540a580b881ab27745d1800102462ab41d18182817327545bf854d0246121a053cb6516e6274c5b6854d0816048c1664091802e04d45cb8b9904b62e040a4808b16a50036006835f03ad022e1f38baa802713cc009855508ea049c09e812e802f065400b813502b62e3a00bc0b90116029c5c48b97002e02445da8b97079612a42358ced1a3e0a24482409182b2039200bc135172e03540a4837d08d6197c68f84e311ce249c19c83450776005c5d48b81175602445d0401785320e7c15d8016812313bc23a883b0792065c29185250aae16640bb8090814f0384045cb53171e2e2405c808b172e029c21440c9956200044f040a7829a11ac68f81d505ae058c051c01b14c9022e05c8135172e028c0a4846b17020f240e9819703320d14592808b014e02a433240a38ac202e409a8b9702922eb45c0830b175613bc23a8859175203241a2834d0792065c291854b02920dfc2e9846b19e607545b7894712860b5c16a8a5f00362aa4179853905ea091c09f80a30a6504e65ad841b03162204176844d052902e65cc80b9026a04861c78120817302e45cc40fb895204e205ccbad1712067c5cb8135017206a45a9814d06fe1874235865901f60e3435f815509e2185414b8b73034e0dec5b88b1f012a057c15580eb043506a627b80fb033d051e0048aa6823f2e4400289dc817302e40cf40f38c3618e4079810481db2e54072c00513c102e65cc8bad171204d40a38b53172e06a40728b8117520c642278b6f023e2eac05c819b031e35c435f863905da0a5c076411f8366046408f8d2e83532e5c25b84b5035206ae27885da81db1964679827501c603b20d4c14d06fe18740aa81a796ee2dcc5b280390336072a0d2cb8d000a275a0a3c147033f2e3c0cac00513b106460008aa0831712a433480ec830f182420541838036298201bc2a7006d05ee0708b4a82f30db46b4402788f20db4013828482e314bc482408580e60e340428d7080e30d74047850300e20fca0b7cb7b000a275208ec11d011d058e12a82ed110a24120acc4a902b105761be890482b30df425f415588d633cc6b8838d05da0a4c07682970776054e48883450769053625484ad16ed044e1c68112829312b45b7413389ee03ea088c1330221051e0bc8b98826b27640018b5e822b15542768477101a045428a81290722049c09781ab043904562c28115064618b2097c1bd028e06c408c4013822a13b4009855508ea176c0c184c5077d03d61bf869912221874348834504560412022c34b0336074c07a4039822a045c0a881b300821b1401c403789da15542f98037082e093c0ec81df080e150c10a84e5008a16e2095c2a711ed048627a82e5038611741a1854908e610cc2bd88da823f114c465411d87160e1c1c0847906ba01c40348164822713c40fb81a281f70e3410240ef834e0dfa072c4f103d1038e1a283bb0769038600289ce81b3055c695403b883200ec06c40df85de240a06ec9b714420b5c51640db9726035600289de818f001c5b140c1828629e205fc213013102f60018a1c817302e405e83f516dd02f60f881ef175d02e661d8c8b03ea2e0205bc3211a1902ce406858506ee0bb405940b5871a025a058c0ab03b634ba04fc395013d01ce1c6835f09aa0a1201ac03502b2055c5fd40359596055456c403380660d5c152819f04f900ce05884e900e600cc17e80348163010c238833f06ae0d6414982a3084a059204bc0fb013d0236040832504f20a941f0833c810b01ec1af840f08623592040c40f082a0cf203bc077186e0a2c5b44077810201dc0fa8c7a81032dec0f88b9480f70d7c19e407783e607bc627404380ee0e1c1c0804305ee0a342738033089501de41383870702010c273803307dd01ce274803305a101c623c84f1075e1044281406f82ca01bc0388477056901c61ac827e80df0d643d8406b88b2117c1b98069854609f418f882680c70a9c23b843680af02e40464055854e137a021c2df025500fe62081f1027500d620e8164804f0b4c0084015804612c417f8015007e0a541bb80270846015458880011481009e00a8025175e12c417f801f052202d401a8043002a0a541c9832700c6122401282b3004600fc035838502ca044c24784730292009c03484ab16a6015c5248a5b02a626ba02bcaa913b22d7c02b811d0e1501a60128b6e804f0acc197815f022e045407581b302a2009c27c859b0a42065c034892d16dd01a631186291a0e33e408381911691018e29882510979017608f83e5024101561e784ab03ea05342ea86790b42338426d8151084d013625582328087124c286403f81be008c09a4035802a0bfc25884d709a601a4228403387ba0f52015c225005607d40f88b78805735345b340158066) (ReplayFast.packedGroup 6 0x5f204bc039006a04cc24c8025035a025c06c842b01da2d6206cc4a303e604140858bce812f2d6c5e883a701b100e601a81330072009400f809718c202a62558378812f2ec46358a99022607bc0a18d0b199500e601a81330932009400f81ad012e128c078803901e62dd453186bf1ae208cc14b82cf015103ce25181f301e604160ab86d9036604640b3823d1a5d03ce35f8d7102260a5c1678c6d076a066c1a288f101e500e6251803906fe046c30e85d3020a066c085810d03e20bd2086c11316e5042e25185a303e633ec0d9811902a2059c020823d047e012c3f040f1805603c2026c04d1ae103c62518d0306f2044c6224097812e2ddc53280db894e018204bc001142200fe0f780d8806b00fc05880db007e02c41178097007e02c401a8acb15fe29440238ad8806b02c401f81330069036e06d8aba812f00fc058822f007e04cc05880f115962c1457f801d09461264006837f160607cc04b40f1816200d608580f10162001c60f8bfb006a07fa085c007184503c625583fe81df0f9c58040e3991e325408984a303e6340c648403f8162038c0998499007e2f945e98abb17962fa45f380ed9ae207c4026c2ed027500fe24c80b101d60e3414982950c2a0a5c176830f067a0d14026803f15e5013613a865901da314c65a804d150d03b649a864118ad00fe6478c93007e3252075ca77190631fc61c80e589460182071c01d001a04cc0588499071a081414a861509e20bb4187833d068a038c5f28be715762f2c2598be881c702c41c6829505da0a4c14b80e301ca09d432d80eb190631fc64084b3187103ae31d861d000205040cd8a3081cb323c6498c9509663102071caeb160a030c1bc8ad881c32b2c0088aba81b7001c5de40d58656045c22a816680e712b4621403b807601ca068c1f119dd00ee1c682ab007501ce1c686150d7e35c401d812500e6169421f808507660262058c1330161032625284a9199902c608980b0817f12841148472816712942548bf48163126405982b90192030c5878abd15da343467c81b90ff22c3201dcd710d7e0e340928073017e0214058803b0155032600380b2818b0b5c15e40b7895a12a460340b382660b1c0598aed0572044c06180b715860f9c58c40b782261a7467080fb15c60f9c55a40b3816e000405c80af1ae20bb435f82b9143a284c34e80730c4e02ca05cc4ad095230fa05bc2c7000202dc08989f3148e091450840b78952044c1bc89e507ce2832059c5f1001902be2358cf30cb20e341498d71052e0bb413a80e3058502a645f83b4806f045401b406383ca018c422825f0ab5028e25484a5186102361e883bc80e70e34092808d00e602d421f80a2814f0d6c07240a382d60f6420e409f85f6209a04bc63b1a1d01be010800c802f050c0df4011802e0044001801b136d005e00b806f010d024e0a2800c812312b41d1408b8c3a174c36440178006005c51640878006282a03dc0031429019e1bf8067107d01be0a184ad06fe0e8c2e9810b026d019e30e810d0209017e257880280b313cc4014057800627aa029cab9002a2afa027cbc9002a2f3201dc24f01d5009e1a2833100ad005e011801180060afa006c00d026a067c02c81c311f2027c21f8052801b004406d8011026a2e5c045814d004e00340488017029a049a00bc32f16922d6c5ab823907a602da006c0270116004409a8b97029a005c01d817b009e1a741bf8ce10c760034051805f00ce04ba02fc05f170500360bd837f0c761a74670816f001a2e7c0338b9a801b00341af846f050a021c169853500f5013e5cb8135002e022c0a68011004e00ec0bd804f023e017e34e837f0146338430e863b00be019e0cd81f110a21eb40c7405f96422dec4008a5d0036051a027c017026a2e5c045814d0022009c01d817b009e2df45cd8253033603bc671404f802e04d442b8477172e022c0a68011004e00ec1af840900ce0a1406282ad05a61a746788ce1077601ec1c4809300de04640a882b3026d00ee5a38b6b16d22d94235824319e62c7c006835f08e211bc142824905060b4c5528cf10e3e17341dd82ed16e201ec0b08867010d009e0458011026a2e5c0a68017004e013c048805f012e11e403a836d050a0c9415a845701520dac1b880d10075017e02f809788d6347c0b7824316460574594405f82f20b4c07683cb0582199c67c867b0c2205bc0f8821902e215ba027c0170022096c0d2402782f600465cb808b029a005c0088b5916ea2e140138bb3033603c409a4027976a07c45ac8055173a277c0598ba50002048c55785d1028602ba008c135172e022c0a68017009e00445a98b6f004e028c05980d4804f0534100809704aa1c6405c4011809e022c09a8b97029a005c02f8027002207f4051cb2904862e1a008c479029a08041b6828505a6004404bc9e1174e048c1d180a30191009e0a68b7716ca009c1218b1e80bf005c045804f065e017c09a81ad172e2d1c5ad83d3139e08e409c802f0321013e0458b97029a005c09a80e1009e029c04b825316fa340c5cd4097972e0e340428d71024a185404b82ed087e05941ac80e58d0e0ed2053cb6b071a1afc4068297014d013e5cb8135002e022c07081ad169e2d1c5a48b5b16ae0e3435f808504722034294804f163a2d440ce817281c3053402a8b6b173e2df434e8ce101f5)))) (q (q (ReplayFast.packedGroup 6 0xa4023804113f9011e15c89f5138e0f9c506847900ea0db40f082a305d20a12022c051136d00ee00e89bc805726cc00e89d2801f004401d82b90056001c00780b7008d006600e89b0801f00ec0158019000e27f402584a1095a20b46028c03008a003c0e7404b80560ae401d8007008f1dd4235800d003a107c0ea403b8056304a018c143009500ae15c802b07ee006401584ad000e00c418584a1105a318a015c0310076001c15c8775001a007415c80070eea00340008021005500ee00382b909721dd400684b9003a013a018c073000e0ae43ba800d003a011c621402b88d6032c0ea4019806200ac00c803b17fe12b4235865900ba29b41d1800f08c90176256846b0cb2107c22d403b97f201740488a6a8033001c03d802b006201f40ee84ad06160de423581d303aa09bc546812303ba00642568a93007613bc07a407d80f600ac018807d00022b7c04a82ae80fb11ac0ea82d714e501ee0158c43095a011e0208a80805700c4023807b17fe001c15c801b003a00340f783cd095a11ac0158d1919da33c4671860112120d241a3807f017501ee000801b1591011e00382b9009a011c00d8ade80a3001c15c877500590136052802c808f0004018c031009a27d44fc80471361013602684b9009f0ae423580dd03a90136502804d136900c600382b907e200b600e800c800f01440038017000200845834007802e0ae4006804f005a12b400b807b184a001c00b8031074a2c1a03dc1ef095a005c6128d111985013e02782b9060a0032029c00100a3005c51a404f802e3162026c4ad0081012e3878280808f0b5c256846b0626196417684dd08c9010e0a1840480830dfc1d185d30a2100c66128cbf078a3162015cd0d19da17fc02580ba802f0e3400b8301009e00ac5cb8031015a02140288052806300ac021807b002e12641c686cb00560104099804717ce32cc65b82110061011e0238003145e128c51940479a22000c0f98a328087005c099802b071a1b2c0218c0917a6006c07540438082011c0158133002e0e34365804d1846010c5de820b184101360998017071a1b2c01583fb0d7e0a5c24c8911068a0ed41dd801b07f601341bc81f318a617a462a4047805604cc00b838d0d96038c5ed402b802e04cc023802b071a1b2c05784a9094a000c522404780560ae40998017071a1b2c027804708c2003434e8627025a02f2023c04f008d014600b80511ae1014e1c68099016a03e447083b4809f008400b404780560ae4099801709320e34365804f011e203404280470192000c131806713e1011e08482b903720b9c25484a5008e2d0c1648482809f0ae4006802b0266005c24c838d0d96014c027800303722892029c4a9094a327a027ccfb03e6000c513402b80560e3400b81330d960ff4057404182660e3400b84f103460fb419f808911b603a407c402b857204cc00b8499071a1b2c0278101008235c40d782ed00a6003403e802b1832305433a8c168057005c1c686cb093204cc15c8041020235c40d78053001a01f442b802a80fb31d46388c73011a30d2029c1c101f900ae6b882ed002e06bc099838d0d960ff40538133002e0e3436583fd01fa02ac01585090135013e15c8053009d01566948227028627d2029c01702660e3436583fd052a049417681af01021a1c20e404f871a005c14a82930cca0c1c22b83b1077209943f1404d97d2315c65c807d1511011e059847a8087028c60f84a31845010602a801702da027c0318584807f12b42558c828077031454b403387a217a2018c4991975005e00b80310076005a018c04300660a4c14a82fd0141005e0588017002a31f400b8015016200c407080b1002e00540188abb0266044c06180ee807300045194031802e00540588031000e00044fd4031802e00e40548015016200c201cc017002a02c40008133146500d6251803e802f005c01c83d70072005c01a8041156e2b1c00f8a4f008e2b52020c039002e00d4099800705c6128c0128b5d073a2fda01cc017006a04cc14380390082014c0038bc080830104559802509322ad4550842d158101060208007004a12645db8b451786146c2594041800e2f1201cc017006a04cc01c8041159e2c5c24c8ae111e62c52020c041000e01340128b60809b0e3400f8c0114e212ac0a1807d037e30bc0cc83ed165901060038c308073005c01a8133007201042518025003e126402680d1154a0eb4572404d958a2a8c5268143038e174c041404195a6009424c8ae706c62ac458d84a7101d00e600b803909460da401fc1f1019d00e600b80350266009401c803f018d00e60038c06802f00d4099801700722f6455b847f17ae00945e38239019d00e601c8c8d003e30f453d84ab0f2900e624c8025003e00e45788a4f01ca2b5201cc0390946013c0ab804d0d7e35c414b82ed059e01041da8a7d068a08cc13a404d80560134639404f894630d435f8d71052e0b3c0a94039987e036c53f4017826600e400b8abf1586128c1bc8ab4802f00e401a8133009e2c5c0898025003e2c4c5708aab14aa066c2558016809f00e401a8133004a007c02784a3012e2a940308a48812f128c0f983790226340c571404f95ce036c52b4039806a0a1c01c809717be0e3430a86bf1ae2044c012829705fa0b3c5f9804f16aa0ed41a281f904ea0d6c32d8b2b0c76) (ReplayFast.packedGroup 6 0x1c00780a90002004400c8038801f108c0038025015200540074025806a129c1bf8001007a007c4de401380662c12008c109006628ca007c0011489001e0038aed0742001e0038af708da001e00b842300520094007800715f1003e55e8011005a003c0268afc801f039c084840315fa003c00c80130e5900b6586830b15e90046016802f006e004457e402f80322bf2016c02d003a080c00680a503de26fc58080cd15f500b608480e7005a003c00c84f300be0102016cb0100622942012c029084600540128b0b051e2aa2015c4a7161500a600b8423005600bc0168007005100b624a8423005600bc01d8001005a0294516403b800200ea009c129032e004a01dca21136e0774516403380b6003a017c05300660054017831a8067000400f8015006613fc01d830b144626d425380308077290c06d89ba8067005401f81b3008600ec2338033004a276c1588404806700cc022c4a71475010e1858281136900ee5218043137500ae211803b0056125400084af021228b40078059003100ae24a80010056011401b80111459011600c8a2c8057010400c8a2f005628c2020c017040211dc406858500d6145a01dc025002a00ec01f81b30936007c0208001008a27b2020c0010082290c14089b88083129c0ab86d903de277401889ae807f035408c403b802a00ea014c0011455006e013801b004600a200dc027002e006c63c804f0037006c013801700823122019c1ef01a61b7200dc027003600cc24f875f0236114c0d984af02c2011c15c8021001a00fc0b48065033601240dd818909ae0bb4034817f19da00141dd8a0d00da271a024c47d045100fe01f84ad097500fe0bf84ba8067012c02382b90042003400284a502fe282a00dc033004e005c63c8047057200cc01f80490ebe046c0288021001a322c00d8c3b03ea03042e8405180662f52024c047057200cc0248021001a0f4430588a680930124019c0410066114c0d980470572008400683f707ea33ea020c047095a0ae402e4033808e0ae401380170042003402a8041189a313c62580770065010602a8027008e0ae4020807300420034031801b07fa11ac67982b900e201bc0284073808e0ae40138021001a12d4020801703560154624806387fa1a74313806300df03dc630406387ce31ba02ac0470572008400683fd02fd01461fe8c6b14ea037c62340418082009a023c023004e005c1358ca08057129c1f34027804e00ac02380071909011e0158023195100ae023802700460c2463e83150055011e013804700aa00640284055804e011c02d80270212003c028c02700460c2418a8021001a05fc628404797aa009c01183090042003418a817f008d009e013822d1945009e013802300a231e463e84cf095a1d7c08d8bd50746006c53c4051804e008c02a8021001a31e42488c88804f01440118021001a009c22981b319422f8462484ad03de1b7400d8364804f003418a8ca100360dd462483cd17c207bc23581bf0c02347c0cb81990d2a0cdc0138b3880a3008c028865100420034135826900c601a600284b880c70f3427084cc80a3008c0318021001a01441e6860b18c1018e011831500420034133831680bb00840bf800c807f02e401f8c3880ab09dc63b4051800a281a027c005142d012e0028a3a8093001450e40478eea2f2a017c02f0083005c020402f805e0272022c28f139d00be023802f008e12740238021004600340f7804519de278a023cbd50082008c010800d008e01241508bca8093008c010828f0019011e0038be2808b000c5df4041841e2f8201dc58509d20f1c095810100c500be4f38003177100a601081208033004400c81c3087900660f181c3030a0832008c011001f003c1018019005e00a42568c04805300a400c802f1856048c00780070572061c2358231186633cc0008b2f08f20db4568828505a60084049402f8052006401d800f095a12940178001161d00be0178c6880770ae4003801900520004587802b8eea01ba014ca3f003300ac01482b900320fdc014800705721dd4006803b06f2010400e802114ad00ee15c8775001a00842238ae68033000400c4029805200ae00c800717fe12b400082b90eea00340108acc805300640148199001e001c1e4814f094212b4252867f0d820744000802b069e20e43fa8377101a0112015cae3005e319a014c019001e0ae40148201005600041f380d7095a12940178b308057003c100880d0b0a0bb41bb82a7000e00ac3e640298032003c014803b07ce12b42528001008b2b740178c5c807700a459e80290076317c00382b9095a0104052802d151d00ee0078007057211e4277807506da01a405f81e1050a1dd401682e88053006400381230052066c1f380cd029e05a425081e70cfe1aa436081b31132141408b811906560a5c2c5813105260a4412783770bea0122014c0190052003a015c4a1095a07445994029824600a425084ad094a0744633802f084100a600382b90d321dd40008d07001a040c00e80210805006600c8029095a12a450840298032001c0158029088e2802014c0070d3a338415c8041014a00a4006402b888e2842014c02b01f600ea00cc4b90d32341c6868cf908d617b40148199046201e41e4883f020e064c46e81b5036e05d4103864713ea015400c88728053003c101800f008a)) (q (ReplayFast.packedGroup 3 0x33ea002c2cb17fd000e1bf80018012001400180090002000c00a8023003a2bda000c0230002003a001c009062a000c00e80e7061200140094003800600942568bfe804b000c60e401d80020022001c0030013132c012801d002a002451440258046132a00ec0451415006e0088bb68033131c60d400b8016005c26040138a1e3122003c01b000d00460138006801f00ac56f400980122702003c00f000e00144e0400f8012001e04e800715ee11b4003c00f000e2bb2007c3a1000f108c054800f0846001c08480110026005458b84a7003e018452b401180322c1400a8b17094e0a3c0e38ab1003a00f452b400f8846) (q (ReplayFast.packedGroup 2 0x1b6c000c0070002002e005805700222efa002c00b000a125c00d4005801600440438001858e00840058c25001a30745ff8c0b16be07bc000801f0009003615c800d001e0062005c00b000e005a00ec01d0005005e00b80188003000466c401d8002022a00ac00100cd004e0008ce2801f00043ba40098002) (ReplayFast.packedGroup 1 0x5800700020014001861f001a005400780ff02220022007c00b0002001c0028015021e0634009400d8002002c00e8004800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19905 : (runProg 6 (evenMask 217) (s19905,get4 s19905 0) p19905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h68 h69 h73 h75 h82 h85 h89 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19905 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5371,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6817 u68 68),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2359 48),(R Z7574 u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3447⟩,⟨⟨Z501,Z5746,Z501,Z501⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z6996 u54 54) u118 118),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2646,(R Z7710 u89 89),Z2646,Z2646⟩,Z3708⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z6092,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z2016,Z7149,Z2016,Z2016⟩,Z2962,Z4767⟩,⟨⟨(R u96 Z1232 96),(R (R Z6552 u54 54) u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2217,(R (R (R Z7439 u54 54) u89 89) u118 118),Z2217,Z2217⟩,Z3153,Z5127⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z5478,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨Z1570,(R (R (R Z6843 u54 54) u68 68) u118 118),Z1570,Z1570⟩,⟨(R u48 Z2404 48),Z7609,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3510⟩,⟨⟨(R Z588 u11 11),Z5812,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1844,(R Z7068 u82 82),Z1844,Z1844⟩,⟨Z2681,(R (R Z7771 u54 54) u118 118),Z2681,Z2681⟩,Z3773⟩,⟨⟨Z999,Z6194,Z999,Z999⟩,⟨(R u112 Z2061 112),(R Z7191 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2995,Z4854⟩,⟨⟨Z1327,(R (R Z6676 u54 54) u118 118),Z1327,Z1327⟩,⟨(R u48 Z2255 48),(R (R Z7474 u54 54) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3211,Z5167⟩⟩,⟨⟨⟨Z300,Z5583,Z300,Z300⟩,⟨(R u96 Z1608 96),(R (R (R Z6877 u54 54) u68 68) u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2437 112),(R Z7644 u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3613⟩,⟨⟨(R u69 Z659 69),Z5867,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7093 u82 82),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2813 u51 51),(R (R Z7824 u54 54) u118 118),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3849⟩,⟨⟨Z1100,Z6324,Z1100,Z1100⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z7284 u54 54) u118 118),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R Z3046 u115 115),Z5057⟩,⟨⟨Z1404,(R (R (R Z6743 u54 54) u68 68) u118 118),Z1404,Z1404⟩,⟨Z2306,(R Z7497 u82 82),Z2306,Z2306⟩,(R u48 (R u32 Z3280 32) 48),Z5225⟩⟩,⟨⟨⟨Z375,Z5686,Z375,Z375⟩,⟨(R u96 Z1653 96),Z6943,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2482 112),(R (R (R Z7678 u54 54) u85 85) u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3654⟩,⟨⟨Z740,(R Z5992 u68 68),Z740,Z740⟩,⟨Z1957,(R Z7114 u85 85),Z1957,Z1957⟩,Z2865,Z3875⟩,⟨⟨Z1193,(R (R Z6432 u54 54) u118 118),Z1193,Z1193⟩,⟨Z2172,Z7419,Z2172,Z2172⟩,Z3105,Z5073⟩,⟨⟨(R u96 Z1452 96),(R Z6792 u68 68),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2334,(R (R (R Z7534 u54 54) u82 82) u118 118),Z2334,Z2334⟩,Z3359,Z5267⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5389,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1522 32),(R (R Z6822 u68 68) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2363 48),(R Z7580 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3456⟩,⟨⟨(R Z508 u73 73),Z5751,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u3 Z1783 3),Z7015,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2666,(R (R (R Z7723 u54 54) u89 89) u118 118),Z2666,Z2666⟩,Z3756⟩,⟨⟨Z936,Z6119,Z936,Z936⟩,⟨Z2022,(R (R Z7158 u54 54) u118 118),Z2022,Z2022⟩,Z2978,Z4779⟩,⟨⟨(R u96 Z1245 96),(R (R Z6582 u54 54) u118 118),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u75 Z2228 75),(R (R Z7448 u54 54) u118 118),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3157,Z5141⟩⟩,⟨⟨⟨Z247,Z5505,Z247,Z247⟩,⟨(R u32 Z1576 32),(R (R (R Z6851 u54 54) u68 68) u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2409 48),Z7619,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3522⟩,⟨⟨(R u75 Z595 75),Z5834,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨Z1850,(R (R Z7077 u54 54) u118 118),Z1850,Z1850⟩,⟨(R u49 Z2698 49),(R (R Z7798 u54 54) u118 118),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3800⟩,⟨⟨Z1024,Z6208,Z1024,Z1024⟩,⟨(R u112 Z2074 112),Z7201,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2999,Z4900⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R (R Z6686 u54 54) u118 118),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2269 112),(R (R Z7479 u54 54) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3234,Z5184⟩⟩,⟨⟨⟨Z310,Z5603,Z310,Z310⟩,⟨(R u32 Z1636 32),Z6886,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2466 48),(R (R (R Z7655 u54 54) u85 85) u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3617⟩,⟨⟨Z678,Z5871,Z678,Z678⟩,⟨(R u69 Z1906 69),Z7097,(R u69 Z1906 69),(R u69 Z1906 69)⟩,⟨Z2822,(R (R Z7846 u54 54) u118 118),Z2822,Z2822⟩,Z3859⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R Z6332 u54 54) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z2141,(R (R Z7400 u82 82) u89 89),Z2141,Z2141⟩,(R Z3051 u115 115),Z5061⟩,⟨⟨(R u32 Z1418 32),(R (R Z6753 u68 68) u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2311,(R (R Z7503 u82 82) u85 85),Z2311,Z2311⟩,(R u112 (R u96 Z3306 96) 112),Z5247⟩⟩,⟨⟨⟨(R Z400 u68 68),Z5706,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u96 Z1657 96),(R (R (R Z6954 u54 54) u82 82) u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2487 112),(R Z7683 u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3668⟩,⟨⟨(R u75 Z761 75),(R Z6006 u68 68),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R Z1974 u118 118),(R Z7118 u89 89),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2891,Z3880⟩,⟨⟨(R Z1198 u85 85),(R (R Z6452 u85 85) u89 89),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2179,(R Z7425 u85 85),Z2179,Z2179⟩,Z3115,Z5091⟩,⟨⟨Z1474,(R (R Z6796 u68 68) u82 82),Z1474,Z1474⟩,⟨Z2340,(R Z7545 u82 82),Z2340,Z2340⟩,Z3397,Z5287⟩⟩⟩,⟨⟨⟨⟨Z158,Z5417,Z158,Z158⟩,⟨(R u32 Z1533 32),(R (R Z6828 u68 68) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2377 112),Z7591,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3467⟩,⟨⟨(R u75 Z545 75),Z5767,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7027 u54 54) u118 118),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2672,Z7745,Z2672,Z2672⟩,Z3761⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R Z6152 u54 54) u118 118),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z2028,(R (R Z7166 u54 54) u118 118),Z2028,Z2028⟩,Z2986,Z4803⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6602,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2232,Z7458,Z2232,Z2232⟩,Z3181,Z5145⟩⟩,⟨⟨⟨Z267,Z5537,Z267,Z267⟩,⟨(R u32 Z1581 32),(R Z6860 u68 68),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2429 112),Z7629,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3553⟩,⟨⟨Z622,Z5845,Z622,Z622⟩,⟨Z1865,Z7081,Z1865,Z1865⟩,⟨(R u113 Z2719 113),(R (R Z7811 u54 54) u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3827⟩,⟨⟨(R (R Z1041 u68 68) u82 82),(R (R Z6216 u54 54) u118 118),(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨Z2084,(R Z7234 u85 85),Z2084,Z2084⟩,(R (R Z3020 u51 51) u57 57),Z4910⟩,⟨⟨(R Z1359 u82 82),(R Z6718 u68 68),(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R u112 Z2279 112),Z7485,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3251,Z5191⟩⟩,⟨⟨⟨(R u69 Z341 69),Z5644,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨(R u96 Z1645 96),Z6893,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z7662 u54 54) u85 85) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3632⟩,⟨⟨Z714,(R (R Z5934 u54 54) u118 118),Z714,Z714⟩,⟨(R Z1918 u97 97),Z7105,(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2833,Z3863⟩,⟨⟨Z1148,(R Z6380 u82 82),Z1148,Z1148⟩,⟨Z2156,(R Z7405 u82 82),Z2156,Z2156⟩,Z3077,Z5065⟩,⟨⟨(R u32 Z1426 32),(R Z6780 u68 68),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2315,(R (R Z7511 u82 82) u85 85),Z2315,Z2315⟩,Z3322,Z5259⟩⟩,⟨⟨⟨Z459,Z5727,Z459,Z459⟩,⟨(R (R Z1734 u2 2) u33 33),Z6967,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u113 Z2515 113),(R Z7693 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3680⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6020 u68 68),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1990,(R Z7127 u89 89),Z1990,Z1990⟩,(R u113 Z2927 113),Z3885⟩,⟨⟨(R u32 Z1203 32),(R (R (R Z6514 u54 54) u89 89) u118 118),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2184,(R Z7430 u85 85),Z2184,Z2184⟩,Z3132,Z5097⟩,⟨⟨Z1484,(R (R Z6804 u68 68) u82 82),Z1484,Z1484⟩,⟨Z2344,(R (R (R Z7558 u54 54) u82 82) u118 118),Z2344,Z2344⟩,Z3432,Z5304⟩⟩⟩,⟨⟨⟨⟨(R Z167 u2 2),Z5459,(R Z167 u2 2),(R Z167 u2 2)⟩,⟨(R u96 Z1556 96),(R (R Z6835 u68 68) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2389 112),Z7596,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3493⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5788,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1821,Z7033,Z1821,Z1821⟩,⟨(R Z2676 u115 115),(R (R Z7754 u54 54) u118 118),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3765⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6160,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2047 48),Z7171,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2991,Z4812⟩,⟨⟨Z1315,Z6632,Z1315,Z1315⟩,⟨(R u48 Z2243 48),(R (R Z7469 u54 54) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3191,Z5152⟩⟩,⟨⟨⟨(R u69 Z277 69),Z5543,(R u69 Z277 69),(R u69 Z277 69)⟩,⟨(R u96 Z1604 96),(R Z6870 u68 68),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2433 112),(R (R Z7635 u85 85) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3560⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5862,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1871,(R Z7086 u82 82),Z1871,Z1871⟩,⟨Z2795,Z7816,Z2795,Z2795⟩,Z3831⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z6232,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7260 u54 54) u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3032,Z5001⟩,⟨⟨Z1375,(R Z6727 u68 68),Z1375,Z1375⟩,⟨(R u112 Z2286 112),(R (R Z7490 u82 82) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3261,Z5211⟩⟩,⟨⟨⟨Z356,Z5652,Z356,Z356⟩,⟨(R u96 Z1649 96),(R (R Z6912 u54 54) u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2478 112),(R (R (R Z7668 u54 54) u85 85) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3639⟩,⟨⟨Z721,(R Z5958 u68 68),Z721,Z721⟩,⟨Z1946,(R Z7110 u85 85),Z1946,Z1946⟩,(R Z2838 u115 115),Z3869⟩,⟨⟨Z1167,(R Z6402 u85 85),Z1167,Z1167⟩,⟨Z2167,(R Z7409 u82 82),Z2167,Z2167⟩,Z3099,Z5069⟩,⟨⟨(R u96 Z1444 96),(R (R (R Z6788 u54 54) u68 68) u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2328,(R (R Z7521 u82 82) u89 89),Z2328,Z2328⟩,Z3335,Z5263⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z5738,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1749,(R (R (R Z6987 u54 54) u89 89) u118 118),Z1749,Z1749⟩,⟨(R u113 Z2556 113),(R (R (R Z7700 u54 54) u89 89) u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3701⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6076,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2009,Z7145,Z2009,Z2009⟩,(R Z2942 u89 89),Z4757⟩,⟨⟨(R u32 Z1216 32),Z6536,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2192,(R Z7434 u89 89),Z2192,Z2192⟩,Z3143,Z5110⟩,⟨⟨(R (R Z1513 u85 85) u89 89),(R Z6808 u68 68),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2349 48),(R Z7568 u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3437,Z5312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5372,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R (R Z6818 u68 68) u85 85) u89 89),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2360 48),(R Z7575 u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3451⟩,⟨⟨Z504,Z5748,Z504,Z504⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z7004 u54 54) u118 118),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2648,(R Z7711 u89 89),Z2648,Z2648⟩,Z3710⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6096,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z2019,Z7150,Z2019,Z2019⟩,Z2965,Z4769⟩,⟨⟨(R u96 Z1236 96),Z6574,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u75 Z2219 75),(R Z7441 u89 89),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3154,Z5138⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z5479,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨(R u32 Z1573 32),(R Z6844 u68 68),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2405 48),Z7611,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3517⟩,⟨⟨(R Z590 u11 11),Z5813,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1845,Z7069,Z1845,Z1845⟩,⟨(R u49 Z2692 49),(R (R Z7777 u54 54) u118 118),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3774⟩,⟨⟨Z1005,Z6198,Z1005,Z1005⟩,⟨(R u112 Z2064 112),Z7193,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2996,Z4859⟩,⟨⟨Z1333,(R (R Z6680 u54 54) u118 118),Z1333,Z1333⟩,⟨(R u48 Z2259 48),Z7476,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3222,Z5173⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5585,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u32 Z1628 32),(R Z6878 u68 68),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2457 48),(R (R (R Z7647 u54 54) u85 85) u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3614⟩,⟨⟨(R Z667 u73 73),Z5868,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7094 u82 82),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2815,(R (R Z7825 u54 54) u118 118),Z2815,Z2815⟩,Z3852⟩,⟨⟨Z1101,(R (R Z6329 u54 54) u118 118),Z1101,Z1101⟩,⟨(R (R Z2135 u73 73) u97 97),Z7289,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R Z3047 u115 115),Z5058⟩,⟨⟨(R u75 Z1406 75),(R Z6749 u68 68),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2308,(R Z7499 u82 82),Z2308,Z2308⟩,(R u48 (R u32 Z3283 32) 48),Z5230⟩⟩,⟨⟨⟨Z377,Z5692,Z377,Z377⟩,⟨(R u96 Z1654 96),Z6944,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2483 112),(R (R (R Z7679 u54 54) u85 85) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3663⟩,⟨⟨(R Z746 u11 11),(R Z5994 u68 68),(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1968,(R Z7115 u85 85),Z1968,Z1968⟩,(R Z2866 u54 54),Z3877⟩,⟨⟨(R Z1195 u85 85),Z6434,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2176,Z7422,Z2176,Z2176⟩,Z3107,Z5083⟩,⟨⟨(R u96 Z1456 96),(R (R Z6793 u68 68) u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2335,(R Z7539 u82 82),Z2335,Z2335⟩,Z3375,Z5269⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5410,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1523 32),(R (R (R (R Z6824 u54 54) u68 68) u85 85) u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z7583 u54 54) u89 89) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3460⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5752,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7017 u54 54) u118 118),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2669,(R (R (R Z7726 u54 54) u89 89) u118 118),Z2669,Z2669⟩,Z3758⟩,⟨⟨(R u3 Z942 3),Z6120,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z2024,(R (R Z7163 u54 54) u118 118),Z2024,Z2024⟩,Z2979,Z4784⟩,⟨⟨(R u96 Z1247 96),(R (R Z6584 u54 54) u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2229,Z7452,Z2229,Z2229⟩,Z3158,Z5142⟩⟩,⟨⟨⟨Z261,Z5507,Z261,Z261⟩,⟨(R u32 Z1578 32),(R Z6856 u68 68),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2410 48),Z7621,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3524⟩,⟨⟨(R Z617 u68 68),Z5836,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1852,Z7078,Z1852,Z1852⟩,⟨(R u49 Z2699 49),(R (R Z7803 u54 54) u118 118),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3820⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z6210,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R u112 Z2076 112),(R Z7211 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3005,Z4902⟩,⟨⟨(R Z1356 u89 89),(R (R Z6688 u54 54) u118 118),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u112 Z2273 112),(R (R Z7480 u54 54) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3235,Z5185⟩⟩,⟨⟨⟨(R u3 Z318 3),Z5605,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u32 Z1642 32),(R Z6887 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2467 48),(R Z7656 u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3618⟩,⟨⟨Z694,Z5872,Z694,Z694⟩,⟨(R u69 Z1907 69),Z7099,(R u69 Z1907 69),(R u69 Z1907 69)⟩,⟨Z2823,Z7850,Z2823,Z2823⟩,Z3860⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z6340,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2144,(R Z7402 u82 82),Z2144,Z2144⟩,Z3052,Z5062⟩,⟨⟨(R u32 Z1419 32),(R (R (R Z6759 u54 54) u68 68) u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2312,(R (R Z7504 u82 82) u85 85),Z2312,Z2312⟩,(R u112 (R u96 Z3309 96) 112),Z5253⟩⟩,⟨⟨⟨Z403,Z5707,Z403,Z403⟩,⟨(R u96 Z1658 96),Z6961,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7684 u85 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3670⟩,⟨⟨Z774,(R Z6008 u68 68),Z774,Z774⟩,⟨(R Z1976 u118 118),(R Z7120 u89 89),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R Z2892 u118 118),Z3881⟩,⟨⟨Z1199,(R (R (R Z6474 u54 54) u85 85) u118 118),Z1199,Z1199⟩,⟨Z2180,(R Z7427 u85 85),Z2180,Z2180⟩,Z3121,Z5092⟩,⟨⟨Z1476,(R (R (R (R Z6801 u54 54) u68 68) u82 82) u118 118),Z1476,Z1476⟩,⟨Z2341,(R (R (R Z7547 u54 54) u82 82) u118 118),Z2341,Z2341⟩,Z3399,Z5293⟩⟩⟩,⟨⟨⟨⟨Z159,Z5430,Z159,Z159⟩,⟨(R u32 Z1534 32),(R (R Z6829 u68 68) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2378 112),(R (R Z7592 u54 54) u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3488⟩,⟨⟨(R u75 Z548 75),Z5783,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7028 u54 54) u118 118),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2673,Z7746,Z2673,Z2673⟩,Z3762⟩,⟨⟨Z967,Z6154,Z967,Z967⟩,⟨(R u48 Z2032 48),Z7167,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2988,Z4806⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6606,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u75 Z2233 75),Z7459,(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R Z3182 u54 54),Z5146⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5538,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1582 32),(R Z6862 u68 68),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2430 112),Z7630,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3555⟩,⟨⟨Z628,Z5849,Z628,Z628⟩,⟨(R Z1866 u68 68),(R Z7082 u82 82),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2724 113),Z7813,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3828⟩,⟨⟨Z1044,Z6222,Z1044,Z1044⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7235 u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R (R Z3023 u51 51) u57 57),Z4916⟩,⟨⟨Z1360,(R (R Z6719 u68 68) u85 85),Z1360,Z1360⟩,⟨(R u112 Z2280 112),Z7486,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3252,Z5192⟩⟩,⟨⟨⟨Z346,Z5645,Z346,Z346⟩,⟨(R u96 Z1646 96),(R (R Z6896 u54 54) u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2475 112),(R Z7663 u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3633⟩,⟨⟨Z716,Z5951,Z716,Z716⟩,⟨Z1924,Z7106,Z1924,Z1924⟩,(R Z2834 u115 115),Z3864⟩,⟨⟨Z1160,(R (R (R Z6382 u54 54) u82 82) u118 118),Z1160,Z1160⟩,⟨Z2159,(R (R (R Z7406 u54 54) u82 82) u118 118),Z2159,Z2159⟩,Z3078,Z5066⟩,⟨⟨(R u32 Z1430 32),(R (R Z6781 u68 68) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2318,(R (R Z7514 u82 82) u89 89),Z2318,Z2318⟩,Z3328,Z5260⟩⟩,⟨⟨⟨Z471,Z5728,Z471,Z471⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z6977 u54 54) u85 85) u118 118),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7695 u89 89),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3688⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6024 u68 68),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1993,Z7129,Z1993,Z1993⟩,(R u113 Z2930 113),Z3886⟩,⟨⟨(R u32 Z1209 32),(R (R (R Z6516 u54 54) u89 89) u118 118),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2185,(R Z7431 u85 85),Z2185,Z2185⟩,Z3133,Z5100⟩,⟨⟨Z1485,(R (R Z6805 u68 68) u82 82),Z1485,Z1485⟩,⟨Z2345,(R Z7561 u82 82),Z2345,Z2345⟩,Z3433,Z5305⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z5462,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨(R u96 Z1557 96),(R (R Z6836 u68 68) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2390 112),(R (R Z7600 u54 54) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3495⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5800,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1822,(R Z7041 u85 85),Z1822,Z1822⟩,⟨(R Z2677 u115 115),(R (R Z7760 u54 54) u118 118),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3767⟩,⟨⟨Z989,(R Z6178 u82 82),Z989,Z989⟩,⟨(R u48 Z2048 48),Z7172,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2992,Z4816⟩,⟨⟨Z1316,(R (R Z6634 u54 54) u118 118),Z1316,Z1316⟩,⟨(R u48 Z2248 48),Z7471,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3203,Z5158⟩⟩,⟨⟨⟨(R u69 Z282 69),Z5564,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨(R u96 Z1605 96),(R (R (R Z6874 u54 54) u68 68) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2434 112),(R (R (R (R Z7638 u54 54) u85 85) u89 89) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3561⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5864,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1873,(R Z7087 u82 82),Z1873,Z1873⟩,⟨Z2796,Z7817,Z2796,Z2796⟩,Z3832⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z6298,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2110,(R (R Z7273 u54 54) u118 118),Z2110,Z2110⟩,Z3035,Z5007⟩,⟨⟨(R u75 Z1394 75),(R Z6728 u68 68),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2295,(R Z7491 u82 82),Z2295,Z2295⟩,Z3262,Z5213⟩⟩,⟨⟨⟨Z357,Z5658,Z357,Z357⟩,⟨(R u96 Z1650 96),Z6933,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2479 112),(R (R (R Z7673 u54 54) u85 85) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3641⟩,⟨⟨Z723,(R Z5960 u68 68),Z723,Z723⟩,⟨(R Z1950 u54 54),(R Z7111 u85 85),(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R Z2839 u115 115),Z3870⟩,⟨⟨Z1173,Z6410,Z1173,Z1173⟩,⟨Z2169,(R Z7410 u82 82),Z2169,Z2169⟩,Z3101,Z5070⟩,⟨⟨(R u96 Z1445 96),(R Z6789 u68 68),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2329,(R Z7523 u82 82),Z2329,Z2329⟩,Z3337,Z5264⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z5743,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1750,(R Z6988 u89 89),Z1750,Z1750⟩,⟨(R (R Z2574 u82 82) u118 118),(R Z7704 u89 89),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,Z3703⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6081 u54 54) u118 118),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2010,Z7146,Z2010,Z2010⟩,Z2946,Z4758⟩,⟨⟨(R u32 Z1218 32),Z6546,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2201,(R Z7435 u89 89),Z2201,Z2201⟩,Z3145,Z5114⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R Z6810 u68 68),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2350 48),(R Z7570 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3439,Z5318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5378,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u32 Z1520 32),(R (R Z6819 u68 68) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2361 48),(R Z7576 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3452⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5749,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z7011 u54 54) u118 118),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z7713 u54 54) u89 89) u118 118),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3716⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6112,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z2020,Z7151,Z2020,Z2020⟩,(R (R Z2968 u50 50) u57 57),Z4773⟩,⟨⟨(R u96 Z1242 96),Z6578,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u75 Z2224 75),(R Z7442 u89 89),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3155,Z5139⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z5480,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨(R u32 Z1574 32),(R Z6846 u68 68),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2407 48),(R (R Z7613 u54 54) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3519⟩,⟨⟨Z591,Z5815,Z591,Z591⟩,⟨Z1846,(R Z7070 u85 85),Z1846,Z1846⟩,⟨(R u49 Z2693 49),(R (R Z7782 u54 54) u118 118),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3793⟩,⟨⟨Z1014,Z6202,Z1014,Z1014⟩,⟨(R u112 Z2067 112),(R (R Z7197 u54 54) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2997,Z4860⟩,⟨⟨Z1352,(R (R Z6682 u54 54) u118 118),Z1352,Z1352⟩,⟨(R u48 Z2260 48),Z7477,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3224,Z5176⟩⟩,⟨⟨⟨Z308,Z5586,Z308,Z308⟩,⟨(R u32 Z1629 32),(R Z6880 u68 68),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2458 48),(R Z7649 u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3615⟩,⟨⟨Z671,Z5869,Z671,Z671⟩,⟨Z1899,(R Z7095 u85 85),Z1899,Z1899⟩,⟨Z2817,(R (R Z7834 u54 54) u118 118),Z2817,Z2817⟩,Z3854⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R Z6330 u54 54) u118 118),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2136,(R Z7398 u82 82),Z2136,Z2136⟩,(R Z3049 u115 115),Z5059⟩,⟨⟨(R Z1408 u89 89),(R (R Z6750 u68 68) u82 82),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2309,(R Z7500 u82 82),Z2309,Z2309⟩,(R u48 (R u32 Z3284 32) 48),Z5236⟩⟩,⟨⟨⟨Z378,Z5697,Z378,Z378⟩,⟨(R u96 Z1655 96),Z6945,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2484 112),(R (R (R Z7681 u54 54) u85 85) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3665⟩,⟨⟨(R Z747 u11 11),(R Z5996 u68 68),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R Z1971 u118 118),(R Z7116 u85 85),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z2876,Z3878⟩,⟨⟨(R Z1196 u85 85),Z6438,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2177,(R (R Z7423 u85 85) u89 89),Z2177,Z2177⟩,Z3108,Z5087⟩,⟨⟨(R u96 Z1457 96),(R (R (R Z6794 u68 68) u82 82) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2338,(R Z7542 u82 82),Z2338,Z2338⟩,Z3394,Z5272⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z5411,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u32 Z1531 32),(R (R Z6826 u68 68) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2375 112),(R Z7584 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3462⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5764,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1796,(R (R Z7022 u54 54) u118 118),Z1796,Z1796⟩,⟨Z2670,(R Z7729 u89 89),Z2670,Z2670⟩,Z3759⟩,⟨⟨(R u3 Z944 3),Z6146,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z2025,(R (R Z7164 u54 54) u118 118),Z2025,Z2025⟩,Z2984,Z4801⟩,⟨⟨Z1255,Z6588,Z1255,Z1255⟩,⟨(R u75 Z2230 75),Z7454,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3165,Z5143⟩⟩,⟨⟨⟨Z262,Z5508,Z262,Z262⟩,⟨(R u32 Z1579 32),(R (R (R Z6858 u54 54) u68 68) u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2411 48),(R (R Z7624 u54 54) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3525⟩,⟨⟨Z618,Z5837,Z618,Z618⟩,⟨Z1856,Z7079,Z1856,Z1856⟩,⟨(R u49 Z2700 49),(R (R Z7808 u54 54) u118 118),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3821⟩,⟨⟨(R Z1037 u82 82),Z6212,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z2079,Z7223,Z2079,Z2079⟩,Z3009,Z4903⟩,⟨⟨(R (R Z1357 u82 82) u89 89),Z6710,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u112 Z2274 112),(R (R Z7481 u54 54) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3236,Z5186⟩⟩,⟨⟨⟨Z320,Z5607,Z320,Z320⟩,⟨(R u96 Z1643 96),Z6888,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2471 48),(R Z7658 u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3619⟩,⟨⟨Z695,Z5883,Z695,Z695⟩,⟨Z1911,(R (R Z7102 u54 54) u118 118),Z1911,Z1911⟩,⟨Z2827,Z7851,Z2827,Z2827⟩,Z3861⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z6348,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2145,(R Z7403 u82 82),Z2145,Z2145⟩,Z3054,Z5063⟩,⟨⟨(R u32 Z1420 32),(R Z6761 u68 68),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2313,(R (R Z7508 u82 82) u85 85),Z2313,Z2313⟩,(R u112 (R u96 Z3310 96) 112),Z5257⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5712,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1712,Z6965,Z1712,Z1712⟩,⟨(R u113 Z2507 113),(R Z7685 u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3672⟩,⟨⟨Z777,(R (R (R Z6012 u54 54) u68 68) u118 118),Z777,Z777⟩,⟨Z1977,(R (R (R Z7123 u54 54) u89 89) u118 118),Z1977,Z1977⟩,(R u113 Z2921 113),Z3882⟩,⟨⟨(R Z1200 u85 85),(R (R (R Z6476 u54 54) u85 85) u118 118),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2182,(R Z7428 u85 85),Z2182,Z2182⟩,(R Z3130 u57 57),Z5093⟩,⟨⟨Z1482,(R (R Z6802 u68 68) u82 82),Z1482,Z1482⟩,⟨Z2342,(R Z7551 u82 82),Z2342,Z2342⟩,Z3418,Z5298⟩⟩⟩,⟨⟨⟨⟨Z160,Z5453,Z160,Z160⟩,⟨(R u32 Z1535 32),(R (R Z6831 u68 68) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2385 112),Z7593,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3489⟩,⟨⟨(R u75 Z557 75),Z5785,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z7029 u54 54) u118 118),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2674,Z7747,Z2674,Z2674⟩,Z3763⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6156,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2039 48),Z7168,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2989,Z4810⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6610 u54 54) u118 118),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u75 Z2235 75),Z7460,(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R Z3184 u54 54),Z5147⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5540,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1599 96),(R (R (R Z6864 u54 54) u68 68) u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2431 112),(R (R Z7633 u85 85) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3557⟩,⟨⟨Z634,Z5852,Z634,Z634⟩,⟨(R Z1869 u68 68),(R (R Z7083 u82 82) u85 85),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R Z2731 u85 85) u118 118),Z7814,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3829⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z6224,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7242 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R (R Z3025 u51 51) u57 57),Z4926⟩,⟨⟨Z1364,(R Z6721 u68 68),Z1364,Z1364⟩,⟨(R u112 Z2281 112),Z7488,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3258,Z5197⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5646,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1647 96),Z6897,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2476 112),(R Z7665 u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3635⟩,⟨⟨Z719,(R Z5954 u68 68),Z719,Z719⟩,⟨Z1925,(R (R Z7107 u85 85) u89 89),Z1925,Z1925⟩,(R Z2835 u115 115),Z3866⟩,⟨⟨Z1161,(R (R (R Z6384 u54 54) u82 82) u118 118),Z1161,Z1161⟩,⟨Z2162,(R Z7407 u82 82),Z2162,Z2162⟩,Z3080,Z5067⟩,⟨⟨(R u32 Z1432 32),(R (R Z6782 u68 68) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2326,(R (R (R (R Z7517 u54 54) u82 82) u89 89) u118 118),Z2326,Z2326⟩,Z3331,Z5261⟩⟩,⟨⟨⟨Z472,Z5731,Z472,Z472⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6981 u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2550 113),(R Z7696 u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3697⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6026 u68 68),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2002,(R (R Z7132 u54 54) u118 118),Z2002,Z2002⟩,(R u113 Z2933 113),Z4751⟩,⟨⟨(R u32 Z1212 32),(R Z6532 u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2188,(R Z7432 u85 85),Z2188,Z2188⟩,Z3134,Z5101⟩,⟨⟨Z1486,(R (R Z6806 u68 68) u85 85),Z1486,Z1486⟩,⟨Z2346,(R Z7563 u82 82),Z2346,Z2346⟩,Z3434,Z5306⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z5464,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨(R u96 Z1558 96),(R (R Z6838 u68 68) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2402 48),(R (R Z7607 u54 54) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3496⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5801,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨Z1828,Z7045,Z1828,Z1828⟩,⟨(R Z2678 u115 115),(R (R Z7761 u54 54) u118 118),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3769⟩,⟨⟨Z992,Z6182,Z992,Z992⟩,⟨(R u48 Z2050 48),(R Z7188 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2993,Z4825⟩,⟨⟨Z1317,(R (R Z6636 u54 54) u118 118),Z1317,Z1317⟩,⟨(R u48 Z2249 48),Z7472,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3208 u118 118),Z5160⟩⟩,⟨⟨⟨(R u69 Z283 69),Z5565,(R u69 Z283 69),(R u69 Z283 69)⟩,⟨(R u96 Z1606 96),(R (R (R Z6875 u54 54) u68 68) u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2435 112),(R (R Z7639 u85 85) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3566⟩,⟨⟨Z648,Z5865,Z648,Z648⟩,⟨(R Z1892 u33 33),(R (R (R Z7090 u54 54) u82 82) u118 118),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2797,(R (R Z7818 u54 54) u118 118),Z2797,Z2797⟩,Z3842⟩,⟨⟨Z1095,(R Z6304 u85 85),Z1095,Z1095⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7278 u54 54) u118 118),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3037,Z5053⟩,⟨⟨Z1395,(R Z6730 u68 68),Z1395,Z1395⟩,⟨Z2304,(R Z7493 u82 82),Z2304,Z2304⟩,Z3264,Z5217⟩⟩,⟨⟨⟨Z359,Z5671,Z359,Z359⟩,⟨(R u96 Z1651 96),(R Z6935 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2480 112),(R Z7674 u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3644⟩,⟨⟨Z738,(R Z5979 u68 68),Z738,Z738⟩,⟨Z1951,(R Z7112 u85 85),Z1951,Z1951⟩,Z2840,Z3871⟩,⟨⟨Z1181,Z6418,Z1181,Z1181⟩,⟨Z2170,(R Z7412 u89 89),Z2170,Z2170⟩,Z3103,Z5071⟩,⟨⟨(R u96 Z1446 96),(R Z6790 u68 68),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2332,(R Z7525 u82 82),Z2332,Z2332⟩,Z3339,Z5265⟩⟩,⟨⟨⟨Z497,Z5744,Z497,Z497⟩,⟨(R Z1759 u97 97),(R Z6990 u89 89),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2628,(R (R (R Z7707 u54 54) u89 89) u118 118),Z2628,Z2628⟩,Z3704⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6083 u54 54) u118 118),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2014,(R (R Z7147 u54 54) u118 118),Z2014,Z2014⟩,Z2958,Z4761⟩,⟨⟨(R u32 Z1221 32),Z6548,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2203,(R Z7437 u89 89),Z2203,Z2203⟩,Z3147,Z5116⟩,⟨⟨(R Z1515 u89 89),(R (R (R Z6813 u54 54) u68 68) u118 118),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2351 48),(R Z7571 u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3445,Z5362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5381,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1521 32),(R (R Z6821 u68 68) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2362 48),(R Z7577 u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3454⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5750,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1765,Z7012,Z1765,Z1765⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7720 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3741⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6118,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z2021,(R (R Z7153 u54 54) u118 118),Z2021,Z2021⟩,(R (R Z2970 u50 50) u57 57),Z4774⟩,⟨⟨(R u96 Z1244 96),Z6580,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2226,(R Z7443 u89 89),Z2226,Z2226⟩,Z3156,Z5140⟩⟩,⟨⟨⟨(R (R u69 Z244 69) u85 85),Z5501,(R (R u69 Z244 69) u85 85),(R (R u69 Z244 69) u85 85)⟩,⟨(R u32 Z1575 32),(R Z6847 u68 68),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2408 48),(R (R Z7618 u54 54) u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3521⟩,⟨⟨(R u75 Z594 75),Z5816,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨Z1847,(R Z7071 u89 89),Z1847,Z1847⟩,⟨(R u49 Z2694 49),(R (R Z7788 u54 54) u118 118),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3794⟩,⟨⟨Z1022,Z6204,Z1022,Z1022⟩,⟨(R u112 Z2073 112),Z7199,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2998,Z4869⟩,⟨⟨(R (R Z1354 u82 82) u89 89),(R (R Z6684 u54 54) u118 118),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u48 Z2261 48),Z7478,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3228,Z5183⟩⟩,⟨⟨⟨Z309,Z5597,Z309,Z309⟩,⟨(R u32 Z1631 32),(R Z6882 u68 68),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2461 48),(R Z7651 u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3616⟩,⟨⟨Z676,Z5870,Z676,Z676⟩,⟨(R u69 Z1901 69),(R Z7096 u89 89),(R u69 Z1901 69),(R u69 Z1901 69)⟩,⟨Z2821,(R (R Z7845 u54 54) u118 118),Z2821,Z2821⟩,Z3855⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R Z6331 u54 54) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2138,(R (R Z7399 u82 82) u85 85),Z2138,Z2138⟩,(R Z3050 u115 115),Z5060⟩,⟨⟨(R u32 Z1414 32),(R (R Z6752 u68 68) u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2310,(R (R (R Z7501 u82 82) u85 85) u89 89),Z2310,Z2310⟩,(R u112 (R u96 Z3300 96) 112),Z5242⟩⟩,⟨⟨⟨Z379,Z5704,Z379,Z379⟩,⟨(R u96 Z1656 96),(R Z6946 u82 82),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2485 112),(R Z7682 u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3666⟩,⟨⟨(R Z749 u11 11),(R Z6004 u68 68),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1972,(R Z7117 u85 85),Z1972,Z1972⟩,(R Z2890 u118 118),Z3879⟩,⟨⟨(R Z1197 u85 85),Z6446,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2178,(R Z7424 u85 85),Z2178,Z2178⟩,Z3109,Z5090⟩,⟨⟨Z1466,(R (R (R Z6795 u68 68) u82 82) u89 89),Z1466,Z1466⟩,⟨Z2339,(R Z7544 u82 82),Z2339,Z2339⟩,Z3395,Z5280⟩⟩⟩,⟨⟨⟨⟨(R u3 Z151 3),Z5414,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨(R u32 Z1532 32),(R (R Z6827 u68 68) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2376 112),(R Z7587 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3465⟩,⟨⟨(R u75 Z544 75),Z5766,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R (R Z1812 u97 97) u115 115),Z7024,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2671,Z7744,Z2671,Z2671⟩,Z3760⟩,⟨⟨(R u3 Z953 3),(R (R Z6150 u54 54) u118 118),(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z2027,(R (R Z7165 u54 54) u118 118),Z2027,Z2027⟩,Z2985,Z4802⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z6598,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u75 Z2231 75),(R (R Z7456 u54 54) u118 118),(R u75 Z2231 75),(R u75 Z2231 75)⟩,(R Z3180 u54 54),Z5144⟩⟩,⟨⟨⟨Z263,Z5534,Z263,Z263⟩,⟨(R u32 Z1580 32),(R Z6859 u68 68),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2428 112),Z7627,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3536⟩,⟨⟨Z621,Z5844,Z621,Z621⟩,⟨Z1858,Z7080,Z1858,Z1858⟩,⟨(R u113 Z2718 113),(R (R Z7809 u54 54) u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3823⟩,⟨⟨(R Z1040 u68 68),(R (R Z6214 u54 54) u118 118),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z2083,Z7225,Z2083,Z2083⟩,Z3018,Z4904⟩,⟨⟨(R (R Z1358 u82 82) u89 89),(R Z6716 u68 68),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u112 Z2275 112),(R (R Z7482 u54 54) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3248,Z5189⟩⟩,⟨⟨⟨Z336,Z5624,Z336,Z336⟩,⟨(R u96 Z1644 96),(R Z6890 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2472 112),(R Z7659 u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3620⟩,⟨⟨Z697,Z5887,Z697,Z697⟩,⟨(R u69 Z1912 69),Z7103,(R u69 Z1912 69),(R u69 Z1912 69)⟩,Z2828,Z3862⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R Z6350 u82 82),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2146,(R Z7404 u82 82),Z2146,Z2146⟩,Z3075,Z5064⟩,⟨⟨(R u32 Z1425 32),(R (R Z6779 u68 68) u82 82),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2314,(R (R Z7510 u82 82) u85 85),Z2314,Z2314⟩,Z3318,Z5258⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5720,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1723,(R (R Z6966 u54 54) u118 118),Z1723,Z1723⟩,⟨(R u113 Z2508 113),(R Z7686 u85 85),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3677⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6018 u68 68),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1989,(R Z7124 u89 89),Z1989,Z1989⟩,(R u113 Z2924 113),Z3884⟩,⟨⟨Z1201,(R Z6492 u85 85),Z1201,Z1201⟩,⟨Z2183,(R (R (R Z7429 u54 54) u85 85) u118 118),Z2183,Z2183⟩,(R Z3131 u57 57),Z5095⟩,⟨⟨Z1483,(R (R Z6803 u68 68) u82 82),Z1483,Z1483⟩,⟨Z2343,(R (R (R Z7552 u54 54) u82 82) u118 118),Z2343,Z2343⟩,Z3420,Z5303⟩⟩⟩,⟨⟨⟨⟨Z161,Z5455,Z161,Z161⟩,⟨(R u96 Z1548 96),(R (R (R (R Z6834 u54 54) u68 68) u89 89) u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2387 112),Z7595,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3491⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5787,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1818,(R (R Z7030 u54 54) u118 118),Z1818,Z1818⟩,⟨(R Z2675 u115 115),(R (R Z7749 u54 54) u118 118),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3764⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6158,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u48 Z2044 48),Z7169,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2990,Z4811⟩,⟨⟨Z1307,(R (R Z6612 u54 54) u118 118),Z1307,Z1307⟩,⟨Z2236,(R (R Z7463 u54 54) u118 118),Z2236,Z2236⟩,Z3190,Z5148⟩⟩,⟨⟨⟨(R u69 Z276 69),Z5541,(R u69 Z276 69),(R u69 Z276 69)⟩,⟨(R u96 Z1600 96),(R (R (R Z6869 u54 54) u68 68) u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2432 112),(R (R Z7634 u85 85) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3559⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5859,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R Z1870 u68 68),(R (R Z7084 u82 82) u89 89),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2787,Z7815,Z2787,Z2787⟩,Z3830⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z6226,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7252 u54 54) u118 118),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3031,Z4932⟩,⟨⟨Z1373,(R (R (R Z6726 u54 54) u68 68) u118 118),Z1373,Z1373⟩,⟨(R u112 Z2285 112),(R (R Z7489 u82 82) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3260,Z5203⟩⟩,⟨⟨⟨Z354,Z5649,Z354,Z354⟩,⟨(R u96 Z1648 96),Z6900,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2477 112),(R Z7666 u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3637⟩,⟨⟨Z720,(R Z5956 u68 68),Z720,Z720⟩,⟨Z1931,(R Z7108 u85 85),Z1931,Z1931⟩,(R Z2836 u115 115),Z3868⟩,⟨⟨Z1164,(R Z6392 u82 82),Z1164,Z1164⟩,⟨Z2164,(R Z7408 u82 82),Z2164,Z2164⟩,Z3093,Z5068⟩,⟨⟨(R u96 Z1440 96),(R Z6786 u68 68),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2327,(R (R Z7518 u82 82) u89 89),Z2327,Z2327⟩,Z3333,Z5262⟩⟩,⟨⟨⟨Z475,Z5733,Z475,Z475⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6984 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2551 113),(R Z7697 u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3699⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6064,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2004,(R (R Z7140 u54 54) u118 118),Z2004,Z2004⟩,(R u113 Z2936 113),Z4753⟩,⟨⟨(R u32 Z1215 32),Z6534,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2189,(R Z7433 u85 85),Z2189,Z2189⟩,Z3139,Z5104⟩,⟨⟨Z1489,(R (R Z6807 u68 68) u89 89),Z1489,Z1489⟩,⟨Z2347,(R (R Z7567 u85 85) u89 89),Z2347,Z2347⟩,Z3436,Z5309⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z5477,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,⟨(R u96 Z1561 96),(R Z6842 u68 68),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2403 48),Z7608,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3506⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5811,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1834,(R (R Z7048 u54 54) u118 118),Z1834,Z1834⟩,⟨(R Z2679 u115 115),Z7765,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3771⟩,⟨⟨Z993,(R Z6190 u89 89),Z993,Z993⟩,⟨(R u112 Z2058 112),(R Z7190 u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2994,Z4848⟩,⟨⟨Z1322,(R (R Z6656 u54 54) u118 118),Z1322,Z1322⟩,⟨(R u48 Z2254 48),Z7473,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3210 u118 118),Z5163⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5579,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1607 96),(R (R (R Z6876 u54 54) u68 68) u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2436 112),(R (R Z7642 u85 85) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3591⟩,⟨⟨(R u69 Z653 69),Z5866,(R u69 Z653 69),(R u69 Z653 69)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7091 u82 82),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2807,(R (R Z7823 u54 54) u118 118),Z2807,Z2807⟩,Z3847⟩,⟨⟨Z1096,(R Z6308 u89 89),Z1096,Z1096⟩,⟨(R (R Z2133 u73 73) u97 97),Z7280,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3044,Z5056⟩,⟨⟨(R u75 Z1403 75),(R Z6740 u68 68),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2305,(R (R (R Z7496 u54 54) u82 82) u118 118),Z2305,Z2305⟩,(R u48 (R u32 Z3274 32) 48),Z5224⟩⟩,⟨⟨⟨Z360,Z5679,Z360,Z360⟩,⟨(R u96 Z1652 96),(R (R Z6941 u54 54) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2481 112),(R Z7675 u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3649⟩,⟨⟨Z739,(R Z5990 u68 68),Z739,Z739⟩,⟨Z1955,(R (R (R Z7113 u54 54) u85 85) u118 118),Z1955,Z1955⟩,(R Z2864 u54 54),Z3874⟩,⟨⟨Z1192,Z6422,Z1192,Z1192⟩,⟨Z2171,(R (R Z7418 u54 54) u118 118),Z2171,Z2171⟩,Z3104,Z5072⟩,⟨⟨(R u96 Z1450 96),(R Z6791 u68 68),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2333,(R Z7527 u82 82),Z2333,Z2333⟩,Z3341,Z5266⟩⟩,⟨⟨⟨Z498,Z5745,Z498,Z498⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6991 u89 89),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2645,(R Z7708 u89 89),Z2645,Z2645⟩,Z3706⟩,⟨⟨Z894,(R (R Z6084 u54 54) u118 118),Z894,Z894⟩,⟨Z2015,Z7148,Z2015,Z2015⟩,Z2959,Z4763⟩,⟨⟨(R u96 Z1229 96),(R (R Z6550 u54 54) u118 118),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2211 u11 11),(R Z7438 u89 89),(R Z2211 u11 11),(R Z2211 u11 11)⟩,Z3152,Z5122⟩,⟨⟨(R Z1516 u85 85),(R Z6814 u68 68),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2352 48),(R (R (R Z7573 u54 54) u85 85) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3446,Z5368⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19905 ok19905)
